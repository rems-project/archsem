(******************************************************************************)
(*                                ArchSem                                     *)
(*                                                                            *)
(*  Copyright (c) 2021                                                        *)
(*      Thibaut Pérami, University of Cambridge                               *)
(*      Yeji Han, Seoul National University                                   *)
(*      Shreeka Lohani, University of Cambridge                               *)
(*      Zongyuan Liu, Aarhus University                                       *)
(*      Nils Lauermann, University of Cambridge                               *)
(*      Jean Pichon-Pharabod, University of Cambridge, Aarhus University      *)
(*      Brian Campbell, University of Edinburgh                               *)
(*      Alasdair Armstrong, University of Cambridge                           *)
(*      Ben Simner, University of Cambridge                                   *)
(*      Peter Sewell, University of Cambridge                                 *)
(*                                                                            *)
(*  Redistribution and use in source and binary forms, with or without        *)
(*  modification, are permitted provided that the following conditions        *)
(*  are met:                                                                  *)
(*                                                                            *)
(*   1. Redistributions of source code must retain the above copyright        *)
(*      notice, this list of conditions and the following disclaimer.         *)
(*                                                                            *)
(*   2. Redistributions in binary form must reproduce the above copyright     *)
(*      notice, this list of conditions and the following disclaimer in the   *)
(*      documentation and/or other materials provided with the distribution.  *)
(*                                                                            *)
(*  THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS       *)
(*  "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT         *)
(*  LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS         *)
(*  FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE            *)
(*  COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT,      *)
(*  INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING,      *)
(*  BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS     *)
(*  OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND    *)
(*  ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR     *)
(*  TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE    *)
(*  USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.  *)
(*                                                                            *)
(******************************************************************************)

(** A single store separates the ordinary VM runners. This file needs only
    ArmInst and VMPromising and can also be checked on main at 5905223. *)
From ASCommon Require Import Options Common CList Exec FMon StateT.
From ArchSemArm Require Import ArmInst VMPromising.
#[local] Open Scope stdpp.

Module DefaultStore.
Import VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState Promising.iis Memory.t.

(** Thread 0 runs STR X1, [X0] with translation off. Thread 1 starts at
    its termination address with translation on. Its L0 table at 0 points
    to an L1 block descriptor at 0x1000. Changing AttrIndx from 0 to 1
    without invalidation conflicts with the cached descriptor. *)
Definition writer : registerMap :=
  ∅ |> reg_insert _PC 0x3000 |> reg_insert R0 0x1000 |> reg_insert R1 0x405
    |> reg_insert SCTLR_EL1 0 |> reg_insert CurrentEL 1.
Definition observer : registerMap :=
  ∅ |> reg_insert _PC 0x3004 |> reg_insert SCTLR_EL1 1 |> reg_insert TCR_EL1 0
    |> reg_insert TTBR0_EL1 0 |> reg_insert ID_AA64MMFR1_EL1 0
    |> reg_insert CurrentEL 1.
Definition imem : memoryMap :=
  ∅ |> mem_insert 0 8 0x1003 |> mem_insert 0x1000 8 0x401
    |> mem_insert 0x3000 4 0xf9000001.
Definition initial : archState 2 :=
  {| archState.regs := [# writer; observer]; archState.memory := imem;
     archState.address_space := PAS_NonSecure |}.
Definition term : terminationCondition 2 := [# [0x3004]; [0x3004]].

Local Notation prom := (VMPromising true).
Local Notation isem := (sail_tiny_arm_sem false).
Definition event := Ev.Msg (Msg.make 0 0x1000 8 0x405).
Local Notation state := (PState.t TState.t Ev.t 2).
Definition init := PState.from_archState prom initial.
Definition promised := st ← init; PState.promise prom event st.
Definition bbms (st : state) :=
  map (λ tid, BBM.check imem (PState.events st) (PState.tstate tid st)) [0%fin;1%fin].

(** Both executions finish the same instruction with the same one-event
    memory. Only the explicit promise updates the other thread's TLB. *)
Definition execute (start : result string state) :=
  s ← start;
  mret (map (λ '(next, _), (bool_decide (PState.events next = [event]), bbms next))
    (Exec.results (PState.run_tid isem prom 0%fin s))).

Example fresh_store : execute init = Ok [(true, [Ok false; Ok false])].
Proof. vm_compute. reflexivity. Qed.

Example promised_store : execute promised = Ok [(true, [Ok false; Ok true])].
Proof. vm_compute. reflexivity. Qed.

Definition direct := VMPromising_exe true isem.
Definition cached := VMPromising_pf true isem.
Definition is_final (r : archModel.res ∅ 2 term) : bool :=
  match r with archModel.Res.FinalState _ _ => true | _ => false end.

Definition has_final (rs : listset (archModel.res ∅ 2 term)) :=
  existsb is_final (listset_car rs).

Lemma has_final_spec rs :
  has_final rs = true ↔ ∃ fs pt, archModel.Res.FinalState fs pt ∈ rs.
Proof.
  unfold has_final, elem_of, listset_elem_of.
  split.
  - intro H. apply existsb_exists in H. destruct H as ([fs pt| |] & Hin & He); try discriminate.
    exists fs, pt. by apply list_elem_of_In.
  - intros (fs & pt & Hin). apply existsb_exists. exists (archModel.Res.FinalState fs pt).
    split; [by apply list_elem_of_In|reflexivity].
Qed.

(** Fuel two suffices for the instruction and final validation. At fuel
    three the other branch can also fulfill its explicit promise. Its
    error coexists with the fresh branch's successful final state. *)
Lemma direct_reaches k :
  ∃ fs pt, archModel.Res.FinalState fs pt ∈ direct (S (S k)) 2%nat term initial.
Proof. apply has_final_spec. destruct k as [|[|k]]; vm_compute; reflexivity. Qed.

Lemma direct_also_reports_bbm k :
  existsb (λ r, match r with
    | archModel.Res.Error msg => bool_decide (msg = "BBM violation detected")
    | _ => false
    end) (listset_car (direct (S (S (S k))) 2%nat term initial)) = true.
Proof. destruct k; vm_compute; reflexivity. Qed.

Example without_bbm :
  has_final (VMPromising_exe false isem 3%nat 2%nat term initial) = true ∧
  has_final (VMPromising_pf false isem 3%nat 2%nat term initial) = true.
Proof. vm_compute. split; reflexivity. Qed.

(** At every fuel from two onwards PF finishes its search and reports
    only the BBM violation. The last branch keeps the remaining fuel
    symbolic. *)
Definition rejection (fuel : nat) : listset (archModel.res ∅ 2 term) :=
  Listset [archModel.Res.Error
    (if Nat.ltb fuel 2 then "Out of fuel" else "BBM violation detected")].

Lemma cached_rejected fuel : cached fuel 2%nat term initial = rejection fuel.
Proof. destruct fuel as [|[|[|k]]]; vm_compute; reflexivity. Qed.

Definition reaches (runner : nat → archModel.c ∅) (fs : archState 2) :=
  ∃ fuel pt, archModel.Res.FinalState fs pt ∈ runner fuel 2%nat term initial.

Lemma no_rejected_final (runner : nat → archModel.c ∅) :
  (∀ fuel, runner fuel 2%nat term initial = rejection fuel) →
  ∀ fs, ¬ reaches runner fs.
Proof.
  intros H fs (fuel & pt & Hr). rewrite H in Hr.
  assert (has_final (rejection fuel) = true) by (apply has_final_spec; eauto).
  discriminate.
Qed.

Theorem direct_not_cached : ∃ fs, reaches direct fs ∧ ¬ reaches cached fs.
Proof.
  destruct (direct_reaches 1%nat) as (fs & pt & Hr).
  exists fs. split.
  - exists 3%nat, pt. exact Hr.
  - exact (no_rejected_final cached cached_rejected fs).
Qed.

End DefaultStore.
