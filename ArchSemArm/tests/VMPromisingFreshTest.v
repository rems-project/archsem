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

(** Fresh events in the direct Sail VM runner. *)
From ASCommon Require Import Options Common CList Exec FMon StateT.
From ArchSemArm Require Import ArmInst VMPromising.
#[local] Open Scope stdpp.

Module FreshEvents.
Import VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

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
  map (λ tid, BBM.check imem (PState.events st) (PState.tstate tid st)) [0%fin; 1%fin].

Definition execute (start : result string state) :=
  s ← start;
  mret (map (λ '(next, _),
    (bool_decide (PState.events next = [event]), PState.nopromises prom next, bbms next))
    (Exec.results (PState.run_tid isem prom 0%fin s))).

Example fresh_store : execute init = Ok [(true, true, [Ok false; Ok true])].
Proof. vm_compute. reflexivity. Qed.

Example fulfilled_store : execute promised = execute init.
Proof. vm_compute. reflexivity. Qed.

(** An error on the promise branch must not mask a successful direct branch.
    Check for final states and BBM errors independently at every fuel. *)
Definition outcomes (rs : listset (archModel.res ∅ 2 term)) :=
  (existsb (λ r, match r with
     | archModel.Res.FinalState _ _ => true
     | _ => false
     end) (listset_car rs),
   existsb (λ r, match r with
     | archModel.Res.Error msg => bool_decide (msg = "BBM violation detected")
     | _ => false
     end) (listset_car rs)).

Lemma store_outcomes bbm nondet fuel :
  let sem := sail_tiny_arm_sem nondet in
  let expected := (negb bbm && (2 <=? fuel)%nat, bbm && (2 <=? fuel)%nat) in
  outcomes (VMPromising_exe bbm sem fuel 2%nat term initial) = expected ∧
  outcomes (VMPromising_pf bbm sem fuel 2%nat term initial) = expected.
Proof. destruct bbm, nondet, fuel as [|[|[|[|k]]]]; vm_compute; split; reflexivity. Qed.

(** Compare the final architectural states as well as their existence.
    The direct runner can produce the same state on two distinct paths. *)
#[local] Instance state_eq_dec : EqDecision (archState 2).
Proof. solve_decision. Defined.

Definition final_states (rs : listset (archModel.res ∅ 2 term)) :=
  remove_dups (omap (λ r, match r with
    | archModel.Res.FinalState fs _ => Some fs
    | _ => None
    end) (listset_car rs)).

Lemma store_final_states bbm nondet fuel :
  let sem := sail_tiny_arm_sem nondet in
  final_states (VMPromising_exe bbm sem fuel 2%nat term initial) =
  final_states (VMPromising_pf bbm sem fuel 2%nat term initial).
Proof.
  apply (bool_decide_eq_true_1 (@eq (list (archState 2)) _ _)).
  destruct bbm, nondet, fuel as [|[|[|[|k]]]]; vm_compute; reflexivity.
Qed.

(** A single VMALLE1IS produces one event per recipient. The memory is
    newest first. Each TLB must only record its own invalidation and refill
    at that event's timestamp, even when some events were promised. *)
Module Broadcast.
  Definition regs := observer |> reg_insert _PC 0x3000 |> reg_insert R0 0.
  Definition initial3 (opcode : bv 32) : archState 3 :=
    {| archState.regs := [# regs; regs; regs];
       archState.memory := imem |> mem_insert 0x3000 4 opcode;
       archState.address_space := PAS_NonSecure |}.
  Definition term3 : terminationCondition 3 := [# [0x3004]; [0x3004]; [0x3004]].
  Definition root := TLB.FE.make0 false 0 0 0 0x1003.
  Definition history (ts : TState.t) :=
    if TState.tlb ts is Some cache then TLB.vatlb cache !! root else None.
  Definition run opcode (recipients : list nat) : result string _ :=
    start ← PState.from_archState prom (initial3 opcode);
    '(st, valid) ← foldlM (λ '(st, valid) recipient,
      let ev := Ev.Tlbi (TLBI.All 0) recipient 0 in
      let choices := CPState.promise_select_tid isem prom term3 2 st 0%fin in
      next ← PState.promise prom ev st;
      mret (next, valid && bool_decide (ev ∈ Exec.results choices)))
      (start, true) recipients;
    mret (valid, map (λ '(next, _),
      (omap Ev.get_tlbi_recipient (PState.events next), PState.nopromises prom next,
       map (λ t, history (PState.tstate t next)) [0%fin; 1%fin; 2%fin]))
      (Exec.results (PState.run_tid isem prom 0%fin st))).

  Definition vmalle1is := run 0xd508831f.
  Definition vae1 := run 0xd5088720.
  Definition at_time time := Some
    [(TLB.Entry.Load, time); (TLB.Entry.Tlbi 0, time); (TLB.Entry.Load, 0%nat)].
  Definition untouched := Some [(TLB.Entry.Load, 0%nat)].

  Example broadcast :
    vmalle1is [] = Ok (true, [([2%nat; 1%nat; 0%nat], true,
      [at_time 1%nat; at_time 2%nat; at_time 3%nat])]).
  Proof. vm_compute. reflexivity. Qed.

  Example fulfilled_broadcast : vmalle1is [0%nat; 1%nat; 2%nat] = vmalle1is [].
  Proof. vm_compute. reflexivity. Qed.

  (** Fresh events for 0 and 2 bracket the fulfillment for 1. *)
  Example partial_broadcast :
    vmalle1is [1%nat] = Ok (true, [([2%nat; 0%nat; 1%nat], true,
      [at_time 2%nat; at_time 1%nat; at_time 3%nat])]).
  Proof. vm_compute. reflexivity. Qed.

  Example non_shareable : vae1 [] = Ok (true,
    [([0%nat], true, [at_time 1%nat; untouched; untouched])]).
  Proof. vm_compute. reflexivity. Qed.

  (** Exercise the delivery helper with three events for one observer.
      Only the second invalidation may refill from the new root descriptor. *)
  Definition change_root : result string _ :=
    st ← init;
    let mem := [Ev.Tlbi (TLBI.All 0) 1 1; Ev.Msg (Msg.make 0 0 8 0x2003);
                Ev.Tlbi (TLBI.All 0) 1 0] in
    states ← PState.broadcast_fresh prom 0%fin imem 3 mem (PState.tstates st);
    let ts := states !!! 1%fin in
    mret (history ts, if TState.tlb ts is Some cache then
      TLB.vatlb cache !! TLB.FE.make0 false 0 0 0 0x2003 else None).

  Example history_at_each_event : change_root = Ok
    (Some [(TLB.Entry.Tlbi 0, 3%nat); (TLB.Entry.Load, 1%nat);
           (TLB.Entry.Tlbi 0, 1%nat); (TLB.Entry.Load, 0%nat)],
     Some [(TLB.Entry.Load, 3%nat); (TLB.Entry.Tlbi 0, 3%nat); (TLB.Entry.Load, 2%nat)]).
  Proof. vm_compute. reflexivity. Qed.
End Broadcast.
End FreshEvents.
