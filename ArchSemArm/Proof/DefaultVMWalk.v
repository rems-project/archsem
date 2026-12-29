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

From ASCommon Require Import Options Common CList Exec FMon StateT.
From ArchSemArm Require Import ArmInst VMPromising.
From ArchSemArm.Proof Require Import DefaultVM.
#[local] Open Scope stdpp.

Import VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

(** T0, with translation disabled, stores 0x2003 at address 0. T1
    fetches a NOP through the old root descriptor 0x1003 and its block
    descriptor at 0x1000. The new L1 table has no entry at 0x2000. *)
Definition writer : registerMap :=
  ∅ |> reg_insert _PC 0x3000 |> reg_insert R0 0 |> reg_insert R1 0x2003
    |> reg_insert SCTLR_EL1 0 |> reg_insert CurrentEL 1.
Definition observer : registerMap :=
  ∅ |> reg_insert _PC 0x3004 |> reg_insert SCTLR_EL1 1 |> reg_insert TCR_EL1 0
    |> reg_insert TTBR0_EL1 0 |> reg_insert ID_AA64MMFR1_EL1 0
    |> reg_insert CurrentEL 1.
Definition imem : memoryMap :=
  ∅ |> mem_insert 0 8 0x1003 |> mem_insert 0x1000 8 0x401
    |> mem_insert 0x3000 4 0xf9000001 |> mem_insert 0x3004 4 0xd503201f.
Definition initial : archState 2 :=
  {| archState.regs := [# writer; observer]; archState.memory := imem;
     archState.address_space := PAS_NonSecure |}.
Definition term : terminationCondition 2 := [# [0x3004]; [0x3008]].

Section Settings.
Context (bbm nondet : bool).
Local Notation prom := (VMPromising bbm).
Local Notation isem := (sail_tiny_arm_sem nondet).
Definition event := Ev.Msg (Msg.make 0 0 8 0x2003).
Local Notation state := (PState.t TState.t Ev.t 2).
Definition init := PState.from_archState prom initial.
Definition promised := st ← init; PState.promise prom event st.

Local Notation direct := (VMPromising_exe bbm isem).
Local Notation cached := (VMPromising_pf bbm isem).
Local Notation reference := (uncached prom isem).
Local Notation cold := (recomputed prom isem).

#[local] Instance state_eq_dec : EqDecision (archState 2).
Proof. solve_decision. Defined.

Definition expected : archState 2 :=
  {| archState.regs := [# reg_insert _PC 0x3004 writer; reg_insert _PC 0x3008 observer];
     archState.memory := mem_insert 0 8 0x2003 imem;
     archState.address_space := PAS_NonSecure |}.

Definition finals (rs : listset (archModel.res ∅ 2 term)) :=
  omap (λ r, match r with archModel.Res.FinalState fs _ => Some fs | _ => None end)
    (listset_car rs).

Lemma finals_spec fs rs :
  fs ∈ finals rs ↔ ∃ pt, archModel.Res.FinalState fs pt ∈ rs.
Proof.
  unfold finals. split.
  - intro H. apply list_elem_of_omap in H.
    destruct H as ([s pt|f|err] & Hin & He); try discriminate.
    injection He as ->. exists pt. exact Hin.
  - intros [pt H]. apply list_elem_of_omap.
    exists (archModel.Res.FinalState fs pt). by split.
Qed.

Lemma direct_expected :
  ∃ pt, archModel.Res.FinalState expected pt ∈ direct 3%nat 2%nat term initial.
Proof.
  apply finals_spec.
  apply (bool_decide_eq_true_1 (expected ∈ finals (direct 3%nat 2%nat term initial))).
  destruct bbm, nondet; vm_compute; reflexivity.
Qed.

Definition scheduled :=
  st ← init;
  mret (map (λ '(last, _),
      (bool_decide (PState.events last = [event]), PState.nopromises prom last,
       PState.check_valid_end prom last, bool_decide (PState.to_archState prom last = expected)))
    (Exec.results ((PState.run_tid isem prom 1%fin;; PState.run_tid isem prom 0%fin) st))).

Lemma nop_then_store : scheduled = Ok [(true, true, [], true)].
Proof. unfold scheduled, init. destruct bbm, nondet; vm_compute; reflexivity. Qed.

Definition failure := "Memory read of unmapped bytes at 0x2000".
Definition rejection (fuel : nat) : listset (archModel.res ∅ 2 term) :=
  Listset [archModel.Res.Error
    (if Nat.ltb fuel 2 then "Out of fuel" else failure)].

(** Every budget is covered. The last case leaves the remaining fuel
    symbolic. All three searches fail with the same memory error once
    they have enough fuel to try the translation. *)
Lemma pf_results fuel :
  cached fuel 2%nat term initial = rejection fuel ∧
  cold fuel 2%nat term initial = rejection fuel ∧
  reference fuel 2%nat term initial = rejection fuel.
Proof.
  destruct bbm, nondet, fuel as [|[|[|k]]]; vm_compute; repeat split; reflexivity.
Qed.

Lemma no_final (run : nat → archModel.c ∅) :
  (∀ fuel, run fuel 2%nat term initial = rejection fuel) →
  ∀ fs, ¬ reaches run term initial fs.
Proof.
  intros H fs (fuel & pt & Hr). rewrite H in Hr.
  assert (fs ∈ finals (rejection fuel)) by (apply finals_spec; eauto).
  change (fs ∈ ([] : list (archState 2))) in H0. inversion H0.
Qed.

Theorem separates :
  reaches direct term initial expected ∧ ¬ reaches cached term initial expected ∧
  ¬ reaches cold term initial expected ∧ ¬ reaches reference term initial expected.
Proof.
  split; [exists 3%nat; exact direct_expected|].
  split; [apply no_final; intro f; exact (proj1 (pf_results f))|].
  split; apply no_final; intro f; apply (proj2 (pf_results f)).
Qed.

(** Changing only the presence of the eight-byte descriptor restores
    a successful promise-first execution. *)
Definition present : archState 2 :=
  {| archState.regs := archState.regs initial;
     archState.memory := imem |> mem_insert 0x2000 8 0x401;
     archState.address_space := PAS_NonSecure |}.
Lemma mapped_control :
  length (finals (cached 2%nat 2%nat term present)) = 1%nat.
Proof. destruct bbm, nondet; vm_compute; reflexivity. Qed.

Definition mapped_expected : archState 2 :=
  {| archState.regs := archState.regs expected;
     archState.memory := archState.memory expected |> mem_insert 0x2000 8 0x401;
     archState.address_space := PAS_NonSecure |}.

Definition matches_target (rs : listset (archModel.res ∅ 2 term)) :=
  forallb (λ s, bool_decide (s = mapped_expected)) (finals rs).

Lemma mapped_finals fuel :
  matches_target (direct fuel 2%nat term present) = true ∧
  matches_target (cached fuel 2%nat term present) = true.
Proof.
  destruct bbm, nondet, fuel as [|[|[|[|[|k]]]]]; vm_compute; split; reflexivity.
Qed.

Lemma mapped_reachable :
  reaches direct term present mapped_expected ∧ reaches cached term present mapped_expected.
Proof.
  split; [exists 3%nat|exists 2%nat]; apply finals_spec;
    apply (bool_decide_eq_true_1 _); destruct bbm, nondet; vm_compute; reflexivity.
Qed.

Theorem mapped_equivalence fs :
  reaches direct term present fs ↔ reaches cached term present fs.
Proof.
  assert (Honly : ∀ rs, matches_target rs = true → fs ∈ finals rs → fs = mapped_expected).
  { intros rs Hall Hin. apply list_elem_of_In in Hin.
    unfold matches_target in Hall.
    pose proof (proj1 (List.forallb_forall _ _) Hall fs Hin) as H.
    by apply bool_decide_eq_true in H. }
  split; intros [fuel H].
  - apply finals_spec in H. rewrite (Honly _ (proj1 (mapped_finals fuel)) H).
    apply mapped_reachable.
  - apply finals_spec in H. rewrite (Honly _ (proj2 (mapped_finals fuel)) H).
    apply mapped_reachable.
Qed.

Definition fetch_result (s : result string state) :=
  st ← s;
  let r := PState.run_tid isem prom 1%fin st in
  mret (length (Exec.results r), (Exec.errors r).*2).

Lemma fetch_before : fetch_result init = Ok (1%nat, []).
Proof. unfold fetch_result, init. destruct bbm, nondet; vm_compute; reflexivity. Qed.

Lemma fetch_after : fetch_result promised = Ok (0%nat, [failure]).
Proof. unfold fetch_result, promised, init. destruct bbm, nondet; vm_compute; reflexivity. Qed.

(** Inspect the entries individually. The old translation still exists,
    but sequencing all lookups in the result monad loses it. *)
Definition candidates : result string _ :=
  st ← promised;
  tlb ← othrow "No TLB" (TState.tlb (PState.tstate 1%fin st));
  let mem := PState.events st in
  let paths := TLB.get_fes tlb (TLB.get_global_Ctxts false 3 ++ TLB.get_asid_Ctxts false 3 0) in
  mret (map (λ '(fe, evs), TLB.get_result_from_FE 1 imem mem true 3 fe evs 0 0 1) paths).

Lemma old_path_and_new_error :
  candidates = Ok [Ok [TLB.Result.make 0 [0x1003; 0x401] 0 1 None]; Ok []; Error failure].
Proof.
  unfold candidates, promised, init. destruct bbm; vm_compute;
    repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Qed.

End Settings.
