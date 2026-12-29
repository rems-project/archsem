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
From ArchSemArm.Proof Require Import DefaultVM DefaultVMChoice DefaultVMChoiceRuns
  DefaultVMRes DefaultVMResFinals DefaultVMIdentity DefaultVMIdentityDirect
  DefaultVMIdentityPF DefaultVMIdentityShort DefaultVMIdentitySafety.
#[local] Open Scope stdpp.
#[local] Open Scope bv.

(** The two normal results are determined by the value of the LDR.
    In both results the selector contains 2. Only one descriptor byte
    has changed, and all other registers retain their initial values. *)
Definition target l x desc : archState 2 :=
  {| archState.regs :=
       [# writer |> reg_insert R0 x |> reg_insert _PC 0x3008;
          reader |> reg_insert _PC 0x3018];
     archState.memory :=
       archState.memory (initial_for l) |> mem_insert 0x5000 8 2 |> mem_insert 0 8 desc;
     archState.address_space := PAS_NonSecure |}.

Definition expected l := [target l 1 0x2003; target l 2 0x201003].

#[local] Open Scope nat_scope.
Lemma targets b nd l :
  compare_states (states (P b nd (initial_for l) 4)) (expected l) = true.
Proof. destruct b, l; vm_compute; reflexivity. Qed.

Definition exact_states l (rs : listset (archModel.res ∅ 2 term)) :=
  (∀ fs pt, R.FinalState fs pt ∈ rs ↔ fs ∈ expected l) ∧
  (∀ fs, fs ∈ expected l → ∃ pt, R.FinalState fs pt ∈ rs).

Lemma concrete b nd l :
  exact_states l (P b nd (initial_for l) 4).
Proof.
  pose proof (targets b nd l) as H. unfold compare_states in H.
  apply andb_true_iff in H as [Hf Hb].
  set (rs := P b nd (initial_for l) 4) in *.
  assert (He : ∀ fs, fs ∈ states rs ↔ fs ∈ expected l).
  { intro fs. split; intro H.
    - apply list_elem_of_In in H. apply (proj1 (List.forallb_forall _ _) Hf fs) in H.
      by apply bool_decide_eq_true in H.
    - apply list_elem_of_In in H. apply (proj1 (List.forallb_forall _ _) Hb fs) in H.
      by apply bool_decide_eq_true in H. }
  split.
  - intros fs pt. exact (iff_trans (iff_sym (member_states rs fs pt)) (He fs)).
  - intros fs H. apply (proj2 (He fs)) in H. unfold states in H.
    apply elem_of_remove_dups, list_elem_of_omap in H.
    destruct H as ([s pt|flag|err] & Hr & Eq); try discriminate.
    injection Eq as ->. eauto.
Qed.

Section Compare.
Context (b nd : bool) (l : layout).
Local Notation ms := (initial_for l).
Local Notation results := (listset (archModel.res ∅ 2 term)).
Local Notation baseline := (P b nd ms 4).

Definition observed (rs : results) (errs : list string) :=
  diagnostics rs = errs ∧ exact_states l rs ∧
  R.finalStates rs ≡ R.finalStates baseline ∧ R.flags rs ≡ R.flags baseline.

Lemma observe_summary (rs : results) count errs :
  summary b nd l rs = ((count, errs), 2, true) → observed rs errs.
Proof.
  unfold summary, digest. intros H. injection H as _ He _ Hs.
  apply normal_sets in Hs. destruct (concrete b nd l) as [Hif Hex].
  split; [exact He|]. split; [|split; [exact Hs|intros []]].
  assert (Hm : ∀ fs pt, R.FinalState fs pt ∈ rs ↔ R.FinalState fs pt ∈ baseline).
  { intros fs pt. specialize (Hs (existT fs pt)). set_unfold in Hs. exact Hs. }
  split.
  - intros fs pt. exact (iff_trans (Hm fs pt) (Hif fs pt)).
  - intros fs Hin. destruct (Hex fs Hin) as [pt Hp].
    exists pt. exact (proj2 (Hm fs pt) Hp).
Qed.

Lemma direct_observed d :
  7 ≤ d → observed (D b nd ms d) (direct_errors l).
Proof.
  intros H. replace d with (7 + (d - 7)) by lia.
  eapply observe_summary. exact (direct_all b nd l (d - 7)).
Qed.

Lemma pf_observed p :
  4 ≤ p →
  observed (P b nd ms p) [] ∧ observed (C b nd ms p) [] ∧ observed (U b nd ms p) [].
Proof.
  intros H. replace p with (4 + (p - 4)) by lia.
  destruct (pf_all b nd l (p - 4)) as (Hp & Hc & Hu).
  split; [|split]; eapply observe_summary; eassumption.
Qed.

Lemma direct_done d :
  7 ≤ d → complete (D b nd ms d).
Proof.
  intros Hd. apply diagnostics_complete. rewrite (proj1 (direct_observed d Hd)).
  destruct l; cbn [direct_errors]; intros msg Hin; [|inversion Hin|];
    apply list_elem_of_singleton in Hin as ->; unfold exhausted, failure;
    intros [E|[E|E]]; discriminate.
Qed.

Lemma pf_clean p :
  4 ≤ p → R.no_error (P b nd ms p) ∧ R.no_error (C b nd ms p) ∧ R.no_error (U b nd ms p).
Proof.
  intros Hp. destruct (pf_observed p Hp) as (Ha & Hb & Hc).
  split; [|split]; apply clean_iff; [exact (proj1 Ha)|exact (proj1 Hb)|exact (proj1 Hc)].
Qed.

Lemma classify (a c : results) :
  observed a (direct_errors l) → observed c [] →
  (R.no_error a ↔ l = Mapped) ∧ R.no_error c ∧
  R.finalStates a ≡ R.finalStates c ∧ R.flags a ≡ R.flags c ∧
  (R.equiv a c ↔ l = Mapped).
Proof.
  intros (Ha & _ & Fa & Ga) (Hc & _ & Fc & Gc).
  assert (Hclean : R.no_error a ↔ l = Mapped).
  { eapply iff_trans; [apply clean_iff|]. rewrite Ha.
    destruct l; cbn [direct_errors]; split; congruence. }
  apply clean_iff in Hc.
  assert (F : R.finalStates a ≡ R.finalStates c).
  { intro x. exact (iff_trans (Fa x) (iff_sym (Fc x))). }
  assert (G : R.flags a ≡ R.flags c).
  { intro x. exact (iff_trans (Ga x) (iff_sym (Gc x))). }
  split; [exact Hclean|]. split; [exact Hc|]. split; [exact F|]. split; [exact G|].
  split.
  - intro E. exact (proj1 Hclean (proj2 (R.equiv_errors a c E) Hc)).
  - intro E. apply equiv_spec. split.
    + split; [intros _; exact Hc|intros _; exact (proj2 Hclean E)].
    + intros _ _. by split.
Qed.

Theorem completed d p :
  7 ≤ d → 4 ≤ p →
  let a := D b nd ms d in
  let c := P b nd ms p in
  complete a ∧ complete c ∧
  diagnostics a = direct_errors l ∧ R.no_error c ∧
  exact_states l a ∧ exact_states l c ∧
  R.finalStates a ≡ R.finalStates c ∧ R.flags a ≡ R.flags c ∧
  (R.equiv a c ↔ l = Mapped) ∧
  (R.equiv a (C b nd ms p) ↔ l = Mapped) ∧
  (R.equiv a (U b nd ms p) ↔ l = Mapped).
Proof.
  intros Hd Hp. cbn beta zeta.
  pose proof (direct_observed d Hd) as Da.
  destruct (pf_observed p Hp) as (Pa & Ca & Ua).
  destruct (classify _ _ Da Pa) as (_ & Hclean & F & G & E).
  split; [exact (direct_done d Hd)|]. split; [exact (clean_complete _ Hclean)|].
  split; [exact (proj1 Da)|]. split; [exact Hclean|].
  split; [exact (proj1 (proj2 Da))|]. split; [exact (proj1 (proj2 Pa))|].
  split; [exact F|]. split; [exact G|]. split; [exact E|].
  destruct (classify _ _ Da Ca) as (_ & _ & _ & _ & Ec).
  destruct (classify _ _ Da Ua) as (_ & _ & _ & _ & Eu).
  by split.
Qed.

Theorem complete_iff d p :
  (complete (D b nd ms d) ↔ 7 ≤ d) ∧ (complete (P b nd ms p) ↔ 4 ≤ p).
Proof.
  split; split.
  - intro H. destruct (decide (7 ≤ d)) as [Hd|Hd]; [assumption|].
    exfalso. apply (H "Out of fuel"); [by left|].
    apply diagnostics_spec, direct_short. lia.
  - apply direct_done.
  - intro H. destruct (decide (4 ≤ p)) as [Hp|Hp]; [assumption|].
    destruct (pf_short b nd l p ltac:(lia)) as (msg & Hfuel & Hin).
    exfalso. apply (H msg Hfuel). by apply diagnostics_spec.
  - intro H. exact (clean_complete _ (proj1 (pf_clean p H))).
Qed.

(** For the two failing layouts, every direct budget reports an error.
    For the mapped control both runners are clean exactly at completion. *)
Theorem all_budgets d p :
  R.equiv (D b nd ms d) (P b nd ms p) ↔
    (p < 4 ∧ (d < 7 ∨ l ≠ Mapped)) ∨ (7 ≤ d ∧ 4 ≤ p ∧ l = Mapped).
Proof.
  destruct (complete_iff d p) as [Hd Hp].
  destruct (decide (7 ≤ d)) as [D7|D7], (decide (4 ≤ p)) as [P4|P4].
  - destruct (completed d p D7 P4) as (_ & _ & _ & _ & _ & _ & _ & _ & E & _).
    split; [intro H; right; repeat split; [lia|lia|by apply E]|].
    intros [[H _]|[_ [_ H]]]; [lia|by apply E].
  - pose proof (proj1 (direct_observed d D7)) as He.
    assert (Hpe : ¬ R.no_error (P b nd ms p)) by (intro H; apply P4, Hp, clean_complete, H).
    split.
    + intro H. left. split; [lia|right]. intro Hl.
      apply Hpe. apply (proj1 (R.equiv_errors _ _ H)), clean_iff. by rewrite He, Hl.
    + intros [[_ [H|H]]|[_ [H _]]]; [lia| |lia].
      apply both_errors; [|exact Hpe]. intro Ha. apply clean_iff in Ha.
      rewrite He in Ha. destruct l; cbn [direct_errors] in Ha; congruence.
  - split.
    + intro H. exfalso. apply D7, Hd, clean_complete.
      exact (proj2 (R.equiv_errors _ _ H) (proj1 (pf_clean p P4))).
    + intros [[H _]|[H _]]; lia.
  - split; [intro; left; split; [lia|left; lia]|].
    intros _. apply both_errors; intro H;
      [apply D7, Hd, clean_complete, H|apply P4, Hp, clean_complete, H].
Qed.
End Compare.

(** A counterexample for all sufficient independent budgets in each of
    the four BBM and Sail nondeterminism configurations. *)
Theorem counterexample b nd d p :
  7 ≤ d → 4 ≤ p →
  let a := VMPromising_exe b (sail_tiny_arm_sem nd) d 2 term both in
  let c := VMPromising_pf b (sail_tiny_arm_sem nd) p 2 term both in
  VMSailNoSelfModifying b nd term both code ∧ complete a ∧ complete c ∧
  diagnostics a = [failure] ∧ R.no_error c ∧
  R.finalStates a ≡ R.finalStates c ∧ R.flags a ≡ R.flags c ∧ ¬ R.equiv a c.
Proof.
  intros Hd Hp. cbn beta zeta.
  destruct (completed b nd Missing d p Hd Hp)
    as (Ha & Hc & Herr & Hclean & _ & _ & F & G & E & _).
  split; [exact (code_safe b nd Missing)|].
  split; [exact Ha|]. split; [exact Hc|]. split; [exact Herr|].
  split; [exact Hclean|]. split; [exact F|]. split; [exact G|].
  intro H. discriminate (proj1 E H).
Qed.

Theorem no_threshold b nd :
  ¬ ∃ t, ∀ f, t ≤ f → R.equiv (D b nd both f) (P b nd both f).
Proof.
  intros [t H]. specialize (H (7 + t) ltac:(lia)).
  apply (proj1 (all_budgets b nd Missing _ _)) in H.
  destruct H as [[H _]|[_ [_ H]]]; [lia|discriminate].
Qed.

Theorem no_independent_threshold b nd :
  ¬ ∃ td tp, ∀ d p, td ≤ d → tp ≤ p →
    R.equiv (D b nd both d) (P b nd both p).
Proof.
  intros (td & tp & H). apply (no_threshold b nd).
  exists (td + tp). intros f Hf. apply H; lia.
Qed.
