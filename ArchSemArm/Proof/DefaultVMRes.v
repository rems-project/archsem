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
From ArchSemArm.Proof Require Import DefaultVM DefaultVMWalk.
#[local] Open Scope stdpp.

#[local] Open Scope nat_scope.

Module R := archModel.Res.

Section Observations.
Context {n : nat} {term : terminationCondition n}.
Local Notation results := (listset (archModel.res ∅ n term)).

(** Exactly the three fuel diagnostics in opModel.run,
    CPState.promise_select_tid and the promise-first transition. *)
Definition exhausted (msg : string) :=
  msg = "Out of fuel" ∨ msg = "out of fuel" ∨
  msg = "Promise first: out of fuel in enumeration".

Definition complete (rs : results) :=
  ∀ msg, exhausted msg → R.Error msg ∉ rs.

Definition diagnostics (rs : results) :=
  remove_dups (omap (λ r, match r with R.Error msg => Some msg | _ => None end)
    (listset_car rs)).

Lemma diagnostics_spec (rs : results) msg :
  msg ∈ diagnostics rs ↔ R.Error msg ∈ rs.
Proof.
  unfold diagnostics. split.
  - intro Hin. apply elem_of_remove_dups, list_elem_of_omap in Hin.
    destruct Hin as ([fs pt|flag|err] & Hr & H); try discriminate.
    injection H as ->. exact Hr.
  - intro H. apply elem_of_remove_dups, list_elem_of_omap. exists (R.Error msg). by split.
Qed.

Lemma clean_iff (rs : results) : R.no_error rs ↔ diagnostics rs = [].
Proof.
  split.
  - intro H. apply elem_of_nil_inv. intros msg Hin.
    apply diagnostics_spec in Hin. assert (msg ∈ R.errors rs) by (set_unfold; exact Hin).
    specialize (H msg H0). set_solver.
  - intros H msg Hin. set_unfold in Hin. apply diagnostics_spec in Hin. rewrite H in Hin.
    inversion Hin.
Qed.

Lemma diagnostics_complete (rs : results) :
  (∀ msg, msg ∈ diagnostics rs → ¬ exhausted msg) → complete rs.
Proof. intros H msg Hm Hin. apply (H msg); [apply diagnostics_spec|]; assumption. Qed.

Lemma clean_complete (rs : results) : R.no_error rs → complete rs.
Proof.
  intros H. apply clean_iff in H. apply diagnostics_complete. rewrite H. set_solver.
Qed.

(** Includes both no-error implications. Whenever neither side has an
    error the entire final-state and flag sets must agree. *)
Theorem equiv_spec (a b : results) :
  R.equiv a b ↔
    (R.no_error a ↔ R.no_error b) ∧
    (R.no_error a → R.no_error b →
      R.finalStates a ≡ R.finalStates b ∧ R.flags a ≡ R.flags b).
Proof.
  split.
  - intro Heq. split; [exact (R.equiv_errors a b Heq)|].
    intros Ha Hb. destruct Heq as [Hab Hba].
    destruct (Hab Hb) as (Hf & Hg & _). destruct (Hba Ha) as (Hf' & Hg' & _).
    split; intro x; split; [apply Hf|apply Hf'|apply Hg|apply Hg'].
  - intros [[Hab Hba] H]. split.
    + intros Hb. pose proof (Hba Hb) as Ha. destruct (H Ha Hb) as [Hf Hg].
      split; [intros x; apply (proj1 (Hf x))|]. split; [intros y; apply (proj1 (Hg y))|exact Ha].
    + intros Ha. pose proof (Hab Ha) as Hb. destruct (H Ha Hb) as [Hf Hg].
      split; [intros x; apply (proj2 (Hf x))|]. split; [intros y; apply (proj2 (Hg y))|exact Hb].
Qed.

Lemma both_errors (a b : results) :
  ¬ R.no_error a → ¬ R.no_error b → R.equiv a b.
Proof. intros Ha Hb. split; intros H; contradiction. Qed.

Lemma same_results (a b : results) : a ≡ b → R.equiv a b.
Proof.
  intros E. unfold R.equiv, R.weaker, R.no_error. set_solver.
Qed.
End Observations.

Definition Agreement :=
  ∀ bbm nd n (term : terminationCondition n) init code,
    VMSailNoSelfModifying bbm nd term init code →
    ∃ threshold, ∀ d p, threshold ≤ d → threshold ≤ p →
      R.equiv (VMPromising_exe bbm (sail_tiny_arm_sem nd) d n term init)
        (VMPromising_pf bbm (sail_tiny_arm_sem nd) p n term init).

Definition SameFuelAgreement :=
  ∀ bbm nd n (term : terminationCondition n) init code,
    VMSailNoSelfModifying bbm nd term init code →
    ∃ threshold, ∀ f, threshold ≤ f →
      R.equiv (VMPromising_exe bbm (sail_tiny_arm_sem nd) f n term init)
        (VMPromising_pf bbm (sail_tiny_arm_sem nd) f n term init).

Definition CompletedAgreement :=
  ∀ bbm nd n (term : terminationCondition n) init code,
    VMSailNoSelfModifying bbm nd term init code →
    ∀ d p,
    let a := VMPromising_exe bbm (sail_tiny_arm_sem nd) d n term init in
    let b := VMPromising_pf bbm (sail_tiny_arm_sem nd) p n term init in
    complete a → complete b → R.equiv a b.

(** Reclassify the previous final-state examples under the repository's
    error-aware equivalence, using independent direct and PF budgets. *)
Section Controls.
Context (bbm nd : bool).
Local Notation D := (VMPromising_exe bbm (sail_tiny_arm_sem nd)).
Local Notation P := (VMPromising_pf bbm (sail_tiny_arm_sem nd)).

Lemma walk_errors d p :
  diagnostics (D (4 + d) 2 term initial) = [failure] ∧
  diagnostics (P (2 + p) 2 term initial) = [failure].
Proof.
  destruct bbm, nd, d as [|d], p as [|p]; vm_compute; split; reflexivity.
Qed.

Theorem walk_equiv d p :
  4 ≤ d → 2 ≤ p →
  let a := D d 2 term initial in
  let b := P p 2 term initial in
  complete a ∧ complete b ∧ ¬ R.no_error a ∧ ¬ R.no_error b ∧ R.equiv a b.
Proof.
  intros Hd Hp.
  replace d with (4 + (d - 4)) by lia. replace p with (2 + (p - 2)) by lia.
  destruct (walk_errors (d - 4) (p - 2)) as [Ha Hb].
  cbn beta zeta.
  split; [|split].
  1,2: apply diagnostics_complete; first [rewrite Ha|rewrite Hb];
    intros msg H; apply list_elem_of_singleton in H as ->;
    unfold exhausted, failure; intros [H|[H|H]]; discriminate.
  split; [|split; [|apply both_errors]]; intro H; apply clean_iff in H; congruence.
Qed.

Lemma mapped_results d p :
  let a := D (4 + d) 2 term present in
  let b := P (2 + p) 2 term present in
  diagnostics a = [] ∧ diagnostics b = [] ∧
  is_emptyb (finals a) = false ∧ is_emptyb (finals b) = false.
Proof.
  destruct bbm, nd, d as [|d], p as [|p]; vm_compute; repeat split; reflexivity.
Qed.

(** Compare full results including the termination proof. *)
Lemma unique_final (rs : listset (archModel.res ∅ 2 term)) :
  diagnostics rs = [] → is_emptyb (finals rs) = false → matches_target rs = true →
  ∀ x, x ∈ rs ↔ ∃ pt, x = R.FinalState mapped_expected pt.
Proof.
  intros Hdiag Hnz Hall x.
  assert (Honly : ∀ fs, fs ∈ finals rs → fs = mapped_expected).
  { intros fs Hin. unfold matches_target in Hall. apply list_elem_of_In in Hin.
    pose proof (proj1 (List.forallb_forall _ _) Hall fs Hin) as H.
    by apply bool_decide_eq_true in H. }
  split.
  - destruct x as [fs pt|[]|err].
    + intro H. assert (fs = mapped_expected) by (apply Honly, finals_spec; eauto).
      subst fs. eauto.
    + intro H. apply diagnostics_spec in H. rewrite Hdiag in H. inversion H.
  - intros [pt ->].
    destruct (finals rs) as [|fs tail] eqn:Hs; [discriminate|].
    assert (H : fs ∈ finals rs) by (rewrite Hs; left).
    assert (fs = mapped_expected) by (apply Honly; left). subst fs.
    apply finals_spec in H as [q Hq].
    replace pt with q by apply proof_irrelevance. exact Hq.
Qed.

Theorem mapped_equiv d p :
  4 ≤ d → 2 ≤ p →
  let a := D d 2 term present in
  let b := P p 2 term present in
  R.no_error a ∧ R.no_error b ∧ R.equiv a b.
Proof.
  intros Hd Hp.
  replace d with (4 + (d - 4)) by lia. replace p with (2 + (p - 2)) by lia.
  destruct (mapped_results (d - 4) (p - 2)) as (Ha & Hb & Hna & Hnb).
  cbn beta zeta. split; [apply clean_iff; exact Ha|].
  split; [apply clean_iff; exact Hb|].
  apply same_results. intro x.
  pose proof (proj1 (mapped_finals bbm nd (4 + (d - 4)))) as Ma.
  pose proof (proj2 (mapped_finals bbm nd (2 + (p - 2)))) as Mb.
  exact (iff_trans (unique_final _ Ha Hna Ma x)
    (iff_sym (unique_final _ Hb Hnb Mb x))).
Qed.
End Controls.
