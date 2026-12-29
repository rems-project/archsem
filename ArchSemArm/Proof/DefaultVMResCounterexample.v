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
From ArchSemArm.Proof Require Import DefaultVM DefaultVMRes DefaultVMChoice
  DefaultVMChoiceSafety DefaultVMChoiceRuns.
#[local] Open Scope stdpp.

#[local] Open Scope nat_scope.

Section Counterexample.
Context (bbm nd : bool).
Local Notation D := (direct bbm nd).
Local Notation P := (cached bbm nd).
Local Notation C := (cold bbm nd).
Local Notation U := (reference bbm nd).

Lemma direct_diagnostics d :
  7 ≤ d → diagnostics (D d) = [failure].
Proof.
  intros H. replace d with (7 + (d - 7)) by lia.
  exact (f_equal snd (direct_all bbm nd (d - 7))).
Qed.

Lemma pf_clean p :
  4 ≤ p → R.no_error (P p) ∧ R.no_error (C p) ∧ R.no_error (U p).
Proof.
  intros H. replace p with (4 + (p - 4)) by lia.
  destruct (pf_all bbm nd (p - 4)) as (Ha & Hb & Hc).
  split; [|split]; apply clean_iff;
    [exact (f_equal snd Ha)|exact (f_equal snd Hb)|exact (f_equal snd Hc)].
Qed.

Lemma direct_complete d : complete (D d) ↔ 7 ≤ d.
Proof.
  split.
  - intro H. destruct (decide (7 ≤ d)) as [Hle|Hlt]; [exact Hle|].
    exfalso. apply (H "Out of fuel"); [by left|].
    apply diagnostics_spec, direct_short. lia.
  - intro H. apply diagnostics_complete. rewrite (direct_diagnostics d H).
    intros msg Hin. apply list_elem_of_singleton in Hin as ->.
    unfold exhausted, failure. intros [E|[E|E]]; discriminate.
Qed.

Lemma cached_complete p : complete (P p) ↔ 4 ≤ p.
Proof.
  split.
  - intro H. destruct (decide (4 ≤ p)) as [Hle|Hlt]; [exact Hle|].
    destruct (pf_short bbm nd p ltac:(lia)) as (msg & Hfuel & Hmsg).
    exfalso. apply (H msg Hfuel). by apply diagnostics_spec.
  - intros Hp. apply clean_complete. exact (proj1 (pf_clean p Hp)).
Qed.

Lemma direct_error d : ¬ R.no_error (D d).
Proof.
  intro H. pose proof (proj1 (direct_complete d) (clean_complete _ H)) as Hd.
  apply clean_iff in H. rewrite (direct_diagnostics d Hd) in H. discriminate.
Qed.

(** All budgets, even when the two runners have different amounts of
    fuel. The only equivalent pairs for this input have PF exhaustion. *)
Theorem equiv_iff_exhausted d p : R.equiv (D d) (P p) ↔ p < 4.
Proof.
  split.
  - intro H. destruct (decide (4 ≤ p)) as [Hp|Hp]; [|lia].
    exfalso. apply (direct_error d).
    apply (proj2 (R.equiv_errors _ _ H)). exact (proj1 (pf_clean p Hp)).
  - intro Hp. apply both_errors; [apply direct_error|].
    intros H. apply clean_complete, cached_complete in H. lia.
Qed.

(** The failed implication goes from PF cleanliness to direct cleanliness.
    The other implication holds vacuously on this input. *)
Theorem error_directions d p :
  4 ≤ p →
  (R.no_error (D d) → R.no_error (P p)) ∧
  ¬ (R.no_error (P p) → R.no_error (D d)).
Proof.
  intros Hp. split; intro H.
  - exact (proj1 (pf_clean p Hp)).
  - apply (direct_error d), H. exact (proj1 (pf_clean p Hp)).
Qed.

Theorem counterexample d p :
  7 ≤ d → 4 ≤ p →
  VMSailNoSelfModifying bbm nd term initial code ∧
  complete (D d) ∧ complete (P p) ∧
  diagnostics (D d) = [failure] ∧ R.no_error (P p) ∧
  ¬ R.equiv (D d) (P p) ∧ ¬ R.equiv (D d) (C p) ∧ ¬ R.equiv (D d) (U p).
Proof.
  intros Hd Hp.
  destruct (pf_clean p Hp) as (Hcached & Hcold & Href).
  split; [apply code_safe|].
  split; [apply direct_complete; assumption|].
  split; [apply cached_complete; assumption|].
  split; [apply direct_diagnostics; assumption|].
  split; [exact Hcached|].
  split; [|split]; intro H; apply (direct_error d);
    apply (proj2 (R.equiv_errors _ _ H)); assumption.
Qed.
End Counterexample.

Theorem not_same_fuel : ¬ SameFuelAgreement.
Proof.
  intro H.
  destruct (H true true 2 term initial code (code_safe true true)) as [k Hk].
  pose proof (Hk (7 + k) ltac:(lia)) as He.
  apply (proj1 (equiv_iff_exhausted true true _ _)) in He. lia.
Qed.

Theorem not_eventual : ¬ Agreement.
Proof.
  intro H. apply not_same_fuel. intros b nd n halt ms region Hsafe.
  destruct (H b nd n halt ms region Hsafe) as [k Hk].
  exists k. intros f Hf. exact (Hk f f Hf Hf).
Qed.

Theorem not_completed : ¬ CompletedAgreement.
Proof.
  intro H.
  pose proof (H true true 2 term initial code (code_safe true true) 7 4
    (proj2 (direct_complete true true 7) ltac:(lia))
    (proj2 (cached_complete true true 4) ltac:(lia))) as He.
  apply (proj1 (equiv_iff_exhausted true true 7 4)) in He. lia.
Qed.
