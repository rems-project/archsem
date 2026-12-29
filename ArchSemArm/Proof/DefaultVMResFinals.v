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
From ArchSemArm.Proof Require Import DefaultVMWalk DefaultVMRes DefaultVMChoice
  DefaultVMChoiceRuns.
#[local] Open Scope stdpp.

Import VMPromising.
#[local] Open Scope nat_scope.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

#[local] Existing Instance DefaultVMWalk.state_eq_dec.
Definition states (rs : listset (archModel.res ∅ 2 term)) :=
  remove_dups (omap (λ r, match r with R.FinalState fs _ => Some fs | _ => None end)
    (listset_car rs)).

Definition compare_states (a b : list (archState 2)) :=
  forallb (λ fs, bool_decide (fs ∈ b)) a && forallb (λ fs, bool_decide (fs ∈ a)) b.

Lemma member_states (rs : listset (archModel.res ∅ 2 term)) fs pt :
  fs ∈ states rs ↔ R.FinalState fs pt ∈ rs.
Proof.
  unfold states. split.
  - intro Hin. apply elem_of_remove_dups, list_elem_of_omap in Hin.
    destruct Hin as ([fs' q|[]|err] & H & E); [|discriminate].
    injection E as ->. replace q with pt in H by apply proof_irrelevance. exact H.
  - intro H. apply elem_of_remove_dups, list_elem_of_omap.
    exists (R.FinalState fs pt). by split.
Qed.

Lemma normal_sets (a b : listset (archModel.res ∅ 2 term)) :
  compare_states (states a) (states b) = true →
  R.finalStates a ≡ R.finalStates b.
Proof.
  unfold compare_states. intro H. apply andb_true_iff in H as [Hab Hba].
  intros [fs pt]. set_unfold. cbn.
  split; intro Hin.
  - apply (proj1 (member_states _ _ _)).
    apply (proj2 (member_states _ _ _)) in Hin.
    apply list_elem_of_In in Hin. pose proof (proj1 (List.forallb_forall _ _) Hab fs Hin) as H.
    by apply bool_decide_eq_true in H.
  - apply (proj1 (member_states _ _ _)).
    apply (proj2 (member_states _ _ _)) in Hin.
    apply list_elem_of_In in Hin. pose proof (proj1 (List.forallb_forall _ _) Hba fs Hin) as H.
    by apply bool_decide_eq_true in H.
Qed.

(** The discrepancy in this example is confined to error reporting.
    Use a fixed completed PF run as the common reference, so that the
    two budgets stay independent. *)
Lemma direct_normal bbm nd k :
  R.finalStates (direct bbm nd (7 + k)) ≡ R.finalStates (cached bbm nd 4).
Proof. apply normal_sets. destruct bbm, nd; vm_compute; reflexivity. Qed.

Lemma pf_normal bbm nd k :
  R.finalStates (cached bbm nd (4 + k)) ≡ R.finalStates (cached bbm nd 4).
Proof. apply normal_sets. destruct bbm, nd, k as [|k]; vm_compute; reflexivity. Qed.

Theorem same_normal_results bbm nd d p :
  7 ≤ d → 4 ≤ p →
  let a := direct bbm nd d in
  let b := cached bbm nd p in
  R.finalStates a ≡ R.finalStates b ∧ R.flags a ≡ R.flags b.
Proof.
  intros Hd Hp. replace d with (7 + (d - 7)) by lia. replace p with (4 + (p - 4)) by lia.
  split.
  - intro fs. exact (iff_trans (direct_normal bbm nd (d - 7) fs)
      (iff_sym (pf_normal bbm nd (p - 4) fs))).
  - intros [].
Qed.
