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
  DefaultVMFacts DefaultVMChoiceSafety DefaultVMIdentity.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

Import VMPromising.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

(** Reuse the instruction and search checkers for the same program with
    different initial page tables. Exhausting the checker depth fails. *)
Section Prefixes.
Context (b nd : bool).
Local Notation prom := (VMPromising b).
Local Notation isem := (sail_tiny_arm_sem nd).

(** Terminal states have no further instruction or promise step. Check
    their thread enumerations too. Final validation cannot add a prefix. *)
Fixpoint prefixes (depth : nat) (s : PState.t TState.t Ev.t 2) : bool :=
  match depth with
  | O => false
  | S k =>
      node_ok b nd s &&
      if decide (CPState.terminated prom term s) then true
      else forallb (λ '(t, _), prefixes k t)
        (Exec.results (CPState.run_step isem prom term 2 s))
  end.
End Prefixes.

Definition checked_input b nd ms :=
  match PState.from_archState (VMPromising b) ms with
  | Ok s => prefixes b nd 7 s
  | Error _ => false
  end.

Section Safety.
Context (b nd : bool) (ms : archState 2).
Local Notation prom := (VMPromising b).
Local Notation isem := (sail_tiny_arm_sem nd).

Lemma nodes pf s :
  checked_input b nd ms = true →
  PromiseFirstReachable prom isem term ms pf s →
  node_ok b nd s = true.
Proof.
  intros Hroot Hreach.
  assert (∃ k, prefixes b nd k s = true) as [[|k] Hk].
  { induction Hreach as [s Hi|f s t Hr [k IH] Hstep].
    - exists 7. unfold checked_input in Hroot. by rewrite Hi in Hroot.
    - destruct k as [|k]; [discriminate|].
      cbn [prefixes] in IH. apply andb_true_iff in IH as [Hnode Hnext].
      assert (H : Exec.elem_of_results (t, None) (CPState.run_transition isem prom term 2 s)).
      { destruct pf; [eapply reference_budget|eapply direct_budget]; eassumption. }
      unfold CPState.run_transition in H.
      apply elem_of_bind_elim in H as (? & ? & Hg & H).
      apply elem_of_mGet_inv in Hg as [-> ->].
      destruct (decide (CPState.terminated prom term s)).
      { apply elem_of_bind_elim in H as (? & ? & _ & H).
        apply elem_of_mret_inv in H as [_ H]. discriminate. }
      apply elem_of_bind_elim in H as (mid & [] & Hrun & H).
      apply elem_of_mret_inv in H as [-> _].
      exists k. exact (checked _ _ (mid, ()) Hnext Hrun). }
  - discriminate.
  - cbn [prefixes] in Hk. by apply andb_true_iff in Hk as [Hk _].
Qed.

Lemma checked_code :
  checked_input b nd ms = true → VMSailNoSelfModifying b nd term ms code.
Proof.
  intro Hroot.
  assert (Hpre : ∀ tid m p mon, SailThreadPrefix prom nd term ms tid m p mon →
    ∃ k, instruction_ok b tid m (program_ok b nd tid m k) p mon = true).
  { intros tid m p mon H. induction H as
      [pf s Hr Hnot | m p p' out k ret pre H [d IH] Hstep |
       m p n k i H [d IH] | m p H [d IH] Hnot].
    - pose proof (checked_tid b nd s tid (nodes pf s Hroot Hr)) as H.
      apply andb_true_iff in H as [_ H]. rewrite Hnot in H. exists 1. exact H.
    - exists d. cbn [instruction_ok] in IH.
      apply andb_true_iff in IH as [_ Hnext]. apply andb_true_iff in Hnext as [_ Hnext].
      exact (checked _ _ (p', (ret, pre)) Hnext Hstep).
    - exists d. cbn [instruction_ok] in IH. apply andb_true_iff in IH as [_ Hnext].
      exact (checked _ _ i Hnext (elem_of_enum i)).
    - cbn [instruction_ok] in IH. apply andb_true_iff in IH as [_ Hend].
      rewrite Hnot in Hend. destruct d as [|d]; [discriminate|]. exists d. exact Hend. }
  constructor.
  - intros es H. apply history_safe.
    destruct H as [pf s Hr|pf s tid fuel es p end_ Hr Hsucc|pf s tid fuel es p err Hr Herr].
    + pose proof (nodes pf s Hroot Hr) as H. by apply andb_true_iff in H as [H _].
    + pose proof (budget_sample b nd s tid fuel (nodes pf s Hroot Hr)) as H.
      apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
      exact (checked _ _ ((es, p), end_) H Hsucc).
    + pose proof (budget_sample b nd s tid fuel (nodes pf s Hroot Hr)) as H.
      apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
      exact (checked _ _ ((es, p), err) H Herr).
  - intros tid m p mon H. apply history_safe.
    destruct (Hpre _ _ _ _ H) as [d Hok].
    destruct mon; cbn [instruction_ok] in Hok; by apply andb_true_iff in Hok as [Hok _].
  - intros tid m p req k H Hfetch.
    destruct (Hpre _ _ _ _ H) as [d Hok]. cbn [instruction_ok] in Hok.
    apply andb_true_iff in Hok as [_ Hok]. apply andb_true_iff in Hok as [Haddr _].
    cbn [fetch_ok] in Haddr. rewrite Hfetch in Haddr.
    apply bool_decide_eq_true in Haddr as [Ha Hsize]. rewrite Hsize.
    intros a Hin. exists (MemReq.address req). by split.
Qed.
End Safety.

Theorem code_safe b nd l :
  VMSailNoSelfModifying b nd term (initial_for l) code.
Proof. apply checked_code. destruct l; vm_compute; reflexivity. Qed.
