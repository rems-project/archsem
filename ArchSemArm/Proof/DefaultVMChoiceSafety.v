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
From ArchSemArm.Proof Require Import DefaultVM DefaultVMFacts DefaultVMSerialize
  DefaultVMReverse DefaultVMChoice.
#[local] Open Scope stdpp.

Import VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

Lemma elem_of_res_bind_elim {E A B} (x : B)
    (e : Exec.res E A) (k : A → Exec.res E B) :
  Exec.elem_of_results x (e ≫= k) →
  ∃ a,
    Exec.elem_of_results a e ∧
    Exec.elem_of_results x (k a).
Proof.
  unfold elem_of, Exec.elem_of_results.
  unfold mbind, Exec.res_mbind_inst, Exec.merge.
  destruct e as [l es].
  cbn.
  induction l as [|a l IH]; cbn.
  - inversion 1.
  - intro H.
    apply elem_of_app in H as [H|H].
    + exists a.
      split; [left; reflexivity|exact H].
    + apply IH in H as [a' [He Hk]].
      exists a'.
      split; [right; exact He|exact Hk].
Qed.


Lemma checked {A : Type} (f : A → bool) xs x :
  forallb f xs = true → x ∈ xs → f x = true.
Proof.
  intros H Hx. apply (proj1 (List.forallb_forall _ _) H x).
  by apply list_elem_of_In.
Qed.

Section Verify.
Context (b nd : bool).
Local Notation prom := (VMPromising b).
Local Notation isem := (sail_tiny_arm_sem nd).
Local Notation state := (PState.t TState.t Ev.t 2).
Local Notation ppstate := (PPState.t TState.t Ev.t IIS.t).

Lemma checked_tid s tid :
  node_ok b nd s = true → thread_ok b nd s tid = true.
Proof.
  intro H. apply andb_true_iff in H as [_ H]. exact (checked _ _ tid H (elem_of_enum tid)).
Qed.

(** The full result, including errors, stabilizes when no branch
    of run_to_termination exhausts its budget. *)
Lemma budget_sample s tid f :
  node_ok b nd s = true →
  sample_ok b nd s tid f = true.
Proof.
  intro H. pose proof (checked_tid _ tid H) as Ht.
  apply andb_true_iff in Ht as [Ht _].
  apply andb_true_iff in Ht as [Hdone Hall].
  apply negb_true_iff in Hdone.
  destruct f as [|[|f]].
  - eapply checked; [exact Hall|by left].
  - eapply checked; [exact Hall|by right; left].
  - assert (Hs : sample_ok b nd s tid 2%nat = true)
      by (eapply checked; [exact Hall|by right; right; left]).
    pose proof (completed_search_fuel_irrelevant prom isem term tid (PState.initmem s)
      2%nat (S (S f)) (length (PState.events s)) ([], start s tid) ltac:(lia)) as Hrun.
    assert (Heq : explore b nd s tid 2%nat = explore b nd s tid (S (S f))).
    { apply Hrun. intros next Hout.
      unfold fresh, CPState.enumerate_results in Hdone.
      cbn [CPState.out_of_fuel] in Hdone. apply bool_decide_eq_false in Hdone.
      apply Hdone. exists CPState.OutOfFuel. split; [|exact I].
      apply list_elem_of_fmap. exists (next, CPState.OutOfFuel). by split. }
    pose proof (complete_enumeration_fuel_irrelevant prom isem term tid (PState.initmem s)
      2%nat (S (S f)) (PState.tstate tid s) (PState.events s) ltac:(lia) Hdone) as He.
    change (fresh b isem term 2%nat s tid = fresh b isem term (S (S f)) s tid) in He.
    unfold sample_ok, candidates. rewrite <- Heq, <- He. exact Hs.
Qed.

Lemma promote_promise (s s' : state) tid ev f :
  node_ok b nd s = true →
  available b isem term f s tid ev →
  PState.promise prom ev s = Ok s' →
  Exec.elem_of_results (s', None) (CPState.run_transition isem prom term 2%nat s).
Proof.
  intros Hs Ha Hpromise.
  pose proof (budget_sample _ tid f Hs) as H.
  apply andb_true_iff in H as [_ H].
  pose proof (checked _ _ ev H Ha) as H2. apply bool_decide_eq_true in H2.
  eapply direct_promise; [eapply available_running; exact Ha|exact H2|exact Hpromise].
Qed.

Lemma select_inv s tid f ev :
  Exec.elem_of_results ev (CPState.promise_select_tid isem prom term f s tid) →
  available b isem term f s tid ev.
Proof.
  unfold CPState.promise_select_tid.
  intro H. match type of H with context[if ?d then _ else _] => destruct d end.
  - apply elem_of_res_bind_elim in H as [[] [_ H]]; [inversion H|].
    exact (elem_of_res_mchoosel_inv _ _ H).
  - exact (elem_of_res_mchoosel_inv _ _ H).
Qed.

Lemma direct_budget s s' f :
  node_ok b nd s = true →
  Exec.elem_of_results (s', None) (CPState.run_transition isem prom term f s) →
  Exec.elem_of_results (s', None) (CPState.run_transition isem prom term 2%nat s).
Proof.
  intros Hs H. unfold CPState.run_transition in H.
  apply elem_of_bind_elim in H as (? & ? & Hg & H).
  apply elem_of_mGet_inv in Hg as [-> ->].
  destruct (decide (CPState.terminated prom term s)).
  { apply elem_of_bind_elim in H as (? & ? & _ & H).
    apply elem_of_mret_inv in H as [_ H]. discriminate. }
  apply elem_of_bind_elim in H as (mid & [] & Hstep & H).
  apply elem_of_mret_inv in H as [-> _].
  unfold CPState.run_step in Hstep.
  apply elem_of_bind_elim in Hstep as (? & ? & Hg & Hstep).
  apply elem_of_mGet_inv in Hg as [-> ->].
  apply elem_of_bind_elim in Hstep as (? & tid & Htid & Hstep).
  apply elem_of_mchoose_inv in Htid as ->.
  destruct (CPState.terminated_tid prom term s tid) eqn:Ht; [inversion Hstep|].
  apply elem_of_bind_elim in Hstep as (? & [] & Hb & Hstep);
    apply elem_of_mchoosel_inv in Hb as [-> _].
  - unfold CPState.cpromise_tid in Hstep.
    apply elem_of_bind_elim in Hstep as (? & ? & Hg & Hstep).
    apply elem_of_mGet_inv in Hg as [-> ->].
    apply elem_of_bind_elim in Hstep as (? & ev & Hev & Hstep).
    apply elem_of_lift_res_inv in Hev as [-> Hev].
    apply elem_of_bind_elim in Hstep as (? & next & Hnext & Hstep).
    apply lift_result_success in Hnext as [-> Hnext].
    apply elem_of_mSetv_inv in Hstep as ->.
    eapply promote_promise; [exact Hs|eapply select_inv; exact Hev|exact Hnext].
  - apply instruction_transition_any_fuel. exists tid. by split.
Qed.

Lemma reference_budget s s' f :
  node_ok b nd s = true →
  Exec.elem_of_results (s', None) (reference_step isem prom term f s) →
  Exec.elem_of_results (s', None) (CPState.run_transition isem prom term 2%nat s).
Proof.
  intros Hs H. unfold reference_step in H.
  apply elem_of_bind_elim in H as (? & ? & Hg & H).
  apply elem_of_mGet_inv in Hg as [-> ->].
  apply elem_of_bind_elim in H as (? & opt & Hopt & H).
  apply elem_of_mchoosel_inv in Hopt as [-> _].
  destruct opt as [|[|[|opt]]]; cbn beta iota zeta in H.
  - apply elem_of_bind_elim in H as (? & tid & Htid & H).
    apply elem_of_mchoosel_inv in Htid as [-> _].
    apply elem_of_bind_elim in H as (? & ev & Hev & H).
    apply elem_of_mchoosel_inv in Hev as [-> Hev].
    rewrite vlookup_map, lookup_fun_to_vec in Hev.
    apply elem_of_bind_elim in H as (? & next & Hnext & H).
    apply lift_result_success in Hnext as [-> Hnext].
    apply elem_of_bind_elim in H as (? & [] & Hset & H).
    apply elem_of_mSetv_inv in Hset as ->.
    apply elem_of_mret_inv in H as [-> _].
    eapply promote_promise with (tid := tid) (f := f); [exact Hs|exact Hev|exact Hnext].
  - do 3 (apply elem_of_bind_elim in H as (? & ? & _ & H)).
    apply elem_of_mret_inv in H as [_ H]. discriminate.
  - apply elem_of_bind_elim in H as (? & ? & _ & H). inversion H.
  - match type of H with context[if ?x then _ else _] => destruct x end; inversion H.
Qed.
(** Every independent choice of fuel and either of the two reachable
    state relations in VMSailNoSelfModifying is covered by the checker. *)
Lemma path_invariant pf s :
  PromiseFirstReachable prom isem term initial pf s →
  ∃ d, path_ok b nd d s = true.
Proof.
  intro H. induction H as [s Hinit | f s s' Hr [d IH] Hstep].
  - exists 7%nat. pose proof (check_root b nd) as H. unfold root_ok in H.
    rewrite Hinit in H. exact H.
  - destruct d as [|d]; [discriminate|].
    cbn [path_ok] in IH. apply andb_true_iff in IH as [Hnode Hnext].
    assert (H2 : Exec.elem_of_results (s', None) (CPState.run_transition isem prom term 2%nat s)).
    { destruct pf; [eapply reference_budget|eapply direct_budget]; eassumption. }
    exists d. exact (checked _ _ (s', None) Hnext H2).
Qed.

Lemma reachable_node pf s :
  PromiseFirstReachable prom isem term initial pf s → node_ok b nd s = true.
Proof.
  intro H. destruct (path_invariant pf s H) as [[|d] Hd]; [discriminate|].
  cbn [path_ok] in Hd. by apply andb_true_iff in Hd as [Hd _].
Qed.

Lemma history_safe es : history_ok es = true →
  no_self_modifying_history VMPromisingReadByte code es.
Proof.
  intros H e Hin. pose proof (checked _ _ _ H Hin) as He.
  apply bool_decide_eq_true in He. intros a (pc & Hpc & Ha).
  apply addr_in_range_spec in Ha as (i & <- & Hlt).
  assert (i = 0%N ∨ i = 1%N ∨ i = 2%N ∨ i = 3%N) by lia.
  unfold allowed in He. unfold pcs in Hpc. set_unfold in He. set_unfold in Hpc.
  destruct He as [->|[->| ->]]; destruct Hpc as [->|[->|[->| ->]]];
    destruct H0 as [->|[->|[->| ->]]]; vm_compute; reflexivity.
Qed.

Lemma observed_safe : PromiseFirstNoSelfModifying prom isem term initial
    VMPromisingReadByte code.
Proof.
  intros es H. apply history_safe.
  destruct H as [pf s Hr|pf s tid fuel es p end_ Hr Hsucc|pf s tid fuel es p err Hr Herr].
  - pose proof (reachable_node pf s Hr) as H.
    by apply andb_true_iff in H as [H _].
  - pose proof (budget_sample s tid fuel (reachable_node pf s Hr)) as H.
    apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
    exact (checked _ _ ((es, p), end_) H Hsucc).
  - pose proof (budget_sample s tid fuel (reachable_node pf s Hr)) as H.
    apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
    exact (checked _ _ ((es, p), err) H Herr).
Qed.

Lemma prefix_ok tid m p mon :
  SailThreadPrefix prom nd term initial tid m p mon →
  ∃ k, instruction_ok b tid m (program_ok b nd tid m k) p mon = true.
Proof.
  intro H. induction H as
    [pf s Hr Hnot | m p p' out k ret pre H [d IH] Hstep |
     m p n k i H [d IH] | m p H [d IH] Hnot].
  - pose proof (checked_tid s tid (reachable_node pf s Hr)) as H.
    apply andb_true_iff in H as [_ H]. rewrite Hnot in H. exists 1%nat. exact H.
  - exists d. cbn [instruction_ok] in IH.
    apply andb_true_iff in IH as [_ Hnext]. apply andb_true_iff in Hnext as [_ Hnext].
    exact (checked _ _ (p', (ret, pre)) Hnext Hstep).
  - exists d. cbn [instruction_ok] in IH. apply andb_true_iff in IH as [_ Hnext].
    exact (checked _ _ i Hnext (elem_of_enum i)).
  - cbn [instruction_ok] in IH. apply andb_true_iff in IH as [_ Hend].
    rewrite Hnot in Hend. destruct d as [|d]; [discriminate|]. exists d. exact Hend.
Qed.

Theorem code_safe : VMSailNoSelfModifying b nd term initial code.
Proof.
  constructor.
  - exact observed_safe.
  - intros tid m p mon H. apply history_safe.
    destruct (prefix_ok tid m p mon H) as [d Hok].
    destruct mon; cbn [instruction_ok] in Hok; by apply andb_true_iff in Hok as [Hok _].
  - intros tid m p req k H Hfetch.
    destruct (prefix_ok tid m p _ H) as [d Hok]. cbn [instruction_ok] in Hok.
    apply andb_true_iff in Hok as [_ Hok]. apply andb_true_iff in Hok as [Haddr _].
    cbn [fetch_ok] in Haddr. rewrite Hfetch in Haddr.
    apply bool_decide_eq_true in Haddr as [Ha Hsize]. rewrite Hsize.
    intros a Hin. exists (MemReq.address req). by split.
Qed.
End Verify.
