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

Import VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

Section Check.
Context (bbm nondet : bool).
Local Notation prom := (VMPromising bbm).
Local Notation isem := (sail_tiny_arm_sem nondet).
Local Notation state := (PState.t TState.t Ev.t 2).
Local Notation ppstate := (PPState.t TState.t Ev.t IIS.t).
Definition history_ok (es : list Ev.t) : bool :=
  forallb (λ e, bool_decide (e = event)) es.
Definition fetch_ok (o : outcome) : bool :=
  match o with
  | MemRead req =>
      if is_ifetch req.(MemReq.access_kind) then
        bool_decide ((req.(MemReq.address) = 0x3000 ∨ req.(MemReq.address) = 0x3004) ∧
          req.(MemReq.size) = 4%N)
      else true
  | _ => true
  end.

(** Visit every intermediate Sail outcome, including paths that later
    discard. Successful returns must reach the termination address so
    that a second instruction cannot start. *)
Fixpoint instruction_ok (tid : fin 2) (m : memoryMap) (p : ppstate) (mon : iMon ()) : bool :=
  history_ok (PPState.mem p) &&
  match mon with
  | Ret _ => CPState.terminated_ts prom (term !!! tid) (PPState.state p)
  | Next (inl out) k =>
      fetch_ok out && forallb (λ '(q, (r, _)), instruction_ok tid m q (k r))
        (Exec.results (run_outcome 2 tid m out p))
  | Next (inr (ChooseFin n)) k =>
      forallb (λ i, instruction_ok tid m p (k i)) (enum (fin n))
  end.

(** The runner collects candidates from successes and errors. *)
Definition thread_ok (fuel : nat) (s : state) (tid : fin 2) : bool :=
  let p := PPState.Make (PState.tstate tid s) (PState.events s) IIS.init in
  let m := PState.initmem s in
  let r := CPState.run_to_termination isem prom term tid m fuel
      (length (PState.events s)) ([], p) in
  forallb (λ '((es, q), _), history_ok (es ++ PPState.mem q)) (Exec.results r) &&
  forallb (λ '((es, q), _), history_ok (es ++ PPState.mem q)) (Exec.errors r) &&
  (CPState.terminated_ts prom (term !!! tid) (PState.tstate tid s) ||
     instruction_ok tid m p isem).

Definition node_ok (fuel : nat) (s : state) :=
  history_ok (PState.events s) && forallb (thread_ok fuel s) (enum (fin 2)).

Definition transition (pf : bool) (fuel : nat) :=
  if pf then reference_step isem prom term fuel
  else CPState.run_transition isem prom term fuel.

(** Each transition can choose its own fuel. An empty list rejects a
    reachable node, so a successful check also proves that no longer
    path of non-final transitions exists. *)
Fixpoint path_ok (pf : bool) (budgets : list nat) (s : state) : bool :=
  match budgets with
  | [] => false
  | fuel :: rest =>
      node_ok fuel s && forallb (λ '(s', res),
        if res is Some _ then true else path_ok pf rest s')
        (Exec.results (transition pf fuel s))
  end.
Definition root_ok pf budgets :=
  match init bbm with
  | Ok s => path_ok pf budgets s
  | Error _ => false
  end.

End Check.

(** At most one promise and two instructions can precede validation.
    Each thread has at most one instruction, so two constructors suffice
    to split each independent transition budget. *)
Lemma check_root b nd pf f g h i : root_ok b nd pf [f;g;h;i] = true.
Proof.
  destruct b, nd, pf, f as [|[|f]], g as [|[|g]], h as [|[|h]], i as [|[|i]];
    vm_compute; reflexivity.
Qed.

Definition code : code_region :=
  λ a, addr_in_range 0x3000 4%N a ∨ addr_in_range 0x3004 4%N a.

Lemma event_safe : event_misses_code VMPromisingReadByte code event.
Proof.
  intros a [Ha|Ha]; apply addr_in_range_spec in Ha as (i & <- & Hlt);
    assert (i = 0%N ∨ i = 1%N ∨ i = 2%N ∨ i = 3%N) by lia;
    destruct H as [->|[->|[->| ->]]]; vm_compute; reflexivity.
Qed.

Section Verification.
Context (bbm nondet : bool).
Local Notation prom := (VMPromising bbm).
Local Notation isem := (sail_tiny_arm_sem nondet).
Local Notation state := (PState.t TState.t Ev.t 2).
Lemma history_safe es : history_ok es = true →
  no_self_modifying_history VMPromisingReadByte code es.
Proof.
  intros H e Hin. apply list_elem_of_In in Hin.
  pose proof (proj1 (List.forallb_forall _ _) H e Hin) as He.
  apply bool_decide_eq_true in He. subst e. exact event_safe.
Qed.

Lemma checked {A : Type} (f : A → bool) xs x :
  forallb f xs = true → x ∈ xs → f x = true.
Proof.
  intros H Hx. apply (proj1 (List.forallb_forall _ _) H x).
  by apply list_elem_of_In.
Qed.

(** Inherit the unused suffix of every budget list at each step. *)
Lemma reachable_paths pf s :
  PromiseFirstReachable prom isem term initial pf s →
  ∃ d, ∀ budgets, length budgets = d → path_ok bbm nondet pf budgets s = true.
Proof.
  intro Hr. induction Hr as [s Hi|fuel s s' Hr IH Hstep].
  - exists 4%nat. intros [|f [|g [|h [|i [|v rest]]]]] Hlen; try discriminate Hlen.
    pose proof (check_root bbm nondet pf f g h i) as H. unfold root_ok, init in H.
    rewrite Hi in H. exact H.
  - destruct IH as [[|d] IH].
    + specialize (IH [] eq_refl). discriminate.
    + exists d. intros rest Hlen. specialize (IH (fuel :: rest) (f_equal S Hlen)).
      cbn [path_ok] in IH. apply andb_true_iff in IH as [_ H].
      exact (checked _ _ (s', None) H Hstep).
Qed.

Lemma reachable_node pf s fuel :
  PromiseFirstReachable prom isem term initial pf s → node_ok bbm nondet fuel s = true.
Proof.
  intro Hr. destruct (reachable_paths pf s Hr) as [[|d] H].
  - specialize (H [] eq_refl). discriminate.
  - specialize (H (fuel :: repeat 0%nat d) (f_equal S (repeat_length _ d))).
    cbn [path_ok] in H. by apply andb_true_iff in H as [H _].
Qed.

Lemma reachable_thread pf s fuel tid :
  PromiseFirstReachable prom isem term initial pf s → thread_ok bbm nondet fuel s tid = true.
Proof.
  intro Hr. pose proof (reachable_node pf s fuel Hr) as H.
  apply andb_true_iff in H as [_ H]. exact (checked _ _ tid H (elem_of_enum tid)).
Qed.

Lemma observed_safe : PromiseFirstNoSelfModifying prom isem term initial
    VMPromisingReadByte code.
Proof.
  intros es H. apply history_safe.
  destruct H as [pf s Hr|pf s tid fuel es p end_ Hr Hsucc|pf s tid fuel es p err Hr Herr].
  - pose proof (reachable_node pf s 0%nat Hr) as H.
    by apply andb_true_iff in H as [H _].
  - pose proof (reachable_thread pf s fuel tid Hr) as H.
    apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
    exact (checked _ _ ((es, p), end_) H Hsucc).
  - pose proof (reachable_thread pf s fuel tid Hr) as H.
    apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
    exact (checked _ _ ((es, p), err) H Herr).
Qed.

Lemma prefix_ok tid m p mon :
  SailThreadPrefix prom nondet term initial tid m p mon →
  instruction_ok bbm tid m p mon = true.
Proof.
  intro H. induction H as
    [pf s Hr Hnot | m p p' out k ret pre H IH Hstep |
     m p n k i H IH | m p H IH Hnot].
  - pose proof (reachable_thread pf s 0%nat tid Hr) as H.
    apply andb_true_iff in H as [_ H]. rewrite Hnot in H. exact H.
  - cbn [instruction_ok] in IH.
    apply andb_true_iff in IH as [_ Hnext]. apply andb_true_iff in Hnext as [_ Hnext].
    exact (checked _ _ (p', (ret, pre)) Hnext Hstep).
  - cbn [instruction_ok] in IH. apply andb_true_iff in IH as [_ Hnext].
    exact (checked _ _ i Hnext (elem_of_enum i)).
  - cbn [instruction_ok] in IH. apply andb_true_iff in IH as [_ Hend].
    rewrite Hnot in Hend. discriminate.
Qed.

Theorem code_safe : VMSailNoSelfModifying bbm nondet term initial code.
Proof.
  constructor.
  - exact observed_safe.
  - intros tid m p mon H. apply history_safe.
    pose proof (prefix_ok tid m p mon H) as Hok.
    destruct mon; cbn [instruction_ok] in Hok; by apply andb_true_iff in Hok as [Hok _].
  - intros tid m p req k H Hfetch.
    pose proof (prefix_ok tid m p _ H) as Hok. cbn [instruction_ok] in Hok.
    apply andb_true_iff in Hok as [_ Hok]. apply andb_true_iff in Hok as [Haddr _].
    cbn [fetch_ok] in Haddr. rewrite Hfetch in Haddr.
    apply bool_decide_eq_true in Haddr as [Ha Hsize]. rewrite Hsize.
    destruct Ha as [->| ->]; intros a Hin; [left|right]; exact Hin.
Qed.

Theorem counterexample :
  VMSailNoSelfModifying bbm nondet term initial code ∧
  reaches (VMPromising_exe bbm isem) term initial expected ∧
  ¬ reaches (VMPromising_pf bbm isem) term initial expected ∧
  ¬ reaches (recomputed prom isem) term initial expected ∧
  ¬ reaches (uncached prom isem) term initial expected.
Proof. split; [exact code_safe|exact (separates bbm nondet)]. Qed.
End Verification.

Theorem not_cached_preservation : ¬ DefaultPreservation.
Proof.
  intro H. destruct (counterexample true true) as (Hsafe & Hd & Hpf & _).
  exact (Hpf (H true true 2%nat term initial code Hsafe expected Hd)).
Qed.

Theorem not_default_equivalence : ¬ DefaultEquivalence.
Proof.
  intro H. apply not_cached_preservation.
  intros b nd n halt ms region Hsafe fs. exact (proj1 (H b nd n halt ms region Hsafe fs)).
Qed.

Theorem not_promise_first_normalization : ¬ VMSailPromiseFirstClaim.
Proof.
  intro H. destruct (counterexample true true) as (Hsafe & Hd & _ & _ & Hpf).
  exact (Hpf (proj1 (H true true 2%nat term initial code Hsafe expected) Hd)).
Qed.
