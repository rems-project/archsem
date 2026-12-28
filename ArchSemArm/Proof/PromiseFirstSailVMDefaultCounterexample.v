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
From ArchSemArm.Proof Require Import PromiseFirstCurrent PromiseFirstMemoryCurrent.
From ArchSemArm Require Import ArmInst VMPromising.
From ArchSemArm Require NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstSailVMDefaultStore.
#[local] Open Scope stdpp.

Module DefaultSailVM.

(** Use the definitions of PromiseFirstEquivCurrent and PromiseFirstSailCurrent
    with the ordinary runners in Arm.GenPro. The original files import
    NormalizationVM, whose state types and transitions belong to the proof
    configuration. *)
Inductive PromiseFirstReachable
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n)
    (use_pf : bool) :
    PState.t prom.(Promising.tState) prom.(Promising.mEvent) n → Prop :=
| PromiseFirstReachable_init st :
    PState.from_archState prom initMs = Ok st →
    PromiseFirstReachable prom isem term initMs use_pf st
| PromiseFirstReachable_step fuel st st' :
    PromiseFirstReachable prom isem term initMs use_pf st →
    Exec.elem_of_results (st', None)
      ((if use_pf then CPState.run_transition_promise_first_uncached isem prom term fuel
        else CPState.run_transition isem prom term fuel) st) →
    PromiseFirstReachable prom isem term initMs use_pf st'.

Inductive PromiseFirstObservedHistory
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n) :
    list prom.(Promising.mEvent) → Prop :=
| PromiseFirstObservedHistory_prefix use_pf st :
    PromiseFirstReachable prom isem term initMs use_pf st →
    PromiseFirstObservedHistory prom isem term initMs (PState.events st)
| PromiseFirstObservedHistory_success use_pf st tid fuel new_proms ppst ending :
    PromiseFirstReachable prom isem term initMs use_pf st →
    Exec.elem_of_results ((new_proms, ppst), ending)
      (CPState.run_to_termination isem prom term tid (PState.initmem st)
        fuel (length (PState.events st))
        ([], PPState.Make (PState.tstate tid st) (PState.events st)
          prom.(Promising.iis_init))) →
    PromiseFirstObservedHistory prom isem term initMs
      (new_proms ++ PPState.mem ppst)
| PromiseFirstObservedHistory_error use_pf st tid fuel new_proms ppst err :
    PromiseFirstReachable prom isem term initMs use_pf st →
    ((new_proms, ppst), err) ∈ Exec.errors
      (CPState.run_to_termination isem prom term tid (PState.initmem st)
        fuel (length (PState.events st))
        ([], PPState.Make (PState.tstate tid st) (PState.events st)
          prom.(Promising.iis_init))) →
    PromiseFirstObservedHistory prom isem term initMs
      (new_proms ++ PPState.mem ppst).

(** Code immutability is a property of the given program's histories.  The
    reader is tied to the model's event type; unrelated events cannot be used
    to discharge this premise. *)
Definition PromiseFirstNoSelfModifying
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n)
    (read_byte : address → prom.(Promising.mEvent) → option (bv 8))
    (code : code_region) : Prop :=
  ∀ events, PromiseFirstObservedHistory prom isem term initMs events →
    no_self_modifying_history read_byte code events.

Definition VMPromisingReadByte : address → Ev.t → option (bv 8) :=
  λ addr ev,
    match Ev.get_msg ev with
    | Some msg => Msg.read_byte addr msg
    | None => None
    end.

Section SailPrefixes.
Context (prom : Promising.Model) (nondet : bool) {n : nat}
  (term : terminationCondition n) (initMs : archState n) (tid : fin n).
Local Notation ppState :=
  (PPState.t prom.(Promising.tState) prom.(Promising.mEvent) prom.(Promising.iis)).

Inductive SailThreadPrefix : memoryMap → ppState → iMon () → Prop :=
| SailThreadPrefix_start use_pf st :
    PromiseFirstReachable prom (sail_tiny_arm_sem nondet) term initMs use_pf st →
    CPState.terminated_ts prom (term !!! tid) (PState.tstate tid st) = false →
    SailThreadPrefix (PState.initmem st)
      (PPState.Make (PState.tstate tid st) (PState.events st)
        prom.(Promising.iis_init)) (sail_tiny_arm_sem nondet)
| SailThreadPrefix_outcome imem ppst ppst' out k ret vpre :
    SailThreadPrefix imem ppst (Next (inl out) k) →
    Exec.elem_of_results (ppst', (ret, vpre))
      (prom.(Promising.handle_outcome) n tid imem out ppst) →
    SailThreadPrefix imem ppst' (k ret)
| SailThreadPrefix_choice imem ppst choices k (i : fin choices) :
    SailThreadPrefix imem ppst (Next (inr (ChooseFin choices)) k) →
    SailThreadPrefix imem ppst (k i)
| SailThreadPrefix_next imem ppst :
    SailThreadPrefix imem ppst (Ret ()) →
    CPState.terminated_ts prom (term !!! tid) (PPState.state ppst) = false →
    SailThreadPrefix imem
      (PPState.Make (PPState.state ppst) (PPState.mem ppst)
        prom.(Promising.iis_init)) (sail_tiny_arm_sem nondet).

End SailPrefixes.

Record SailNoSelfModifying (prom : Promising.Model) (nondet : bool)
    {n : nat} (term : terminationCondition n) (initMs : archState n)
    (read_byte : address → prom.(Promising.mEvent) → option (bv 8))
    (code : code_region) : Prop := {
  sail_observed_code_immutable :
    PromiseFirstNoSelfModifying prom (sail_tiny_arm_sem nondet)
      term initMs read_byte code;
  sail_prefix_code_immutable :
    ∀ tid imem ppst mon,
      SailThreadPrefix prom nondet term initMs tid imem ppst mon →
      no_self_modifying_history read_byte code (PPState.mem ppst);
  sail_fetch_code_covered :
    ∀ tid imem ppst req k,
      SailThreadPrefix prom nondet term initMs tid imem ppst
        (Next (inl (MemRead req)) k) →
      is_ifetch req.(MemReq.access_kind) = true →
      code_covers_range code req.(MemReq.address) req.(MemReq.size)
}.

Definition VMSailNoSelfModifying bbm nondet {n}
    (term : terminationCondition n) initMs code : Prop :=
  SailNoSelfModifying (VMPromising.VMPromising bbm) nondet
    term initMs VMPromisingReadByte code.

Definition PromiseFirstFinalStateEquiv
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n) : Prop :=
  ∀ fs : archState n,
    (∃ fuel pt, archModel.Res.FinalState fs pt ∈
      Promising_to_Modelc prom isem fuel n term initMs) ↔
    (∃ fuel pt, archModel.Res.FinalState fs pt ∈
      Promising_to_Modelc_pf_uncached prom isem fuel n term initMs).

Definition VMPromisingFinalStateEquiv bbm isem {n}
    (term : terminationCondition n) initMs : Prop :=
  PromiseFirstFinalStateEquiv (VMPromising.VMPromising bbm) isem term initMs.

Definition VMSailPromiseFirstClaim : Prop :=
  ∀ bbm nondet n (term : terminationCondition n) initMs code,
    VMSailNoSelfModifying bbm nondet term initMs code →
    VMPromisingFinalStateEquiv bbm (sail_tiny_arm_sem nondet) term initMs.

End DefaultSailVM.

Module DefaultBBMStore.
Import DefaultSailVM.
Import DefaultStore VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState Promising.iis Memory.t.
Local Notation prom := (VMPromising true).
Local Notation isem := (sail_tiny_arm_sem false).
Local Notation state := (PState.t TState.t Ev.t 2).

Local Notation ppstate := (PPState.t TState.t Ev.t IIS.t).
Definition history_ok (es : list Ev.t) : bool :=
  forallb (λ e, bool_decide (e = event)) es.
Definition fetch_ok (o : outcome) : bool :=
  match o with
  | MemRead req =>
      if is_ifetch req.(MemReq.access_kind) then
        bool_decide (req.(MemReq.address) = 0x3000 ∧ req.(MemReq.size) = 4%N)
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
  if pf then CPState.run_transition_promise_first_uncached isem prom term fuel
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
  match init with
  | Ok s => path_ok pf budgets s
  | Error _ => false
  end.

(** At most one promise and one instruction precede the final check.
    Two constructors of enumeration fuel suffice to execute the store
    and see termination. The remaining natural numbers stay symbolic. *)
Lemma check_root pf f g h : root_ok pf [f;g;h] = true.
Proof.
  destruct pf, f as [|[|f]], g as [|[|g]], h as [|h]; vm_compute; reflexivity.
Qed.

Definition code : code_region := addr_in_range 0x3000 4%N.

Lemma event_safe : event_misses_code VMPromisingReadByte code event.
Proof.
  intros a Ha. unfold code in Ha.
  apply addr_in_range_spec in Ha as (i & <- & Hlt).
  assert (i = 0%N ∨ i = 1%N ∨ i = 2%N ∨ i = 3%N) by lia.
  destruct H as [->|[->|[->| ->]]]; vm_compute; reflexivity.
Qed.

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
  ∃ d, ∀ budgets, length budgets = d → path_ok pf budgets s = true.
Proof.
  intro Hr. induction Hr as [s Hi|fuel s s' Hr IH Hstep].
  - exists 3%nat. intros [|f [|g [|h [|v rest]]]] Hlen; try discriminate Hlen.
    pose proof (check_root pf f g h) as H. unfold root_ok, init in H.
    rewrite Hi in H. exact H.
  - destruct IH as [[|d] IH].
    + specialize (IH [] eq_refl). discriminate.
    + exists d. intros rest Hlen. specialize (IH (fuel :: rest) (f_equal S Hlen)).
      cbn [path_ok] in IH. apply andb_true_iff in IH as [_ H].
      exact (checked _ _ (s', None) H Hstep).
Qed.

Lemma reachable_node pf s fuel :
  PromiseFirstReachable prom isem term initial pf s → node_ok fuel s = true.
Proof.
  intro Hr. destruct (reachable_paths pf s Hr) as [[|d] H].
  - specialize (H [] eq_refl). discriminate.
  - specialize (H (fuel :: repeat 0%nat d) (f_equal S (repeat_length _ d))).
    cbn [path_ok] in H. by apply andb_true_iff in H as [H _].
Qed.

Lemma reachable_thread pf s fuel tid :
  PromiseFirstReachable prom isem term initial pf s → thread_ok fuel s tid = true.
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
  SailThreadPrefix prom false term initial tid m p mon →
  instruction_ok tid m p mon = true.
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

Theorem code_safe : VMSailNoSelfModifying true false term initial code.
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
    apply bool_decide_eq_true in Haddr as [Ha Hsize]. rewrite Ha, Hsize.
    intros a Hin. exact Hin.
Qed.

Definition uncached := Promising_to_Modelc_pf_uncached prom isem.

Lemma uncached_rejected fuel : uncached fuel 2%nat term initial = rejection fuel.
Proof. destruct fuel as [|[|[|k]]]; vm_compute; reflexivity. Qed.

Example without_bbm :
  has_final (Promising_to_Modelc_pf_uncached (VMPromising false) isem
    3%nat 2%nat term initial) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma same_rejection fuel :
  uncached fuel 2%nat term initial = cached fuel 2%nat term initial.
Proof. rewrite uncached_rejected, cached_rejected. reflexivity. Qed.

(** A single architectural state separates both pairs. Each runner
    independently quantifies over its fuel and termination proof. *)
Theorem separation :
  VMSailNoSelfModifying true false term initial code ∧
  ∃ fs, reaches direct fs ∧ ¬ reaches uncached fs ∧ ¬ reaches cached fs.
Proof.
  split; [exact code_safe|].
  destruct direct_not_cached as (fs & Hdirect & Hcached).
  exists fs. split; [exact Hdirect|]. split; [|exact Hcached].
  exact (no_rejected_final uncached uncached_rejected fs).
Qed.

Corollary not_promise_first_normalization : ¬ DefaultSailVM.VMSailPromiseFirstClaim.
Proof.
  intro H. destruct separation as [Hsafe (fs & Hdirect & Huncached & _)].
  apply Huncached. exact (proj1 (H true false 2%nat term initial code Hsafe fs) Hdirect).
Qed.

Corollary not_cached_preservation :
  ¬ (∀ bbm nondet n (halt : terminationCondition n) ms region,
    VMSailNoSelfModifying bbm nondet halt ms region →
    ∀ fs, (∃ fuel pt, archModel.Res.FinalState fs pt ∈
      VMPromising_exe bbm (sail_tiny_arm_sem nondet) fuel n halt ms) →
    ∃ fuel pt, archModel.Res.FinalState fs pt ∈
      VMPromising_pf bbm (sail_tiny_arm_sem nondet) fuel n halt ms).
Proof.
  intro H. destruct separation as [Hsafe (fs & Hdirect & _ & Hcached)].
  exact (Hcached (H true false 2%nat term initial code Hsafe fs Hdirect)).
Qed.

End DefaultBBMStore.

(** The proof configuration broadcasts the fresh write. On precisely the
    same architectural input all three of its runners lack a final state. *)
Module NormalizationStore.
Import NormalizationVM DefaultStore.
Local Notation prom := (VMPromising true).
Local Notation isem := (sail_tiny_arm_sem false).

Example no_final fuel :
  has_final (Promising_to_Modelc prom isem fuel 2%nat term initial) = false ∧
  has_final (Promising_to_Modelc_pf_uncached prom isem fuel 2%nat term initial) = false ∧
  has_final (Promising_to_Modelc_pf prom isem fuel 2%nat term initial) = false.
Proof. destruct fuel as [|[|[|[|k]]]]; vm_compute; repeat split; reflexivity. Qed.
End NormalizationStore.
