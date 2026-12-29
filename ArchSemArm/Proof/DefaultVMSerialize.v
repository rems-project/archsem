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

(** Serialization of instruction-only suffixes. Adapted from PromiseFirstCurrent
    and PromiseFirstSailSerialization at 0bfabe7 for the direct runner at 8778795. *)
From ASCommon Require Import Options Common Exec FMon StateT.
From ArchSem Require Import GenPromising.
From ArchSemArm Require Import ArmInst VMPromising.
From ArchSemArm.Proof Require Import DefaultVMFacts DefaultVMGrowth.

#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

Lemma final_state_from_exec_inv {St : Type} {n : nat}
    {term : terminationCondition n}
    (e : Exec.t St string {s & archState.is_terminated term s})
    st fs pt :
  archModel.Res.FinalState fs pt ∈ archModel.Res.from_exec e st →
  ∃ st' fsig,
    Exec.elem_of_results (st', fsig) (e st) ∧
    projT1 fsig = fs.
Proof.
  unfold archModel.Res.from_exec.
  unfold elem_of, listset_elem_of.
  cbn.
  intro Hin.
  rewrite list_elem_of_fmap in Hin.
  destruct Hin as [res [Hres Hin]].
  destruct res as [fsig|err].
  - rewrite list_elem_of_fmap in Hin.
    destruct Hin as [[st' res] [Hres_snd Hin]].
    cbn in Hres_snd.
    subst res.
    unfold Exec.to_stateful_result_list in Hin.
    destruct (e st) as [rs es] eqn:Heq.
    cbn in Hin.
    apply elem_of_app in Hin as [Hin|Hin].
    + rewrite list_elem_of_fmap in Hin.
      destruct Hin as [[st0 fsig0] [Heq_pair Hin]].
      inversion Heq_pair; subst st0 fsig0.
      exists st', fsig.
      split.
      * unfold elem_of, Exec.elem_of_results.
        exact Hin.
      * destruct fsig as [fs0 pt0].
        cbn in Hres |- *.
        inversion Hres.
        reflexivity.
    + rewrite list_elem_of_fmap in Hin.
      destruct Hin as [[st_err err0] [Heq_pair _]].
      inversion Heq_pair.
  - cbn in Hres.
    inversion Hres.
Qed.

Lemma final_state_from_exec_intro {St : Type} {n : nat}
    {term : terminationCondition n}
    (e : Exec.t St string {s & archState.is_terminated term s})
    st st' fs pt :
  Exec.elem_of_results
    (st', existT (P := archState.is_terminated term) fs pt) (e st) →
  archModel.Res.FinalState fs pt ∈ archModel.Res.from_exec e st.
Proof.
  unfold archModel.Res.from_exec.
  unfold elem_of, listset_elem_of.
  cbn.
  intro Hrun.
  rewrite list_elem_of_fmap.
  exists (Ok (existT (P := archState.is_terminated term) fs pt)).
  split; [reflexivity|].
  rewrite list_elem_of_fmap.
  exists (st', Ok (existT (P := archState.is_terminated term) fs pt)).
  split; [reflexivity|].
  unfold Exec.to_stateful_result_list.
  destruct (e st) as [rs es] eqn:Heq.
  cbn.
  apply elem_of_app.
  left.
  rewrite list_elem_of_fmap.
  exists (st', existT (P := archState.is_terminated term) fs pt).
  split; [reflexivity|].
  unfold elem_of, Exec.elem_of_results in Hrun.
  exact Hrun.
Qed.

Lemma direct_final_state_intro {prom : Promising.Model} (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n)
    (fuel : nat) (initPs : PState.t prom.(Promising.tState)
        prom.(Promising.mEvent) n)
    (Hinit : PState.from_archState prom initMs = Ok initPs)
    (st' : PState.t prom.(Promising.tState) prom.(Promising.mEvent) n)
    (fs : archState n) (pt : archState.is_terminated term fs) :
  Exec.elem_of_results
      (st', existT (P := archState.is_terminated term) fs pt)
      ((opModel.run (@CPState.opmodel isem prom n) fuel term initMs) initPs) →
  archModel.Res.FinalState fs pt ∈
    Promising_to_Modelc prom isem fuel n term initMs.
Proof.
  unfold Promising_to_Modelc, opModel.to_archModel.
  cbn.
  rewrite Hinit.
  apply final_state_from_exec_intro.
Qed.

Lemma cpromise_tid_intro {prom : Promising.Model} (isem : iMon ())
    {n : nat} (term : terminationCondition n) (fuel : nat) (tid : fin n)
    (st st' : PState.t prom.(Promising.tState)
        prom.(Promising.mEvent) n) (ev : prom.(Promising.mEvent))
    (nst : PState.t prom.(Promising.tState)
        prom.(Promising.mEvent) n)
    (Hev : Exec.elem_of_results ev
      (@CPState.promise_select_tid isem prom n term fuel st tid))
    (Hpromise : PState.promise prom ev st = Ok nst)
    (Hstate : st' = nst) :
  Exec.elem_of_results (st', ())
    ((@CPState.cpromise_tid isem prom n term fuel tid) st).
Proof.
  unfold CPState.cpromise_tid.
  eapply elem_of_bind_intro with (st' := st) (a := st).
  - apply elem_of_mGet.
  - eapply elem_of_bind_intro with (st' := st) (a := ev).
    + apply elem_of_lift_res.
      exact Hev.
    + eapply elem_of_bind_intro with (st' := st) (a := nst).
      * apply (proj2 (lift_result_success
            st st nst (PState.promise prom ev st))).
        split; [reflexivity|exact Hpromise].
      * rewrite Hstate.
        apply elem_of_mSetv.
Qed.

Lemma run_step_intro {prom : Promising.Model} (isem : iMon ())
    {n : nat} (term : terminationCondition n) (fuel : nat)
    (st st' : PState.t prom.(Promising.tState)
        prom.(Promising.mEvent) n) (tid : fin n) :
  CPState.terminated_tid prom term st tid = false →
  ((∃ ev nst,
      Exec.elem_of_results ev
        (@CPState.promise_select_tid isem prom n term fuel st tid) ∧
      PState.promise prom ev st = Ok nst ∧
      st' = nst) ∨
   Exec.elem_of_results (st', ())
     ((@CPState.run_tid isem prom n tid) st)) →
  Exec.elem_of_results (st', ())
    ((@CPState.run_step isem prom n term fuel) st).
Proof.
  intros Hterm Hx.
  unfold CPState.run_step.
  eapply elem_of_bind_intro with (st' := st) (a := st).
  - apply elem_of_mGet.
  - eapply elem_of_bind_intro with (st' := st) (a := tid).
    + change (Exec.elem_of_results (st, tid)
        ((mchoose n : Exec.t _ string (fin n)) st)).
      apply elem_of_mchoose.
    + rewrite Hterm.
      destruct Hx as [[ev [nst [Hev [Hpromise Hstate]]]]|Hrun].
      * eapply elem_of_bind_intro with (st' := st) (a := true).
        { change (Exec.elem_of_results (st, true)
            ((mchoosel (enum bool) : Exec.t _ string bool) st)).
          apply elem_of_mchoosel.
          cbn. set_solver. }
        { apply cpromise_tid_intro with (ev := ev) (nst := nst).
          - exact Hev.
          - exact Hpromise.
          - exact Hstate. }
      * eapply elem_of_bind_intro with (st' := st) (a := false).
        { change (Exec.elem_of_results (st, false)
            ((mchoosel (enum bool) : Exec.t _ string bool) st)).
          apply elem_of_mchoosel.
          cbn. set_solver. }
        { exact Hrun. }
Qed.

Lemma run_transition_some_intro {prom : Promising.Model} (isem : iMon ())
    {n : nat} (term : terminationCondition n) (fuel : nat)
    (st : PState.t prom.(Promising.tState)
        prom.(Promising.mEvent) n)
    (pt : CPState.terminated prom term st)
    (Hvalidate : Exec.elem_of_results () (CPState.validate_final prom st)) :
  Exec.elem_of_results
    (st, Some (CPState.to_final_archState
      (CPState.make_final prom term st pt)))
    ((@CPState.run_transition isem prom n term fuel) st).
Proof.
  unfold CPState.run_transition.
  eapply elem_of_bind_intro with (st' := st) (a := st).
  - apply elem_of_mGet.
  - destruct (decide (CPState.terminated prom term st)) as [pt'|Hnot].
    + eapply elem_of_bind_intro with (st' := st) (a := tt).
      * apply elem_of_lift_res. exact Hvalidate.
      * assert (pt' = pt) by (destruct (CPState.terminated prom term st);
          destruct pt, pt'; reflexivity).
        subst pt'.
        apply elem_of_mret.
    + exfalso.
      exact (Hnot pt).
Qed.

Section Serialization.
Context (prom : Promising.Model) (isem : iMon ()) {n : nat}
  (term : terminationCondition n).
Local Notation state := (PState.t prom.(Promising.tState) prom.(Promising.mEvent) n).

Definition replace_thread (st : state) (tid : fin n) (ts : prom.(Promising.tState)) : state :=
  PState.Make (vinsert tid ts (PState.tstates st)) (PState.initmem st) (PState.events st).

Lemma replace_thread_same st tid ts :
  PState.tstate tid (replace_thread st tid ts) = ts.
Proof. unfold PState.tstate, compose, replace_thread. cbn. apply vlookup_insert. Qed.
Lemma replace_thread_other st tid other ts : tid ≠ other →
  PState.tstate other (replace_thread st tid ts) = PState.tstate other st.
Proof.
  intro Hne. unfold PState.tstate, compose, replace_thread. cbn.
  apply vlookup_insert_ne. exact Hne.
Qed.
Lemma replace_thread_self st tid : replace_thread st tid (PState.tstate tid st) = st.
Proof.
  destruct st as [states imem mem]. unfold replace_thread, PState.tstate, compose.
  cbn. rewrite vlookup_insert_self. reflexivity.
Qed.
Lemma replace_thread_twice st tid ts ts' :
  replace_thread (replace_thread st tid ts) tid ts' = replace_thread st tid ts'.
Proof.
  unfold replace_thread. cbn. f_equal. apply vec_eq. intro i.
  destruct (decide (tid = i)) as [->|Hne].
  - rewrite !vlookup_insert. reflexivity.
  - rewrite !vlookup_insert_ne by exact Hne. reflexivity.
Qed.

Lemma run_tid_fixed_history (st : state) (tid : fin n) ts' iis :
  Exec.elem_of_results (PPState.Make ts' (PState.events st) iis, ())
    (cinterp (λ out, prom.(Promising.handle_outcome) n tid (PState.initmem st) out |$> fst)
      isem (PPState.Make (PState.tstate tid st) (PState.events st) prom.(Promising.iis_init))) →
  Exec.elem_of_results (replace_thread st tid ts', ())
    (PState.run_tid isem prom tid st).
Proof.
  intro Hrun. unfold replace_thread.
  unfold PState.run_tid.
  eapply elem_of_bind_intro; [apply elem_of_mGet|].
  eapply elem_of_bind_intro.
  - exact (elem_of_liftSt st (PPState.Make ts' (PState.events st) iis) ()
      (PState.PState_PPState prom tid)
      (cinterp (λ out, prom.(Promising.handle_outcome) n tid (PState.initmem st) out |$> fst)
        isem) Hrun).
  - eapply elem_of_bind_intro; [apply elem_of_mGet|].
    eapply elem_of_bind_intro with (a := vinsert tid ts' (PState.tstates st)) (st' :=
      PState.Make (vinsert tid ts' (PState.tstates st)) (PState.initmem st) (PState.events st)).
    + apply lift_result_success. split; [reflexivity|].
      cbn. rewrite Nat.sub_diag. reflexivity.
    + exact (elem_of_mset _ PState.tstates (λ _, vinsert tid ts' (PState.tstates st))).
Qed.

Definition InstructionTransition (st st' : state) : Prop :=
  ∃ tid, CPState.terminated_tid prom term st tid = false ∧
    Exec.elem_of_results (st', ()) (PState.run_tid isem prom tid st).

Lemma one_thread_serializes tid imem mem ts ts' :
  ThreadInstructionExecution prom tid imem isem term mem ts ts' →
  ∀ st : state,
    PState.initmem st = imem → PState.events st = mem → PState.tstate tid st = ts →
    rtc InstructionTransition st (replace_thread st tid ts').
Proof.
  intro Htrace. induction Htrace as [ts Hterm|ts mid fin iis Hterm Hinst Htail IH];
    intros st Himem Hmem Hts.
  - rewrite <- Hts, replace_thread_self. apply rtc_refl.
  - eapply rtc_l with (y := replace_thread st tid mid).
    + exists tid. split.
      * unfold CPState.terminated_tid. rewrite Hts. exact Hterm.
      * apply (run_tid_fixed_history st tid mid iis).
        rewrite Himem, Hmem, Hts. exact Hinst.
    + rewrite <- (replace_thread_twice st tid mid fin).
      apply IH; [exact Himem|exact Hmem|apply replace_thread_same].
Qed.

Lemma serialize_thread_list (tids : list (fin n))
    (targets : vec prom.(Promising.tState) n) (st : state) :
  NoDup tids →
  (∀ tid, tid ∈ tids →
    ThreadInstructionExecution prom tid (PState.initmem st) isem term
      (PState.events st) (PState.tstate tid st) (targets !!! tid)) →
  ∃ st', rtc InstructionTransition st st' ∧
    PState.initmem st' = PState.initmem st ∧ PState.events st' = PState.events st ∧
    (∀ tid, tid ∈ tids → PState.tstate tid st' = targets !!! tid) ∧
    (∀ tid, tid ∉ tids → PState.tstate tid st' = PState.tstate tid st).
Proof.
  revert st. induction tids as [|tid tids IH]; intros st Hnodup Htraces.
  - exists st. repeat split; try reflexivity; [apply rtc_refl|]. intros i Hi. inversion Hi.
  - apply NoDup_cons in Hnodup as [Hnotin Hnodup].
    set (mid := replace_thread st tid (targets !!! tid)).
    assert (Hfirst : rtc InstructionTransition st mid).
    { unfold mid. eapply one_thread_serializes; [apply Htraces; left; reflexivity|..]; reflexivity. }
    assert (Htail : ∀ i, i ∈ tids →
      ThreadInstructionExecution prom i (PState.initmem mid) isem term
        (PState.events mid) (PState.tstate i mid) (targets !!! i)).
    { intros i Hi. unfold mid. rewrite replace_thread_other by set_solver.
      apply Htraces. right. exact Hi. }
    destruct (IH mid Hnodup Htail) as [last [Hsteps [Himem [Hmem [Hdone Hframe]]]]].
    exists last. split; [eapply rtc_trans; eassumption|].
    split; [exact Himem|]. split; [exact Hmem|]. split.
    + intros i Hi. apply elem_of_cons in Hi as [->|Hi].
      * rewrite Hframe by exact Hnotin. apply replace_thread_same.
      * apply Hdone, Hi.
    + intros i Hi. rewrite Hframe by set_solver.
      unfold mid. apply replace_thread_other. set_solver.
Qed.

Lemma serialize_all_threads (st final : state) :
  PState.initmem final = PState.initmem st → PState.events final = PState.events st →
  (∀ tid, ThreadInstructionExecution prom tid (PState.initmem st) isem term
    (PState.events st) (PState.tstate tid st) (PState.tstate tid final)) →
  rtc InstructionTransition st final.
Proof.
  intros Himem Hmem Htraces.
  destruct (serialize_thread_list (enum (fin n)) (PState.tstates final) st
    (NoDup_enum (fin n)) (λ tid _, Htraces tid))
    as [last [Hsteps [Himem' [Hmem' [Hdone _]]]]].
  assert (Hstates : PState.tstates last = PState.tstates final).
  { apply vec_eq. intro i. apply Hdone. apply elem_of_enum. }
  assert (last = final).
  { destruct last, final. cbn in *. congruence. }
  subst last. exact Hsteps.
Qed.

Lemma instruction_transition_any_fuel fuel st st' :
  InstructionTransition st st' →
  Exec.elem_of_results (st', None) (CPState.run_transition isem prom term fuel st).
Proof.
  intros [tid [Htid Hrun]]. unfold CPState.run_transition.
  eapply elem_of_bind_intro; [apply elem_of_mGet|].
  destruct (decide (CPState.terminated prom term st)) as [Hall|Hnot].
  - exfalso. unfold CPState.terminated, fforallb in Hall.
    apply true_eq_true in Hall.
    pose proof (proj1 (@List.forallb_forall (fin n)
      (CPState.terminated_tid prom term st) (enum (fin n))) Hall) as Hall'.
    assert (Hin : List.In tid (enum (fin n))).
    { apply list_elem_of_In, elem_of_enum. }
    specialize (Hall' tid Hin). rewrite Htid in Hall'. discriminate.
  - eapply elem_of_bind_intro; [|apply elem_of_mret].
    eapply run_step_intro; [exact Htid|right; exact Hrun].
Qed.

Lemma instruction_trace_run initMs st final
    (pt : CPState.terminated prom term final) :
  Exec.elem_of_results () (CPState.validate_final prom final) →
  rtc InstructionTransition st final →
  ∃ cost, ∀ fuel, cost < fuel →
    Exec.elem_of_results
      (final, CPState.to_final_archState (CPState.make_final prom term final pt))
      (opModel.run (@CPState.opmodel isem prom n) fuel term initMs st).
Proof.
  intros Hvalid Htrace. induction Htrace as [st|st mid final Hstep Htail IH].
  - exists 0. intros [|fuel] Hfuel; [lia|]. cbn [opModel.run].
    eapply elem_of_bind_intro.
    + apply run_transition_some_intro. exact Hvalid.
    + apply elem_of_mret.
  - destruct (IH pt Hvalid) as [cost Hrun].
    exists (S cost). intros [|fuel] Hfuel; [lia|]. cbn [opModel.run].
    eapply elem_of_bind_intro.
    + apply instruction_transition_any_fuel. exact Hstep.
    + apply Hrun. lia.
Qed.
End Serialization.
