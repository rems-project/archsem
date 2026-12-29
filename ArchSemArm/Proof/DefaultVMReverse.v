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

(** From the production cached search to direct runs. The proof reconstructs
    the final register product, serializes each thread, and isolates the two
    ways that replay of earlier promises and cached results can fail. *)
From ASCommon Require Import Options Common Exec FMon StateT.
From ArchSem Require Import GenPromising.
From ArchSemArm Require Import ArmInst VMPromising.
From ArchSemArm.Proof Require Import DefaultVM.
From ArchSemArm.Proof Require Import DefaultVMFacts DefaultVMGrowth DefaultVMSerialize.

#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

(** Select one witness for each member of a finite vector. *)
Lemma choose_states {A n} (P : fin n → A → Prop) :
  (∀ tid, ∃ x, P tid x) → ∃ v : vec A n, ∀ tid, P tid (v !!! tid).
Proof.
  induction n as [|n IH].
  - intros _. exists [#]. intros i. inversion i.
  - intros H. destruct (H 0%fin) as [x Hx].
    destruct (IH (λ i, P (FS i)) (λ i, H (FS i))) as [xs Hxs].
    exists (x ::: xs). intros i. inv_fin i; [exact Hx|apply Hxs].
Qed.

(** The fuel argument follows PromiseFirstSailNoFuel at 0bfabe7 with
    the default termination and discard checks. *)
Lemma execution_bind_ext {St E A B} (e : Exec.t St E A)
    (k k' : A → Exec.t St E B) st :
  (∀ mid a, Exec.elem_of_results (mid, a) (e st) → k a mid = k' a mid) →
  (e ≫= k) st = (e ≫= k') st.
Proof.
  intro H. unfold mbind, Exec.mbind_inst.
  unfold mbind, Exec.res_mbind_inst.
  apply f_equal. apply List.map_ext_in. intros [mid a] Hin. apply H.
  apply list_elem_of_In. exact Hin.
Qed.

Section Saturation.
Context (prom : Promising.Model) (isem : iMon ()) {n : nat}
  (term : terminationCondition n) (tid : fin n) (imem : memoryMap).
Local Notation ppState :=
  (list prom.(Promising.mEvent) *
    PPState.t prom.(Promising.tState) prom.(Promising.mEvent) prom.(Promising.iis))%type.

(** Once no branch ends in OutOfFuel, larger budgets give exactly the same
    successes and errors. This includes discarded branches and requires no
    syntactic restriction on the instruction semantics. *)
Lemma completed_search_fuel_irrelevant fuel fuel' base (st : ppState) :
  fuel ≤ fuel' →
  (∀ next, ¬ Exec.elem_of_results (next, CPState.OutOfFuel)
    (CPState.run_to_termination isem prom term tid imem fuel base st)) →
  CPState.run_to_termination isem prom term tid imem fuel base st =
  CPState.run_to_termination isem prom term tid imem fuel' base st.
Proof.
  revert fuel' st.
  induction fuel as [|fuel IH]; intros [|fuel'] [proms [ts mem iis]] Hfuel Hcomplete;
    try lia; [reflexivity| |].
  all: cbn [CPState.run_to_termination] in Hcomplete |- *.
  all: apply execution_bind_ext; intros mid ts0 Hget;
    apply elem_of_mget_inv in Hget as [-> ->].
  all: cbn -[CPState.terminated_ts] in Hcomplete |- *.
  all: destruct (decide (base < prom.(Promising.tState_min_new_prom_view) ts))
    as [Hstop|Hstop]; [reflexivity|].
  all: destruct (CPState.terminated_ts prom (term !!! tid) ts) eqn:Hterm;
    rewrite Hterm; [reflexivity|].
  - exfalso. apply (Hcomplete (proms, PPState.Make ts mem iis)).
    eapply elem_of_bind_intro; [apply elem_of_mget|].
    cbn -[CPState.terminated_ts]. rewrite decide_False by exact Hstop.
    rewrite Hterm.
    apply elem_of_mret.
  - apply execution_bind_ext. intros reset [] Hreset.
    apply execution_bind_ext. intros after [] Hinst.
    erewrite IH; [reflexivity|lia|].
    intros next Hout. apply (Hcomplete next).
    eapply elem_of_bind_intro; [apply elem_of_mget|].
    cbn -[CPState.terminated_ts]. rewrite decide_False by exact Hstop.
    rewrite Hterm.
    eapply elem_of_bind_intro; [exact Hreset|].
    eapply elem_of_bind_intro; [exact Hinst|]. exact Hout.
Qed.

Lemma complete_enumeration_fuel_irrelevant fuel fuel' ts mem :
  fuel ≤ fuel' →
  (CPState.enumerate_results isem prom term tid imem fuel ts mem)
    .(CPState.out_of_fuel prom) = false →
  CPState.enumerate_results isem prom term tid imem fuel ts mem =
  CPState.enumerate_results isem prom term tid imem fuel' ts mem.
Proof.
  intros Hfuel Hcomplete. unfold CPState.enumerate_results in *.
  rewrite (completed_search_fuel_irrelevant fuel fuel' (length mem)
    ([], PPState.Make ts mem prom.(Promising.iis_init)) Hfuel); [reflexivity|].
  intros next Hout. cbn in Hcomplete.
  apply bool_decide_eq_false in Hcomplete. apply Hcomplete.
  exists CPState.OutOfFuel. split; [|exact I].
  apply list_elem_of_fmap. exists (next, CPState.OutOfFuel).
  split; [reflexivity|exact Hout].
Qed.
End Saturation.

(** Only the forward implication of [cprodn_spec] is used. A direct
    induction avoids the extensionality axioms used by that equivalence. *)
Lemma product_member {A n} (choices : vec (list A) n) (xs : vec A n) :
  xs ∈ cprodn choices → ∀ tid, xs !!! tid ∈ choices !!! tid.
Proof.
  revert xs. induction choices as [|n hd tl IH]; intros xs H tid.
  - inversion tid.
  - cbn [cprodn] in H. apply list_elem_of_fmap in H as ([x rest] & -> & H).
    apply list_elem_of_cprod in H as [Hx Hr].
    inv_fin tid; [exact Hx|apply IH; exact Hr].
Qed.

Import VMPromising.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

Section Cache.
Context (bbm : bool) {n : nat} (isem : iMon ()) (term : terminationCondition n).
Local Notation prom := (VMPromising bbm).
Local Notation state := (PState.t TState.t Ev.t n).
Local Notation pfstate := (@CPState.pf_t prom n).

Definition effective fuel (pst : pfstate) :=
  let st := CPState.pstate prom pst in
  vimap (λ tid ts, if CPState.enum_cache prom pst !!! tid is Some res then res else
    CPState.enumerate_results isem prom term tid (PState.initmem st) fuel ts (PState.events st))
    (PState.tstates st).

Local Notation final := {s & archState.is_terminated term s}.

Definition valid_regs (st : state) (tid : fin n) (res : CPState.EnumerationResult prom) :=
  let checked := map (λ ts, (ts, prom.(Promising.check_valid_end) tid (PState.initmem st)
         ts (PState.events st))) (CPState.final_states prom res) in
  remove_dups (omap (λ '(ts, errs), if errs is [] then Some (prom.(Promising.tState_regs) ts)
                                    else None) checked).

Definition fresh fuel (st : state) (tid : fin n) :=
  CPState.enumerate_results isem prom term tid (PState.initmem st) fuel
    (PState.tstate tid st) (PState.events st).

Definition selected fuel (pst : pfstate) (tid : fin n) ev :=
  ev ∈ prom.(Promising.filter_promises) n tid (PState.events (CPState.pstate prom pst))
      (CPState.promises prom (effective fuel pst !!! tid)).

Lemma pf_step_inv fuel (pst pst' : pfstate) ans :
  Exec.elem_of_results (pst', ans) (CPState.run_transition_promise_first isem prom term fuel pst) →
  let st := CPState.pstate prom pst in
  match ans with
  | None => ∃ tid ev, selected fuel pst tid ev ∧
      PState.promise prom ev st = Ok (CPState.pstate prom pst')
  | Some fsig =>
      let fs := projT1 fsig in
      archState.memory fs = prom.(Promising.memory_snapshot) (PState.initmem st) (PState.events st) ∧
      archState.address_space fs = prom.(Promising.address_space) ∧
      ∀ tid, archState.regs fs !!! tid ∈ valid_regs st tid (effective fuel pst !!! tid)
  end.
Proof.
  unfold CPState.run_transition_promise_first. intro Hrun.
  apply elem_of_bind_elim in Hrun as (pst0 & read & Hget & Hrest).
  apply elem_of_mGet_inv in Hget as [-> ->].
  fold (effective fuel pst) in Hrest.
  apply elem_of_bind_elim in Hrest as (s & [] & Hg & Hrest).
  apply elem_of_guard_discard_unit_inv in Hg as ->.
  apply elem_of_bind_elim in Hrest as (pst1 & opt & Hopt & Hbranch).
  apply elem_of_mchoosel_inv in Hopt as [-> Hopt].
  destruct opt as [|[|[|opt]]]; cbn beta iota zeta in Hbranch.
  - apply elem_of_bind_elim in Hbranch as (pst2 & tid & Htid & Hrest).
    apply elem_of_mchoosel_inv in Htid as [-> _].
    apply elem_of_bind_elim in Hrest as (pst3 & ev & Hev & Hrest).
    apply elem_of_lift_res_inv in Hev as [-> Hev].
    unfold CPState.choose_promise in Hev. apply elem_of_res_mchoosel_inv in Hev.
    apply elem_of_bind_elim in Hrest as (pst4 & next & Hpromise & Hrest).
    apply elem_of_lift_res_inv in Hpromise as [-> Hpromise].
    apply lift_result_res_success in Hpromise.
    apply elem_of_bind_elim in Hrest as (pst5 & u & Hset & Hret).
    destruct u. apply elem_of_mSetv_inv in Hset. subst pst5.
    apply elem_of_mret_inv in Hret as [-> ->].
    exists tid, ev. split; [exact Hev|exact Hpromise].
  - apply elem_of_bind_elim in Hbranch as (s & [] & Hg & Hrest).
    apply elem_of_guard_discard_unit_inv in Hg as ->.
    apply elem_of_bind_elim in Hrest as (s & b & Hb & Hrest).
    apply elem_of_mchoosel_inv in Hb as [-> _].
    destruct b.
    { apply elem_of_bind_elim in Hrest as (? & ? & ? & Hthrow). inversion Hthrow. }
    apply elem_of_bind_elim in Hrest as (s & rs & Hrs & Hrest).
    apply elem_of_mchoosel_inv in Hrs as [-> Hrs].
    apply elem_of_bind_elim in Hrest as (s & pt & Hg & Hrest).
    apply elem_of_mret_inv in Hrest as [_ ->].
    split; [reflexivity|]. split; [reflexivity|].
    intro tid. apply product_member with (tid := tid) in Hrs.
    rewrite vlookup_map in Hrs. unfold vimap in Hrs.
    rewrite lookup_fun_to_vec, vlookup_map in Hrs. exact Hrs.
  - apply elem_of_bind_elim in Hbranch as (? & ? & ? & Hthrow). inversion Hthrow.
  - match type of Hbranch with context [if ?b then _ else _] => destruct b end;
      inversion Hbranch.
Qed.

Lemma valid_regs_witness st tid res regs :
  regs ∈ valid_regs st tid res →
  ∃ ts, ts ∈ CPState.final_states prom res ∧
    prom.(Promising.check_valid_end) tid (PState.initmem st) ts (PState.events st) = [] ∧
    prom.(Promising.tState_regs) ts = regs.
Proof.
  unfold valid_regs. intro H. apply elem_of_remove_dups, list_elem_of_omap in H.
  destruct H as ([ts errs] & Hmember & Hregs).
  apply list_elem_of_fmap in Hmember as (ts' & Heq & Hmem).
  injection Heq as Heq Herr. subst ts'. destruct errs; [|discriminate].
  exists ts. split; [exact Hmem|]. split; [symmetry; exact Herr|]. by injection Hregs.
Qed.

Lemma validate (st : state) :
  PState.nopromises prom st →
  PState.check_valid_end prom st = [] →
  Exec.elem_of_results () (CPState.validate_final prom st).
Proof.
  intros Hdone Herr. unfold CPState.validate_final, guard_discard.
  destruct (decide (CPState.nopromises prom st)) as [p|p]; [|contradiction].
  eapply elem_of_res_bind_intro with (a := p).
  - left.
  - rewrite Herr. left.
Qed.

Definition direct_run (init : archState n) (st : state) fuel fs :=
  ∃ last (pt : archState.is_terminated term fs),
    Exec.elem_of_results (last, existT (P := archState.is_terminated term) fs pt)
      (opModel.run (@CPState.opmodel isem prom n) fuel term init st).

Lemma serialize_valid_regs init fuel (st : state) (fs : archState n) :
  archState.memory fs = prom.(Promising.memory_snapshot) (PState.initmem st) (PState.events st) →
  archState.address_space fs = prom.(Promising.address_space) →
  (∀ tid, archState.regs fs !!! tid ∈ valid_regs st tid (fresh fuel st tid)) →
  ∃ cost, ∀ f, cost < f → direct_run init st f fs.
Proof.
  intros Hmem Hspace Hregs.
  destruct (choose_states _ (λ tid, valid_regs_witness _ _ _ _ (Hregs tid))) as [targets Hts].
  set (last := PState.Make targets (PState.initmem st) (PState.events st)).
  assert (Htrace : ∀ tid, prom.(Promising.tState_nopromises) (PState.tstate tid last) ∧
      ThreadInstructionExecution prom tid (PState.initmem st) isem term (PState.events st)
        (PState.tstate tid st) (PState.tstate tid last)).
  { intro tid. eapply enumerated_final_thread_execution with (fuel := fuel).
    - apply VMMemoryGrowth.outcome_memory_growth.
    - exact (proj1 (Hts tid)). }
  assert (Hterm : PState.terminated prom term last).
  { unfold PState.terminated, fforallb. apply true_eq_true.
    apply List.forallb_forall. intros tid _.
    unfold PState.terminated_tid.
    assert (Hend : ∀ x y, ThreadInstructionExecution prom tid (PState.initmem st) isem term
      (PState.events st) x y → PState.terminated_ts prom (term !!! tid) y = true).
    { intros x y H. induction H; assumption. }
    eapply Hend. apply Htrace. }
  assert (Hvalid : Exec.elem_of_results () (CPState.validate_final prom last)).
  { apply validate.
    - unfold PState.nopromises, fforallb. apply true_eq_true.
      apply List.forallb_forall. intros tid _. apply true_eq_true. exact (proj1 (Htrace tid)).
    - unfold PState.check_valid_end.
      induction (enum (fin n)) as [|tid tids IH]; [reflexivity|].
      cbn [map List.concat]. rewrite IH, app_nil_r. exact (proj1 (proj2 (Hts tid))). }
  assert (Hstate : PState.to_archState prom last = fs).
  { destruct fs as [regs mem space]. unfold PState.to_archState.
    cbn in Hmem, Hspace. f_equal; try symmetry; try assumption.
    symmetry. apply vec_eq. intro i. rewrite vlookup_map. exact (proj2 (proj2 (Hts i))). }
  pose proof (serialize_all_threads prom isem term st last eq_refl eq_refl (λ tid, proj2 (Htrace tid)))
    as Hsteps.
  destruct (instruction_trace_run prom isem term init st last Hterm Hvalid Hsteps) as [cost Hrun].
  exists cost. intros f Hf. subst fs. exists last, (PState.terminated_to_archState prom term last Hterm).
  apply Hrun, Hf.
Qed.

Lemma promise_select_tid_intro fuel (st : state) (tid : fin n) ev :
  ev ∈ prom.(Promising.filter_promises) n tid (PState.events st)
    ((CPState.enumerate_results isem prom term tid
          (CPState.initmem st) fuel (PState.tstate tid st)
          (PState.events st)).(CPState.promises prom)) →
  Exec.elem_of_results ev
    (@CPState.promise_select_tid isem prom n term fuel st tid).
Proof.
  unfold CPState.promise_select_tid.
  intro Hev. match goal with |- context[if ?b then _ else _] => destruct b end.
  - eapply elem_of_res_bind_intro with (a := false).
    + change (Exec.elem_of_results false
        (mchoosef bool : Exec.res string bool)).
      unfold mchoosef.
      apply elem_of_res_mchoosel.
      set_solver.
    + apply elem_of_res_mchoosel.
      exact Hev.
  - apply elem_of_res_mchoosel.
    exact Hev.
Qed.

Definition available fuel (st : state) (tid : fin n) ev :=
  ev ∈ prom.(Promising.filter_promises) n tid (PState.events st)
      (CPState.promises prom (fresh fuel st tid)).

#[local] Instance available_dec fuel st tid ev :
  Decision (available fuel st tid ev).
Proof. unfold available. apply list_elem_of_dec. Defined.

Lemma mget_bind {St A B E} (f : St → A) (k : A → Exec.t St E B) st :
  (mget f ≫= k) st = k (f st) st.
Proof.
  change (Exec.merge (k (f st) st) (Exec.make [] []) = k (f st) st).
  destruct (k (f st) st). unfold Exec.merge. cbn. by rewrite !app_nil_r.
Qed.

Lemma terminated_no_promises (model : Promising.Model) fuel (tid : fin n) imem ts mem :
  CPState.terminated_ts model (term !!! tid) ts = true →
  CPState.promises model (CPState.enumerate_results isem model term tid imem fuel ts mem) = [].
Proof.
  intro Hterm. unfold CPState.enumerate_results.
  destruct fuel; cbn [CPState.run_to_termination];
    rewrite mget_bind; cbn [compose snd PPState.state]; rewrite Hterm;
    destruct (decide (length mem < model.(Promising.tState_min_new_prom_view) ts));
    unfold guard_discard; destruct (decide (model.(Promising.tState_nopromises) ts));
    cbv [Exec.success_state_list mbind Exec.mbind_inst Exec.res_mbind_inst Exec.merge
      mret Exec.mret_inst Exec.res_mret_inst Exec.results Exec.errors]; reflexivity.
Qed.

Lemma available_running fuel st tid ev :
  available fuel st tid ev → PState.terminated_tid prom term st tid = false.
Proof.
  unfold PState.terminated_tid. destruct (PState.terminated_ts prom (term !!! tid)
    (PState.tstate tid st)) eqn:Hterm; [|intros _; exact Hterm].
  assert (Hempty : CPState.promises prom (fresh fuel st tid) = [])
    by exact (terminated_no_promises prom fuel tid (PState.initmem st)
      (PState.tstate tid st) (PState.events st) Hterm).
  unfold available. rewrite Hempty.
  change (ev ∈ filter_commuting_promises n tid (PState.events st) [] →
    PState.terminated_ts prom (term !!! tid) (PState.tstate tid st) = false).
  unfold filter_commuting_promises. destruct (PState.events st); inversion 1.
Qed.

Lemma direct_promise fuel (st st' : state) (tid : fin n) ev :
  PState.terminated_tid prom term st tid = false →
  available fuel st tid ev →
  PState.promise prom ev st = Ok st' →
  Exec.elem_of_results (st', None) (CPState.run_transition isem prom term fuel st).
Proof.
  intros Htid Hav Hev. unfold CPState.run_transition.
  eapply elem_of_bind_intro; [apply elem_of_mGet|].
  destruct (decide (CPState.terminated prom term st)) as [Hall|Hnot].
  - exfalso. unfold CPState.terminated, fforallb in Hall. apply true_eq_true in Hall.
    apply List.forallb_forall with (x := tid) in Hall; [congruence|].
    apply list_elem_of_In, elem_of_enum.
  - eapply elem_of_bind_intro; [|apply elem_of_mret].
    eapply run_step_intro; [exact Htid|left]. exists ev, st'.
    split; [apply promise_select_tid_intro; exact Hav|]. by split.
Qed.

Definition cold (st : state) := CPState.PFMake prom st (vreplicate n None).

Lemma fresh_if_empty fuel pst tid :
  CPState.enum_cache prom pst !!! tid = None →
  effective fuel pst !!! tid = fresh fuel (CPState.pstate prom pst) tid.
Proof. intro H. unfold effective, vimap. rewrite lookup_fun_to_vec, H. reflexivity. Qed.

(** A complete cached run with no promise transitions can always be
    serialized. No restriction on code, number of threads or ISA is needed. *)
Theorem reverse_without_promises init st fuel last (ans : final) :
  PState.from_archState prom init = Ok st →
  Exec.elem_of_results (last, Some ans)
    (CPState.run_transition_promise_first isem prom term fuel (cold st)) →
  ∃ cost, ∀ f, cost < f →
    ∃ pt, archModel.Res.FinalState (projT1 ans) pt ∈ VMPromising_exe bbm isem f n term init.
Proof.
  intros Hinit Hstep.
  destruct (pf_step_inv _ _ _ _ Hstep) as (Hm & Hsp & Hr).
  assert (Hrs : ∀ tid, archState.regs (projT1 ans) !!! tid ∈ valid_regs st tid (fresh fuel st tid)).
  { intro tid. specialize (Hr tid). rewrite fresh_if_empty in Hr; [exact Hr|].
    apply vlookup_replicate. }
  destruct (serialize_valid_regs init fuel st _ Hm Hsp Hrs) as (cost & Hrun).
  exists cost. intros f Hf. destruct (Hrun f Hf) as (fin & pt & Hfin).
  exists pt. eapply direct_final_state_intro; eassumption.
Qed.

Definition pf_run (init : archState n) (pst : pfstate) fuel fs :=
  ∃ last (pt : archState.is_terminated term fs),
    Exec.elem_of_results (last, existT (P := archState.is_terminated term) fs pt)
      (opModel.run (@CPState.opmodel_pf isem prom n) fuel term init pst).

(** A selected promise is lost only if it came from a cache that differs
    from fresh enumeration, or if that enumeration actually ran out of fuel
    and increasing its budget removed the candidate. *)
Definition lost fuel extra pst tid ev :=
  let st := CPState.pstate prom pst in
  ((∃ cached, CPState.enum_cache prom pst !!! tid = Some cached) ∧
    ¬ available fuel st tid ev) ∨
  (available fuel st tid ev ∧
    CPState.out_of_fuel prom (fresh fuel st tid) = true ∧
    ¬ available (fuel + extra) st tid ev).

Lemma classify_loss fuel extra pst tid ev :
  selected fuel pst tid ev →
  (PState.terminated_tid prom term (CPState.pstate prom pst) tid = true ∨
    ¬ available (fuel + extra) (CPState.pstate prom pst) tid ev) →
  lost fuel extra pst tid ev.
Proof.
  intros Hsel Hfail. set (st := CPState.pstate prom pst).
  destruct (decide (available fuel st tid ev)) as [Ha|Ha].
  - right. split; [exact Ha|].
    destruct Hfail as [Ht|Hfail].
    { pose proof (available_running _ _ _ _ Ha) as Hrun. unfold st in Hrun. congruence. }
    split; [|exact Hfail].
    destruct (CPState.out_of_fuel prom (fresh fuel st tid)) eqn:Ho; [exact Ho|].
    exfalso. apply Hfail.
    pose proof (complete_enumeration_fuel_irrelevant prom isem term tid
      (PState.initmem st) fuel (fuel + extra) (PState.tstate tid st) (PState.events st)
      ltac:(lia) Ho) as Heq.
    change (fresh fuel st tid = fresh (fuel + extra) st tid) in Heq.
    fold st. unfold available. rewrite <- Heq. exact Ha.
  - left. split; [|exact Ha].
    destruct (CPState.enum_cache prom pst !!! tid) eqn:He; [eauto|].
    exfalso. apply Ha. unfold selected in Hsel.
    rewrite (fresh_if_empty _ _ _ He) in Hsel. exact Hsel.
Qed.

(** A local failure of lockstep replay on an actual successful PF run.
    The direct budget exceeds the PF budget by [extra] at each promise.
    No failure of this replay strategy by itself rules out another run. *)
Inductive replay_gap (init fs : archState n) (extra : nat) : nat → pfstate → Prop :=
| gap_final k pst last (pt : archState.is_terminated term fs) tid cached :
    Exec.elem_of_results (last, Some (existT (P := archState.is_terminated term) fs pt))
      (CPState.run_transition_promise_first isem prom term (S k) pst) →
    CPState.enum_cache prom pst !!! tid = Some cached →
    archState.regs fs !!! tid ∈ valid_regs (CPState.pstate prom pst) tid cached →
    archState.regs fs !!! tid ∉ valid_regs (CPState.pstate prom pst) tid
      (fresh (S k) (CPState.pstate prom pst) tid) →
    replay_gap init fs extra (S k) pst
| gap_promise k pst next tid ev :
    Exec.elem_of_results (next, None)
      (CPState.run_transition_promise_first isem prom term (S k) pst) →
    selected (S k) pst tid ev →
    PState.promise prom ev (CPState.pstate prom pst) = Ok (CPState.pstate prom next) →
    pf_run init next k fs →
    lost (S k) extra pst tid ev →
    replay_gap init fs extra (S k) pst
| gap_later k pst next :
    Exec.elem_of_results (next, None)
      (CPState.run_transition_promise_first isem prom term (S k) pst) →
    Exec.elem_of_results (CPState.pstate prom next, None)
      (CPState.run_transition isem prom term (S k + extra) (CPState.pstate prom pst)) →
    replay_gap init fs extra k next →
    replay_gap init fs extra (S k) pst.

Lemma replay_or_gap init fs fuel pst :
  pf_run init pst fuel fs →
  ∃ bound, ∀ extra, bound < extra →
    direct_run init (CPState.pstate prom pst) (fuel + extra) fs ∨
    replay_gap init fs extra fuel pst.
Proof.
  revert pst. induction fuel as [|k IH]; intros pst (last & pt & Hrun).
  { inversion Hrun. }
  cbn [opModel.run] in Hrun.
  apply elem_of_bind_elim in Hrun as (next & [ans|] & Hstep & Htail).
  - apply elem_of_mret_inv in Htail as [_ <-].
    destruct (pf_step_inv _ _ _ _ Hstep) as (Hm & Hspace & Hregs).
    set (st := CPState.pstate prom pst).
    destruct (decide (∃ tid, archState.regs fs !!! tid ∉
      valid_regs st tid (fresh (S k) st tid))) as [[tid Hlost]|Hall].
    + exists 0. intros extra _. right.
      specialize (Hregs tid).
      destruct (CPState.enum_cache prom pst !!! tid) as [cached|] eqn:He.
      * eapply gap_final; [exact Hstep|exact He| |exact Hlost].
        unfold effective, vimap in Hregs. rewrite lookup_fun_to_vec, He in Hregs. exact Hregs.
      * rewrite (fresh_if_empty _ _ _ He) in Hregs. contradiction.
    + assert (Hfresh : ∀ tid, archState.regs fs !!! tid ∈ valid_regs st tid (fresh (S k) st tid)).
      { intro tid. destruct (decide (archState.regs fs !!! tid ∈
          valid_regs st tid (fresh (S k) st tid))) as [H|H]; [exact H|].
        exfalso. apply Hall. by exists tid. }
      destruct (serialize_valid_regs init (S k) st fs Hm Hspace Hfresh) as [cost Hcost].
      exists cost. intros extra Hextra. left. apply Hcost. lia.
  - destruct (pf_step_inv _ _ _ _ Hstep) as (tid & ev & Hsel & Hev).
    assert (Hpf : pf_run init next k fs) by (exists last, pt; exact Htail).
    destruct (IH next Hpf) as (bound & Hreplay).
    exists bound. intros extra Hextra.
    set (st := CPState.pstate prom pst).
    destruct (PState.terminated_tid prom term st tid) eqn:Ht.
    { right. eapply gap_promise; [exact Hstep|exact Hsel|exact Hev|exact Hpf|].
      apply classify_loss; [exact Hsel|by left]. }
    destruct (decide (available (S k + extra) st tid ev)) as [Hav|Hav].
    2: { right. eapply gap_promise; [exact Hstep|exact Hsel|exact Hev|exact Hpf|].
         apply classify_loss; [exact Hsel|by right]. }
    pose proof (direct_promise _ _ _ _ _ Ht Hav Hev) as Hd.
    destruct (Hreplay extra Hextra) as [(fin & q & Hfin)|Hgap].
    + left. exists fin, q. cbn [Nat.add opModel.run].
      eapply elem_of_bind_intro; [exact Hd|exact Hfin].
    + right. eapply gap_later; eassumption.
Qed.

(** The reverse direction for the actual cached runner, reduced to two
    observable differences on its successful executions. *)
Theorem reverse_reduction init fs fuel (pt : archState.is_terminated term fs) :
  archModel.Res.FinalState fs pt ∈ VMPromising_pf bbm isem fuel n term init →
  ∃ st bound, PState.from_archState prom init = Ok st ∧
    ∀ extra, bound < extra →
      (∃ q, archModel.Res.FinalState fs q ∈ VMPromising_exe bbm isem (fuel + extra) n term init) ∨
      replay_gap init fs extra fuel (cold st).
Proof.
  unfold VMPromising_pf, Promising_to_Modelc_pf, opModel.to_archModel.
  cbn [CPState.opmodel_pf opModel.init].
  destruct (PState.from_archState prom init) as [st|err] eqn:Hinit.
  - intro H.
    destruct (final_state_from_exec_inv
      (opModel.run (@CPState.opmodel_pf isem prom n) fuel term init)
      (cold st) fs pt H) as (last & [fs' q] & Hrun & Heq).
    cbn in Heq. subst fs'.
    assert (Hpf : pf_run init (cold st) fuel fs) by (exists last, q; exact Hrun).
    destruct (replay_or_gap _ _ _ _ Hpf) as [bound Hreplay].
    exists st, bound. split; [reflexivity|]. intros extra Hextra.
    destruct (Hreplay extra Hextra) as [(fin & r & Hfin)|Hgap]; [|by right].
    left. exists r. eapply direct_final_state_intro; eassumption.
  - intro H. cbn in H. set_unfold in H. inversion H.
Qed.
End Cache.
