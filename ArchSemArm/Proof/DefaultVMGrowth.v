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

(** Memory growth and instruction replay for the default VM. Adapted from
    PromiseFirstExecutionCurrent and PromiseFirstVMExecutionCurrent at 0bfabe7. *)
From ASCommon Require Import Options Common Exec FMon StateT.
From ArchSem Require Import GenPromising.
From ArchSemArm Require Import ArmInst VMPromising.
From ArchSemArm.Proof Require Import DefaultVMFacts.

#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

(** A successful outcome either leaves memory unchanged, or prepends at least
    one event and reports a prerequisite view no later than the old memory.
    This bound makes the first new event visible to the promise collector. *)
Definition OutcomeMemoryGrowth (prom : Promising.Model) : Prop :=
  ∀ n (tid : fin n) initmem out ppst ppst' ret vpre,
    Exec.elem_of_results (ppst', (ret, vpre))
      (prom.(Promising.handle_outcome) n tid initmem out ppst) →
    PPState.mem ppst' = PPState.mem ppst ∨
    ∃ extra pre,
      extra ≠ [] ∧
      PPState.mem ppst' = (extra ++ PPState.mem ppst)%list ∧
      vpre = Some pre ∧ pre ≤ length (PPState.mem ppst).

Section Exploration.
Context (prom : Promising.Model) {n : nat} (tid : fin n) (initmem : memoryMap).
Local Notation mEvent := prom.(Promising.mEvent).
Local Notation ppState :=
  (PPState.t prom.(Promising.tState) mEvent prom.(Promising.iis)).

Lemma collect_outcome_inv base out proms (ppst : ppState)
    proms' ppst' (ret : eff_ret out) :
  Exec.elem_of_results ((proms', ppst'), ret)
    (CPState.run_outcome_with_promise prom tid initmem base out (proms, ppst)) →
  ∃ vpre,
    Exec.elem_of_results (ppst', (ret, vpre))
      (prom.(Promising.handle_outcome) n tid initmem out ppst) ∧
    proms' =
      match vpre with
      | Some pre => if decide (pre ≤ base) then
          (take (length (PPState.mem ppst') - length (PPState.mem ppst))
            (PPState.mem ppst') ++ proms)%list
        else proms
      | None => proms
      end.
Proof.
  unfold CPState.run_outcome_with_promise.
  intro Hrun.
  apply elem_of_bind_elim in Hrun as [start [len [Hlen Hrun]]].
  apply elem_of_mget_inv in Hlen as [-> ->].
  apply elem_of_bind_elim in Hrun
    as [pair_mid [[res vpre] [Hhandle Htail]]].
  apply elem_of_liftSt_inv in Hhandle as [pp_mid [-> Hhandle]].
  cbn in Hhandle.
  destruct vpre as [pre|].
  - destruct (decide (pre ≤ base)) as [Hle|Hgt].
    + apply elem_of_bind_elim in Htail as [pair_get [mem [Hget Htail]]].
      apply elem_of_mget_inv in Hget as [-> ->].
      apply elem_of_bind_elim in Htail as [pair_set [[] [Hset Hret]]].
      apply elem_of_mset_inv in Hset as ->.
      apply elem_of_mret_inv in Hret as [Heq ->].
      inversion Heq; subst proms' ppst'.
      exists (Some pre). split; [exact Hhandle|].
      rewrite decide_True by exact Hle. reflexivity.
    + apply elem_of_mret_inv in Htail as [Heq ->].
      inversion Heq; subst proms' ppst'.
      exists (Some pre). split; [exact Hhandle|].
      rewrite decide_False by exact Hgt. reflexivity.
  - apply elem_of_mret_inv in Htail as [Heq ->].
    inversion Heq; subst proms' ppst'.
    exists None. split; [exact Hhandle|reflexivity].
Qed.

Lemma collect_outcome_suffix base out proms (ppst : ppState)
    proms' ppst' ret :
  Exec.elem_of_results ((proms', ppst'), ret)
    (CPState.run_outcome_with_promise prom tid initmem base out (proms, ppst)) →
  ∃ extra, proms' = (extra ++ proms)%list.
Proof.
  intro Hrun.
  destruct (collect_outcome_inv _ _ _ _ _ _ _ Hrun) as [vpre [_ Hproms]].
  rewrite Hproms. destruct vpre as [pre|].
  - destruct (decide (pre ≤ base)); [eexists; reflexivity|exists []; reflexivity].
  - exists []. reflexivity.
Qed.

Lemma collect_outcome_empty base out proms (ppst : ppState) ppst' ret :
  OutcomeMemoryGrowth prom →
  length (PPState.mem ppst) = base →
  Exec.elem_of_results (([], ppst'), ret)
    (CPState.run_outcome_with_promise prom tid initmem base out (proms, ppst)) →
  proms = [] ∧ PPState.mem ppst' = PPState.mem ppst ∧
  Exec.elem_of_results (ppst', ret)
    ((prom.(Promising.handle_outcome) n tid initmem out |$> fst) ppst).
Proof.
  intros Hgrowth Hbase Hrun.
  destruct (collect_outcome_suffix _ _ _ _ _ _ _ Hrun) as [extra Hsuffix].
  symmetry in Hsuffix. apply app_eq_nil in Hsuffix as [_ Hproms].
  split; [exact Hproms|].
  destruct (collect_outcome_inv _ _ _ _ _ _ _ Hrun) as [vpre [Hout Hcol]].
  split.
  - destruct (Hgrowth n tid initmem out ppst ppst' ret vpre Hout)
      as [Hmem|[added [pre [Hnonempty [Hmem [Hv Hpre]]]]]]; [exact Hmem|].
    subst vpre. rewrite decide_True in Hcol by lia.
    symmetry in Hcol. apply app_eq_nil in Hcol as [Htake _].
    apply (f_equal (@length mEvent)) in Htake.
    rewrite length_take, Hmem, length_app in Htake.
    assert (0 < length added) by (destruct added; [contradiction|cbn; lia]).
    cbn in Htake. exfalso. lia.
  - exact (elem_of_fmap_intro ppst ppst' (ret, vpre)
      (prom.(Promising.handle_outcome) n tid initmem out) fst Hout).
Qed.

Lemma collect_instruction_suffix {A} base (mon : iMon A)
    proms (ppst : ppState) proms' ppst' ret :
  Exec.elem_of_results ((proms', ppst'), ret)
    (cinterp (CPState.run_outcome_with_promise prom tid initmem base)
      mon (proms, ppst)) →
  ∃ extra, proms' = (extra ++ proms)%list.
Proof.
  revert proms ppst proms' ppst' ret.
  induction mon as [r|call k IH]; intros proms ppst proms' ppst' ret Hrun;
    cbn in Hrun.
  - apply elem_of_mret_inv in Hrun as [Heq _].
    inversion Heq. exists []. reflexivity.
  - destruct call as [out|[choices]].
    + apply elem_of_bind_elim in Hrun
        as [[proms_mid pp_mid] [res [Hout Htail]]].
      destruct (collect_outcome_suffix _ _ _ _ _ _ _ Hout) as [a Ha].
      destruct (IH _ _ _ _ _ _ Htail) as [b Hb].
      exists (b ++ a)%list. rewrite Hb, Ha, app_assoc. reflexivity.
    + apply elem_of_bind_elim in Hrun as [pair_mid [res [Hchoose Htail]]].
      apply elem_of_mchoose_inv in Hchoose as ->.
      eapply IH. exact Htail.
Qed.

Lemma collect_instruction_empty {A} base (mon : iMon A)
    proms (ppst : ppState) ppst' ret :
  OutcomeMemoryGrowth prom →
  length (PPState.mem ppst) = base →
  Exec.elem_of_results (([], ppst'), ret)
    (cinterp (CPState.run_outcome_with_promise prom tid initmem base)
      mon (proms, ppst)) →
  proms = [] ∧ PPState.mem ppst' = PPState.mem ppst ∧
  Exec.elem_of_results (ppst', ret)
    (cinterp (λ out, prom.(Promising.handle_outcome) n tid initmem out |$> fst)
      mon ppst).
Proof.
  intro Hgrowth. revert proms ppst ppst' ret.
  induction mon as [r|call k IH]; intros proms ppst ppst' ret Hbase Hrun;
    cbn in Hrun |- *.
  - apply elem_of_mret_inv in Hrun as [Heq ->].
    inversion Heq; subst. repeat split; try reflexivity.
    apply elem_of_mret.
  - destruct call as [out|[choices]].
    + apply elem_of_bind_elim in Hrun
        as [[proms_mid pp_mid] [res [Hout Htail]]].
      destruct (collect_instruction_suffix _ (k res) _ _ _ _ _ Htail)
        as [extra Hsuffix].
      symmetry in Hsuffix. apply app_eq_nil in Hsuffix as [_ ->].
      destruct (collect_outcome_empty _ _ _ _ _ _ Hgrowth Hbase Hout)
        as [Hproms [Hmem Hout']].
      destruct (IH _ _ _ _ _ ltac:(rewrite Hmem; exact Hbase) Htail)
        as [_ [Hmem' Htail']].
      split; [exact Hproms|]. split; [congruence|].
      eapply elem_of_bind_intro; eassumption.
    + apply elem_of_bind_elim in Hrun as [pair_mid [res [Hchoose Htail]]].
      apply elem_of_mchoose_inv in Hchoose as ->.
      destruct (IH _ _ _ _ _ Hbase Htail) as [Hproms [Hmem Htail']].
      split; [exact Hproms|]. split; [exact Hmem|].
      eapply elem_of_bind_intro; [apply elem_of_mchoose|exact Htail'].
Qed.

(** A terminating instruction sequence at a fixed shared history.  Each
    instruction starts with fresh intra-instruction state, as [run_tid] does. *)
Inductive ThreadInstructionExecution (isem : iMon ())
    (term : terminationCondition n) (mem : list mEvent) :
    prom.(Promising.tState) → prom.(Promising.tState) → Prop :=
| ThreadInstructionExecution_done ts :
    CPState.terminated_ts prom (term !!! tid) ts = true →
    ThreadInstructionExecution isem term mem ts ts
| ThreadInstructionExecution_step ts ts_mid ts_final iis :
    CPState.terminated_ts prom (term !!! tid) ts = false →
    Exec.elem_of_results (PPState.Make ts_mid mem iis, ())
      (cinterp (λ out, prom.(Promising.handle_outcome) n tid initmem out |$> fst)
        isem (PPState.Make ts mem prom.(Promising.iis_init))) →
    ThreadInstructionExecution isem term mem ts_mid ts_final →
    ThreadInstructionExecution isem term mem ts ts_final.

Lemma collect_thread_suffix isem (term : terminationCondition n) fuel base
    proms (ppst : ppState) proms' ppst' ending :
  Exec.elem_of_results ((proms', ppst'), ending)
    (CPState.run_to_termination isem prom term tid initmem fuel base (proms, ppst)) →
  ∃ extra, proms' = (extra ++ proms)%list.
Proof.
  revert proms ppst proms' ppst' ending.
  induction fuel as [|fuel IH];
    intros proms [ts mem iis] proms' ppst' ending Hrun.
  all: cbn [CPState.run_to_termination] in Hrun.
  all: apply elem_of_bind_elim in Hrun as [pair_get [ts0 [Hget Hrun]]].
  all: apply elem_of_mget_inv in Hget as [-> ->];
    cbn -[CPState.terminated_ts] in Hrun.
  all: destruct (decide (base < prom.(Promising.tState_min_new_prom_view) ts));
    [apply elem_of_bind_elim in Hrun as [mid [p [Hg Hrun]]];
      apply elem_of_guard_discard_inv in Hg as ->;
      apply elem_of_mret_inv in Hrun as [Heq _];
      inversion Heq; exists []; reflexivity|].
  all: destruct (CPState.terminated_ts prom (term !!! tid) ts) eqn:Hterm;
    rewrite Hterm in Hrun;
    [apply elem_of_bind_elim in Hrun as [mid [p [Hg Hrun]]];
      apply elem_of_guard_discard_inv in Hg as ->;
      apply elem_of_mret_inv in Hrun as [Heq _];
      inversion Heq; exists []; reflexivity|].
  - apply elem_of_mret_inv in Hrun as [Heq _].
    inversion Heq. exists []. reflexivity.
  - apply elem_of_bind_elim in Hrun as [pair_reset [[] [Hreset Hrun]]].
    apply elem_of_mset_inv in Hreset as ->.
    apply elem_of_bind_elim in Hrun
      as [[proms_mid pp_mid] [[] [Hinst Htail]]].
    destruct (collect_instruction_suffix base isem _ _ _ _ _ Hinst) as [a Ha].
    destruct (IH _ _ _ _ _ Htail) as [b Hb].
    exists (b ++ a)%list. rewrite Hb, Ha, app_assoc. reflexivity.
Qed.

Lemma collect_thread_empty isem (term : terminationCondition n) fuel base
    proms (ppst : ppState) ppst' :
  OutcomeMemoryGrowth prom →
  length (PPState.mem ppst) = base →
  Exec.elem_of_results (([], ppst'), CPState.Terminated)
    (CPState.run_to_termination isem prom term tid initmem fuel base (proms, ppst)) →
  proms = [] ∧ PPState.mem ppst' = PPState.mem ppst ∧
  prom.(Promising.tState_nopromises) (PPState.state ppst') ∧
  ThreadInstructionExecution isem term (PPState.mem ppst)
    (PPState.state ppst) (PPState.state ppst').
Proof.
  intro Hgrowth. revert proms ppst ppst'.
  induction fuel as [|fuel IH]; intros proms [ts mem iis] ppst' Hbase Hrun.
  all: cbn [CPState.run_to_termination] in Hrun.
  all: apply elem_of_bind_elim in Hrun as [pair_get [ts0 [Hget Hrun]]].
  all: apply elem_of_mget_inv in Hget as [-> ->];
    cbn -[CPState.terminated_ts] in Hrun.
  all: destruct (decide (base < prom.(Promising.tState_min_new_prom_view) ts));
    [apply elem_of_bind_elim in Hrun as [mid [p [Hg Hrun]]];
      apply elem_of_guard_discard_inv in Hg as ->;
      apply elem_of_mret_inv in Hrun as [_ Hending]; discriminate|].
  all: destruct (CPState.terminated_ts prom (term !!! tid) ts) eqn:Hterm;
    rewrite Hterm in Hrun.
  1,3: apply elem_of_bind_elim in Hrun as [mid [p [Hg Hrun]]];
    apply elem_of_guard_discard_inv in Hg as ->;
    apply elem_of_mret_inv in Hrun as [Heq _];
    inversion Heq; subst; repeat split; try reflexivity; try exact p;
    apply ThreadInstructionExecution_done; exact Hterm.
  - apply elem_of_mret_inv in Hrun as [_ Hending]. discriminate.
  - apply elem_of_bind_elim in Hrun as [pair_reset [[] [Hreset Hrun]]].
    apply elem_of_mset_inv in Hreset as ->.
    apply elem_of_bind_elim in Hrun
      as [[proms_mid pp_mid] [[] [Hinst Htail]]].
    destruct (collect_thread_suffix isem term fuel base _ _ _ _ _ Htail)
      as [extra Hsuffix].
    symmetry in Hsuffix. apply app_eq_nil in Hsuffix as [_ ->].
    destruct (collect_instruction_empty base isem proms
      (PPState.Make ts mem prom.(Promising.iis_init)) pp_mid ()
      Hgrowth Hbase Hinst)
      as [Hproms [Hmem Hinst']].
    cbn in Hmem.
    destruct (IH _ _ _ ltac:(rewrite Hmem; exact Hbase) Htail)
      as [_ [Hmem' [Hdone Htrace]]].
    cbn. split; [exact Hproms|]. split; [congruence|]. split; [exact Hdone|].
    destruct pp_mid as [ts_mid mem_mid iis_mid]. cbn in Hmem. subst mem_mid.
    eapply ThreadInstructionExecution_step; eassumption.
Qed.

End Exploration.

Lemma enumerate_results_final_state_witness
    {prom : Promising.Model} (isem : iMon ())
    {n : nat} (term : terminationCondition n) (tid : fin n)
    (initmem : memoryMap) fuel ts mem ts' :
  ts' ∈ (CPState.enumerate_results isem prom term tid initmem fuel ts mem)
    .(CPState.final_states prom) ↔
  ∃ ppst,
    PPState.state ppst = ts' ∧
    Exec.elem_of_results (([], ppst), CPState.Terminated)
      (CPState.run_to_termination isem prom term tid initmem fuel (length mem)
        ([], PPState.Make ts mem prom.(Promising.iis_init))).
Proof.
  unfold CPState.enumerate_results. cbn.
  split.
  - intro Hin. apply list_elem_of_omap in Hin.
    destruct Hin as [[[new_proms ppst] ending] [Hrun Hstate]].
    destruct ending; [|discriminate|discriminate].
    destruct new_proms; [|discriminate].
    cbn in Hstate. inversion Hstate; subst.
    exists ppst. split; [reflexivity|exact Hrun].
  - intros [ppst [Hstate Hrun]].
    apply list_elem_of_omap.
    exists (([], ppst), CPState.Terminated).
    split; [exact Hrun|]. cbn. f_equal. exact Hstate.
Qed.

Lemma enumerated_final_thread_execution
    (prom : Promising.Model) isem {n} (term : terminationCondition n)
    (tid : fin n) initmem fuel ts mem ts' :
  OutcomeMemoryGrowth prom →
  ts' ∈ (CPState.enumerate_results isem prom term tid initmem fuel ts mem)
    .(CPState.final_states prom) →
  prom.(Promising.tState_nopromises) ts' ∧
  ThreadInstructionExecution prom tid initmem isem term mem ts ts'.
Proof.
  intros Hgrowth Hin.
  apply (proj1 (enumerate_results_final_state_witness isem term tid
    initmem fuel ts mem ts')) in Hin.
  destruct Hin as [ppst [Hstate Hrun]].
  destruct (collect_thread_empty prom tid initmem isem term fuel (length mem)
    [] (PPState.Make ts mem prom.(Promising.iis_init)) ppst
    Hgrowth eq_refl Hrun) as [_ [_ Htrace]].
  cbn in Htrace. rewrite Hstate in Htrace. exact Htrace.
Qed.

Ltac invert_execution_base :=
  repeat match goal with
  | x : unit |- _ => destruct x
  | H : (_, _) = (_, _) |- _ => inversion H; subst; clear H
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : None = Some _ |- _ => inversion H
  | H : Some _ = None |- _ => inversion H
  | H : (_, _) = ?p |- _ => destruct p; inversion H; subst; clear H
  | H : ?p = (_, _) |- _ => destruct p; inversion H; subst; clear H
  | H : Exec.elem_of_results _ ((guard_discard _) _) |- _ =>
      apply elem_of_guard_discard_inv in H as ->
  | H : Exec.elem_of_results _ ((guard_discard' _) _) |- _ =>
      apply elem_of_guard_discard_unit_inv in H as ->
  | H : Exec.elem_of_results _ ((guard_or _ _) _) |- _ =>
      apply elem_of_guard_or_inv in H as ->
  | H : Exec.elem_of_results _ ((_ ≫= _) _) |- _ =>
      apply elem_of_bind_elim in H as [? [? [? H]]]
  | H : Exec.elem_of_results _ ((mget _) _) |- _ =>
      apply elem_of_mget_inv in H as [-> ->]
  | H : Exec.elem_of_results _ ((mGet) _) |- _ =>
      apply elem_of_mGet_inv in H as [-> ->]
  | H : Exec.elem_of_results _ ((mret _) _) |- _ =>
      apply elem_of_mret_inv in H as [-> ?]
  | H : Exec.elem_of_results _ ((msetv _ _) _) |- _ => unfold msetv in H
  | H : Exec.elem_of_results _ ((mset _ _) _) |- _ =>
      apply elem_of_mset_inv in H as ->
  | H : Exec.elem_of_results _ ((mSet _) _) |- _ =>
      apply elem_of_mSet_inv in H as ->
  | H : Exec.elem_of_results _ ((Exec.liftSt _ _) _) |- _ =>
      apply elem_of_liftSt_inv in H as [? [-> H]]
  | H : Exec.elem_of_results _ ((mlift _) _) |- _ =>
      apply elem_of_lift_res_inv in H as [-> H]
  | H : Exec.elem_of_results _ ((mchoosel _) _) |- _ =>
      apply elem_of_mchoosel_inv in H as [-> _]
  | H : Exec.elem_of_results _ ((mthrow _) _) |- _ =>
      unfold elem_of, Exec.elem_of_results in H; cbn in H; inversion H
  | H : Exec.elem_of_results _ ((mdiscard) _) |- _ =>
      rewrite Exec.mdiscard_eq in H;
      unfold elem_of, Exec.elem_of_results in H; cbn in H; inversion H
  | H : Exec.elem_of_results _ ?e |- _ =>
      lazymatch e with context[othrow _ ?opt] => unfold othrow in H end
  | H : Exec.elem_of_results _ ?e |- _ =>
      lazymatch e with context[if ?b then _ else _] => destruct b eqn:? end
  | H : Exec.elem_of_results _ ?e |- _ =>
      lazymatch e with context[match ?x with _ => _ end] => destruct x eqn:? end
  end.

Module VMMemoryGrowth.
Import VMPromising.

#[local] Typeclasses Transparent Memory.t othrow.
#[local] Instance exec_unfold : Exec.Unfold := {}.

Lemma promise_memory ev mem mem' time :
  Exec.elem_of_results (mem', time) (Memory.promise ev mem) →
  mem' = ev :: mem ∧ time = length (ev :: mem).
Proof.
  intro H.
  change ((mem', time) ∈ [(ev :: mem, length (ev :: mem))]) in H.
  apply list_elem_of_singleton in H. inversion H. auto.
Qed.

Ltac invert_execution :=
  repeat first [progress invert_execution_base |
    match goal with
    | H : Exec.elem_of_results _ (Memory.promise _ _) |- _ =>
        apply promise_memory in H as [-> ->]
    end].

Ltac finish_memory_equality :=
  repeat match goal with p : PPState.t _ _ _ |- _ => destruct p end;
  repeat match goal with p : (TState.t * IIS.t)%type |- _ => destruct p end;
  reflexivity.

Lemma read_mem_preserves_mem addr size macc init ppst ppst' res :
  Exec.elem_of_results (ppst', res)
    (read_mem_explicit init addr size macc ppst) →
  PPState.mem ppst' = PPState.mem ppst.
Proof.
  intro H. unfold read_mem_explicit in H.
  invert_execution; finish_memory_equality.
Qed.

Lemma read_pte_preserves_mem ppst ppst' res :
  Exec.elem_of_results (ppst', res) (read_pte ppst) →
  PPState.mem ppst' = PPState.mem ppst.
Proof.
  intro H. unfold read_pte in H.
  invert_execution; finish_memory_equality.
Qed.

Lemma reg_write_preserves_mem tid init reg racc val ppst ppst' res :
  Exec.elem_of_results (ppst', res) (run_reg_write tid init reg racc val ppst) →
  PPState.mem ppst' = PPState.mem ppst.
Proof.
  intro H. unfold run_reg_write in H.
  invert_execution; finish_memory_equality.
Qed.

Lemma cse_preserves_mem tid init vmax ppst ppst' res :
  Exec.elem_of_results (ppst', res) (run_cse tid init vmax ppst) →
  PPState.mem ppst' = PPState.mem ppst.
Proof.
  intro H. unfold run_cse in H.
  invert_execution; finish_memory_equality.
Qed.

Lemma trans_start_preserves_mem tid init start ppst ppst' res :
  Exec.elem_of_results (ppst', res) (run_trans_start tid init start ppst) →
  PPState.mem ppst' = PPState.mem ppst.
Proof.
  intro H. unfold run_trans_start in H.
  invert_execution; finish_memory_equality.
Qed.

Lemma write_mem_growth tid init addr size macc data ppst ppst' vpre :
  Exec.elem_of_results (ppst', vpre)
    (write_mem tid init addr size macc data ppst) →
  PPState.mem ppst' = PPState.mem ppst ∨
  ∃ pre,
    PPState.mem ppst' = Ev.Msg (Msg.make tid addr size data) :: PPState.mem ppst ∧
    vpre = Some pre ∧ pre ≤ length (PPState.mem ppst).
Proof.
  destruct ppst as [ts mem iis].
  intro H. unfold write_mem in H.
  invert_execution; cbn in *; subst; try discriminate;
    first [left; reflexivity | right; eexists; split; [reflexivity|];
      split; [reflexivity|lia]].
Qed.

Lemma materialize_tlbi_growth tid init pre tlbi recipient ppst ppst' time created :
  Exec.elem_of_results (ppst', (time, created))
    (materialize_tlbi_for_recipient tid init pre tlbi recipient ppst) →
  if created then
    ∃ epoch, PPState.mem ppst' = Ev.Tlbi tlbi recipient epoch :: PPState.mem ppst ∧
    pre ≤ length (PPState.mem ppst)
  else PPState.mem ppst' = PPState.mem ppst.
Proof.
  destruct ppst as [ts mem iis].
  intro H. unfold materialize_tlbi_for_recipient in H.
  invert_execution; cbn in *; subst;
    first [reflexivity | eexists; split; [reflexivity|lia]].
Qed.

Definition tlbi_recipient_step tid init pre tlbi :
    (view * view) * bool → nat →
    Exec.t (PPState.t TState.t Ev.t IIS.t) string ((view * view) * bool) :=
  λ '((vself, vother), created) recipient,
    '(time, is_new) ← materialize_tlbi_for_recipient tid init pre tlbi recipient;
    let vself := if decide (recipient = tid) then max vself time else vself in
    let vother := if decide (recipient = tid) then vother else max vother time in
    mret ((vself, vother), created || is_new).

Lemma tlbi_recipients_growth tid init pre tlbi recipients
    vself0 vother0 created0 ppst ppst' vself vother created :
  Exec.elem_of_results (ppst', ((vself, vother), created))
    (foldlM (tlbi_recipient_step tid init pre tlbi)
      ((vself0, vother0), created0) recipients ppst) →
  (PPState.mem ppst' = PPState.mem ppst ∧ created = created0) ∨
  ∃ extra, extra ≠ [] ∧
    PPState.mem ppst' = (extra ++ PPState.mem ppst)%list ∧
    created = true ∧ pre ≤ length (PPState.mem ppst).
Proof.
  revert vself0 vother0 created0 ppst ppst' vself vother created.
  induction recipients as [|recipient recipients IH];
    intros vself0 vother0 created0 ppst ppst' vself vother created Hrun.
  - cbn in Hrun. apply elem_of_mret_inv in Hrun as [-> Heq].
    inversion Heq. left. auto.
  - cbn [foldlM] in Hrun.
    apply elem_of_bind_elim in Hrun
      as [pp_mid [[[vself_mid vother_mid] created_mid] [Hstep Htail]]].
    unfold tlbi_recipient_step in Hstep.
    apply elem_of_bind_elim in Hstep as [pp_mat [[time is_new] [Hmat Hret]]].
    apply elem_of_mret_inv in Hret as [-> Heq].
    inversion Heq; subst vself_mid vother_mid created_mid.
    apply materialize_tlbi_growth in Hmat.
    destruct is_new.
    + cbn in Hmat. destruct Hmat as [epoch [Hmem Hpre]].
      rewrite Bool.orb_true_r in Htail.
      destruct (IH _ _ _ _ _ _ _ _ Htail)
        as [[Hmem' Hcreated]|[extra [Hnonempty [Hmem' [Hcreated _]]]]].
      * right. exists [Ev.Tlbi tlbi recipient epoch].
        repeat split; try discriminate; try assumption.
        cbn. congruence.
      * right. exists (extra ++ [Ev.Tlbi tlbi recipient epoch])%list.
        split; [intro Hnil; apply app_eq_nil in Hnil as [_ Hnil]; discriminate|].
        split; [rewrite Hmem', Hmem, <- app_assoc; reflexivity|]. auto.
    + cbn in Hmat. rewrite Bool.orb_false_r in Htail.
      destruct (IH _ _ _ _ _ _ _ _ Htail)
        as [[Hmem' Hcreated]|[extra [Hnonempty [Hmem' [Hcreated Hpre]]]]].
      * left. split; congruence.
      * right. exists extra. rewrite Hmat in Hmem', Hpre. auto.
Qed.

Lemma tlbi_growth n tid init viio tlbi ppst ppst' vpre :
  Exec.elem_of_results (ppst', vpre) (run_tlbi n tid init viio tlbi ppst) →
  PPState.mem ppst' = PPState.mem ppst ∨
  ∃ extra pre, extra ≠ [] ∧
    PPState.mem ppst' = (extra ++ PPState.mem ppst)%list ∧
    vpre = Some pre ∧ pre ≤ length (PPState.mem ppst).
Proof.
  destruct ppst as [ts mem iis].
  intro H. unfold run_tlbi in H.
  invert_execution.
  all: match goal with
  | Hrec : Exec.elem_of_results _ (foldlM _ _ _ _) |- _ =>
      apply tlbi_recipients_growth in Hrec;
      destruct Hrec as [[Hmem Hflag]|[extra [Hnonempty [Hmem [Hflag Hpre]]]]]
  end.
  all: repeat match goal with p : PPState.t _ _ _ |- _ => destruct p end.
  all: cbn in *; subst; try discriminate.
  all: first [left; reflexivity | right; eexists extra, _;
    repeat split; eauto].
Qed.

Lemma barrier_preserves_mem tid init barrier vmax ppst ppst' res :
  Exec.elem_of_results (ppst', res) (run_barrier tid init barrier vmax ppst) →
  PPState.mem ppst' = PPState.mem ppst.
Proof.
  intro H. unfold run_barrier in H.
  invert_execution; try finish_memory_equality.
  all: eapply cse_preserves_mem; eassumption.
Qed.

Lemma take_exception_preserves_mem tid init fault vmax ppst ppst' res :
  Exec.elem_of_results (ppst', res) (run_take_exception tid init fault vmax ppst) →
  PPState.mem ppst' = PPState.mem ppst.
Proof.
  intro H. unfold run_take_exception in H.
  invert_execution; eapply cse_preserves_mem; eassumption.
Qed.

Lemma outcome_memory_growth bbm : OutcomeMemoryGrowth (VMPromising bbm).
Proof.
  intros n tid initmem out ppst ppst' ret vpre H.
  change (Exec.elem_of_results (ppst', (ret, vpre))
    (run_outcome n tid initmem out ppst)) in H.
  funelim (run_outcome n tid initmem out ppst).
  all: rewrite <- Heqcall in H.
  all: invert_execution; try solve [left; finish_memory_equality].
  all: try match goal with H : Exec.elem_of_results _ (read_mem_explicit _ _ _ _ _) |- _ =>
    left; apply read_mem_preserves_mem in H; exact H end.
  all: try match goal with H : Exec.elem_of_results _ (read_pte _) |- _ =>
    left; apply read_pte_preserves_mem in H; exact H end.
  all: try match goal with H : Exec.elem_of_results _ (run_reg_write _ _ _ _ _ _) |- _ =>
    left; apply reg_write_preserves_mem in H; exact H end.
  all: try match goal with H : Exec.elem_of_results _ (run_cse _ _ _ _) |- _ =>
    left; apply cse_preserves_mem in H; exact H end.
  all: try match goal with H : Exec.elem_of_results _ (run_barrier _ _ _ _ _) |- _ =>
    left; apply barrier_preserves_mem in H; exact H end.
  all: try match goal with H : Exec.elem_of_results _ (run_trans_start _ _ _ _) |- _ =>
    left; apply trans_start_preserves_mem in H; exact H end.
  all: try match goal with H : Exec.elem_of_results _ (run_take_exception _ _ _ _ _) |- _ =>
    left; apply take_exception_preserves_mem in H; exact H end.
  all: try match goal with
  | H : Exec.elem_of_results _ (write_mem _ _ _ _ _ _ _) |- _ =>
      apply write_mem_growth in H as [H|[pre [Hmem [Hv Hpre]]]];
      [left; exact H|right; eexists [_], pre; repeat split; eauto; discriminate]
  end.
  all: try match goal with
  | H : Exec.elem_of_results _ (run_tlbi _ _ _ _ _ _) |- _ =>
      exact (tlbi_growth _ _ _ _ _ _ _ _ H)
  end.
Qed.

End VMMemoryGrowth.
