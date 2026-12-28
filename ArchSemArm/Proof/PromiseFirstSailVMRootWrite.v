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

(******************************************************************************)
(* A complete Sail page-table write after preserving lookup alternatives        *)
(******************************************************************************)

From ASCommon Require Import Options Common Exec FMon StateT.
From ArchSemArm Require Import ArmInst NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstCurrent PromiseFirstEquivCurrent
  PromiseFirstSailNoFuel.

Open Scope stdpp.
Open Scope bv.

Module VMSailRootWrite.

Local Lemma ok_injective {E A} (x y : A) : @Ok E A x = Ok y → x = y.
Proof. injection 1. trivial. Qed.

(** STR X1,[X0] at 0x3000 writes a new L0 descriptor at physical address zero.
    Initially L0 points to the mapped L1 block at 0x1000. The new descriptor
    points to an unmapped table at 0x2000. The instruction bytes are disjoint
    from the write. BBM checking is disabled; the instruction semantics is the
    actual sail-tiny-arm semantics, with its optional nondeterminism disabled. *)
Definition regs : registerMap :=
  ∅ |> reg_insert _PC 0x3000 |> reg_insert R0 0 |> reg_insert R1 8195
    |> reg_insert SCTLR_EL1 1 |> reg_insert TCR_EL1 0
    |> reg_insert TTBR0_EL1 0 |> reg_insert ID_AA64MMFR1_EL1 0
    |> reg_insert CurrentEL 1.
Definition imem : memoryMap :=
  ∅ |> mem_insert 0 8 4099 |> mem_insert 4096 8 1025
    |> mem_insert 0x3000 4 0xf9000001.
Definition initial : archState 1 :=
  {| archState.regs := [# regs]; archState.memory := imem;
     archState.address_space := PAS_NonSecure |}.
Definition term : terminationCondition 1 := [# [0x3004]].
Definition prom := VMPromising false.
Definition isem := sail_tiny_arm_sem false.
Definition event := Ev.Msg (Msg.make 0 0 8 8195).

(** The fallback is unreachable, as [initialization] and [promise_succeeds]
    establish. Keeping the result-valued operations here avoids storing large
    evaluated state terms in the source. *)
Local Definition fallback := TState.make [] [] ∅ [] ∅ ∅
  0%nat 0%nat 0%nat 0%nat 0%nat 0%nat 0%nat 0%nat 0%nat 0%nat 0%nat 0%nat ∅ None 0%nat None.
Definition init_ps : PState.t TState.t Ev.t 1 :=
  match PState.from_archState prom initial with
  | Ok st => st
  | Error _ => PState.Make [# fallback] imem []
  end.
Definition promised : PState.t TState.t Ev.t 1 :=
  match PState.promise prom event init_ps with Ok st => st | Error _ => init_ps end.

Lemma initialization : PState.from_archState prom initial = Ok init_ps.
Proof.
  assert (Hok : (match PState.from_archState prom initial with
    | Ok _ => true | Error _ => false end) = true) by (vm_compute; reflexivity).
  unfold init_ps. destruct (PState.from_archState prom initial); [reflexivity|discriminate].
Qed.
Lemma promise_succeeds : PState.promise prom event init_ps = Ok promised.
Proof.
  assert (Hok : (match PState.promise prom event init_ps with
    | Ok _ => true | Error _ => false end) = true) by (vm_compute; reflexivity).
  unfold promised. destruct (PState.promise prom event init_ps); [reflexivity|discriminate].
Qed.

Lemma initial_certification_complete :
  CertificationCompleteAt prom false term 1%nat init_ps.
Proof.
  intro tid. inv_fin tid.
  - vm_compute. reflexivity.
  - intro tid. inv_fin tid.
Qed.
Lemma promised_certification_complete :
  CertificationCompleteAt prom false term 1%nat promised.
Proof.
  intro tid. inv_fin tid.
  - vm_compute. reflexivity.
  - intro tid. inv_fin tid.
Qed.

Lemma initial_candidates :
  (CPState.enumerate_results_filtered isem prom term 0%fin (PState.initmem init_ps)
    1 (PState.tstate 0%fin init_ps) (PState.events init_ps)).(CPState.promises prom) = [event].
Proof.
  vm_compute. repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Qed.
Lemma initial_finals :
  (CPState.enumerate_results_filtered isem prom term 0%fin (PState.initmem init_ps)
    1 (PState.tstate 0%fin init_ps) (PState.events init_ps)).(CPState.final_states prom) = [].
Proof. vm_compute. reflexivity. Qed.
Lemma initial_step_positive fuel next res :
  Exec.elem_of_results (next, res)
    (CPState.run_transition_promise_first_uncached isem prom term (S fuel) init_ps) →
  next = promised ∧ res = None.
Proof.
  rewrite <- (complete_transition_fuel_irrelevant prom false term 1%nat (S fuel)
    init_ps ltac:(lia) initial_certification_complete).
  intro Hstep. destruct res as [fsig|].
  - destruct (run_transition_promise_first_some_inv (prom := prom) isem term 1%nat
      init_ps next fsig Hstep) as [states [finPs [pt [Hstate [Hstates _]]]]].
    specialize (Hstates 0%fin). rewrite promise_first_execution_results_lookup in Hstates.
    rewrite initial_finals in Hstates. inversion Hstates.
  - destruct (run_transition_promise_first_none_inv (prom := prom) isem term 1%nat
      init_ps next Hstep) as [tid [ev [nst [Hcandidate [Hpromise Hnext]]]]].
    rewrite promise_first_execution_results_lookup in Hcandidate.
    assert (Htid : tid = 0%fin).
    { inv_fin tid; [reflexivity|intro tid; inv_fin tid]. }
    subst tid. rewrite initial_candidates in Hcandidate.
    apply list_elem_of_singleton in Hcandidate. subst ev.
    rewrite promise_succeeds in Hpromise. apply ok_injective in Hpromise.
    split; [rewrite Hnext; symmetry; exact Hpromise|reflexivity].
Qed.
(** The original lookup implementation had no promise-first result at any
    fuel for this program (commit 7df9902). With independent lookup alternatives,
    its promise-first execution completes with two runner transitions. *)
Lemma initial_searches_complete :
  PromiseFirstSearchesComplete prom false term 2%nat init_ps.
Proof.
  split.
  - eapply certification_complete_more_fuel with (fuel := 1%nat);
      [lia|exact initial_certification_complete].
  - intros next Hstep.
    destruct (initial_step_positive 1%nat next None Hstep) as [-> _].
    split; [exact promised_certification_complete|]. intros. exact I.
Qed.

Lemma promise_first_result_count :
  length (Exec.results (opModel.run (@CPState.opmodel_pf_uncached isem prom 1)
    2 term initial init_ps)) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma promise_first_has_result :
  ∃ st fsig, Exec.elem_of_results (st, fsig)
    (opModel.run (@CPState.opmodel_pf_uncached isem prom 1) 2 term initial init_ps).
Proof.
  pose proof promise_first_result_count as Hcount.
  destruct (Exec.results (opModel.run (@CPState.opmodel_pf_uncached isem prom 1)
    2 term initial init_ps)) as [|[st fsig] rest] eqn:Hresults;
    [discriminate|].
  exists st, fsig. unfold Exec.elem_of_results. rewrite Hresults. left; reflexivity.
Qed.

(** The completeness premise of the general soundness theorem is inhabited
    by this actual Sail execution, including a promise that changes a PTE. *)
Theorem complete_execution_exists :
  ∃ st fsig, CompletePromiseFirstExecution prom false term 2%nat init_ps st fsig.
Proof.
  destruct promise_first_has_result as [st [fsig Hrun]].
  exists st, fsig. eapply successful_run_complete;
    [exact initial_searches_complete|exact Hrun].
Qed.

Theorem common_final_result :
  ∃ returned final fsig cost,
    Exec.elem_of_results (returned, fsig)
      (opModel.run (@CPState.opmodel_pf_uncached isem prom 1) 2 term initial init_ps) ∧
    ∀ fuel, (cost < fuel)%nat → Exec.elem_of_results (final, fsig)
      (opModel.run (@CPState.opmodel isem prom 1) fuel term initial init_ps).
Proof.
  destruct complete_execution_exists as [returned [fsig Hcomplete]].
  destruct (VMSail_complete_execution_sound false false term initial 2%nat
    init_ps returned fsig Hcomplete) as [final [cost Hdirect]].
  exists returned, final, fsig, cost. split; [|exact Hdirect].
  apply complete_execution_is_run, Hcomplete.
Qed.

Definition instruction_bytes : code_region :=
  λ addr, addr ∈ [0x3000; 0x3001; 0x3002; 0x3003].

Lemma root_write_misses_instruction_bytes :
  event_misses_code VMPromisingReadByte instruction_bytes event.
Proof.
  intros addr Hcode. unfold instruction_bytes in Hcode.
  assert (Hcases : addr = 0x3000 ∨ addr = 0x3001 ∨ addr = 0x3002 ∨ addr = 0x3003)
    by set_solver.
  destruct Hcases as [H|[H|[H|H]]]; subst addr; vm_compute; reflexivity.
Qed.

End VMSailRootWrite.
