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
(* Discharge TLBI exchange in VM promise-first normalization                 *)
(******************************************************************************)
From ASCommon Require Import Options Common Exec FMon StateT HVec.
From ArchSemArm Require Import ArmInst NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstCurrent PromiseFirstEquivCurrent PromiseFirstSailCurrent
  PromiseFirstSailNoFuel
  PromiseFirstSailVMSwapMachineBridge PromiseFirstSailVMSwapPair PromiseFirstSailVMSwapRemoveInit
  PromiseFirstSailVMNormalization PromiseFirstSailVMWalkShapeReachable.
From ArchSemArm.Proof Require Import PromiseFirstSailVMSwapFinal.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.
#[local] Open Scope list_scope.
Module VMSwapReplay.
Import VMPromising.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t view UMPromising.view.

Theorem simulation bbm nondet {n} (term : terminationCondition n) initMs code :
  VMNormalization.VMTLBISwapSimulation bbm nondet term initMs code.
Proof.
  exists (@VMSwapMachineBridge.related n). split.
  - intros init evs s a b e1 e2 Hsafe Hinit Htrace Hfirst Hsecond Horder.
    eapply VMSwapPair.raw_pair_related; [|exact Horder|exact Hfirst|exact Hsecond].
    eapply VMSwapRemoveInit.raw_trace_ok; [|exact Htrace].
    eapply VMSwapRemoveInit.from_archState_ok; exact Hinit.
  - split.
    + intros x x' ev y Hr Hrun. eapply VMSwapMachineBridge.raw_step_sim; eassumption.
    + split.
      * intros x x' y Hr Hrun. eapply VMSwapMachineBridge.mixed_sim; eassumption.
      * split.
        -- intros x x' Hr. symmetry. apply Hr.
        -- intros x x' fs Hr Hfinal. eapply VMSwapFinal.final_result; eassumption.
Qed.

Theorem replay bbm nondet {n} (term : terminationCondition n) initMs code :
  VMNormalization.VMTLBISwapReplay bbm nondet term initMs code.
Proof. apply VMNormalization.swap_simulation_replay, simulation. Qed.

(** Lookup replay, reachable cache shape, thread/handler simulation and TLBI
    exchange are discharged. The computational runner theorem retains the
    original code restriction and the two certification-completeness premises. *)
Theorem final_state_equiv (bbm nondet : bool) {n : nat} (term : terminationCondition n)
    (initMs : archState n) (code : code_region) :
  VMSailNoSelfModifying bbm nondet term initMs code →
  (∀ initPs fuel returned fsig,
    PState.from_archState (VMPromising bbm) initMs = Ok initPs →
    Exec.elem_of_results (returned, fsig)
      (opModel.run (@CPState.opmodel (sail_tiny_arm_sem nondet) (VMPromising bbm) n)
        fuel term initMs initPs) →
    VMNormalization.VMNormalizationSearchesComplete bbm nondet term initMs (projT1 fsig)) →
  (∀ fuel fs (pt : archState.is_terminated term fs),
    archModel.Res.FinalState fs pt ∈
      Promising_to_Modelc_pf_uncached (VMPromising bbm) (sail_tiny_arm_sem nondet)
        fuel n term initMs →
    PromiseFirstSearchesCompleteFromInitial (VMPromising bbm) nondet term initMs fuel) →
  VMPromisingFinalStateEquiv bbm (sail_tiny_arm_sem nondet) term initMs.
Proof. apply VMWalkShapeReachable.final_state_equiv_shaped, replay. Qed.
End VMSwapReplay.
