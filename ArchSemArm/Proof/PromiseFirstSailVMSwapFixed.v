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
(* Timestamp maps that fix a bounded thread state                             *)
(******************************************************************************)
From ASCommon Require Import Options Common Exec FMon StateT HVec.
From ArchSemArm Require Import ArmInst NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstSailVMViews PromiseFirstSailVMCacheState
  PromiseFirstSailVMCacheOrder PromiseFirstSailVMCacheExchange PromiseFirstSailVMBBMTransport
  PromiseFirstSailVMInstructionReplay PromiseFirstSailVMCacheRefill PromiseFirstSailVMCacheSim
  PromiseFirstSailVMSwapSim PromiseFirstSailVMSwapLookup
  PromiseFirstSailVMSwapRemoveInit.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.
#[local] Open Scope list_scope.

Module VMSwapFixed.
Import VMPromising VMSwapSim VMSwapLookup.
#[local] Typeclasses Transparent Memory.t view UMPromising.view.
Section Fixed.
Context (f : nat → nat) (bound : nat).
Hypothesis Hfix : ∀ t, t ≤ bound → f t = t.
Set Default Proof Using "All".

Lemma vatlb_fixed c : VMCacheOrder.good bound c → VMCacheExchange.unique_entries c →
  vatlb_map f (TLB.vatlb c) = TLB.vatlb c.
Proof.
  intros Hgood Hunique. apply dmap_eq. intro ctxt. unfold vatlb_map. rewrite dmap_lookup_map.
  destruct (TLB.vatlb c !d! ctxt) as [entries|] eqn:Hentries; cbn; [|reflexivity].
  f_equal. apply VMSwapRemoveInit.list_fixed, Forall_forall. intros [entry evs] Hin. cbn.
  assert (Hhistory : VMCacheRefill.history c (existT ctxt entry) = evs).
  { apply VMBBMTransport.row_history; [exact Hunique|].
    change ((entry, evs) ∈ default [] (TLB.vatlb c !d! ctxt)). rewrite Hentries.
    apply list_elem_of_In. exact Hin. }
  pose proof (proj2 (Hgood (existT ctxt entry))) as Hbound.
  rewrite Hhistory in Hbound. f_equal. unfold map_evs. apply VMSwapRemoveInit.list_fixed.
  eapply list.Forall_impl; [exact Hbound|]. intros [event time] Htime. cbn in *. rewrite Hfix by exact Htime. reflexivity.
Qed.

Lemma cache_fixed c : VMCacheState.cache_inv bound c → VMRoots.rbound bound c → tlb_map f c = c.
Proof.
  intros [Hgood [Hunique Hvalid]] Hroots.
  assert (Hvatlb : vatlb_map f (TLB.vatlb c) = TLB.vatlb c) by (apply vatlb_fixed; assumption).
  assert (Hrootmap : map (λ rt, (rt.1, f rt.2)) (TLB.asid_roots c) = TLB.asid_roots c).
  { apply VMSwapRemoveInit.list_fixed. eapply list.Forall_impl; [exact Hroots|].
    intros [root time] Htime. cbn in *. rewrite Hfix by exact Htime. reflexivity. }
  unfold tlb_map. rewrite Hvatlb, Hrootmap. destruct c. reflexivity.
Qed.

Theorem thread_fixed ts : VMViews.ts_ok bound ts → VMRoots.roots_ok bound ts → ts_map f ts = ts.
Proof.
  intros Hbounds Hroots.
  pose proof (VMSwapRemoveInit.ts_frame_fixed f bound Hfix ts Hbounds) as Hframe.
  assert (Hcache : TState.tlb (ts_map f ts) = TState.tlb ts).
  { rewrite ts_map_tlb. destruct (TState.tlb ts) as [c|] eqn:Hc; cbn; [|reflexivity].
    f_equal. apply cache_fixed; [apply (VMViews.ok_cache _ _ Hbounds c Hc)|].
    unfold VMRoots.roots_ok in Hroots. rewrite Hc in Hroots. exact Hroots. }
  rewrite <- Hcache in Hframe. rewrite VMCacheSim.setv_tlb_same in Hframe. exact Hframe.
Qed.
End Fixed.
End VMSwapFixed.
