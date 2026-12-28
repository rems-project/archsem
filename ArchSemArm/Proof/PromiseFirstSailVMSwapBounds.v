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
(* Pending write bounds under insertion or removal of a TLBI                  *)
(******************************************************************************)
From ASCommon Require Import Options Common Exec FMon StateT.
From ArchSemArm Require Import ArmInst NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstSailVMReadBounds
  PromiseFirstSailVMSwapSim PromiseFirstSailVMSwapLookup.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.
#[local] Open Scope list_scope.

Module VMSwapBounds.
Import VMPromising VMSwapSim VMSwapLookup.
#[local] Typeclasses Transparent Memory.t view UMPromising.view.

Lemma max_cohs (f : nat → nat) addrs ts : f 0 = 0 →
  (∀ a b, f (max a b) = max (f a) (f b)) →
  TState.max_cohs addrs (ts_map f ts) = f (TState.max_cohs addrs ts).
Proof.
  intros Hz Hmax. unfold TState.max_cohs. cbn [ts_map TState.coh].
  induction addrs as [|a xs IH]; [symmetry; exact Hz|].
  cbn [map foldr]. rewrite IH, Hmax, !lookup_total_alt, lookup_fmap.
  match goal with |- context [default _ (f <$> ?x)] => destruct x end; [reflexivity|].
  f_equal. symmetry. exact Hz.
Qed.

Section Bounds.
Context (r : Memory.t) (tlbi : TLBI.t) (rc k : nat).
Local Notation p := (S (length r)).
Local Notation f := (shift (S (length r))).
Local Notation g := (unshift (S (length r))).
Local Notation e := (Ev.Tlbi tlbi rc k).

Lemma positive (m : Memory.t) addr size ts :
  0 < TState.min_promise_to_footprint m addr size ts.
Proof.
  unfold TState.min_promise_to_footprint. generalize (TState.prom_wr ts).
  intros ps. induction ps as [|[|x] xs IH].
  - rewrite filter_nil. cbn [foldr]. lia.
  - rewrite filter_cons. rewrite decide_False by (cbn; tauto). exact IH.
  - rewrite filter_cons. case_decide; cbn [foldr]; lia.
Qed.

Lemma insert_min addr size l ts long :
  TState.prom_wr long = map f (TState.prom_wr ts) →
  TState.min_promise_to_footprint (l ++ e :: r) addr size long =
  f (TState.min_promise_to_footprint (l ++ r) addr size ts).
Proof.
  intro Hp. unfold TState.min_promise_to_footprint. rewrite Hp.
  generalize (TState.prom_wr ts) as ps. intro ps.
  induction ps as [|x xs IH].
  - cbn [map]. rewrite !filter_nil. cbn [foldr]. rewrite insert_length, shift_ge by (rewrite length_app; lia). reflexivity.
  - cbn [map]. rewrite !filter_cons.
    pose proof (insert_lookup l r e x) as Hlook. unfold mlookup in Hlook. rewrite Hlook.
    assert (Hm : ∀ a b, min (f a) (f b) = f (min a b)) by (intros; shift_cases).
    repeat case_decide; try contradiction; cbn [foldr]; rewrite IH; [apply Hm|reflexivity].
Qed.

Lemma remove_min addr size l ts :
  Forall (λ t, t ≠ p) (TState.prom_wr ts) →
  TState.min_promise_to_footprint (l ++ e :: r) addr size ts =
  f (TState.min_promise_to_footprint (l ++ r) addr size (ts_map g ts)).
Proof.
  intro Havoid. apply insert_min. cbn [ts_map TState.prom_wr].
  rewrite map_map. induction Havoid as [|x xs Hx _ IH]; [reflexivity|].
  cbn [map]. rewrite shift_unshift by lia. rewrite <- IH. reflexivity.
Qed.

(** A cap immediately before a pending write may land on the inserted TLBI.
    The timestamp of the write itself always avoids that TLBI. *)
Lemma read_bound addr size imem l tmin t :
  0 < t →
  t - 1 ≤ length (l ++ r) →
  Memory.read_all_btw addr size imem (l ++ e :: r) tmin (f t - 1) =
  map (shift_bytes p) <$>
    Memory.read_all_btw addr size imem (l ++ r) (g tmin) (t - 1).
Proof.
  intros Ht Hb. unfold Memory.read_all_btw.
  destruct (decide (tmin ≤ f t - 1)) as [Hle|Hgt].
  - rewrite (read_all_btw_remove Ev.get_msg addr size imem l r e tmin (f t - 1)
      (tlbi_not_msg _ _ _) Hle ltac:(shift_cases)).
    replace (g (f t - 1)) with (t - 1) by shift_cases. reflexivity.
  - unfold PromMemory.read_all_btw. rewrite decide_False by exact Hgt. rewrite decide_False by shift_cases. reflexivity.
Qed.
End Bounds.
End VMSwapBounds.
