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
(* Read and fulfilled-promise times avoid a removed non-write event           *)
(******************************************************************************)
From ASCommon Require Import Options Common Exec FMon StateT HVec.
From ArchSemArm Require Import ArmInst NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstSailVMReadBounds
  PromiseFirstSailRead PromiseFirstSailVMSwapSim.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.
#[local] Open Scope list_scope.

Module VMSwapRemoveTimes.
Import VMPromising VMSwapSim.

Lemma max_avoids p a b : a ≠ p → b ≠ p → a `max` b ≠ p.
Proof. lia. Qed.
Lemma max_list_avoids p {A} (f : A → nat) xs : 0 < p → Forall (λ x, f x ≠ p) xs →
  max_list_with f xs ≠ p.
Proof.
  intros Hp Hxs. induction Hxs as [|x xs Hx Hxs IH]; [cbn; lia|].
  cbn. apply max_avoids; assumption.
Qed.

Lemma read_all_btw_avoids addr size imem l r tlbi rc epoch tmin tmax reads :
  tmax ≤ length (l ++ Ev.Tlbi tlbi rc epoch :: r) →
  Memory.read_all_btw addr size imem (l ++ Ev.Tlbi tlbi rc epoch :: r) tmin tmax = Ok reads →
  ∀ bytes, bytes ∈ reads → Forall (λ bt, bt.2 ≠ S (length r)) bytes.
Proof.
  intros Hmax Hread bytes Hin. destruct (decide (tmin ≤ tmax)) as [Hle|Hgt].
  - unfold Memory.read_all_btw in Hread.
    rewrite read_all_btw_remove in Hread by (try reflexivity; try exact Hle; rewrite !length_app in *; cbn in *; lia).
    destruct (PromMemory.read_all_btw _ _ _ _ _ _ _) as [short|err] eqn:Hs; cbn in Hread; [|discriminate].
    injection Hread as <-. apply list_elem_of_fmap in Hin as [old [-> Hin]].
    unfold shift_bytes. apply list.Forall_fmap. apply list.Forall_forall.
    intros [byte time] Hbt. cbn. apply shift_ne.
  - unfold Memory.read_all_btw, PromMemory.read_all_btw in Hread.
    rewrite decide_False in Hread by exact Hgt. injection Hread as <-. inversion Hin.
Qed.

Lemma read_all_avoids addr size imem l r tlbi rc epoch tmin ts reads :
  let mem := (l ++ Ev.Tlbi tlbi rc epoch :: r)%list in
  Memory.read_all_btw addr size imem mem tmin
    (TState.min_promise_to_footprint mem addr size ts - 1) = Ok reads →
  ∀ bytes, bytes ∈ reads → Forall (λ bt, bt.2 ≠ S (length r)) bytes.
Proof. intro mem. apply read_all_btw_avoids, VMReadBounds.bound. Qed.

Lemma read_all_pte_avoids addr imem l r tlbi rc epoch tmin tmax reads :
  tmax ≤ length (l ++ Ev.Tlbi tlbi rc epoch :: r) →
  Memory.read_all_pte addr imem (l ++ Ev.Tlbi tlbi rc epoch :: r) tmin tmax = Ok reads →
  ∀ pte, pte ∈ reads → pte.2 ≠ S (length r).
Proof.
  intros Hmax Hread pte Hin. unfold Memory.read_all_pte in Hread.
  destruct (Memory.read_all_btw _ _ _ _ _ _) as [bytes|err] eqn:Hbytes; cbn in Hread; [|discriminate].
  injection Hread as <-. apply list_elem_of_fmap in Hin as [row [-> Hin]]. cbn.
  apply max_list_avoids; [lia|]. eapply read_all_btw_avoids; eassumption.
Qed.

Lemma fulfill_member (ev : Ev.t) promises mem time : PromMemory.fulfill ev promises mem = Some time → time ∈ promises.
Proof.
  unfold PromMemory.fulfill. rewrite head_reverse. intro H.
  apply last_Some_elem_of in H. apply list_elem_of_filter in H as [_ H]. exact H.
Qed.

Lemma fulfill_avoids p (ev : Ev.t) promises mem time : Forall (λ t, t ≠ p) promises →
  PromMemory.fulfill ev promises mem = Some time → time ≠ p.
Proof.
  intros Hp Hrun. rewrite list.Forall_forall in Hp. apply Hp. eapply fulfill_member; exact Hrun.
Qed.
End VMSwapRemoveTimes.
