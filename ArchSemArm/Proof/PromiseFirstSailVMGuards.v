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
(* VM promise guards and lookup bounds after a future global event           *)
(******************************************************************************)
From ASCommon Require Import Options Common Exec FMon StateT.
From ArchSemArm Require Import ArmInst NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstSailVMReplay.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

Module VMGuardReplay.
Import VMPromising.

Lemma fold_min_bound base ps : foldr (λ p acc, min acc p) base ps ≤ base.
Proof. induction ps; cbn; lia. Qed.
Lemma fold_min_gt v base ps :
  v < foldr (λ p acc, min acc p) base ps ↔ v < base ∧ ∀ p ∈ ps, v < p.
Proof.
  induction ps as [|p ps IH]; cbn.
  - split; [intro H; split; [exact H|set_solver]|tauto].
  - split.
    + intro H. assert (Htail : v < foldr (λ p acc, min acc p) base ps) by lia.
      apply IH in Htail as [Hbase Hps]. split; [exact Hbase|].
      intros q Hq. apply elem_of_cons in Hq as [->|Hq]; [lia|apply Hps, Hq].
    + intros [Hbase Hps]. assert (Hp : v < p) by (apply Hps; left; reflexivity).
      assert (Htail : v < foldr (λ p acc, min acc p) base ps).
      { apply IH. split; [exact Hbase|]. intros q Hq. apply Hps. right. exact Hq. }
      lia.
Qed.
Lemma min_promise_bound vmax ts : TState.min_promise vmax ts ≤ S vmax.
Proof. unfold TState.min_promise. pose proof (fold_min_bound (vmax + 1) (TState.prom_wr ts ++ TState.prom_tlbi ts)). lia. Qed.
Lemma min_promise_gt v vmax ts :
  v < TState.min_promise vmax ts ↔ v ≤ vmax ∧ TState.no_promises_until v ts.
Proof.
  unfold TState.min_promise, TState.no_promises_until. split.
  - intro H. apply fold_min_gt in H as [H Hps]. split; [lia|exact Hps].
  - intros [H Hps]. apply fold_min_gt. split; [lia|exact Hps].
Qed.

Lemma emit_promise_pending tid imem mem ev ts issued :
  TState.emit_promise tid imem (ev :: mem) ev ts = Ok issued →
  TState.prom_wr issued =
    (if bool_decide (Ev.tid ev = tid) then
       match ev with
       | Ev.Msg _ => S (length mem) :: TState.prom_wr ts
       | _ => TState.prom_wr ts
       end else TState.prom_wr ts) ∧
  TState.prom_tlbi issued =
    (if bool_decide (Ev.tid ev = tid) then
       match ev with
       | Ev.Msg _ => TState.prom_tlbi ts
       | _ => S (length mem) :: TState.prom_tlbi ts
       end else TState.prom_tlbi ts).
Proof.
  unfold TState.emit_promise, TState.process_event. intro Hpromise.
  apply VMReadReplay.run_tlb_frame in Hpromise.
  destruct (bool_decide (Ev.tid ev = tid)); [destruct ev|];
    rewrite Hpromise; split; reflexivity.
Qed.

Lemma emit_promise_no_promises_until tid imem mem ev ts issued v :
  TState.emit_promise tid imem (ev :: mem) ev ts = Ok issued →
  TState.no_promises_until v ts → v ≤ length mem →
  TState.no_promises_until v issued.
Proof.
  intros Hpromise Hguard Hbound.
  pose proof (emit_promise_pending tid imem mem ev ts issued Hpromise)
    as [Hwr Htlbi].
  unfold TState.no_promises_until in *. rewrite Hwr, Htlbi.
  assert (Hfuture : v < S (length mem)) by lia.
  destruct ev; cbn [Ev.tid]; destruct (bool_decide _);
    intros p Hp; apply elem_of_app in Hp as [Hp|Hp];
    try (apply elem_of_cons in Hp as [->|Hp]);
    first [exact Hfuture|apply Hguard; apply elem_of_app; auto].
Qed.

Lemma emit_promise_no_write_promises_until tid imem mem ev ts issued v :
  TState.emit_promise tid imem (ev :: mem) ev ts = Ok issued →
  TState.no_write_promises_until v ts → v ≤ length mem →
  TState.no_write_promises_until v issued.
Proof.
  intros Hpromise Hguard Hbound.
  pose proof (emit_promise_pending tid imem mem ev ts issued Hpromise) as [Hwr _].
  unfold TState.no_write_promises_until in *. rewrite Hwr.
  assert (Hfuture : v < S (length mem)) by lia.
  destruct ev; cbn [Ev.tid]; try destruct (bool_decide _);
    intros p Hp; try (apply elem_of_cons in Hp as [->|Hp]);
    first [exact Hfuture|apply Hguard, Hp].
Qed.

Theorem emit_promise_min_bound tid imem mem ev ts issued vmax vmax' :
  TState.emit_promise tid imem (ev :: mem) ev ts = Ok issued →
  vmax ≤ length mem → vmax ≤ vmax' →
  TState.min_promise vmax ts ≤ TState.min_promise vmax' issued.
Proof.
  intros Hpromise Hmem Hmax.
  destruct (TState.min_promise vmax ts) as [|v] eqn:Hmin; [lia|].
  assert (Hlt : v < TState.min_promise vmax ts) by lia.
  apply min_promise_gt in Hlt as [Hv Hguard].
  assert (Hnew : v < TState.min_promise vmax' issued).
  { apply min_promise_gt. split; [lia|].
    eapply emit_promise_no_promises_until; [exact Hpromise|exact Hguard|lia]. }
  lia.
Qed.

Corollary emit_promise_translation_bound tid imem mem ev ts issued :
  TState.emit_promise tid imem (ev :: mem) ev ts = Ok issued →
  pred (TState.min_promise (length mem) ts) ≤
    pred (TState.min_promise (length (ev :: mem)) issued).
Proof.
  intro Hpromise. apply Nat.pred_le_mono.
  eapply emit_promise_min_bound; [exact Hpromise|lia|cbn; lia].
Qed.

Theorem emit_promise_cse_candidate tid imem mem ev ts issued vpre vmax vmax' v :
  TState.emit_promise tid imem (ev :: mem) ev ts = Ok issued →
  vmax ≤ length mem → vmax ≤ vmax' →
  v ∈ TState.cse_all vpre vmax ts →
  v ∈ TState.cse_all vpre vmax' issued.
Proof.
  intros Hpromise Hmem Hmax Hin.
  pose proof (emit_promise_min_bound tid imem mem ev ts issued vmax vmax' Hpromise Hmem Hmax).
  unfold TState.cse_all in *. rewrite elem_of_seq in *. lia.
Qed.
End VMGuardReplay.
