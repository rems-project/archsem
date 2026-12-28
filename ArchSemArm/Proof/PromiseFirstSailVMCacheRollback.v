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
(* Historical cache observations survive future cache fills                  *)
(******************************************************************************)
From ASCommon Require Import Options Common Exec FMon StateT HVec.
From ArchSemArm Require Import ArmInst NormalizationVM.
From ArchSemArm.Proof Require Import PromiseFirstSailVMCache
  PromiseFirstSailVMCacheHistory.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

Module VMCacheRollback.
Import VMPromising VMCacheReplay.
#[local] Existing Instance TLB.Decision_affects.
Local Notation action A := (stateT TLB.t (result string) A).

Definition past time (events : TLB.Entry.events) :=
  filter (λ '(_, stamp), stamp ≤ time) events.
Definition rows {A} time (entries : list (A * TLB.Entry.events)) :=
  filter (λ entry, entry.2 ≠ []) (map (λ '(entry, events), (entry, past time events)) entries).
Definition same_past time (old new : TLB.VATLB.t) :=
  ∀ ctxt, rows time (TLB.VATLB.get ctxt old) = rows time (TLB.VATLB.get ctxt new).

Lemma same_past_refl time cache : same_past time cache cache.
Proof. intro ctxt. reflexivity. Qed.
Lemma same_past_trans time old mid new :
  same_past time old mid → same_past time mid new → same_past time old new.
Proof. intros Hleft Hright ctxt. rewrite Hleft. apply Hright. Qed.
Lemma past_future bound event time events : bound < time →
  past bound ((event, time) :: events) = past bound events.
Proof. intro Htime. unfold past. rewrite filter_cons, decide_False by (cbn; lia). reflexivity. Qed.
Lemma rows_cons {A} bound (key : A) events entries :
  rows bound ((key, events) :: entries) =
  if decide (past bound events ≠ []) then (key, past bound events) :: rows bound entries
  else rows bound entries.
Proof. unfold rows. cbn [map]. rewrite filter_cons. reflexivity. Qed.

Lemma rows_update {K} `{EqDecision K} bound key f (entries : list (K * TLB.Entry.events)) :
  (∀ events, lookup_assoc key entries = Some events →
    ∃ events', f (Some events) = Some events' ∧ past bound events' = past bound events) →
  (lookup_assoc key entries = None → ∀ events', f None = Some events' → past bound events' = []) →
  rows bound (partial_alter_assoc f key entries) = rows bound entries.
Proof.
  induction entries as [|[first events] rest IH]; intros Hsome Hnone.
  - cbn [partial_alter_assoc]. destruct (f None) as [events'|] eqn:Hnew; [|reflexivity].
    rewrite rows_cons, Hnone by reflexivity. rewrite decide_False by tauto. reflexivity.
  - cbn [partial_alter_assoc]. destruct (decide (key = first)) as [->|Hne].
    + destruct (Hsome events ltac:(cbn [lookup_assoc]; rewrite decide_True by reflexivity; reflexivity))
        as [events' [Hnew Hpast]]. rewrite Hnew, !rows_cons, Hpast. reflexivity.
    + rewrite !rows_cons. rewrite IH; [reflexivity| |].
      * intros old Hlookup. apply Hsome. cbn [lookup_assoc]. rewrite decide_False by exact Hne. exact Hlookup.
      * intro Hlookup. apply Hnone. cbn [lookup_assoc]. rewrite decide_False by exact Hne. exact Hlookup.
Qed.

Lemma update_same_past bound cache fe f :
  (∀ events, cache !! fe = Some events →
    ∃ events', f (Some events) = Some events' ∧ past bound events' = past bound events) →
  (cache !! fe = None → ∀ events', f None = Some events' → past bound events' = []) →
  same_past bound cache (partial_alter f fe cache).
Proof.
  intros Hsome Hnone ctxt. unfold partial_alter, TLB.VATLB.partial_alter_fe.
  destruct (decide (TLB.FE.ctxt fe = ctxt)) as [<-|Hne].
  - rewrite get_alter_entries_same. symmetry. apply rows_update; assumption.
  - rewrite get_alter_entries_other by exact Hne. reflexivity.
Qed.

Lemma rows_map {A} bound (f : A → TLB.Entry.events → TLB.Entry.events) entries :
  (∀ key events, past bound (f key events) = past bound events) →
  rows bound (map (λ '(key, events), (key, f key events)) entries) = rows bound entries.
Proof.
  intro Hf. unfold rows. rewrite map_map. f_equal. apply map_ext.
  intros [key events]. cbn. rewrite Hf. reflexivity.
Qed.
Lemma map_same_past bound f cache :
  (∀ fe events, past bound (f fe events) = past bound events) →
  same_past bound cache (TLB.VATLB.map_fe f cache).
Proof. intros Hf ctxt. rewrite get_map_fe, rows_map by auto. reflexivity. Qed.

Lemma fill_entry_same_past bound time fe old new loaded :
  bound < time → TLB.fill_entry time fe old = Ok (new, loaded) →
  same_past bound (TLB.vatlb old) (TLB.vatlb new).
Proof.
  intros Htime Hfill. unfold TLB.fill_entry in Hfill. cbn in Hfill.
  unfold mget in Hfill.
  unfold mbind, st_bind, fmap, st_fmap, mcall, st_call_MState, mret, st_ret,
    result_bind, result_ret, result_fmap, compose in Hfill. cbn in Hfill.
  destruct (TLB.vatlb old !! fe) as [events|] eqn:Hlookup; try rewrite Hlookup in Hfill.
  - destruct events as [|[event stamp] rest].
    + unfold mret, result_ret in Hfill. injection Hfill as <- <-.
      apply update_same_past.
      * intros events Hget. rewrite Hlookup in Hget. injection Hget as <-.
        eexists. split; [reflexivity|apply past_future, Htime].
      * intro Hnone. rewrite Hlookup in Hnone. discriminate.
    + destruct event.
      * unfold mret, result_ret in Hfill. injection Hfill as <- <-. apply same_past_refl.
      * unfold mret, result_ret in Hfill. injection Hfill as <- <-.
        apply update_same_past.
        -- intros events Hget. rewrite Hlookup in Hget. injection Hget as <-.
           eexists. split; [reflexivity|apply past_future, Htime].
        -- intro Hnone. rewrite Hlookup in Hnone. discriminate.
  - destruct (decide (TLB.FE.is_table fe));
      unfold mret, result_ret, mbind, result_bind in Hfill; cbn in Hfill;
      injection Hfill as <- <-.
    all: apply update_same_past;
      [intros events Hget; rewrite Hlookup in Hget; discriminate
      |intros _ events' Hnew; injection Hnew as <-; apply past_future, Htime].
Qed.

Definition preserves {A} (bound : nat) (run : action A) : Prop :=
  ∀ old new ret, run old = Ok (new, ret) → same_past bound (TLB.vatlb old) (TLB.vatlb new).

Lemma preserves_ret {A} bound (a : A) : preserves bound (mret a).
Proof.
  intros old new ret Hrun. change (@Ok string _ (old, a) = Ok (new, ret)) in Hrun.
  injection Hrun as <- <-. apply same_past_refl.
Qed.

Lemma preserves_bind {A B} bound (run : action A) (k : A → action B) :
  preserves bound run → (∀ a, preserves bound (k a)) → preserves bound (run ≫= k).
Proof.
  intros Hrun Htail old new ret Hresult.
  unfold mbind, st_bind, result_bind in Hresult.
  destruct (run old) as [[mid a]|err] eqn:Hfirst; [|discriminate].
  eapply same_past_trans; [eapply Hrun; exact Hfirst|eapply Htail; exact Hresult].
Qed.

Lemma preserves_fmap {A B} bound (run : action A) (f : A → B) :
  preserves bound run → preserves bound (f <$> run).
Proof.
  intros Hrun old new ret Hresult.
  unfold fmap, st_fmap, result_fmap in Hresult.
  destruct (run old) as [[mid a]|err] eqn:Hfirst; [|discriminate].
  injection Hresult as <- <-. eapply Hrun. exact Hfirst.
Qed.

Lemma preserves_get {A} bound (proj : TLB.t → A) : preserves bound (mget proj).
Proof.
  intros old new ret Hresult.
  change (@Ok string _ (old, proj old) = Ok (new, ret)) in Hresult.
  injection Hresult as <- <-. apply same_past_refl.
Qed.

Lemma preserves_lift {A} bound (r : result string A) : preserves bound (mlift r).
Proof.
  destruct r as [a|err]; intros old new ret Hresult.
  - change (@Ok string _ (old, a) = Ok (new, ret)) in Hresult.
    injection Hresult as <- <-. apply same_past_refl.
  - discriminate.
Qed.

Lemma preserves_throw {A} bound (err : string) : preserves bound (mthrow err : action A).
Proof. intros old new ret Hresult. discriminate. Qed.

Lemma preserves_othrow {A} bound (err : string) (opt : option A) : preserves bound (othrow err opt).
Proof. destruct opt; [apply preserves_ret|apply preserves_throw]. Qed.

Lemma preserves_guard bound (err : string) (P : Prop) `{Decision P} : preserves bound (guard_or err P).
Proof. unfold guard_or. destruct (decide P); [apply preserves_ret|apply preserves_throw]. Qed.

Lemma preserves_guard_unit bound (err : string) (P : Prop) `{Decision P} : preserves bound (guard_or' err P).
Proof. unfold guard_or'. apply preserves_bind; [apply preserves_guard|intro; apply preserves_ret]. Qed.

Lemma preserves_mapM {A B} bound (f : A → action B) xs :
  (∀ a, preserves bound (f a)) → preserves bound (mapM f xs).
Proof.
  intro Hf. induction xs as [|a xs IH]; cbn [mapM]; [apply preserves_ret|].
  apply preserves_bind; [apply Hf|]. intro b.
  apply preserves_bind; [exact IH|]. intro bs. apply preserves_ret.
Qed.

Lemma preserves_fill_entry bound time fe :
  bound < time → preserves bound (TLB.fill_entry time fe).
Proof. intros Htime old new ret Hrun. eapply fill_entry_same_past; eassumption. Qed.

Ltac solve_preserves :=
  first
    [ apply preserves_ret
    | apply preserves_get
    | apply preserves_lift
    | apply preserves_throw
    | apply preserves_othrow
    | apply preserves_guard
    | apply preserves_guard_unit
    | apply preserves_fill_entry; assumption
    | apply preserves_fmap; solve_preserves
    | apply preserves_bind; [solve_preserves|intro; solve_preserves]
    | apply preserves_mapM; intro; solve_preserves
    | match goal with |- preserves _ (match ?x with _ => _ end) =>
        destruct x; solve_preserves end ].

Lemma preserves_fill_root bound imem mem time roots :
  bound < time → preserves bound (TLB.fill_root imem mem time roots).
Proof.
  intro Htime. unfold TLB.fill_root. solve_preserves.
Qed.

Lemma preserves_fill_from_entry bound imem mem time entry :
  bound < time → preserves bound (TLB.fill_from_entry imem mem time entry).
Proof.
  intro Htime. unfold TLB.fill_from_entry. solve_preserves.
Qed.

Lemma preserves_fill_from_entries_step bound imem mem time entries :
  bound < time → preserves bound (TLB.fill_from_entries_step imem mem time entries).
Proof.
  intro Htime. unfold TLB.fill_from_entries_step.
  apply preserves_fmap, preserves_mapM. intro entry.
  apply preserves_fill_from_entry, Htime.
Qed.

Lemma preserves_fill_from_entries bound imem mem time entries :
  bound < time → preserves bound (TLB.fill_from_entries imem mem time entries).
Proof.
  intro Htime. unfold TLB.fill_from_entries.
  do 3 (apply preserves_bind; [apply preserves_fill_from_entries_step, Htime|intro]).
  apply preserves_guard_unit.
Qed.

Lemma preserves_fill_from_roots bound imem mem time roots :
  bound < time → preserves bound (TLB.fill_from_roots imem mem time roots).
Proof.
  intro Htime. unfold TLB.fill_from_roots.
  apply preserves_bind; [apply preserves_fill_root, Htime|].
  intro entries. apply preserves_fill_from_entries, Htime.
Qed.
Lemma preserves_vatlb bound (f : TLB.VATLB.t → TLB.VATLB.t) :
  (∀ cache, same_past bound cache (f cache)) → preserves bound (mset TLB.vatlb f).
Proof.
  intros Hf old new ret Hrun. destruct ret.
  change (@Ok string _ (set TLB.vatlb f old, ()) = Ok (new, ())) in Hrun.
  injection Hrun as <-. apply Hf.
Qed.

Lemma preserves_relevant_entries bound asids page :
  preserves bound (TLB.get_relevant_entries asids page).
Proof. unfold TLB.get_relevant_entries. solve_preserves. Qed.

Lemma preserves_tlbi_marker bound time issuer fe :
  bound < time → preserves bound (mset TLB.vatlb (alter (λ events, if events is [] then [] else (TLB.Entry.Tlbi issuer, time)::events) fe)).
Proof.
  intro Htime. apply preserves_vatlb. intro cache.
  unfold alter, alter_default. apply update_same_past.
  - intros events Hlookup. destruct events as [|event events]; eexists; split;
      try reflexivity. apply past_future, Htime.
  - intros Hnone events' Hnew. discriminate.
Qed.

Lemma preserves_invalidate_all bound time tlbi :
  bound < time → preserves bound (mset TLB.vatlb (TLB.VATLB.map_fe
    (λ fe events, if decide (TLB.affects tlbi fe)
      then (if events is [] then [] else (TLB.Entry.Tlbi (TLBI.tid tlbi), time) :: events) else events))).
Proof.
  intro Htime. apply preserves_vatlb. intro cache. apply map_same_past.
  intros fe events. destruct (decide (TLB.affects tlbi fe)); [destruct events|];
    try reflexivity. apply past_future, Htime.
Qed.

Ltac solve_fill_preserves :=
  first
    [ apply preserves_fill_root; assumption
    | apply preserves_fill_from_entry; assumption
    | apply preserves_fill_from_entries; assumption
    | apply preserves_fill_from_roots; assumption
    | apply preserves_tlbi_marker; assumption
    | apply preserves_invalidate_all; assumption
    | apply preserves_relevant_entries
    | solve_preserves
    | apply preserves_fmap; solve_fill_preserves
    | apply preserves_bind; [solve_fill_preserves|intro; solve_fill_preserves]
    | apply preserves_mapM; intro; solve_fill_preserves
    | match goal with |- preserves _ (match ?x with _ => _ end) =>
        destruct x; solve_fill_preserves end ].

Lemma preserves_fill_write bound imem mem time roots msg :
  bound < time → preserves bound (TLB.fill_write imem mem time roots msg).
Proof. intro Htime. unfold TLB.fill_write. solve_fill_preserves. Qed.

Lemma preserves_fill_tlbi bound imem mem time roots tlbi :
  bound < time → preserves bound (TLB.fill_tlbi imem mem time roots tlbi).
Proof. intro Htime. unfold TLB.fill_tlbi. solve_fill_preserves. Qed.

Theorem fill_event_same_past bound tid imem mem time roots ev old new :
  bound < time → TLB.fill_event tid imem mem time roots ev old = Ok (new, ()) →
  same_past bound (TLB.vatlb old) (TLB.vatlb new).
Proof.
  intro Htime. assert (Hpres : preserves bound (TLB.fill_event tid imem mem time roots ev)); [|intro Hrun; exact (Hpres old new () Hrun)].
  unfold TLB.fill_event. destruct ev as [msg|tlbi recipient epoch].
  - apply preserves_fill_write, Htime.
  - destruct (decide (tid = recipient)); [apply preserves_fill_tlbi, Htime|apply preserves_ret].
Qed.

Theorem fill_promise_same_past tid imem mem ev old new :
  TLB.fill_promise tid imem (ev :: mem) ev old = Ok (new, ()) →
  same_past (length mem) (TLB.vatlb old) (TLB.vatlb new).
Proof.
  assert (Hpres : preserves (length mem) (TLB.fill_promise tid imem (ev :: mem) ev)); [|intro Hrun; exact (Hpres old new () Hrun)].
  unfold TLB.fill_promise. apply preserves_bind; [apply preserves_get|].
  intro roots. intros before after ret Hfill. destruct ret.
  eapply fill_event_same_past; [|exact Hfill]. cbn. lia.
Qed.
Theorem emit_promise_cache_same_past tid imem mem ev ts ts' old :
  TState.tlb ts = Some old →
  TState.emit_promise tid imem (ev :: mem) ev ts = Ok ts' →
  ∃ new, TState.tlb ts' = Some new ∧
    same_past (length mem) (TLB.vatlb old) (TLB.vatlb new).
Proof.
  intros Hcache Hpromise.
  set (pending := if bool_decide (Ev.tid ev = tid) then
    match ev with
    | Ev.Msg _ => TState.promise_write (length (ev :: mem)) ts
    | _ => TState.promise_tlbi (length (ev :: mem)) ts
    end else ts).
  assert (Hpending : TState.tlb pending = Some old).
  { unfold pending. destruct (bool_decide (Ev.tid ev = tid)); [destruct ev|]; exact Hcache. }
  change (TState.run_tlb (TLB.fill_promise tid imem (ev :: mem) ev) pending = Ok ts') in Hpromise.
  unfold TState.run_tlb in Hpromise. rewrite Hpending in Hpromise.
  destruct (TLB.fill_promise tid imem (ev :: mem) ev old) as [[new []]|err] eqn:Hfill;
    cbn in Hpromise; [|discriminate].
  injection Hpromise as <-. exists new. split; [reflexivity|].
  eapply fill_promise_same_past. exact Hfill.
Qed.
End VMCacheRollback.
