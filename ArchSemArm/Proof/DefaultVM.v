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

(** Default Sail VM runners and the code-immutability premise. *)
From ASCommon Require Import Options Common CList Exec FMon StateT.
From ArchSemArm Require Import ArmInst VMPromising.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

(** The production runners are used directly. These equalities also identify
    the operational model used by the OCaml driver. *)
Lemma direct_entry bbm isem fuel :
  VMPromising_exe bbm isem fuel =
  opModel.to_archModel (VMPromising_opmodel bbm isem) fuel.
Proof. reflexivity. Qed.

Lemma cached_entry bbm isem fuel :
  VMPromising_pf bbm isem fuel =
  opModel.to_archModel (VMPromising_opmodel_pf bbm isem) fuel.
Proof. reflexivity. Qed.

Section Reference.
Context (isem : iMon ()) (prom : Promising.Model) {n : nat}
    (term : terminationCondition n).
Local Notation state := (PState.t prom.(Promising.tState) prom.(Promising.mEvent) n).
Local Notation final := (option {s & archState.is_terminated term s}).

Definition filtered (tid : fin n) (st : state) fuel ts : CPState.EnumerationResult prom :=
  let mem := PState.events st in
  let raw := CPState.enumerate_results isem prom term tid (PState.initmem st) fuel ts mem in
  {| CPState.promises := prom.(Promising.filter_promises) n tid mem (CPState.promises prom raw);
     CPState.final_states := CPState.final_states prom raw;
     CPState.errors := CPState.errors prom raw;
     CPState.out_of_fuel := CPState.out_of_fuel prom raw |}.

Definition validate_tuple (st : state) : Exec.t state string unit :=
  guard_discard $ PState.nopromises prom st;;
  let errs := PState.check_valid_end prom st in
  if errs is [] then mret ()
  else err ← mchoosel errs; mthrow err.

(** The uncached reference from the original default claim. It recomputes
    every enumeration, picks a filtered promise or a full tuple of final
    thread states, and validates the tuple. *)
Definition reference_step (fuel : nat) : Exec.t state string final :=
  st ← mGet;
  let results := vmap (λ '(tid, ts), filtered tid st fuel ts)
    (venumerate (PState.tstates st)) in
  opt ← mchoosel (seq 0 4);
  match opt : nat with
  | 0 =>
      tid ← mchoosef (fin n);
      ev ← mchoosel (CPState.promises prom (results !!! tid));
      next ← mlift (PState.promise prom ev st);
      mSetv next;;
      mret None
  | 1 =>
      states ← mchoosel $ cprodn (vmap (CPState.final_states prom) results);
      let next := PState.Make states (PState.initmem st) (PState.events st) in
      pt ← guard_discard $ PState.terminated prom term next;
      validate_tuple next;;
      mret (Some (CPState.to_final_archState (CPState.make_final prom term next pt)))
  | 2 =>
      err ← mchoosel $ List.concat (vmap (CPState.errors prom) results);
      mthrow err
  | _ =>
      if bool_decide (∃ x ∈ map (CPState.out_of_fuel prom) results, (x : bool))
      then mthrow "Promise first: out of fuel in enumeration" else mdiscard
  end.

(** A second control keeps the full production transition, including its
    stuck-thread check, and starts it with an empty cache at every step. *)
Definition recompute_step (fuel : nat) : Exec.t state string final :=
  λ st, let cold := CPState.PFMake prom st (vreplicate n None) in
    let step := CPState.run_transition_promise_first isem prom term fuel cold in
    Exec.map_state (CPState.pstate prom) step.
End Reference.

Definition uncached (prom : Promising.Model) (isem : iMon ()) :=
  opModel.to_archModel (λ n, opModel.Make n _ (λ _, PState.from_archState prom)
    (λ term _, reference_step isem prom term)).

Definition recomputed (prom : Promising.Model) (isem : iMon ()) :=
  opModel.to_archModel (λ n, opModel.Make n _ (λ _, PState.from_archState prom)
    (λ term _, recompute_step isem prom term)).

(** These are the default definitions of PromiseFirstSailVMDefaultCounterexample
    at 0bfabe7, instantiated with the unmodified model and reference above. *)
Definition code_region := address → Prop.

Definition event_misses_code {ev : Type}
    (read_byte : address → ev → option (bv 8))
    (code : code_region) (event : ev) : Prop :=
  ∀ addr, code addr → read_byte addr event = None.

Definition no_self_modifying_history {ev : Type}
    (read_byte : address → ev → option (bv 8))
    (code : code_region) (events : list ev) : Prop :=
  ∀ event, event ∈ events → event_misses_code read_byte code event.

Definition code_covers_range (code : code_region) (addr : address) (size : N) :=
  ∀ a, addr_in_range addr size a → code a.

Inductive PromiseFirstReachable
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n)
    (use_pf : bool) :
    PState.t prom.(Promising.tState) prom.(Promising.mEvent) n → Prop :=
| PromiseFirstReachable_init st :
    PState.from_archState prom initMs = Ok st →
    PromiseFirstReachable prom isem term initMs use_pf st
| PromiseFirstReachable_step fuel st st' :
    PromiseFirstReachable prom isem term initMs use_pf st →
    Exec.elem_of_results (st', None)
      ((if use_pf then reference_step isem prom term fuel
        else CPState.run_transition isem prom term fuel) st) →
    PromiseFirstReachable prom isem term initMs use_pf st'.

Inductive PromiseFirstObservedHistory
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n) :
    list prom.(Promising.mEvent) → Prop :=
| PromiseFirstObservedHistory_prefix use_pf st :
    PromiseFirstReachable prom isem term initMs use_pf st →
    PromiseFirstObservedHistory prom isem term initMs (PState.events st)
| PromiseFirstObservedHistory_success use_pf st tid fuel new_proms ppst ending :
    PromiseFirstReachable prom isem term initMs use_pf st →
    Exec.elem_of_results ((new_proms, ppst), ending)
      (CPState.run_to_termination isem prom term tid (PState.initmem st)
        fuel (length (PState.events st))
        ([], PPState.Make (PState.tstate tid st) (PState.events st)
          prom.(Promising.iis_init))) →
    PromiseFirstObservedHistory prom isem term initMs
      (new_proms ++ PPState.mem ppst)
| PromiseFirstObservedHistory_error use_pf st tid fuel new_proms ppst err :
    PromiseFirstReachable prom isem term initMs use_pf st →
    ((new_proms, ppst), err) ∈ Exec.errors
      (CPState.run_to_termination isem prom term tid (PState.initmem st)
        fuel (length (PState.events st))
        ([], PPState.Make (PState.tstate tid st) (PState.events st)
          prom.(Promising.iis_init))) →
    PromiseFirstObservedHistory prom isem term initMs
      (new_proms ++ PPState.mem ppst).

(** Code immutability is a property of the given program's histories.  The
    reader is tied to the model's event type; unrelated events cannot be used
    to discharge this premise. *)
Definition PromiseFirstNoSelfModifying
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n)
    (read_byte : address → prom.(Promising.mEvent) → option (bv 8))
    (code : code_region) : Prop :=
  ∀ events, PromiseFirstObservedHistory prom isem term initMs events →
    no_self_modifying_history read_byte code events.

Definition VMPromisingReadByte : address → Ev.t → option (bv 8) :=
  λ addr ev,
    match Ev.get_msg ev with
    | Some msg => Msg.read_byte addr msg
    | None => None
    end.

Section SailPrefixes.
Context (prom : Promising.Model) (nondet : bool) {n : nat}
  (term : terminationCondition n) (initMs : archState n) (tid : fin n).
Local Notation ppState :=
  (PPState.t prom.(Promising.tState) prom.(Promising.mEvent) prom.(Promising.iis)).

Inductive SailThreadPrefix : memoryMap → ppState → iMon () → Prop :=
| SailThreadPrefix_start use_pf st :
    PromiseFirstReachable prom (sail_tiny_arm_sem nondet) term initMs use_pf st →
    CPState.terminated_ts prom (term !!! tid) (PState.tstate tid st) = false →
    SailThreadPrefix (PState.initmem st)
      (PPState.Make (PState.tstate tid st) (PState.events st)
        prom.(Promising.iis_init)) (sail_tiny_arm_sem nondet)
| SailThreadPrefix_outcome imem ppst ppst' out k ret vpre :
    SailThreadPrefix imem ppst (Next (inl out) k) →
    Exec.elem_of_results (ppst', (ret, vpre))
      (prom.(Promising.handle_outcome) n tid imem out ppst) →
    SailThreadPrefix imem ppst' (k ret)
| SailThreadPrefix_choice imem ppst choices k (i : fin choices) :
    SailThreadPrefix imem ppst (Next (inr (ChooseFin choices)) k) →
    SailThreadPrefix imem ppst (k i)
| SailThreadPrefix_next imem ppst :
    SailThreadPrefix imem ppst (Ret ()) →
    CPState.terminated_ts prom (term !!! tid) (PPState.state ppst) = false →
    SailThreadPrefix imem
      (PPState.Make (PPState.state ppst) (PPState.mem ppst)
        prom.(Promising.iis_init)) (sail_tiny_arm_sem nondet).

End SailPrefixes.

Record SailNoSelfModifying (prom : Promising.Model) (nondet : bool)
    {n : nat} (term : terminationCondition n) (initMs : archState n)
    (read_byte : address → prom.(Promising.mEvent) → option (bv 8))
    (code : code_region) : Prop := {
  sail_observed_code_immutable :
    PromiseFirstNoSelfModifying prom (sail_tiny_arm_sem nondet)
      term initMs read_byte code;
  sail_prefix_code_immutable :
    ∀ tid imem ppst mon,
      SailThreadPrefix prom nondet term initMs tid imem ppst mon →
      no_self_modifying_history read_byte code (PPState.mem ppst);
  sail_fetch_code_covered :
    ∀ tid imem ppst req k,
      SailThreadPrefix prom nondet term initMs tid imem ppst
        (Next (inl (MemRead req)) k) →
      is_ifetch req.(MemReq.access_kind) = true →
      code_covers_range code req.(MemReq.address) req.(MemReq.size)
}.

Definition VMSailNoSelfModifying bbm nondet {n}
    (term : terminationCondition n) initMs code : Prop :=
  SailNoSelfModifying (VMPromising.VMPromising bbm) nondet
    term initMs VMPromisingReadByte code.

Definition PromiseFirstFinalStateEquiv
    (prom : Promising.Model) (isem : iMon ())
    {n : nat} (term : terminationCondition n) (initMs : archState n) : Prop :=
  ∀ fs : archState n,
    (∃ fuel pt, archModel.Res.FinalState fs pt ∈
      Promising_to_Modelc prom isem fuel n term initMs) ↔
    (∃ fuel pt, archModel.Res.FinalState fs pt ∈
      uncached prom isem fuel n term initMs).

Definition VMPromisingFinalStateEquiv bbm isem {n}
    (term : terminationCondition n) initMs : Prop :=
  PromiseFirstFinalStateEquiv (VMPromising.VMPromising bbm) isem term initMs.

Definition VMSailPromiseFirstClaim : Prop :=
  ∀ bbm nondet n (term : terminationCondition n) initMs code,
    VMSailNoSelfModifying bbm nondet term initMs code →
    VMPromisingFinalStateEquiv bbm (sail_tiny_arm_sem nondet) term initMs.

Definition reaches {n} (runner : nat → archModel.c ∅) (term : terminationCondition n)
    (initial fs : archState n) :=
  ∃ fuel pt, archModel.Res.FinalState fs pt ∈ runner fuel n term initial.

Definition DefaultPreservation : Prop :=
  ∀ bbm nondet n (term : terminationCondition n) initial code,
    VMSailNoSelfModifying bbm nondet term initial code →
    ∀ fs, reaches (VMPromising_exe bbm (sail_tiny_arm_sem nondet)) term initial fs →
      reaches (VMPromising_pf bbm (sail_tiny_arm_sem nondet)) term initial fs.

Definition DefaultEquivalence : Prop :=
  ∀ bbm nondet n (term : terminationCondition n) initial code,
    VMSailNoSelfModifying bbm nondet term initial code →
    ∀ fs, reaches (VMPromising_exe bbm (sail_tiny_arm_sem nondet)) term initial fs ↔
      reaches (VMPromising_pf bbm (sail_tiny_arm_sem nondet)) term initial fs.
