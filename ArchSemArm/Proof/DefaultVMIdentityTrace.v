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

From ASCommon Require Import Options Common CList Exec FMon StateT.
From ArchSemArm Require Import ArmInst VMPromising.
From ArchSemArm.Proof Require Import DefaultVM DefaultVMChoice DefaultVMChoiceRuns
  DefaultVMRes DefaultVMReverse DefaultVMIdentity.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.
#[local] Open Scope list_scope.

Import VMPromising.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

(** Record VA, table reads, returned PA and the physical request in order.
    The trace follows the same Sail continuations and outcome handler as
    run_tid. Instruction steps and promises use the default operations. *)
Inductive access :=
  | BeginWalk (va : Z)
  | ReadPTE (pa : Z)
  | Translated (pa : Z)
  | Fault
  | Fetch (pa : Z)
  | Load (pa : Z)
  | Store (pa : Z).

Definition observe (o : outcome) : list access :=
  match o with
  | TranslationStart x => [BeginWalk (bv_unsigned x.(TranslationStartInfo_va))]
  | TranslationEnd x =>
      if decide (x.(AddressDescriptor_fault).(FaultRecord_statuscode) = Fault_None)
      then [Translated (bv_unsigned x.(AddressDescriptor_paddress).(FullAddress_address))]
      else [Fault]
  | MemRead r =>
      let a := bv_unsigned r.(MemReq.address) in
      if is_ifetch r.(MemReq.access_kind) then [Fetch a]
      else if is_ttw r.(MemReq.access_kind) then [ReadPTE a]
      else [Load a]
  | MemWrite r _ _ => [Store (bv_unsigned r.(MemReq.address))]
  | _ => []
  end.

Local Notation state := (PState.t TState.t Ev.t 2).
Local Notation ppstate := (PPState.t TState.t Ev.t IIS.t).

Fixpoint paths (tid : fin 2) (m : memoryMap) (p : ppstate) (mon : iMon ()) :
    list (list access * option string) :=
  match mon with
  | Ret _ => [([], None)]
  | Next (inl out) k =>
      let r := run_outcome 2 tid m out p in
      let more := List.concat (map (λ '(q, (v, _)), paths tid m q (k v)) (Exec.results r)) in
      let errs := map (λ '(_, msg), ([], Some msg)) (Exec.errors r) in
      map (λ '(xs, err), (observe out ++ xs, err)) (more ++ errs)
  | Next (inr (ChooseFin n)) k =>
      List.concat (map (λ i, paths tid m p (k i)) (enum (fin n)))
  end.

Section Inspect.
Context (bbm nd : bool).
Local Notation isem := (sail_tiny_arm_sem nd).
Local Notation prom := (VMPromising bbm).
Definition trace tid (s : state) :=
  paths tid (PState.initmem s) (start s tid) isem.
Definition opens ms :=
  s ← PState.from_archState prom ms;
  mret (trace 0%fin s, trace 1%fin s).

Definition active ms :=
  s ← PState.from_archState prom ms;
  let config (tid : fin 2) :=
    let ts := PState.tstate tid s in
    let regs := TState.reg_map ts in
    (reg_lookup CurrentEL regs, reg_lookup SCTLR_EL1 regs, reg_lookup TTBR0_EL1 regs,
      if TState.tlb ts is Some _ then true else false) in
  mret (config 0%fin, config 1%fin).
Definition run := step bbm nd.

(** After T1's selector store, observe every STRB enabled by the LDR.
    Record the resulting memory, whether the promises are discharged,
    and the translation of the NOP in T1. *)
Definition stores (s : state) :=
  (trace 0%fin s, map (λ '(u, _), (trace 0%fin u, map (λ '(v, _), (PState.events v,
    PState.nopromises prom v, trace 1%fin v)) (Exec.results (run 0%fin u))))
    (Exec.results (run 0%fin s))).
Definition later ms :=
  s ← PState.from_archState prom ms;
  mret (map (λ '(t, _), (stores t, stores <$> PState.promise prom lo t))
    (Exec.results (run 1%fin s))).

Definition certification ms :=
  init ← PState.from_archState prom ms;
  mret (map (λ '(s, _),
    let before := candidates bbm nd s 0%fin 2 in
    after ← PState.promise prom lo s;
    let enum := fresh bbm isem term 2 after 0%fin in
    mret (bool_decide (lo ∈ before), bool_decide (hi ∈ before),
      CPState.out_of_fuel prom enum, CPState.promises prom enum,
      length (CPState.final_states prom enum), CPState.errors prom enum))
    (Exec.results (run 1%fin init))).

(** Inspect the frontier after the same two Sail instructions using
    the PF outcome handler, just before its termination guard. *)
Definition frontier fuel (s : state) :=
  let body := cinterp (CPState.run_outcome_with_promise prom (0%fin : fin 2)
    (PState.initmem s) 2) isem in
  let walk := body;; msetv (PPState.iis ∘ snd) IIS.init;; body in
  let paths := Exec.results (walk ([], start s 0%fin)) in
  map (λ '((es, q), _),
    let ts := PPState.state q in
    let done := CPState.run_to_termination isem prom term 0%fin (PState.initmem s) fuel 2 (es, q) in
    (es, PPState.mem q, TState.prom_wr ts, CPState.terminated_ts prom (term !!! 0%fin) ts,
      TState.min_new_prom_view ts, (Exec.results done).*2, (Exec.errors done).*2)) paths.

Definition inspect_frontier fuel ms :=
  init ← PState.from_archState prom ms;
  mret (map (λ '(s, _), frontier fuel <$> PState.promise prom lo s)
    (Exec.results (run 1%fin init))).

(** Individual T1 lookup results before sequencing errors and merging
    equivalent translations. VPN 3 contains the NOP at 0x3014. *)
Definition lookup_entries (s : state) : result string _ :=
  tlb ← othrow "Missing T1 TLB" (TState.tlb (PState.tstate 1%fin s));
  let mem := PState.events s in
  let fs := TLB.get_fes tlb
    (TLB.get_global_Ctxts false 3%bv ++ TLB.get_asid_Ctxts false 3%bv 0%bv) in
  mret (map (λ '(fe, evs),
    TLB.get_result_from_FE 1 (PState.initmem s) mem true 3%bv fe evs 0 0 3) fs).
Definition both_bytes ms :=
  init ← PState.from_archState prom ms;
  mret (map (λ '(s, _),
    after ← PState.promise prom lo s;
    let writes := (run 0%fin;; run 0%fin) after in
    let selected := filter (λ '(t, _), PState.events t = [hi; lo; selector])
      (Exec.results writes) in
    mret (map (λ '(t, _), lookup_entries t) selected))
    (Exec.results (run 1%fin init))).

End Inspect.

Definition entry root leaf first :=
  TLB.Result.make 0%bv [root; leaf] first 3 None.
Definition table_results (l : layout) : list (result string (list TLB.Result.t)) :=
  [Ok [entry 0x1003%bv 0x401%bv 0]; Ok [entry 0x2003%bv 0x401%bv 2]] ++
  match l with
  | Missing => [Ok []; Ok []; Error failure]
  | Mapped => [Ok [entry 0x202003%bv 0x401%bv 3]; Ok []; Ok []; Ok []]
  | Invalid => [Ok []; Ok []; Ok [entry 0x202003%bv 0%bv 3]]
  end.

Lemma t1_entries bbm nd l :
  both_bytes bbm nd (initial_for l) = Ok [Ok [Ok (table_results l)]].
Proof.
  destruct bbm, l; vm_compute;
    repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Qed.

(** With the new descriptor present, all three walks give a single
    effective translation. The retained path uses the original table. *)
Lemma merge_identity :
  TLB.Result.merge [entry 0x1003%bv 0x401%bv 0; entry 0x2003%bv 0x401%bv 2;
                    entry 0x202003%bv 0x401%bv 3] = [entry 0x1003%bv 0x401%bv 0].
Proof. vm_compute. reflexivity. Qed.

#[local] Open Scope Z_scope.

(** A completed translation returns the VA unchanged. *)
Definition identity_walk root table a op :=
  [BeginWalk a; ReadPTE root; ReadPTE table; Translated a; op a].
Definition t0 := identity_walk 0x6000 0x7000.
Definition t1 := identity_walk 0 0x1000.
Definition ok (xs : list access) : list (list access * option string) := [(xs, None)].

Lemma initialized bbm l :
  active bbm (initial_for l) =
    Ok ((Some 1%bv, Some 1%bv, Some 0x6000%bv, true),
        (Some 1%bv, Some 1%bv, Some 0%bv, true)).
Proof. destruct bbm, l; vm_compute; reflexivity. Qed.

Lemma first_accesses bbm nd l :
  opens bbm nd (initial_for l) =
    Ok (ok (t0 0x3000 Fetch ++ t0 0x5000 Load),
        ok (t1 0x3010 Fetch ++ t1 0x5000 Store)).
Proof. destruct bbm, l; vm_compute; reflexivity. Qed.

Definition strb a := ok (t0 0x3004 Fetch ++ t0 a Store).
Definition nop := t1 0x3014 Fetch.
Definition after_both l :=
  match l with
  | Missing => [([BeginWalk 0x3014], Some failure)]
  | Mapped => ok nop
  | Invalid => [(nop, None);
      ([BeginWalk 0x3014; ReadPTE 0; ReadPTE 0x202000; Fault],
        Some "Register ESR_EL1 unmapped; cannot write")]
  end.

(** With lo promised, the LDR can still see the new value 2. Only the
    hi branch retains an unfulfilled promise. Missing bytes stop the
    walk at TranslationStart, while zero bytes cause a fault after TTW. *)
Lemma physical_events bbm nd l :
  let ldr := (t0 0x3000 Fetch ++ t0 0x5000 Load, (None : option string)) in
  let low := (strb 1, [([lo; selector], true, ok nop)]) in
  later bbm nd (initial_for l) = Ok [
    (([ldr; ldr], [(strb 2, [([hi; selector], true, ok nop)]); low]),
     Ok ([ldr; ldr], [(strb 2, [([hi; lo; selector], false, after_both l)]); low]))].
Proof.
  destruct bbm, l; vm_compute;
    repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Qed.

(** Both stores can initially be promised. After promising lo the full
    enumeration completes with just the fulfilling branch and no new
    candidate. In particular, the direct hi event is unavailable. *)
Lemma after_promise bbm nd l :
  certification bbm nd (initial_for l) = Ok [Ok (true, true, false, [], 1%nat, [])].
Proof. destruct bbm, l; vm_compute; reflexivity. Qed.

(** The hi event is collected before termination. Its branch still owes
    promise 2 and the guard discards it at any remaining budget. The lo
    store fulfils that promise and reaches Terminated. *)
Lemma discarded_hi bbm nd l fuel :
  inspect_frontier bbm nd fuel (initial_for l) = Ok [Ok [
    ([hi], [hi; lo; selector], [2%nat], true, 1%nat, [], []);
    ([], [lo; selector], [], true, 0%nat, [CPState.Terminated], [])]].
Proof.
  destruct bbm, l, fuel as [|fuel]; vm_compute;
    repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Qed.
