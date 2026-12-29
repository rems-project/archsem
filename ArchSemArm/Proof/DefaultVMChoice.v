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
From ArchSemArm.Proof Require Import DefaultVM DefaultVMReverse.
#[local] Open Scope stdpp.

Import VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

(** T1 changes the selector at 0x5000 from 1 to 2. T0 reads it and
    writes 0x20 to that byte of T1's root descriptor. Either byte
    alone gives a mapped table. Both bytes would point at 0x202000. *)
Definition chooser : registerMap :=
  ∅ |> reg_insert _PC 0x3000 |> reg_insert R0 0 |> reg_insert R1 0x20 |> reg_insert R2 0x5000
    |> reg_insert SCTLR_EL1 0 |> reg_insert CurrentEL 1.
Definition reader : registerMap :=
  ∅ |> reg_insert _PC 0x3010 |> reg_insert R0 0 |> reg_insert R1 2 |> reg_insert R2 0x5000
    |> reg_insert SCTLR_EL1 1 |> reg_insert TCR_EL1 0 |> reg_insert TTBR0_EL1 0
    |> reg_insert ID_AA64MMFR1_EL1 0 |> reg_insert CurrentEL 1.
Definition imem : memoryMap :=
  ∅ |> mem_insert 0x5000 8 1 |> mem_insert 0 8 0x1003 |> mem_insert 0x1000 8 0x401
    |> mem_insert 0x2000 8 0x401 |> mem_insert 0x201000 8 0x401
    |> mem_insert 0x3000 4 0xf9400040 (* LDR X0,[X2] *)
    |> mem_insert 0x3004 4 0x39000001 (* STRB W1,[X0] *)
    |> mem_insert 0x3010 4 0xf9000041 (* STR X1,[X2] *)
    |> mem_insert 0x3014 4 0xd503201f. (* NOP *)
Definition initial : archState 2 :=
  {| archState.regs := [# chooser; reader]; archState.memory := imem;
     archState.address_space := PAS_NonSecure |}.
Definition term : terminationCondition 2 := [# [0x3008]; [0x3018]].

Definition lo := Ev.Msg (Msg.make 0 1 1 0x20).
Definition hi := Ev.Msg (Msg.make 0 2 1 0x20).
Definition selector := Ev.Msg (Msg.make 1 0x5000 8 2).
Definition allowed := [lo; hi; selector].
Definition pcs : list address := [0x3000; 0x3004; 0x3010; 0x3014].
Definition code : code_region := λ a, ∃ pc, pc ∈ pcs ∧ addr_in_range pc 4%N a.
Definition history_ok (es : list Ev.t) := forallb (λ e, bool_decide (e ∈ allowed)) es.

Definition fetch_ok (o : outcome) : bool :=
  match o with
  | MemRead req =>
      if is_ifetch req.(MemReq.access_kind) then
        bool_decide (req.(MemReq.address) ∈ pcs ∧ req.(MemReq.size) = 4%N)
      else true
  | _ => true
  end.

Section Check.
Context (bbm nd : bool).
Local Notation prom := (VMPromising bbm).
Local Notation isem := (sail_tiny_arm_sem nd).
Local Notation state := (PState.t TState.t Ev.t 2).
Local Notation ppstate := (PPState.t TState.t Ev.t IIS.t).

(** Check even prefixes of instructions whose continuation later
    discards. [next] checks the continuation at a nonterminal return. *)
Fixpoint instruction_ok (tid : fin 2) (m : memoryMap) (next : ppstate → bool)
    (p : ppstate) (mon : iMon ()) : bool :=
  history_ok (PPState.mem p) &&
  match mon with
  | Ret _ => CPState.terminated_ts prom (term !!! tid) (PPState.state p) ||
      next (PPState.Make (PPState.state p) (PPState.mem p) IIS.init)
  | Next (inl out) k =>
      fetch_ok out && forallb (λ '(q, (r, _)), instruction_ok tid m next q (k r))
        (Exec.results (run_outcome 2 tid m out p))
  | Next (inr (ChooseFin n)) k =>
      forallb (λ i, instruction_ok tid m next p (k i)) (enum (fin n))
  end.

Fixpoint program_ok tid m (depth : nat) (p : ppstate) : bool :=
  match depth with
  | O => false
  | S k => instruction_ok tid m (program_ok tid m k) p isem
  end.

Definition start (s : state) tid :=
  PPState.Make (PState.tstate tid s) (PState.events s) IIS.init.
Definition explore (s : state) tid f :=
  CPState.run_to_termination isem prom term tid (PState.initmem s)
    f (length (PState.events s)) ([], start s tid).
Definition candidates (s : state) (tid : fin 2) f :=
  prom.(Promising.filter_promises) 2 tid (PState.events s)
    (CPState.promises prom (fresh bbm isem term f s tid)).
Definition sample_ok (s : state) tid f :=
  let r := explore s tid f in
  forallb (λ '((es, q), _), history_ok (es ++ PPState.mem q)) (Exec.results r) &&
  forallb (λ '((es, q), _), history_ok (es ++ PPState.mem q)) (Exec.errors r) &&
  forallb (λ e, bool_decide (e ∈ candidates s tid 2%nat)) (candidates s tid f).

(** For this program, two instructions suffice to explore a thread.
    Check this bound and the inclusion of every smaller budget's
    candidates in those of the complete enumeration. *)
Definition thread_ok (s : state) (tid : fin 2) :=
  negb (CPState.out_of_fuel prom (fresh bbm isem term 2 s tid)) &&
  forallb (sample_ok s tid) [0%nat; 1%nat; 2%nat] &&
  (CPState.terminated_ts prom (term !!! tid) (PState.tstate tid s) ||
    program_ok tid (PState.initmem s) 2 (start s tid)).

Definition node_ok (s : state) :=
  history_ok (PState.events s) && forallb (thread_ok s) (enum (fin 2)).

(** Check the successors once, at budget two. The safety proof shows
    that these cover both kinds of transition with arbitrary budgets.
    Running out of depth always fails the check. *)
Fixpoint path_ok (depth : nat) (s : state) : bool :=
  match depth with
  | O => false
  | S k =>
      node_ok s && forallb (λ '(s', res),
        if res is Some _ then true else path_ok k s')
        (Exec.results (CPState.run_transition isem prom term 2%nat s))
  end.
Definition root_ok :=
  match PState.from_archState prom initial with
  | Ok s => path_ok 7 s
  | Error _ => false
  end.
End Check.

Lemma check_root b nd : root_ok b nd = true.
Proof. destruct b, nd; vm_compute; reflexivity. Qed.
