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
From ArchSemArm.Proof Require Import DefaultVM DefaultVMRes DefaultVMReverse DefaultVMChoice.
#[local] Open Scope stdpp.

Import VMPromising.
#[local] Open Scope nat_scope.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

Definition failure := "Memory read of unmapped bytes at 0x202000".

(** Count raw normal results, preserving their multiplicities, and collect
    the distinct error messages. Equivalence itself uses [R.equiv]. *)
Definition digest (rs : listset (archModel.res ∅ 2 term)) :=
  (length (omap (λ r, match r with R.FinalState fs _ => Some fs | _ => None end)
    (listset_car rs)), diagnostics rs).

Section Runs.
Context (bbm nd : bool).
Local Notation isem := (sail_tiny_arm_sem nd).
Local Notation prom := (VMPromising bbm).
Definition direct f := VMPromising_exe bbm isem f 2 term initial.
Definition cached f := VMPromising_pf bbm isem f 2 term initial.
Definition reference f := uncached prom isem f 2 term initial.
Definition cold f := recomputed prom isem f 2 term initial.

(** The tails are symbolic. Every completed search is covered. *)
Lemma pf_all k :
  digest (cached (4 + k)) = (3, []) ∧
  digest (cold (4 + k)) = (3, []) ∧
  digest (reference (4 + k)) = (3, []).
Proof.
  unfold cached, cold, reference.
  destruct bbm, nd, k as [|k]; vm_compute; repeat split; reflexivity.
Qed.

Lemma direct_all k :
  digest (direct (7 + k)) = (113, [failure]).
Proof. unfold direct. destruct bbm, nd; vm_compute; reflexivity. Qed.

Lemma direct_short d :
  d < 7 → "Out of fuel" ∈ diagnostics (direct d).
Proof.
  intro Hd.
  assert (H : forallb (λ f, bool_decide ("Out of fuel" ∈ diagnostics (direct f)))
    (seq 0 7) = true).
  { unfold direct. destruct bbm, nd; vm_compute; reflexivity. }
  apply List.forallb_forall with (x := d) in H.
  - by apply bool_decide_eq_true in H.
  - apply List.in_seq. lia.
Qed.

Lemma pf_short p :
  p < 4 → ∃ msg, exhausted msg ∧ msg ∈ diagnostics (cached p).
Proof.
  intros Hp. destruct p as [|[|[|[|p]]]]; [..|lia].
  1-3: exists "Out of fuel"; split; [by left|].
  4: exists "Promise first: out of fuel in enumeration"; split; [by right; right|].
  all: apply (bool_decide_eq_true_1 _); unfold cached; destruct bbm, nd; vm_compute; reflexivity.
Qed.

(** T1 executes its STR. Either byte store can then be promised by T0.
    After promising the low byte, a full T0 enumeration has one final
    state but offers no new promise. Running LDR and STRB directly still
    allows a new high-byte store and a pending low-byte promise. *)
Definition step (tid : fin 2) := PState.run_tid isem prom tid.
Definition inspect :=
  init ← PState.from_archState prom initial;
  mret (map (λ '(s, _),
    let before := candidates bbm nd s 0%fin 2 in
    after ← PState.promise prom lo s;
    let enum := fresh bbm isem term 2 after 0%fin in
    let stores := (step 0%fin;; step 0%fin) after in
    let see_both := filter (λ '(t, _), PState.events t = [hi; lo; selector]) (Exec.results stores) in
    mret (bool_decide (lo ∈ before), bool_decide (hi ∈ before),
      CPState.out_of_fuel prom enum, length (CPState.promises prom enum),
      length (CPState.final_states prom enum), CPState.errors prom enum,
      map (λ '(t, _), (PState.nopromises prom t, (Exec.errors (step 1%fin t)).*2)) see_both))
    (Exec.results (step 1%fin init))).

Lemma unfulfilled_trace :
  inspect = Ok [Ok (true, true, false, 0, 1, [], [(false, [failure])])].
Proof. unfold inspect, step. destruct bbm, nd; vm_compute; reflexivity. Qed.
End Runs.
