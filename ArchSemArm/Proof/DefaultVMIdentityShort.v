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
  DefaultVMRes DefaultVMResFinals DefaultVMIdentity.
#[local] Open Scope stdpp.
#[local] Open Scope nat_scope.

(** These finite checks cover every smaller budget, including branches
    where exhaustion and a model error may coexist. *)
Lemma direct_short b nd l d :
  d < 7 → "Out of fuel" ∈ diagnostics (D b nd (initial_for l) d).
Proof.
  intro Hd.
  assert (H : forallb (λ f,
      bool_decide ("Out of fuel" ∈ diagnostics (D b nd (initial_for l) f)))
      (seq 0 7) = true).
  { unfold D. destruct b, l; vm_compute; reflexivity. }
  apply List.forallb_forall with (x := d) in H.
  - by apply bool_decide_eq_true in H.
  - apply List.in_seq. lia.
Qed.

Lemma pf_short b nd l p :
  p < 4 → ∃ msg, exhausted msg ∧ msg ∈ diagnostics (P b nd (initial_for l) p).
Proof.
  intros Hp. destruct p as [|[|[|[|p]]]]; [..|lia].
  1-3: exists "Out of fuel"; split; [by left|].
  4: exists "Promise first: out of fuel in enumeration"; split; [by right; right|].
  all: apply (bool_decide_eq_true_1 _); unfold P; destruct b, l; vm_compute; reflexivity.
Qed.
