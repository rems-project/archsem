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
  DefaultVMRes DefaultVMResFinals.
#[local] Open Scope stdpp.

Import VMPromising.
#[local] Open Scope bv.
#[local] Typeclasses Transparent VMPromising Promising.mEvent Promising.tState
  Promising.iis Memory.t.

(** Keep both programs, T1 and its translation tables from DefaultVMChoice.
    T0 gets a private level-0 table at 0x6000. Its 0x7003 descriptor
    leads to a level-1 block at 0x7000 covering all its accesses. *)
Definition writer : registerMap :=
  chooser |> reg_insert SCTLR_EL1 1 |> reg_insert TCR_EL1 0 |> reg_insert TTBR0_EL1 0x6000
    |> reg_insert ID_AA64MMFR1_EL1 0.
Definition tables : memoryMap :=
  imem |> mem_insert 0x6000 8 0x7003 |> mem_insert 0x7000 8 0x401.
Definition input (m : memoryMap) : archState 2 :=
  {| archState.regs := [# writer; reader]; archState.memory := m;
     archState.address_space := PAS_NonSecure |}.
Definition both := input tables.
Definition mapped := input (tables |> mem_insert 0x202000 8 0x401).
Definition invalid := input (tables |> mem_insert 0x202000 8 0).

(** The new T1 table is reached when T0's two byte stores combine.
    A missing descriptor and eight present zero bytes are distinct. *)
Inductive layout := Missing | Mapped | Invalid.
Definition initial_for l :=
  match l with Missing => both | Mapped => mapped | Invalid => invalid end.

Definition direct_errors l :=
  match l with
  | Missing => [failure]
  | Mapped => []
  | Invalid => ["Register ESR_EL1 unmapped; cannot write"]
  end.

Section Runs.
Context (b nd : bool).
Local Notation isem := (sail_tiny_arm_sem nd).
Local Notation prom := (VMPromising b).
Definition D m f := VMPromising_exe b isem f 2%nat term m.
Definition P m f := VMPromising_pf b isem f 2%nat term m.
Definition C m f := recomputed prom isem f 2%nat term m.
Definition U m f := uncached prom isem f 2%nat term m.
End Runs.
#[local] Open Scope nat_scope.

(** Compare against the completed cached search at fuel four. [digest]
    counts finals with duplicates and records distinct diagnostics.
    [states] removes duplicates before comparing both inclusions. *)
Section Results.
Context (b nd : bool) (l : layout).
Local Notation ms := (initial_for l).
Definition summary (rs : listset (archModel.res ∅ 2 term)) :=
  let fs := states rs in
  (digest rs, length fs, compare_states fs (states (P b nd ms 4))).
End Results.
