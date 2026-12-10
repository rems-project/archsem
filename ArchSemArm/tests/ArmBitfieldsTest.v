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

(** Tests of the bitfield definitions generated from bitfields/Arm.toml *)

From ASCommon Require Import Options.
From ASCommon Require Import Common CResult.
From ArchSemArm Require Import ArmBitfields.

Open Scope stdpp.
Open Scope string.

(** The [Typeclasses Transparent] hint is exported: instances on [bv 64] are
    found for [bv SCTLR.length] *)
Goal ∀ x y : bv SCTLR.length, Decision (x = y).
Proof. apply _. Qed.

Goal bv_unsigned SCTLR.default = 0x30d00b80%Z.
Proof. reflexivity. Qed.

(** * validate *)

Goal SCTLR.validate SCTLR.default = Ok ().
Proof. vm_compute. reflexivity. Qed.

(** M and UMA are not hardcoded *)
Goal SCTLR.validate (Z_to_bv 64 0x30d00981) = Ok ().
Proof. vm_compute. reflexivity. Qed.

(** SP alignment checks are not supported *)
Goal SCTLR.validate (Z_to_bv 64 0x30d00b88)
  = Error "expected field SA to have value 0b0 but got 0b1".
Proof. vm_compute. reflexivity. Qed.

Goal SCTLR.validate (Z_to_bv 64 0x30d00b82)
  = Error "expected field A to have value 0b0 but got 0b1".
Proof. vm_compute. reflexivity. Qed.

(** Reports the first mismatch *)
Goal SCTLR.validate (Z_to_bv 64 0x0)
  = Error "expected field ITD to have value 0b1 but got 0b0".
Proof. vm_compute. reflexivity. Qed.

(** Unnamed fields are checked bit by bit *)
Goal SCTLR.validate (bv_or SCTLR.default (Z_to_bv 64 (Z.shiftl 1 17)))
  = Error "bit 17 expected to be 0 but got 1".
Proof. vm_compute. reflexivity. Qed.

Goal SCTLR.validate (bv_or SCTLR.default (Z_to_bv 64 (Z.shiftl 1 52)))
  = Error "bit 52 expected to be 0 but got 1".
Proof. vm_compute. reflexivity. Qed.

(** Multi-bit fields are printed with their width *)
Goal SCTLR.validate (bv_or SCTLR.default (Z_to_bv 64 (Z.shiftl 2 40)))
  = Error "expected field TCF to have value 0b00 but got 0b10".
Proof. vm_compute. reflexivity. Qed.

(** * validate_change *)

(** UMA is dynamic *)
Goal SCTLR.validate_change SCTLR.default (Z_to_bv 64 0x30d00980) = Ok ().
Proof. vm_compute. reflexivity. Qed.

Goal SCTLR.validate_change SCTLR.default (Z_to_bv 64 0x30d00b81)
  = Error "field M changed from 0b0 to 0b1 but is not dynamic".
Proof. vm_compute. reflexivity. Qed.

Goal SCTLR.validate_change SCTLR.default
       (bv_or SCTLR.default (Z_to_bv 64 (Z.shiftl 1 17)))
  = Error "bit 17 changed from 0 to 1 but is not dynamic".
Proof. vm_compute. reflexivity. Qed.

(** * Getters *)

Goal bv_unsigned (SCTLR.getM (Z_to_bv 64 0x30d00b81)) = 1%Z.
Proof. reflexivity. Qed.

Goal SCTLR.getMb (Z_to_bv 64 0x30d00b81) = true.
Proof. reflexivity. Qed.

Goal SCTLR.getUMAb SCTLR.default = true.
Proof. reflexivity. Qed.
