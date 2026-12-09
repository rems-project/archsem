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

From ASCommon Require Import Options.
From ASCommon Require Import GRel Exec FMon StateT HVec Common.

Require Import ArmInst.

Require UMPromising.
Import (hints) UMPromising.

#[local] Open Scope list.
#[local] Open Scope nat.
#[local] Open Scope stdpp.

(** The goal of this module is to define a Virtual-memory promising model with
    mixed-size support on top of the ArchSem interface.

    This model supports EL0, EL1, and EL2 with single-stage translation in the
    EL1&0, EL2, and EL2&0 (VHE) regimes as well as Stage-2-only and two-stage
    (Stage 1 + Stage 2) translation in the EL1&0 regime. Translation
    configuration is hard-coded to be VMSA-64 with 4KB granule and 48 bits in
    and out. The model is parametric on the ETS level.


    In addition we assume:
    - FEAT_nTLBPA hold.
    - FEAT_BBM: BBM level is 0
*)


(** * Page numbers *)

(** This model hard-codes a 48 bits to 48 bits translation so page numbers are
    the same for physical addresses as for virtual addresses *)
Definition pn := bv 36.
#[export] Typeclasses Transparent pn.

(** Page number of a virtual address *)
Definition va_to_vpn (va : bv 64) : pn := bv_extract 12 36 va.

(** Page-aligned virtual address of a page number. Since a page number does not
    carry the VA range information, it is provided by [upper] *)
Definition vpn_to_va (upper : bool) (vpn : pn) : bv 64 :=
  let varange_bits : bv 16 := if upper then (-1)%bv else 0%bv in
  bv_concat 64 varange_bits (bv_concat 48 vpn (bv_0 12)).

(** Page number of a physical address *)
Definition pa_to_pn (pa : address) : pn := bv_extract 12 36 pa.

(** Page-aligned physical address of a page number. The upper physical address
    bits are always zero in this model *)
Definition pn_to_pa (p : pn) : address :=
  bv_concat 56 (bv_0 8) (bv_concat 48 p (bv_0 12)).


(** * Memory *)

Module TLBI.
  Inductive Stage :=
  | S1
  | S12.

  #[global] Instance Stage_dec : EqDecision Stage.
  Proof. solve_decision. Defined.

  Inductive t :=
  | All (regime : Regime) (tid : nat)
  | Vmall (stg : Stage) (tid : nat) (vmid : bv 16)
  | Asid (regime : Regime) (tid : nat) (vmid : bv 16) (asid : bv 16)
  | Va (regime : Regime) (tid : nat) (vmid : bv 16) (asid : bv 16) (upper : bool) (vpn : pn) (last : bool)
  | Vaa (regime : Regime) (tid : nat) (vmid : bv 16) (upper : bool) (vpn : pn) (last : bool)
  | Ipa (tid : nat) (vmid : bv 16) (ipn : pn) (last : bool).

  #[global] Instance dec : EqDecision t.
  solve_decision.
  Defined.

  Definition regime (tlbi : t) : Regime :=
    match tlbi with
    | All r _ => r
    | Vmall _ _ _ => Regime_EL10
    | Asid r _ _ _ => r
    | Va r _ _ _ _ _ _ => r
    | Vaa r _ _ _ _ _ => r
    | Ipa _ _ _ _ => Regime_EL10
    end.

  Definition tid (tlbi : t) : nat :=
    match tlbi with
    | All _ tid => tid
    | Vmall _ tid _ => tid
    | Asid _ tid _ _ => tid
    | Va _ tid _ _ _ _ _ => tid
    | Vaa _ tid _ _ _ _ => tid
    | Ipa tid _ _ _ => tid
    end.

  Definition asid_opt (tlbi : t) : option (bv 16) :=
    match tlbi with
    | All _ _ => None
    | Vmall _ _ _ => None
    | Asid _ _ _ asid => Some asid
    | Va _ _ _ asid _ _ _ => Some asid
    | Vaa _ _ _ _ _ _ => None
    | Ipa _ _ _ _ => None
    end.

  Definition asid (tlbi : t) : bv 16 :=
    default (Z_to_bv 16 0) (asid_opt tlbi).

  Definition vpn_opt (tlbi : t) : option pn :=
    match tlbi with
    | All _ _ => None
    | Vmall _ _ _ => None
    | Asid _ _ _ _ => None
    | Va _ _ _ _ _ vpn _ => Some vpn
    | Vaa _ _ _ _ vpn _ => Some vpn
    | Ipa _ _ _ _ => None
    end.

  Definition vpn (tlbi : t) : pn := default 0%bv (vpn_opt tlbi).

  Definition last_opt (tlbi : t) : option bool :=
    match tlbi with
    | All _ _ => None
    | Vmall _ _ _ => None
    | Asid _ _ _ _ => None
    | Va _ _ _ _ _ _ last => Some last
    | Vaa _ _ _ _ _ last => Some last
    | Ipa _ _ _ last => Some last
    end.

  Definition last (tlbi : t) : bool :=
    default false (last_opt tlbi).

  Definition upper_opt (tlbi : t) : option bool :=
    match tlbi with
    | All _ _ => None
    | Vmall _ _ _ => None
    | Asid _ _ _ _ => None
    | Va _ _ _ _ upper _ _ => Some upper
    | Vaa _ _ _ upper _ _ => Some upper
    | Ipa _ _ _ _ => None
    end.
End TLBI.

(** Events in the VMPromising history can be either memory writes or TLBI
    effects. The [recipient] is the thread whose TLB is affected by that TLBI
    operation. The [epoch] of a TLBI is the [TState.dsb_epoch] of its emitter
    when it was issued, it is only used to filter redundant promise orders *)
Module Ev.
  Inductive t :=
  | Msg (msg : Msg.t)
  | Tlbi (tlbi : TLBI.t) (recipient : nat) (epoch : nat).

  #[export] Instance dec : EqDecision t.
  Proof. solve_decision. Defined.

  Definition tid (ev : t) :=
    match ev with
    | Msg msg => Msg.tid msg
    | Tlbi tlbi _ _ => TLBI.tid tlbi
    end.

  Definition get_msg (ev : t) : option Msg.t :=
    match ev with
    | Msg msg => Some msg
    | _ => None
    end.

  Definition get_tlbi (ev : t) : option TLBI.t :=
    match ev with
    | Tlbi tlbi _ _ => Some tlbi
    | _ => None
    end.

  Definition get_tlbi_recipient (ev : t) : option nat :=
    match ev with
    | Tlbi _ recipient _ => Some recipient
    | _ => None
    end.

  (** Whether adding this event to memory can affect thread [tid']: a write can
      affect all threads, but a TLBI only affects its emitter and recipient *)
  Definition affects (ev : t) (tid' : nat) : bool :=
    match ev with
    | Msg _ => true
    | Tlbi tlbi recipient _ =>
        bool_decide (tid' = TLBI.tid tlbi ∨ tid' = recipient)
    end.

  (** Whether [ev2] right after [ev1] in memory is a redundant order: the two
      events can be swapped without changing the set of behaviours, and the
      swapped order is the one that is explored.

      Writes are never swapped. Two TLBIs can be swapped if they have different
      recipients and either their affected threads (emitter and recipient) are
      disjoint, or they have the same emitter and the same epoch (no DSB between
      them). Swappable TLBIs are explored by increasing recipient *)
  Definition out_of_order (ev1 ev2 : t) : bool :=
    match ev1, ev2 with
    | Tlbi tlbi1 r1 k1, Tlbi tlbi2 r2 k2 =>
        let e1 := TLBI.tid tlbi1 in
        let e2 := TLBI.tid tlbi2 in
        bool_decide (r2 < r1 ∧
          (e1 ≠ e2 ∧ e1 ≠ r2 ∧ r1 ≠ e2 ∨ e1 = e2 ∧ k1 = k2))
    | _, _ => false
    end.

  (** Checks whether an write event overlaps an address range *)
  Definition overlap (a : address) (sz : N) (ev : t) : Prop :=
    match ev with
    | Msg msg => Msg.overlap a sz msg
    | _ => False
    end.
  #[export] Instance Decision_overlap (a : address) (sz : N) (ev : t) :
      Decision (overlap a sz ev).
  Proof. unfold_decide. Defined.
End Ev.
Export (hints) Ev.

Coercion Ev.Msg : Msg.t >-> Ev.t.

(** A view is just a natural, reused from UM *)
Definition view := UMPromising.view.
#[export] Typeclasses Transparent view.
Bind Scope nat_scope with view.
Global Hint Transparent view : core.
Global Hint Unfold view : core.

Module Memory.
  Import PromMemory.
  Export (hints) PromMemory.

  (** The promising memory: a list of events *)
  Definition t : Type := t Ev.t.
  #[export] Typeclasses Transparent t.


  Definition cut_after : nat → t → t := cut_after.
  Definition cut_before : nat → t → t := cut_before.
  Definition promise : Ev.t → Exec.t t string nat := promise.
  Definition fulfill : Ev.t → list nat → t → option nat := fulfill.
  Definition read_from : address → N → memoryMap → t → _ := read_from Ev.get_msg.
  Definition read_all : address → N → memoryMap → t → _ := read_all Ev.get_msg.
  Definition read_all_btw : address → N → memoryMap → t → _ :=
    read_all_btw Ev.get_msg.
  Definition read_initial : address → N → memoryMap → t → _ :=
    read_initial Ev.get_msg.
  Definition read_byte : address → memoryMap → t → _ :=
    read_byte Ev.get_msg.
  Definition read_word : address → memoryMap → t → _ :=
    read_word Ev.get_msg.
  Definition to_memMap : memoryMap → t → memoryMap := to_memMap Ev.get_msg.
  Definition exclusive : nat → address → N → nat → nat → t → Prop :=
    exclusive Ev.get_msg.
  #[export] Typeclasses Transparent exclusive.

  (** Read all possible PTE between [tmin] and [tmax] included *)
  Definition read_all_pte (addr : address) (init : memoryMap) (mem : t)
      (tmin tmax : nat) : result string (list (bv 64 * nat)) :=
    read_all_btw addr 8 init mem tmin tmax |$> map (λ bytes,
      (bv_of_bytes 64 bytes.*1, max_list_with snd bytes)).

End Memory.
Import (hints) Memory.


Definition EL := (fin 4).
#[export] Typeclasses Transparent EL.
Bind Scope fin_scope with EL.
Definition ELp := (fin 3).
#[export] Typeclasses Transparent ELp.
Bind Scope fin_scope with ELp.

Definition ELp_to_EL : ELp → EL := FS.


(** * Register classification

    Here we classify register based on which category they belong to. Register
    that are not listed here (other than the PC) are unsupported and cannot be
    written to (But can be read if unmodified) *)

(** Strict registers are those have non-relaxed behaviour: every read must read
    the previous write e.g GP register, stack pointers, ... *)
Definition strict_regs : gset reg :=
  list_to_set [
       R0;
       R1;
       R2;
       R3;
       R4;
       R5;
       R6;
       R7;
       R8;
       R9;
       R10;
       R11;
       R12;
       R13;
       R14;
       R15;
       R16;
       R17;
       R18;
       R19;
       R20;
       R21;
       R22;
       R23;
       R24;
       R25;
       R26;
       R27;
       R28;
       R29;
       R30;
       NZCV;
       CurrentEL;
       SPSel;
       DAIF;
       SP_EL0;
       SP_EL1;
       SP_EL2;
       SP_EL3;
       ELR_EL1;
       ELR_EL2;
       ELR_EL3;
      (* These registers are system registers, but they are considered
         strict in the model. *)
       ESR_EL1;
       ESR_EL2;
       ESR_EL3;
       FAR_EL1;
       FAR_EL2;
       FAR_EL3;
       HPFAR_EL2;
       PAR_EL1;
       SPSR_EL1;
       SPSR_EL2;
       SPSR_EL3]@{reg}.

(** Relaxed registers are not guaranteed to read the latest value. *)
Definition relaxed_regs : gset reg :=
  list_to_set [
       TTBR0_EL1;
       TTBR0_EL2;
       TTBR0_EL3;
       TTBR1_EL1;
       TTBR1_EL2;
       TCR_EL2;
       SCTLR_EL2;
       HCR_EL2;
       VBAR_EL1;
       VBAR_EL2;
       VBAR_EL3;
       VTTBR_EL2]@{reg}.

(** TTBR registers used for BBM violation checking.
    When checking BBM, we iterate over all TTBRs to find matching page tables. *)
Definition ttbrs : gset reg :=
  list_to_set [
    TTBR0_EL1;
    TTBR0_EL2;
    TTBR0_EL3;
    TTBR1_EL1;
    TTBR1_EL2;
    VTTBR_EL2]@{reg}.


(** Determine if input register is an unknown register from the architecture *)
Definition is_reg_unknown (r : reg) : Prop :=
  ¬(r ∈ relaxed_regs ∨ r ∈ strict_regs ∨ r = pc_reg).
Instance Decision_is_reg_unknown (r : reg) : Decision (is_reg_unknown r).
Proof. unfold_decide. Defined.

Equations regval_to_val (r : reg) (v : reg_type r) : option (bv 64) :=
  | R_bitvector_64 _, v => Some v
  | _, _ => None.

Equations val_to_regval (r : reg) (v : bv 64) : option (reg_type r) :=
  | R_bitvector_64 _, v => Some v
  | _, v => None.


(** * Address and PTE helpers *)
(** All type and infastructure to manipulate VAs, PAs and PTEs *)

(** ** Levels *)

(** Since were are doing 4KB-granule 48bit in translation we are going from level 0 to 3 *)
Definition Level := fin 4.
#[export] Typeclasses Transparent Level.

Definition root_lvl : Level := 0%fin.
Definition leaf_lvl : Level := 3%fin.

Definition child_lvl (lvl : Level) : option Level :=
  match lvl in fin n return option Level with
  | 0 => Some 1
  | 1 => Some 2
  | 2 => Some 3
  | _ => None
  end%fin.

Lemma child_lvl_add_one (lvl clvl : Level)
    (CHILD : child_lvl lvl = Some clvl) :
  lvl + 1 = clvl.
Proof.
  unfold child_lvl in CHILD.
  repeat case_split; cdestruct clvl |- ***.
Qed.

Definition parent_lvl (lvl : Level) : option Level :=
  match lvl in fin n return option Level with
  | 1 => Some 0
  | 2 => Some 1
  | 3 => Some 2
  | _ => None
  end%fin.

Lemma parent_lvl_sub_one (lvl plvl : Level)
    (PARENT : parent_lvl lvl = Some plvl) :
  plvl + 1 = lvl.
Proof.
  unfold parent_lvl in PARENT.
  repeat case_split; cdestruct plvl |- ***.
Qed.

(** ** Prefix helpers *)

(** [level_length] is the translation-relevant part of an address for a given
    level, [offset_bits] is the remaining offset bits. More precisely:
    - Level 0: prefix size is 9, offset size is 39 which means a block is 512GB
    - Level 1: prefixsize is 18, offset_bits is 30 which means a block is 1GB
    - Level 2: level_size is 27, offset_bits is 21 which means a block is 2MB
    - Level 3: level_size is 26, offset_bits is 12 which means a page is 4KB *)
Definition prefix_bits (lvl : Level) : N := 9 * (lvl + 1).
Definition offset_bits (lvl : Level) : N := 48 - prefix_bits lvl.

Lemma prefix_bits_36 lvl : (prefix_bits lvl ≤ 36)%N.
Proof. unfold prefix_bits. use (fin_to_N_lt lvl). lia. Qed.

Definition prefix (lvl : Level) := bv (prefix_bits lvl).
#[export] Typeclasses Transparent prefix.
Definition offset (lvl : Level) := bv (offset_bits lvl).
#[export] Typeclasses Transparent offset.

Definition prefix_offset {lvl : Level} (pre : prefix lvl) (off : offset lvl) : bv 48 :=
  bv_concat 48 pre off.
Definition zero_offset (lvl : Level) : offset lvl := bv_0 (offset_bits lvl).

(** ** VA helpers *)

Definition prefix_to_va (lvl : Level) (upper : bool) (p : prefix lvl) : bv 64 :=
  let varange_bits : bv 16 := if upper then (-1)%bv else 0%bv in
  bv_concat 64 varange_bits (prefix_offset p (zero_offset lvl)).

Definition is_upper_va (va : bv 64) : option bool :=
  let top_bits := bv_extract 48 16 va in
  if top_bits =? (-1)%bv then Some true
  else if top_bits =? 0%bv then Some false
  else None.

Definition va_prefix (lvl : Level) (va : bv 64)  : prefix lvl :=
  bv_extract (offset_bits lvl) (prefix_bits lvl) va.

Definition vpn_prefix (lvl : Level) (vpn : pn) : prefix lvl :=
  bv_extract (36 - prefix_bits lvl) (prefix_bits lvl) vpn.

(* Definition match_prefix_at (lvl : Level) (te_va : prefix lvl) (vpn : pn) : Prop := *)
(*   te_va = vpn_level_prefix vpn lvl. *)
(* Instance Decision_match_prefix_at (lvl : Level) (te_va : prefix lvl) (vpn : pn) : *)
(*   Decision (match_prefix_at lvl te_va vpn). *)
(* Proof. unfold_decide. Defined. *)

(** *** VA indexes *)

(** Get the index at a given level for a VA *)
Definition va_level_index (lvl : Level) (va : bv 64) : bv 9 :=
  bv_extract 0 9 (va_prefix lvl va).

(** Get the index at a given level for a VPN (Virtual page number) *)
Definition vpn_level_index (lvl : Level) (vpn : pn) : bv 9 :=
  bv_extract 0 9 (vpn_prefix lvl vpn).

(** ** PA helpers *)

Definition pa_unused_bits : N := addr_size - 48.

(** Get the physical address of an entry in a given table *)
Definition index_table (table : pn) (index : bv 9) : address :=
  bv_concat 56 (bv_0 pa_unused_bits)
    (bv_concat 48 table (bv_concat 12 index (bv_0 3))).

Definition pa_prefix (pa : address) (lvl : Level) : prefix lvl :=
  bv_extract (offset_bits lvl) (prefix_bits lvl) pa.

Definition pa_offset (lvl : Level) (pa : address) : offset lvl :=
  bv_extract 0 (offset_bits lvl) pa.

Definition pa_prefix_offset (lvl : Level) (p : prefix lvl) (off : offset lvl) :
    address :=
  bv_concat 56 (bv_0 pa_unused_bits) (prefix_offset p off).

Definition prefix_to_pa (lvl : Level) (p : prefix lvl) : address :=
  pa_prefix_offset lvl p (zero_offset lvl).

(** ** PTE helpers *)

Definition is_valid (e : bv 64) : Prop :=
  (bv_extract 0 1 e) = 1%bv.
Instance Decision_is_valid (e : bv 64) : Decision (is_valid e).
Proof. unfold_decide. Defined.

(** A PTE is a table descriptor if:
    - It is not at the leaf level (level 3), AND
    - Its bits [0:2] = 11 (table descriptor encoding)
    At leaf level, bits [0:2]=11 indicates a page entry, not a table. *)
Definition is_table (lvl : Level) (e : bv 64) : Prop :=
  lvl ≠ leaf_lvl ∧ (bv_extract 0 2 e) = 3%bv.
Instance Decision_is_table (lvl : Level) (e : bv 64) : Decision (is_table lvl e).
Proof. unfold_decide. Defined.

Definition is_block (e : bv 64) : Prop :=
  (bv_extract 0 2 e) = 1%bv.
Instance Decision_is_block (e : bv 64) : Decision (is_block e).
Proof. unfold_decide. Defined.

Definition is_final (lvl : Level) (e : bv 64) : Prop :=
  if lvl is 3%fin then (bv_extract 0 2 e) = 3%bv
  else lvl ≠ root_lvl ∧ is_block e.
Instance Decision_is_final (lvl : Level) (e : bv 64) : Decision (is_final lvl e).
Proof. unfold_decide. Defined.

Definition has_access_flag (e : bv 64) : Prop :=
  (bv_extract 10 1 e) = 1%bv.
Instance Decision_has_access_flag (e : bv 64) : Decision (has_access_flag e).
Proof. unfold_decide. Defined.

(** Final descriptors require the access flag to produce translations. *)
Definition is_accessible_final (lvl : Level) (e : bv 64) : Prop :=
  is_final lvl e ∧ has_access_flag e.
Instance Decision_is_accessible_final (lvl : Level) (e : bv 64) :
    Decision (is_accessible_final lvl e).
Proof. unfold_decide. Defined.

(** TLB-fillable descriptors are tables or accessible final descriptors. *)
Definition is_tlb_fillable (lvl : Level) (e : bv 64) : Prop :=
  is_table lvl e ∨ is_accessible_final lvl e.
Instance Decision_is_tlb_fillable (lvl : Level) (e : bv 64) :
    Decision (is_tlb_fillable lvl e).
Proof. unfold_decide. Defined.

Definition is_global (lvl : Level) (e : bv 64) : Prop :=
  is_final lvl e ∧ (bv_extract 11 1 e) = 0%bv.
Instance Decision_is_global (lvl : Level) (e : bv 64) : Decision (is_global lvl e).
Proof. unfold_decide. Defined.

(** Extract AttrIndx field (bits 4:2) from a block/page descriptor.
    This indexes into MAIR_ELx to determine memory type and cacheability. *)
Definition attr_idx (e : bv 64) : bv 3 := bv_extract 2 3 e.

(** Extract Shareability field (bits 9:8) from a block/page descriptor.
    00 = Non-shareable, 10 = Outer Shareable, 11 = Inner Shareable *)
Definition shareability (e : bv 64) : bv 2 := bv_extract 8 2 e.

(** Extract non-Global bit (bit 11) from a block/page descriptor.
    nG=0 means global (all ASIDs), nG=1 means non-global (ASID-specific). *)
Definition is_non_global (e : bv 64) : bool := (bv_extract 11 1 e) =? 1%bv.

(** Extract Contiguous bit (bit 52) from a block/page descriptor.
    When set, indicates this entry is part of a contiguous set of entries
    that could be cached as a single TLB entry. *)
Definition is_contiguous (e : bv 64) : bool := (bv_extract 52 1 e) =? 1%bv.

(** Check if a PTE allows write access.
    For table descriptors: check APTable[1] (bit 62) = 0
    For block/page entries: check AP[1] (bit 7) = 0
    AP[1]=0 means EL1 read/write, AP[1]=1 means EL1 read-only. *)
Definition allow_write (lvl : Level) (e : bv 64) : Prop :=
  let ap := if decide (is_table lvl e) then (bv_extract 61 2 e)
            else (bv_extract 6 2 e) in
  (bv_extract 1 1 ap) = 0%bv.
Instance Decision_allow_write (lvl : Level) (e : bv 64) : Decision (allow_write lvl e).
Proof. unfold_decide. Defined.

(** Gives the output prefix of a pte *)
Definition output_prefix (lvl : Level) (pte : bv 64) : prefix lvl :=
  va_prefix lvl pte.

(** If the pte is a table entry (check with is_table), then give the page number
    of the next table *)
Definition next_table (pte : bv 64) : pn := bv_extract 12 36 pte.

(** Stage-2 leaf permission helpers: S2AP[0] (bit 6) = read, S2AP[1] (bit 7) = write. *)
Definition s2_allow_read (e : bv 64) : Prop :=
  (bv_extract 6 1 e) = 1%bv.
Instance Decision_s2_allow_read (e : bv 64) : Decision (s2_allow_read e).
Proof. unfold_decide. Defined.

Definition s2_allow_write (e : bv 64) : Prop :=
  (bv_extract 7 1 e) = 1%bv.
Instance Decision_s2_allow_write (e : bv 64) : Decision (s2_allow_write e).
Proof. unfold_decide. Defined.

(** Stage-2 MemAttr field (bits 5:2) from a block/page descriptor. *)
Definition s2_mem_attr (e : bv 64) : bv 4 := bv_extract 2 4 e.

(** Stage-1 descriptor permission check matching sail-tiny-arm's [check_permission]
    for [Regime_EL10]. *)
Definition s1_pte_permits (lvl : Level) (e : bv 64) (accdesc : AccessDescriptor) : bool :=
  let at_el0 := accdesc.(AccessDescriptor_el) =? (0%bv : bv 2) in
  let tbl := bool_decide (is_table lvl e) in
  if accdesc.(AccessDescriptor_acctype) =? AccessType_IFETCH then
    let bit := (if tbl then (if at_el0 then 60 else 59) else (if at_el0 then 54 else 53))%N in
    bv_extract bit 1 e =? 0%bv
  else
    let ok_w := negb accdesc.(AccessDescriptor_write) ||
                (bv_extract (if tbl then 62 else 7)%N 1 e =? 0%bv) in
    let ok_u := negb at_el0 ||
                (bv_extract (if tbl then 61 else 6)%N 1 e =? (if tbl then 0%bv else 1%bv)) in
    ok_w && ok_u.

(** Compute the 48-bit output address (zero-extended to 56 bits) of a leaf
    descriptor at [lvl] for a 48-bit input address [ia]. *)
Definition leaf_output_addr (lvl : Level) (pte : bv 64) (ia : bv 48) : address :=
  pa_prefix_offset lvl (output_prefix lvl pte) (bv_extract 0 (offset_bits lvl) ia).

(** Compute the 36-bit output page number of a leaf descriptor for an input page
    number [ipn]. *)
Definition leaf_output_pn (lvl : Level) (pte : bv 64) (ipn : pn) : pn :=
  pa_to_pn (leaf_output_addr lvl pte (bv_concat 48 ipn (bv_0 12))).

(** Check whether a Stage-2 IPA prefix at [s2_lvl] matches at least one output
    IPA page produced by a Stage-1 leaf descriptor [s1_pte] at [s1_lvl]. *)
Definition s2_prefix_matches_s1_leaf (s1_lvl : Level) (s1_pte : bv 64)
    (s2_lvl : Level) (s2_pre : prefix s2_lvl) : bool :=
  let s1_pre := output_prefix s1_lvl s1_pte in
  let p1 := prefix_bits s1_lvl in
  let p2 := prefix_bits s2_lvl in
  if decide (p2 ≤ p1)%N then
    bv_extract (p1 - p2) p2 s1_pre =? s2_pre
  else
    bv_extract (p2 - p1) p1 s2_pre =? s1_pre.

(** For a Stage-1 leaf at [s1_lvl] and a Stage-2 child level [clvl], return the
    unique level-[clvl] index fixed by the Stage-1 output address if
    [clvl ≤ s1_lvl], or [None] when Stage-2 is finer than the Stage-1 block. *)
Definition s1_leaf_child_s2_idx (s1_lvl : Level) (s1_pte : bv 64)
    (clvl : Level) : option (bv 9) :=
  if decide (clvl ≤ s1_lvl) then
    Some (bv_extract (prefix_bits s1_lvl - prefix_bits clvl) 9 (output_prefix s1_lvl s1_pte))
  else None.


(** ** Translation register root helpers *)

(** For the supported A1=0 configuration, TTBR0_EL1/TTBR0_EL2 provides the ASID
    tag even when TTBR1_EL1/TTBR1_EL2 provides the page-table root. *)
Definition asid_ttbr_of_root_ttbr (reg_ttbr : reg) : reg :=
  if decide (reg_ttbr = TTBR1_EL1) then TTBR0_EL1
  else if decide (reg_ttbr = TTBR1_EL2) then TTBR0_EL2
  else reg_ttbr.

(** Get the active root TTBR in a supported Stage-1 regime *)
Definition root_ttbr (regime : Regime) (upper : bool) : result string reg :=
  match regime with
  | Regime_EL10 =>
      if upper then mret (TTBR1_EL1 : reg) else mret (TTBR0_EL1 : reg)
  | Regime_EL20 =>
      if upper then mret (TTBR1_EL2 : reg) else mret (TTBR0_EL2 : reg)
  | Regime_EL2 =>
      if upper then mthrow "Upper VA range not supported in Regime_EL2"
      else mret (TTBR0_EL2 : reg)
  | _ => mthrow "The model only supports Regime_EL10, Regime_EL2, and Regime_EL20"
  end.

(** Give the page number of the root level 0 table from the TTBR value *)
Definition ttbr_root_table (val_ttbr : bv 64) : pn := bv_extract 12 36 val_ttbr.


(** * TLB *)

(** This module implements the TLB definitions that support the model *)
Module TLB.
  (** ** TLB types definitions *)
  (** *** Contexts *)
  Module NDCtxt.
    (** A TLB context consists of a level and this. Given that types of both
        contexts and entries depend on the lvl, We split off non-level context
        information into an independent record. The actual context is a
        dependent pair of a level and context *)
    Record t (lvl : Level) :=
      make {
          upper : bool;
          va : prefix lvl;
          asid : option (bv 16);
        }.
    Arguments make {_} _ _ _.
    Arguments upper {_}.
    Arguments va {_}.
    Arguments asid {_}.

    #[global] Instance eq_dec lvl : EqDecision (t lvl).
    Proof. solve_decision. Defined.

    #[global] Instance eqdep_dec : EqDepDecision t.
    Proof. intros ? ? ? [] []. decide_jmeq. Defined.

    #[export] Instance count lvl : Countable (t lvl).
    Proof.
      eapply (inj_countable'
                (fun ndctxt =>
                   let upper : bv 1 := bool_to_bv 1 ndctxt.(upper) in
                   let va := bv_zero_extend 36 ndctxt.(va) in
                   let asid : bv 17 :=
                     if ndctxt.(asid) is Some asid
                     then bv_concat 17 asid (1%bv : bv 1)
                     else 0%bv
                   in bv_concat 54 (bv_concat 53 asid va) upper)
                (fun x =>
                   let upper : bool := bv_extract 0 1 x =? 1%bv in
                   let va := bv_extract 0 _ (bv_extract 1 36 x) in
                   let asid :=
                     if bv_extract 37 1 x =? 1%bv
                     then Some (bv_extract 38 16 x)
                     else None
                   in make upper va asid
                )).
      abstract (
        intros [upper va asid];
        use (prefix_bits_36 lvl);
        cdestruct |- *** #CDestrMatch #CDestrSplitGoal; bv_solve').
    Defined.
  End NDCtxt.
  Export (hints) NDCtxt.

  (** The full context with both the Level and the rest (upper, va, asid) *)
  Module Ctxt.
    Definition t := {lvl : Level & NDCtxt.t lvl}.
    Definition make (lvl : Level) (upper : bool) (va : prefix lvl)
        (asid : option (bv 16)) : t :=
      existT lvl (NDCtxt.make upper va asid).
    Definition lvl : t → Level := projT1.
    Definition nd (ctxt : t) : NDCtxt.t (lvl ctxt) := projT2 ctxt.
    Definition upper (ctxt : t) : bool := NDCtxt.upper (nd ctxt).
    Definition va (ctxt : t) : prefix (lvl ctxt) := NDCtxt.va (nd ctxt).
    Definition asid (ctxt : t) : option (bv 16) := NDCtxt.asid (nd ctxt).
  End Ctxt.
  #[export] Typeclasses Transparent Ctxt.t.

  (** *** Entries *)
  (** A TLB entry that records everything needed to replay the translation
      function of the ISA model. For now no system register affecting
      translation other than the TTBR is allowed to be modified during
      execution*)
  Module Entry.
    Record t {lvl : Level} :=
      make {
        val_ttbr : bv 64;
        ptes : vec (bv 64) (S lvl);
      }.
    Arguments t : clear implicits.

    #[global] Instance eq_dec lvl : EqDecision (t lvl).
    Proof. solve_decision. Defined.

    #[global] Instance eqdep_dec : EqDepDecision t.
    Proof. intros ? ? ? [] []. decide_jmeq. Defined.

    #[global] Instance count lvl : Countable (t lvl).
    Proof.
      eapply (inj_countable' (fun ent => (val_ttbr ent, ptes ent))
                        (fun x => make lvl x.1 x.2)).
      abstract sauto.
    Defined.

    Definition pte {lvl} (tlbe : t lvl) := Vector.last tlbe.(ptes).

    Definition is_table {lvl} (tlbe : t lvl) := is_table lvl (pte tlbe).
    #[export] Typeclasses Transparent is_table.

    Definition is_leaf {lvl} (tlbe : t lvl) := is_accessible_final lvl (pte tlbe).
    #[export] Typeclasses Transparent is_leaf.

    Definition next_table {lvl} (tlbe : t lvl) : pn := next_table (pte tlbe).

    Program Definition append {lvl clvl : Level}
        (tlbe : t lvl)
        (pte : bv 64)
        (CHILD : lvl + 1 = clvl) : @t clvl :=
      make _ tlbe.(val_ttbr) (ctrans _ (tlbe.(ptes) +++ [#pte])).
    Solve All Obligations with lia.

    Variant event :=
      | Load
      | Tlbi (tid : nat).

    (** The list of events that happened to an entry. This should be sorted in
        decreasing order, most recent event first. The invariant should be:
        - If a TLBI then a load happen at the same timestamp, that means the
          TLBI invalidated the entry but it was still reachable in memory so it
          was immediately reloaded.
        - It should not be possible to reach any other group of multiple
          events at the same timestamp.
        - It should not be possible to have multiple consecutive loads
        - You can have an abritrary number of consecutive TLBIs (at their
          respectives timestamp).
        - In the current setup, an entry might not have a load at all if it was
        rolled-back by a CSE
     *)
    Definition events := list (event * nat (* timestamp *)).
    #[export] Typeclasses Transparent events.
  End Entry.
  Export (hints) Entry.

  (** A full entry is a context and an entry together, which can be convenient
      for some manipulations *)
  Module FE.
    Definition t := { ctxt : Ctxt.t & Entry.t (Ctxt.lvl ctxt) }.
    #[export] Typeclasses Transparent t.
    Definition ctxt : t → Ctxt.t := projT1.
    #[export] Typeclasses Transparent ctxt.
    Definition lvl (fe : t) : Level := Ctxt.lvl (ctxt fe).
    #[export] Typeclasses Transparent lvl.
    Definition ndctxt (fe : t) : NDCtxt.t (lvl fe) := fe |> ctxt |> projT2.
    Definition upper (fe : t) : bool := Ctxt.upper (ctxt fe).
    Definition va (fe : t) : prefix (lvl fe) := Ctxt.va (ctxt fe).
    Definition vpn (fe : t) : prefix (lvl fe) := Ctxt.va (ctxt fe).
    Definition asid (fe : t) : option (bv 16) := Ctxt.asid (ctxt fe).
    Definition is_active_asid (asids : list (bv 16)) (fe : t) :=
      if asid fe is Some asid then asid ∈ asids else False.
    #[export] Instance is_active_asid_sec asids fe : Decision (is_active_asid asids fe).
    Proof. unfold_decide. Defined.
    Definition entry (fe : t) : Entry.t (lvl fe) := projT2 fe.
    Definition ttbr (fe : t) : bv 64 := Entry.val_ttbr (entry fe).
    Definition ptes (fe : t) : list (bv 64) := Entry.ptes (entry fe).
    Definition pte (fe : t) : bv 64 := Entry.pte (entry fe).
    Definition is_table (fe : t) : Prop := Entry.is_table (entry fe).
    #[export] Typeclasses Transparent is_table.
    Definition is_leaf (fe : t) : Prop := Entry.is_leaf (entry fe).
    #[export] Typeclasses Transparent is_leaf.

    (** Give the page the last PTE resides in. *)
    Definition cur_table (fe : t) : pn :=
      if parent_lvl (lvl fe) is Some plvl then
        (ptes fe) !!! (plvl : nat) |> next_table
      else ttbr fe |> ttbr_root_table.
    Definition next_table (fe : t) : pn := Entry.next_table (entry fe).

    Definition make_nd (lvl : Level) (nd: NDCtxt.t lvl) (entry : Entry.t lvl) : t :=
      existT (existT lvl nd) entry.

    (** Make a root level TLB entry for the given parameters *)
    Definition make0 (upper : bool) (idx : prefix 0%fin) (asid : bv 16)
        (val_ttbr : bv 64) (pte : bv 64) : t :=
      existT (Ctxt.make 0%fin upper idx (Some asid))
        (Entry.make 0%fin val_ttbr [#pte]).

    (** Extend a full entry with the PTE found at index [idx] of the table it
        points to, giving the corresponding full entry at the next level.
        When [check_global] is true (ASID-tagged Stage-1 regimes), global
        leaves drop their tag; when false (Stage 2 or non-ASID regimes), the
        tag is always preserved. Fails on leaf level entries, which have no
        child level. *)
    Definition append_gen (check_global : bool) (fe : t) (idx : bv 9)
        (pte : bv 64) : result string t :=
      match inspect $ child_lvl (lvl fe) with
      | Some clvl eq:e =>
          (let CHILD := child_lvl_add_one _ _ e in
          let cva : prefix clvl := bv_concat (prefix_bits clvl) (va fe) idx in
          let casid := if check_global && bool_decide (is_global clvl pte) then None
                       else asid fe in
          let cctxt := Ctxt.make clvl (upper fe) cva casid in
          Ok (existT cctxt (Entry.append (entry fe) pte CHILD)) : result string _)
      | None eq:_ => Error "Cannot extend a leaf level TLB entry"
      end.

    Definition append (fe : t) (idx : bv 9) (pte : bv 64) : result string t :=
      append_gen true fe idx pte.
  End FE.
  Export (hints) FE.

  (** ** The VA-level TLB *)
  (** This is the part of the TLB indexed by VA, currently we assume
      [FEAT_nTLBPA], so there is no PA-indexed TLB, but that might change *)
  Module VATLB.
    (** For every level and context we store a list of entry that each have a
        list of events. Entries should never be removed, invalidation is just do
        by adding a TLBI event to the entry event list *)
    (* TODO: Consider moving to have just a context and using a dmap *)
    Definition T (lvl : Level) :=
      gmap (NDCtxt.t lvl) (list (Entry.t lvl * Entry.events)).
    #[export] Typeclasses Transparent T.
    Definition t := hvec T.

    (** The empty VATLB *)
    Definition init : t := hvec_func (fun lvl => ∅).

    (** Get all entries (and their events) for a context *)
    Definition get (ctxt : Ctxt.t) (vatlb : t) :
        list (Entry.t (Ctxt.lvl ctxt) * Entry.events) :=
      (hget (Ctxt.lvl ctxt) vatlb) !! (Ctxt.nd ctxt) |> default [].

    (** Get all full entries (and their events) for a context. All full entries
        will contain the input context *)
    Definition get_fe (vatlb : t) (ctxt : Ctxt.t) : list (FE.t * Entry.events) :=
      map (λ '(entry, events), (existT ctxt entry, events)) (get ctxt vatlb).

    (** Alter the entry list for a given context. Entries should generally not
        be deleted, but this is not enforced*)
    Definition alter_entries (ctxt : Ctxt.t)
        (f : list (Entry.t (Ctxt.lvl ctxt) * Entry.events) →
             list (Entry.t (Ctxt.lvl ctxt) * Entry.events))
        (vatlb : t) : t :=
      let lvl := Ctxt.lvl ctxt in
      let nd := Ctxt.nd ctxt in
      hset lvl (partial_alter
                  (λ x, if x is Some m then Some (f m) else Some (f []))
                  nd (hget lvl vatlb))
        vatlb.

    (** Get the events of a full entry *)
    #[export] Instance lookup_fe : Lookup FE.t Entry.events t :=
      λ fe tlb, lookup_assoc (FE.entry fe) (get (FE.ctxt fe) tlb) .

    (** Alter the vents of a full entry *)
    #[export] Instance partial_alter_fe : PartialAlter FE.t Entry.events t :=
      λ f fe, alter_entries (FE.ctxt fe) (partial_alter_assoc f (FE.entry fe)).

    (** Check if a full entry is active at the tip of memory (timestamp [length
        mem])*)
    Definition is_active (vatlb : t) (fe : FE.t)  :=
      if vatlb !! fe is Some ((Entry.Load, _)::_) then true else false.

    (** Apply [f] to the events of every entry of the TLB. This traverses the
        whole TLB structure once. *)
    Definition map_fe (f : FE.t → Entry.events → Entry.events) (vatlb : t) : t :=
      hmap (λ lvl,
          imap (M := gmap _) (λ ndctxt,
              map (λ '(entry, events),
                  (entry, f (FE.make_nd lvl ndctxt entry) events))))
        vatlb.

    (** Collect all full entries satisfying a property *)
    Definition collect_fe (P : FE.t → Prop) `{∀ fe, Decision (P fe)} (vatlb : t) :
        list FE.t  :=
      foldl (λ acc lvl,
          map_fold (λ ndctxt entries acc,
              foldl (λ acc '(entry, _),
                  let fe := FE.make_nd lvl ndctxt entry in
                  if bool_decide (P fe) then fe :: acc else acc)
                acc entries)
            acc (hget lvl vatlb))
        [] (enum Level).

    (** Collect all currently active full entries *)
    Definition active_entries (vatlb : t) : list FE.t :=
      foldl (λ acc lvl,
          map_fold (λ ndctxt entries acc,
              foldl (λ acc '(entry, evs),
                  if evs is (Entry.Load, _) :: _
                  then FE.make_nd lvl ndctxt entry :: acc
                  else acc)
                acc entries)
            acc (hget lvl vatlb))
        [] (enum Level).

    (** List all entries of the TLB, grouped by context: each element pairs
        a context with all of its entries and their events. *)
    Definition entries_by_ctxt (vatlb : t)
        : list { ctxt : Ctxt.t & list (Entry.t (Ctxt.lvl ctxt) * Entry.events) } :=
      foldl (λ acc lvl,
          map_fold (λ ndctxt (entries : list (Entry.t lvl * Entry.events)) acc,
              existT (existT lvl ndctxt : Ctxt.t) entries :: acc)
            acc (hget lvl vatlb))
        [] (enum Level).

  End VATLB.
  Export (hints) VATLB.

  (** ** TLB lookup results and shared walk helpers *)

  (** A [TLB.Result.t] is a possible result of looking up the TLB for a specific
      context *)
  Module Result.
    Record t :=
      make {
          s1_root : option (bv 64);
          s2_roots : list (bv 64);
          path : list (bv 64);
          tstart : nat; (* First timestamp that could see this entry without a fault *)
          tend : nat; (* Last timestamp that could see this entry *)
          inv_time : option nat (* If other-thread TLBI, time of that TLBI *)
        }.

    (** *** Result merging *)

    (** The bits of a table PTE that are not the next-level table address *)
    Definition table_attrs (pte : bv 64) : bv 12 * bv 16 :=
      (bv_extract 0 12 pte, bv_extract 48 16 pte).

    (** Decide if result [r] can be merged into result [r'].
        For Stage-1-only results ([s2_roots = []]), merges results with the same
        leaf PTE and same non-address table attributes (preserving Stage-1
        behavior). For Stage-2 / two-stage results, merges results with identical
        flattened PTE paths, [tend], and [inv_time]. *)
    Definition mergeable (r' r : t) : Prop :=
      r'.(tend) = r.(tend)
      ∧ r'.(inv_time) = r.(inv_time)
      ∧ if decide (r'.(s2_roots) = [] ∧ r.(s2_roots) = []) then
          last r'.(path) = last r.(path)
          ∧ map table_attrs (removelast r'.(path))
            = map table_attrs (removelast r.(path))
        else
          r'.(s1_root) = r.(s1_root)
          ∧ r'.(s2_roots) = r.(s2_roots)
          ∧ r'.(path) = r.(path).
    #[export] Instance Decision_mergeable r' r : Decision (mergeable r' r).
    Proof. unfold_decide. Defined.

    (** Merge [r] into the first mergeable result of [rs], or add it at the end
        if there is none *)
    Fixpoint merge_into (r : t) (rs : list t) : list t :=
      match rs with
      | [] => [r]
      | r' :: rs' =>
          if decide (mergeable r' r)
          then setv tstart (min r'.(tstart) r.(tstart)) r' :: rs'
          else r' :: merge_into r rs'
      end.

    (** Merge equivalent results, in order *)
    Definition merge (rs : list t) : list t :=
      foldl (λ acc r, merge_into r acc) [] rs.
  End Result.

  Section ResultHelpers.
    Context (tid : nat) (imem : memoryMap) (mem : Memory.t) (ifetch : bool).

    (** Get all TLB results for the given entry parameters and list of events
        that are between [tmin] and [tmax] included. *)
    Fixpoint get_results_from_events (s1_root : option (bv 64))
        (s2_roots : list (bv 64)) (path : list (bv 64))
        (events : Entry.events) (tmin tmax : nat) (inv_time : option nat) :=
      if decide (tmax < tmin) then [] else
      match events with
      | [] => []
      | (Entry.Load, tload) :: tl =>
          if decide (tmax < tload) then
            get_results_from_events s1_root s2_roots path tl tmin tmax inv_time
          else
            if decide (tload < tmin) then
              [Result.make s1_root s2_roots path tmin tmax inv_time]
            else
              let normal '() :=
                  Result.make s1_root s2_roots path tload tmax inv_time ::
                    get_results_from_events s1_root s2_roots path tl tmin tmax inv_time
              in
              if tl is (Entry.Tlbi tidt, ttlbi) :: tl' then
                if decide (tload = ttlbi ∧ (ifetch ∨ tidt = tid)) then
                  (* Merge the current range and the next *)
                  get_results_from_events s1_root s2_roots path tl' tmin tmax inv_time
                else normal ()
              else normal ()
      | (Entry.Tlbi tidt, ttlbi) :: tl =>
          let inv_time :=
            if decide (ifetch ∨ tidt = tid) then inv_time else Some ttlbi
          in
          let ntmax := min tmax (Nat.pred ttlbi) in
          get_results_from_events s1_root s2_roots path tl tmin ntmax inv_time
      end.

    (** Given the TLB results that correspond to a table entry, compute the TLB
        results obtainable by reading an uncacheable entry starting from the
        input results. Takes the list of [ptes] that could be read for the
        target pte between [tmin] and [tmax]. All those values timestamps should
        be between [tmin] and [tmax] and no other reads should be missing. *)
    Fixpoint get_results_from_events_uncacheable_aux (results : list Result.t)
      (ptes : list (bv 64 * nat)) (tmin tmax : nat) (lvl : Level) :
      list Result.t :=
      if results is result :: nresults then
        (fix aux (ptes : list (bv 64 * nat)) tmax : list Result.t :=
           if ptes is (pte, tpte) :: nptes then
             let rng_max := min result.(Result.tend) tmax in
             if decide (rng_max < tmin) then []
             else
               let rest :=
                 if decide (tpte ≤ result.(Result.tstart)) then
                   get_results_from_events_uncacheable_aux nresults ptes tmin tmax lvl
                 else
                   aux nptes (Nat.pred tpte)
               in
               if decide (is_tlb_fillable lvl pte) then rest
               else
                 let rng_min := max result.(Result.tstart) tpte in
                 let real_min := max rng_min tmin in
                 let nresult :=
                   result |> set Result.path (.++[pte])
                   |> setv Result.tstart real_min
                   |> setv Result.tend rng_max
                        in nresult :: rest
        else []) ptes tmax
      else [].

    (** Compute uncacheable faulting results by reading level-[lvl] PTEs in
        [table_pn] for [target_pn] on top of the active TLB intervals for
        [events], propagating unmapped-memory errors. *)
    Definition get_uncacheable_results_res (s1_root : option (bv 64))
        (s2_roots path : list (bv 64))
        (events : Entry.events) (table_pn : pn) (lvl : Level) (target_pn : pn)
        (tmin tmax : nat) : result string (list Result.t) :=
      if decide (tmax < tmin) then mret [] else
      let presults :=
        get_results_from_events s1_root s2_roots path events tmin tmax None in
      if presults is [] then mret [] else
      let pa := index_table table_pn (vpn_level_index lvl target_pn) in
      ptes ← Memory.read_all_pte pa imem mem tmin tmax;
      mret $ get_results_from_events_uncacheable_aux presults ptes tmin tmax lvl.

    (** Non-failing variant of [get_uncacheable_results_res] that treats
        unmapped table slots as empty result lists. *)
    Definition get_uncacheable_results (s1_root : option (bv 64))
        (s2_roots path : list (bv 64))
        (events : Entry.events) (table_pn : pn) (lvl : Level) (target_pn : pn)
        (tmin tmax : nat) : list Result.t :=
      match get_uncacheable_results_res s1_root s2_roots path events
              table_pn lvl target_pn tmin tmax with
      | Ok rs => rs
      | Error _ => []
      end.
  End ResultHelpers.

  (** ** Reusable single-stage TLB abstraction *)
  (** Encapsulates one independent 4-level translation TLB: its VA/IPA-indexed
      cache ([vatlb]), reverse table-pointer index ([next_table_cache]), active
      roots with visibility times ([roots]), and whether global leaf entries
      drop their tag ([has_global]).

      Designed to be instantiated multiple times inside the top-level multi-TLB
      container [TLB.t], e.g. for Stage-1 EL1&0, future Stage-1 EL2 / EL2&0,
      and Stage-2 IPA→PA TLBs. *)
  Module StageTLB.
    (** A tagged root entry [(tag, val_ttbr, upper)], where [tag] is an ASID
        (Stage 1) or VMID (Stage 2) and [upper] distinguishes upper vs lower
        input ranges (always [false] for single-TTBR regimes such as EL2 or
        Stage 2). *)
    Definition root := (bv 16 * bv 64 * bool)%type.
    #[export] Typeclasses Transparent root.

    Record t :=
      make {
          vatlb : VATLB.t;
          (** Map from physical page numbers to cached table entries pointing to them *)
          next_table_cache : gmap pn (list FE.t);
          (** Roots active at the end of memory, with their visibility times. *)
          roots : list (root * nat);
          (** Whether leaf entries drop their tag when [nG = 0]
              (true for ASID-tagged Stage-1 regimes such as EL1&0 / EL2&0;
               false for non-ASID regimes such as EL2 or Stage 2). *)
          has_global : bool;
        }.

    #[global] Instance eta : Settable _ :=
      settable! make <vatlb; next_table_cache; roots; has_global>.

    Definition empty (has_global : bool) (roots : list (root * nat)) : t :=
      make VATLB.init ∅ roots has_global.

    Notation stage_mon := (stateT t (result string)).

    Section Fill.
      Context (imem : memoryMap) (mem : Memory.t)
              (pte_present : gmap pn (list (bv 9))).

      Section FillTime.
        Context (time : nat).

        (** Ensure an entry is in this sub-TLB at [time], returning true if it
            was just loaded or re-loaded at [time]. *)
        Definition fill_entry (entry : FE.t) : stage_mon bool :=
          events ← mget ((.!! entry) ∘ vatlb);
          if events is Some l then
            if l is (Entry.Load, _) :: _ then mret false
            else
              msetv ((.!! entry) ∘ vatlb) (Some ((Entry.Load, time) :: l));;
              mret true
          else
            msetv ((.!! entry) ∘ vatlb) (Some [(Entry.Load, time)]);;
            ( if decide (FE.is_table entry) then
                mset next_table_cache (alter_default (entry::.) (FE.next_table entry))
              else mret ());;
            mret true.

        (** Return a list of newly reachable level-0 entries (and add them) from
            a list of register contexts [(tag, val_ttbr, upper)]. *)
        Definition fill_root (active_roots : list root) : stage_mon (list FE.t) :=
          for (tag, val_ttbr, upper) in active_roots do
            let lvl0_pn := ttbr_root_table val_ttbr in
            let indexes := pte_present !!! lvl0_pn in
            for idx in indexes do
              let pte_addr := index_table lvl0_pn idx in
              if Memory.read_word pte_addr imem mem time is Ok memval then
                if decide (is_table 0%fin memval) then
                  let entry := FE.make0 upper idx tag val_ttbr memval in
                  loaded ← fill_entry entry;
                  if loaded : bool then mret [entry] else mret []
                else mret []
              else
                (* Error for required entries missing are checked by requiring at
                   least one entry during translation *)
                mret []
            end |$> List.concat
          end |$> List.concat.

        (** Fill all entries reachable from [entry] one level down. Returns all
            new table entries that need to be explored further. Assumes [entry]
            is a table entry. *)
        Definition fill_from_entry (entry : FE.t) : stage_mon (list FE.t) :=
          guard_or "Fill_from_entry should only take tables" (FE.is_table entry);;
          let next_pn := FE.next_table entry in
          let indexes := pte_present !!! next_pn in
          clvl ← othrow "Filling from level 3 entry" (child_lvl (FE.lvl entry));
          has_g ← mget has_global;
          for idx in indexes do
            let pte_addr := index_table next_pn idx in
            if Memory.read_word pte_addr imem mem time is Ok memval then
              if decide (is_tlb_fillable clvl memval) then
                next_entry ← mlift $ FE.append_gen has_g entry idx memval;
                loaded ← fill_entry next_entry;
                if loaded : bool then
                  if decide (is_table clvl memval)
                  then mret [next_entry]
                  else mret []
                else mret []
              else mret []
            else
              (* Error for required entries missing are checked by requiring at
                 least one entry during translation *)
              mret []
          end |$> List.concat.

        (** Take a list of table entries, fill one level down from all of them,
            and return the resulting new next-level table entries. *)
        Definition fill_from_entries_step (entries : list FE.t) :
            stage_mon (list FE.t) :=
          for entry in entries do
            fill_from_entry entry
          end |$> List.concat.

        (** Fill from a list of table entries all the way down. *)
        Definition fill_from_entries (entries : list FE.t) : stage_mon () :=
          entries ← fill_from_entries_step entries;
          entries ← fill_from_entries_step entries;
          entries ← fill_from_entries_step entries;
          (* All entries should have pushed down as there are only 3 levels to
             push through so this should be terminated *)
          guard_or' "fill_from_entries messed up" (entries = []).

        (** Fill all entries reachable from a list of roots. *)
        Definition fill_from_roots (active_roots : list root) : stage_mon () :=
          entries ← fill_root active_roots;
          fill_from_entries entries.

        (** Get all active table entries pointing to [page] whose tag is active
            (so they could reload new child entries when [page] is modified). *)
        Definition get_relevant_entries (tags : list (bv 16)) (page : pn) :
            stage_mon (list FE.t) :=
          relevant_entries ← mget ((.!!!page) ∘ next_table_cache);
          v ← mget vatlb;
          relevant_entries
          |> filter (λ fe, VATLB.is_active v fe ∧ FE.is_active_asid tags fe)
          |> mret.

        (** Update this sub-TLB for a write to physical page [page] at [time]. *)
        Definition fill_write (active_roots : list root) (page : pn) :
            stage_mon () :=
          let relevant_roots :=
            filter (λ '(_, val_ttbr, _), ttbr_root_table val_ttbr = page) active_roots
          in
          lvl0_entries ← fill_root relevant_roots;
          let tags := active_roots.*1.*1 |> remove_dups in
          relevant_entries ← get_relevant_entries tags page;
          fill_from_entries (lvl0_entries ++ relevant_entries).

        (** Invalidate all entries of this sub-TLB matching [affects] at [time]
            and immediately reload entries that remain reachable from
            [active_roots].

            The reloading strategy differs depending on whether [last] is set:
            for last-level invalidations, parent table entries remain valid so
            we reload from each affected entry's parent table; for non-last
            invalidations, the whole chain from level 0 is invalidated so we
            reload from [active_roots]. *)
        Definition invalidate_tlbi (active_roots : list root)
            (tlbi_tid : nat) (last : bool)
            (affects : FE.t → Prop) `{∀ fe, Decision (affects fe)} :
            stage_mon () :=
          (* Rollback can leave entries that have not been loaded yet. *)
          let invalidate evs :=
            if evs is [] then [] else (Entry.Tlbi tlbi_tid, time) :: evs
          in
          if last then
            let tags := active_roots.*1.*1 |> remove_dups in
            entries ← mget (VATLB.collect_fe affects ∘ vatlb);
            parent_entries ← for entry in entries do
              let page := FE.cur_table entry in
              mset vatlb (alter invalidate entry);;
              get_relevant_entries tags page
            end |$> List.concat;
            fill_from_entries parent_entries
          else
            let inv_if_affected fe evs :=
              if decide (affects fe) then invalidate evs else evs
            in
            mset vatlb (VATLB.map_fe inv_if_affected);;
            fill_from_roots active_roots.
      End FillTime.

      (** Roll back this sub-TLB to just after processing memory event [time]. *)
      Definition roll_back (time : nat) : stage_mon () :=
        mset vatlb (VATLB.map_fe (λ _, filter (λ '(_, evtime), evtime ≤ time))).
    End Fill.

    (** Initialize and populate a sub-TLB at time 0 from its initial roots. *)
    Definition init (imem : memoryMap) (pte_present : gmap pn (list (bv 9)))
        (has_global : bool) (init_roots : list (root * nat)) :
        result string t :=
      empty has_global init_roots
      |> fill_from_roots imem [] pte_present 0 init_roots.*1
      |$> fst.

    (** *** Single-stage TLB lookup *)

    (** Get all global contexts relevant for [vpn] (only leaf levels 1..3). *)
    Definition global_ctxts (upper : bool) (vpn : pn) : list Ctxt.t :=
      map (λ lvl, Ctxt.make lvl upper (vpn_prefix lvl vpn) None) [1; 2; 3]%fin.

    (** Get all tag-scoped contexts relevant for [vpn] and [tag]. *)
    Definition tag_ctxts (upper : bool) (vpn : pn) (tag : bv 16) : list Ctxt.t :=
      map (λ lvl, Ctxt.make lvl upper (vpn_prefix lvl vpn) (Some tag)) (enum Level).

    (** Get all full entries and events relevant for [(upper, vpn, tag)]. *)
    Definition lookup_fes (stlb : t) (upper : bool) (vpn : pn) (tag : bv 16) :
        list (FE.t * Entry.events) :=
      let ctxts :=
        if stlb.(has_global) then global_ctxts upper vpn ++ tag_ctxts upper vpn tag
        else tag_ctxts upper vpn tag in
      ctxts |> map (VATLB.get_fe stlb.(vatlb)) |> List.concat.

    (** Generic lookup over all matching entries of a sub-TLB, dispatching
        table entries to [on_table] and leaf entries to [on_leaf]. *)
    Definition lookup_with {R} (stlb : t) (upper : bool) (vpn : pn) (tag : bv 16)
        (on_table : FE.t → Level → Entry.events → result string (list R))
        (on_leaf : FE.t → Entry.events → result string (list R)) :
        result string (list R) :=
      for (fe, events) in lookup_fes stlb upper vpn tag do
        if decide (FE.is_table fe) then
          if child_lvl (FE.lvl fe) is Some clvl then
            on_table fe clvl events
          else mret []
        else
          on_leaf fe events
      end |$> List.concat.

    (** Standard Stage-1 single-stage lookup returning all cacheable leaf
        results and all uncacheable faulting results reachable from cached walk
        entries. *)
    Definition lookup (tid : nat) (imem : memoryMap) (mem : Memory.t)
        (stlb : t) (ifetch upper : bool) (vpn : pn) (tag : bv 16)
        (tmin_ok tmin_unc tmax : nat) : result string (list Result.t) :=
      lookup_with stlb upper vpn tag
        (λ fe clvl events,
          get_uncacheable_results_res tid imem mem ifetch
            (Some (FE.ttbr fe)) [] (FE.ptes fe) events
            (FE.next_table fe) clvl vpn tmin_unc tmax)
        (λ fe events,
          mret $ get_results_from_events tid ifetch
            (Some (FE.ttbr fe)) [] (FE.ptes fe) events tmin_ok tmax None).

    (** Stage-2 lookup over a Stage-2 [StageTLB.t], handling uncacheable
        Stage-2 faults on cached table entries and delegating matching leaves
        to [on_leaf]. Used both for Stage-2-only translation and for Stage-1
        level-0 root-table walks in two-stage translation. *)
    Definition lookup_s2_with (tid : nat) (imem : memoryMap) (mem : Memory.t)
        (stlb : t) (ifetch : bool) (s1_root : option (bv 64)) (vmid : bv 16)
        (ipn : pn) (tmin_unc tmax : nat)
        (on_leaf : FE.t → Entry.events → list Result.t) : list Result.t :=
      lookup_fes stlb false ipn vmid
      |> map (λ '(fe2, events),
          if decide (FE.is_table fe2) then
            if child_lvl (FE.lvl fe2) is Some clvl then
              get_uncacheable_results tid imem mem ifetch
                s1_root [FE.ttbr fe2] (FE.ptes fe2)
                events (FE.next_table fe2) clvl ipn tmin_unc tmax
            else []
          else on_leaf fe2 events)
      |> List.concat.

    (** Standard Stage-2-only lookup for [ipn] under [vmid]. *)
    Definition lookup_s2 (tid : nat) (imem : memoryMap) (mem : Memory.t)
        (stlb : t) (ifetch : bool) (vmid : bv 16) (ipn : pn)
        (tmin_ok tmin_unc tmax : nat) : list Result.t :=
      lookup_s2_with tid imem mem stlb ifetch None vmid ipn tmin_unc tmax
        (λ fe2 events,
          get_results_from_events tid ifetch None [FE.ttbr fe2] (FE.ptes fe2)
            events tmin_ok tmax None).
  End StageTLB.
  Export (hints) StageTLB.

  (** ** Unified combined Stage-1+2 TLB ([s1] in VMStage2) *)
  Module S1Key.
    Definition ND (lvl : Level) := (bv 16 * NDCtxt.t lvl)%type.
    #[export] Typeclasses Transparent ND.
    Definition t := { lvl : Level & ND lvl }.
    #[export] Typeclasses Transparent t.
    Definition make (lvl : Level) (upper : bool) (vmid : bv 16)
        (asid : option (bv 16)) (vap : prefix lvl) : t :=
      existT lvl (vmid, NDCtxt.make upper vap asid).
    Definition of_ctxt (vmid : bv 16) (ctxt : Ctxt.t) : t :=
      existT (Ctxt.lvl ctxt) (vmid, Ctxt.nd ctxt).
    Definition lvl : t → Level := projT1.
    #[export] Typeclasses Transparent lvl.
    Definition nd_key (k : t) : ND (lvl k) := projT2 k.
    Definition vmid (k : t) : bv 16 := (nd_key k).1.
    Definition nd (k : t) : NDCtxt.t (lvl k) := (nd_key k).2.
    Definition upper (k : t) : bool := NDCtxt.upper (nd k).
    Definition vap (k : t) : prefix (lvl k) := NDCtxt.va (nd k).
    Definition asid (k : t) : option (bv 16) := NDCtxt.asid (nd k).
    Definition to_ctxt (k : t) : Ctxt.t := existT (lvl k) (nd k).
  End S1Key.
  Export (hints) S1Key.

  Module CombEntry.
    Record t :=
      make {
          val_ttbr : bv 64;
          steps : list (FE.t * bv 64);
          tail_s2 : option FE.t;
        }.

    #[global] Instance eq_dec : EqDecision t.
    Proof. solve_decision. Defined.

    Definition pte (e : t) : bv 64 := default 0%bv (snd <$> last e.(steps)).
  End CombEntry.
  Export (hints) CombEntry.

  Module CombFE.
    Definition t := (S1Key.t * CombEntry.t)%type.
    #[export] Typeclasses Transparent t.
    Definition lvl (fe : t) : Level := S1Key.lvl fe.1.
    #[export] Typeclasses Transparent lvl.
    Definition upper (fe : t) : bool := S1Key.upper fe.1.
    Definition vmid (fe : t) : bv 16 := S1Key.vmid fe.1.
    Definition asid (fe : t) : option (bv 16) := S1Key.asid fe.1.
    Definition vap (fe : t) : prefix (lvl fe) := S1Key.vap fe.1.
    Definition ttbr (fe : t) : bv 64 := fe.2.(CombEntry.val_ttbr).
    Definition steps (fe : t) : list (FE.t * bv 64) := fe.2.(CombEntry.steps).
    Definition tail_s2 (fe : t) : option FE.t := fe.2.(CombEntry.tail_s2).
    Definition pte (fe : t) : bv 64 := CombEntry.pte fe.2.

    Definition is_s1_leaf (fe : t) : Prop := is_accessible_final (lvl fe) (pte fe).
    #[export] Typeclasses Transparent is_s1_leaf.
    Definition is_s1_table (fe : t) : Prop := is_table (lvl fe) (pte fe).
    #[export] Typeclasses Transparent is_s1_table.

    Definition is_active_asid (asids : list (bv 16)) (fe : t) : Prop :=
      if asid fe is Some a then a ∈ asids else False.
    #[export] Instance Decision_is_active_asid asids fe : Decision (is_active_asid asids fe).
    Proof. unfold_decide. Defined.

    Definition is_active_asid_or_global (asids : list (bv 16)) (fe : t) : Prop :=
      if asid fe is Some a then a ∈ asids else True.
    #[export] Instance Decision_is_active_asid_or_global asids fe :
        Decision (is_active_asid_or_global asids fe).
    Proof. unfold_decide. Defined.

    Definition steps_permit (accdesc : AccessDescriptor) (st : list (FE.t * bv 64)) : bool :=
      forallb (λ '(lvl, (_, pte)), s1_pte_permits lvl pte accdesc) (zip (enum Level) st).

    Definition flatten_steps (fe : t) : list (bv 64) * list (bv 64) :=
      (map (λ '(fe2, _), FE.ttbr fe2) (steps fe),
       List.concat (map (λ '(fe2, pte1), FE.ptes fe2 ++ [pte1]) (steps fe))).

    Definition make0 (upper : bool) (vmid asid : bv 16) (idx : prefix 0%fin)
        (val_ttbr : bv 64) (fe2 : FE.t) (pte1 : bv 64) : t :=
      (S1Key.make 0%fin upper vmid (Some asid) idx,
       CombEntry.make val_ttbr [(fe2, pte1)] None).

    Definition with_tail (fe : t) (tail : option FE.t) : t :=
      (fe.1, CombEntry.make (ttbr fe) (steps fe) tail).

    Definition append (fe : t) (idx : bv 9) (fe2 : FE.t) (pte1 : bv 64) :
        result string t :=
      if child_lvl (lvl fe) is Some clvl then
        let cvap : prefix clvl := bv_concat (prefix_bits clvl) (vap fe) idx in
        let casid := if bool_decide (is_global clvl pte1) then None else asid fe in
        Ok (S1Key.make clvl (upper fe) (vmid fe) casid cvap,
            CombEntry.make (ttbr fe) (steps fe ++ [(fe2, pte1)]) None)
      else Error "Cannot extend a leaf level CombFE entry".
  End CombFE.
  Export (hints) CombFE.

  Module CombTLB.
    Definition T (lvl : Level) := gmap (S1Key.ND lvl) (list (CombEntry.t * Entry.events)).
    #[export] Typeclasses Transparent T.
    Definition t := hvec T.
    #[export] Typeclasses Transparent t.
    Definition init : t := hvec_func (λ _, ∅).

    Definition get (k : S1Key.t) (ctlb : t) : list (CombEntry.t * Entry.events) :=
      (hget (S1Key.lvl k) ctlb) !! (S1Key.nd_key k) |> default [].

    Definition get_fe (ctlb : t) (k : S1Key.t) : list (CombFE.t * Entry.events) :=
      map (λ '(entry, events), ((k, entry), events)) (get k ctlb).

    #[export] Instance lookup_fe : Lookup CombFE.t Entry.events t :=
      λ fe ctlb, lookup_assoc fe.2 (get fe.1 ctlb).

    #[export] Instance partial_alter_fe : PartialAlter CombFE.t Entry.events t :=
      λ f fe ctlb,
        let '(existT lvl nd) := fe.1 in
        hset lvl (partial_alter
          (λ x,
            if x is Some m then Some (partial_alter_assoc f fe.2 m)
            else Some (partial_alter_assoc f fe.2 []))
          nd (hget lvl ctlb)) ctlb.

    Definition map_fe (f : CombFE.t → Entry.events → Entry.events) (ctlb : t) : t :=
      hmap (λ lvl, imap (M := gmap _) (λ nd,
        map (λ '(entry, evs), (entry, f (existT lvl nd, entry) evs)))) ctlb.

    Definition active_entries (ctlb : t) : list CombFE.t :=
      foldl (λ acc lvl, map_fold (λ nd entries acc,
        foldl (λ acc '(entry, evs),
          if evs is (Entry.Load, _) :: _ then (existT lvl nd, entry) :: acc else acc)
          acc entries) acc (hget lvl ctlb)) [] (enum Level).

    Definition entries_by_ctxt (ctlb : t)
        : list (S1Key.t * list (CombEntry.t * Entry.events)) :=
      foldl (λ acc lvl, map_fold (λ nd entries acc,
        (existT lvl nd : S1Key.t, entries) :: acc) acc (hget lvl ctlb)) [] (enum Level).
  End CombTLB.
  Export (hints) CombTLB.

  Inductive Mode :=
  | Mode_None
  | Mode_S1Only
  | Mode_S2Only
  | Mode_S1S2.

  #[global] Instance Mode_dec : EqDecision Mode.
  Proof. solve_decision. Defined.

  (** ** Multi-TLB container *)
  (** Top-level per-thread TLB holding independent [StageTLB.t] sub-TLBs for
      EL1&0 ([s1], [s2], [combtlb] governed by [mode]), Stage-1 non-VHE EL2
      ([el2]), and Stage-1 VHE EL2&0 ([el20]), together with shared immutable
      memory metadata ([pte_present]) and architecture configuration ([ets]). *)
  Record t :=
    make {
        (** EL1&0 translation mode ([Mode_None] when both S1 and S2 are disabled
            for EL1&0, e.g. pure EL2/EL2&0 execution). *)
        mode : Mode;

        (** Stage-1 EL1&0 sub-TLB (populates [vatlb] in [Mode_S1Only], and tracks
            Stage-1 roots in both [Mode_S1Only] and [Mode_S1S2]). *)
        s1 : StageTLB.t;

        (** Stage-2 IPA→PA sub-TLB (used in [Mode_S2Only] and [Mode_S1S2];
            entries have [upper = false], [asid = Some vmid], [has_global = false]). *)
        s2 : StageTLB.t;

        (** Unified combined Stage-1+2 VA→PA TLB (used in [Mode_S1S2]). *)
        combtlb : CombTLB.t;

        (** Stage-1 EL2 (non-VHE) sub-TLB: [has_global = false], [upper = false],
            [tag = 0%bv]. *)
        el2 : StageTLB.t;

        (** Stage-1 EL2&0 (VHE) sub-TLB: [has_global = true], ASID-tagged from
            [TTBR0_EL2]. *)
        el20 : StageTLB.t;

        (** Map from physical page numbers to the list of 8-byte aligned addresses
            that are present in memory. This is immutable during execution. *)
        pte_present : gmap pn (list (bv 9));

        (** ETS level. Cannot be dynamically changed in this model. ETS1 is
            deprecated by Arm and behaves the same as ETS0 *)
        ets : N;
      }.

  #[global] Instance eta : Settable _ :=
    settable! make <mode; s1; s2; combtlb; el2; el20; pte_present; ets>.

  (** Compute the [pte_present] field from the initial memory: for each physical
      page, the list of 8-byte slots of that page (identified by their index in
      the page) whose 8 bytes are all present in [init].  *)
  Definition get_pte_present (init : memoryMap) : gmap pn (list (bv 9)) :=
    (* For each page and each 8-byte slot of that page, count how many of its
       bytes are in [init]. Since each address is visited once, a slot is fully
       present exactly when its count reaches 8 *)
    let counts : gmap pn (gmap (bv 9) N) :=
      map_fold
        (λ pa _ acc,
          (* Physical addresses above 2^48 are not covered by any page number *)
          if bool_decide (bv_extract 48 pa_unused_bits pa = 0%bv) then
            partial_alter
              (λ slots,
                slots |> default ∅
                      |> partial_alter
                           (λ cnt, cnt |> default 0%N |> N.succ |> Some)
                           (bv_extract 3 9 pa)
                      |> Some)
              (pa_to_pn pa) acc
          else acc)
        ∅ init
    in
    omap
      (λ slots,
        let idxs :=
          map_fold
            (λ idx cnt acc, if bool_decide (cnt = 8%N) then idx :: acc else acc)
            [] slots
        in if idxs is [] then None else Some (reverse idxs))
      counts.


  (** ** TLB filling *)

  (** The TLB filling monad *)
  Notation tlb_mon := (stateT t (result string)).

  (** Lift a single-stage sub-TLB update on field [proj] into [tlb_mon]. *)
  Definition run_stage (proj : t → StageTLB.t) {_ : Setter proj}
      (upd : gmap pn (list (bv 9)) → stateT StageTLB.t (result string) ()) :
      tlb_mon () :=
    present ← mget pte_present;
    stlb ← mget proj;
    '(nstlb, _) ← mlift $ upd present stlb;
    msetv proj nstlb.

  Section TLBFill.
    Context (tid : nat) (imem : memoryMap) (mem : Memory.t).

    (** *** TLB filling for an event *)
    (** TLB filling at a specific time. All functions assume that the TLB is
        filled until exactly just before [time]. This means:
        - No events at [time] or after are recorded
        - If an entry is already loaded and the current event at [time] doesn't
          affect it, then it is not explored further *)
    Section TLBFillTime.
      Context (time : nat).

      (** *** Combined Stage-1+2 filling *)

      Definition anyM {A} (xs : list A) (f : A → tlb_mon bool) : tlb_mon bool :=
        for x in xs do f x end |$> List.existsb id.

      (** Ensure an entry is active in [combtlb] at [time], returning [true] if
          it was newly loaded or re-loaded. *)
      Definition fill_comb_entry (entry : CombFE.t) : tlb_mon bool :=
        events ← mget ((.!! entry) ∘ combtlb);
        if events is Some ((Entry.Load, _) :: _) then mret false
        else
          msetv ((.!! entry) ∘ combtlb) (Some ((Entry.Load, time) :: default [] events));;
          mret true.

      (** Read all [idxs] in [table_pn] that satisfy [pred], invoking [f] on each. *)
      Definition for_present_ptes (table_pn : pn) (idxs : list (bv 9))
          (pred : bv 64 → Prop) `{∀ e, Decision (pred e)}
          (f : bv 9 → bv 64 → tlb_mon bool) : tlb_mon bool :=
        anyM idxs (λ idx,
          if Memory.read_word (index_table table_pn idx) imem mem time is Ok pte then
            if decide (pred pte) then f idx pte else mret false
          else mret false).

      Definition matching_s2_for_ipa (vmid : bv 16) (ipa_pn : pn)
          (active_s2 : list FE.t) : list FE.t :=
        filter (λ fe2, FE.asid fe2 = Some vmid ∧
                       vpn_prefix (FE.lvl fe2) ipa_pn = FE.va fe2) active_s2.

      (** Seed Stage-1 level-0 combined entries directly from complete readable
          Stage-2 translations of each active Stage-1 root table ([fill-s1-root]). *)
      Definition fill_s1_root
          (s1_roots : list StageTLB.root)
          (active_vmids : list (bv 16))
          (active_s2 : list FE.t) : tlb_mon bool :=
        anyM s1_roots (λ '(asid, val_ttbr, upper),
          let ipa_pn := ttbr_root_table val_ttbr in
          anyM active_vmids (λ vmid,
            anyM (matching_s2_for_ipa vmid ipa_pn active_s2) (λ fe2,
              if decide (FE.is_leaf fe2 ∧ s2_allow_read (FE.pte fe2)) then
                let table_pa_pn := leaf_output_pn (FE.lvl fe2) (FE.pte fe2) ipa_pn in
                idxs ← mget ((.!!! table_pa_pn) ∘ pte_present);
                for_present_ptes table_pa_pn idxs (is_table 0%fin) (λ idx pte1,
                  fill_comb_entry (CombFE.make0 upper vmid asid idx val_ttbr fe2 pte1))
              else mret false))).

      (** Perform one round of [tlb-fill-s1-tail-table], [tlb-fill-s1-tail-leaf],
          [tlb-fill-s1-tail-extend], and [tlb-fill-s1-step] over all active
          combined entries. *)
      Definition fill_comb_round
          (active_asids active_vmids : list (bv 16))
          (active_s2 : list FE.t) : tlb_mon bool :=
        entries ← mget (CombTLB.active_entries ∘ combtlb);
        anyM entries (λ fe1,
          if decide (CombFE.vmid fe1 ∈ active_vmids ∧
                     CombFE.is_active_asid_or_global active_asids fe1) then
            let s1_lvl := CombFE.lvl fe1 in
            let pte1 := CombFE.pte fe1 in
            match CombFE.tail_s2 fe1 with
            | None =>
                let matched_s2 : list FE.t :=
                  if decide (CombFE.is_s1_table fe1 ∧
                             CombFE.is_active_asid active_asids fe1) then
                    (* tlb-fill-s1-tail-table *)
                    matching_s2_for_ipa (CombFE.vmid fe1) (next_table pte1) active_s2
                  else if decide (CombFE.is_s1_leaf fe1) then
                    (* tlb-fill-s1-tail-leaf *)
                    filter (λ fe2,
                      FE.asid fe2 = Some (CombFE.vmid fe1) ∧
                      s2_prefix_matches_s1_leaf s1_lvl pte1
                        (FE.lvl fe2) (FE.va fe2) = true) active_s2
                  else [] in
                anyM matched_s2 (λ fe2,
                  fill_comb_entry (CombFE.with_tail fe1 (Some fe2)))
            | Some fe2 =>
                if decide (FE.is_table fe2) then
                  (* tlb-fill-s1-tail-extend *)
                  if child_lvl (FE.lvl fe2) is Some clvl then
                    let next_pn := FE.next_table fe2 in
                    present_idxs ← mget ((.!!! next_pn) ∘ pte_present);
                    let allowed_idxs : list (bv 9) :=
                      if decide (CombFE.is_s1_table fe1) then
                        [vpn_level_index clvl (next_table pte1)]
                      else if s1_leaf_child_s2_idx s1_lvl pte1 clvl is Some idx then
                        [idx]
                      else present_idxs in
                    for_present_ptes next_pn allowed_idxs (is_tlb_fillable clvl) (λ idx pte,
                      fe2' ← mlift $ FE.append_gen false fe2 idx pte;
                      fill_comb_entry (CombFE.with_tail fe1 (Some fe2')))
                  else mret false
                else if decide (FE.is_leaf fe2 ∧
                                s2_allow_read (FE.pte fe2) ∧
                                CombFE.is_s1_table fe1 ∧
                                CombFE.is_active_asid active_asids fe1) then
                  (* tlb-fill-s1-step *)
                  if child_lvl s1_lvl is Some next_s1_lvl then
                    let table_ipa_pn := next_table pte1 in
                    if decide (vpn_prefix (FE.lvl fe2) table_ipa_pn = FE.va fe2) then
                      let table_pa_pn := leaf_output_pn (FE.lvl fe2) (FE.pte fe2) table_ipa_pn in
                      idxs ← mget ((.!!! table_pa_pn) ∘ pte_present);
                      for_present_ptes table_pa_pn idxs (is_tlb_fillable next_s1_lvl)
                        (λ idx next_pte1,
                          fe1' ← mlift $ CombFE.append fe1 idx fe2 next_pte1;
                          fill_comb_entry fe1')
                    else mret false
                  else mret false
                else mret false
            end
          else mret false).

      Fixpoint fill_comb_saturate (fuel : nat)
          (active_asids active_vmids : list (bv 16))
          (active_s2 : list FE.t) : tlb_mon () :=
        match fuel with
        | 0 => mret ()
        | S fuel' =>
            changed ← fill_comb_round active_asids active_vmids active_s2;
            if (changed : bool) then
              fill_comb_saturate fuel' active_asids active_vmids active_s2
            else mret ()
        end.

      (** Saturate [combtlb] at [time] against the currently active entries of [s2]. *)
      Definition fill_comb_at
          (s1_roots s2_roots : list StageTLB.root) : tlb_mon () :=
        let active_vmids := s2_roots.*1.*1 |> remove_dups in
        let active_asids := s1_roots.*1.*1 |> remove_dups in
        active_s2 ← mget (VATLB.active_entries ∘ StageTLB.vatlb ∘ s2);
        _ ← fill_s1_root s1_roots active_vmids active_s2;
        (* Maximum chain length from L0 entry to complete L3 leaf is 20 transitions. *)
        fill_comb_saturate 25%nat active_asids active_vmids active_s2.

      (** Update all active sub-TLBs for the write that is present at [time]
          based on the provided context roots. This assumes that [write] is
          indeed the event that happened at [time]. *)
      Definition fill_write
          (s1_roots s2_roots el2_roots el20_roots : list StageTLB.root)
          (write : Msg.t) : tlb_mon () :=
        let addr := Msg.addr write in
        let page := pa_to_pn addr in
        guard_or "SCA write across pages"
          (page = pa_to_pn (addr_addN addr (N.pred (Msg.size write))));;
        m ← mget mode;
        (match m with
         | Mode_None => mret ()
         | Mode_S1Only =>
             if is_emptyb s1_roots then mret ()
             else run_stage s1 (λ present, StageTLB.fill_write imem mem present time s1_roots page)
         | Mode_S2Only =>
             if is_emptyb s2_roots then mret ()
             else run_stage s2 (λ present, StageTLB.fill_write imem mem present time s2_roots page)
         | Mode_S1S2 =>
             (if is_emptyb s2_roots then mret ()
              else run_stage s2 (λ present, StageTLB.fill_write imem mem present time s2_roots page));;
             fill_comb_at s1_roots s2_roots
         end);;
        (if is_emptyb el2_roots then mret ()
         else run_stage el2 (λ present, StageTLB.fill_write imem mem present time el2_roots page));;
        (if is_emptyb el20_roots then mret ()
         else run_stage el20 (λ present, StageTLB.fill_write imem mem present time el20_roots page)).

      (** Decide if a full entry is affected by an invalidation by asid *)
      Definition affects_asid (asid : bv 16) (fe : FE.t) : Prop :=
        if (FE.asid fe) is Some te_asid then te_asid = asid else False.
      Instance Decision_affects_asid (asid : bv 16) (fe : FE.t) :
        Decision (affects_asid asid fe).
      Proof. unfold_decide. Defined.

      (** Decide if a full entry is affected by an invalidation by va *)
      Definition affects_va (upper : bool) (vpn : pn) (last : bool)
          (fe : FE.t) : Prop :=
        (vpn_prefix (FE.lvl fe) vpn = (FE.va fe))
        ∧ (if last then is_final (FE.lvl fe) (FE.pte fe) else True)
        ∧ (upper = FE.upper fe).
      Instance Decision_affects_va (upper : bool) (vpn : pn) (last : bool)
                                    (fe : FE.t):
        Decision (affects_va upper vpn last fe).
      Proof. unfold_decide. Defined.

      (** Decide if TLBI instruction affects a given ASID-tagged Stage-1 entry
          ([Regime_EL10] in [Mode_S1Only], or [Regime_EL20]). *)
      Definition affects (tlbi : TLBI.t) (fe : FE.t): Prop :=
        match tlbi with
        | TLBI.All _ _ => True
        | TLBI.Vmall _ _ _ => True
        | TLBI.Va _ _ _ asid upper vpn last =>
          (FE.asid fe = None ∨ affects_asid asid fe)
          ∧ affects_va upper vpn last fe
        | TLBI.Asid _ _ _ asid => affects_asid asid fe
        | TLBI.Vaa _ _ _ upper vpn last => affects_va upper vpn last fe
        | TLBI.Ipa _ _ _ _ => False
        end.
      Instance Decision_affects (tlbi : TLBI.t) (fe : FE.t):
        Decision (affects tlbi fe).
      Proof. unfold_decide. Defined.

      (** Decide if TLBI instruction affects a non-VHE [Regime_EL2] entry.
          [Regime_EL2] has no ASID and only lower-VA entries ([upper = false]). *)
      Definition affects_el2 (tlbi : TLBI.t) (fe : FE.t) : Prop :=
        match tlbi with
        | TLBI.All _ _ => True
        | TLBI.Va _ _ _ _ _ vpn last => affects_va false vpn last fe
        | TLBI.Vaa _ _ _ _ vpn last => affects_va false vpn last fe
        | _ => False
        end.
      Instance Decision_affects_el2 (tlbi : TLBI.t) (fe : FE.t) :
        Decision (affects_el2 tlbi fe).
      Proof. unfold_decide. Defined.

      (** Decide if TLBI instruction affects a Stage-2 entry ([tlbi-affects_s2]) *)
      Definition affects_s2 (tlbi : TLBI.t) (fe2 : FE.t) : Prop :=
        match tlbi with
        | TLBI.All _ _ => True
        | TLBI.Vmall TLBI.S12 _ vmid => FE.asid fe2 = Some vmid
        | TLBI.Ipa _ vmid ipn last =>
            FE.asid fe2 = Some vmid ∧ affects_va false ipn last fe2
        | _ => False
        end.
      Instance Decision_affects_s2 (tlbi : TLBI.t) (fe2 : FE.t) :
        Decision (affects_s2 tlbi fe2).
      Proof. unfold_decide. Defined.

      Definition affects_comb_va (vmid : bv 16) (upper : bool) (vpn : pn)
          (last : bool) (fe1 : CombFE.t) : Prop :=
        CombFE.vmid fe1 = vmid ∧
        CombFE.upper fe1 = upper ∧
        vpn_prefix (CombFE.lvl fe1) vpn = CombFE.vap fe1 ∧
        (if last then CombFE.is_s1_leaf fe1 else True).
      Instance Decision_affects_comb_va vmid upper vpn last fe1 :
        Decision (affects_comb_va vmid upper vpn last fe1).
      Proof. unfold_decide. Defined.

      (** Decide if TLBI instruction affects a combined Stage-1+2 entry
          ([tlbi-affects_s1]). Crucially, [TLBI.Ipa] does NOT affect [combtlb]. *)
      Definition affects_comb (tlbi : TLBI.t) (fe1 : CombFE.t) : Prop :=
        match tlbi with
        | TLBI.All _ _ => True
        | TLBI.Vmall _ _ vmid => CombFE.vmid fe1 = vmid
        | TLBI.Asid _ _ vmid asid =>
            CombFE.vmid fe1 = vmid ∧ CombFE.asid fe1 = Some asid
        | TLBI.Va _ _ vmid asid upper vpn last =>
            (CombFE.asid fe1 = None ∨ CombFE.asid fe1 = Some asid) ∧
            affects_comb_va vmid upper vpn last fe1
        | TLBI.Vaa _ _ vmid upper vpn last =>
            affects_comb_va vmid upper vpn last fe1
        | TLBI.Ipa _ _ _ _ => False
        end.
      Instance Decision_affects_comb (tlbi : TLBI.t) (fe1 : CombFE.t) :
        Decision (affects_comb tlbi fe1).
      Proof. unfold_decide. Defined.

      (** Updates the TLB for the TLBI that is present at [time] based on the
          provided context roots. Dispatches exclusively to the target regime's
          sub-TLBs so invalidations never leak across regimes. *)
      Definition fill_tlbi
          (s1_roots s2_roots el2_roots el20_roots : list StageTLB.root)
          (tlbi : TLBI.t) : tlb_mon () :=
        let tlbi_tid := TLBI.tid tlbi in
        match TLBI.regime tlbi with
        | Regime_EL10 =>
            let inv_comb fe evs :=
              if decide (affects_comb tlbi fe) then
                if evs is [] then [] else (Entry.Tlbi tlbi_tid, time) :: evs
              else evs in
            m ← mget mode;
            match m with
            | Mode_None => mret ()
            | Mode_S1Only =>
                run_stage s1 (λ present,
                  StageTLB.invalidate_tlbi imem mem present time s1_roots
                    tlbi_tid (TLBI.last tlbi) (affects tlbi))
            | Mode_S2Only =>
                run_stage s2 (λ present,
                  StageTLB.invalidate_tlbi imem mem present time s2_roots
                    tlbi_tid (TLBI.last tlbi) (affects_s2 tlbi))
            | Mode_S1S2 =>
                run_stage s2 (λ present,
                  StageTLB.invalidate_tlbi imem mem present time s2_roots
                    tlbi_tid (TLBI.last tlbi) (affects_s2 tlbi));;
                mset combtlb (CombTLB.map_fe inv_comb);;
                fill_comb_at s1_roots s2_roots
            end
        | Regime_EL2 =>
            run_stage el2 (λ present,
              StageTLB.invalidate_tlbi imem mem present time el2_roots
                tlbi_tid (TLBI.last tlbi) (affects_el2 tlbi))
        | Regime_EL20 =>
            run_stage el20 (λ present,
              StageTLB.invalidate_tlbi imem mem present time el20_roots
                tlbi_tid (TLBI.last tlbi) (affects tlbi))
        | _ => mthrow "Unsupported TLBI regime"
        end.

      (** Updates the TLB for the event that is present at [time] based on the
          provided context roots. This assumes that [ev] is indeed the event
          that happened at [time]. *)
      Definition fill_event
          (s1_roots s2_roots el2_roots el20_roots : list StageTLB.root)
          (ev : Ev.t) : tlb_mon () :=
        match ev with
        | Ev.Msg msg => fill_write s1_roots s2_roots el2_roots el20_roots msg
        | Ev.Tlbi tlbi recipient _ =>
            if decide (tid = recipient) then
              fill_tlbi s1_roots s2_roots el2_roots el20_roots tlbi
            else mret ()
        end.

      (** Activate newly added roots at [time]. *)
      Definition fill_roots_added
          (added_s1 added_s2 added_el2 added_el20 post_s1 post_s2 : list StageTLB.root) :
          tlb_mon () :=
        m ← mget mode;
        (match m with
         | Mode_None => mret ()
         | Mode_S1Only =>
             if is_emptyb added_s1 then mret ()
             else run_stage s1 (λ present, StageTLB.fill_from_roots imem mem present time added_s1)
         | Mode_S2Only =>
             if is_emptyb added_s2 then mret ()
             else run_stage s2 (λ present, StageTLB.fill_from_roots imem mem present time added_s2)
         | Mode_S1S2 =>
             (if is_emptyb added_s2 then mret ()
              else run_stage s2 (λ present, StageTLB.fill_from_roots imem mem present time added_s2));;
             if is_emptyb added_s1 && is_emptyb added_s2 then mret ()
             else fill_comb_at post_s1 post_s2
         end);;
        (if is_emptyb added_el2 then mret ()
         else run_stage el2 (λ present, StageTLB.fill_from_roots imem mem present time added_el2));;
        (if is_emptyb added_el20 then mret ()
         else run_stage el20 (λ present, StageTLB.fill_from_roots imem mem present time added_el20)).
    End TLBFillTime.

    (** *** TLB filling top-level *)
    (** This provides the top-level TLB functions. Whenever a TLB-relevant event
        happens, the TLB must be updated with these functions. *)

    (** Load [tmin..tmax], activating roots after the event at their timestamp.
        Assumes the TLB is loaded up to [tmin] excluded and [length mem = tmax]. *)
    Fixpoint fill_from_btw
        (s1_roots s2_roots el2_roots el20_roots : list (StageTLB.root * nat))
        (tmin tmax : nat) (mem : Memory.t) : tlb_mon () :=
      if decide (tmax < tmin) then mret () else
      if tmax is S ntmax then
        if mem is ev :: nmem then
          let active_s1 := filter (λ '(_, time), time < tmax) s1_roots in
          let added_s1 := filter (λ '(_, time), time = tmax) s1_roots in
          let active_s2 := filter (λ '(_, time), time < tmax) s2_roots in
          let added_s2 := filter (λ '(_, time), time = tmax) s2_roots in
          let active_el2 := filter (λ '(_, time), time < tmax) el2_roots in
          let added_el2 := filter (λ '(_, time), time = tmax) el2_roots in
          let active_el20 := filter (λ '(_, time), time < tmax) el20_roots in
          let added_el20 := filter (λ '(_, time), time = tmax) el20_roots in
          fill_from_btw active_s1 active_s2 active_el2 active_el20 tmin ntmax nmem;;
          fill_event tmax active_s1.*1 active_s2.*1 active_el2.*1 active_el20.*1 ev;;
          if (is_emptyb added_s1 && is_emptyb added_s2 &&
              is_emptyb added_el2 && is_emptyb added_el20) then mret ()
          else
            fill_roots_added tmax added_s1.*1 added_s2.*1 added_el2.*1 added_el20.*1
              ((added_s1 ++ active_s1).*1) ((added_s2 ++ active_s2).*1)
        else mthrow "fill_from_btw: Invalid precondition"
      else mthrow "fill_from_btw: Invalid precondition".

    (** Load from [time] to the end of memory.
        Assumes the TLB is loaded up to [time] excluded. *)
    Definition fill_from
        (s1_roots s2_roots el2_roots el20_roots : list (StageTLB.root * nat))
        (time : nat) : tlb_mon () :=
      fill_from_btw s1_roots s2_roots el2_roots el20_roots time (length mem) mem.

    (** Rolls back to how the TLB was just after processing memory event [time] *)
    Definition roll_back (time : nat) : tlb_mon () :=
      run_stage s1 (λ _, StageTLB.roll_back time);;
      run_stage s2 (λ _, StageTLB.roll_back time);;
      mset combtlb (CombTLB.map_fe (λ _, filter (λ '(_, evtime), evtime ≤ time)));;
      run_stage el2 (λ _, StageTLB.roll_back time);;
      run_stage el20 (λ _, StageTLB.roll_back time).

    Definition asid_roots_of_ttbrs (time : nat)
        (ttbrs : option (bv 64 * option (bv 64))) : list (StageTLB.root * nat) :=
      if ttbrs is Some (ttbr0, ttbr1) then
        let asid := bv_extract 48 16 ttbr0 in
        if ttbr1 is Some ttbr1
        then [((asid, ttbr0, false), time); ((asid, ttbr1, true), time)]
        else [((asid, ttbr0, false), time)]
      else [].

    (** Applies the effect of a CSE to the TLB, with the post-CSE values of
        Stage-1 EL1&0, Stage-2 VTTBR, EL2, and EL2&0 TTBRs. *)
    Definition fill_cse (time : nat)
        (s1_ttbrs : option (bv 64 * option (bv 64)))
        (s2_vttbr : option (bv 64))
        (el2_ttbr0 : option (bv 64))
        (el20_ttbrs : option (bv 64 * option (bv 64))) : tlb_mon () :=
      roll_back time;;
      let s1_roots' := asid_roots_of_ttbrs time s1_ttbrs in
      let s2_roots' :=
        if s2_vttbr is Some vttbr then
          [((bv_extract 48 16 vttbr, vttbr, false), time)]
        else [] in
      let el2_roots' :=
        if el2_ttbr0 is Some ttbr0 then [((bv_0 16, ttbr0, false), time)] else [] in
      let el20_roots' := asid_roots_of_ttbrs time el20_ttbrs in
      msetv (StageTLB.roots ∘ s1) s1_roots';;
      msetv (StageTLB.roots ∘ s2) s2_roots';;
      msetv (StageTLB.roots ∘ el2) el2_roots';;
      msetv (StageTLB.roots ∘ el20) el20_roots';;
      fill_from s1_roots' s2_roots' el2_roots' el20_roots' (S time).

    Definition fill_after_root_add
        (added_s1 added_s2 added_el2 added_el20 : list StageTLB.root)
        (time : nat) : tlb_mon () :=
      sr1 ← mget (StageTLB.roots ∘ s1);
      sr2 ← mget (StageTLB.roots ∘ s2);
      sel2 ← mget (StageTLB.roots ∘ el2);
      sel20 ← mget (StageTLB.roots ∘ el20);
      let cur_s1 := filter (λ '(_, t), t ≤ time) sr1 in
      let cur_s2 := filter (λ '(_, t), t ≤ time) sr2 in
      fill_roots_added time added_s1 added_s2 added_el2 added_el20 cur_s1.*1 cur_s2.*1;;
      fill_from sr1 sr2 sel2 sel20 (S time).

    (** Adds a new Stage-1 EL1&0 root context to the TLB at time [time]. *)
    Definition fill_asid_root (asid_root : StageTLB.root) (time : nat) :
        tlb_mon () :=
      roll_back time;;
      mset (StageTLB.roots ∘ s1) ((asid_root, time)::.);;
      fill_after_root_add [asid_root] [] [] [] time.

    (** Adds a new Stage-2 root context to the TLB at time [time]. *)
    Definition fill_vmid_root (vmid : bv 16) (val_vttbr : bv 64) (time : nat) :
        tlb_mon () :=
      let s2_root : StageTLB.root := (vmid, val_vttbr, false) in
      roll_back time;;
      mset (StageTLB.roots ∘ s2) ((s2_root, time)::.);;
      fill_after_root_add [] [s2_root] [] [] time.

    (** Adds a new non-VHE EL2 root context to the TLB at time [time]. *)
    Definition fill_el2_root (val_ttbr0 : bv 64) (time : nat) : tlb_mon () :=
      let el2_root : StageTLB.root := (bv_0 16, val_ttbr0, false) in
      roll_back time;;
      mset (StageTLB.roots ∘ el2) ((el2_root, time)::.);;
      fill_after_root_add [] [] [el2_root] [] time.

    (** Adds a new VHE EL2&0 root context to the TLB at time [time]. *)
    Definition fill_el20_root (asid_root : StageTLB.root) (time : nat) :
        tlb_mon () :=
      roll_back time;;
      mset (StageTLB.roots ∘ el20) ((asid_root, time)::.);;
      fill_after_root_add [] [] [] [asid_root] time.

    (** Adds a new event at the end of memory. This is called whenever a promise
        is made. *)
    Definition fill_promise (ev : Ev.t) : tlb_mon () :=
      sr1 ← mget (StageTLB.roots ∘ s1);
      sr2 ← mget (StageTLB.roots ∘ s2);
      sel2 ← mget (StageTLB.roots ∘ el2);
      sel20 ← mget (StageTLB.roots ∘ el20);
      fill_event (length mem) sr1.*1 sr2.*1 sel2.*1 sel20.*1 ev.

  End TLBFill.


  (** ** TLB initialisation *)

  (** Get the ETS value from the initial register map *)
  Definition get_ets (iregs : registerMap) : result string N :=
    mmfr1 ← othrow "ETS is indicated in the ID_AA64MMFR1_EL1 register value" $
      reg_lookup ID_AA64MMFR1_EL1 iregs;
    mmfr1 |> bv_extract 36 4 |> bv_unsigned |> Z.to_N |> mret.

  (** Collect initial Stage-1 EL1&0 roots from [iregs]. If [allow_missing] is
      true and [TTBR0_EL1] is absent, returns an empty root list. *)
  Definition init_asid_roots (iregs : registerMap) (allow_missing : bool) :
      result string (list (StageTLB.root * nat)) :=
    if reg_lookup TTBR0_EL1 iregs is Some ttbr0 then
      tcr_val ← othrow "TCR_EL1 is not set" $ reg_lookup TCR_EL1 iregs;
      guard_or "TCR_EL1.A1 = 1 is not supported" (bv_extract 22 1 tcr_val = 0%bv);;
      let asid := bv_extract 48 16 ttbr0 in
      (** If TTBR1_EL1 doesn't exist, we just don't use the upper address space,
          in the same way that if a PTE is missing we don't load it. If an upper
          VA is used the model will crash saying there is no entry for that VA. *)
      if reg_lookup TTBR1_EL1 iregs is Some ttbr1
      then mret [((asid, ttbr0, false), 0%nat); ((asid, ttbr1, true), 0%nat)]
      else mret [((asid, ttbr0, false), 0%nat)]
    else if allow_missing then mret []
    else mthrow "TTBR0_EL1 not set".

  (** Collect the initial Stage-2 root from [VTTBR_EL2] in [iregs]. *)
  Definition init_vmid_roots (iregs : registerMap) :
      result string (list (StageTLB.root * nat)) :=
    vttbr ← othrow "VTTBR_EL2 not set" $ reg_lookup VTTBR_EL2 iregs;
    mret [((bv_extract 48 16 vttbr, vttbr, false), 0%nat)].

  (** Collect initial non-VHE [Regime_EL2] root from [TTBR0_EL2]. *)
  Definition init_el2_roots (iregs : registerMap) (allow_missing : bool) :
      result string (list (StageTLB.root * nat)) :=
    if reg_lookup TTBR0_EL2 iregs is Some ttbr0 then
      Ok [((bv_0 16, ttbr0, false), 0%nat)]
    else if allow_missing then Ok []
    else Error "TTBR0_EL2 not set".

  (** Collect initial VHE [Regime_EL20] roots from [TTBR0_EL2] and optional
      [TTBR1_EL2], checking [TCR_EL2.A1 = 0]. *)
  Definition init_el20_roots (iregs : registerMap) (allow_missing : bool) :
      result string (list (StageTLB.root * nat)) :=
    if reg_lookup TTBR0_EL2 iregs is Some ttbr0 then
      tcr_val ← othrow "TCR_EL2 is not set" $ reg_lookup TCR_EL2 iregs;
      guard_or "TCR_EL2.A1 = 1 is not supported" (bv_extract 22 1 tcr_val = 0%bv);;
      let asid := bv_extract 48 16 ttbr0 in
      if reg_lookup TTBR1_EL2 iregs is Some ttbr1
      then mret [((asid, ttbr0, false), 0%nat); ((asid, ttbr1, true), 0%nat)]
      else mret [((asid, ttbr0, false), 0%nat)]
    else if allow_missing then mret []
    else mthrow "TTBR0_EL2 not set".

  (** Returns an initial TLB value for an initial state, populating only the
      enabled sub-TLBs ([s1]/[s2]/[combtlb] per EL1&0 mode, plus [el2]/[el20])
      and leaving unused sub-TLBs empty. *)
  Definition init (tid : nat) (imem : memoryMap) (iregs : registerMap)
      (s1_enabled s2_enabled el2_enabled e2h allow_missing_s1 : bool) :
      result string t :=
    ets ← get_ets iregs;
    let present := get_pte_present imem in
    el2 ←
      (if el2_enabled && negb e2h then
         el2_roots ← init_el2_roots iregs false;
         StageTLB.init imem present false el2_roots
       else mret (StageTLB.empty false []));
    el20 ←
      (if el2_enabled && e2h then
         el20_roots ← init_el20_roots iregs false;
         StageTLB.init imem present true el20_roots
       else mret (StageTLB.empty true []));
    match s1_enabled, s2_enabled with
    | true, false =>
        ar ← init_asid_roots iregs allow_missing_s1;
        s1 ← StageTLB.init imem present true ar;
        mret (make Mode_S1Only s1 (StageTLB.empty false []) CombTLB.init el2 el20 present ets)
    | false, true =>
        vr ← init_vmid_roots iregs;
        s2 ← StageTLB.init imem present false vr;
        mret (make Mode_S2Only (StageTLB.empty true []) s2 CombTLB.init el2 el20 present ets)
    | true, true =>
        vr ← init_vmid_roots iregs;
        ar ← init_asid_roots iregs allow_missing_s1;
        s2 ← StageTLB.init imem present false vr;
        make Mode_S1S2 (StageTLB.empty true ar) s2 CombTLB.init el2 el20 present ets
        |> fill_comb_at imem [] 0 ar.*1 vr.*1 |$> fst
    | false, false =>
        mret (make Mode_None (StageTLB.empty true []) (StageTLB.empty false []) CombTLB.init el2 el20 present ets)
    end.


  (** ** TLB lookup *)

  Definition sub_tlb (regime : Regime) (tlb : TLB.t) : result string StageTLB.t :=
    match regime with
    | Regime_EL10 => mret tlb.(s1)
    | Regime_EL2 => mret tlb.(el2)
    | Regime_EL20 => mret tlb.(el20)
    | _ => mthrow "Unsupported translation regime"
    end.

  (** Lookup all entries reachable from the target regime's sub-TLB or
      walk-caches that are either global (if applicable) or tagged with [asid].
      Does not return level-0 invalid PTEs as they are not reachable from the TLB. *)
  Definition lookup (tid : nat) (imem : memoryMap) (mem : Memory.t)
      (tlb : TLB.t) (regime : Regime) (ifetch upper : bool) (vpn : pn)
      (tmin_ok tmin_unc tmax : nat) (asid : bv 16) :
      result string (list Result.t) :=
    stlb ← sub_tlb regime tlb;
    StageTLB.lookup tid imem mem stlb ifetch upper vpn asid
      tmin_ok tmin_unc tmax.

  (** Lookup all Stage-2 entries reachable from the Stage-2 sub-TLB for [ipn]
      under [vmid]. *)
  Definition lookup_s2 (tid : nat) (imem : memoryMap) (mem : Memory.t)
      (tlb : TLB.t) (ifetch : bool) (vmid : bv 16) (ipn : pn)
      (tmin_ok tmin_unc tmax : nat) : list Result.t :=
    StageTLB.lookup_s2 tid imem mem tlb.(s2) ifetch vmid ipn
      tmin_ok tmin_unc tmax.

  (** *** Two-stage combined lookup ([s1] in VMStage2) *)
  Section CombLookup.
    Context (tid : nat) (imem : memoryMap) (mem : Memory.t).
    Context (tlb : TLB.t) (ifetch : bool).
    Context (accdesc : AccessDescriptor) (upper : bool) (vpn : pn)
            (vmid asid : bv 16) (vttbrs : list (bv 64 * view)).

    Definition get_comb_fes : list (CombFE.t * Entry.events) :=
      let keys :=
        map (λ lvl, S1Key.make lvl upper vmid None (vpn_prefix lvl vpn)) [1; 2; 3]%fin ++
        map (λ lvl, S1Key.make lvl upper vmid (Some asid) (vpn_prefix lvl vpn)) (enum Level) in
      keys |> map (CombTLB.get_fe tlb.(combtlb)) |> List.concat.

    (** Dispatch on [CombFE.tail_s2 fe1] for a Stage-2 target [target_ipa_pn]:
        handles uncacheable S2 L0/L1-L3 faults uniformly, delegating the
        matching S2-leaf case to [on_s2_leaf]. *)
    Definition comb_tail_lookup (fe1 : CombFE.t) (events : Entry.events)
        (s2rs ptes_prefix : list (bv 64)) (target_ipa_pn : pn)
        (tmin_unc tmax : nat)
        (on_s2_leaf : FE.t → list (bv 64) → list (bv 64) → list Result.t) :
        list Result.t :=
      let s1_root := Some (CombFE.ttbr fe1) in
      match CombFE.tail_s2 fe1 with
      | None =>
          (* Case 5: Stage-2 L0 uncacheable fault *)
          vttbrs |> map (λ '(vttbr, vv),
            get_uncacheable_results tid imem mem ifetch s1_root (s2rs ++ [vttbr]) ptes_prefix
              events (ttbr_root_table vttbr) 0%fin target_ipa_pn (tmin_unc ⊔ vv) tmax)
          |> List.concat
      | Some fe2 =>
          let s2rs' := s2rs ++ [FE.ttbr fe2] in
          let path' := ptes_prefix ++ FE.ptes fe2 in
          if decide (FE.is_table fe2) then
            (* Case 4: Stage-2 L1-L3 uncacheable fault *)
            if decide (vpn_prefix (FE.lvl fe2) target_ipa_pn = FE.va fe2) then
              if child_lvl (FE.lvl fe2) is Some clvl then
                get_uncacheable_results tid imem mem ifetch s1_root s2rs' path'
                  events (FE.next_table fe2) clvl target_ipa_pn tmin_unc tmax
              else []
            else []
          else if decide (FE.is_leaf fe2 ∧
                          vpn_prefix (FE.lvl fe2) target_ipa_pn = FE.va fe2) then
            on_s2_leaf fe2 s2rs' path'
          else []
      end.

    Definition get_result_from_comb_FE (fe1 : CombFE.t) (events : Entry.events)
        (tmin_ok tmin_unc tmax : nat) : list Result.t :=
      let '(s2rs, ptes_prefix) := CombFE.flatten_steps fe1 in
      let s1_root := Some (CombFE.ttbr fe1) in
      let s1_lvl := CombFE.lvl fe1 in
      let pte1 := CombFE.pte fe1 in
      if negb (CombFE.steps_permit accdesc (CombFE.steps fe1)) then
        (* Case 1b: Stage-1 permission fault (table or leaf). Emit once from
           the [tail_s2 = None] entry at the first denying Stage-1 step. *)
        if (CombFE.tail_s2 fe1 =? None) &&
           CombFE.steps_permit accdesc (removelast (CombFE.steps fe1)) then
          get_results_from_events tid ifetch s1_root s2rs ptes_prefix events tmin_ok tmax None
        else []
      else if decide (CombFE.is_s1_leaf fe1) then
        let ipa_out_pn := leaf_output_pn s1_lvl pte1 vpn in
        comb_tail_lookup fe1 events s2rs ptes_prefix ipa_out_pn tmin_unc tmax
          (λ _ s2rs' path',
            (* Case 1: Complete combined entry (success or final S2 perm fault) *)
            get_results_from_events tid ifetch s1_root s2rs' path' events tmin_ok tmax None)
      else if decide (CombFE.is_s1_table fe1) then
        if child_lvl s1_lvl is Some s1_next_lvl then
          let target_ipa_pn := next_table pte1 in
          comb_tail_lookup fe1 events s2rs ptes_prefix target_ipa_pn tmin_unc tmax
            (λ fe2 s2rs' path',
              if decide (s2_allow_read (FE.pte fe2)) then
                (* Case 3: Stage-1 L1-L3 uncacheable fault *)
                let table_pa_pn :=
                  leaf_output_pn (FE.lvl fe2) (FE.pte fe2) target_ipa_pn in
                get_uncacheable_results tid imem mem ifetch s1_root s2rs' path'
                  events table_pa_pn s1_next_lvl vpn tmin_unc tmax
              else
                (* Case 2: Stage-2 permission fault during Stage-1 walk (s2fs1walk) *)
                get_results_from_events tid ifetch s1_root s2rs' path' events tmin_ok tmax None)
        else []
      else [].

    (** Stage-1 L0 root-table faults routed via [s2]:
        - partial [s2] table walk -> S2 L1-L3 [s2fs1walk] fault
        - complete unreadable [s2] leaf -> S2 [s2fs1walk] permission fault
        - complete readable [s2] leaf -> S1 L0 uncacheable fault *)
    Definition lookup_s1_root (s1_ttbr : bv 64) (tmin_ok tmin_unc tmax : nat) :
        list Result.t :=
      let root_ipa := ttbr_root_table s1_ttbr in
      let s1_root := Some s1_ttbr in
      StageTLB.lookup_s2_with tid imem mem tlb.(s2) ifetch s1_root vmid root_ipa
        tmin_unc tmax (λ fe2 events,
        if decide (s2_allow_read (FE.pte fe2)) then
          let table_pa_pn := leaf_output_pn (FE.lvl fe2) (FE.pte fe2) root_ipa in
          get_uncacheable_results tid imem mem ifetch s1_root [FE.ttbr fe2] (FE.ptes fe2)
            events table_pa_pn 0%fin vpn tmin_unc tmax
        else
          get_results_from_events tid ifetch s1_root [FE.ttbr fe2] (FE.ptes fe2)
            events tmin_ok tmax None).

    Definition lookup_s1s2 (s1_ttbrs : list (bv 64 * view))
        (tmin_ok tmin_unc tmax : nat) : list Result.t :=
      let from_comb :=
        get_comb_fes
        |> map (λ '(fe1, events), get_result_from_comb_FE fe1 events tmin_ok tmin_unc tmax)
        |> List.concat in
      let from_root :=
        s1_ttbrs
        |> map (λ '(s1_ttbr, vs1),
            lookup_s1_root s1_ttbr (tmin_ok ⊔ vs1) (tmin_unc ⊔ vs1) tmax)
        |> List.concat in
      from_comb ++ from_root.
  End CombLookup.

End TLB.
Export (hints) TLB.

Module VATLB := TLB.VATLB.
Module StageTLB := TLB.StageTLB.
Module CombTLB := TLB.CombTLB.


(** * The thread state *)

(** ** Local events *)

(** The model works by tracking local event that affect the system register
context such as system register write and CSE in a per-thread event list *)

(** A system register write event *)
Module WSReg.
  Record t :=
    make {
        sreg : reg;
        val : reg_type sreg;
        view : nat
      }.

  Definition to_val_view_if (sr : reg) (wsreg : t) : option (reg_type sr * nat) :=
    if decide (wsreg.(sreg) = sr) is left eq
    then Some $ (ctrans eq wsreg.(val), wsreg.(view))
    else None.

  #[global] Instance eta : Settable _ := settable! make <sreg;val;view>.
End WSReg.

(** The local events that are tracked per-thread *)
Module LEv.
  Inductive t :=
  | Cse (t : nat)
  | Wsreg (wsreg : WSReg.t).

  Definition get_cse (lev : t) : option view :=
    match lev with
    | Cse t => Some t
    | _ => None
    end.

  Definition get_wsreg (lev : t) : option WSReg.t :=
    match lev with
    | Wsreg wsreg => Some wsreg
    | _ => None
    end.
End LEv.
Coercion LEv.Wsreg : WSReg.t >-> LEv.t.

(** Re-using the User mode model databank types *)
Module FwdItem := UMPromising.FwdItem.
Module XclItem := UMPromising.XclItem.

(** ** The thread state definition *)

Module TState.
  Record t :=
    make {
        (* The promises that this thread must fullfil
           Is must be ordered with oldest promises at the bottom of the list *)
        prom_wr : list view;
        prom_tlbi : list view;

        (* registers values and views. System(relaxed) registers are not
           modified in the [regs] field directly, but instead accumulate changes *)
        regs : dmap reg (λ reg, reg_type reg * view)%type;
        levs : list LEv.t;

        (* Per-byte coherence views *)
        coh : gmap address view;
        (* Per-regime/VMID/ASID/page-offset translation coherence views. *)
        tcoh : gmap (Regime * bv 16 * bv 16 * bv 12)%type view;

        vrd : view; (* The maximum output view of a read  *)
        vwr : view; (* The maximum output view of a write  *)
        vdmbst : view; (* The maximum output view of a dmb st  *)
        vdmb : view; (* The maximum output view of a dmb ld or dmb sy  *)
        vdsb : view; (* The maximum output view of a dsb  *)
        vspec : view; (* The maximum output view of speculative operation. *)
        vcse : view; (* The maximum output view of an Context Synchronization Event *)
        vtlbi_self : view; (* The maximum output view of a TLBI for this thread *)
        vtlbi_other : view; (* The maximum output view of a TLBI broadcasted to other threads *)
        vmsr : view; (* The maximum output view of an MSR *)
        vacq : view; (* The maximum output view of an acquire access *)
        vrel : view; (* The maximum output view of an release access *)

        (* Per-byte forwarding bank *)
        fwdb : gmap address FwdItem.t;

        (* The latest load-exclusive, if its matching store-exclusive has not
           run yet. *)
        xclb : option XclItem.t;

        (* The number of DSB SY-type barriers executed so far (in any domain).
           This is an optimisation-only field: it tags the TLBIs, so that the
           promise filter can recognise commuting TLBIs. It has no effect on
           the semantics, outside the filter *)
        dsb_epoch : nat;

        (* The TLB structure. This is for caching purposes. The TLB can be
           functionally computed from the regitsers (regs + levs) and memory
           state. [None] is when translation is disabled *)
        tlb : option TLB.t;
      }.

  #[global] Instance eta : Settable _ :=
    settable! make <prom_wr; prom_tlbi;regs;levs;coh;tcoh;vrd;vwr;vdmbst;vdmb;vdsb;
                    vspec;vcse;vtlbi_self;vtlbi_other;vmsr;vacq;vrel;fwdb;xclb;
                    dsb_epoch;tlb>.

  Definition init (tid : nat) (imem : memoryMap) (iregs : registerMap) :=
    el ← othrow "CurrentEL is not set" $ reg_lookup CurrentEL iregs;
    guard_or "EL 3 unsupported" (bv_unsigned el ≤ 2)%Z;;
    let at_el2 := (bv_unsigned el =? 2)%Z in
    let hcr := default 0%bv (reg_lookup HCR_EL2 iregs) in
    let e2h := (bv_extract 34 1 hcr =? 1%bv) in
    let tge := (bv_extract 27 1 hcr =? 1%bv) in
    let allow_missing_el1 := at_el2 || (e2h && tge) in
    sctlr1 ←
      (if reg_lookup SCTLR_EL1 iregs is Some v then mret v
       else if allow_missing_el1 then mret (0%bv : bv 64)
       else mthrow "SCTLR_EL1 is not set");
    let sctlr2 := default 0%bv (reg_lookup SCTLR_EL2 iregs) in
    let s1_enabled := (bv_extract 0 1 sctlr1 =? 1%bv) in
    let s2_enabled := (bv_extract 0 1 hcr =? 1%bv) && negb tge in
    let el2_enabled := (bv_extract 0 1 sctlr2 =? 1%bv) in
    tlb ← (if s1_enabled || s2_enabled || el2_enabled then
            TLB.init tid imem iregs s1_enabled s2_enabled el2_enabled e2h allow_missing_el1
            |$> Some
          else mret None);
    (* TODO check other system register values?*)
    mret
    ({|
      prom_wr := [];
      prom_tlbi := [];
      regs := dmap_map (λ _ v, (v, 0%nat)) iregs;
      levs := []; (* latest event at the top of the list *)
      coh := ∅;
      tcoh := ∅;
      vrd := 0;
      vwr := 0;
      vdmbst := 0;
      vdmb := 0;
      vdsb := 0;
      vspec := 0;
      vcse := 0;
      vtlbi_self := 0;
      vtlbi_other := 0;
      vmsr := 0;
      vacq := 0;
      vrel := 0;
      fwdb := ∅;
      xclb := None;
      dsb_epoch := 0;
      tlb := tlb;
    |})%nat.

  Definition run_tlb (tlb_upd : stateT TLB.t (result string) ()) (ts : t) :
      result string t :=
    if ts.(tlb) is Some otlb then
      ntlb ← tlb_upd otlb |$> fst;
      mret (setv tlb (Some ntlb) ts)
    else mret ts.

  Definition lev_cur (ts : t) := length ts.(levs).

  (** Lower bound on the view of any new write or TLBI this thread can make:
      the max of all views that order both writes and TLBIs *)
  Definition min_new_prom_view (ts : t) : view :=
    ts.(vdsb) ⊔ ts.(vspec) ⊔ ts.(vcse).

  Section SysRegReadLev.
    Context (regs : dmap reg (λ reg, reg_type reg * view)%type).
    Context (sreg : reg).

    (** Do a direct system register read: Return the last value written *)
    Fixpoint read_sreg_direct_lev (lev : list LEv.t) :
        option (reg_type sreg * view) :=
      if lev is ev :: tl then
        if ev is LEv.Wsreg wsreg then
          if WSReg.to_val_view_if sreg wsreg is Some vlvw then Some vlvw
          else read_sreg_direct_lev tl
        else read_sreg_direct_lev tl
      else if dmap_lookup sreg regs is Some vv then Some vv
      else (., 0%nat) <$> default_reg_val sreg.

    (** Do an indirect system register read: Return the last CSE synchronised value
        plus all the value written since that last CSE. *)
    Fixpoint read_sreg_indirect_lev (lev : list LEv.t) :
        option (list (reg_type sreg * view)) :=
      if lev is ev :: tl then
        if ev is LEv.Wsreg wsreg then
          rest ← read_sreg_indirect_lev tl;
          if WSReg.to_val_view_if sreg wsreg is Some vlvw then
            Some (vlvw :: rest)
          else Some rest
        else (* CSE *) read_sreg_direct_lev tl |$> (λ x, [x])
      else if dmap_lookup sreg regs is Some vv then Some [vv]
      else (λ v, [(v, 0%nat)]) <$> default_reg_val sreg.
    End SysRegReadLev.

  (** Do a direct system register read: Return the last value written *)
  Definition read_sreg_direct (ts : t) (sreg : reg) :=
    read_sreg_direct_lev ts.(regs) sreg ts.(levs).

  (** Do an indirect system register read: Return the last CSE synchronised value
      plus all the value written since that last CSE. *)
  Definition read_sreg_indirect (ts : t) (sreg : reg) :=
    read_sreg_indirect_lev ts.(regs) sreg ts.(levs).

  (** Read uniformly a register of any kind, defaulting absent EL2 control
      registers via [default_reg_val] for backward compatibility. *)
  Definition read_reg (ts : t) (r : reg) : option (reg_type r * view) :=
    if bool_decide (r ∈ relaxed_regs) then
      read_sreg_direct ts r
    else if dmap_lookup r ts.(regs) is Some vv then Some vv
    else (., 0%nat) <$> default_reg_val r.

  (** Extract a plain register map from the thread state without views. *)
  Definition reg_map (ts : t) : registerMap :=
    dmap_map
      (λ r rv,
        if bool_decide (r ∈ relaxed_regs)
        then from_option fst rv.1 (read_sreg_direct ts r)
        else rv.1)
      ts.(regs).

  (** Extract the PC from the thread state, without rebuilding a full register
      map. This is used to decide if a thread has terminated on every step *)
  Definition pc (ts : t) : option (reg_type pc_reg) :=
    fst <$> dmap_lookup pc_reg ts.(regs).

  Lemma pc_reg_map (ts : t) : pc ts = reg_lookup pc_reg (reg_map ts).
  Proof. unfold pc, reg_map, reg_lookup. by rewrite dmap_lookup_map. Qed.

  (** Sets the value of a register *)
  Definition set_reg (reg : reg) (rv : reg_type reg * view) (ts : t) : option t :=
    if decide (is_Some (dmap_lookup reg ts.(regs))) then
      Some $ set regs (dmap_insert reg rv) ts
    else None.

  (** Add a system register write event to the local event list *)
  Definition add_wsreg (tid : nat) (imem : memoryMap) (mem : Memory.t)
      (sreg : reg) (val : reg_type sreg) (v : view) (ts : t) :
    result string t :=
    let wsreg := WSReg.make sreg val v in
    let s1_enabled :=
      let sctlr1 := default 0%bv (fst <$> read_reg ts SCTLR_EL1) in
      bv_extract 0 1 sctlr1 =? 1%bv in
    let el2_sctlrs :=
      default [(0%bv, 0%nat)] (read_sreg_indirect ts SCTLR_EL2)
      |> filter (λ '(s, _), bv_extract 0 1 s =? 1%bv) in
    let hcrs := default [(0%bv, 0%nat)] (read_sreg_indirect ts HCR_EL2) in
    let fill_el2_ttbr0 (ttbr0 : bv 64) (v0 : view) (e2h : bool) :
        stateT TLB.t (result string) () :=
      if e2h then
        let asid := bv_extract 48 16 ttbr0 in
        TLB.fill_el20_root tid imem mem (asid, ttbr0, false) v0;;
        let ttbr1s := default [] (read_sreg_indirect ts TTBR1_EL2) in
        for (ttbr1, v1) in ttbr1s do
          TLB.fill_el20_root tid imem mem (asid, ttbr1, true) (v0 ⊔ v1)
        end;;
        mret ()
      else
        TLB.fill_el2_root tid imem mem ttbr0 v0 in
    ts ←
      run_tlb
        ( match sreg return reg_type sreg → stateT TLB.t (result string) () with
          | TTBR0_EL1 =>
              λ val,
              if s1_enabled then
                let asid := bv_extract 48 16 val in
                TLB.fill_asid_root tid imem mem (asid, val, false) v;;
                let ttbr1s := default [] (read_sreg_indirect ts TTBR1_EL1) in
                for (ttbr1, v1) in ttbr1s do
                  TLB.fill_asid_root tid imem mem (asid, ttbr1, true) (v ⊔ v1)
                end;;
                mret ()
              else mret ()
          | TTBR1_EL1 =>
              λ val,
              if s1_enabled then
                ttbr0s ←
                  othrow "Can't read TTBR0_EL1" $
                    read_sreg_indirect ts TTBR0_EL1;
                for (ttbr0, v0) in ttbr0s do
                  let v := v ⊔ v0 in
                  TLB.fill_asid_root tid imem mem (bv_extract 48 16 ttbr0, val, true) v
                end;;
                mret ()
              else mret ()
          | VTTBR_EL2 =>
              λ val,
              let vmid := bv_extract 48 16 val in
              TLB.fill_vmid_root tid imem mem vmid val v
          | TTBR0_EL2 =>
              λ val,
              for (_, vs) in el2_sctlrs do
                for (hcr, vh) in hcrs do
                  fill_el2_ttbr0 val (v ⊔ vs ⊔ vh) (bv_extract 34 1 hcr =? 1%bv)
                end;;
                mret ()
              end;;
              mret ()
          | TTBR1_EL2 =>
              λ val,
              for (_, vs) in el2_sctlrs do
                for (hcr, vh) in hcrs do
                  if bv_extract 34 1 hcr =? 1%bv then
                    let ttbr0s := default [] (read_sreg_indirect ts TTBR0_EL2) in
                    for (ttbr0, v0) in ttbr0s do
                      TLB.fill_el20_root tid imem mem
                        (bv_extract 48 16 ttbr0, val, true) (v ⊔ vs ⊔ vh ⊔ v0)
                    end;;
                    mret ()
                  else mret ()
                end;;
                mret ()
              end;;
              mret ()
          | HCR_EL2 =>
              λ val,
              let e2h := bv_extract 34 1 val =? 1%bv in
              let ttbr0s := default [] (read_sreg_indirect ts TTBR0_EL2) in
              for (_, vs) in el2_sctlrs do
                for (ttbr0, v0) in ttbr0s do
                  fill_el2_ttbr0 ttbr0 (v ⊔ vs ⊔ v0) e2h
                end;;
                mret ()
              end;;
              mret ()
          | SCTLR_EL2 =>
              λ val,
              if bv_extract 0 1 val =? 1%bv then
                let ttbr0s := default [] (read_sreg_indirect ts TTBR0_EL2) in
                for (hcr, vh) in hcrs do
                  let e2h := bv_extract 34 1 hcr =? 1%bv in
                  for (ttbr0, v0) in ttbr0s do
                    fill_el2_ttbr0 ttbr0 (v ⊔ vh ⊔ v0) e2h
                  end;;
                  mret ()
                end;;
                mret ()
              else mret ()
          | TCR_EL2 =>
              λ val,
              guard_or' "TCR_EL2.A1 = 1 is not supported" (bv_extract 22 1 val = 0%bv)
          | _ => λ _, mret ()
         end val) ts;
    ts |> set levs ((LEv.Wsreg wsreg)::.) |> mret (M := result string).

  (** Returns the minimum coherence flag for a range of addresses. *)
  Definition min_cohs (addrs : list address) (ts : t) : nat :=
    if addrs is addr :: tl then
      foldl (λ res addr, min res $ ts.(coh) !!! addr) (ts.(coh) !!! addr) tl
    else 0%nat.

  (** Sets the coherence view of a byte address *)
  Definition set_coh (a : address) (v : view) : t → t :=
    set coh (insert a v).

  (** Updates the coherence view of a byte address *)
  Definition update_coh (a : address) (v : view) (ts : t) : t :=
    set_coh a (max v (ts.(coh) !!! a)) ts.

  (** Updates the coherence view for a list of (address, view) pairs. *)
  Definition update_cohs (avs : list (address * view)) (ts : t) : t :=
    foldr (λ '(a, v), update_coh a v) ts avs.

  (** Max coherence view across a range of byte addresses *)
  Definition max_cohs (addrs : list address) (ts : t) : view :=
    foldr max 0%nat (map (λ a, ts.(coh) !!! a) addrs).

  Definition va_page_offsets (va : bv 64) (size : N) : list (bv 12) :=
    map (λ n, bv_extract 0 12 (va `+Z` (Z.of_N n))%bv) (seqN 0 size).

  Definition get_tcoh (regime : Regime) (vmid asid : bv 16) (page_offset : bv 12) (ts : t) : view :=
    ts.(tcoh) !!! (regime, vmid, asid, page_offset).

  Definition update_tcoh (regime : Regime) (vmid asid : bv 16) (page_offset : bv 12) (v : view) (ts : t) : t :=
    set tcoh
      (partial_alter (λ ov, Some (max v (default 0 ov)))
        (regime, vmid, asid, page_offset)) ts.

  Definition update_tcohs (regime : Regime) (vmid asid : bv 16) (page_offsets : list (bv 12)) (v : view) (ts : t) : t :=
    foldr (λ page_offset, update_tcoh regime vmid asid page_offset v) ts page_offsets.

  Definition tcohs_before_inv_time (regime : Regime) (vmid asid : bv 16) (page_offsets : list (bv 12))
      (inv_time : option nat) (ts : t) : Prop :=
    match inv_time with
    | Some inv_t => ∀ page_offset ∈ page_offsets, (get_tcoh regime vmid asid page_offset ts < inv_t)%nat
    | None => True
    end.
  #[global] Instance Decision_tcohs_before_inv_time regime vmid asid page_offsets inv_time ts :
    Decision (tcohs_before_inv_time regime vmid asid page_offsets inv_time ts).
  Proof. unfold_decide. Defined.

  (** Updates the forwarding bank for an address. *)
  Definition set_fwdb (addr : address) (fi : FwdItem.t) : t → t :=
    set fwdb (insert addr fi).

  (** Sets the forwarding bank for every byte address in a write range. The size
      of [data] should be [8 * (length addrs)] *)
  Definition set_fwdbs (addrs : list address) `(data : bv n)
      (time : nat) (vdata : view) (xcl_view : option view) (ts : t) : t :=
    let bytes := data |> bv_to_bytes 8 in
    foldl (λ ts '(a, byte), set_fwdb a (FwdItem.make time vdata byte xcl_view) ts)
      ts (zip addrs bytes).

  (** Set the exclusive bank to the footprint of the latest load exclusive. *)
  Definition set_xclb (time : nat) (addr : address) (size : N)
      (vpost : view) : t → t :=
    setv xclb (Some (XclItem.make time addr size vpost)).

  (** Clears the exclusive bank, to mark a store exclusive *)
  Definition clear_xclb : t → t := setv xclb None.

  (** Updates a view that from the state, by taking the max of new value and
      the current value.

      For example `update rmax vnew t` does t.rmax ← max t.rmax vnew *)
  Definition update (acc : t → view) {_: Setter acc}
             (v : view) : t → t :=
    set acc (max v).

  (** Updates two view in the same way as update. Purely for convenience *)
  Definition update2 (acc1 acc2 : t → view) {_: Setter acc1} {_: Setter acc2}
             (v : view) : t → t :=
    (update acc1 v) ∘ (update acc2 v).

  (** Add a promise to the write promise set *)
  Definition promise_write (v : view) : t → t := set prom_wr (v ::.).

  (** Add a promise to the TLBI promise set *)
  Definition promise_tlbi (v : view) : t → t := set prom_tlbi (v ::.).

  Definition process_event (tid : nat) (imem : memoryMap) (mem : Memory.t)
      (ev : Ev.t) : t → result string t :=
    run_tlb (TLB.fill_promise tid imem mem ev).

  Definition emit_promise (tid : nat) (imem : memoryMap) (mem : Memory.t)
      (ev : Ev.t) (ts : t) : result string t :=
    let ts :=
      if bool_decide (Ev.tid ev = tid) then
        if ev is Ev.Msg _ then promise_write (length mem) ts
        else promise_tlbi (length mem) ts
      else ts in
    process_event tid imem mem ev ts.

  (** Check that all pending promises are after the given view *)
  Definition no_promises_until (v : view) (ts : t) : Prop :=
    ∀ p ∈ ts.(prom_wr) ++ ts.(prom_tlbi), (v < p)%nat.
  #[global] Instance Decision_no_promises_until (v : view) (ts : t) :
    Decision (no_promises_until v ts).
  Proof. unfold_decide. Defined.

  (** Check that all pending write promises are after the given view *)
  Definition no_write_promises_until (v : view) (ts : t) : Prop :=
    ∀ p ∈ ts.(prom_wr),(v < p)%nat.
  #[global] Instance Decision_no_write_promises_until (v : view) (ts : t) :
    Decision (no_write_promises_until v ts).
  Proof. unfold_decide. Defined.

  (** Compute the minimum of all pending promises *)
  Definition min_promise (vmax_t : view) (ts : t) : view :=
    foldr (λ p v, min v p) (vmax_t + 1) (ts.(prom_wr) ++ ts.(prom_tlbi)).

  (** Compute all the timestamps a CSE could happen at, this is inefficient but
      hard to optimize *)
  Definition cse_candidates
      (vpre vmax_t : view) (ts : t) : list view :=
    seq vpre (min_promise vmax_t ts - vpre).

  (** Perform a context synchronization event *)
  Definition cse (imem : memoryMap) (mem : Memory.t) (tid : nat) (v : view)
    (ts : t) : result string t :=
    let ts := ts |> update vcse v |> set levs (LEv.Cse v ::.) in
    ts ← run_tlb (
        mret ();; (* Just to delay the computation if not running *)
        m ← mget TLB.mode;
        let sctlr1 := default 0%bv (fst <$> read_reg ts SCTLR_EL1) in
        let s1_opt :=
          if bv_extract 0 1 sctlr1 =? 1%bv then
            ttbr0 ← read_sreg_direct ts TTBR0_EL1;
            Some (ttbr0.1, read_sreg_direct ts TTBR1_EL1 |$> fst)
          else None in
        let sctlr2 := default 0%bv (fst <$> read_sreg_direct ts SCTLR_EL2) in
        let hcr := default 0%bv (fst <$> read_sreg_direct ts HCR_EL2) in
        let el2_enabled := bv_extract 0 1 sctlr2 =? 1%bv in
        let e2h := bv_extract 34 1 hcr =? 1%bv in
        let el2_opt :=
          if el2_enabled && negb e2h then
            fst <$> read_sreg_direct ts TTBR0_EL2
          else None in
        let el20_opt :=
          if el2_enabled && e2h then
            ttbr0 ← read_sreg_direct ts TTBR0_EL2;
            Some (ttbr0.1, read_sreg_direct ts TTBR1_EL2 |$> fst)
          else None in
        match m with
        | TLB.Mode_None =>
            TLB.fill_cse tid imem mem v None None el2_opt el20_opt
        | TLB.Mode_S1Only =>
            TLB.fill_cse tid imem mem v s1_opt None el2_opt el20_opt
        | TLB.Mode_S2Only | TLB.Mode_S1S2 =>
            vttbr ← othrow "Can't read VTTBR_EL2" $ read_sreg_direct ts VTTBR_EL2;
            TLB.fill_cse tid imem mem v
              (if decide (m = TLB.Mode_S1S2) then s1_opt else None)
              (Some vttbr.1) el2_opt el20_opt
        end) ts;
    mret ts.

  (** Lookup the single-stage TLB for [vpn] in [regime]. For ASID-tagged regimes,
      only global entries and non-global entries tagged with [asid] are
      considered. [ttbr0] is the TTBR0 value already read by the instruction,
      its view is assumed to be included in [tmin_ok] and [tmin_unc]. *)
  Definition tlb_lookup (tid : nat) (imem : memoryMap) (mem : Memory.t) (ts : t)
      (regime : Regime) (ifetch upper : bool) (vpn : pn) (asid : bv 16)
      (ttbr0 : bv 64) (tmin_ok tmin_unc tmax : nat) :
    result string (list TLB.Result.t) :=
    tlb ← othrow "TLB lookup, but translation disabled" $ ts.(tlb);
    from_tlb ← TLB.lookup tid imem mem tlb regime ifetch upper vpn tmin_ok tmin_unc tmax asid;
    (* Still missing invalid lookups from root, those do not go through the TLB *)
    from_lvl0_inv ←
    ( if decide (tmin_unc ≤ tmax) then
        ttbrs ←
          (if upper then
            match regime with
            | Regime_EL10 =>
                othrow "Can't read TTBR1_EL1, but using negative addresses" $
                  read_sreg_indirect ts TTBR1_EL1 : result string (list (bv 64 * view))
            | Regime_EL20 =>
                othrow "Can't read TTBR1_EL2, but using negative addresses" $
                  read_sreg_indirect ts TTBR1_EL2 : result string (list (bv 64 * view))
            | _ => mthrow "Upper VA range not supported in this regime"
            end
          else mret [(ttbr0, 0)]);
        let lvl0_index := vpn_level_index 0%fin vpn in
        for (ttbr, vttbr) in ttbrs do
          let pte_addr := index_table (ttbr_root_table ttbr) lvl0_index in
          let tmin := tmin_unc ⊔ vttbr in
          ptes ← Memory.read_all_pte pte_addr imem mem tmin tmax;
          ptes
          |> filter (λ '(pte, _), ¬ is_tlb_fillable 0%fin pte)
          |> map (λ '(pte, vpte), TLB.Result.make (Some ttbr) [] [pte] (tmin ⊔ vpte) tmax None)
          |> mret
        end |$> List.concat
      else mret []);
    mret (TLB.Result.merge (from_tlb ++ from_lvl0_inv)).

  Definition active_vttbrs (ts : t) (vmid : bv 16) (vttbr : bv 64) : list (bv 64 * view) :=
    let matched :=
      default [(vttbr, 0%nat)] (read_sreg_indirect ts VTTBR_EL2)
      |> filter (λ '(r, _), bv_extract 48 16 r = vmid) in
    if matched is [] then [(vttbr, 0%nat)] else matched.

  Definition read_lvl0_inv_s2 (imem : memoryMap) (mem : Memory.t)
      (s1_root : option (bv 64)) (vttbr : bv 64) (ipa_pn : pn)
      (tmin tmax : nat) : list TLB.Result.t :=
    if decide (tmax < tmin) then [] else
    let pa := index_table (ttbr_root_table vttbr) (vpn_level_index 0%fin ipa_pn) in
    if Memory.read_all_pte pa imem mem tmin tmax is Ok ptes then
      ptes
      |> filter (λ '(pte, _), ¬ is_tlb_fillable 0%fin pte)
      |> map (λ '(pte, vpte),
          TLB.Result.make s1_root [vttbr] [pte] (tmin ⊔ vpte) tmax None)
    else [].

  (** Lookup the Stage-2-only TLB for [ipn] under [vmid]. *)
  Definition tlb_lookup_s2 (tid : nat) (imem : memoryMap) (mem : Memory.t) (ts : t)
      (ifetch : bool) (ipn : pn) (vmid : bv 16) (vttbr : bv 64)
      (tmin_ok tmin_unc tmax : nat) :
    result string (list TLB.Result.t) :=
    tlb ←@{result string} othrow "TLB lookup, but translation disabled" $ ts.(tlb);
    let from_tlb := TLB.lookup_s2 tid imem mem tlb ifetch vmid ipn tmin_ok tmin_unc tmax in
    let from_lvl0_inv :=
      if decide (tmin_unc ≤ tmax) then
        active_vttbrs ts vmid vttbr
        |> map (λ '(r, vr), read_lvl0_inv_s2 imem mem None r ipn (tmin_unc ⊔ vr) tmax)
        |> List.concat
      else [] in
    mret (TLB.Result.merge (from_tlb ++ from_lvl0_inv)).

  (** Lookup the two-stage combined TLB for [vpn] under [(vmid, asid)]. *)
  Definition tlb_lookup_s1s2 (tid : nat) (imem : memoryMap) (mem : Memory.t) (ts : t)
      (ifetch : bool) (accdesc : AccessDescriptor) (upper : bool) (vpn : pn)
      (vmid asid : bv 16) (ttbr0 vttbr : bv 64)
      (tmin_ok tmin_unc tmax : nat) :
    result string (list TLB.Result.t) :=
    tlb ←@{result string} othrow "TLB lookup, but translation disabled" $ ts.(tlb);
    s1_ttbrs ←@{result string}
      (if upper then
        othrow "Can't read TTBR1_EL1, but using negative addresses" $
          read_sreg_indirect ts TTBR1_EL1
      else Ok [(ttbr0, 0%nat)]);
    let vttbrs := active_vttbrs ts vmid vttbr in
    let from_tlb :=
      TLB.lookup_s1s2 tid imem mem tlb ifetch accdesc upper vpn vmid asid vttbrs
        s1_ttbrs tmin_ok tmin_unc tmax in
    (* Case 6: Stage-2 L0 invalid fault on the Stage-1 L0 root table itself *)
    let from_s2_root_inv :=
      if decide (tmin_unc ≤ tmax) then
        s1_ttbrs |> map (λ '(s1_ttbr, vs1),
          let s1_root_ipa := ttbr_root_table s1_ttbr in
          vttbrs |> map (λ '(s2_vttbr, vs2),
            read_lvl0_inv_s2 imem mem (Some s1_ttbr) s2_vttbr s1_root_ipa
              (tmin_unc ⊔ vs1 ⊔ vs2) tmax) |> List.concat)
        |> List.concat
      else [] in
    Ok (TLB.Result.merge (from_tlb ++ from_s2_root_inv)).

  Definition ets2 (ts : t) : bool :=
    if ts.(tlb) is Some tlb then bool_decide (2 ≤ tlb.(TLB.ets))%N else false.
  Definition ets3 (ts : t) : bool :=
    if ts.(tlb) is Some tlb then bool_decide (3 ≤ tlb.(TLB.ets))%N else false.
End TState.


(** * Instruction semantics *)

(** ** IIS definition *)

(** Intra instruction state for propagating views inside an instruction *)
Module IIS.

  (* Translation Results *)
  Module TransRes.
    Record t :=
      make {
          trans_start : nat;
          trans_end : nat;
          s1_root : option {ttbr : reg & reg_type ttbr};
          s2_roots : list (bv 64);
          remaining : list (bv 64)
        }.

    Definition pop (tres : t): result string (t * bv 64) :=
      if tres.(remaining) is h :: tl then mret (setv remaining tl tres, h)
      else mthrow "Couldn't pop the next PTE: error in translation assumptions".

    Definition pop_s2_root (tres : t) : result string (t * bv 64) :=
      if tres.(s2_roots) is h :: tl then mret (setv s2_roots tl tres, h)
      else mthrow "Couldn't pop the next VTTBR_EL2 root: error in translation assumptions".
  End TransRes.

  Record t :=
    make {
        strict : view;
        (* The translations results of the latest translation *)
        trs : option TransRes.t;
        inv_time : option nat;
        rmw_read : option (nat * bool);
        (* Values chosen for relaxed system registers read indirectly by this
           instruction, so that all reads of a register agree *)
        sreg_reads : dmap reg (λ reg, reg_type reg * view)%type
      }.

  Definition init : t := make 0 None None None ∅.

  (** Add a new view to the IIS *)
  Definition add (v : view) (iis : t) : t :=
    iis |> set strict (max v).

  Definition set_trs (tres : TransRes.t) :=
    setv trs (Some tres).

  Definition set_inv_time (ti_opt : option nat) :=
    setv inv_time ti_opt.

  (** Record the value chosen for an indirect system register read *)
  Definition add_sreg_read (r : reg) (vv : reg_type r * view) :=
    set sreg_reads (dmap_insert r vv).

End IIS.

Definition view_if := UMPromising.view_if.

Section RunOutcome.
  Context (n_threads tid : nat) (imem : memoryMap).
  Notation prom_mon := (Exec.t (PPState.t TState.t Ev.t IIS.t) string).


(** ** Register semantics *)

Definition read_sreg_indirect (reg : reg) (racc : reg_acc) :
    Exec.t (TState.t * IIS.t) string (reg_type reg * view) :=
  (* All indirect reads of a register within an instruction must agree *)
  iis ← mget snd;
  if dmap_lookup reg iis.(IIS.sreg_reads) is Some vv then mret vv
  else
    ts ← mget fst;
    valvs ← othrow
            ("Register " ++ pretty reg ++ " unmapped on indirect read")%string
            $ TState.read_sreg_indirect ts reg;
    vv ← mchoosel valvs;
    mset snd $ IIS.add_sreg_read reg vv;;
    mret vv.

Definition run_reg_general_read (reg : reg) (racc : reg_acc) :
    Exec.t (TState.t * IIS.t) string (reg_type reg * view) :=
  ts ← mget fst;
  if decide (reg ∈ relaxed_regs) then
    if decide (is_Some racc)
      then othrow
            ("Register " ++ pretty reg ++ " unmapped on direct read")%string
            $ TState.read_sreg_direct ts reg
    else read_sreg_indirect reg racc
  else
    othrow
      ("Register " ++ pretty reg ++ " unmapped; cannot read")%string
      $ TState.read_reg ts reg.

Definition run_reg_trans_read (reg : reg) (racc : reg_acc)
      (trs : IIS.TransRes.t) :
    Exec.t (TState.t * IIS.t) string (reg_type reg * view) :=
  guard_or "Register read during the translation should be implicit"
    (¬ (is_Some racc));;
  if decide ((VTTBR_EL2 : Arch.reg) = reg) is left eq then
    '(ntrs, vttbr) ← mlift $ IIS.TransRes.pop_s2_root trs;
    msetv (IIS.trs ∘ snd) (Some ntrs);;
    mret (ctrans eq (vttbr : reg_type VTTBR_EL2), 0%nat)
  else if (root ← trs.(IIS.TransRes.s1_root);
           if decide (root.T1 = reg) is left eq then Some (ctrans eq root.T2) else None)
       is Some val then
    mret (val, 0%nat)
  else
    ts ← mget fst;
    guard_or ("The register should be strict: " ++ pretty reg)%string (reg ∈ strict_regs);;
    othrow
      ("Register " ++ pretty reg ++ " unmapped; cannot read")%string
      $ TState.read_reg ts reg.

(** Run a RegRead outcome.
    Returns the register value based on the type of register and the access type. *)
Definition run_reg_read (reg : reg) (racc : reg_acc) :
    Exec.t (TState.t * IIS.t) string (reg_type reg) :=
  '(val, view) ←
    (* Check if the register is read during the translation *)
    iis ← mget snd;
    if iis.(IIS.trs) is Some trs then
      run_reg_trans_read reg racc trs
    else
      run_reg_general_read reg racc;
  mset snd $ IIS.add view;;
  mret val.

(** Run a RegWrite outcome.
    Updates the thread state using a register value *)
Definition run_reg_write (reg : reg) (racc : reg_acc) (val : reg_type reg) :
    prom_mon () :=
  guard_or
    ("Cannot write to unknown register " ++ pretty reg)%string
    (¬(is_reg_unknown reg));;
  iis ← mget PPState.iis;
  ts ← mget PPState.state;
  mem ← mget PPState.mem;
  let vreg := IIS.strict iis in
  match racc with
  | Some _ =>
      (* Direct system-register writes are MSRs. *)
      let vpre := ts.(TState.vcse) ⊔ ts.(TState.vspec) ⊔ ts.(TState.vdsb) in
      vpost ←
        if decide (reg ∈ relaxed_regs) then
          '(_, view) ← othrow
                        ("Register " ++ pretty reg ++ " unmapped on direct read")%string
                        $ TState.read_sreg_direct ts reg;

          let vpost := vreg ⊔ vpre ⊔ view in
          nts ← mlift $ TState.add_wsreg tid imem mem reg val vpost ts;
          msetv PPState.state nts;;
          mret vpost
        else if decide (reg ∈ strict_regs) then
          let vpost := vreg ⊔ vpre in
          nts ← othrow
                  ("Register " ++ pretty reg ++ " unmapped; cannot write")%string
                  $ TState.set_reg reg (val, vpost) ts;
          msetv PPState.state nts;;
          mret vpost
        else
          mthrow ("Cannot write register " ++ pretty reg ++
                  " with direct system-register access")%string;
      mset PPState.state $ TState.update TState.vmsr vpost;;
      mset PPState.iis $ IIS.add vpost
  | None =>
      if reg =? pc_reg then
        guard_discard (TState.no_promises_until vreg ts);;
        mset PPState.state $ TState.update TState.vspec vreg;;
        ts ← mget PPState.state;
        nts ← othrow
                ("Register " ++ pretty reg ++ " unmapped; cannot write")%string
                $ TState.set_reg reg (val, 0%nat) ts;
        msetv PPState.state nts
      else if decide (reg ∈ strict_regs) then
        nts ← othrow
                ("Register " ++ pretty reg ++ " unmapped; cannot write")%string
                $ TState.set_reg reg (val, vreg) ts;
        msetv PPState.state nts
      else
        mthrow ("Cannot write relaxed register " ++ pretty reg ++
                " without direct system-register access")%string
  end.


(** ** Memory semantics *)

(** Reads an instruction from initial memory.  Returns the [size]-byte
    instruction word as a [bv (8 * size)] formed by concatenating the
    bytes in [addr_range addr size]. Fails if [size] is not 4, or
    if any byte in the range has been overwritten by a later write. *)
Definition read_imem (addr : address) (mem : Memory.t) : Exec.res string (bv 32) :=
  bytes ← mlift $ Memory.read_initial addr 4 imem mem;
  mret (bv_of_bytes 32 bytes).

(** Performs a multi-byte explicit memory read. This involves multiple steps:
    - Computing the minimum view
    - Reading main memory at all interesting timestamps with [Memory.read_all]
    - Applying forwarding ([read_fwd])
    - Do a coherence check
    - Do an translation invalidation check (about [invalidation_time])
    - Update all the views that should be updated
    - If exclusive, set the exclusive bank
    - If atomic RMW, remember this read for the matching write *)
Definition read_mem_explicit (addr : address) (size : N) (macc : mem_acc) :
    prom_mon (bv (8 * size)) :=
  ts ← mget PPState.state;
  vaddr ← mget (IIS.strict ∘ PPState.iis);
  guard_discard (TState.no_promises_until vaddr ts);;
  let addrs := addr_range addr size in
  let vbob := ts.(TState.vdmb) ⊔ ts.(TState.vdsb)
              ⊔ ts.(TState.vcse) ⊔ ts.(TState.vacq)
                (* Strong Acquire loads are ordered after Release stores *)
              ⊔ view_if (is_rel_acq_rcsc macc) ts.(TState.vrel) in
  let vcoh := TState.min_cohs addrs ts in
  let vpre := vaddr ⊔ vbob in
  mem ← mget PPState.mem;
  candidates ← mlift $ Memory.read_all addr size imem mem (vpre ⊔ vcoh);
  candidate ← mchoosel candidates;
  let tread := max_list_with snd candidate in
  (* Record every atomic RMW read so the later write can check atomicity and
     apply acquire ordering. *)
  ( if is_atomic_rmw macc
    then msetv (IIS.rmw_read ∘ PPState.iis) (Some (tread, is_rel_acq macc))
    else mret ());;
  (* per-byte (value, view, write-timestamp) after forwarding *)
  let fwd_bytes :=
    map (λ '(addr, (byte, twrite)),
        UMPromising.read_fwd ts.(TState.fwdb) macc tread addr
        |> default (byte, tread, twrite)) $
      zip addrs candidate in

  let bytes := fwd_bytes.*1.*1 in
  let read_views := fwd_bytes.*1.*2 in
  let twrites := fwd_bytes.*2 in
  (* Per-byte coherence: each byte's twrite ≥ that byte's coh view. *)
  guard_discard (∀ '(a,t) ∈ zip addrs twrites, (ts.(TState.coh) !!! a ≤ t)%nat);;
  let res := bv_of_bytes (8 * size) bytes in
  let vreads := foldr max 0%nat read_views in
  let vpost := vpre ⊔ vreads in
  (* Check that the explicit access is done before the translation becomes invalid *)
  inv_time ← mget (IIS.inv_time ∘ PPState.iis);
  guard_discard' (if inv_time is Some inv_t then (vpost < inv_t)%nat else True);;
  mset PPState.state $ TState.update_cohs (zip addrs twrites);;
  mset PPState.state $ TState.update TState.vrd vpost;;
  mset PPState.state $ TState.update TState.vacq (view_if (is_rel_acq macc) vpost);;
  mset PPState.state $ TState.update TState.vspec vaddr;;
  ( if is_exclusive macc
    then mset PPState.state $ TState.set_xclb tread addr size vpost
    else mret ());;
  mset PPState.iis $ IIS.add vpost;;
  mret res.

(** Read a PTE from the TLB entry selected at translation start *)
Definition read_pte : prom_mon (bv 64) :=
  tres_opt ← mget (IIS.trs ∘ PPState.iis);
  tres ← othrow "TTW read before translation start" tres_opt;
  '(ntres, val) ← mlift (IIS.TransRes.pop tres);
  msetv (IIS.trs ∘ PPState.iis) (Some ntres);;
  mret val.

(** Performs a memory write for a thread [tid] at [addr]:

    - First attempt to fulfill an existing promises, or add a new one otherwise
    - Compute the minimum view of the write
    - Discard if the write is not compatible with that view or coherence checks
    - Discard if the write is supposed to be atomic, but other writes intervened
    - Update all the views that should be updated
    - Set the forwarding bank
    - If a new promise was added, return its minimum view, otherwise [None] *)
Definition write_mem (addr : address) (size : N) (macc : mem_acc)
    (data : bv (8 * size)) :
    Exec.t (PPState.t TState.t Ev.t IIS.t) string (option view) :=
  let msg := Msg.make tid addr size data in
  let is_release := is_rel_acq macc in
  let addrs := addr_range addr size in
  ts ← mget PPState.state;
  mem ← mget PPState.mem;
  '(time, new_promise) ←
    match Memory.fulfill msg (TState.prom_wr ts) mem with
    | Some time => mret (time, false)
    | None =>
      let ev := Ev.Msg msg in
      time ← Exec.liftSt PPState.mem $ Memory.promise ev;
      mem ← mget PPState.mem;
      nts ← mlift $ TState.process_event tid imem mem ev ts;
      msetv PPState.state nts;;
      mret (time, true)
    end;
  '(read_acquire : bool) ←
    (if is_atomic_rmw macc then
      rmw_read_opt ← mget (IIS.rmw_read ∘ PPState.iis);
      '(tread, read_acquire) ← othrow "RMW write without a read" rmw_read_opt;
      guard_discard' (Memory.exclusive tid addr size tread time mem);;
      msetv (IIS.rmw_read ∘ PPState.iis) None;;
      mret read_acquire
    else mret false);
  let vbob :=
    ts.(TState.vdmbst) ⊔ ts.(TState.vdmb) ⊔ ts.(TState.vdsb)
    ⊔ ts.(TState.vcse) ⊔ ts.(TState.vacq)
    ⊔ view_if is_release (ts.(TState.vrd) ⊔ ts.(TState.vwr)) in
  vdata ← mget (IIS.strict ∘ PPState.iis);
  let vpre := vdata ⊔ ts.(TState.vspec) ⊔ vbob in
  guard_discard (vpre < time ∧ ∀ a ∈ addrs, ts.(TState.coh) !!! a < time)%nat;;
  (* Check that the explicit access is done before the translation becomes invalid *)
  inv_time ← mget (IIS.inv_time ∘ PPState.iis);
  guard_discard' (if inv_time is Some inv_t then (time < inv_t)%nat else True);;
  mset (TState.prom_wr ∘ PPState.state) $ filter (λ t, t ≠ time);;
  mset PPState.state $ TState.update_cohs (map (., time) addrs);;
  mset PPState.state $ TState.update TState.vwr time;;
  mset PPState.state $ TState.update TState.vrel (view_if is_release time);;
  (* Advance the acquire view to the write timestamp so later operations are ordered after the full RMW. *)
  ( if (is_atomic_rmw macc && is_rel_acq macc && read_acquire)
    then mset PPState.state $ TState.update TState.vacq time
    else mret ());;

  fwd_xcl_view ← if is_exclusive macc then
      match TState.xclb ts with
      | None => mdiscard
      | Some xcl =>
        mset PPState.state $ TState.clear_xclb;;
        if decide (addr = xcl.(XclItem.addr) ∧ size = xcl.(XclItem.size)) then
          guard_discard'
            (Memory.exclusive tid addr size xcl.(XclItem.time) time mem);;
          mret (Some xcl.(XclItem.view))
        else
          (* PA/size mismatch fails the exclusive-monitor check; STXR failure is no-write. *)
          mdiscard
      end
    else mret None;

  mset PPState.state $ TState.set_fwdbs addrs data time vdata fwd_xcl_view;;
  mret (if (new_promise : bool) then Some vpre else None).


(** ** Barrier semantics *)

(** Perform a Context Synchronization Event (CSE).

    CSEs occur at ISB instructions, exception taking, and exception returns.
    They ensure that all prior context-changing operations (MSR writes) are
    observed before subsequent instruction fetch and execution.

    Non-deterministically chooses a view between the current dependencies
    and [vmax_t], then updates [vcse] and adds a CSE marker to the local
    event list. *)
Definition run_cse (vmax_t : view) : prom_mon () :=
  ts ← mget PPState.state;
  mem ← mget PPState.mem;
  iis ← mget PPState.iis;
  let v := ts.(TState.vspec) ⊔ ts.(TState.vcse)
            ⊔ ts.(TState.vdsb) ⊔ ts.(TState.vmsr) in
  let vpre := IIS.strict iis ⊔ v in
  guard_discard (TState.no_promises_until vpre ts);;
  vpost ← mchoosel $ TState.cse_candidates vpre vmax_t ts;
  nts ← mlift $ TState.cse imem mem tid vpost ts;
  msetv PPState.state nts;;
  mset PPState.iis $ IIS.add vpost.

(** Execute a barrier instruction (DMB, DSB, or ISB).

    Barriers enforce ordering between memory accesses by updating view
    state. The specific semantics depend on the barrier type:
    - DMB: Orders loads/stores without waiting for completion.
    - DSB: Stronger ordering, waits for prior operations to complete.
    - ISB: Context synchronization, handled via [run_cse]. *)
Definition run_barrier (barrier : barrier) (vmax_t : view) : prom_mon () :=
  ts ← mget PPState.state;
  match barrier with
  | Barrier_DMB dmb => (* dmb *)
      match dmb.(DxB_types) with
      | MBReqTypes_All (* dmb sy *) =>
          let vpost :=
            ts.(TState.vrd) ⊔ ts.(TState.vwr)
            ⊔ ts.(TState.vcse) ⊔ ts.(TState.vdsb)
          in
          guard_discard (TState.no_write_promises_until vpost ts);;
          mset PPState.state $ TState.update TState.vdmb vpost;;
          mset PPState.iis $ IIS.add vpost
      | MBReqTypes_Reads (* dmb ld *) =>
          let vpost := ts.(TState.vrd) ⊔ ts.(TState.vcse) ⊔ ts.(TState.vdsb) in
          guard_discard (TState.no_write_promises_until vpost ts);;
          mset PPState.state $ TState.update TState.vdmb vpost;;
          mset PPState.iis $ IIS.add vpost
      | MBReqTypes_Writes (* dmb st *) =>
          let vpost := ts.(TState.vwr) ⊔ ts.(TState.vcse) ⊔ ts.(TState.vdsb) in
          guard_discard (TState.no_write_promises_until vpost ts);;
          mset PPState.state $ TState.update TState.vdmbst vpost;;
          mset PPState.iis $ IIS.add vpost
      end
  | Barrier_DSB dsb => (* dsb *)
      match dsb.(DxB_types) with
      | MBReqTypes_All (* dsb sy *) =>
          let vtlbi :=
            if decide (dsb.(DxB_domain) = MBReqDomain_Nonshareable)
            then ts.(TState.vtlbi_self)
            else ts.(TState.vtlbi_self) ⊔ ts.(TState.vtlbi_other)
          in
          let vpost :=
            ts.(TState.vrd) ⊔ ts.(TState.vwr)
            ⊔ ts.(TState.vdmb) ⊔ ts.(TState.vdmbst)
            ⊔ ts.(TState.vcse) ⊔ ts.(TState.vdsb) ⊔ vtlbi
          in
          guard_discard (TState.no_promises_until vpost ts);;
          mset PPState.state $ TState.update TState.vdsb vpost;;
          mset (TState.dsb_epoch ∘ PPState.state) S;;
          mset PPState.iis $ IIS.add vpost
      | MBReqTypes_Reads (* dsb ld *) =>
          let vpost := ts.(TState.vrd) ⊔ ts.(TState.vcse) ⊔ ts.(TState.vdsb) in
          guard_discard (TState.no_write_promises_until vpost ts);;
          mset PPState.state $ TState.update TState.vdsb vpost;;
          mset PPState.iis $ IIS.add vpost
      | MBReqTypes_Writes (* dsb st *) =>
          let vpost := ts.(TState.vwr) ⊔ ts.(TState.vcse) ⊔ ts.(TState.vdsb) in
          guard_discard (TState.no_write_promises_until vpost ts);;
          mset PPState.state $ TState.update TState.vdsb vpost;;
          mset PPState.iis $ IIS.add vpost
      end
  | Barrier_ISB () => run_cse vmax_t
  | _ => mthrow "Unsupported barrier"
  end.

(** ** Translation semantics *)

(** Prepare a recipient-specific TLBI visibility event.

    TLBI effects are represented as one [Ev.Tlbi] event per recipient, so
    different threads may observe the same TLBI at different memory times.  This
    helper either fulfills a matching promised event or creates a fresh one, and
    returns its timestamp with a flag indicating whether it was newly created. *)
Definition materialize_tlbi_for_recipient
    (vpre : view) (tlbi : TLBI.t) (recipient : nat) :
    Exec.t (PPState.t TState.t Ev.t IIS.t) string (view * bool) :=
  ts ← mget PPState.state;
  let ev := Ev.Tlbi tlbi recipient ts.(TState.dsb_epoch) in
  mem ← mget PPState.mem;
  '(time, new_tlbi_event) ←
    match Memory.fulfill ev (TState.prom_tlbi ts) mem with
    | Some t => mret (t, false)
    | None =>
      time ← Exec.liftSt PPState.mem $ Memory.promise ev;
      mem ← mget PPState.mem;
      nts ← mlift $ TState.process_event tid imem mem ev ts;
      msetv PPState.state nts;;
      mret (time, true)
    end;
  guard_discard (vpre < time)%nat;;
  mset (TState.prom_tlbi ∘ PPState.state) (filter (λ t, t ≠ time));;
  mret (time, new_tlbi_event).

Definition run_tlbi (viio : view) (tlbi : TLBIInfo) : prom_mon (option view) :=
  let regime := tlbi.(TLBIInfo_rec).(TLBIRecord_regime) in
  guard_or
    "TLBIs in regimes other than EL10, EL2, or EL20 are unsupported"
    (regime = Regime_EL10 ∨ regime = Regime_EL2 ∨ regime = Regime_EL20);;
  let vmid := tlbi.(TLBIInfo_rec).(TLBIRecord_vmid) in
  let asid := tlbi.(TLBIInfo_rec).(TLBIRecord_asid) in
  let addr := tlbi.(TLBIInfo_rec).(TLBIRecord_address) in
  let last := tlbi.(TLBIInfo_rec).(TLBIRecord_level) =? TLBILevel_Last in
  let upper := bv_extract 55 1 addr =? 1%bv in
  let vpn := va_to_vpn addr in
  ts ← mget PPState.state;
  iis ← mget PPState.iis;
  (* Note: when the TLBI is VMID-scoped, sail-tiny-arm has already read
     VTTBR_EL2 via VMID_read(), so its view is already included in IIS.strict. *)
  let vpre := ts.(TState.vcse) ⊔ ts.(TState.vdsb) ⊔ ((*iio*) IIS.strict iis)
              ⊔ viio ⊔ ts.(TState.vspec) in
  '(tlbiev : TLBI.t) ←
    match tlbi.(TLBIInfo_rec).(TLBIRecord_op) with
    | TLBIOp_ALL => mret $ TLBI.All regime tid
    | TLBIOp_VMALL =>
        if decide (regime = Regime_EL10) then mret $ TLBI.Vmall TLBI.S1 tid vmid
        else mret $ TLBI.All regime tid
    | TLBIOp_VMALLS12 =>
        guard_or "TLBI VMALLS12 requires Regime_EL10" (regime = Regime_EL10);;
        mret $ TLBI.Vmall TLBI.S12 tid vmid
    | TLBIOp_ASID => mret $ TLBI.Asid regime tid vmid asid
    | TLBIOp_VAA => mret $ TLBI.Vaa regime tid vmid upper vpn last
    | TLBIOp_VA => mret $ TLBI.Va regime tid vmid asid upper vpn last
    | TLBIOp_IPAS2 =>
        guard_or "TLBI IPAS2 requires Regime_EL10" (regime = Regime_EL10);;
        guard_or "TLBI IPAS2 address out of 48-bit IPA range"
          (bv_extract 48 8 addr = 0%bv);;
        mret $ TLBI.Ipa tid vmid vpn last
    | _ => mthrow "Unsupported kind of TLBI"
    end;
  let recipients :=
    if decide (tlbi.(TLBIInfo_shareability) = Shareability_NSH)
    then [tid]
    else seq 0 n_threads
  in
  '((vself, vother), created_new_tlbi_events) ←
    foldlM (λ '((vself, vother), created_new_tlbi_events) recipient,
      '(time, is_new_tlbi_event) ←
        materialize_tlbi_for_recipient vpre tlbiev recipient;
      let vself := if decide (recipient = tid) then max vself time else vself in
      let vother := if decide (recipient = tid) then vother else max vother time in
      mret ((vself, vother), created_new_tlbi_events || is_new_tlbi_event)
    ) ((0%nat, 0%nat), false) recipients;
  let vpost := vself ⊔ vother in
  mset PPState.state $
    TState.update TState.vtlbi_other vother ∘
    TState.update TState.vtlbi_self vself;;
  mset PPState.iis $ IIS.add vpost;;
  (* [Some vpre] is an aggregate signal to the generic promise runner; the
     recipient-specific events themselves are collected from the memory delta. *)
  mret (if (created_new_tlbi_events : bool) then Some vpre else None).


(** Handle the start of an address translation.

    This is called when the architecture initiates a translation table walk.
    This will lookup the TLB to gather all possible translations

    TODO more comment *)
Definition run_trans_start (trans_start : TranslationStartInfo) : prom_mon () :=
  ts ← mget PPState.state;
  iis ← mget PPState.iis;
  mem ← mget PPState.mem;

  let accdesc := trans_start.(TranslationStartInfo_accdesc) in
  let ifetch :=
    accdesc.(AccessDescriptor_acctype) =? AccessType_IFETCH in
  let ets2 := TState.ets2 ts in
  let vpre_t := ts.(TState.vcse) ⊔ IIS.strict iis ⊔
                 (view_if (ets2 && (negb ifetch)) ts.(TState.vdsb)) in
  let vpre_inv :=
      vpre_t ⊔ view_if ets2 (ts.(TState.vwr) ⊔ ts.(TState.vrd)) in
  let vmax_t := pred (TState.min_promise (length mem) ts) in
  let vmid := trans_start.(TranslationStartInfo_vmid) in
  let asid := trans_start.(TranslationStartInfo_asid) in
  let va : bv 64 := trans_start.(TranslationStartInfo_va) in
  let size := Z.to_N trans_start.(TranslationStartInfo_size) in
  let regime := trans_start.(TranslationStartInfo_regime) in
  guard_or "Invalid regime, only EL1&0, EL2, and EL2&0 supported"
    (regime = Regime_EL10 ∨ regime = Regime_EL2 ∨ regime = Regime_EL20);;
  (* If the translation must happen after a pending promise of this thread, it
     means this execution cannot fulfill that promise, hence can be discarded *)
  guard_discard (vpre_t ≤ vmax_t);;
  tlb ← othrow "Translation started, but translation disabled" ts.(TState.tlb);

  let read_checked_ttbr (r : register_bitvector_64) (tag : bv 16) (err : string)
      : prom_mon (bv 64) :=
    '(v, _) ← Exec.liftSt (PPState.state ×× PPState.iis) $
      (read_sreg_indirect r None : Exec.t _ _ (bv 64 * view));
    guard_or err (tag = bv_extract 48 16 v);;
    mret v in
  let choose_trans_res (err : string) (reg_ttbr_opt : option reg)
      (tlb_results : list TLB.Result.t) : prom_mon (IIS.TransRes.t * option nat) :=
    guard_or err (tlb_results = [] → vmax_t < vpre_inv);;
    tlb_result ← mchoosel tlb_results;
    root ←
      if reg_ttbr_opt is Some reg_ttbr then
        val_ttbr ← othrow "Unexpected TTBR value type"
          (s1r ← tlb_result.(TLB.Result.s1_root); val_to_regval reg_ttbr s1r);
        mret (Some $ existT reg_ttbr val_ttbr)
      else mret None;
    mret (
      IIS.TransRes.make
        tlb_result.(TLB.Result.tstart)
        tlb_result.(TLB.Result.tend)
        root
        tlb_result.(TLB.Result.s2_roots)
        tlb_result.(TLB.Result.path),
      tlb_result.(TLB.Result.inv_time)) in
  let lookup_single (upper : bool) (ttbr0_reg : register_bitvector_64)
      (check_asid : bool) (tag : bv 16) : prom_mon (IIS.TransRes.t * option nat) :=
    reg_ttbr ← mlift $ root_ttbr regime upper;
    '(ttbr0, _) ← Exec.liftSt (PPState.state ×× PPState.iis) $
      (read_sreg_indirect ttbr0_reg None : Exec.t _ _ (bv 64 * view));
    (if check_asid then
       guard_or' ("Translation ASID does not match the " ++ pretty (ttbr0_reg : reg) ++ " value read")%string
         (tag = bv_extract 48 16 ttbr0)
     else mret ());;
    tlb_results ← mlift $ TState.tlb_lookup tid imem mem ts regime ifetch upper
      (va_to_vpn va) tag ttbr0 vpre_t vpre_inv vmax_t;
    choose_trans_res ("Can't translate address " ++ pretty va)%string
      (Some reg_ttbr) tlb_results in
  let empty_res := (IIS.TransRes.make vpre_t vmax_t None [] [], None) in

  trans_res ←
    match regime with
    | Regime_EL2 =>
        if is_upper_va va is Some false then
          guard_or "Non-zero ASID in Regime_EL2" (asid = 0%bv);;
          lookup_single false TTBR0_EL2 false 0%bv
        else mret empty_res
    | Regime_EL20 =>
        if is_upper_va va is Some upper then
          lookup_single upper TTBR0_EL2 true asid
        else mret empty_res
    | Regime_EL10 =>
        match tlb.(TLB.mode) with
        | TLB.Mode_None =>
            mthrow "EL1&0 translation started, but EL1&0 Stage 1 and Stage 2 are disabled"
        | TLB.Mode_S1Only =>
            if is_upper_va va is Some upper then
              lookup_single upper TTBR0_EL1 true asid
            else mret empty_res
        | TLB.Mode_S2Only =>
            vttbr ← read_checked_ttbr VTTBR_EL2 vmid
              "Translation VMID does not match the VTTBR_EL2 value read";
            if bv_extract 48 16 va =? 0%bv then
              tlb_results ← mlift $ TState.tlb_lookup_s2 tid imem mem ts ifetch
                (va_to_vpn va) vmid vttbr vpre_t vpre_inv vmax_t;
              choose_trans_res ("Can't translate IPA " ++ pretty va)%string None tlb_results
            else mret empty_res
        | TLB.Mode_S1S2 =>
            vttbr ← read_checked_ttbr VTTBR_EL2 vmid
              "Translation VMID does not match the VTTBR_EL2 value read";
            if is_upper_va va is Some upper then
              reg_ttbr ← mlift $ root_ttbr regime upper;
              ttbr0 ← read_checked_ttbr TTBR0_EL1 asid
                "Translation ASID does not match the TTBR0_EL1 value read";
              tlb_results ← mlift $ TState.tlb_lookup_s1s2 tid imem mem ts ifetch
                accdesc upper (va_to_vpn va) vmid asid ttbr0 vttbr vpre_t vpre_inv vmax_t;
              choose_trans_res ("Can't translate address " ++ pretty va)%string
                (Some reg_ttbr) tlb_results
            else mret empty_res
        end
    | _ => mthrow "Unsupported translation regime"
    end;
  let '(tres, inv_time) := trans_res in
  let page_offsets := TState.va_page_offsets va size in
  guard_discard (TState.tcohs_before_inv_time regime vmid asid page_offsets inv_time ts);;
  mset PPState.state $
    TState.update_tcohs regime vmid asid page_offsets tres.(IIS.TransRes.trans_start);;
  mset PPState.iis $ IIS.set_trs tres;;
  mset PPState.iis $ IIS.set_inv_time inv_time.

(** Handle the end of an address translation.

    If the translation succeeded (no fault), clears the translation state.
    If a fault occurred, updates views to reflect the fault timing. With
    ETS3, faults may be discarded if they occur before recent memory
    accesses. *)
Definition run_trans_end (trans_end : trans_end) :
    Exec.t (TState.t * IIS.t) string () :=
  ts ← mget fst;
  iis ← mget snd;
  if iis.(IIS.trs) is Some trs then
    msetv (IIS.trs ∘ snd) None;;

    (* Propagate the effect of translation to follwing effects *)
    let trans_start := trs.(IIS.TransRes.trans_start) in
    mset snd $ IIS.add trans_start;;
    mset fst $ TState.update TState.vspec trans_start;;

    (* If the translation faulted, apply additional translation fault orderings *)
    let fault := trans_end.(AddressDescriptor_fault) in
    if decide (fault.(FaultRecord_statuscode) = Fault_None) then mret ()
    else
      let ets3 := TState.ets3 ts in
      let is_ifetch :=
        fault.(FaultRecord_access).(AccessDescriptor_acctype) =?
        AccessType_IFETCH in
      let trans_time :=
        trans_start ⊔
        view_if (ets3 && (negb is_ifetch))
          (ts.(TState.vrd) ⊔ ts.(TState.vwr)) in
      (* With the ETS3, a faulting translation from a cacheable entry still
         needs to respect extra ETS constraint. If that pushes the minimum
         beyong the end of the range, this this translation can't have happened *)
      if trans_time <=? trs.(IIS.TransRes.trans_end) then
        mset snd $ IIS.add trans_time;;

        (* DMB ST orders preceding writes before both read and write faults. *)
        let vbob := ts.(TState.vdmbst) ⊔ ts.(TState.vdmb)
              ⊔ ts.(TState.vdsb) ⊔ ts.(TState.vcse) ⊔ ts.(TState.vacq) in
        mset snd $ IIS.add vbob
      else mdiscard
  else
    mthrow "Translation ends with an empty translation".

(* TODO: check translation fault using `fault` and handle other cases *)
Definition run_take_exception (fault : exn) (vmax_t : view) : prom_mon () :=
  inv_time ← mget (IIS.inv_time ∘ PPState.iis);
  match inv_time with
  | Some inv_time => run_cse inv_time
  | None => run_cse vmax_t
  end.

(** ** Top-level outcome semantics *)

(** Runs an outcome. *)

  Equations run_outcome (out : outcome) :
      Exec.t (PPState.t TState.t Ev.t IIS.t) string (eff_ret out * option view) :=
  | RegRead reg racc =>
      val ← Exec.liftSt (PPState.state ×× PPState.iis) $ (run_reg_read reg racc);
      mret (val, None)
  | RegWrite reg racc val =>
      run_reg_write reg racc val;;
      mret ((), None)
  | MemRead (MemReq.make macc addr addr_space size 0) =>
      guard_or "Access outside Non-Secure" (addr_space = PAS_NonSecure);;
      if is_ifetch macc then
        size_4 ← guard_or "Ifetch read of size other than 4" (size = 4)%N;
        mem ← mget PPState.mem;
        opcode ← mlift $ read_imem addr mem;
        mret (Ok (ctrans _ opcode, 0%bv), None)
      else if is_explicit macc then
        val ← read_mem_explicit addr size macc;
        mret (Ok (val, 0%bv), None)
      else if is_ttw macc then
        size_8 ← guard_or "TTW read of size other than 8" (size = 8)%N;
        val ← read_pte;
        mret (Ok (ctrans _ val, 0%bv), None)
      else mthrow "Read is not explicit, ifetch, nor translation"
  | MemRead _ => mthrow "Memory read with tags unsupported"
  | MemWriteAddrAnnounce _ =>
      vaddr ← mget (IIS.strict ∘ PPState.iis);
      ts ← mget PPState.state;
      guard_discard (TState.no_write_promises_until vaddr ts);;
      mset PPState.state $ TState.update TState.vspec vaddr;;
      mret ((), None)
  | MemWrite (MemReq.make macc addr addr_space size 0) val _ =>
      guard_or "Access outside Non-Secure" (addr_space = PAS_NonSecure);;
      guard_or "Only explicit writes are supported" (is_explicit macc);;
      vpre_opt ← write_mem addr size macc val;
      mret (Ok (), vpre_opt)
  | MemWrite _ _ _ => mthrow "Memory write with tags unsupported"
  | Barrier barrier =>
      mem ← mget PPState.mem;
      run_barrier barrier (length mem);;
      mret ((), None)
  | TlbOp tlbi =>
      viio ← mget (IIS.strict ∘ PPState.iis);
      vpre_opt ← run_tlbi viio tlbi;
      mret ((), vpre_opt)
  | ReturnException =>
      mem ← mget PPState.mem;
      run_cse (length mem);;
      mset PPState.state TState.clear_xclb;;
      mret ((), None)
  | TranslationStart trans_start =>
      run_trans_start trans_start;;
      mret ((), None)
  | TranslationEnd trans_end =>
      Exec.liftSt (PPState.state ×× PPState.iis) $ run_trans_end trans_end;;
      mret ((), None)
  | GenericFail s => mthrow ("Instruction failure: " ++ s)%string
  | TakeException fault =>
      mem ← mget PPState.mem;
      run_take_exception fault (length mem);;
      mret ((), None)
  | _ => mthrow "Unsupported outcome".
  Solve Obligations with lia.

  Definition run_outcome' (out : outcome) :
      Exec.t (PPState.t TState.t Ev.t IIS.t) string (eff_ret out) :=
    run_outcome out |$> fst.

End RunOutcome.

(** * BBM Check Implementation *)

(** BBM (Break-Before-Make) violation detection.

    A BBM violation occurs when a page table entry is modified without
    following the proper invalidation sequence (DSB, TLBI, DSB).

    This section implements checking for all seven ARM BBM scenarios
    (ARM DDI0487, D8.14.1):
    - Same-level conflicts (output address, memory type, shareability,
      contiguous bit, global/non-global changes)
    - Cross-level conflicts (Block→Table or Table→Block conversion) *)


Module BBM.
Section BBM.
  Import TLB.
  Context (imem : memoryMap) (mem : Memory.t) (relevant_addrs : list address).

  (** Checks that the memory contents of two pages or blocks are the same at
      [time]. This requires that the set of mapped bytes of both pages/blocks
      are equivalent, otherwise the check throws an error *)
  Definition mem_contents_eq (time : nat) (lvl : Level) (oa1 oa2 : prefix lvl) :
      result string bool :=
    let relevant_offs :=
      omap (λ addr,
          if decide (pa_prefix addr lvl = oa1 ∨ pa_prefix addr lvl = oa2)
          then Some (pa_offset lvl addr)
          else None) relevant_addrs |> remove_dups in
    for offs in relevant_offs do
      let addr1 := pa_prefix_offset lvl oa1 offs in
      let addr2 := pa_prefix_offset lvl oa2 offs in
      byte1 ←@{result string} Memory.read_byte addr1 imem mem time;
      byte2 ← Memory.read_byte addr2 imem mem time;
      mret (byte1 =? byte2)
    end |$> List.forallb id.

  (** Checks that the memory contents of two pages or blocks are the same
      between [tmin] and [tmax]. This requires that the set of mapped bytes of
      both pages/blocks are equivalent, otherwise the check throws an error *)
  Definition mem_contents_eq_btw (tmin tmax : nat) (lvl : Level)
      (oa1 oa2 : prefix lvl) : result string bool :=
    mem_eq ← mem_contents_eq tmin lvl oa1 oa2;
    let not_changed :=
      let size := offset_bits lvl |> bv_modulus |> Z.to_N in
      let pa1 := prefix_to_pa lvl oa1 in
      let pa2 := prefix_to_pa lvl oa2 in
      bool_decide (
          ∀ ev ∈ (Memory.cut_after tmin (Memory.cut_before tmax mem)),
            if Ev.get_msg ev is Some msg
            then ¬ Msg.overlap pa1 size msg ∧ ¬ Msg.overlap pa2 size msg
            else True)
    in mret (mem_eq && not_changed).

  (** Compute all the time intervals (inclusive bounds, most recent first) up to
      [tmax] included during which both entries were active according to their
      event lists. *)
  Fixpoint time_intervals (tend : nat) (evs1 evs2 : Entry.events)
      : list (nat * nat) :=
    match evs1 with
    | [] => []
    | (ev1, t1) :: tl1 =>
        (fix go2 tend evs2 :=
           match evs2 with
           | [] => []
           | (ev2, t2) :: tl2 =>
               let pop1 '() := time_intervals (min tend $ Nat.pred t1) tl1 evs2 in
               let pop2 '() := go2 (min tend $ Nat.pred t2) tl2 in
               match ev1, ev2 with
               | Entry.Load, Entry.Load =>
                   let tstart := max t1 t2 in
                   let rest := if decide (t2 ≤ t1) then pop1 () else pop2 () in
                   if decide (tstart ≤ tend) then (tstart, tend) :: rest
                   else rest
               | Entry.Load, _ => if decide (t2 ≤ t1) then pop1 () else pop2 ()
               | _, _ => if decide (t2 < t1) then pop1 () else pop2 ()
               end
           end) tend evs2
    end.

  (** Computes whether two entries where loaded in TLB at the same time at
      any point before [tmax] included *)
  Definition time_overlaps (tmax : nat) (evs1 evs2 : Entry.events)
    : bool :=
    if time_intervals tmax evs1 evs2 is [] then false else true.

  (** Checks whether memory contents of two output prefixes differ in any of
      the given time intervals. *)
  Definition mem_contents_diff_in (intervals : list (nat * nat)) (lvl : Level)
      (oa1 oa2 : prefix lvl) : result string bool :=
    for (tmin, tmax') in intervals do
      mem_contents_eq_btw tmin tmax' lvl oa1 oa2
    end |$> List.forallb id |$> negb.

  (** Shared same-level BBM conflict checker parameterized by memory-attribute
      comparison and the action when two overlapping final descriptors map to
      different output prefixes. *)
  Definition is_leaf_bbm_violation (tmax : nat) (lvl : Level)
      (pte1 pte2 : bv 64) (evs1 evs2 : Entry.events)
      (attrs_eq : bv 64 → bv 64 → bool)
      (on_oa_diff : list (nat * nat) → prefix lvl → prefix lvl → result string bool) :
      result string bool :=
    if decide (is_final lvl pte1) then
      if decide (is_final lvl pte2) then
        if negb (attrs_eq pte1 pte2 &&
                 (shareability pte1 =? shareability pte2) &&
                 (is_contiguous pte1 =? is_contiguous pte2)) then
          mret (time_overlaps tmax evs1 evs2)
        else
          let oa1 := output_prefix lvl pte1 in
          let oa2 := output_prefix lvl pte2 in
          if decide (oa1 ≠ oa2) then
            let intervals := time_intervals tmax evs1 evs2 in
            if intervals is [] then mret false else on_oa_diff intervals oa1 oa2
          else mret false
      else mret (time_overlaps tmax evs1 evs2)
    else mret (bool_decide (is_final lvl pte2) && time_overlaps tmax evs1 evs2).

  (** Return the parent context of [ctxt] at level [lvl] (which should be
      smaller than [Ctxt.lvl ctxt]) *)
  Definition ctxt_parent (ctxt : Ctxt.t) (lvl : Level) (asid : option (bv 16)) :
      Ctxt.t :=
    let va := prefix_to_va (Ctxt.lvl ctxt) (Ctxt.upper ctxt) (Ctxt.va ctxt) in
    Ctxt.make lvl (Ctxt.upper ctxt) (va_prefix lvl va) asid.

  (** For each global context, the list of all global entries (and their
      events) in strictly later level contexts below it. A context has a bucket
      even if it doesn't have any entries itself. *)
  Definition GDesc (lvl : Level) :=
    gmap (NDCtxt.t lvl) (list (FE.t * Entry.events)).
  #[local] Typeclasses Transparent GDesc.
  Definition gdesc := hvec GDesc.

  (** Get the global descendants of a context *)
  Definition gdesc_get (ctxt : Ctxt.t) (gd : gdesc) :
      list (FE.t * Entry.events) :=
    (hget (Ctxt.lvl ctxt) gd) !! (Ctxt.nd ctxt) |> default [].

  (** Build the global descendants map from the result of
      [VATLB.entries_by_ctxt] *)
  Definition global_descendants
      (entries_by_ctxt : list { ctxt : Ctxt.t &
                                list (Entry.t (Ctxt.lvl ctxt) * Entry.events) })
      : gdesc :=
    foldl (λ (gd : gdesc) '(existT ctxt entries),
        if Ctxt.asid ctxt is Some _ then gd else
        let fes := map (λ '(e, evs), (existT ctxt e : FE.t, evs)) entries in
        foldl (λ (gd : gdesc) (plvl : Level),
            if decide (plvl < Ctxt.lvl ctxt) then
              let pnd : NDCtxt.t plvl := Ctxt.nd (ctxt_parent ctxt plvl None) in
              hset plvl (partial_alter
                           (λ x, Some (fes ++ default [] x))
                           pnd (hget plvl gd)) gd
            else gd)
          gd (enum Level))
      (hvec_func (λ _, ∅)) entries_by_ctxt.

  (** Check that [f] holds for all pairs of elements of [l] *)
  Fixpoint for_all_pairs {A} (f : A → A → result string bool) (l : list A)
      : result string bool :=
    match l with
    | [] => mret true
    | x :: tl =>
        b ← (for y in tl do f x y end |$> List.forallb id);
        if (b : bool) then for_all_pairs f tl else mret false
    end.

  (** Check one context bucket for same-level pair conflicts and cross-context
      conflicts (parent block, global ancestor, global descendant). *)
  Definition check_bbm_bucket {E} (entries : list (E * Entry.events))
      (is_pair_viol : E → E → Entry.events → Entry.events → result string bool)
      (entry_final : E → bool)
      (parent_block global_conflict global_child_conflict : Entry.events → Prop)
      `{∀ evs, Decision (parent_block evs)}
      `{∀ evs, Decision (global_conflict evs)}
      `{∀ evs, Decision (global_child_conflict evs)} : result string bool :=
    if entries is [] then mret false else
    no_pair ←@{result string}
      for_all_pairs (λ '(e1, evs1) '(e2, evs2), is_pair_viol e1 e2 evs1 evs2 |$> negb)
        entries;
    let cross :=
      bool_decide (∃ '(e, evs) ∈ entries,
          global_conflict evs ∨
          (entry_final e = true ∧ (parent_block evs ∨ global_child_conflict evs))) in
    mret (negb no_pair || cross).

  (** Check a [VATLB.t] for BBM violations, parameterized by whether global
      entries exist ([has_global]), memory-attribute equality ([attrs_eq]),
      and write-permission check ([can_write]). *)
  Definition check_vatlb_with
      (has_global : bool)
      (attrs_eq : bv 64 → bv 64 → bool)
      (can_write : Level → bv 64 → bool)
      (vatlb : VATLB.t) : result string bool :=
    let tmax := length mem in
    let ebc := VATLB.entries_by_ctxt vatlb in
    let gdesc := if has_global then global_descendants ebc else hvec_func (λ _, ∅) in
    let is_pair_viol (ctxt : Ctxt.t) (e1 e2 : Entry.t (Ctxt.lvl ctxt))
        (evs1 evs2 : Entry.events) : result string bool :=
      let lvl := Ctxt.lvl ctxt in
      let pte1 := Entry.pte e1 in
      let pte2 := Entry.pte e2 in
      is_leaf_bbm_violation tmax lvl pte1 pte2 evs1 evs2 attrs_eq
        (λ intervals oa1 oa2,
          if can_write lvl pte1 || can_write lvl pte2 then mret true
          else mem_contents_diff_in intervals lvl oa1 oa2) in
    for existT ctxt entries in ebc do
      let lvl := Ctxt.lvl ctxt in
      let asid := Ctxt.asid ctxt in
      check_bbm_bucket entries
        (is_pair_viol ctxt)
        (λ e, bool_decide (is_final lvl (Entry.pte e)))
        (λ evs, ∃ plvl : Level, plvl < lvl ∧
          ∃ '(pe, pevs) ∈ VATLB.get (ctxt_parent ctxt plvl asid) vatlb,
            is_final plvl (Entry.pte pe) ∧ time_overlaps tmax evs pevs = true)
        (λ evs, has_global = true ∧ is_Some asid ∧
          ∃ glvl : Level, glvl ≤ lvl ∧
            ∃ '(ge, gevs) ∈ VATLB.get (ctxt_parent ctxt glvl None) vatlb,
              time_overlaps tmax evs gevs = true)
        (λ evs, has_global = true ∧ is_Some asid ∧
          ∃ '(ge, gevs) ∈ gdesc_get (ctxt_parent ctxt lvl None) gdesc,
            time_overlaps tmax evs gevs = true)
    end |$> List.existsb id.

  (** Check a single-stage sub-TLB for BBM violations. *)
  Definition check_stage_tlb
      (attrs_eq : bv 64 → bv 64 → bool)
      (can_write : Level → bv 64 → bool)
      (stlb : StageTLB.t) : result string bool :=
    check_vatlb_with stlb.(StageTLB.has_global) attrs_eq can_write
      stlb.(StageTLB.vatlb).

  (** Check a Stage-1 sub-TLB for BBM violations. *)
  Definition check_s1_stage_tlb (stlb : StageTLB.t) : result string bool :=
    check_stage_tlb
      (λ p1 p2, attr_idx p1 =? attr_idx p2)
      (λ lvl pte, bool_decide (allow_write lvl pte))
      stlb.

  (** Check a Stage-2 [VATLB.t] for BBM violations. *)
  Definition check_s2_vatlb (vatlb : VATLB.t) : result string bool :=
    check_vatlb_with false
      (λ p1 p2, s2_mem_attr p1 =? s2_mem_attr p2)
      (λ _ pte, bool_decide (s2_allow_write pte))
      vatlb.

  (** Check a Stage-2 sub-TLB for BBM violations. *)
  Definition check_s2_stage_tlb (stlb : StageTLB.t) : result string bool :=
    check_stage_tlb
      (λ p1 p2, s2_mem_attr p1 =? s2_mem_attr p2)
      (λ _ pte, bool_decide (s2_allow_write pte))
      stlb.

  (** ** Two-stage BBM helpers *)

  (** Collect all Stage-2 entries from [s2tlb] together with all Stage-2 walks
      embedded inside [combtlb] ([steps] and [tail_s2]). *)
  Definition collect_all_s2_for_bbm (s2tlb : VATLB.t) (combtlb : CombTLB.t) : VATLB.t :=
    let ins (fe2 : FE.t) (evs : Entry.events) (acc : VATLB.t) : VATLB.t :=
      VATLB.alter_entries (FE.ctxt fe2) (λ l, (FE.entry fe2, evs) :: l) acc in
    foldl (λ acc '(_, entries),
        foldl (λ acc '(ce, evs),
            let acc := foldl (λ acc '(fe2, _), ins fe2 evs acc) acc ce.(CombEntry.steps) in
            if ce.(CombEntry.tail_s2) is Some fe2 then ins fe2 evs acc else acc)
          acc entries)
      s2tlb (CombTLB.entries_by_ctxt combtlb).

  (** Check whether two Stage-1 descriptors in the same combined Stage-1 context
      [(vmid, upper, lvl, vap, asid)] conflict before [tmax] included. *)
  Definition is_comb_s1_bbm_violation (tmax : nat)
      (lvl : Level) (e1 e2 : CombEntry.t)
      (evs1 evs2 : Entry.events) : result string bool :=
    let pte1 := CombEntry.pte e1 in
    let pte2 := CombEntry.pte e2 in
    is_leaf_bbm_violation tmax lvl pte1 pte2 evs1 evs2
      (λ p1 p2, attr_idx p1 =? attr_idx p2)
      (λ intervals oa1 oa2,
        if decide (allow_write lvl pte1 ∨ allow_write lvl pte2) then mret true
        else
          (* Read-only Stage-1 remapping: check whether the translated
             final PAs differ in contents during overlapping intervals. *)
          match e1.(CombEntry.tail_s2), e2.(CombEntry.tail_s2) with
          | Some fe2_1, Some fe2_2 =>
              if decide (FE.is_leaf fe2_1 ∧ FE.is_leaf fe2_2) then
                let pa_pn1 :=
                  leaf_output_pn (FE.lvl fe2_1) (FE.pte fe2_1)
                    (pa_to_pn (prefix_to_pa lvl oa1)) in
                let pa_pn2 :=
                  leaf_output_pn (FE.lvl fe2_2) (FE.pte fe2_2)
                    (pa_to_pn (prefix_to_pa lvl oa2)) in
                if decide (pa_pn1 = pa_pn2) then mret false
                else mem_contents_diff_in intervals 3%fin pa_pn1 pa_pn2
              else mret false
          | _, _ => mret false
          end).

  (** Check [combtlb] for Stage-1 BBM conflicts (same-level, cross-level block
      vs page, and global vs non-global) within each VMID. *)
  Definition check_combtlb (combtlb : CombTLB.t) : result string bool :=
    let tmax := length mem in
    let ebk := CombTLB.entries_by_ctxt combtlb in
    let key_parent (k : S1Key.t) (plvl : Level) (asid : option (bv 16)) : S1Key.t :=
      S1Key.of_ctxt (S1Key.vmid k) (ctxt_parent (S1Key.to_ctxt k) plvl asid) in
    for (k, entries) in ebk do
      let lvl := S1Key.lvl k in
      let asid := S1Key.asid k in
      check_bbm_bucket entries
        (is_comb_s1_bbm_violation tmax lvl)
        (λ e, bool_decide (is_final lvl (CombEntry.pte e)))
        (λ evs, ∃ plvl : Level, plvl < lvl ∧
          ∃ '(pe, pevs) ∈ CombTLB.get (key_parent k plvl asid) combtlb,
            is_final plvl (CombEntry.pte pe) ∧ time_overlaps tmax evs pevs = true)
        (λ evs, is_Some asid ∧
          ∃ glvl : Level, glvl ≤ lvl ∧
            ∃ '(ge, gevs) ∈ CombTLB.get (key_parent k glvl None) combtlb,
              time_overlaps tmax evs gevs = true)
        (λ evs, is_Some asid ∧
          ∃ '(gk, gentries) ∈ ebk,
            S1Key.vmid gk = S1Key.vmid k ∧
            S1Key.asid gk = None ∧
            lvl < S1Key.lvl gk ∧
            Ctxt.nd (ctxt_parent (S1Key.to_ctxt gk) lvl None) =
              NDCtxt.make (S1Key.upper k) (S1Key.vap k) None ∧
            ∃ '(ge, gevs) ∈ gentries, time_overlaps tmax evs gevs = true)
    end |$> List.existsb id.

  (** Check the multi-TLB container for BBM violations across EL1&0 (per
      [mode]), EL2, and EL2&0 sub-TLBs, returning true if there is one. *)
  Definition check_tlb (tlb : TLB.t) : result string bool :=
    el10_viol ←
      (match tlb.(TLB.mode) with
       | TLB.Mode_None => mret false
       | TLB.Mode_S1Only => check_s1_stage_tlb tlb.(TLB.s1)
       | TLB.Mode_S2Only => check_s2_stage_tlb tlb.(TLB.s2)
       | TLB.Mode_S1S2 =>
           let all_s2 := collect_all_s2_for_bbm tlb.(TLB.s2).(StageTLB.vatlb) tlb.(TLB.combtlb) in
           s2_viol ← check_s2_vatlb all_s2;
           if (s2_viol : bool) then mret true
           else check_combtlb tlb.(TLB.combtlb)
       end);
    if (el10_viol : bool) then mret true else
    el2_viol ← check_s1_stage_tlb tlb.(TLB.el2);
    if (el2_viol : bool) then mret true else
    check_s1_stage_tlb tlb.(TLB.el20).

End BBM.

(** Check if there was a BBM violation during execution *)
Definition check (imem : memoryMap) (mem : Memory.t) (ts : TState.t)
   : result string bool :=
  if ts.(TState.tlb) is Some tlb then
    check_tlb imem mem (elements (dom imem)) tlb
  else mret false.

End BBM.


(** * Implement GenPromising ***)

Import Promising.

(** Avoid exploring equivalent promise orders: a candidate cannot be promised
    if it is [Ev.out_of_order] after the last event in memory. Every sequence of
    events can be sorted by swapping adjacent out-of-order events, so at least
    one order of each class of equivalent orders is explored *)
Definition filter_commuting_promises
    (n_threads tid : nat) (mem : Memory.t) (candidates : list Ev.t) :
    list Ev.t :=
  if mem is last :: _ then
    filter (λ ev, negb (Ev.out_of_order last ev)) candidates
  else candidates.

Definition VMPromising (bbm : bool) : Promising.Model :=
  {|tState := TState.t;
    tState_init := TState.init;
    tState_regs := TState.reg_map;
    tState_pc := TState.pc;
    tState_pc_spec := TState.pc_reg_map;
    tState_nopromises := (λ ts, is_emptyb (TState.prom_wr ts ++ TState.prom_tlbi ts));
    tState_min_new_prom_view := TState.min_new_prom_view;
    iis := IIS.t;
    iis_init := IIS.init;
    address_space := PAS_NonSecure;
    mEvent := Ev.t;
    mEvent_tid := Ev.tid;
    mEvent_affects := Ev.affects;
    filter_promises := filter_commuting_promises;
    handle_outcome := run_outcome;
    emit_promise := TState.emit_promise;
    check_valid_end := λ _ imem ts mem,
      if bbm then
        match BBM.check imem mem ts with
        | Ok true => ["BBM violation detected"]
        | Ok false => []
        | Error err => [err]
        end
      else [];
    memory_snapshot := Memory.to_memMap;
  |}.

Definition VMPromising_nocert (bbm : bool) :=
  Promising_to_Modelnc (VMPromising bbm).

Definition VMPromising_exe (bbm : bool) :=
  Promising_to_Modelc (VMPromising bbm).

Definition VMPromising_pf (bbm : bool) :=
  Promising_to_Modelc_pf (VMPromising bbm).

Definition VMPromising_opmodel (bbm : bool) (isem : iMon ())
    (n : nat) : opModel n := CPState.opmodel isem (VMPromising bbm).

Definition VMPromising_opmodel_pf (bbm : bool) (isem : iMon ())
    (n : nat) : opModel n := CPState.opmodel_pf isem (VMPromising bbm).
