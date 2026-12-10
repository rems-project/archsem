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

(** Bitfield generator: reads a TOML description of bitfields (see README.md),
    checks it, and generates a Rocq file and an OCaml file from it. *)

(** {1 Bitfield description} *)

type value =
  | Default of Z.t
  | Hardcoded of Z.t

type field =
  { name : string option;
    start : int;
    length : int;
    value : value;
    dynamic : bool
  }

type bitfield =
  { name : string;
    length : int;
    fields : field list  (** Sorted by [start] *)
  }

let field_value (f : field) = match f.value with Default v | Hardcoded v -> v

let is_hardcoded (f : field) =
  match f.value with Hardcoded _ -> true | Default _ -> false

(** Mask of [len] bits starting at bit [start] *)
let mask ~start len = Z.shift_left (Z.pred (Z.shift_left Z.one len)) start

(** Combine the values of the fields satisfying [p] at their position *)
let value_of bf p =
  List.fold_left
    (fun acc (f : field) ->
       if p f then Z.logor acc (Z.shift_left (field_value f) f.start) else acc
     )
    Z.zero bf.fields

(** Combine the masks of the fields satisfying [p] *)
let mask_of bf p =
  List.fold_left
    (fun acc (f : field) ->
       if p f then Z.logor acc (mask ~start:f.start f.length) else acc
     )
    Z.zero bf.fields

(** Value where all fields have their default or hardcoded value *)
let default_value bf = value_of bf (fun _ -> true)

let hardcoded_mask bf = mask_of bf is_hardcoded

let hardcoded_value bf = value_of bf is_hardcoded

let static_mask bf = mask_of bf (fun f -> not f.dynamic)

(** {1 TOML parsing}

    The TOML layer ([Toml], [Error], [Terminal]) is shared with the CLI by
    copying its sources from cli/lib/litmus, see bitfields/dune. Errors are
    raised with [Toml.error], which records the TOML path of the faulty value *)

let error = Toml.error

let is_ident s =
  let is_start = function 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false in
  let is_char c = is_start c || match c with '0' .. '9' -> true | _ -> false in
  s <> "" && is_start s.[0] && String.for_all is_char s

let parse_field toml : field =
  Toml.check_keys
    ["name"; "start"; "length"; "default"; "hardcoded"; "dynamic"]
    toml;
  let name = Toml.find_opt toml Toml.get_string ["name"] in
  (* The TOML path only gives the index of the field, so name it in messages *)
  let what = match name with Some n -> "field " ^ n | None -> "unnamed field" in
  if not (Option.fold ~none:true ~some:is_ident name) then
    error ~path:["name"] "Invalid field name, expected an identifier";
  let start = Toml.find toml Toml.get_integer ["start"] in
  if start < 0 then error ~path:["start"] "%s: start must be non-negative" what;
  let length = Toml.find toml Toml.get_positive ["length"] in
  let value =
    match
      ( Toml.find_opt toml Toml.get_Z ["default"],
        Toml.find_opt toml Toml.get_Z ["hardcoded"]
      )
    with
    | (Some v, None) -> Default v
    | (None, Some v) -> Hardcoded v
    | (Some _, Some _) ->
        error "%s: default and hardcoded are mutually exclusive" what
    | (None, None) -> error "%s: one of default or hardcoded is required" what
  in
  let dynamic = Toml.find_or ~default:false toml Toml.get_bool ["dynamic"] in
  let field = {name; start; length; value; dynamic} in
  let v = field_value field in
  if Z.sign v < 0 || Z.numbits v > length then
    error "%s: value %s does not fit in %d bits" what (Z.format "%#x" v) length;
  if dynamic && is_hardcoded field then
    error "%s: a hardcoded field cannot be dynamic" what;
  field

(** Check that the fields (sorted by start) exactly cover [0, length) without
    overlap, and that the generated names do not collide *)
let check_bitfield bf =
  let desc (f : field) =
    match f.name with
    | Some n -> "field " ^ n
    | None -> Printf.sprintf "the unnamed field at bit %d" f.start
  in
  let gap lo hi =
    if lo = hi then error "bit %d is not covered by any field" lo
    else error "bits %d to %d are not covered by any field" lo hi
  in
  let rec check_cover pos = function
    | [] -> if pos <> bf.length then gap pos (bf.length - 1)
    | (f : field) :: rest ->
        if f.start > pos then gap pos (f.start - 1)
        else if f.start < pos then
          error "%s overlaps with the previous field at bit %d" (desc f) f.start
        else if f.start + f.length > bf.length then
          error "%s goes past the bitfield size %d" (desc f) bf.length
        else check_cover (f.start + f.length) rest
  in
  check_cover 0 bf.fields;
  let check_unique what l =
    let rec go = function
      | a :: (b :: _ as rest) ->
          if a = b then error "duplicate %s %s" what a else go rest
      | _ -> ()
    in
    go (List.sort compare l)
  in
  (* Field names are used as arguments of the mkNAME OCaml functions *)
  check_unique "field name" (List.filter_map (fun (f : field) -> f.name) bf.fields);
  (* The Rocq getters, getX for all non-hardcoded named fields and getXb for
     those of length 1 *)
  check_unique "generated function name"
    (List.concat_map
       (fun (f : field) ->
          match f.name with
          | Some n when not (is_hardcoded f) ->
              ("get" ^ n) :: (if f.length = 1 then ["get" ^ n ^ "b"] else [])
          | _ -> []
        )
       bf.fields
    )

(** A bitfield is a toplevel table [[NAME]], with its fields in [[[NAME.fields]]] *)
let parse_bitfield name toml =
  if not (is_ident name) then
    error "Invalid bitfield name, expected an identifier";
  Toml.check_keys ["size"; "fields"] toml;
  let length = Toml.find toml Toml.get_positive ["size"] in
  let fields =
    Toml.find toml (Toml.get_array parse_field) ["fields"]
    |> List.stable_sort (fun (a : field) b -> compare a.start b.start)
  in
  let bf = {name; length; fields} in
  check_bitfield bf; bf

(** TOML forbids defining a table twice, so bitfield names are unique *)
let parse_file file =
  Toml.from_file file |> Toml.get_table_key_values parse_bitfield

(** {1 Rocq generation} *)

let hex z = Z.format "%#x" z

let rocq_preamble ~source =
  Printf.sprintf
    {|(** Generated by bitfields/bitfieldgen.exe from %s. DO NOT EDIT.

    See bitfields/README.md for the documentation. *)

From ASCommon Require Import Options Common.

#[local] Open Scope stdpp.
#[local] Open Scope string.

(** * Bitfield helpers *)

(** Binary digits of the [len] lowest bits of [z], most significant first *)
Fixpoint bf_bin_digits (len : nat) (z : Z) : string :=
  match len with
  | O => ""
  | S len' => bf_bin_digits len' (Z.shiftr z 1) ++ (if Z.odd z then "1" else "0")
  end.

(** Print [z] as a [0b] binary literal of exactly [len] digits *)
Definition bf_bin (len : N) (z : Z) : string :=
  "0b" ++ bf_bin_digits (N.to_nat len) z.

Definition bf_bit (b : bool) : string := if b then "1" else "0".

Definition bf_field {n} (lo len : N) (v : bv n) : Z :=
  bv_unsigned (bv_extract lo len v).

Definition bf_testbit {n} (i : N) (v : bv n) : bool :=
  Z.testbit (bv_unsigned v) (Z.of_N i).

Definition bf_check_field {n} (name : string) (lo len : N) (expected : Z)
    (v : bv n) : result string unit :=
  let got := bf_field lo len v in
  if decide (got = expected) then Ok ()
  else Error ("expected field " ++ name ++ " to have value "
              ++ bf_bin len expected ++ " but got " ++ bf_bin len got).

Definition bf_check_bit {n} (i : N) (expected : bool) (v : bv n)
    : result string unit :=
  let got := bf_testbit i v in
  if decide (got = expected) then Ok ()
  else Error ("bit " ++ pretty i ++ " expected to be " ++ bf_bit expected
              ++ " but got " ++ bf_bit got).

Definition bf_check_change_field {n} (name : string) (lo len : N)
    (old new : bv n) : result string unit :=
  let o := bf_field lo len old in
  let n := bf_field lo len new in
  if decide (o = n) then Ok ()
  else Error ("field " ++ name ++ " changed from " ++ bf_bin len o ++ " to "
              ++ bf_bin len n ++ " but is not dynamic").

Definition bf_check_change_bit {n} (i : N) (old new : bv n)
    : result string unit :=
  let o := bf_testbit i old in
  let n := bf_testbit i new in
  if decide (o = n) then Ok ()
  else Error ("bit " ++ pretty i ++ " changed from " ++ bf_bit o ++ " to "
              ++ bf_bit n ++ " but is not dynamic").

(** Return the first error of the list, if any *)
Fixpoint bf_first (l : list (result string unit)) : result string unit :=
  match l with
  | [] => Ok ()
  | Ok () :: l => bf_first l
  | Error e :: _ => Error e
  end.
|}
    source

(** The checks of a list of fields: one on the whole field if it is named, one
    per bit otherwise *)
let rocq_checks ~named ~bits (fields : field list) =
  List.concat_map
    (fun (f : field) ->
       match f.name with
       | Some name -> [named name f]
       | None -> List.init f.length (fun i -> bits (f.start + i) f)
     )
    fields

let rocq_list buf items =
  match items with
  | [] -> Buffer.add_string buf "[]"
  | _ ->
      Buffer.add_string buf "[\n      ";
      Buffer.add_string buf (String.concat ";\n      " items);
      Buffer.add_string buf "\n    ]"

let rocq_bitfield buf bf =
  let p fmt = Printf.bprintf buf fmt in
  let bvconst z = Printf.sprintf "Z_to_bv length %s%%Z" (hex z) in
  p "\n(** * Bitfield %s *)\n\n" bf.name;
  p "Module %s.\n" bf.name;
  p "  Definition length : N := %d.\n" bf.length;
  p "  #[export] Typeclasses Transparent length.\n\n";
  p "  (** Value with all fields set to their default or hardcoded value *)\n";
  p "  Definition default : bv length := %s.\n\n" (bvconst (default_value bf));
  p "  (** Bits of the hardcoded fields *)\n";
  p "  Definition hardcoded_mask : bv length := %s.\n\n"
    (bvconst (hardcoded_mask bf));
  p "  (** Values of the hardcoded fields *)\n";
  p "  Definition hardcoded_value : bv length := %s.\n\n"
    (bvconst (hardcoded_value bf));
  p "  (** Bits of the non-dynamic fields *)\n";
  p "  Definition static_mask : bv length := %s.\n\n" (bvconst (static_mask bf));
  (* validate *)
  let checks =
    rocq_checks
      (List.filter is_hardcoded bf.fields)
      ~named:(fun name f ->
        Printf.sprintf "bf_check_field \"%s\" %d %d %s v" name f.start f.length
          (hex (field_value f))
      )
      ~bits:(fun i f ->
        Printf.sprintf "bf_check_bit %d %b v" i
          (Z.testbit (field_value f) (i - f.start))
      )
  in
  p "  (** Check that all hardcoded fields have their expected value *)\n";
  p "  Definition validate (v : bv length) : result string unit :=\n";
  p "    if decide (bv_and v hardcoded_mask = hardcoded_value) then Ok ()\n";
  p "    else bf_first ";
  rocq_list buf checks;
  p ".\n\n";
  (* validate_change *)
  let checks =
    rocq_checks
      (List.filter (fun (f : field) -> not f.dynamic) bf.fields)
      ~named:(fun name f ->
        Printf.sprintf "bf_check_change_field \"%s\" %d %d old new" name f.start
          f.length
      )
      ~bits:(fun i _ -> Printf.sprintf "bf_check_change_bit %d old new" i)
  in
  p "  (** Check that only dynamic fields differ between [old] and [new] *)\n";
  p "  Definition validate_change (old new : bv length) : result string unit :=\n";
  p
    "    if decide (bv_and (bv_xor old new) static_mask = bv_0 length) then Ok ()\n";
  p "    else bf_first ";
  rocq_list buf checks;
  p ".\n";
  (* getters *)
  List.iter
    (fun (f : field) ->
       match f.name with
       | Some name when not (is_hardcoded f) ->
           p
             "\n\
             \  Definition get%s (v : bv length) : bv %d := bv_extract %d %d v.\n"
              name f.length f.start f.length;
           if f.length = 1 then
             p
               "  Definition get%sb (v : bv length) : bool := bool_decide (get%s \
                v = 1%%bv).\n"
                name name
       | _ -> ()
     )
    bf.fields;
  p "End %s.\n" bf.name;
  p "Export (hints) %s.\n" bf.name

let gen_rocq ~source bitfields =
  let buf = Buffer.create 4096 in
  Buffer.add_string buf (rocq_preamble ~source);
  List.iter (rocq_bitfield buf) bitfields;
  Buffer.contents buf

(** {1 OCaml generation} *)

let ocaml_var (bf : bitfield) = "bf_" ^ String.lowercase_ascii bf.name

let ocaml_bitfield buf (bf : bitfield) =
  let p fmt = Printf.bprintf buf fmt in
  let field (f : field) =
    Printf.sprintf "{ field_name = %s; start = %d; width = %d; hardcoded = %b }"
      (match f.name with Some n -> Printf.sprintf "Some %S" n | None -> "None")
      f.start f.length (is_hardcoded f)
  in
  p "\nlet %s : Bitfield_fns.t =\n" (ocaml_var bf);
  p "  { name = %S;\n" bf.name;
  p "    length = %d;\n" bf.length;
  p "    default = Z.of_string %S;\n" (hex (default_value bf));
  p "    fields =\n";
  p "      [ %s\n      ]\n  }\n"
    (String.concat ";\n        " (List.map field bf.fields))

let gen_ocaml ~source bitfields =
  let buf = Buffer.create 4096 in
  let p fmt = Printf.bprintf buf fmt in
  p "(* Generated by bitfields/bitfieldgen.exe from %s. DO NOT EDIT.\n\n" source;
  p "   See bitfields/README.md for the documentation. *)\n";
  List.iter (ocaml_bitfield buf) bitfields;
  p "\nlet all : Bitfield_fns.t list = [%s]\n"
    (String.concat "; " (List.map ocaml_var bitfields));
  p "\nlet keyword_functions = List.map Bitfield_fns.keyword_function all\n";
  p "\nlet positional_functions = List.map Bitfield_fns.positional_function all\n";
  Buffer.contents buf

(** {1 Command line} *)

let write_file file contents =
  Out_channel.with_open_bin file (fun oc -> Out_channel.output_string oc contents)

let run input rocq ocaml =
  match parse_file input with
  | bitfields ->
      let source = Filename.basename input in
      Option.iter (fun f -> write_file f (gen_rocq ~source bitfields)) rocq;
      Option.iter (fun f -> write_file f (gen_ocaml ~source bitfields)) ocaml;
      0
  | exception Toml.Parse_error (pos, msg) ->
      Error.parse_error input pos "%s" msg;
      1
  | exception Toml.Path_error (path, Toml.FieldMissing field) ->
      Error.toml_error input path "Missing field: %s" field;
      1
  | exception Toml.Path_error (path, Toml.GenError msg) ->
      Error.toml_error input path "%s" msg;
      1

open Cmdliner
open Cmdliner.Term.Syntax

let input_arg =
  let doc = "The TOML bitfield description file." in
  Arg.(required & pos 0 (some file) None & info [] ~doc ~docv:"TOML")

let rocq_arg =
  let doc = "Write the generated Rocq file to $(docv)." in
  Arg.(value & opt (some string) None & info ["rocq"] ~doc ~docv:"FILE")

let ocaml_arg =
  let doc = "Write the generated OCaml file to $(docv)." in
  Arg.(value & opt (some string) None & info ["ocaml"] ~doc ~docv:"FILE")

let cmd =
  let doc =
    "Check a TOML bitfield description and generate Rocq and OCaml code"
  in
  Cmd.v (Cmd.info "bitfieldgen" ~doc)
  @@ let+ input = input_arg and+ rocq = rocq_arg and+ ocaml = ocaml_arg in
     run input rocq ocaml

let () = exit (Cmd.eval' cmd)
