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

(** Isla term functions building bitfield values: [mkNAME(F1 = v1, ...)] is the
    default value of bitfield [NAME] with fields [F1], ... set to [v1], ...

    The bitfield descriptions are generated from TOML files by
    bitfields/bitfieldgen.exe, see bitfields/README.md *)

type field =
  { field_name : string option;
    start : int;
    width : int;
    hardcoded : bool
  }

type t =
  { name : string;
    length : int;
    default : Z.t;
    fields : field list
  }

let fn_name bf = "mk" ^ bf.name

(** [mkNAME(F1 = v1, ...)]: hardcoded fields cannot be set *)
let keyword_function bf : Fn_registry.keyword_fn =
  let name = fn_name bf in
  let find_field arg =
    List.find_opt (fun f -> f.field_name = Some arg) bf.fields
  in
  let settable =
    List.filter_map
      (fun f -> if f.hardcoded then None else f.field_name)
      bf.fields
  in
  (* Only called on arguments that passed check_kwargs *)
  let set_field acc (arg, value) =
    let f = Option.get (find_field arg) in
    if Z.sign value < 0 || Z.numbits value > f.width then
      Fn_registry.error "%s: argument %s does not fit in %d bits" name arg f.width;
    let mask = Z.shift_left (Z.pred (Z.shift_left Z.one f.width)) f.start in
    Z.logor (Z.logand acc (Z.lognot mask)) (Z.shift_left value f.start)
  in
  let eval kwargs =
    (* Report hardcoded fields before check_kwargs calls them unknown *)
    List.iter
      (fun (arg, _) ->
         match find_field arg with
         | Some f when f.hardcoded ->
             Fn_registry.error "%s: field %s is hardcoded" name arg
         | _ -> ()
       )
      kwargs;
    Fn_registry.check_kwargs name settable kwargs;
    List.fold_left set_field bf.default kwargs
  in
  (name, eval)

(** [mkNAME()]: the default value. The parser produces a positional call for
    empty parentheses *)
let positional_function bf : Fn_registry.positional_fn =
  let name = fn_name bf in
  let eval = function
    | [] -> bf.default
    | args -> Fn_registry.arity_error name 0 (List.length args)
  in
  (name, eval)
