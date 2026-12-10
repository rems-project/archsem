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

(** Unit tests for the mkNAME term functions generated from bitfields/Arm.toml *)

open OUnit2

let mk kwargs =
  Isla.Fn_registry.eval ~fns:Isla.Arm_bitfields.keyword_functions "mkSCTLR"
    (List.map (fun (k, v) -> (k, Z.of_int v)) kwargs)

let mk_default () =
  Isla.Fn_registry.eval ~fns:Isla.Arm_bitfields.positional_functions "mkSCTLR" []

let assert_z expected actual =
  assert_equal ~printer:(Z.format "%#x") (Z.of_int expected) actual

let assert_fails msg f = assert_raises (Failure ("function: " ^ msg)) f

let tests =
  "Isla.Bitfield_fns"
  >::: [ ("default" >:: fun _ -> assert_z 0x30d00b80 (mk_default ()));
         ("set M" >:: fun _ -> assert_z 0x30d00b81 (mk [("M", 1)]));
         ("set M and UMA"
         >:: fun _ -> assert_z 0x30d00981 (mk [("M", 1); ("UMA", 0)])
         );
         ("set to default value" >:: fun _ -> assert_z 0x30d00b80 (mk [("M", 0)]));
         ("hardcoded field"
         >:: fun _ ->
         assert_fails "mkSCTLR: field A is hardcoded" (fun () -> mk [("A", 0)])
         );
         ("SP alignment checks are hardcoded"
         >:: fun _ ->
         assert_fails "mkSCTLR: field SA is hardcoded" (fun () -> mk [("SA", 1)])
         );
         ("unknown field"
         >:: fun _ ->
         assert_fails "mkSCTLR: unknown argument X" (fun () -> mk [("X", 0)])
         );
         ("duplicate field"
         >:: fun _ ->
         assert_fails "mkSCTLR: duplicate argument M" (fun () ->
           mk [("M", 0); ("M", 1)]
         )
         );
         ("too large"
         >:: fun _ ->
         assert_fails "mkSCTLR: argument M does not fit in 1 bits" (fun () ->
           mk [("M", 2)]
         )
         );
         ("positional arguments"
         >:: fun _ ->
         assert_fails "mkSCTLR: expected 0 arguments, got 1" (fun () ->
           Isla.Fn_registry.eval ~fns:Isla.Arm_bitfields.positional_functions
             "mkSCTLR" [Z.one]
         )
         )
       ]

let () = run_test_tt_main tests
