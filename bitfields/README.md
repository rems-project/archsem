# Bitfields

This folder defines bitfields (for example system register layouts) once, in a
TOML file, and generates matching definitions for Rocq and OCaml:

- `Arm.toml`: bitfields for Arm (currently only `SCTLR`)
- `bitfieldgen.ml`: the generator, which checks the TOML file and writes the
  generated files

The generated files are built in `_build/default/bitfields/`, then copied by
dune where they are used:

| Generated file     | Copied to            | Used by                                                |
|--------------------|----------------------|--------------------------------------------------------|
| `ArmBitfields.v`   | `ArchSemArm/`        | the `ArchSemArm` theory, as `ArchSemArm.ArmBitfields`  |
| `arm_bitfields.ml` | `cli/lib/isla/`      | the isla term evaluator (`Term.eval`)                  |

A bitfield is described only by its name, not tied to a specific register.
For example, the Arm `SCTLR` bitfield describes both `SCTLR_EL1` and, with
VHE, `SCTLR_EL2`. Comments in the TOML files document each bitfield: its
source, the choice of hardcoded values, and the registers it applies to.

## Syntax

```toml
[SCTLR]
size = 64

[[SCTLR.fields]]
name = "M"
start = 0
length = 1
default = 0

[[SCTLR.fields]]
name = "A"
start = 1
length = 1
hardcoded = 0

[[SCTLR.fields]]
name = "UMA"
start = 9
length = 1
default = 1
dynamic = true

# An unnamed field
[[SCTLR.fields]]
start = 17
length = 1
hardcoded = 0
...
```

Each toplevel table `[NAME]` of the file is a bitfield. `NAME` must be a valid
identifier, because it becomes a Rocq module name and part of the `mkNAME`
term function. Each field is a `[[NAME.fields]]` entry, so every field
declaration shows which bitfield it belongs to. A bitfield has the following
keys:

| Key      | Required | Description                                  |
|----------|----------|----------------------------------------------|
| `size`   | yes      | Total size in bits                           |
| `fields` | yes      | The list of fields, written `[[NAME.fields]]` |

Each field has the following keys:

| Key         | Required             | Description                                                     |
|-------------|----------------------|-----------------------------------------------------------------|
| `name`      | no                   | Name of the field, a valid identifier                           |
| `start`     | yes                  | Index of the lowest bit of the field                            |
| `length`    | yes                  | Length of the field in bits                                     |
| `default`   | one of the two       | Value of the field in the default value of the bitfield         |
| `hardcoded` | one of the two       | The only value the field is allowed to take                     |
| `dynamic`   | no (default `false`) | Whether the field is allowed to change, see `validate_change`   |

- `default` and `hardcoded` are mutually exclusive, but exactly one of them is
  required.
- A hardcoded field cannot be dynamic.
- Values are TOML integers, so `0x` and `0b` prefixes can be used.
- Field names are optional. Unnamed fields are typically reserved bits
  (`RES0`/`RES1`) and only get bit-level error messages.

## Checks

The generator rejects a file, with an error message and exit code 1, unless:

- the fields of each bitfield cover exactly the bits `0` to `size - 1`, without
  any gap or overlap;
- every value fits in the length of its field;
- the keys are the ones listed above, and their types are correct;
- field names are unique within a bitfield (bitfield names are unique because
  TOML forbids defining the same table twice);
- the names of the generated Rocq getters do not collide. For example, a field
  `M` of length 1 and a field `Mb` would both generate `getMb`.

## Generated Rocq

`ArmBitfields.v` contains one module per bitfield, named after the bitfield.
Each module is followed by `Export (hints)`. For the `SCTLR` example above:

```coq
Module SCTLR.
  Definition length : N := 64.
  #[export] Typeclasses Transparent length.

  Definition default : bv length := ...         (* all default and hardcoded values *)
  Definition hardcoded_mask : bv length := ...  (* bits of hardcoded fields *)
  Definition hardcoded_value : bv length := ... (* values of hardcoded fields *)
  Definition static_mask : bv length := ...     (* bits of non-dynamic fields *)

  Definition validate (v : bv length) : result string unit := ...
  Definition validate_change (old new : bv length) : result string unit := ...

  Definition getM (v : bv length) : bv 1 := bv_extract 0 1 v.
  Definition getMb (v : bv length) : bool := ...
  ...
End SCTLR.
Export (hints) SCTLR.
```

`length` is the `size` of the bitfield. It is typeclass transparent, and the
hint is exported, so instances on `bv 64` apply to `bv SCTLR.length`.

### `validate`

`validate v` checks that every hardcoded field of `v` has its hardcoded value.
The common case is a single mask-and-compare. When it fails, the error
describes the first mismatch, in increasing bit order:

- for a named field: `expected field A to have value 0b0 but got 0b1`. Values
  are printed with as many digits as the field has bits.
- for an unnamed field, bit by bit: `bit 17 expected to be 0 but got 1`.

### `validate_change`

`validate_change old new` checks that only dynamic fields differ between `old`
and `new`. Hardcoded fields are not dynamic, so they are covered too. On
failure, the error describes the first non-dynamic field that changed:

- `field M changed from 0b0 to 0b1 but is not dynamic`
- `bit 17 changed from 0 to 1 but is not dynamic` (unnamed fields)

`validate_change` does not check hardcoded values. Use `validate` for that.

### Getters

For each named field that is not hardcoded, there is `getF : bv length → bv n`,
where `n` is the length of field `F`. If the field has length 1, there is also
`getFb : bv length → bool`.

## Generated OCaml

`arm_bitfields.ml` describes each bitfield as a `Bitfield_fns.t` and registers
the term functions defined in `cli/lib/isla/bitfield_fns.ml`. For each
bitfield `NAME`, isla terms (in test files) can use:

- `mkNAME()`: the default value of the bitfield;
- `mkNAME(F1 = v1, F2 = v2, ...)`: the default value with fields `F1`, `F2`,
  ... set to `v1`, `v2`, ...

For example, `mkSCTLR(M = 1)` is the default `SCTLR` value with the MMU
enabled. A call is rejected if it sets a hardcoded field, an unknown field, or
the same field twice, or if a value does not fit in its field.

## Adding a bitfield or an architecture

To add a bitfield to an existing architecture, add a `[NAME]` table and its
`[[NAME.fields]]` to the architecture's TOML file. Everything else is
generated.

For a new architecture `Foo`:

1. Write `bitfields/Foo.toml`.
2. In `bitfields/dune`, add a rule generating `FooBitfields.v` and
   `foo_bitfields.ml` from it, like the rule for `Arm.toml`.
3. Add `copy` rules for the generated files where they are needed, like the
   ones in `ArchSemArm/dune` and `cli/lib/isla/dune`, and add `FooBitfields` to
   the `modules` of the Rocq theory.
4. To use the term functions in the CLI, register
   `Foo_bitfields.keyword_functions` and `Foo_bitfields.positional_functions`
   in `cli/lib/isla/term.ml`.
