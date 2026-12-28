# Sail VM promise-first normalization

Build the development and the runner regressions from the repository root.

```sh
dune build @all @proof @proof-current @proof-sail
dune build @ArchSemArm/tests/runtest @cli/tests/logs/runtest
```

The CLI and `From ArchSemArm Require Import ArmInst VMPromising.` select
`DefaultSearch`. The theorems below use
`From ArchSemArm Require Import ArmInst NormalizationVM.`, which selects
`NormalizationSearch` for both the VM handlers and the generic runners.
Both instances use the same coherence checks, including the bound from
outstanding overlapping writes, and clear the exclusive monitor on ERET.

| Operation | DefaultSearch | NormalizationSearch |
| --- | --- | --- |
| Direct instruction | Update the executing thread | Also deliver fresh events to the other threads in creation order, each with its history prefix |
| Candidate search | Discard stopped or terminated branches with outstanding promises | Keep candidates from instruction prefixes even if later execution discards |
| Cached search | Prune a batch with an empty thread enumeration and deduplicate validated register maps | Explore promises from the other threads and validate complete combinations of final thread states |
| TLBI order | Swap disjoint pairs and pairs with the same issuer and DSB epoch | Swap only disjoint pairs |
| CSE time | Use the reduced set of relevant timestamps | Enumerate every time from the pre-view up to the first outstanding promise or the end of memory |
| TLB lookup | Propagate a failing lookup and keep the first representative of a merge class | Keep successful paths alongside path errors and select the lexicographically smallest walk |
| Last-level invalidation | Visit allocated entries | Skip entries whose history is empty after rollback |

## What the theorems compare

`VMFinal.trace_final_state_equiv` compares terminating mixed traces and
promise-first traces. A step of `VMNormalization.Mixed` executes an
instruction or emits a promise. The latter requires an event found by a
thread enumeration with some finite fuel before the commuting filter,
and a successful `PState.promise`. Each promise can use a different budget.
This definition does not require the appendix's re-certification of all
outstanding promises after every step.

`VMFinal.runner_final_state_equiv` and `VMFinal.promise_first_normalization`
compare the direct and uncached promise-first runners.
`VMEnumCacheEquiv.final_state_equiv` compares the direct and cached runners.
`VMEnumCacheEquiv.uncached_cached_final_state_equiv` connects the two
promise-first runners. Each side quantifies over its own fuel and termination
proof for the same architectural state. The comparison covers validated
final states, with BBM checked when enabled. It makes no claim about equal
fuel, errors, undefined behaviour or the default search optimizations.

All four statements and the trace equivalence require
`VMSailNoSelfModifying`. Writes in observed histories and intermediate
Sail prefixes must miss the code region. The region must cover every
physical instruction fetch after translation.

## Regression witnesses

- `PromiseFirstSailVMTLBIOrder.v` checks that both configurations allow
  two VMALLE1IS broadcasts separated by DSB ISH.
- `../tests/VMPromisingSwapTest.v` checks the same two certified promise
  orders in both configurations. With all CSE times the issuing thread has
  two valid completions in the original order and none after the swap.
  The default search has none in either order for this input.
- `PromiseFirstSailVMRunnerFuelGap.v` checks the same architectural result
  at fuel 21 for the direct runner and 18 for both promise-first runners.
  The witness uses distinct write addresses and DMB SY to keep the required
  order under the overlap checks.

The Dune proof aliases select the current development. The older
`UMPromisingFacts`, `VMPromisingFacts` and corresponding `FinalEquiv`
files record the previous API.
