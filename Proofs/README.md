# Bug quantification proofs for this workload

This branch has native Rocq proofs, with no extraction, of the bug-quantification claims for all 15 mutants of this workload (`../Src`, at `80901a5e`). The same claims are proved in Lean over Aeneas-extracted Rust for the 13 mutants that the Rust version of the workload shares.

## Claims per mutant

`rbt/<mutant>/Claims.v` proves these claims:

| claim | statement |
|---|---|
| bug soundness | valid ∧ b ⇒ ¬P on Sb |
| fix soundness | ¬b ⇒ Sb = Sf (or, for `miscolor_delete`, `miscolor_join_1` and `miscolor_join_2`, the refined claim α(Sb) = α(Sf), with α = (in-order list, isRBT) and a factoring lemma `P_factors`) |
| fix correctness | valid ∧ b ⇒ P on Sf |
| exact footprint | `footprint_sound` / `footprint_exact` (r ⇒ Sb = Sf, ¬r ⇒ Sb ≠ Sf) |

For `miscolor_join_2`, `dd_refined` also covers the metamorphic DeleteDelete property: if all four of its delete calls are outside b, it holds on both Sb and Sf.

The mutants are `insert_1`, `insert_2`, `insert_3`, `delete_4`, `delete_5`, `miscolor_insert`, `miscolor_delete`, `miscolor_balLeft`, `miscolor_balRight`, `miscolor_join_1`, `miscolor_join_2`, `no_balance_insert_1`, `no_balance_insert_2`, `swap_bc` and `swap_cd`.

## Predicates

The predicate b is in `rbt/<mutant>/Pred.v`.
- For the 13 mutants shared with the Rust workload, b is a faithful translation of the blind Rust predicate, written by a model that did not see the fix.
- For `swap_bc` and `swap_cd`, b was written blind directly in Rocq. Both are structural (a condition on the tree and the key), and on 1,229,808 enumerated cases each matches ¬P exactly.
- `triage/<mutant>/` holds what the predicate author saw (`INFO.md`) and their report.

**The `etna.toml` witnesses for `swap_bc` and `swap_cd` are placeholders that do not fail.** Failing witnesses, found by evaluating the buggy code, are in `triage/swap_bc/INFO.md` and `triage/swap_cd/INFO.md`. For example, for `swap_cd`: t = `T B (T R E 2 0 E) 3 0 (T R E 4 0 E)`, inserting 1.

## Trust

`rbt/ASSUMPTIONS.txt` has the `Print Assumptions` output for all 126 main theorems:

- 60 are "Closed under the global context".
- The other 66, for the delete mutants, depend only on `Base.fuel : nat`. This is `Axiom fuel : nat` from the workload itself (`../Src/Impl.v:43`), the recursion bound of `_join`. Each of those theorems carries the hypothesis `2 · size t < fuel`, so it holds for every `fuel` meeting that bound.

There is no `Admitted` and no `admit`.

## Build

The build uses Coq 8.20 from nixpkgs, plus ExtLib. Spec.v needs QuickChick from alpaylan/QuickChick@`7f148351` (programmable-pbt); stock QuickChick 2.1.1 and 2.2.0 lack `-=>` and `Derive Instance`.

To build, from `Proofs/`: `sh tools/coqenv.sh sh tools/build.sh`. That generates the `Makefile` from `_CoqProject` and runs `make`. (`tools/crun.py` wraps the build in a memory cap, but it relies on a helper that is not on this branch.)

`rbt/gen/` is generated from `../Src/Impl.v` and `../Src/Spec.v` by `tools/gen.py`, which expects a clone of this repository under `~/.cache/ephyra-verus/repos/etna-rocq-rbt`.
