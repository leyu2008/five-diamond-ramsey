# Lean verification

The development uses Lean 4.19.0 and Mathlib v4.19.0. It corresponds to Sections 1–4 of the [general bound manuscript](../manuscripts/general-bound.md).

| File | Verified content |
| --- | --- |
| [Rearrangement.lean](RkD5/Rearrangement.lean) | Uniform subset distribution under a finite permutation, invariance of exterior vertices, the factor-two donation comparison, the rearrangement kernel, and arithmetic budgets |
| [LocalCharges.lean](RkD5/LocalCharges.lean) | Uniqueness of a two-set lying in at least three of at most four three-sets, and the local sum bounds for gaps five, six, and seven |
| [TwoPass.lean](RkD5/TwoPass.lean) | Conversion of source and target inequalities into a total transfer inequality, and composition of the two transfers |
| [Audit.lean](RkD5/Audit.lean) | Axiom reports for the principal declarations. [Recorded output](audit-output.txt) |

The rearrangement theorem represents the two conditional partitions by a finite equivalence and takes the common midpoint score as an input. The two-pass theorem takes the local source and target charge tables as inputs. Instantiating these interfaces for the actual colored Boolean lattice and donation process, formalizing the gap-four combinatorial bound, and connecting the remaining estimates to the final Ramsey bound are pending.

## Reproduction

With Elan installed, run the following commands from this directory.

```sh
lake update
lake exe cache get
lake build
lake env lean RkD5/Audit.lean
```
