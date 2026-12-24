# merkle-proof-lean

[![Lean CI](https://github.com/MousJB/merkle-proof-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/MousJB/merkle-proof-lean/actions/workflows/ci.yml)

A small Lean 4 formalisation of Merkle proofs. No Mathlib needed.

## What is proved

- `completeness`: an honest proof for a leaf rebuilds the root of the tree.
- `binding`: without hash collisions, two proofs with the same path shape and the
  same result have the same leaf and the same siblings.
- `soundness`: a proof accepted against the root shows the real leaf at that position.
- `findCollision_spec`: if two different proofs of the same shape give the same
  result, the function `findCollision` returns a real collision of the hash.

## Assumption

The hash function is abstract. `binding` and `soundness` assume it is injective (no
collisions). Real hash functions are not injective; it is only computationally hard to
find collisions. `findCollision_spec` makes no such assumption: it shows that anyone who
breaks binding has found a collision.

## Limits

- The verifier is assumed to know the path shape (left/right turns) of the leaf.
- Leaves and inner nodes have the same type, with no domain separation.

## Run

    lake build

This checks every proof and runs the examples in `Examples.lean`. To list the axioms
used by the theorems:

    lake env lean Axioms.lean

## Note

Written with the help of an AI assistant.
