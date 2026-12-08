# Cylinder sets in Cantor space: prior art, directions and fences

Ride-along for `ZeroParadox/Information/AgreementPoint.lean`. The carrier is Cantor space `ℕ → Bool`;
a node of the binary tree at depth `n` is the cylinder set `PiNat.cylinder x n`, the routes sharing
the first `n` letters of `x`.

## What the file states

- `cylinder_next_differs_iff`: two routes in the cylinder set of `x : ℕ → β` at depth `n` differ at
  position `n` iff `β` is nontrivial.
- `cylinder_next_differs` is the `Bool` case; `cylinder_next_forced` is its control on `ℕ → Unit`.
- `cylinder_agree_and_branch`: at every `x` and every depth `n`, agreement below `n` and a branch at
  `n`. The root is depth 0, where Mathlib's `PiNat.cylinder_zero` gives all of Cantor space.

## Directions

- `cylinder_next_differs_iff` holds in both directions. The other three are one-way statements.
- Toward the root the routes merge: Mathlib's `PiNat.cylinder_anti` nests the cylinder sets, and in
  the word tree the prefixes of a word form a chain with one lower cover
  (`ZeroParadox/Category/IgnoranceSeam.lean` § VII; `btree_down_chain` in
  `ZeroParadox/Valuation/DoublingAndTree.lean`).

## Prior art

- Cylinder sets of a product space are standard; Mathlib: `PiNat.cylinder`, `PiNat.mem_cylinder_iff`,
  `PiNat.cylinder_zero`, `PiNat.cylinder_anti`.
- ⊥ of the prefix order on words is `PrefixHist`'s `OrderBot` (`ZeroParadox/Computability/OffsetReader.lean`
  § V); a branch agreeing with another to depth `n` is `wordBranch_near`
  (`ZeroParadox/Order/DieBranches.lean`).

## Fences

- `Reading:` "agreement point" (Tim, 2026-12-07) names ⊥ of the prefix order. It is not
  `ZeroParadox/Information/Dial.lean` § X's "every tape is a local bottom", where a route is sent to
  ⊥ of `ℕ → Bool` by `xorOffset` under the pointwise order.
- Nothing here is stated across carriers.
- Footprints: `cylinder_next_forced` uses no axioms; the other three use `propext` and `Quot.sound`,
  with no `Classical.choice`.
