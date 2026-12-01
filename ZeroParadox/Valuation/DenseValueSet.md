# A densely ordered value set: prior art, directions and fences

Ride-along for `ZeroParadox/Valuation/DenseValueSet.lean`. It adds the ℂ_[2] row beside the two
rows of `ZeroParadox/Order/CoverGap.lean` § II (the 2-adic norm order, which has a cover at every
doubling step, and the real absolute-value order, which has none).

## What the file states

- `cp2_norm_between`: between two distinct norm values of ℂ_[2] lies a third. From a nonzero `a`,
  the algebraic closure supplies `c` with `c ^ 2 = a * b`, so `‖c‖ ^ 2 = ‖a‖ * ‖b‖`; from `a = 0`,
  Mathlib's `NormedField.exists_norm_lt`.
- `cp2_norm_lift_no_covBy`: the order on ℂ_[2] lifted along the norm has no cover, through
  `lift_covBy_iff`.
- `Cp2ValueSet` and `Q2ValueSet` are the norms of nonzero elements, as subtypes of ℝ. The first is
  densely ordered (`cp2ValueSet_dense`), so no value has a first step (`cp2ValueSet_no_firstStep`,
  through `axb1_fails_everywhere_iff_dense`); in the second, the norm of 2 is covered by 1
  (`q2ValueSet_half_covBy_one`, through `q2_norm_gap`).
- `totallyDisconnected_not_imp_firstStep`: `Statement:` the implication from total disconnectedness
  of ℂ_[2] to a first step in its value set is false. `Reading:` CARRIER, one way: total
  disconnectedness does not give the step; non-density of the value set is what does
  (`axb1_fails_everywhere_iff_dense`).

## Directions

- One way only. `Statement:` for ℂ_[2], total disconnectedness does not imply a first step in the
  value set (`totallyDisconnected_not_imp_firstStep`, above). `Reading:` CARRIER: total
  disconnectedness does not give the step. The converse is not addressed here.
- In the value set's order, a first step exists iff the value set is not densely ordered: that is
  `axb1_fails_everywhere_iff_dense` (`ZeroParadox/Reals/OrderedField.lean`), both directions, and at
  0 of a linearly ordered commutative additive group (Mathlib's `AddCommGroup`, `LinearOrder`,
  `IsOrderedAddMonoid`) `cover_at_zero_iff_not_dense` (`ZeroParadox/Valuation/PolePassage.lean`).

## Standard names and prior art

- The property ℚ_[2] has here is a discrete valuation; Mathlib's name is `ValuativeRel.IsDiscrete`,
  and ℚ_[2] carries the instance (the `example` in § III).
- That the value group of a valuation extended to an algebraic closure is divisible is textbook:
  Novacoski and de Souza, arXiv:2308.13322, Remark 2.2, which cites Engler and Prestel, *Valued
  Fields*, p. 79. The step from divisible to densely ordered is this page's, not the remark's; for
  ℂ_[2] it is the square root in `cp2_norm_between`.
- Adjacent standard framing: Mathlib's `DenselyNormedField`, whose field `lt_norm_lt` gives a norm
  value strictly between any two reals `0 ≤ x < y`, density of the norm values in the reals rather
  than in their own order. `#synth DenselyNormedField ℂ_[2]` fails at the project's Mathlib pin
  (probe of 2026-12-01): no instance is registered, which settles nothing about whether one holds.
- A Lean statement that ℂ_[p]'s value group is densely ordered was not located as of 2026-11-30,
  searched as follows: grep of the pinned Mathlib for `DenselyOrdered` and `Divisible` beside
  `valueGroup` and `IsAlgClosed`; LeanExplore; GitHub code search for `PadicComplex` with
  `DenselyOrdered`, `CovBy` or `IsDiscrete`.

## Fences

- The first step meant is in the VALUE SET. In the norm order on the field, 0 of ℚ_[2] has no cover
  (`cover_at_zero_mirror`), and neither has 0 of ℂ_[2] (`cp2_norm_lift_no_covBy`).
- The value sets are subtypes of ℝ, not Mathlib's `ValueGroupWithZero`; no `ValuativeRel ℂ_[2]`
  instance is built, so `¬ ValuativeRel.IsDiscrete` is not stated for ℂ_[2].
- Spherical completeness is not addressed.
- Every footprint is `[propext, Classical.choice, Quot.sound]`; the two value-set types already carry
  it.
