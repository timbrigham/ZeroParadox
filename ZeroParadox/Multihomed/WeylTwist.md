# Twisted commutation from an eigenfunction of a pullback: sources and search record

Ride-along for `ZeroParadox/Multihomed/WeylTwist.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the sources and the prior-art search.

## Standing

The lemma `weyl_eigen` is elementary: if `φ (σ x) = λ * φ x` for every `x`, then multiplying by `φ`
and then pulling back along `σ` equals `λ` times pulling back and then multiplying. Its character
cases (`weyl_char`, `weyl_addChar`) are the commutative-monoid form of the Weyl commutation relation
between a translation and multiplication by a character. What the file adds is the factoring: four
identities the corpus proved separately are re-derived from it.

- `phaseZ_shiftX` (`ZeroParadox/State/QubitMerminSquare.lean`) and `walsh_wordTape_levelFlip`
  (`ZeroParadox/Information/WalshTensor.lean`): `weyl_addChar` at the Walsh character `walshChar`, an
  additive character of `Fin n → Fin 2`, after `levelFlip_eq_add` rewrites a level flip as a translation.
- `dTwist_conj_mul` (`ZeroParadox/Multihomed/TwoAdicBend.lean`): `weyl_char` at `twoAdicChar`, a
  character of the unit group of `ℚ_[2]`.
- `bendTwist_conj` (`ZeroParadox/Multihomed/BendDie.lean`): `weyl_char` at `bendChar`, a character of
  the unit group of `ℂ`.
- `bendFive_conj` (`ZeroParadox/Multihomed/BendDie.lean`): `weyl_eigen` directly. The sector multiplier
  is an eigenfunction of `z ↦ ζ z` (`bendSectorMult_eigen`) and is not a character
  (`bendSectorMult_not_char`), so this instance needs the eigenfunction form, not the character form.

## What the probe measured

The scratch probe compiled every port before landing. Two measured failures are kept as controls.

- At `0` of `ℚ_[2]` and at `0` of `ℂ` the multipliers fail the eigen-equation
  (`dTwistMult_not_eigen_zero`, `bendTwistMult_not_eigen_zero`). Mathlib's `Padic.valuation 0` and
  `Real.log 0` are both `0`, so the multiplier takes the value `1` at the point `0`. The `_via_weyl`
  corollaries therefore apply the lemma on the unit group and treat `z = 0` separately.
- `control_indicator`: the indicator of `0` on `ZMod 3` is not an eigenfunction of `1 + ·`, and no
  integer `λ` makes the conclusion of `weyl_eigen` hold, already at `f = 1`.

## Formal prior art

For the Walsh and Pauli instance, the formal prior art (the Weyl relation as matrices, a Walsh character
in another Lean repository) is recorded in `ZeroParadox/State/QubitMerminSquare.md` and
`ZeroParadox/Information/WalshTensor.md`. It is not repeated here.

## Search record (2026-12-06)

Each negative is "not located as of 2026-12-06, searched as follows".

- Corpus: `ZeroParadox/**` searched case-insensitively for
  `eigenfunction|twisted commut|Weyl commut|Heisenberg.?Weyl`. The hits are the Vladimirov-operator
  eigenfunctions in `ZeroParadox/Valuation/` (`PadicKozyrev`, `PadicWavelet`, `PadicCharacter` and others)
  and the Weyl relation `phaseZ_shiftX` in `ZeroParadox/State/QubitMerminSquare.lean`. None of them
  states the general eigenfunction lemma.
- Pinned Mathlib (`.lake/packages/mathlib/Mathlib`): searched case-insensitively for
  `eigenfunction|Weyl commutation|Heisenberg.?Weyl|translation.*modulation|modulation.*translation`,
  with no hits.
- `exact?` against all of Mathlib was run on three goals: the statement of `weyl_eigen`, its pointwise
  form, and the statement of `weyl_addChar`. Each returned "could not close the goal". This null is
  uninformative: `exact?` searches for a single closing lemma, and the proof here is one rewrite
  followed by `mul_assoc`.
- GitHub code search and the literature ladder (prior-art steps 3 and 4) were not run for this file.
