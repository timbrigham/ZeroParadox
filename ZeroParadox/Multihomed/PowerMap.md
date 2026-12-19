# PowerMap — the power map on `OnePoint ℂ`: fibres, branch points and the turns

Ride-along companion to `ZeroParadox/Multihomed/PowerMap.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` §§ XXXVI and XXXVIII.

## Formal Overview (AI-assisted)

`powOnePoint n` is `z ↦ z ^ n` on ℂ extended to the one-point compactification `OnePoint ℂ` (the
Riemann sphere) by `∞ ↦ ∞`, Mathlib's `OnePoint.map`. Below, `0` is `0` of ℂ and `∞` is `∞` of
`OnePoint ℂ`, a point of that carrier.

- § I. For `0 < n` and `w ≠ 0` there are exactly `n` solutions of `z ^ n = w`
  (`pow_fibre_ncard_of_ne_zero`); over `0` the only one is `0` (`pow_fibre_zero`), and over `∞` only
  `∞` (`powOnePoint_fibre_infty`, with `powOnePoint_fibre_coe` for finite points). For `n ≥ 2` the
  one-point fibres are exactly those over `0` and `∞` (`powOnePoint_fibre_ncard_one_iff`); for
  `n = 1` every fibre is one point (`powOnePoint_one_fibre_ncard`).
- § II. For `0 < n`, a fibre over `w` is one orbit of the turn `bendTurn n = exp(2πi/n)`
  (`pow_fibre_eq_orbit_bendTurn`); the `example` after it, the same for any primitive `n`-th root,
  is proved by Mathlib's `IsPrimitiveRoot.nthRoots_eq`.
- § III. Scaling by `c` leaves `z ↦ z ^ n` unchanged iff `c ^ n = 1`, on ℂ (`pow_scale_symm_iff`) and
  on `OnePoint ℂ` (`powOnePoint_scale_symm_iff`).
- § IV. For `n ≥ 2`, the one-point fibres are the fixed points of `lmScale c` for any `c ≠ 0`, `c ≠ 1`
  (`powOnePoint_branch_iff_isFixedPt`, from `scale_isFixedPt_iff`). The hypothesis is only `c ≠ 1`:
  the `example` after it is `c = 2`, which is no root of unity (the `example` after that,
  `¬ IsOfFinOrder (2 : ℂ)`), so this coincidence is not specific
  to the turns; what § III adds for the turns is that they are the scalings preserving the power
  map. `powOnePoint_zero_infty_iff`: for `0 < n`, the map sends `x` into `{0, ∞}` iff `x` is in it.
- § V. In `ℚ_[2]` no `x` has `x ^ 2 = 2` (`q2_two_not_sq`, by the valuation: `2 v(x) = 1`); the
  `example` after it points at `tb_sq_ne_neg_one` for `-1`. There the fibre of squaring is empty.

Not proved here: holomorphy, local multiplicities, degree or ramification of the power map.

Axiom footprints: the `PurityCheck` section at the end of `PowerMap.lean`; every declaration shows
`[propext, Classical.choice, Quot.sound]`.

## Prior art

- TauCeti, github.com/TauCetiProject/TauCeti at commit `7208676`,
  `TauCeti/Analysis/Complex/RiemannSurface/PowerMap.lean`, outside this project's dependency closure,
  read at source. It takes the same map, "this extension is Mathlib's `OnePoint.map`", and proves:
  `TauCeti.RiemannSurface.localMultiplicity_onePointMap_pow_zero` and `_infty` (local multiplicity
  `n` at `0` and at `∞`), `localMultiplicity_onePointMap_pow_coe_of_ne_zero` (`1` elsewhere, for
  `n ≠ 0`), `degree_onePointMap_pow` ("has degree `n`"), `ramificationDegree_onePointMap_pow`
  ("ramification degree `2 (n - 1)`") and `FiniteHolomorphicMap.branchValues_spherePow_subset` ("its
  branch values lie in `{0, ∞}`"). Those are stated with multiplicities and holomorphy; § I here
  counts points of fibres and proves both directions of the one-point characterization for
  `n ≥ 2`, which the TauCeti file states as an inclusion of branch values.
- § V, outside this project's dependency closure, read at source. TauCeti at commit `7208676`,
  `TauCeti/NumberTheory/LocalField/Padic.lean`: `Padic.not_isSquare_neg_one_of_mod_four_ne_one`
  (`p % 4 ≠ 1` gives `¬ IsSquare (-1 : ℚ_[p])`), whose case `p = 2` is the instance
  `Fact (¬ IsSquare (-1 : ℚ_[2]))`, the content of the `example` on `-1` (`tb_sq_ne_neg_one`). atlas-lean,
  github.com/facebookresearch/atlas-lean at commit `2424417`,
  `library/MathlibExt/NumberTheory/Padics/SquareClasses.lean`: `Padic.isSquare_two_zpow_mul_iff`
  (`IsSquare (2 ^ r * u) ↔ Even r ∧ PadicInt.toZModPow 3 u = 1` for `r : ℤ` and `u` a unit of
  `ℤ_[2]`), whose case `r = 1`, `u = 1` covers `q2_two_not_sq`.
- Mathlib at the pin: `IsPrimitiveRoot.nthRoots_eq`, `IsPrimitiveRoot.card_nthRoots`,
  `IsPrimitiveRoot.nthRoots_nodup`, `IsAlgClosed.exists_pow_nat_eq`, `Complex.isPrimitiveRoot_exp`,
  `Padic.valuation_pow`, `Padic.valuation_p`. On 2026-12-18 `exact?` at the pin closed none of: the
  statements of `pow_fibre_ncard_of_ne_zero`, `pow_fibre_zero`, `pow_scale_symm_iff` and
  `q2_two_not_sq`, and "no `x : ℚ_[2]` has `x ^ 2 = -1`". The nulls are uninformative.
- Corpus: `lmScale`, `lm_scale_some`, `lm_scale_infty` (`ZeroParadox/Multihomed/LimitMotion.lean`);
  `bendTurn`, `bendTurn_eq` (`ZeroParadox/Multihomed/BendDie.lean`); `scale_isFixedPt_iff`,
  `tb_sq_ne_neg_one` (`ZeroParadox/Multihomed/TwoAdicBend.lean`).
