# ThreeMotions: two kinds of scaling and adding one, side by side

Ride-along companion to `ZeroParadox/Multihomed/ThreeMotions.lean`. The mathematics is known (Sources); most of it was
already in this corpus, and this page puts it in one place.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLII.

## What is proved

`K` is a normed field and `×c` is multiplication by `c ≠ 0` on `OnePoint K`, with `∞` fixed (`lmScale c`).

| Motion | Fixed points | Which end attracts |
|---|---|---|
| `×c`, `‖c‖ ≠ 1` (loxodromic) | `0` of `K` and `∞` | one attracts, the other repels |
| `×c`, `‖c‖ = 1`, `c ≠ 1` (elliptic) | `0` of `K` and `∞` | neither attracts, neither repels |
| `x ↦ x + 1` (parabolic) | `∞` only | over `ℝ`, every orbit tends to `∞`, forwards and backwards; over `ℚ_[2]`, no orbit from a point of `ℚ_[2]` does, either way |

- § I. The first two rows are `scale_three_cases`, for `K` nontrivially normed with compact closed balls. Over any normed
  field, the distance to `0` of `K` is kept at every point and every step iff `‖c‖ = 1` (`scale_norm_kept_iff`), and for
  `‖c‖ ≠ 1` the attraction is uniform off neighbourhoods of the ends (`scale_north_south_iff`, `scale_south_north_iff`,
  `ZeroParadox/Multihomed/ContractingMultiplierConj.lean`).
- § II. Where `1 ≠ 0`, `∞` is the only fixed point of adding one (`addOne_isFixedPt_iff`). Over `ℝ`, from every start, both
  time directions tend to `∞` (`real_addOne_both_ways`). Over `ℚ_[2]` neither does, and along the steps `2 ^ k` each comes
  back to its start (`q2_addOne_both_ways`, from § XI of `ZeroParadox/Valuation/RiemannSphere.lean`).
- § III. In the coordinate `w = 1/z`, adding one is `w ↦ w / (1 + w)` (`addOne_from_infty`), and over `ℝ` the orbit of 1 is
  `1 / (n + 1)` (an `example`). If the ratios of the norms of successive terms tend to 1, the sequence is not `O(c ^ n)` for any
  `‖c‖ < 1`, and `c ^ n` is `o` of it (`isLittleO_pow_of_ratio_one`). So over `ℝ`, from every start and in both time directions,
  adding one approaches `∞`, in the coordinate `1/z`, more slowly than any contracting multiplier approaches `0` of its field
  (`real_addOne_slower`).
- § IV. For `r > 0` the point `r exp(it)` is never `0` of `ℂ`, and its real part is 0 exactly at the odd multiples of `π / 2`
  (`circle_ne_zero_re_eq_zero_iff`): a readout that is 0 where the point is not.
- § V. Over `ℝ`, the gap `(1 + 1/n) ^ (n + 1) - (1 + 1/n) ^ n` is `(1 + 1/n) ^ n / n` (`expGap_eq`). Divided by the orbit of 1
  under adding one, read in the coordinate `1/z`, it tends to `Real.exp 1`, Euler's number; so it tends to 0, and the ratios of
  its successive terms tend to 1 (`expGap_rate`). By § III it is not `O(c ^ n)` for any `‖c‖ < 1` (`expGap_slower`).

`Statement:` INVERSION. Run backwards, `×c` is `×c⁻¹`, and read from `∞` it is `×c⁻¹` too (an `example` in § I). Each exchanges
the attracting and the repelling end, and keeps the case `‖c‖ = 1`. Adding one has a single end: over `ℝ` both time
directions run to it.

`Statement:` CARRIER. Adding one over `ℝ` and over `ℚ_[2]` are two motions on two carriers. Both fix `∞` only; the orbits
differ.

## Controls

- `c = 1` has norm 1 and fixes every point, so `c ≠ 1` is needed in the second row (an `example`).
- In characteristic `p`, `p` steps of adding one fix every point (an `example`).
- `z ↦ -1/z` fixes no point of `OnePoint ℝ` (an `example`), so the three rows are not every Möbius map over `ℝ`.
- Ratios tending to 1 do not make a sequence tend to 0: the constant sequence 1. The ratio hypothesis is used: `(1/2) ^ n`
  (two `example`s).
- At `r = 0` the point `r exp(it)` is `0` of `ℂ` (an `example`).
- The gap of § V is not an orbit of adding one in the coordinate `1/z`: one step from its value 2 at `n = 1` gives `2/3`,
  and its value at `n = 2` is `9/8` (an `example`). § V compares rates only.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- That every Möbius map with a fixed point, other than the identity, is conjugate to one of the three.
- A rate over `ℚ_[2]`: there adding one does not tend to `∞`. § V is over `ℝ` only.

## Sources

- The three types. Y. Wang and J. Yang, "On p-adic Möbius maps", arXiv:1512.01305v1 (2015), p. 11, Proposition 3.3, over `ℂ_p`: a
  map is parabolic if conjugate to `z ↦ z + 1`, elliptic if conjugate to `z ↦ k z` with `|k| = 1`, `k ≠ 1`, and loxodromic
  if conjugate to `z ↦ k z` with `|k| > 1`.
- The dynamics over a complete non-Archimedean field `k`. R. Dujardin and C. Favre, "Degenerations of SL(2, C) representations and Lyapunov
  exponents", arXiv:1803.07324v1 (2018), p. 12, Proposition 2.2, for elements of PGL(2, `k`) other than the identity: one attracting and one
  repelling fixed point, or a fixed point in the hyperbolic space. They count parabolic maps, those conjugate to
  `z ↦ z + 1`, among the elliptic ones. Y. M. He and C. Wu, "Basmajian's identity over non-Archimedean local fields",
  arXiv:2212.09992v2 (2024), p. 8, Proposition 3.2, restate it with credit.
- North-south dynamics: A. Lonjou, P. Przytycki and C. Urech, arXiv:2307.01334v2, p. 11; what is theirs is in
  `ZeroParadox/Multihomed/ContractingMultiplierConj.md`, Sources.
- Ratios tending to 1. L. Hoessly and C. Mazza, "Stationary distributions and condensation in autocatalytic CRN",
  arXiv:1809.07361v4 (2019), p. 20, Remark 5.9: for positive real numbers `a_m` with ratios tending to 1 and every `α > 0`, some
  constant `C` has `C⁻¹ exp(-α m) ≤ a_m ≤ C exp(α m)`. The lower bound gives `isLittleO_pow_of_ratio_one` for such sequences. They
  indicate the argument in one sentence.
- Rates by type. F. J. Cruz-Zamorano and K. Zarvalis, "Extremal rate of convergence in discrete hyperbolic and parabolic dynamics",
  arXiv:2510.12501v1 (2025), for holomorphic self-maps of the upper half-plane without a fixed point there, orbits
  running to `∞`. P. 2: with angular derivative `α > 1` at `∞` (hyperbolic), orbits grow at least like `α ^ n`; for parabolic
  maps of positive hyperbolic step, at least like `n`. P. 24, Lemma 8.2: read in the disc, such a parabolic map has the slowest rate iff `n` times
  the distance to the limit point converges to a positive number. Here the maps are `×c` and `x ↦ x + 1`, on `OnePoint ℝ` for the second.
- The gap of § V. The limit of `(1 + 1/n) ^ n` is Mathlib's `Real.tendsto_one_add_div_pow_exp`, and that `(1 + 1/n) ^ n` and
  `(1 + 1/n) ^ (n + 1)` bracket Euler's number is classical. The gap with its rate: not located as of 2026-12-29, searched in Mathlib, the
  pinned repositories, GitHub code search in Lean, theoremsearch, Metamath's `set.mm` and the open web. It takes a few lines from that limit.
- The p-adic side of adding one, in Lean: [SamPease/GSpinGGP](https://github.com/SamPease/GSpinGGP) at commit
  `3884ddffda17bf87d3708fc891e2c5d16799639c`, `GSpinGGP/TraceFormula/Basic.lean`, `exists_isCompact_zpow_of_isNilpotent`: over an ultrametric
  nontrivially normed field with compact closed balls, all integer powers of one unit `u` of a finite-dimensional algebra, with `u - 1` nilpotent, lie in one
  compact set of units. Read, not built. It is about the powers of one element. Orbits of adding one over `ℚ_p`:
  `ZeroParadox/Valuation/RiemannSphere.md` § XI.
