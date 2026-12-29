# ThreeMotions: two kinds of scaling and adding one, side by side

Ride-along companion to `ZeroParadox/Multihomed/ThreeMotions.lean`. The three motions and their rates are known (Sources), and most
of §§ I to IV was already in this corpus; this page puts it in one place. What was located of § V is under Sources.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLII.

## What is proved

`K` is a normed field and `×c` is multiplication by `c ≠ 0` on `OnePoint K`, with `∞` fixed (`lmScale c`).
In the last column, the first two rows are for `K` nontrivially normed with compact closed balls.

| Motion | Fixed points | Which end attracts |
|---|---|---|
| `×c`, `‖c‖ ≠ 1` (loxodromic) | `0` of `K` and `∞` | one attracts, the other repels |
| `×c`, `‖c‖ = 1`, `c ≠ 1` (elliptic) | `0` of `K` and `∞` | neither attracts, neither repels |
| `x ↦ x + 1` (parabolic) | `∞` only | over `ℝ`, every orbit tends to `∞`, forwards and backwards; over `ℚ_[p]`, `p` any prime, no orbit from a point of `ℚ_[p]` does, either way |

- § I. The first two rows are `scale_three_cases`. For `‖c‖ < 1`, that `0` of `K` attracts, and for `1 < ‖c‖`, both halves, hold over
  any normed field (`scale_ends_normed`). Over any normed
  field, the distance to `0` of `K` is kept at every point and every step iff `‖c‖ = 1` (`scale_norm_kept_iff`), and for
  `‖c‖ ≠ 1` the attraction to one end is uniform off each neighbourhood of the other (`scale_north_south_iff`, `scale_south_north_iff`,
  `ZeroParadox/Multihomed/ContractingMultiplierConj.lean`).
- § II. Where `1 ≠ 0`, `∞` is the only fixed point of adding one (`addOne_isFixedPt_iff`). Over `ℝ`, from every start, both
  time directions tend to `∞` (`real_addOne_both_ways`). Over `ℚ_[p]`, for every prime `p`, from a start in `ℚ_[p]`, neither does, and along
  the steps `p ^ k` each tends to its start (`padic_addOne_both_ways`; `q2_addOne_both_ways` is the case `p = 2`, also in § XI of
  `ZeroParadox/Valuation/RiemannSphere.lean`).
- § III. In the coordinate `w = 1/z`, adding one is `w ↦ w / (1 + w)`, with `-1` sent to `∞` (`addOne_from_infty`), and over `ℝ` the orbit of 1 is
  `1 / (n + 1)` (an `example`). If the ratios of the norms of successive terms tend to `L`, the sequence is not `O(c ^ n)` for any
  `‖c‖ < L`, and `c ^ n` is `o` of it (`isLittleO_pow_of_ratio_tendsto`; `isLittleO_pow_of_ratio_one` is the case `L = 1`). So over any
  normed field in which `‖n‖` tends to infinity for natural `n`, from every start in that field and in both time directions, adding one approaches `∞`, in the
  coordinate `1/z`, more slowly than any contracting multiplier approaches `0` of its field (`addOne_slower`; `real_addOne_slower` is the case `ℝ`).
- § IV. For real `r ≠ 0` the point `r exp(it)` is never `0` of `ℂ`, and its real part is 0 exactly at the odd multiples of `π / 2`
  (`circle_ne_zero_re_eq_zero_iff`): a readout that is 0 where the point is not.
- § V. Over `ℝ`, the gap `(1 + 1/n) ^ (n + 1) - (1 + 1/n) ^ n` is `(1 + 1/n) ^ n / n` (`expGap_eq`). Divided by the orbit of 1
  under adding one, read in the coordinate `1/z` (the gap at `n + 1` by the orbit after `n` steps, `1 / (n + 1)`), it tends to
  `Real.exp 1`, Euler's number; so it tends to 0, and the ratios of
  its successive terms tend to 1 (`expGap_rate`). By § III it is not `O(c ^ n)` for any `‖c‖ < 1` (`expGap_slower`).

`Statement:` INVERSION. Over any normed field, run backwards, `×c` is `×c⁻¹`, and read from `∞` it is `×c⁻¹` too (an `example` in
§ I). Each exchanges `‖c‖ < 1` and `1 < ‖c‖`, and keeps the case `‖c‖ = 1`; so, for `K` nontrivially normed with compact closed balls,
each exchanges the attracting and the repelling end (`scale_three_cases`). Adding one has a single end: over `ℝ` both time
directions run to it.

`Statement:` CARRIER. Adding one over `ℝ` and over `ℚ_[p]` are two motions on two carriers. Both fix `∞` only; the orbits
differ.

## Controls

- `c = 1` has norm 1 and fixes every point, so `c ≠ 1` is needed in the second row (an `example`).
- In characteristic `p > 0`, `p` steps of adding one fix every point (an `example`).
- `z ↦ -1/z` fixes no point of `OnePoint ℝ` (an `example`), so the three rows are not every Möbius map over `ℝ`.
- Ratios tending to 1 do not make a sequence tend to 0: the constant sequence 1. The ratio hypothesis is used: `(1/2) ^ n`
  (two `example`s).
- `z ↦ -z` over `ℚ_[3]` is elliptic, and `3 ^ n` steps of it send `z` to `-z` for every `n` (an `example`).
- `‖n‖` tends to infinity in `ℂ` and does not in any `ℚ_[p]` (two `example`s), so `addOne_slower` says nothing over `ℚ_[p]`.
- At `r = 0` the point `r exp(it)` is `0` of `ℂ` (an `example`).
- The gap of § V is not an orbit of adding one in the coordinate `1/z`: one step from its value 2 at `n = 1` gives `2/3`,
  and its value at `n = 2` is `9/8` (an `example`). § V compares rates only.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- That every Möbius map with a fixed point, other than the identity, is conjugate to one of the three.
- A rate over `ℚ_[p]`: there adding one does not tend to `∞`. § V is over `ℝ` only.
- Whether `∞` repels for `‖c‖ < 1` without compact closed balls: the proof here uses them.

## Sources

- The three types. Y. Wang and J. Yang, "On p-adic Möbius maps", arXiv:1512.01305v1 (2015), p. 11, Proposition 3.3, over `ℂ_p`: a
  map is parabolic if conjugate to `z ↦ z + 1`, elliptic if conjugate to `z ↦ k z` with `|k| = 1`, `k ≠ 1`, and loxodromic
  if conjugate to `z ↦ k z` with `|k| > 1`.
- The three types by their orbits. K. Biswas, "On Moebius and conformal maps between boundaries of CAT(-1) spaces", arXiv:1203.6212v3
  (2013), p. 5, Theorem 1.9: a Moebius self-map of the boundary of a proper geodesically complete CAT(-1) space is of exactly one of three types:
  elliptic, its iterates uniformly bi-Lipschitz; parabolic, with a unique fixed point to which every orbit tends in both time directions;
  hyperbolic, with two fixed points, every other orbit tending to one forwards and to the other backwards. That theorem states no rate.
- Over `ℂ`. Z. Rong, "Hypercyclic and mixing composition operators on H^p", arXiv:2207.05274v2 (2023), p. 3, Proposition 2.4, for automorphisms
  of the unit disc: the same two orbit statements for the parabolic and the hyperbolic case, credited there to a book not opened here. In Lean, on `OnePoint ℂ`:
  [google-deepmind/formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022) at commit
  `3945eb921d3385b07ded8c4eca6bd2645f624f10`, `arxiv/2207.05274/Papers/arxiv_2207_05274/LinearFractionalOrbits.lean`, `parabolic_orbit_tendsto`
  and `hyperbolic_orbit_tendsto`, the second for a positive real multiplier. Read, not built.
- The dynamics over a complete non-Archimedean field `k`. R. Dujardin and C. Favre, "Degenerations of SL(2, C) representations and Lyapunov
  exponents", arXiv:1803.07324v1 (2018), p. 12, Proposition 2.2, for elements of PGL(2, `k`) other than the identity: one attracting and one
  repelling fixed point, or a fixed point in the hyperbolic space. They count parabolic maps, those conjugate to
  `z ↦ z + 1`, among the elliptic ones, and say of the elliptic case, when the residue field has characteristic `p > 0`, that `γ ^ (p ^ n)` tends to
  the identity. For adding one over `ℚ_[p]` that is the return along the steps `p ^ k`, the only case used here. It does not hold for
  every elliptic map: `z ↦ -z` over `ℚ_[3]` (Controls). Y. M. He and C. Wu, "Basmajian's identity over non-Archimedean local fields",
  arXiv:2212.09992v2 (2024), p. 8, Proposition 3.2, restate it with credit.
- `×c` and adding one over finite extensions of the p-adic numbers, by the size of `c`: S. Fan and L. Liao, arXiv:1401.1062v2, pp. 15-16.
- North-south dynamics: A. Lonjou, P. Przytycki and C. Urech, arXiv:2307.01334v2, p. 11; what is theirs is in
  `ZeroParadox/Multihomed/ContractingMultiplierConj.md`, Sources.
- Ratios tending to `L`. The geometric lower bound used in the proof is also the step in Mathlib's `not_summable_of_ratio_norm_eventually_ge` and
  `not_summable_of_ratio_test_tendsto_gt_one`, the divergence half of the ratio test, over a seminormed group. For nonzero real terms it is part of
  inequality (1), p. 5, in V. Rayskin, arXiv:1804.10056v8, in the proof of Theorem 2.3: if the ratios have a limit, the roots have the same limit. The form with
  `o` and `O`, with `c` in a seminormed ring in which `‖1‖ = 1`, was not located as of 2026-12-29, searched as follows: the pinned Mathlib; theoremsearch, informal and formal phrasings;
  LeanExplore; GitHub code search for Lean, Agda, Rocq and Isabelle; pinned public repositories; Reservoir; the open web. A null result says nothing about what exists.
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
  `(1 + 1/n) ^ (n + 1)` bracket Euler's number is classical. The formula `expGap_eq`, the bound `4/n` and the limit 0 are in Wikibooks,
  "Math for Non-Geeks", [Monotonicity criterion](https://en.wikibooks.org/w/index.php?oldid=4683014), the section on Euler's number. The limit
  `Real.exp 1` of the quotient follows at once from `expGap_eq` and the limit named first. The reading against the orbit of 1, the
  ratios tending to 1, and the comparison with `c ^ n`: not located as of 2026-12-29, searched in Mathlib,
  the pinned repositories, GitHub code search in Lean, theoremsearch, Metamath's `set.mm` and the open web. They take a few lines from the limit named first.
- The p-adic side of adding one, in Lean: [SamPease/GSpinGGP](https://github.com/SamPease/GSpinGGP) at commit
  `3884ddffda17bf87d3708fc891e2c5d16799639c`, `GSpinGGP/TraceFormula/Basic.lean`, `exists_isCompact_zpow_of_isNilpotent`: over an ultrametric
  nontrivially normed field with compact closed balls, all integer powers of one unit `u` of a finite-dimensional algebra, with `u - 1` nilpotent, lie in one
  compact set of units. Read, not built. It is about the powers of one element. Orbits of adding one over `ℚ_p`:
  `ZeroParadox/Valuation/RiemannSphere.md` § XI.
