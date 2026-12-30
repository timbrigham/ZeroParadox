# SlowOrbit: how slowly an orbit in `ℚ_[p]` tends to a fixed point

Ride-along companion to `ZeroParadox/Multihomed/SlowOrbit.lean`. The question: a map of `ℚ_[p]` fixes `0`, and an orbit tends to `0`.
Can its norm stay at least `c / (n + 1)` for some `c > 0` and every `n`? Below, such an orbit is called slow. Curated results are
indexed in `ZeroParadox/DieCannotBe.lean` § XLII.

## What is proved

| Condition on the map | Slow orbit |
|---|---|
| it has a derivative at `0` | none: every orbit that tends to `0` has norm at most `C * r ^ n` for some `r < 1` (`geometric_of_hasDerivAt`, `not_slow_of_differentiableAt`) |
| the norm of the image depends only on the norm | none (`not_slow_of_norm_rule`) |
| it is a homeomorphism | possible, for every prime `p` (`slowHomeo`, `slowHomeo_rate`) |

- § I. In any nontrivially normed field, `ℝ` included, an orbit that tends to `0`, where the map has derivative `d`, has norm at most `C * r ^ n` for some
  `r < 1` unless `‖d‖ = 1` (`geometric_of_norm_ne_one`). If `1 < ‖d‖`, the orbit reaches `0` (`reaches_zero_of_one_lt`). At `‖d‖ = 1` the field matters: with ultrametric distance the orbit
  again reaches `0` (`reaches_zero_of_one_le`); over `ℝ` it need not (`real_orbit`). That `0` is fixed is not assumed: it follows from continuity at `0`.
- § II. No continuity is assumed. Along a slow orbit no norm occurs twice: if one did, the norms would repeat from there on and not tend to `0`. The norms are powers of `p`,
  so for each `N` one of the first `N + 1` points has norm at most a constant times `p ^ (-N)`, which is below `c / (N + 1)` for large `N`. No rate is claimed for the other steps.
- § III. A point other than `0` is `p ^ k * u` with `u` a unit (`exists_polar`, `ZeroParadox/Multihomed/UnitMultiplierConj.lean`).
  Let `t = -(1 + p ^ 2)`. The map `slowHomeo p` exchanges `p ^ k * u` and `p ^ (k + 1) * u` for `k ≥ 0` and `u` in a clopen set that depends
  on `k`, leaves the other points where they are, and then multiplies by `t`. The clopen sets for `k` and `k + 1` are disjoint (`swap_disj`).
  - At each point it is multiplication by `t`, by `p * t` or by `p⁻¹ * t` (`slowHomeo_eq`).
  - The orbit of 1 is `p ^ (Nat.log p n) * t ^ n` (`slowHomeo_orbit`), with norm between `1 / (n + 1)` and `p / (n + 1)`
    (`slowHomeo_rate`), and `t ^ n` is `(-1) ^ n` mod `p ^ 2` (`tI_pow_sign`).
  - By § I and § II it is not differentiable at `0` (`slowHomeo_not_differentiableAt`), and the norm of the image is not a function of the
    norm (`slowHomeo_no_norm_rule`).

The unit part tells the time. While the exponent is `k`, `n + 1 ≤ p ^ (k + 1)`, and the square of `t ^ (n + 1)` is close enough to the square of
`t ^ (p ^ (k + 1))` for the exchange only if `n + 1 = p ^ (k + 1)`, by lifting the exponent (`dvd_sub_iff`, `swap_pow`). At that step the exponent rises, as `Nat.log p` does.

`Statement:` CARRIER. Over `ℝ`, a map with derivative 1 at `0` can have a slow orbit: `x ↦ x / (1 + x)`, orbit `1 / (n + 1)` from 1 (`real_orbit`).
Over `ℚ_[p]` no map with a derivative at `0` has one (`not_slow_of_differentiableAt`).

## Controls

- § I at `‖d‖ = 1` needs the ultrametric distance: `real_orbit`, where `d = 1`.
- A unit part that alternates mod `p ^ 2` does not make an orbit slow: multiplication by `-p` sends 1 to `p ^ n * (-1) ^ n` after `n` steps
  (`neg_p_orbit`).
- § III is about one orbit. Nothing is stated about the orbits of points other than 1 and `0`.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- Any rate in § II: only that the bound `c / (n + 1)` fails at some step.
- Which other sequences are orbits of homeomorphisms of `ℚ_[p]`; see the `Reading:` under Sources.
- That `slowHomeo p` is differentiable off `0`.

## Sources

Searched 2026-12-30. A null result says nothing about what exists.

- § I, derivative of norm other than 1. In Lean, over any nontrivially normed field:
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit `147a587f`, `PaperLib/Dynamics/Complex/Multiplier/Basin.lean`.
  Near a fixed point `z₀` with derivative of norm below `ρ < 1`, `‖f^[n] z - z₀‖ ≤ ρ ^ n * ‖z - z₀‖` (`IsAttractingFixedPt.exists_ball_mapsTo_and_norm_iterate_le`);
  with derivative of norm above `σ > 1`, `σ * ‖z - z₀‖ ≤ ‖f z - z₀‖` (`IsRepellingFixedPt.exists_ball_le_norm_and_inter_fixedPoints_eq`). Read, not built.
  Over `ℝⁿ` the attracting case is classical: H. De Sterck and Y. He, arXiv:2109.14176, p. 3, Theorem 1.3, there called the Ostrowski Theorem. § I starts from an orbit
  that is assumed to tend to `0`.
- § I, derivative of norm 1 over `ℚ_[p]`. S. Albeverio and S. V. Kozyrev, arXiv:1105.1506, p. 6, Lemma 4: if `f : ℚ_p → ℚ_p` is differentiable at `a` with nonzero derivative, then
  `|f(x) - f(a)| = |f'(a)| |x - a|` on a small ball about `a`; if the derivative is zero, `|f(x) - f(a)| ≤ C |x - a|` on a small ball, for every `C > 0`.
  They cite W. H. Schikhof, "Ultrametric Calculus" (1984), which was not opened here. The part of § I at `‖d‖ = 1` applies this to orbits.
- § I, orbits. R. L. Benedetto, "Non-Archimedean Dynamics in Dimension One: Lecture Notes" (Arizona Winter School 2010), p. 29, proof of Proposition 4.3: for a rational function
  over a complete, algebraically closed non-Archimedean field (the page says that the argument over `ℂ` is essentially the same) with fixed point 0 and multiplier `λ ≠ 0`, `|φ(z)| = |λ| |z|` on a disk about 0, and `|φⁿ(z)| = |λ|ⁿ |z|` there if `|λ| ≤ 1`; if `|λ| > 1`, every point near 0 other than 0 leaves the disk; for `λ = 0`,
  `|φⁿ(z)| ≤ εⁿ |z|` near 0 for some `ε < 1`. P. 30, Remark 4.4: over `ℂ`, attraction to a rationally indifferent fixed point is far slower than exponential,
  like that of `∞` under `z ↦ z + 1`.
- § I, the map of the control over a p-adic field. In Lean:
  [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023) at commit `b8813007`,
  `arxiv/2304.04001/Papers/arxiv_2304_04001/PadicDynamics.lean`, `norm_iterate_mobiusFun_sub_parabolic_ge`: over `ℂ_[p]`, for `(x + a) / (b x + c)` with
  one fixed point, the orbits off the exceptional points stay at a positive distance from it; `x / (1 + x)` is the case `a = 0`, `b = c = 1`. It formalizes and corrects
  E. T. Aliev and U. A. Rozikov, arXiv:2304.04001. Read, not built.
- § III, existence without a formula. E. Akin and J. Rautio, arXiv:1511.02072, p. 21, Corollary 3.9: a homeomorphism between closed nowhere dense subsets of two Cantor
  sets extends to a homeomorphism of the Cantor sets. P. 22 calls it a classical theorem of Knaster and Reichbach (Fund. Math. 40 (1953), 180-193, not opened here), extended by Gutek.
  `Reading:` applied to `OnePoint ℚ_[p]` and the set of the points of a sequence with `0` and `∞`, it makes every one-to-one sequence of nonzero points that tends to `0`, at any rate, an orbit of some
  homeomorphism of `ℚ_[p]` that fixes `0`. This is an argument on paper, not checked in Lean. § III gives one such homeomorphism by a formula.
- § III. Lifting the exponent is Mathlib's `Int.emultiplicity_pow_sub_pow` and `Int.two_pow_sub_pow'`.

Not located as of 2026-12-30: § II, and the map of § III or its orbit. Searched as follows: the pinned Mathlib;
theoremsearch, informal and formal phrasings; GitHub code search for Lean, Agda, Rocq and Isabelle; pinned public repositories; Metamath's `set.mm` and `iset.mm`;
Reservoir; local papers; and the open web.
