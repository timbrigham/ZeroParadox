# SlowOrbit: how slowly an orbit in `ℚ_[p]` tends to a fixed point

Ride-along companion to `ZeroParadox/Multihomed/SlowOrbit.lean`. The question: a map of `ℚ_[p]` fixes `0`, and an orbit tends to `0`.
Can its norm stay at least `c / (n + 1)` for some `c > 0` and every `n`? Below, such an orbit is called slow. Curated results are
indexed in `ZeroParadox/DieCannotBe.lean` § XXXVIII.

## What is proved

| Condition on the map | Slow orbit |
|---|---|
| it has a derivative at `0` | none: every orbit that tends to `0` has norm at most `C * r ^ n` for some `r < 1` (`geometric_of_hasDerivAt`, `not_slow_of_differentiableAt`) |
| the norm of the image depends only on the norm | none (`not_slow_of_norm_rule`) |
| it is a homeomorphism | possible, for every prime `p` (`slowHomeo`, `slowHomeo_rate`) |

- § I. Stated over any nontrivially normed field with ultrametric distance. If the derivative has norm at least 1, the norm does not
  decrease near `0`, so an orbit that tends to `0` reaches it. If the derivative has norm below 1, the norm decreases near `0` by a fixed factor
  at each step.
- § II. No continuity is assumed. Along a slow orbit no norm occurs twice, since then the norms would repeat from there on. The norms are powers of `p`,
  so the orbit descends too fast.
- § III. A point other than `0` is `p ^ k * u` with `u` a unit (`polar`, `ZeroParadox/Multihomed/UnitMultiplierConj.lean`).
  Let `t = -(1 + p ^ 2)`. The map `slowHomeo p` exchanges `p ^ k * u` and `p ^ (k + 1) * u` for `k ≥ 0` and `u` in a clopen set that depends
  on `k`, leaves the other points where they are, and then multiplies by `t`. The clopen sets for `k` and `k + 1` are disjoint (`swap_disj`).
  - At each point it is multiplication by `t`, by `p * t` or by `p⁻¹ * t` (`slowHomeo_eq`).
  - The orbit of 1 is `p ^ (Nat.log p n) * t ^ n` (`slowHomeo_orbit`), with norm between `1 / (n + 1)` and `p / (n + 1)`
    (`slowHomeo_rate`), and `t ^ n` is `(-1) ^ n` mod `p ^ 2` (`tI_pow_sign`).
  - By § I and § II it is not differentiable at `0` (`slowHomeo_not_differentiableAt`), and the norm of the image is not a function of the
    norm (`slowHomeo_no_norm_rule`).

The time at which the exponent rises is read from the unit part: `Nat.log p` rises at `n + 1 = p ^ (k + 1)`, and `t ^ (n + 1)` is then close to
`t ^ (p ^ (k + 1))`, up to sign, by lifting the exponent (`dvd_sub_iff`).

`Statement:` CARRIER. Over `ℝ`, a map with derivative 1 at `0` can have a slow orbit: `x ↦ x / (1 + x)`, orbit `1 / (n + 1)` from 1 (`real_orbit`).
Over `ℚ_[p]` no map with a derivative at `0` has one (`not_slow_of_differentiableAt`).

## Controls

- § I needs the ultrametric distance: `real_orbit`.
- A unit part that alternates mod `p ^ 2` does not make an orbit slow: multiplication by `-p` sends 1 to `p ^ n * (-1) ^ n` after `n` steps
  (`neg_p_orbit`).
- § III is about one orbit. Nothing is stated about the other orbits of `slowHomeo p`.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- Which rates between geometric and `1 / n`, or slower than `1 / n`, an orbit of a homeomorphism of `ℚ_[p]` can have.
- That `slowHomeo p` is differentiable off `0`.

## Sources

Searched 2026-12-30. A null result says nothing about what exists.

- § I. R. L. Benedetto, "Non-Archimedean Dynamics in Dimension One: Lecture Notes" (Arizona Winter School 2010), p. 29, proof of Proposition 4.3: for a rational function
  over a complete, algebraically closed non-Archimedean field with fixed point 0 and multiplier `λ ≠ 0`, `|φ(z)| = |λ| |z|` on a disk about 0; for `λ = 0`,
  `|φ(z)| ≤ ε |z|` near 0 for some `ε < 1`. § I here is that argument for a map that has a derivative at the fixed point and nothing more. P. 30,
  Remark 4.4: over `ℂ`, attraction to a rationally indifferent fixed point is far slower than exponential, like that of `∞` under `z ↦ z + 1`.
- § I, the map of the control over a p-adic field. In Lean:
  [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023) at commit `b8813007`,
  `arxiv/2304.04001/Papers/arxiv_2304_04001/PadicDynamics.lean`, `norm_iterate_mobiusFun_sub_parabolic_ge`: over `ℂ_[p]`, for `(x + a) / (b x + c)` with
  one fixed point, the orbits off the exceptional points stay at a positive distance from it; `x / (1 + x)` is the case `a = 0`, `b = c = 1`. It formalizes and corrects
  E. T. Aliev and U. A. Rozikov, arXiv:2304.04001. Read, not built.
- § III, existence without a formula. B. Knaster and M. Reichbach, Fund. Math. 40 (1953), 180-193, not opened here; read in E. Akin and J. Rautio,
  arXiv:1511.02072, p. 21, Corollary 3.9: a homeomorphism between closed nowhere dense subsets of two Cantor sets extends to a homeomorphism of the Cantor sets.
  `Reading:` that already suggests that some homeomorphism fixing `0` has a prescribed orbit tending to `0`; this is not derived here. § III gives one by a formula.
- § III. Lifting the exponent is Mathlib's `Int.emultiplicity_pow_sub_pow` and `Int.two_pow_sub_pow'`.

Not located as of 2026-12-30: § I for a map with only a derivative at the fixed point, § II, and the map of § III or its orbit. Searched as follows: the pinned Mathlib;
theoremsearch, informal and formal phrasings; GitHub code search for Lean, Agda, Rocq and Isabelle; pinned public repositories; Metamath's `set.mm` and `iset.mm`;
Reservoir; local papers; and the open web.
