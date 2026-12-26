# IterationCell: where repeated steps settle, and the two ends of a scaling

Ride-along companion to `ZeroParadox/Multihomed/IterationCell.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLVI.

## What is proved

A point `q` is settled for `f` if `f^[n] x` has one limit as `x → q`, `x ≠ q`, and `n → ∞` together
(`Settled`). At an isolated point every map is settled.

- § I. In a Hausdorff space, at a fixed point where `f` is continuous, settled and Lyapunov stable are the same
  (`settled_iff_stable`, both directions). In a uniform space the second is
  equicontinuity of the iterates at that point (`stable_iff_equicontinuousAt`). A homeomorphism that carries one
  map to the other keeps both (`settled_conj_iff`, `stable_conj_iff`).
- § II. In an order topology, a map with `x ≤ f x` everywhere is settled at the greatest element ⊤ of the
  carrier (`climb_top_settled`), and a map with `f x ≤ x` everywhere is settled at the least element ⊥
  (`descend_bot_settled`). If that element is isolated, every map is settled there. Neither statement says what
  happens at the opposite end.
- § III. Attraction is not stability: on `OnePoint ℤ` and on `OnePoint ℝ` every orbit of `x ↦ x + 1` tends to `∞`,
  and `∞` is not settled (`int_addOne_not_settled`, `real_addOne_not_settled`). In the order topology of
  `WithTop ℤ` the same step is settled at ⊤ (`ceiling_control`).
- § IV, § V. `lmScale a` is multiplication by a nonzero `a` of `K` on `OnePoint K`, with `∞` fixed; `K` is a
  nontrivially normed field. 0 of `K` is settled iff `‖a‖ ≤ 1` (`settled_zero_iff`), and, for `K` proper, `∞` is
  settled iff `1 ≤ ‖a‖` (`settled_infty_iff`). The end at `∞` needs `K` proper: the `example` after
  `stable_infty_iff`, over the rationals with the 5-adic norm. Doubling is settled at `∞` and not at 0 over ℝ
  (`real_dbl_cells`), and at 0 and not at `∞` over `ℚ_[2]` (`q2_dbl_cells`).
- § VI. In general a `StrictIso` does not keep settled points (`strictIso_not_settled`): it keeps the steps and the
  limit of each orbit, and says nothing about neighbouring orbits together.
- § VII. On one proper field, two scalings are strictly isomorphic iff the multipliers have the same multiplicative
  order and both or neither have norm 1 (`strict_iff`); with the ends kept, iff they have the same order and are
  settled at the same ends (`strict_kept_iff`). The order alone decides conjugacy by a bijection (`bare_conj_iff`), and
  the norm clause cannot be dropped: 2 and 3 over `ℚ_[2]` (`norm_needed`). A `StrictIso` between scalings of two
  proper fields keeps settled and not settled at every point (`strictIso_scale_settled_iff`); the doublings over
  `ℚ_[2]` and ℝ are a case (`strictIso_dbl_settled_iff`).
- § VIII. On `OnePoint ℝ`, two scalings are conjugate by a homeomorphism that keeps the ends iff the multipliers have
  the same sign and are settled at the same ends (`real_conj_kept_iff`); `real_conj_iff` is the form where the ends may
  be exchanged. The sign is needed (`sign_needed`), and with the ends kept so is the side of 1 (`side_needed`).

`Statement:` INVERSION. For `K` proper, `z ↦ 1/z` is a homeomorphism of `OnePoint K` that exchanges 0 of `K` and `∞`
and carries scaling by `a` to scaling by `a⁻¹` (`lm_onePointInv_conj_scale`,
`ZeroParadox/Multihomed/LimitMotion.lean`). So each statement at one end is the statement at the other for the inverse
multiplier. The two ends stay two points.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Prior art

Searched 2026-12-25. A null result says nothing about what exists.

- Stability. G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (author's version): attracting fixed
  points, p. 283; stable, in the neighbourhood form used here, and asymptotically stable as stable together with
  attracting, p. 284. Stability at a point as equicontinuity there of the non-negative powers of the map
  (`stable_iff_equicontinuousAt`): Encyclopedia of Mathematics, "Lyapunov stability",
  <https://encyclopediaofmath.org/wiki/Lyapunov_stability>.
- §§ IV and V are the standard multiplier criterion, for a linear map. Teschl, Theorem 10.1, p. 283, for a
  continuously differentiable map of an open subset of ℝⁿ: a periodic point is attracting if every eigenvalue of the
  derivative of the return map lies inside the unit circle, and repelling if every one lies outside. That theorem does
  not treat norm exactly 1, or fields other than ℝ.
- Stability of iterates in Lean: google-deepmind/formal-papers at commit `147a587f`,
  `PaperLib/Dynamics/DifferenceEquation/Stability.lean`, `IsDiscreteLyapunovStable`, on a topological space;
  facebookresearch/atlas-lean at commit `00838df1`, `library/MathlibExt/Dynamics/FixedPointStability.lean`,
  `IsLyapunovStableOn`, on a pseudometric space. In the first,
  `PaperLib/Dynamics/DiscreteStability/Linearization.lean`, `not_isLyapunovStablePt_add_sq`: 0 of ℝ is not stable for
  `x ↦ x + x²`, a map that climbs.
- Attracting and not stable, in Lean: facebookresearch/atlas-lean at the same commit,
  `library/Domains/Biology/Epidemiology/GameTheoreticActivationSIS.lean`, line 1321: at one parameter value, a map of
  `[0, 1]` with a fixed point that every orbit from `(0, 1]` tends to and that is not Lyapunov stable.
- The equivalence `settled_iff_stable` is a short step from the definitions. The statement itself was not located as of
  2026-12-25, searched as follows: theoremsearch; GitHub code search for Lean, Agda, Rocq and Isabelle; Mathlib and
  LeanExplore; Reservoir; the set.mm and iset.mm databases of Metamath; and the open web.
- The real line. N. H. Kuiper and J. W. Robbin, "Topological classification of linear endomorphisms", Ann. Inst.
  Fourier 23 (2) (1973), 93–95: `x ↦ 2x` and `x ↦ 8x` on ℝ are conjugate by `x ↦ x³` (p. 93), and linear maps are
  classified, under a condition on roots of unity among the eigenvalues, by the contracting part, the expanding
  part and the rest (p. 94). T. Budnytska, arXiv:0812.4921, Proposition 3.1 (p. 5), lists the seven classes of
  `x ↦ a x` on ℝ: `a = 0, 1, -1` and the four open intervals between, and credits Kuiper and Robbin, Invent. Math. 19
  (1973), 83–106 (not read). For `a ≠ 0` that is `real_conj_kept_iff`, here on `OnePoint ℝ` with 0 and `∞` kept.
- `StrictIso` is this project's notion (`Motion.StrictIso`, `ZeroParadox/Die.lean`); `strict_iff` was not located as of 2026-12-25,
  by the same search. That the order of the multiplier is kept is `bend_orderOf_eq_of_strictIso`
  (`ZeroParadox/Multihomed/BendDie.lean`).
- Bijections commuting with the steps, without limits: google-deepmind/formal-papers at the same commit,
  `PaperLib/GroupTheory/Perm/CycleCount/Conjugacy.lean`, `isConj_iff_cardinalCycleCount_eq`: two permutations of any
  type are conjugate iff they have the same number of cycles of each length, infinite included, as cardinals.
  `bare_conj_iff` is that theorem for two scalings of `OnePoint K`, once their cycles are counted.

The Lean sources above were read at the commits named, not built.

Not proved here: a classification up to homeomorphism over any field other than ℝ.
