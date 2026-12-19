# BendDie — the overlap condition, and complex scaling as a limit motion

Ride-along companion to `ZeroParadox/Multihomed/BendDie.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XXXVI.

## Formal Overview (AI-assisted)

- § I. `th3_AD_no_upLax_of_proj_ne` (`ZeroParadox/Multihomed/TH3Die.lean`) rules out the lax UP square
  for a map with `c₀ ↦ v` and `c₁ ↦ th3E0` when the projection of `v` onto `ℂ ∙ th3E0` is not
  `th3E0`. For a unit vector `u`, the projection of `v` onto `ℂ ∙ u` is `u` iff `⟪u, v⟫ = 1`
  (`bend_proj_eq_self_iff`). So, with `c₁ ↦ th3E0` fixed, the obstruction fires iff
  `⟪th3E0, v⟫ ≠ 1` (`bend_AD_obstructed_iff`). It fires at the anti-parallel `-th3E0`
  (`bend_antiparallel`) and at the phase-shifted `i • th3E0` (`bend_phase`), as at the
  orthogonal `th3E1`, so it does not separate the three (`bend_no_separation`). The control is
  `bend_overlap_one`: for `w ⊥ th3E0` the square exists at `th3E0 + w`.
- § II. Scaling `lmScale c` on `OnePoint ℂ` (`ZeroParadox/Multihomed/LimitMotion.lean`). If
  `0 < ‖c‖ < 1`, orbits from `z ≠ 0` close at `0` without arriving (`bend_closure_zero`); if
  `1 < ‖c‖`, they close at `∞` without arriving (`bend_closure_infty`). The polar form, the angle
  step and the negated angle under inversion are `bend_iterate_polar`, `bend_arg_iterate` and
  `bend_inv_angle`.
- §§ III–IV. If `‖c‖ ≠ 1` and `‖d‖ ≠ 1`, a homeomorphism of `OnePoint ℂ` conjugates `lmScale c` to
  `lmScale d` (`bend_conj_of_norm_ne_one`), so their limit motions are strictly isomorphic
  (`bend_iso_of_norm_ne_one`, through `lmIsoOfConj`); a strict isomorphism is `Motion.StrictIso`
  (ZP shorthand: the die isomorphism; see § VI). On one side of the unit circle the radial
  power `bendRadial` matches the moduli and the twist `bendTwist`, `z ↦ z · exp(iα log ‖z‖)`, matches
  the angles; across it, `onePointInvHomeo` comes first. The twist alone gives `bendIso` and
  `bend_iso_abs`. Against `bend_conj_of_norm_ne_one` at `c = 2i`, `d = 2`, no Möbius map conjugates
  `z ↦ 2iz` to `z ↦ 2z` (`spiral_not_mobius_map_conj_scale`; matrix form `spiral_not_mobius_conj_scale`;
  the `example` after `spiral_not_mobius_map_conj_scale` states that `diag(c, 1)` acts as
  `lmScale c` for `c ≠ 0`).
- § V. For every `c ≠ 0`, complex conjugation, extended to `OnePoint ℂ`, makes `lmScale c` and
  `lmScale (conj c)` strictly isomorphic (`bendConjIso`); `bend_iso_I_negI` is the case `c = i`.
  The negative controls are `bend_rotation_ne_identity` (a scaling `c ≠ 1` against the identity) and
  `bend_halfturn_ne_quarterturn`, whose proof uses that the half turn `z ↦ -z` squares to the
  identity and that the quarter turn `z ↦ iz` does not (`i · i = -1 ≠ 1`). `Reading:` neither negative control makes the
  angle an invariant; § VI measures what the die isomorphism sees for periodic maps.
- § VI. `Motion.StrictIso` (`ZeroParadox/Die.lean`) asks for a bijection carrying steps and
  commuting with UP, and no continuity of the bijection; `limitMotion g` takes a continuous
  self-map `g` of a Hausdorff space. If `g^[n] x = x` with `0 < n`, the limit retraction has a
  value at `x` iff `x` is a fixed point (`bend_mem_limitRetraction_of_periodic`, which, on a Hausdorff
  space, assumes no continuity of `g`). So for continuous `g`, `h` on Hausdorff spaces with `g^[n] = id` and
  `h^[m] = id` (`0 < n`, `0 < m`), the limit motions are strictly isomorphic iff some bijection
  conjugates `g` to `h` (`bend_strictIso_iff_conj_of_periodic`; the iso is `bendPeriodicIso`).
  For one finite type, Mathlib's `Equiv.Perm.isConj_iff_cycleType_eq` states that two
  permutations of it are conjugate iff they have the same cycle type; a form for an infinite type
  was not located in Mathlib as of 2026-11-19 (searched: LeanExplore, theoremsearch, and a grep of
  Mathlib's `GroupTheory/Perm` folder). Outside Mathlib, a form for an arbitrary type was located
  as of 2026-12-18, by GitHub code search: `Equiv.Perm.isConj_iff_cardinalCycleCount_eq` in
  google-deepmind/formal-papers (Prior art). Without assuming `g`, `h` periodic, for continuous `g`, `h`
  on Hausdorff spaces, a homeomorphism conjugating them gives a strict isomorphism
  (`lmIsoOfConj`). The test case is
  rotation by `ζ = exp(2πi/5)` against rotation by `ζ²`: `bendFiveIso` is a strict isomorphism,
  through `bendFiveFwd z = ζ^(bendSector z) · z`, and `bend_sector_shift` is the sector-index step it
  uses. `bend_zeta_sq_conditions` proves `‖ζ‖ = ‖ζ²‖ = 1`, `ζ ≠ ζ²` and `ζ ≠ conj (ζ²)`.
  `Reading:` by Rybalkina–Sergeichuk Lemma 2.1 (literature, below; not a corpus theorem) the two
  rotations are then not topologically conjugate, so at `‖c‖ = 1` the die isomorphism identifies
  rotations that topological conjugacy separates.
- § VI, the order ladder. On `OnePoint K`, `K` a nontrivially normed field with `ProperSpace K`, a
  strict isomorphism of the limit motions of `lmScale c` and `lmScale d` forces
  `orderOf c = orderOf d` (`bend_orderOf_eq_of_strictIso`; the step is
  `bend_pow_eq_one_of_semiconj`). So primitive roots of unity of different orders give limit
  motions that are not strictly isomorphic (`bend_not_strictIso_of_primitive_ne`); the instances
  are the third turn `ω = exp(2πi/3)` against the half turn `z ↦ -z` (`bend_thirdturn_ne_halfturn`)
  and the quarter turn `z ↦ iz` (`bend_thirdturn_ne_quarterturn`). On `OnePoint ℂ`, for `0 < n`, any
  two primitive `n`-th roots give strictly isomorphic limit motions
  (`bend_strictIso_of_primitive_same`), through a bijection composed of two bijections from
  `bend_turn_conj_pow` (the inverse of one, then the other), each of which turns each sector of
  `bendSectorN` by its own power of `bendTurn n = exp(2πi/n)`; the first `example` after it
  recovers `bendFiveIso`'s pair at `n = 5`, and `bend_thirdturn_iso_twothirds` is the third turn
  against its conjugate `ω²` (`bendOmega_conj`). The second `example` after
  `bend_strictIso_of_primitive_same` combines the two theorems: for `ξ` of finite order, strictly
  isomorphic iff `orderOf ξ = orderOf ξ'`. Over any nontrivially normed field `K` with
  `ProperSpace K`, on `OnePoint K`, that iff is
  `turn_strictIso_iff_orderOf_eq` (`ZeroParadox/Multihomed/TurnOrder.lean`).

Axiom footprints: the `PurityCheck` section at the end of `BendDie.lean`.

## Prior art

- Standard framing: the topological classification of Möbius (linear) maps. Rybalkina and
  Sergeichuk, "Topological classification of Möbius transformations", J. Math. Sci. (N.Y.) 193
  (2013) 769–774, arXiv:1308.4224. p. 3 defines a Möbius map as loxodromic "if it is conjugate to
  `z ↦ μz` with `μ ∉ ℝ` and `|μ| ≠ 1`" and elliptic if "`|μ| = 1` and `μ ≠ 1`". These are the
  Archimedean senses on `ℂ ∪ {∞}`; `ZeroParadox/Valuation/RiemannSphere.md` uses "loxodromic" in the
  p-adic (Bruhat–Tits) sense, on another carrier.
  - Lemma 2.1 (p. 6): "Möbius transformations `f(z) = az` and `g(z) = bz` are topologically
    conjugate if and only if `|a|, |b| ≠ 1`, or `a = b`, or `a = b̄`." `bend_conj_of_norm_ne_one`
    is the "if" half of the first case, with an explicit homeomorphism; across the unit circle it
    goes through `z ↦ 1/z`, as their proof does (p. 7). `bendConjIso` is the die form of the third
    case. The "only if" half is not proved here.
  - Corollary 1.1 (p. 4): "(a) Each hyperbolic or loxodromic Möbius transformation is topologically
    conjugate to `z ↦ 2z`. (b) Each elliptic Möbius transformation is topologically conjugate to
    `z ↦ μz` (`|μ| = 1`) which is uniquely determined up to replacement of `μ` by `μ̄`." Against
    (b): for two primitive `n`-th roots of unity that are neither equal nor conjugate, (b) separates
    the rotations, and `bend_strictIso_of_primitive_same` gives a strict isomorphism of their limit
    motions; the die isomorphism asks no continuity of its bijection.
- The classification behind § VI's order ladder: permutations of an arbitrary set are conjugate iff
  their cycle counts agree. Z. Mesyan, "Conjugation of injections by permutations", Semigroup Forum,
  DOI 10.1007/s00233-010-9224-3, Proposition 3, restated as Proposition 3 (p. 3) of Mesyan,
  "Monoids of injective maps closed under conjugation by permutations", arXiv:1008.1443v1, where Ω
  is an arbitrary infinite set (§ 2, p. 2): "Let f, g ∈ Inj(Ω) be any two maps. Then g = afa⁻¹ for
  some a ∈ Sym(Ω) if and only if f and g have equivalent cycle decompositions." In Lean,
  `Equiv.Perm.isConj_iff_cardinalCycleCount_eq` in github.com/google-deepmind/formal-papers at
  commit `6fbdced`, `PaperLib/GroupTheory/Perm/CycleCount/Conjugacy.lean`, outside this project's
  dependency closure, read at source: `IsConj σ τ ↔ ∀ L : Option ℕ+, σ.cardinalCycleCount L =
  τ.cardinalCycleCount L` for `σ τ : Perm α`, "Two permutations on an arbitrary type `α` are
  conjugate in `Perm α` if and only if they have the same `cardinalCycleCount` at every length
  `L : Option ℕ+`". For multipliers of finite order, `bend_strictIso_of_primitive_same` and
  `bend_orderOf_eq_of_strictIso` are instances of it through `bend_strictIso_iff_conj_of_periodic`,
  which turns the die isomorphism of periodic limit motions into conjugacy by a bijection; the
  corpus proofs do not use the classification. This project's own parts are that bridge and the
  explicit sector bijection on ℂ (`bend_turn_conj_zpow`).
- The order of a root of unity as an invariant appears, for a different relation on a different
  carrier, in A. Jenkins and S. Spallone's § 7, "Indifferent Multiplier Maps in ℚ_p" (p. 26),
  paraphrased in `ZeroParadox/Multihomed/TwoAdicBend.md`. Its opening asserts, without proof there,
  that for `a ∈ ℚ_p^×` a primitive `k`-th root of unity, `L_a(x) = ax` and `L_a'` are
  homeomorphically equivalent iff `a'` is also a primitive `k`-th root of unity. Their relation is
  conjugacy by an invertible germ at `0` of `ℚ_p` (abstract, p. 1); the die isomorphism here is
  `Motion.StrictIso` of limit motions on the one-point compactification. In `ℚ_[2]` their
  statement covers only `k = 1` and `k = 2` (`q2_eq_one_or_neg_one_of_pow_eq_one`,
  `ZeroParadox/Multihomed/TwoAdicBend.lean`). `bend_orderOf_eq_of_strictIso`, on `OnePoint K` for
  `K` a nontrivially normed field with `ProperSpace K`, and `bend_strictIso_of_primitive_same`, on
  `OnePoint ℂ`, give an iff of the same shape for the die isomorphism on `OnePoint ℂ` (the second
  `example` after `bend_strictIso_of_primitive_same`); the two relations are not compared here.
- T. Budnytska, "Topological conjugacy classes of affine maps", arXiv:0812.4921v2 (2009), Lemma 4.1
  (p. 15), on ℂ: `az` and `cz` are topologically conjugate iff `0 < |a|, |c| < 1`, or
  `|a|, |c| > 1`, or `a = c`, or `a = conj(c)`. `bend_conj_same_side` is the "if" half of the first
  two cases. Both papers rest on Kuiper and Robbin, Invent. Math. 19 (1973) 83–106; Budnytska's proof
  also uses her Proposition 2.1, "a conclusion of the results of Kuiper and Robbin, Cappell and
  Shaneson". Kuiper–Robbin and Cappell–Shaneson are cited here only as these two papers cite them.
- J. Milnor, "Dynamics in one complex variable: introductory lectures", arXiv:math/9201272. § 6,
  Remark 6.3: near a repelling periodic point whose multiplier is not real, the Julia set contains
  a sequence of points converging to it whose Koenigs coordinates "lie along a logarithmic
  spiral", the curve the twist follows. § 12: Poincaré's rotation number "is well defined, and
  invariant under orientation preserving topological conjugacy". Mathlib's form is `CircleDeg1Lift.translationNumber` with
  `CircleDeg1Lift.translationNumber_conj_eq`, for lifts of orientation-preserving circle maps.
  Complex conjugation, the map in `bendConjIso`, reverses orientation, so those statements do not
  cover it.
- That a matrix fixing every point of the projective line is scalar
  (`gl2_eq_smul_one_of_forall_smul_eq_self`): proof adapted from TauCeti's
  `TauCeti.mem_center_of_smul_zero_one_infty_eq_self` and `TauCeti.ker_toPermHom_onePoint_eq_center`
  (github.com/TauCetiProject/TauCeti, commit 9f9b83d,
  `TauCeti/Topology/Compactification/OnePoint/ProjectiveLine.lean`, read at source), outside this
  project's dependency closure; the three-point form (fixing `∞`, `0` and `1`) is the `example` after
  it. In Mathlib at the pin, two neighbours that are not this statement:
  `Projectivization.SL_mulAction_ker` (the kernel of `SL` acting on the projective space `ℙ K (ι → K)`
  is the centre of `SL`) and `LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent` (for a
  commutative ring `R` that is a domain and a free `R`-module `V`, an endomorphism `f` of `V` such that
  `v` and `f v` are not linearly independent for every `v` is `a • 1` for some `a : R`). Rybalkina–Sergeichuk p. 1: "the numbers
  `a, b, c, d` can be simultaneously multiplied by any nonzero number without changing `f`", and the
  determinant-one matrix `M_f` "is determined by `f` uniquely up to multiplication by `−1`". On
  2026-12-12 `exact?` at the pin closed neither the statement of
  `gl2_eq_smul_one_of_forall_smul_eq_self` nor the statement that the kernel of `GL (Fin 2) F` acting
  on `OnePoint F` is its centre; the null is uninformative.
- The negative controls of § V concern an isomorphism without continuity, so they are not
  consequences of the classification; their proofs use a fixed point, and that the half turn
  `z ↦ -z` squares to the identity and the quarter turn `z ↦ iz` does not (`i · (i · 1) ≠ 1`).
- Corpus: `lmScale`, `lmIsoOfConj`, `lm_onePointInv_conj_scale`
  (`ZeroParadox/Multihomed/LimitMotion.lean`), `th3_AD_no_upLax_of_proj_ne`
  (`ZeroParadox/Multihomed/TH3Die.lean`), `Motion.StrictIso` (`ZeroParadox/Die.lean`). Mathlib:
  `Submodule.starProjection_singleton`, `Homeomorph.onePointCongr`, `Complex.conjLIE`,
  `Complex.arg_mul_coe_angle`, `isFixedPt_of_tendsto_iterate`.
- Search, 2026-11-19 (theoremsearch, informal and formal; LeanExplore, six phrasings; GitHub
  `extension:lean`; the open web): no topological-conjugacy classification of linear maps and no
  loxodromic or elliptic classification of Möbius maps was located in Mathlib as of that date; the
  null is uninformative. As of 2026-12-12 the pinned Mathlib has, in
  `LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean`, `Matrix.IsParabolic` (non-scalar, discriminant
  `0`) and `Matrix.IsHyperbolic` and `Matrix.IsElliptic` (discriminant positive or negative, over a
  preordered ring); the last two are order-based, not the loxodromic and elliptic senses quoted above.
