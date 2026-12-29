# Prior art for the sphere's group action, the loxodromic vocabulary, and the stabiliser fence

Long-form prior art and fences for `ZeroParadox/Valuation/RiemannSphere.lean`.

## § V is an INSTANTIATION of Mathlib, not an extension of it

`Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean` (Kjos-Hanssen and Nash, 2024)
defines `OnePoint.equivProjectivization : OnePoint K ≃ ℙ K (K × K)` and, on top of it,

```
instance instGLAction : MulAction (GL (Fin 2) K) (OnePoint K)
```

— the fractional-linear (Möbius) action, together with `smul_infty_eq_ite`, `smul_some_eq_ite` and
`smul_infty_eq_self_iff`. `Sphere` is `abbrev Sphere := OnePoint ℚ_[2]`, so it **is** the carrier
that instance acts on. There is no delta at the level of the group action.

The two anonymous `example`s at the end of § V are the identification, and they elaborate:

- `rScale n` is the action of the diagonal matrix `diag(2 ^ n, 1)`;
- `rInv` is the action of the Weyl element `!![0, 1; 1, 0]`, including the `0 ↦ ∞` branch that
  Mathlib's field inversion cannot supply (there `0⁻¹ = 0`);
- `rScale_add` is therefore `mul_smul` transported along that identification.

They are `example`s deliberately: an anonymous declaration owes no `#print axioms` entry and no
`ssot.json` row, and it stops compiling if the identification ever fails. That makes the prior-art
claim checkable rather than asserted, which is the whole point of stating it here.

## The topology: prior art, and what this file adds

That file's own TODO, at line 20, reads:

> Add the extension of this equivalence to a homeomorphism in the case `K = ℝ`, where `OnePoint ℝ`
> gets the topology of one-point compactification.

The equivalence it names is `equivProjectivization : OnePoint K ≃ ℙ K (K × K)`, so the TODO asks for a
topology on the projectivization and a homeomorphism to it. It does not ask for the inversion map, and
`onePointInvHomeo` does not fill it: that is a self-homeomorphism of `OnePoint K`.

Continuity of inversion on the one-point compactification of a proper normed field is a standard fact,
with prior art:

- **Mathlib at the pin:** not located as of 2026-11-05, searched as follows: the § 0 search record in
  `RiemannSphere.lean` (2026-11-04), and, on 2026-11-05, `infer_instance` and `exact?` on
  `ContinuousConstSMul (GL (Fin 2) ℝ) (OnePoint ℝ)`, both failing.
- **TauCeti** (github.com/TauCetiProject/TauCeti) formalized it independently:
  `OnePoint.invChart`, a chart for proper nontrivially normed fields (introduced at commit c85f4fbf,
  2026-10-03, PR #11176), and
  `OnePoint.instContinuousConstSMul : ContinuousConstSMul (GL (Fin 2) 𝕜) (OnePoint 𝕜)` (commit
  1e5cb7e8, 2026-10-23, PR #19887), which makes
  every Möbius map a homeomorphism and so also covers the scaling maps (`rScaleHomeo`,
  `continuous_rScale`) and the inversions (`onePointInvHomeo`, `rInvHomeo`). Source read by the
  2026-11-05 prior-art gate; not elaborated here, being outside this project's dependency closure.
- **Algebraically**, `onePointInv` is the swap-matrix case `!![0, 1; 1, 0]` of Mathlib's
  `OnePoint.instGLAction`; the `example`s closing § V state this for `rInv`.
- **Informal source:** Forster, *Lectures on Riemann Surfaces* (GTM 81), as cited by TauCeti: §§ 1–2
  at its `Moebius.lean`, § 1.5 (c) at `invChart` (`OnePoint/Basic.lean`); not retrieved.

What this file adds is narrower: an elementary proof inside Mathlib alone, with no manifold structure,
under `[NormedField K] [ProperSpace K]` (`continuous_onePointInv`, `onePointInvHomeo`); the ℚ₂
application (`continuous_rInv`, `rInvHomeo` on `Sphere`); and the ℝ-against-ℚ₂ comparison
(`continuous_onePointInv_real`, `onePointInv_swaps_real`, and the `Reading: CARRIER` control after
them: the pole exchange holds in both carriers, and total disconnectedness separates them). The proof's
work is at the two special points: as `x → 0` the image leaves every compact set, which needs
`ProperSpace K` and `Metric.cobounded_eq_cocompact`.

## The pole stabiliser is much bigger than the scalings

`rScale_fixes_poles` says every `rScale n` fixes `0` and `∞` pointwise. It is tempting — and wrong —
to read that backwards, as though the scalings were *the* pole-fixing maps.

The pointwise stabiliser of `{0, ∞}` in the fractional-linear action is the full diagonal torus: every
`x ↦ u · x` with `u ≠ 0` fixes both, and that is an uncountable group. `rScale` is the image of
`n ↦ 2 ^ n`, an infinite cyclic subgroup isomorphic to `ℤ`. `stabiliser_is_bigger` is the NO-GO gauge
for exactly this misreading, stated over an arbitrary nonzero multiplier rather than one witness.

`Reading:` `rScale_add` is not a one-parameter-subgroup fact.

`Statement:` `rScale_add` is `rScale m (rScale n z) = rScale (m + n) z`. Its proof rests on
`zpow_add₀`: `n ↦ 2 ^ n` is a group homomorphism `ℤ → ℚ₂ˣ`, whose image is infinite
cyclic.

`Reading:` **CARRIER** — *one-parameter subgroup* is archimedean-Lie vocabulary, presupposing a
continuous real parameter. It does not apply here, and the reason is a fact about the carrier rather
than about the map: `ℚ₂ˣ` is totally disconnected, so it has no nontrivial one-parameter subgroups. The
correct description of the family is discrete.

## Standard vocabulary, and where the axis reading comes from

An element of `PGL(2, K)` over a non-archimedean field whose two eigenvalues have different valuation
is called **loxodromic**. It has a unique invariant geodesic in the Bruhat–Tits tree — its **axis** —
and it acts on that axis by translation, with **translation length** equal to the valuation of the
multiplier. Its **limit set** is the two fixed points.

Verified in the deposited PDF (Heydeman, Marcolli, Saberi and Stoica, arXiv:1605.07639v2): p. 20 for
the loxodromic definition and the axis, p. 58 for the limit set being `{0, ∞}` in `P¹(k)` and for the
translation length being `ord_k(q)`.

So `rScale_valuation` — the valuation shifts by exactly `n` — is translation length along the axis,
in that standard sense. § V's use of the word *axis* is borrowed from this literature, and the tree it
translates on is one import away in `ZeroParadox/Valuation/PadicTree.lean`.

## On the axiom footprint, which is easy to state wrongly

Most of the declarations printed in the PurityCheck section of
`ZeroParadox/Valuation/RiemannSphere.lean` carry `Classical.choice`. Two things must not be concluded from that.

**It is not introduced by anything p-adic.** `padicValNat p n` is defined as
`(Nat.maxPowDvdDiv p n).fst`, and `Nat.maxPowDvdDiv` — a generic natural-number division helper with
nothing p-adic about it — already reports `Classical.choice` at this pin. `Padic` and `PadicInt`
inherit the footprint rather than adding one. `ZeroParadox/Valuation/PricedPadicInterface.md` reaches
the same conclusion independently and notes that every footprint there is pin-relative.

**It does not establish that the footprint is forced.** `#print axioms` reports which axioms a
particular proof term used. It is silent about what some other proof of the same statement might use.
`ZeroParadox/Valuation/PricedPadicInterface.lean` proves the corresponding valuation shift on a
choice-free ℕ carrier (`v2_scale_nat`, `[propext, Quot.sound]`), which shows the *arithmetic* does
not require choice; whether the statement over `ℚ_[2]` does is not settled here, in either direction.

Note also that `hx : x ≠ 0` in `rScale_valuation` comes from the ℤ-valued `Padic.valuation`, which
takes the value `0` at `0` (`Padic.valuation_zero`), so at `x = 0` the shift `n + v` fails for `n ≠ 0`. `Padic.addValuation` is `WithTop ℤ`-valued and carries an unguarded `map_mul` with
`v 0 = ⊤`, so the guard is a consequence of the codomain rather than of the mathematics.

## § XI, translation (the parabolic element; "the gap"): prior art, and what § XI formalizes

Translation `x ↦ x + d` is the action of the upper unipotent matrix `!![1, d; 0, 1]`, a parabolic
element for `d ≠ 0`; at `d = 0` the matrix is the identity. Beside the two kinds of scaling:
`ZeroParadox/Multihomed/ThreeMotions.md`. Prior art, read at source:

- **p-adic dynamics.** A. Fan, S. Fan, L. Liao and Y. Wang, "On minimal decomposition of p-adic
  homographic dynamical systems", arXiv:1305.0762v2 (2013). Under their assumption that the
  lower-left entry is `c ≠ 0`: p. 2, Case I, a homographic map of `P¹(ℚ_p)` with discriminant `0` has
  one fixed point and is conjugate to a translation `x ↦ x + α`; p. 12, Theorem 3.1, for such a map
  the complement of a disk about its unique fixed point is a minimal component. For the affine map
  `x ↦ x + 1` (`c = 0`), pp. 15–16, § 4.2, on a finite extension of `ℚ_p` each closed disk of
  radius `1` is invariant. D. Samaniego and X. Xarles, "Schottky groups over complete valued fields
  and Bruhat–Tits Λ-trees", arXiv:1609.07800v2 (2017), p. 16, Remark 4.9: over a complete, algebraically closed
  field `K` of characteristic `0` with residue characteristic `p > 0`, the mixed-characteristic case
  their Theorem 4.8 excludes, the closure of the orbit of `0` under
  `t ↦ t + 1` is `ℤ_p`, and the orbit closure of every point of `K` is a translate of `ℤ_p`, hence
  compact (they write "For any p ∈ P¹(K)", where `p` is a point of `P¹(K)`, not the prime; the
  orbit of `∞` is `{∞}`). Y. Wang and J. Yang, "On p-adic Möbius maps", arXiv:1512.01305v1
  (2015): p. 10, § 3, the classification of non-identity elements of `PSL(2, ℂ_p)` as parabolic,
  loxodromic or elliptic, with elliptic split into tame and wild; p. 11, Proposition 3.3(1), a p-adic
  Möbius map is parabolic if it is conjugate to `z ↦ z + 1`; p. 2, Theorem 1.1, the elements of
  `PSL(2, O_p)` are exactly the chordal isometries. W. Casselman, "Essays in harmonic analysis on
  p-adic SL(2): Geometry of the tree" (2019): p. 19, Proposition 8.1(a), upper unipotent elements of
  `N(p^{-m})` fix the tree nodes `ν_{-k}` for `k ≥ m`.
- **Mathlib at the pin:** `Matrix.GeneralLinearGroup.upperRightHom : AddChar R (GL (Fin 2) R)`
  (`LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean`), whose `AddChar` law is "translations add";
  `IsParabolic` (non-scalar, discriminant `0`) in the same file; and `parabolicFixedPoint` with
  `IsParabolic.smul_eq_self_iff` in `Topology/Compactification/OnePoint/ProjectiveLine.lean`. The
  `upperRightHom` identification `example` of § XI elaborates `upperRightHom`, and its `IsParabolic`
  `example` (for `d ≠ 0`) elaborates `IsParabolic` and `parabolicFixedPoint`.
- **TauCeti** (github.com/TauCetiProject/TauCeti, commit 9f9b83d), read at source:
  `Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_coe`, `k ↦ k + x` on `OnePoint K` for
  TauCeti's `upperRightHom` into `PSL(2, K)`, under `[DecidableEq K]`
  (`TauCeti/Topology/Compactification/OnePoint/ProjectiveLine.lean`), the analogous identification in
  `PSL(2, K)`, where § XI's is in `GL (Fin 2) ℚ_[2]`; in the same file,
  `Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom` (an element of
  `PSL(2, K)` fixing `∞` is parabolic exactly when it is a nonzero translation) and
  `isParabolic_iff_exists_conj_upperRightHom` (for `2 ≠ 0` in `K`, the parabolic elements are exactly
  the conjugates of nonzero translations), a field-generic counterpart of Wang–Yang Proposition 3.3(1); and, in
  `TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/Bruhat.lean`, the Bruhat decomposition
  `GL₂ = B ∪ B w B`, its covering half `TauCeti.GL2Borel.union_doubleCoset_weyl_eq_univ` and its
  disjointness half `TauCeti.GL2Borel.disjoint_doubleCoset_weyl`, with
  `TauCeti.GL2Borel.closure_insert_gl2WeylElement_eq_top` (the upper triangular group and the Weyl
  element generate `GL₂`). Outside this project's dependency closure, so not elaborated here.
- **The Bruhat decomposition, Möbius form:** the two `example`s over an arbitrary field factor a
  `2 × 2` matrix with lower-left entry `c ≠ 0` as translation, diagonal, Weyl element, translation, and
  one with `c = 0` and `d ≠ 0` as translation and diagonal. They are matrix identities and carry no
  invertibility hypothesis. Casselman (above), p. 5, Lemma 2.1 ("Bruhat factorization"), gives the
  `c ≠ 0` factorization with the Weyl representative `!![0, -1; 1, 0]`. That these factors generate
  `GL₂` is TauCeti's `closure_insert_gl2WeylElement_eq_top`; with the diagonal restricted to `rScale`,
  powers of `2`, nothing is claimed.
- **The SL₂ Weyl-element relation** `w(t) = x(t) y(-t⁻¹) x(t)`, with `x` and `y` the upper and lower
  unipotents, often called a Steinberg relation: the `example` before `ffSys` is the matrix identity
  over any field, `!![0, t; -t⁻¹, 0]` for `t ≠ 0`. For `f ≠ 0`, `ffSys f` exchanges `0` of `ℚ_[2]` and
  `∞` (`ffSys_swaps`) and is `x ↦ -f² · x⁻¹` on nonzero `x` (`ffSys_coe`), the Möbius formula of that
  matrix at `t = f`.
- **The Möbius types on `OnePoint ℂ`:** Rybalkina–Sergeichuk, arXiv:1308.4224 (full citation in
  `ZeroParadox/Multihomed/BendDie.md`), p. 3, defines hyperbolic, loxodromic, elliptic, and parabolic,
  "conjugate to `z ↦ z + 1`". The p-adic classification is Wang–Yang § 3 (above), for
  `PSL(2, ℂ_p)`. `spiral_not_mobius_conj_scale` (`ZeroParadox/Multihomed/BendDie.lean`) shows that
  no matrix in `GL (Fin 2) ℂ` conjugates `diag(2i, 1)` to a scalar multiple of `diag(2, 1)`, and
  `spiral_not_mobius_map_conj_scale` that no Möbius map on `OnePoint ℂ` conjugates `z ↦ 2iz` to
  `z ↦ 2z`, while `bend_conj_of_norm_ne_one` conjugates the two scalings by a homeomorphism.

What § XI does on `ℚ_[2]` is formalize known p-adic facts over `OnePoint ℚ_[2]` and identify them
with Mathlib's `upperRightHom` and `IsParabolic`. It has four `ℝ` control `example`s: the orbit of
`0` under `x ↦ x + 1` and under `x ↦ x - 1`, set beside the orbit results; a nonzero translation
moving every closed ball about `0` of radius `r ≥ 0`, set against the ball-fixing results
`add_image_ballLine_iff` (`ZeroParadox/Valuation/BallLine.lean` § VI) and `shift_fixes_axis_iff`
(`ZeroParadox/Valuation/BallTree.lean` § XVI); the real lens moving every closed ball about `0` of
positive radius, set beside the lens ball results; and `diag(√2, √2⁻¹)`, set
beside the determinant-one result. None of it is a new dynamical fact.

- **No translation orbit from a point of `ℚ_[2]` runs to `∞`.** (`∞` itself is fixed, `rShift_infty`.) On `OnePoint ℝ` the orbit of `0` under
  `x ↦ x + 1` tends to `∞`, and so does the orbit of `0` under `x ↦ x - 1` (the `ℝ` control
  `example`). On `OnePoint ℚ_[2]` the orbit of `0` under `x ↦ x + 1` does not
  (`q2_shift_orbit_not_to_infty`), and neither does the orbit of any `x` of `ℚ_[2]` under any `rShift d`:
  it stays in the closed ball of radius `max ‖x‖ ‖d‖` (`q2_shift_orbit_bounded_not_to_infty`, and the
  radius-bound `example` beside it, both over `ℚ_[2]` through `Padic.nonarchimedean` and
  `Padic.norm_int_le_one`). Prior art for the bound, credited and not elaborated in the corpus: Mathlib's
  `IsUltrametricDist.norm_add_le_max` and `IsUltrametricDist.norm_nsmul_le` compose to
  `‖x + n • d‖ ≤ max ‖x‖ ‖d‖` for an ultrametric seminormed additive group. `∞`, a
  point of `OnePoint ℚ_[2]`, is the only fixed point of `rShift d` for `d ≠ 0` (`rShift_fixed_iff`),
  and these orbits do not converge to it: the `ℝ` control uses that the naturals are unbounded, which
  fails for the 2-adic norm. In the literature, for `x ↦ x + 1`, this follows from the invariance of
  each closed disk of radius `1` (Fan–Fan–Liao–Wang § 4.2, above), and from the compact orbit
  closures of Samaniego–Xarles Remark 4.9 (above).
- **The orbit of `0` under `x ↦ x + 1` returns toward `0`.** Along the steps `2 ^ k` it tends to `0`
  of `ℚ_[2]` (`q2_shift_orbit_pow_two_tendsto_zero`), since `‖2 ^ k‖ → 0`. This orbit of `0` is the
  corpus's odometer orbit, dense in `ℤ_[2]` (`denseRange_odometer_orbit`,
  `ZeroParadox/Valuation/PadicErgodic.lean`); on `OnePoint ℝ` the orbit of `0` under `x ↦ x + 1` tends
  to `∞` instead (the `ℝ` control `example`). More generally, for every `d` and every `x` of `ℚ_[2]`,
  the orbit of `x` under `rShift d` tends to `x` along the steps `2 ^ k`
  (`q2_shift_orbit_pow_two_tendsto_start`). The closest Lean prior art located as of 2026-12-12 is in
  SauersML/group-approximation (commit b4cbab6,
  `GroupApproximation/Manuscript/NonMF/Full/ClopenShrink/Sharpness.lean`, read at source):
  `GroupApproximation.Full.NM11.exists_natCast_mem_of_mem_nhds`, every neighbourhood of `0` in `ℤ_[2]`
  contains a nonzero natural number, a power of `2`, and `not_isWandering_of_mem_nhds`, no
  neighbourhood of `0` is wandering for the odometer `x ↦ x + 1` on `ℤ_[2]`. Outside this project's
  dependency closure, so not elaborated here. Also located, as of 2026-12-13: google-deepmind/formal-papers
  (commit 6fbdced1be1c, `PaperLib/Topology/Instances/CantorSpace.lean`, read from source, not
  elaborated), `PiNat.binaryPrefixVal_odometer_iterate_mod`, after `m` steps of the carry odometer the
  first `n` bits, read as a number, have moved by `m` modulo `2 ^ n`, and
  `PiNat.dense_range_odometer_iterate`, every orbit of that odometer is dense. The digit congruence
  is `PiNat.binaryPrefixVal_odometer_iterate_mod` alone. At `m = 2 ^ k` it says that the first `k`
  bits return to their start, from any starting sequence: the bit-string form of recurrence along the
  steps `2 ^ k` for the step `+1`, whose § XI counterpart is `q2_shift_orbit_pow_two_tendsto_start` at
  `d = 1` (at `x = 0`, `q2_shift_orbit_pow_two_tendsto_zero`). The difference is carrier and
  formulation: their carrier is bit strings `ℕ → Bool` with the odometer defined bitwise and the
  statement a congruence on the first `k` bits, where § XI's carrier is `ℚ_[2]` with field addition
  and the statement a limit. Their file, read 2026-12-13, has no statement matching
  `q2_shift_orbit_bounded_not_to_infty`. Lean prior art beyond these credits, for the statement that a
  translation orbit of a point of `ℚ_[2]` does not tend to `∞` in `OnePoint ℚ_[2]`, and for recurrence
  along the steps `2 ^ k` beyond the bit-string form just credited, was not located in the search of
  2026-12-12, searched as follows; the formal-papers results were located after that search, on
  2026-12-13. Both statements were searched with Lean code search on GitHub, LeanExplore and
  theoremsearch (including a phrasing restricted to formal results). GitHub code search in Agda, Coq
  and Isabelle searched only adjacent topics: the Bruhat decomposition, parabolic Möbius maps, the
  Bruhat–Tits tree and translation length on the tree. The ultrametric and convergence steps of the
  § XI proofs include `Padic.nonarchimedean`, `Padic.norm_int_le_one`,
  `tendsto_pow_atTop_nhds_zero_of_norm_lt_one` and `Padic.norm_p_lt_one`, named in the proofs of
  `ZeroParadox/Valuation/RiemannSphere.lean` § XI. For a translation fixing a ball, Mathlib's
  `vadd_closedBall_zero` and `IsUltrametricDist.closedBall_eq_of_mem` are credited at
  `ZeroParadox/Valuation/BallLine.lean` § VI.
- **Translation does not move the valuation the way a scaling does.** For nonzero `x`,
  `rScale_valuation` is `v' = n + v`. For nonzero `x` and `d` with `v(x) ≠ v(d)`, the valuation of
  `x + d` is the smaller of the two (`shift_val_far`, `shift_val_near`); the guards come from the
  ℤ-valued `Padic.valuation`, as noted in the previous section. This is the strict ultrametric
  inequality, whose norm form is Mathlib's `Padic.add_eq_max_of_ne`. No function of the two input
  valuations gives `v(x + d)` (`shift_val_not_function`).
- **Translation conjugated by inversion (the lower unipotent; "the lens").** `rLens P` is
  `rShift (-P)` conjugated by `rInv`, so its powers add (`rLens_add`); for `P ≠ 0` its only fixed point
  is `0` of `ℚ_[2]` (`rLens_fixed_iff`); and its matrix is the lower unipotent `!![1, 0; -P, 1]` (the
  `example` writing `rLens P` as the Weyl conjugate of `upperRightHom (-P)`). `rInv` exchanges `0` of
  `ℚ_[2]` and `∞` (`rInv_swaps`), and the two are distinct (`OnePoint.coe_ne_infty`).
- **Determinant one.** No determinant-one matrix in `GL (Fin 2) ℚ_[2]` acts as `rScale 1`
  (`no_det_one_rScale_one`): its proof reduces to `2 * (c * c) = 1` in `ℚ_[2]`, which valuation parity
  rules out, so the obstruction is that `2` is not a square in `ℚ_[2]`. Over `ℝ`, the determinant-one
  `diag(√2, √2⁻¹)` acts on `OnePoint ℝ` as `x ↦ 2 * x` (the `ℝ` control `example` beside it). On
  `ℚ_[2]`, `diag(2, 2⁻¹)` acts as `rScale 2` (`det_one_rScale_two`). The same square-class
  obstruction is TauCeti's `Matrix.ProjectiveSpecialLinearGroup.exists_conj_upperRightHom_of_smul_infty`
  (`ProjectiveLine.lean`, commit 9f9b83d, read at source): conjugation by an element of `PSL(2, K)`
  fixing `∞` rescales every translation by the same nonzero square.
- **Translation and the balls about `0`.** `x ↦ x + d` maps the closed ball of radius `2 ^ (-n)` about
  `0` of `ℚ_[2]` onto itself iff `d` lies in it (`add_image_ballLine_iff`,
  `ZeroParadox/Valuation/BallLine.lean` § VI); on the tree of balls, `shift_fixes_axis_iff`
  (`ZeroParadox/Valuation/BallTree.lean` § XVI). Against it, the `ℝ` control `example` in § XI: a
  nonzero translation of `ℝ` moves every closed ball about `0` of radius `r ≥ 0`. Compare Casselman's
  Proposition 8.1(a), as summarised above. A translation fixes a vertex of the tree
  (`aff_fixes_vertex_iff` at `c = 1`, `m = 0`), and on `OnePoint ℚ_[2]`, for `d ≠ 0`, it fixes `∞`
  only (`rShift_fixed_iff`). `Reading:` CARRIER — for `d ≠ 0`, the same map is elliptic in TauCeti's
  sense on the tree (`TauCeti.GTree.IsElliptic`: fixes a vertex; the ball tree is not built as a
  TauCeti `GTree`) and parabolic on the sphere. That `Reading:` ends there; what follows is a
  citation. Wang–Yang (above), p. 17, Proposition 5.2(4), over `ℂ_p`: "If g is a parabolic element,
  then the fixed points of g is an open disc with its boundary with respect to the Berkovich
  topology". Their proof, on p. 18, takes `g = z + 1` and shows that a fixed point given by the disc
  `D(a, r)` has `r ≥ 1`. The tree-side prior art is in § XVI of `ZeroParadox/Valuation/BallTree.lean`,
  in its header and on `dist_ball_ball`, `aff_translation_length` and `aff_fixes_vertex_iff`.
- **Which balls the gap and the lens map onto themselves.** For `r ≥ 0`, with the closed ball of
  radius `r` about `0` of `ℚ_[2]` read inside `OnePoint ℚ_[2]`: `rShift d` maps it onto itself iff
  `‖d‖ ≤ r` (`rShift_image_sBall_iff`), and `rLens P` iff `‖P‖ * r < 1` (`rLens_image_sBall_iff`).
  Its `rInv`-image is, for `r > 0`, `∞` together with the points of norm at least `r⁻¹`, and, for
  `r = 0`, the single point `∞`; `rShift d` maps that image onto itself iff `‖d‖ * r < 1`
  (`rShift_image_capInfty_iff`), and `rLens P` iff `‖P‖ ≤ r` (`rLens_image_capInfty_iff`). The two
  `rInv`-image results are the two ball results conjugated by `rInv`. Against them, the `ℝ` control
  `example` beside them: the real lens of power `P ≠ 0` maps no closed ball about `0` of positive
  radius onto itself. `Reading:` on `OnePoint ℚ_[2]`, the gap holds still the large balls about `0`
  and the small neighbourhoods of `∞`, the lens the reverse, and `rInv` swaps the side at `0` with the
  side at `∞`; the `ℝ` controls show neither map, for nonzero `d` and `P`, holding still a closed ball
  about `0` of positive radius. Prior art: for `P ≠ 0` and radii in the value group,
  `rLens_image_sBall_iff` is an instance of the minimal decomposition of Fan–Fan–Liao–Wang (above),
  p. 12, Theorem 3.1: for a homographic map of `P¹(ℚ_p)` with discriminant `0` (the lens is one, with
  unique fixed point `0`), the complement of a closed disk about the fixed point is a minimal
  component, and the spheres about the fixed point inside that disk consist of minimal components.
  Their p. 5, Proposition 2.2, case 3(i), inversion sending a disk about `0` to the complement of the
  disk about `0` of reciprocal radius, is the inversion step behind the two `rInv`-image results. The
  corpus states these on `OnePoint ℚ_[2]` for every real radius `r ≥ 0`, on both sides, machine-checked.
  On the tree side of the translation result, Casselman (above), p. 21, the filtration paragraph: the
  points of the apartment fixed by the upper unipotent subgroup `N(𝔭^n)` are those on the branch
  `ν_n — ν_{n−1} — ⋯`.

`Reading:` the names "gap", "lens" (`rLens`, with "power `P`"), "focal point" and "2f" (`ffSys`) are
optics vocabulary only.
