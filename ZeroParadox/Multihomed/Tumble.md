# Tumble — a one-parameter family of SU(2) Möbius maps on `OnePoint ℂ`

Ride-along companion to `ZeroParadox/Multihomed/Tumble.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XXXVI.

## Formal Overview (AI-assisted)

`tumbleMat θ` is the matrix `[[cos(θ/2), i sin(θ/2)], [i sin(θ/2), cos(θ/2)]]`, of determinant one
(`tumbleMat_det`) and in `Matrix.specialUnitaryGroup (Fin 2) ℂ` (`tumbleMat_mem_SU2`). `tumble θ` is
that matrix in `GL (Fin 2) ℂ`, acting on the one-point compactification `OnePoint ℂ` (the Riemann
sphere) by Mathlib's Möbius action `OnePoint.instGLAction`. Below, `0` is `0` of ℂ and `∞` is `∞` of
`OnePoint ℂ`; ℂ is the only carrier.

- § I. The images of `0` and `∞` in closed form (`tumble_smul_zero`, `tumble_smul_infty`), read off
  Mathlib's `OnePoint.smul_some_eq_ite` and `OnePoint.smul_infty_eq_ite`.
- § II. `tumble π` acts as inversion, `onePointInv`, `z ↦ 1/z`
  (`tumble_pi_eq_onePointInv`), equivalently as the homeomorphism `onePointInvHomeo`
  (`tumble_pi_eq_onePointInvHomeo`).
- § III. `tumble θ` sends `0` to `∞` iff `θ = (2k + 1)π` (`tumble_zero_eq_infty_iff`); where
  `cos(θ/2) ≠ 0` it sends `0` to `i tan(θ/2)` (`tumble_zero_of_cos_ne`); so the image of `0` is `∞`
  or a point `t i` of the imaginary axis (`tumble_zero_on_meridian`).
- § IV. `zeroInfty` is the set `{0, ∞}`. `tumble θ` maps it into itself iff `θ = kπ`
  (`tumble_mapsTo_zeroInfty_iff`); the control is `θ = π/2` (`tumble_half_pi_not_mapsTo`). Every
  scaling `lmScale c` and `onePointInvHomeo` map `zeroInfty` into itself
  (`lmScale_mapsTo_zeroInfty`, `onePointInv_mapsTo_zeroInfty`), so the subgroup of permutations of
  `OnePoint ℂ` they generate, `scaleInvGroup`, lies in the set-stabilizer of `zeroInfty`
  (`scaleInvGroup_le_stabilizer`). Membership in `scaleInvGroup` forces `θ = kπ`
  (`tumble_of_mem_scaleInvGroup`), and `tumble (π/2)` is not a member (`tumble_half_pi_not_mem`).
  The two converses differ. That of `tumble_of_mem_scaleInvGroup` holds: the first `example` after
  `tumble_half_pi_not_mem` is the iff. That of `scaleInvGroup_le_stabilizer` is false: the second
  `example` is the swap of the points 1 and 2 of ℂ, which keeps `zeroInfty`, the set {0 of ℂ, ∞ of
  `OnePoint ℂ`}, and is not in `scaleInvGroup`.

Not proved here: continuity of `θ ↦ tumble θ`, and any statement about the round sphere of `ℝ³`.

Axiom footprints: the `PurityCheck` section at the end of `Tumble.lean`; every declaration shows
`[propext, Classical.choice, Quot.sound]`.

## Prior art

- Mathlib: `OnePoint.instGLAction` (`MulAction (GL (Fin 2) K) (OnePoint K)` for a field `K` with
  `DecidableEq K`), `OnePoint.smul_some_eq_ite`, `OnePoint.smul_infty_eq_ite`,
  `Matrix.specialUnitaryGroup`, `Real.cos_eq_zero_iff` (`cos θ = 0 ↔ ∃ k, θ = (2k + 1)π / 2`),
  `Real.sin_eq_zero_iff` (`sin x = 0 ↔ ∃ n, nπ = x`). A statement about rotations of `OnePoint ℂ`
  was not located in the pinned Mathlib as of 2026-12-18, searched as follows: grep of Mathlib for
  `Riemann sphere|Möbius transformation|stereographic` (5 files, none on rotations of `OnePoint ℂ`)
  and theoremsearch (the formal phrasing returned `OnePoint.instGLAction`). The null is
  uninformative.
- TauCeti, github.com/TauCetiProject/TauCeti at commit `a76c352`, outside this project's dependency
  closure, read at source:
  - `TauCeti/Topology/Compactification/OnePoint/ProjectiveLine.lean`: `OnePoint.inversion`, "The
    Möbius transformation `z ↦ 1 / z`, the class in `PGL(2, K)` of `!![0, 1; 1, 0]`", with
    `inversion_smul_zero` (`0` to `∞`), `inversion_smul_infty` (`∞` to `0`), `inversion_smul_coe`
    (`z ≠ 0` to `z⁻¹`) and `inversion_mul_self` (an involution); and
    `Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff`, "The class of
    `!![a, b; c, d]` sends `0` to `∞` exactly when `d = 0`". For `tumbleMat θ` that entry is
    `cos(θ/2)`, the case split in `tumble_smul_zero`.
  - `TauCeti/Geometry/Manifold/Instances/OnePoint/RoundSphere.lean`: `OnePoint.sphereCoords_coe`,
    "A finite point `z` goes to `(2 Re z, -2 Im z, |z|² - 1) / (1 + |z|²)`", and
    `Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul`, "An element `g` of `SU(2)` acts on the
    Riemann sphere through `PSL(2, ℂ)` and on the round sphere by the rotation `SU2.toSO3 g`", where
    `TauCeti.SU2.toSO3` is the double cover `SU(2) → SO(3)`. This project does not combine it with
    `tumbleMat_mem_SU2`, and proves nothing about `tumble θ` on the round sphere.
  - `TauCeti/RepresentationTheory/SU2/RotationTorus.lean`: `TauCeti.SU2.toSO3_torusHom`,
    "`toSO3 (torusHom z) = rotationTorusHom (z ^ 2)`", the maximal torus `diag(z, z⁻¹)` of `SU(2)`
    (`TauCeti.SU2.torusHom`) going to the rotations about the axis `(0, 0, 1)`.
- Corpus: `onePointInv`, `onePointInvHomeo`, `onePointInv_swaps`, `rInv_eq_onePointInv`
  (`ZeroParadox/Valuation/RiemannSphere.lean`); `tb_fix_zero`, `tb_fix_infty`, `flip_poles`,
  `conj_swaps_poles` (`ZeroParadox/Multihomed/TwoAdicBend.lean`); `lmScale`
  (`ZeroParadox/Multihomed/LimitMotion.lean`). The 2-adic contrast: `no_path_zero_infty`
  (`ZeroParadox/Valuation/PolePassage.lean`), no continuous path from `0` of `ℚ_[2]` to `∞` in
  `OnePoint ℚ_[2]`.
