# Prior art and citations for `ZeroParadox/Valuation/FullCopy.lean`

Search record for the file, run 2026-11-29 before the Lean was written. Each standard name below was
retrieved or elaborated, not recalled.

## What was already stated, and is now a pointer

| Fact | Where it already lives | Form in this file |
|---|---|---|
| `‖2 ^ n‖ = 2 ^ (-n)` in `ℚ_[2]` | Mathlib `Padic.norm_p_zpow`; corpus `givens_norm_two_zpow` (`ZeroParadox/Givens.lean`) | anonymous `example` |
| `x ↦ a * x` is a similarity of ratio `‖a‖` | Mathlib `DilationEquiv.mulLeft` (`Mathlib/Analysis/Normed/Field/Lemmas.lean`) | anonymous `example`, `rfl` |
| `c • closedBall x r = closedBall (c • x) (‖c‖ * r)` | Mathlib `smul_closedBall'` (`Mathlib/Analysis/Normed/Module/Ball/Pointwise.lean`) | anonymous `example` |
| `R ≃ₗ[R] R ∙ x` for nonzero `x` | Mathlib `LinearEquiv.toSpanNonzeroSingleton` (`Mathlib/LinearAlgebra/Span/Basic.lean`) | anonymous `example` |
| a homeomorphism maps `𝓝 x` onto `𝓝 (f x)` | Mathlib `Homeomorph.map_nhds_eq` | used in `rInv_map_nhds_zero` |
| the scaling `x ↦ 2 ^ n * x` at `n = 1`, on `ℤ_[2]` | corpus `zoom_dist`, `zoom_range` (`ZeroParadox/Valuation/UltrametricView.lean`) | not restated |
| inversion between shells | corpus `ballLine_inv_shell` (`ZeroParadox/Valuation/BallLine.lean`), `inversion_reverses_filtration` | not restated |

Named here because the corpus needs the name: `ball_copy` (the `Set.BijOn` form on `ballLine`),
`rInv_map_nhds_zero`, `inv_mem_ballLine_iff`, `Ninf`, `rInv_mem_Ninf_iff`, `rInv_image_ballLine`,
`Ninf_mem_nhds_infty`, and the real-chart order isomorphisms `realZeroCopy`, `realInftyTail`,
`realInv` (built with Mathlib's `StrictMono.orderIsoOfSurjective`). `exact?` on the generic shapes of
`ball_copy` and `inv_mem_ballLine_iff` (stated on `Metric.closedBall`, not `ballLine`) closed neither;
on `rInv_map_nhds_zero` it returned only this file's declaration.

## Standard vocabulary, retrieved

- Self-similarity / similarity map: M. L. Lapidus and H. Lu, *The Geometry of p-Adic Fractal Strings: A
  Comparative Survey*, arXiv:1105.2966, Definition 4.1: "A map Φ: ℤ_p → ℤ_p is called a similarity
  contraction mapping of ℤ_p if there is a real number r ∈ (0,1) such that |Φ(x)−Φ(y)|_p = r·|x−y|_p
  for all x, y ∈ ℤ_p". Mathlib's name for the same shape on a normed field is `DilationEquiv.mulLeft`.
- Balls about 0 are scaled copies of `ℤ_p`: A. Giordano Bruno and S. Virili, *Algebraic Yuzvinski
  Formula*, arXiv:1111.1287, § 3, Remark 3.1: "D_p(p^m) = p^{−m} ℤ_p for every m ∈ ℤ".
- The unit ball of `ℚ_p` and `ℤ_p`: M. Morillon, arXiv:1901.04021, Proposition 6, "The topological ring
  Zp and the large unit ball B(0, 1) of Qp are isomorphic" (there `ℤ_p` is built as an inverse limit).

## Earlier formalizations located

- Lean: DrAbx123/Formalization-of-Inter-universal-Teichmuller-Theory-IUT-and-abc-conjecture @ 94d50071,
  `tmp/sheaf/xif/paper/Mzk1AnnulusMeasurePrimeActual.lean`, `pScalar_smul_closedBall`
  ("`p • closedBall 0 R = closedBall 0 (R/p)`"), and `prime_smul_closedBall`,
  `prime_pow_smul_closedBall` in sibling files: the prime-power scaling of closed balls about 0, over a
  `ℚ_p` extension, via Mathlib's `smul_closedBall`. Same shape as `ball_copy` and the set-form
  `example`; no inversion or sphere statement there.
- Lean, inversion on `OnePoint ℂ` as a homeomorphism: LeanPool/lean-pool @ 646bda5f,
  `LeanPool/JacobianDiffgeo/ProjectiveLine/Inversion.lean` (`inversionHomeomorph`); the `ℚ_[2]` map
  `rInvHomeo` and its credits are in `ZeroParadox/Valuation/RiemannSphere.md`.

## Searches run (2026-11-29)

- Corpus: identifier grep over `ZeroParadox/**/*.lean` for every declared name (no collisions) and for
  `norm_two_zpow`, `zoom_dist`, `copyEquiv`, `ballGrp`, `dualChart`, `rInv_iso`.
- Pinned Mathlib: grep for `≃ᵈ`, `smul_closedBall`, `toSpanNonzeroSingleton`, interval `≃o`.
- theoremsearch: "every closed ball in the p-adic integers is homeomorphic and isometric up to scale to
  Z_p" (informal, 6 results); "multiplication by p^n is an isomorphism of additive groups from Z_p onto
  p^n Z_p" (informal, 6); "scaling by a nonzero element of a normed field maps closed ball onto closed
  ball of scaled radius" (formal, 6; top hits `smul_closedBall'`, `smul_closedBall`).
- LeanExplore: "multiplication by nonzero element of normed division ring as dilation equivalence"
  (`DilationEquiv.mulLeft`, `DilationEquiv.mulRight`).
- GitHub code search, all `incomplete_results: false`: `smul_closedBall Padic language:Lean` (11);
  `padic ball language:Agda` (28, none a scaling copy); `extension:md agda padic ball scaling` (10, none);
  `padic ball language:Coq` (3, none); `p_adic ball language:Isabelle` (12, AFP `Computational_pAdics`,
  none a scaling copy); `repo:zariuq/MeTTapedia Padic` (2, none); `"OnePoint" "nhds" inversion infty
  language:Lean` (25).
- A scaled-ball copy carried by inversion to the neighbourhoods of ∞ (`rInv_mem_Ninf_iff`): not located
  as of 2026-11-29, searched as above.
