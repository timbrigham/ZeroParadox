# Walsh products of the coin's digits: prior art, directions and fences

Ride-along for `ZeroParadox/Information/WalshCoin.lean`. The Lean file holds the declarations, the controls
and the glosses; this file holds the directions of each implication, the prior art and the fences.

## What the file states, as conditionals

`walsh S w` is the Walsh product of the finite set `S` of stages, sign `-1` where a stage fires. The
coin is `trials p hp` on `ℕ → Bool`, `p ≤ 1`.

- § A. `integral_walsh_mul` (inner product `(1 - 2p) ^ |S ∆ T|`), `integral_walsh` (the mean),
  `walsh_orthogonal_iff` (for `S ≠ T`, orthogonal iff `p = 1/2`, both directions),
  `integral_walsh_mul_fair` (orthonormal under `fairTape`), `padic_walsh_orthonormal` (orthonormal on
  ℤ_[2] under `haarZp`, through `padicTape`).
- § B. `walsh_xor`: each `walsh S` is a character of `(ℕ → Bool, xor)`. On ℤ_[2] under `+`, digit 0's
  Walsh product is multiplicative and digit 1's is not (two `example`s).
- § C. `integral_biasedWalsh_mul`: for `0 < p < 1`, the `p`-biased products `biasedWalsh p S` are
  orthonormal under `trials p hp`.
- § D. `walsh_linearIndependent` (no measure in the statement); `integral_walsh_sub_const_sq` (the
  variance); `det_gram4` and `det_gram4_ne_zero_iff` (the Gram matrix of the four products on stages
  `{0, 1}`).

## Directions

- `walsh_orthogonal_iff` needs `S ≠ T`; at `S = T` the inner product is 1 at every `p`.
  `integral_walsh_mul_fair` uses only its backward direction; `padic_walsh_orthonormal` is that composed
  with `map_padicTape_haarZp` (`ZeroParadox/Information/PoleWithinEnsemble.lean` § XI), one way.
- `walsh_linearIndependent` is proved through `integral_walsh_mul_fair`, and its statement names no
  measure. `det_gram4_ne_zero_iff`: the Gram matrix under `trials p hp` is nonsingular iff `0 < p < 1`.
- `Reading:` INVARIANT and CARRIER. As functions on the tape the products are linearly independent at every
  `p` (INVARIANT); as elements of `L²(trials p hp)` the four on stages `{0, 1}` keep a nonsingular Gram
  matrix only for `0 < p < 1` (CARRIER, the controls at `p = 0` and `p = 1`). Orthonormality of the
  plain products needs `p = 1/2`; of the biased products, any `0 < p < 1`.
- `walsh_xor` versus 2-adic addition: the tape's group is `xor`, digitwise with no carry, and ℤ_[2]'s
  is `+`, with carry; `padicTape` carries the measure (`PoleWithinEnsemble.lean` § XI) and does not carry the group law at
  digit 1 (the § B CONTROL).

## Controls

- `p = 0` and `p = 1`: the Gram determinant is 0. `p = 1/4`: `∫ walsh {0} * walsh {0, 1} = 1/2`.
- The product of `sgnCoord` (`+1` on `true`) over `{0}` fails the `xor` law at the all-`false` tape;
  `walsh S` is `(-1) ^ |S|` times that product (the § A `example`), so the sign is load-bearing.
- `twoAtoms` (half the mass on each constant tape): `walsh {0}` and `walsh {1}` have mean 0 and
  `∫ walsh {0} * walsh {1} = 1`, so zero means do not give orthogonality without independence.
- First unjustified step: none inside the Lean; the `Reading:` above is interpretation.

## Prior art

- Corpus. `ZeroParadox/Information/FairCoinLadder.lean` § E: the single coordinates `sgnCoord` and
  `padic_sgnDigit_orthonormal` (the `|S| = 1` case up to sign). `map_padicTape_haarZp`
  (`PoleWithinEnsemble.lean` § XI). `iIndepFun.integral_fun_prod_comp` (Mathlib) carries the product
  integral in `integral_prod_coord`.
- Literature, read in the PDF 2026-12-02. Nourdin, Peccati and Reinert, arXiv:0810.2890, Remark 2.8:
  for the fair Rademacher sequence, `{1}` with the finite products `X_{i_1} ⋯ X_{i_n}` is an orthonormal
  basis of `L²(σ{X})`; `{-1, +1}^ℕ` under coordinatewise multiplication is the Cantor group, whose
  normalized Haar measure is the law of `X`, and its dual is exactly those products.
  Goda, Suzuki and Yoshiki, arXiv:1312.5850, Proposition 4: `b`-adic Walsh functions on `[0, 1]^s`
  multiply under digitwise addition `⊕` (item 1), are orthonormal under Lebesgue measure (item 3), and
  form a complete orthonormal system in `L₂([0, 1]^s)` (item 5). Both are the fair case; neither
  states the `(1 - 2p) ^ |S ∆ T|` inner product. Completeness in `L²` is not stated here.
- p-biased analysis: `Polarnova/FABL@164f830`, `FABL/Chapter08/BiasedAnalysis.lean`, as recorded in
  `FairCoinLadder.md` § E (not re-read here); its `productMean_biasedSignPMF_monomial` is
  `integral_walsh` on a finite cube.
- Lean, source read at the commit, not elaborated (PARTLY VERIFIED); each is the uniform measure on a
  FINITE cube. `TauCetiProject/TauCeti@f84473e`, `TauCeti/Analysis/Fourier/BooleanCube/Walsh.lean`:
  `TauCeti.walsh` on `ι → ZMod 2`, `walsh_add`, `walsh_mul_walsh` (`walsh S * walsh T = walsh (S ∆ T)`),
  `expect_walsh_mul_walsh` (orthonormal, `[Fintype ι]`), `existsUnique_walsh_eq_addChar`,
  `sum_walshCoeff_mul_walsh`. `LeanPool/lean-pool@dfedc5a`, `LeanPool/LeanBooleanfun/Basic.lean`:
  `walshCharacter` on `Fin n → Fin 2`, `walsh_add`, `walsh_mul_eq`, `walsh_orthonormal`,
  `walshOrthonormalBasis`, `walsh_plancherel`. `vltanh/lean4-banach-probability@99a20ee`,
  `BanachProbability/SignCube/Walsh.lean`: `walsh` on `Fin N → Bool` through `coin` (defined in
  `SignCube/Basic.lean`, not read), `avg_walsh_mul_walsh`, `sum_walsh_smul_walshCoeff`.
- Mathlib, pinned, elaborated by `#check` 2026-12-02: `AddChar.linearIndependent`
  (`Mathlib/Analysis/Fourier/FiniteAbelian/Orthogonality.lean`) and `AddChar.complexBasis`
  (`PontryaginDuality.lean`), both for a `Finite` group; `ℕ → Bool` is not finite, so
  `walsh_linearIndependent` is proved by orthogonality instead.
- GitHub code search, 2026-12-02: Lean "walsh biased bernoulli" (43, `incomplete_results: false`),
  snippets read only: `Jiyuan-Tan/CausalSmith` `BernoulliMoments.lean` (centred monomials
  `∏ (1{z j} − p j)`, the biased-cube basis), `paulklemstine/Lean` `BernoulliInfluenceSqrt.lean`,
  `michael-haufschild-gib/hgt` `BiasedWalshInteractionMechanics.lean`, each over a `Fintype` index.
  Isabelle `extension:thy` "walsh" (3, false): `amarshat/pqc-assay` `RM_Chi.thy`, finite sums of Walsh
  characters on `n`-bit indices; "walsh orthonormal" (0, false). Coq `extension:v` "walsh" (277, false;
  first page: Walsh–Hadamard matrices over ℚ in `Horsocrates/theory-of-systems-coq`, and non-Coq `.v`
  files) and "walsh bernoulli" (0, false). Agda `extension:agda` "walsh" (57, false; first page
  unrelated). Not located as of 2026-12-02, searched as follows: a formal statement of the inner
  product of Walsh products under an infinite `p`-biased product measure, or of Walsh-product
  orthonormality on the infinite tape or on ℤ_[2]; searched by the code searches above and the three
  Lean files read. Each null is evidence about those queries.

## Fences

- The tape is `ℕ → Bool` with `S` finite; nothing here states completeness in `L²` or an expansion.
- The 2-adic statements are about `padicTape` and `haarZp`; continuity and the digits above 1 under `+`
  are not stated here. Additive characters of ℤ_p: `ZeroParadox/Valuation/PadicCharacter.lean`.
- Footprints: every declaration is `[propext, Classical.choice, Quot.sound]` except `sets4`,
  `[propext, Quot.sound]`, and `cardTab`, `[propext]`.
