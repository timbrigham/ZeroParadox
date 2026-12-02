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
- `Statement:` `walsh_linearIndependent`: the products are linearly independent as functions on the
  tape (no measure in the statement); it is proved through `integral_walsh_mul_fair`.
  `det_gram4_ne_zero_iff`, for the four products on stages `{0, 1}` only: the Gram matrix under
  `trials p hp` is nonsingular iff `0 < p < 1`. `walsh_orthogonal_iff`: orthogonality of two DISTINCT
  products needs `p = 1/2` (the diagonal is 1 at every `p`); `integral_biasedWalsh_mul`: the biased
  products are orthonormal for any `0 < p < 1`.
- `Reading:` INVARIANT and CARRIER. The measure-free independence above is read as INVARIANT; the
  Gram and orthogonality statements, which name a measure, are read as CARRIER (the controls at
  `p = 0` and `p = 1`).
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
- Literature, statement text (theoremsearch), 2026-12-02. Nourdin, Peccati and Reinert, arXiv:0810.2890, Remark 2.8:
  for the fair Rademacher sequence, `{1}` with the finite products `X_{i_1} ⋯ X_{i_n}` is an orthonormal
  basis of `L²(σ{X})`; `{-1, +1}^ℕ` under coordinatewise multiplication is the Cantor group, whose
  normalized Haar measure is the law of `X`, and its dual is exactly those products.
  Goda, Suzuki and Yoshiki, arXiv:1312.5850, Proposition 4: `b`-adic Walsh functions on `[0, 1]`
  multiply under digitwise addition `⊕` if `x ⊕ y` is not a `b`-adic rational (item 1); on
  `[0, 1]^s` they are orthonormal under Lebesgue measure (item 3) and form a complete orthonormal
  system in `L₂([0, 1]^s)` (item 5). Both are the fair case; neither
  states the `(1 - 2p) ^ |S ∆ T|` inner product. Completeness in `L²` is not stated here.
- p-biased analysis: `Polarnova/FABL@164f830`, `FABL/Chapter08/BiasedAnalysis.lean`, source read at
  the commit, not elaborated (PARTLY VERIFIED), on the finite cube `Fin n`. Its
  `productMean_biasedSignPMF_monomial` is `integral_walsh` on a finite cube. `biasedMonomial`,
  `biasedMonomial_apply` (the product of standardized signs on `S`) and `biased_fourier_expansion`
  formalize O'Donnell, *Analysis of Boolean Functions*, Definition 8.40 (the `p`-biased product Fourier
  basis; cited through FABL, the book not read); `biasedSiteFourierFunction_orthonormal` is the
  one-site orthonormality for `0 < p < 1`.
- Lean, source read at the commit, not elaborated (PARTLY VERIFIED). `TauCetiProject/TauCeti@f84473e`,
  `TauCeti/Analysis/Fourier/BooleanCube/Walsh.lean`, for any index type `ι`: `TauCeti.walsh` on
  `ι → ZMod 2`, `walsh_add` (the character law), `walsh_mul_walsh` (`walsh S * walsh T = walsh (S ∆ T)`),
  `walsh_injective`; on a finite cube only: `expect_walsh_mul_walsh` (orthonormal under the uniform
  average, `[Fintype ι]`), `sum_walshCoeff_mul_walsh` (`[Fintype ι]`), `existsUnique_walsh_eq_addChar`
  (`[Finite ι]`). `LeanPool/lean-pool@dfedc5a`, `LeanPool/LeanBooleanfun/Basic.lean`:
  `walshCharacter` on `Fin n → Fin 2`, `walsh_add`, `walsh_mul_eq`, `walsh_orthonormal`,
  `walshOrthonormalBasis`, `walsh_plancherel`. `vltanh/lean4-banach-probability@99a20ee`,
  `BanachProbability/SignCube/Walsh.lean`: `walsh` on `Fin N → Bool` through `coin` (defined in
  `SignCube/Basic.lean`, not read), `avg_walsh_mul_walsh`, `sum_walsh_smul_walshCoeff`.
- Lean on an infinite product, source read at the commit, not elaborated (PARTLY VERIFIED).
  `plby/lean-proofs@8822f7d`, `src/latest/ErdosProblems/Erdos520/`: `Model.lean` defines
  `μ := Measure.infinitePi fun _ : ℕ => coin` on `ℕ → Bool`, `coin` the fair law, and the sign `ε`
  (`+1` on `true`); `FreshExpansion.lean` defines `freshCharacter omega S := ∏ p ∈ S, ε omega p`;
  `OrthogonalMaximal.lean` has `freshCharacter_mul` (`freshCharacter S * freshCharacter T =
  freshCharacter (S ∆ T)`), `integral_freshCharacter_of_nonempty` (mean 0 for nonempty `S`) and
  `integral_f_mul_f` (orthonormality of the products over the prime-factor sets of squarefree
  integers): up to sign convention, the fair case `p = 1/2` of `integral_walsh` and, for those index
  sets, of `integral_walsh_mul_fair`, on the same tape. Adjacent: `michael-haufschild-gib/hgt@54e02c6`,
  `formal/GaloisForLFunctions/HTGeometry/BooleanPrimeDiagonalWeakConvergence.lean`:
  `infiniteBooleanReplicaWalsh` (finite-support Walsh characters on `I → ZMod 2 × ZMod 2`, any `I`),
  `infiniteBooleanReplicaWalsh_add`, and `integral_infiniteBooleanReplicaWalsh_infinitePi` (over
  `Measure.infinitePi μ` on `Nat.Primes → ZMod 2 × ZMod 2`, for any one-site probability laws `μ`,
  the integral of a Walsh character is the product of the one-site integrals).
- Mathlib, pinned, elaborated by `#check` 2026-12-02: `AddChar.linearIndependent`
  (`Mathlib/Analysis/Fourier/FiniteAbelian/Orthogonality.lean`) and `AddChar.complexBasis`
  (`PontryaginDuality.lean`), both for a `Finite` group. The finiteness-free standard route is
  Dedekind–Artin independence of characters, `linearIndependent_monoidHom`
  (`Mathlib/LinearAlgebra/LinearIndependent/Basic.lean`). `walsh_linearIndependent` is proved through
  orthonormality under `fairTape`.
- GitHub code search, 2026-12-02: Lean "walsh biased bernoulli" (43, `incomplete_results: false`),
  snippets read only: `Jiyuan-Tan/CausalSmith` `BernoulliMoments.lean` (centred monomials
  `∏ (1{z j} − p j)`, the biased-cube basis), `paulklemstine/Lean` `BernoulliInfluenceSqrt.lean`,
  `michael-haufschild-gib/hgt` `BiasedWalshInteractionMechanics.lean`, each over a `Fintype` index.
  Isabelle `extension:thy` "walsh" (3, false): `amarshat/pqc-assay` `RM_Chi.thy`, finite sums of Walsh
  characters on `n`-bit indices; "walsh orthonormal" (0, false). Coq `extension:v` "walsh" (277, false;
  first page: Walsh–Hadamard matrices over ℚ in `Horsocrates/theory-of-systems-coq`, and non-Coq `.v`
  files) and "walsh bernoulli" (0, false). Agda `extension:agda` "walsh" (57, false; first page
  unrelated). Lean `extension:lean` "walsh infinitePi" (8, false: the plby and hgt files above),
  "walsh bernoulli infinitePi" (2, false; neither a Walsh-product integral) and "walsh haar padic"
  (13, false; first page: import lines only). Not located as of 2026-12-02, searched as follows: a
  formal statement of the inner product `(1 - 2p) ^ |S ∆ T|` of Walsh products under an infinite
  `p`-biased product measure, of a `p`-biased orthonormal family on the infinite tape, or of
  Walsh-product orthonormality on ℤ_[2] under Haar measure; searched by the code searches above and
  the Lean files read at the commits above. Each null is evidence about those queries.

## Fences

- The tape is `ℕ → Bool` with `S` finite; nothing here states completeness in `L²` or an expansion.
- The 2-adic statements are about `padicTape` and `haarZp`; continuity and the digits above 1 under `+`
  are not stated here. Additive characters of ℤ_p: `ZeroParadox/Valuation/PadicCharacter.lean`.
- Footprints: every declaration is `[propext, Classical.choice, Quot.sound]` except `sets4`,
  `[propext, Quot.sound]`, and `cardTab`, `[propext]`.
