# Walsh products of the coin's digits: prior art, directions and fences

Ride-along for `ZeroParadox/Information/WalshCoin.lean`. The Lean file holds the declarations, the controls
and the glosses; this file holds the directions of each implication, the prior art and the fences.

## What the file states, as conditionals

`walsh S w` is the Walsh product of the finite set `S` of stages, sign `-1` where a stage fires. The
coin is `trials p hp` on `ℕ → Bool`, `p ≤ 1`.

- § A. `integral_walsh_mul` (inner product `(1 - 2p) ^ |S ∆ T|`), `integral_walsh` (the mean),
  `walsh_orthogonal_iff` (for `S ≠ T`, orthogonal iff `p = 1/2`, both directions),
  `walsh_pairwise_orthogonal_iff` (every two distinct products orthogonal iff `p = 1/2`, both
  directions), `integral_walsh_mul_self` (the diagonal is 1 under every probability measure on the
  tape), `integral_walsh_mul_fair` (orthonormal under `fairTape`), `padic_walsh_orthonormal` (orthonormal on
  ℤ_[2] under `haarZp`, through `padicTape`).
- § B. `walsh_xor`: each `walsh S` is a character of `(ℕ → Bool, xor)`. On ℤ_[2] under `+`, digit 0's
  Walsh product is multiplicative and digit 1's is not (two `example`s).
- § C. `integral_biasedWalsh_mul`: for `0 < p < 1`, the `p`-biased products `biasedWalsh p S` are
  orthonormal under `trials p hp`. At `p = 1/2`, `biasedWalsh (1/2) S = (-1) ^ |S| * walsh S`. At
  every `p`, `biasedBit p (w i)` is `sgnCoord i w` centred by `2p - 1` and divided by `bSig p` (`rfl`).
  Both are `example`s in § F.
- § D. `walsh_linearIndependent` (no measure in the statement); `integral_walsh_sub_const_sq` (the
  variance); `det_gram4` and `det_gram4_ne_zero_iff` (the Gram matrix of the four products on stages
  `{0, 1}`).
- § F. `walsh_mul_walsh`: `walsh S * walsh T = walsh (S ∆ T)`, pointwise. `walsh_padicTape_eq_of_appr_eq`:
  for `S ⊆ range n`, `walsh S ∘ padicTape` is constant on each depth-`n` cell, the cell being agreement
  of `appr n` (`appr_eq_iff_padicTape_eq`, `padicTape_preimage_cylinder`, `PoleWithinEnsemble.lean`
  § XI); `toZModPow_eq_iff_appr_eq` restates agreement of `appr n` (the depth-`n` cell, at `p = 2`)
  as equal residues mod `p ^ n`, on ℤ_[p] for every prime `p` (the `p = 3` instance is an `example`);
  `appr_eq_of_toZModPow_eq` carries `k ≤ n`: equal residues mod `p ^ n` give `x.appr k = y.appr k`.
  `walshCell_linearIndependent`, `walshCell_span`, `walshCellBasis`: the `2 ^ n` products read on
  `ZMod (2 ^ n)` are a basis of `ZMod (2 ^ n) → ℝ`. `exists_walsh_expansion`: every real function of
  the residue `toZModPow n x` is a combination of the `walsh S (padicTape x)`, `S ⊆ range n`.
- § G. `Statement:` `walsh_padicTape_cell_iff`: `walsh S ∘ padicTape` is constant on every depth-`n`
  cell iff `S ⊆ range n`, both directions; the backward direction is `walsh_padicTape_eq_of_appr_eq`.
  The witnesses for the forward direction are `0` and `2 ^ m`, `m ∈ S`, `n ≤ m`
  (`appr_two_pow`, `padicTape_two_pow`, `walsh_padicTape_zero`, `walsh_padicTape_two_pow`).
  `Statement:` `walshCellBasis_repr_eq_integral`: the coordinate of `f` at `T` in `walshCellBasis n`
  is `∫ f (toZModPow n x) * walsh T (padicTape x) ∂haarZp`; `walsh_expansion_repr` is the expansion
  with those coordinates (`walshCellBasis_apply`); `walsh_expansion_unique`: any family
  `c : Cells n → ℝ` with `f (toZModPow n x) = ∑ S, c S * walsh S (padicTape x)` for every `x : ℤ_[2]`
  is those coordinates (`f` is a function of the residue).
  `Statement:` `walshCellBasis_repr_eq_integral_of_orthonormal`: the same coordinate formula with
  `haarZp` replaced by any finite measure `μ` on ℤ_[2] under which the products `walsh S ∘ padicTape`,
  `S ⊆ range n`, are orthonormal; that hypothesis forces `μ` to be a probability measure
  (`isProbabilityMeasure_of_walsh_orthonormal`).
  `Statement:` `walsh_orthonormal_of_repr_eq_integral`: for any measure `μ` on ℤ_[2], the formula for
  every `f` and `T` gives orthonormality of those products under `μ`.
  `Statement:` `walshCellBasis_repr_eq_integral_iff_orthonormal`: for any measure `μ` on ℤ_[2], the
  formula for every `f` and `T` iff those products are orthonormal under `μ`, both directions.
  `Statement:` `walsh_orthonormal_iff_integral_comp_toZModPow_eq`: for any measure `μ` on ℤ_[2], those
  products are orthonormal under `μ` iff `∫ f (toZModPow n x) ∂μ = ∫ f (toZModPow n x) ∂haarZp` for
  every `f : ZMod (2 ^ n) → ℝ`, both directions; `walshCellBasis_repr_eq_integral_iff_integral_comp_toZModPow_eq`
  is the same agreement as the condition for the formula.

## Directions

- `walsh_orthogonal_iff` needs `S ≠ T`; at `S = T` the inner product is 1 at every `p`.
  `integral_walsh_mul_fair` uses only the backward direction of `walsh_orthogonal_iff`;
  `padic_walsh_orthonormal` is that composed
  with `map_padicTape_haarZp` (`ZeroParadox/Information/PoleWithinEnsemble.lean` § XI), one way.
- `Statement:` `walsh_linearIndependent`: the products are linearly independent as functions on the
  tape (no measure in the statement); it is proved through `integral_walsh_mul_fair`.
  `det_gram4_ne_zero_iff`, for the four products on stages `{0, 1}` only: the Gram matrix under
  `trials p hp` is nonsingular iff `0 < p < 1`. `walsh_orthogonal_iff`: orthogonality of two DISTINCT
  products holds iff `p = 1/2` (the diagonal is 1 at every `p`, `integral_walsh_mul`);
  `integral_biasedWalsh_mul`: the biased products are orthonormal for any `0 < p < 1`.
- `Statement:` for `i ≠ j`, `integral_biasedWalsh_mul` at `{i}`, `{j}` gives
  `covariance (sgnCoord i) (sgnCoord j) = 0` for `0 < p < 1` (§ F `example`), a consistency link that
  adds no strength: for `i ≠ j` the covariance is 0 at every `p ≤ 1` (`sgnCoord_covariance_eq_zero`,
  `FairCoinLadder.lean` § E). One way: at `p = 0`, `i ≠ j`, the covariance is 0 too while
  `bSig 0 = 0` (§ F control), so zero covariance does not give back the biased family.
- `Statement:` § F. `walshCell_linearIndependent` is proved through `padic_walsh_orthonormal`
  (orthonormal gives independent, one way); `walshCell_span` is that independence and the count
  `2 ^ n = finrank`. `exists_walsh_expansion` is stated for the functions of `x` that factor through
  `toZModPow n`.
- `Statement:` § G. For every measure `μ` on ℤ_[2], the formula and orthonormality of the products
  over `Cells n` under `μ` are equivalent (`walshCellBasis_repr_eq_integral_iff_orthonormal`).
  Orthonormality to the formula: `walshCellBasis_repr_eq_integral_of_orthonormal`, its finiteness
  supplied by `isProbabilityMeasure_of_walsh_orthonormal` (the `S = T = ∅` case gives total mass 1).
  Formula to orthonormality: `walsh_orthonormal_of_repr_eq_integral`, the formula at
  `f = walshCellBasis n S`. `haarZp` is one instance: `walshCellBasis_repr_eq_integral` through
  `padic_walsh_orthonormal`, and the § G `example` giving
  `∫ walsh S * walsh T ∂haarZp = (Finsupp.single S 1) T` is the formula-to-orthonormality direction
  there. `walsh_expansion_unique` is proved through the formula,
  `padic_walsh_orthonormal` and `integrable_walsh_mul`; the coordinates themselves (`walshCellBasis`)
  name no measure.
- `Statement:` § G. For every measure `μ` on ℤ_[2], orthonormality of the products over `Cells n`
  under `μ` and `∫ f (toZModPow n x) ∂μ = ∫ f (toZModPow n x) ∂haarZp` for every
  `f : ZMod (2 ^ n) → ℝ` are equivalent (`walsh_orthonormal_iff_integral_comp_toZModPow_eq`): `μ` and
  `haarZp` integrate every function of the depth-`n` residue alike. Orthonormality to agreement: the
  formula at `T = ∅` under `μ` and under `haarZp` gives the same coordinate. Agreement to
  orthonormality: `f = walshCell n S * walshCell n T` with `walshCell_toZModPow`, then
  `padic_walsh_orthonormal`. Chained with the formula's iff, the formula holds for `μ` at depth `n`
  iff that agreement holds at depth `n`
  (`walshCellBasis_repr_eq_integral_iff_integral_comp_toZModPow_eq`). Each statement is at one depth
  `n`; that agreement at every `n` forces `μ = haarZp` is not stated here. `(dirac 0 + dirac 1) / 2`
  is an instance at depth 1 and a non-instance at depth 2: its residues mod 2 are 0 and 1 with mass
  `1/2` each, as under `haarZp`, and mod 4 it charges only 0 and 1 (the § G controls).
- `Reading:` INVARIANT and CARRIER. The measure-free independence above is read as INVARIANT; the
  Gram statement (the controls at `p = 0` and `p = 1`) and the orthogonality statements (the controls
  at `p = 1/4` and `twoAtoms`), which name a measure, are read as CARRIER. Of the statements that
  quantify over the measure, those holding for every measure in their range are read as INVARIANT:
  `integral_walsh_mul_self` (every probability measure on the tape),
  `walshCellBasis_repr_eq_integral_iff_orthonormal` and
  `walsh_orthonormal_iff_integral_comp_toZModPow_eq` (each statement an equivalence holding for every
  measure on ℤ_[2]; each side alone is a condition on that measure). Those whose truth needs a specific measure are read as CARRIER:
  `walsh_pairwise_orthogonal_iff` (its left side holds under `trials p hp` at `p = 1/2` only), and
  in the marginal characterization the agreement side, which names `haarZp`.
- `walsh_xor` versus 2-adic addition: the tape's group is `xor`, digitwise with no carry, and ℤ_[2]'s
  is `+`, with carry; `padicTape` carries the measure (`PoleWithinEnsemble.lean` § XI) and does not carry the group law at
  digit 1 (the § B CONTROL).

## Controls

- `p = 0` and `p = 1`: the Gram determinant is 0. `p = 1/4`: `∫ walsh {0} * walsh {0, 1} = 1/2`.
- The product of `sgnCoord` (`+1` on `true`) over `{0}` fails the `xor` law at the all-`false` tape;
  `walsh S` is `(-1) ^ |S|` times that product (the § A `example`), so the sign is load-bearing.
- `twoAtoms` (half the mass on each constant tape): `walsh {0}` and `walsh {1}` have mean 0 and
  `∫ walsh {0} * walsh {1} = 1`, so zero means do not give orthogonality without independence.
- § F. `S = {n}` is not below `n`: `0` and `2 ^ n` share their residue mod `2 ^ n` and
  `walsh {n} ∘ padicTape` separates them, so `S ⊆ range n` is load-bearing in the cell lemma. Three
  functions never span the 4-dimensional `ZMod (2 ^ 2) → ℝ`. Under `dirac 0` on ℤ_[2],
  `∫ walsh {0} * walsh {1} = 1`, so the orthonormality behind `walshCell_linearIndependent` does not
  hold under every probability measure; `dirac 0` is one that fails it, and § G names, depth by
  depth, the measures under which it holds. `bSig 0 = 0` while the covariance of
  `sgnCoord 0` and `sgnCoord 1` under `trials 0` is 0.
- § G. Under `dirac 0` on ℤ_[2], at `n = 1`, some coordinate differs from the integral (the
  `example`'s type is existential; a witness, in the proof, is `f = walshCellBasis 1 {0}`, `T = ∅`).
  At the same `n = 1`, `dirac 0` fails the orthonormality hypothesis of
  `walshCellBasis_repr_eq_integral_of_orthonormal` (a second `example`; its proof uses `S = {0}`, `T = ∅`).
  `(dirac 0 + dirac 1) / 2` on ℤ_[2]: the products over `Cells 1` are orthonormal under it, and it is
  not `haarZp` (an `example`; its proof uses `padic_walsh_orthonormal` at `{1}`, `∅`, which this
  measure fails). `Statement:` the formula at `n = 1` holds for it (an `example`, through
  `walshCellBasis_repr_eq_integral_iff_orthonormal`), and the formula at `n = 2` fails for it (an
  `example`; its proof uses orthonormality at `{1}`, `∅`, where this measure gives 1).
- First unjustified step: none inside the Lean; the `Reading:` above is interpretation.

## Prior art

- Corpus. `ZeroParadox/Information/FairCoinLadder.lean` § E: the single coordinates `sgnCoord` and
  `padic_sgnDigit_orthonormal` (the `|S| = 1` case up to sign). `map_padicTape_haarZp`
  (`PoleWithinEnsemble.lean` § XI). `iIndepFun.integral_fun_prod_comp` (Mathlib) carries the product
  integral in `integral_prod_coord`.
- Literature, 2026-12-02. Nourdin, Peccati and Reinert, arXiv:0810.2890, Remark 2.8 (statement text,
  theoremsearch): for the fair Rademacher sequence, `{1}` with the finite products `X_{i_1} ⋯ X_{i_n}`
  over distinct indices `i_1 < ⋯ < i_n` is an orthonormal basis of `L²(σ{X})`; `{-1, +1}^ℕ` under
  coordinatewise multiplication is the Cantor group, whose normalized Haar measure is the law of `X`,
  and its dual is exactly those products.
  Goda, Suzuki and Yoshiki, arXiv:1312.5850, Proposition 4 (items 1 and 3: PDF read, page image filed
  2026-12-02; item 5: statement text, theoremsearch): for `x, y ∈ [0, 1]` with `x ⊕ y` not a `b`-adic
  rational, `wal_k(x) wal_l(x) = wal_{k ⊕ l}(x)`, the index side and the analogue of `walsh_mul_walsh`,
  and `wal_k(x) wal_k(y) = wal_k(x ⊕ y)`, the argument side and the analogue of `walsh_xor` (item 1);
  on `[0, 1]^s` the Walsh functions are orthonormal under Lebesgue measure (item 3) and form a complete
  orthonormal system in `L₂([0, 1]^s)` (item 5). Both are the fair case; neither
  states the `(1 - 2p) ^ |S ∆ T|` inner product. Completeness in `L²` is not stated here.
- p-biased analysis: `Polarnova/FABL@164f830`, `FABL/Chapter08/BiasedAnalysis.lean`, source read at
  the commit, not elaborated (PARTLY VERIFIED), on the finite cube `Fin n`. Its
  `productMean_biasedSignPMF_monomial` is `integral_walsh` on a finite cube. `biasedMonomial_apply` is
  the product of standardized signs on `S`. The docstrings of `biasedMonomial`, `biasedFourierCoeff`
  and `biased_fourier_expansion` cite O'Donnell, *Analysis of Boolean Functions*, Definition 8.40 (the
  `p`-biased product Fourier basis), and FABL's blueprint, `blueprint-verso/FABLBlueprint/Chapter08/Section04.lean`
  read at the same commit, lists those three, `biasedMonomial_apply` and
  `biasedSiteFourierFunction_orthonormal` under Definition 8.40 (cited through FABL, the book not
  read); `biasedSiteFourierFunction_orthonormal` is the one-site orthonormality for `0 < p < 1`.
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
  integers). Up to sign convention and on the same tape: `freshCharacter_mul` is `walsh_mul_walsh`, for every
  finite `S` and `T`; `integral_freshCharacter_of_nonempty` is the fair case `p = 1/2` of
  `integral_walsh` for every nonempty finite `S`; only `integral_f_mul_f`, the fair case of
  `integral_walsh_mul_fair`, is restricted to those index sets. Adjacent: `michael-haufschild-gib/hgt@54e02c6`,
  `formal/GaloisForLFunctions/HTGeometry/BooleanPrimeDiagonalWeakConvergence.lean`:
  `infiniteBooleanReplicaWalsh` (finite-support Walsh characters on `I → ZMod 2 × ZMod 2`, any `I`),
  `infiniteBooleanReplicaWalsh_add`, and `integral_infiniteBooleanReplicaWalsh_infinitePi` (over
  `Measure.infinitePi μ` on `Nat.Primes → ZMod 2 × ZMod 2`, for any one-site probability laws `μ`,
  the integral of a Walsh character is the product of the one-site integrals).
- Mathlib, pinned, checked at the pin in their files 2026-12-02 (outside WalshCoin's import closure):
  `AddChar.linearIndependent` (`Mathlib/Analysis/Fourier/FiniteAbelian/Orthogonality.lean`) and
  `AddChar.complexBasis` (`PontryaginDuality.lean`), both for a `Finite` group. The finiteness-free
  route is `linearIndependent_monoidHom` (`Mathlib/LinearAlgebra/LinearIndependent/Basic.lean`, whose
  docstring says "Dedekind's linear independence of characters"); it applies after repackaging the
  tape as the group `ℕ → ZMod 2`, the `walsh S` as monoid homomorphisms on
  `Multiplicative (ℕ → ZMod 2)`. `walsh_linearIndependent` is proved through orthonormality under
  `fairTape`.
- GitHub code search, 2026-12-02: Lean "walsh biased bernoulli" (43, `incomplete_results: false`),
  snippets read only: `Jiyuan-Tan/CausalSmith` `BernoulliMoments.lean` (centred monomials
  `∏ (1{z j} − p j)`, the biased-cube basis), `paulklemstine/Lean` `BernoulliInfluenceSqrt.lean`,
  `michael-haufschild-gib/hgt` `BiasedWalshInteractionMechanics.lean`, each over a `Fintype` index.
  Isabelle `extension:thy` "walsh" (3, false): `amarshat/pqc-assay` `RM_Chi.thy`, finite sums of Walsh
  characters on `n`-bit indices; "walsh orthonormal" (0, false). Coq `extension:v` "walsh" (277, false;
  first page: Walsh–Hadamard matrices over ℚ in `Horsocrates/theory-of-systems-coq`, and non-Coq `.v`
  files) and "walsh bernoulli" (0, false). Agda `extension:agda` "walsh" (57, false; first page
  unrelated). Lean `extension:lean` "walsh infinitePi" (8, false: plby `BonamiModel.lean` and
  `CaichHypercontractive.lean`, not read; hgt `BooleanPrimeDiagonalWeakConvergence.lean`;
  `TauCetiRoadmap` `Suggested.lean`; `chenle02/walsh-integral-lean` `WhiteNoise.lean` three times, a
  Walsh stochastic integral, unrelated; `njimaMath` `InequalitiesProofs.lean`, finite Walsh
  characters), "walsh bernoulli infinitePi" (2, false; neither a Walsh-product integral) and "walsh
  haar padic" (13, false; first page: import lines, module headers and one finite-level Haar docstring
  in `moreisee/collatz-conjecture-lean`, none a Walsh-product statement). Not located as of
  2026-12-02, searched as follows: a
  formal statement of the inner product `(1 - 2p) ^ |S ∆ T|` of Walsh products under an infinite
  `p`-biased product measure, of a `p`-biased orthonormal family on the infinite tape, or of
  Walsh-product orthonormality on ℤ_[2] under Haar measure; searched by the code searches above and
  the Lean files read at the commits above. Each null is evidence about those queries.
- § F, the depth-`n` basis. Literature, statement text (theoremsearch), 2026-12-02: "the Walsh
  system", the products of Rademacher functions over the binary digits of the index (Osipov,
  arXiv:1412.2266, Definition 1), and, for `f ∈ L¹`, `𝔼_k f = Σ_{n=0}^{2^k − 1} (f, w_n) w_n`
  (Fact 3), the depth-`k` expansion in conditional-expectation form (`𝔼_k` is the paper's notation,
  defined outside the retrieved statement); the Walsh basis is an orthonormal basis of `L²[0, 1]`
  (Dutkay, Picioroaga and Song, arXiv:1212.4134, Proposition 3.10). The closest literature statement
  located: `W_0, W_1, …, W_{2^m − 1}` span the real functions on `[0, 1]` constant on dyadic
  intervals of length `2^{−m}` (Demeter, arXiv:2002.09529, Lemma 4.2); adjacent, the functions
  constant on dyadic intervals of a fixed length, with a periodicity, are the span of rescaled Walsh
  functions (Corollary 4.5).
- Lean on a finite cube, source read at the commit, not elaborated (PARTLY VERIFIED).
  `leanprover-community/physlib@fe7a41c`, `PhyslibAlpha/Mathematics/SpecialFunctions/Walsh.lean`:
  `walshBasis n`, an `OrthonormalBasis` of `EuclideanSpace ℂ (Fin n → Fin 2)` from the rescaled Walsh
  vectors. `SamuelSchlesinger/complexitylib-v1@1d31cd7`,
  `Complexitylib/BooleanAnalysis/PolynomialThreshold/Internal/Walsh.lean`: `walshChar_mul` (the
  `S ∆ T` law), `walshBasis n : Basis (Finset (Fin n)) ℂ (Cube n → ℂ)` and `fourierSpace_eq_top`;
  its header says the file is adapted from `openai/math@adc7f12`,
  `lean/OAI/Combinatorics/GotsmanLinial/Walsh.lean`, read at that commit, where the same three
  declarations appear. `cmbant/reasoner@d70c685`, `FormalResearch/Blaschke/WalshBasis.lean`:
  `walshBasis n : Module.Basis (Finset (Fin n)) ℚ (Finset (Fin n) → ℚ)` from
  `walshVector_linearIndependent` (`walshVector` is defined in `WalshWronskianLinearMap.lean`, not
  read). `roos-j/lean-booleanfun@3a75a65`, `BooleanFun/Basic.lean`: `walsh_orthonormal_basis`, an
  `OrthonormalBasis (Finset (Fin n)) ℝ (BooleanFunc n)`, `BooleanFunc n = (Fin n → Fin 2) → ℝ` under
  the uniform average, from `walsh_orthonormal`. Each builds its basis as `walshCellBasis` does:
  independence from orthogonality, then the count against the dimension.
- Closest located, source read at the commit, not elaborated (PARTLY VERIFIED):
  `moreisee/collatz-conjecture-lean@2f505ef`, `Collatz/CollatzKoopmanAndWalshSpectrum.lean`,
  `walshCollatz_expansion`: for `f : ℕ → ℚ` read at `x : Fin (2 ^ m)`, `f x` is the combination of
  the `walshCollatz S x`, `S ⊆ range m`, with its coefficients `walshCoeff m f S`; the characters read
  the Collatz parity bits of `x`, not its binary digits, and `walshCollatz_orthonormal` is their
  orthonormality under `inner2Avg m`. `m-hahn/hidden-reasoning-must-leak@bb3a805`,
  `lean/ElementaryMultiplication.lean`: `ElementaryMultiplication.walsh R x`, for `R : Finset (Fin N)`
  and `x : ZMod (2 ^ N)`, the ℂ-valued product over `R` of `-1` where `Nat.testBit x.val i` holds and
  `1` elsewhere, by the definitions the same object as `walshCell` up to the value field and the index
  type; the file states `normSq_walsh` and no independence, span or basis statement. Not located as of
  2026-12-02, searched as follows: a formal
  statement of the depth-`n` Walsh basis on ℤ_[2] through the digit map, or on the infinite tape;
  searched by GitHub code search Lean "Walsh OrthonormalBasis" (10, `incomplete_results: false`),
  "walsh PadicInt" (2, false: two `moreisee` files, snippets), `repo:moreisee/collatz-conjecture-lean`
  "walsh basis" (4, false), Lean `walsh "ZMod (2 ^"` (6, false, snippets: none on ℤ_[2] or the tape)
  and `walsh testBit` (60, false; first page of 30 read as snippets: sign characters on `Fin (2 ^ n)`
  or ℕ through `testBit`, none on ℤ_[2] or the tape), theoremsearch (one informal phrasing; one `formal`: Mathlib's
  `Pi.orthonormalBasis.toBasis`, `coe_fourierBasis`, `Fin.ofBits`, no Walsh statement), and the Lean
  files read at the commits above. Each null is evidence about those queries.
- § F, the residue lemmas. Mathlib, pinned: `PadicInt.toZModPow` is defined with docstring "A ring hom
  from `ℤ_[p]` to `ZMod (p^n)`, with underlying function `PadicInt.appr n`"
  (`Mathlib/NumberTheory/Padics/RingHoms.lean`); `PadicInt.ker_toZModPow` (the kernel of
  `toZModPow n` is the span of `p ^ n`) and `PadicInt.cast_toZModPow` (used in
  `appr_eq_of_toZModPow_eq`) are adjacent. Formal statements, source read at the commit, not
  elaborated (PARTLY VERIFIED): `moreisee/collatz-conjecture-lean@2f505ef`,
  `Collatz/PadicMatthewsWattsErgodicity.lean`, under `[Fact (Nat.Prime p)]`: `toZModPow_appr_p`
  (`toZModPow k x = (x.appr k : ZMod (p ^ k))`) and `appr_eq_iff_toZModPow_p`
  (`x.appr k = y.appr k ↔ toZModPow k x = toZModPow k y`); `facebookresearch/atlas-lean@cffaa0e`,
  `MathlibExt/NumberTheory/Padics/TateModule.lean`: `TateModule.toZModPow_eq_appr`
  (`toZModPow n a = (a.appr n : ZMod (p ^ n))`, proved by `rfl`, `[Fact p.Prime]`), in a file whose
  header says portions are adapted from files of `anthropics/fermats-last-theorem` compared at commit
  `6e837e7`; `anthropics/fermats-last-theorem@6e837e75`, `Definitions/Def_EllipticCurve_TateModule.lean`,
  source read at the commit, not elaborated (PARTLY VERIFIED): `TateModule.toZModPow_eq_appr`, the
  same statement, `rfl`, under `variable [Fact p.Prime]`. `toZModPow_eq_iff_appr_eq` is
  `appr_eq_iff_toZModPow_p` with the sides swapped, and `appr_eq_of_toZModPow_eq` adds the step from
  depth `n` to `k ≤ n`. Code search 2026-12-02: `"theorem toZModPow_eq_appr" extension:lean` (11,
  `incomplete_results: false`: the same `rfl` statement in `anthropics/fermats-last-theorem` (also a
  primed variant `toZModPow_eq_appr'` in a second file there), `facebookresearch/atlas-lean`,
  `math-proof/lemma` (two files), `LeanPool/lean-pool`, `loefflerd/KN-scratch`, `htzh/flt_for_human`,
  `WeThinkIn/arithmetic-theta-lean4-palomar` (two files) and `smccolm/Lean`, snippets); the same
  phrase with `language:Lean` in place of `extension:lean` returned 5 (false), a subset of those;
  `toZModPow appr walsh` (2, false: two
  `moreisee` files, snippets, neither a Walsh statement) and `appr_eq_iff_toZModPow_p
  repo:moreisee/collatz-conjecture-lean` (2, false).
- § G, the cell converse and the coefficient formula. Literature: Osipov, arXiv:1412.2266, Fact 3
  (page image filed, read): for `f ∈ L¹[0, 1]`, `𝔼_k f = Σ_{n=0}^{2^k − 1} (f, w_n) w_n`, `𝔼_k` the
  conditional expectation on the dyadic intervals of length `2^{−k}`; for `f` constant on those
  intervals this is the expansion with coefficients `(f, w_n)` under Lebesgue measure, the `[0, 1]`
  form of `walsh_expansion_repr` with `walshCellBasis_repr_eq_integral`. Demeter, arXiv:2002.09529,
  Lemma 4.2 (page image filed, read): its proof places `W_0, …, W_{2^m − 1}` in the functions constant
  on dyadic intervals of length `2^{−m}`, adjacent to the backward direction of
  `walsh_padicTape_cell_iff`. The forward direction (a product with a digit `≥ n` is not constant on
  the depth-`n` cells) has a one-line `[0, 1]` analogue from either source plus orthogonality of the
  Walsh system, by our derivation, stated in neither: for `m ≥ 2^k`, Fact 3 gives
  `𝔼_k w_m = Σ_{n<2^k} (w_m, w_n) w_n = 0` almost everywhere, while `w_m` is `±1` off the dyadic
  points (Osipov's Rademacher functions are `r_k(x) = sign sin 2^k πx`, 0 at those points; the filed
  PDF, page 2; no page image filed), so `w_m` is not almost everywhere constant on any dyadic interval of length
  `2^{−k}`, in particular not constant on its interior. On Demeter's route, without identifying his
  `W_n` (defined by a recursive formula not on the filed page) with Osipov's `w_n`: the first `2^k`
  functions `W_0, …, W_{2^k − 1}` span the functions constant on those intervals (Lemma 4.2) and are
  orthogonal to any later `W_m` (the page asserts orthogonality of `W_0, …, W_{2^j − 1}` only, at its
  depth `j`; applied at a `j` with `2^j > m` it covers `W_m`), so a
  later `W_m` constant on them would be orthogonal to itself, so 0 in `L²`, against the linear
  independence of `W_0, …, W_{2^j − 1}`, a family containing `W_m`, that the same proof asserts at
  that depth `j`. Not located as of 2026-12-02, searched
  as follows: a statement of the forward direction on ℤ_[2] or on the tape; theoremsearch, three
  phrasings (the iff; the coefficients vanishing; the polarity form, "takes both values"); GitHub code
  search, `extension:lean`, three queries varied by axis: `walsh constant cylinder iff
  -repo:timbrigham/ZeroParadox` (34, `incomplete_results: false`; first page, snippets: finite Walsh
  inversion of cylinder indicators in `openai/math`, prime-Walsh Stone reconstruction in
  `michael-haufschild-gib/hgt`, none a forward direction), the polarity form `walsh dyadic "not
  constant"` (0, false) and the digit-map form `walsh appr PadicInt -repo:timbrigham/ZeroParadox` (2,
  false; two `moreisee/collatz-conjecture-lean` files, snippets, neither a Walsh statement). Mathlib, pinned, outside WalshCoin's import closure: `fourierBasis_repr`
  (`Mathlib/Analysis/Fourier/AddCircle.lean`), the circle analogue: the `i`-th coordinate in
  `fourierBasis` is `fourierCoeff f i`, the `haarAddCircle` integral against `fourier (-i)`. Corpus:
  `integral_comp_toZModPow` (`ZeroParadox/Valuation/PadicKozyrev.lean`, ℂ-valued, every prime): the
  `haarZp` integral of a function of `toZModPow n x` is `(p ^ n)⁻¹` times its sum over
  `ZMod (p ^ n)`; with `walshCell_toZModPow` the coefficient's integrand is a function of the
  residue, so after the cast to ℂ that lemma applies to it. The resulting uniform-average form of the
  coefficient is not stated here as a declaration.
- § F residue lemmas and § G, the null. Not located as of 2026-12-02, searched as follows: a Mathlib
  statement of `walsh_padicTape_cell_iff`, `appr_two_pow`, `padicTape_two_pow`,
  `walshCellBasis_repr_eq_integral`, `walsh_expansion_unique`, `appr_eq_of_toZModPow_eq` or
  `toZModPow_eq_iff_appr_eq` (at every prime), or `(toZModPow n x).val = x.appr n`. `exact?` on all
  eight goals in a scratch file importing the WalshCoin build of commit `eedcf498` (§ F with the
  residue lemmas at `p = 2` only, no § G): eight "could not close the goal"; re-run 2026-12-02 with
  `import Mathlib` alone on the four goals stated in Mathlib's vocabulary (`appr_two_pow`, the two residue lemmas, the `val`
  form): four "could not close the goal". LeanExplore, one phrasing per target ("Walsh coefficient
  equals integral against Haar measure": `Measure.addHaarScalarFactor`, `integral_comp_smul` and
  test-function integrals, no Walsh statement; "PadicInt appr toZModPow equal residues any prime":
  `PadicInt.appr_mono`, `appr_spec`, `toZModPow`, `appr`; "function constant on cosets of p^n Z_p
  factors through ZMod (p^n)": `Function.FactorsThrough`, `PadicInt.toZModPow`, no factoring
  statement), plus one by name (`PadicInt.ker_toZModPow`, `appr_spec`). The residue lemmas are stated
  outside Mathlib (the formal statements above); ours restate them. Each null is evidence about those
  queries.
- § A family form and diagonal, § G equivalence. Mathlib, pinned: `OrthonormalBasis.repr_apply_apply`
  (`Mathlib/Analysis/InnerProductSpace/PiL2.lean`): in an orthonormal basis the `i`-th coordinate of
  `v` is `⟪b i, v⟫`, the abstract form of orthonormality-to-formula. Literature, statement text
  (theoremsearch): for an orthonormal basis `𝒢` of `L²(μ)` the coefficient of `f` at `g` is
  `⟨f, g⟩_μ` (Hsu, Sanford, Servedio and Vlatakis-Gkaragkounis, arXiv:2102.02336, a Fact), the same
  direction. Adjacent, snippet read only: `Polarnova/FABL`,
  `FABL/Chapter01/ProbabilityDensitiesAndConvolution.lean`, `binaryWalshBasis_repr_eq_binaryFourierCoeff`,
  docstring "Coordinates in the Mathlib-backed binary Walsh basis are the uniform Fourier
  coefficients", on a finite cube under the uniform average. The converse direction, for a general
  family in a Hilbert space, is frame theory; statement text only (theoremsearch, 2026-12-02, the
  pages not opened): for a Parseval frame of a separable Hilbert space, being a Riesz basis, being an
  orthonormal basis and every vector having norm 1 are equivalent (Khachiaa, arXiv:2409.03423,
  Lemma 7, citing that paper's reference [1]); a Parseval frame is an orthonormal basis iff every
  vector has norm 1, the proof applying the Parseval identity at `h = φ_j` (Jorgensen and Tian,
  arXiv:1712.07267, Lemma 3.16). Where the `μ`-pairing is an inner product on the functions of the
  residue, the formula for every `f` is the reconstruction `f = Σ_T ⟨f, b_T⟩_μ b_T`, so the products
  are a Parseval frame there, and a basis of a finite-dimensional space is a Riesz basis:
  `walsh_orthonormal_of_repr_eq_integral` is then an instance of that abstract fact, its proof the
  formula at `f = walshCellBasis n S`. What the Lean statement adds: it is for every measure `μ` on
  ℤ_[2], with no hypothesis that the `μ`-pairing is an inner product (it can be degenerate, and for a
  measure that is not finite the Bochner integral's value 0 on non-integrable functions enters) and no
  finiteness hypothesis, and the orthonormality-to-formula direction derives that `μ` is a
  probability measure (`isProbabilityMeasure_of_walsh_orthonormal`) rather than assuming it. Not
  located as of 2026-12-02, searched as follows: the converse (coordinates equal to `μ`-integrals for
  every `f` force orthonormality) or the equivalence, for Walsh products on ℤ_[2] or on the tape
  under an arbitrary measure; the family form of `walsh_orthogonal_iff`; the diagonal for every
  probability measure. `exact?` in a scratch file importing the WalshCoin build of commit
  `fcace1d4`, on the five goals of `walsh_pairwise_orthogonal_iff`,
  `integral_walsh_mul_self`, `isProbabilityMeasure_of_walsh_orthonormal`,
  `walsh_orthonormal_of_repr_eq_integral` and `walshCellBasis_repr_eq_integral_iff_orthonormal`: five
  "could not close the goal"; with `import Mathlib` alone on four goals in Mathlib's vocabulary (a
  measure with `∫ 1 = 1` is a probability measure; for a `Module.Basis` of a real inner product space,
  coordinates equal to inner products iff `Orthonormal`, and the converse half alone; a real function
  of absolute value 1 has `∫ f * f = 1` under a probability measure): four "could not close the
  goal". GitHub code search, the Lean counts with the qualifier `language:Lean` and, re-run
  2026-12-02, with `extension:lean -repo:timbrigham/ZeroParadox`: `walsh orthonormal repr integral`
  (15 and 24, `incomplete_results: false`; first page: `chenle02/walsh-integral-lean` Gaussian white
  noise, `Jiyuan-Tan/CausalSmith` `WalshExpansion.lean`, a finite-cube Walsh expansion, FABL above),
  `walsh IsProbabilityMeasure orthonormal` (12 and 20, false; CausalSmith
  `blockMean_columnWalsh_orthonormal` over `Fin m`, none a converse), `orthonormal_of_repr` (0 and 0,
  false); Isabelle `extension:thy` "walsh orthonormal" (0, false), Coq `extension:v` "walsh
  orthonormal" (2, false; `Horsocrates/theory-of-systems-coq@8551381`, both files read at that
  commit: `src/process/ProcessFourierON.v`, a finite Walsh–Hadamard Plancherel over ℚ,
  `parseval_walsh`, `‖Hf‖² = N‖f‖²` for `N = 2 ^ k`; `src/stdlib/ReductionAtlasParity.v`, the parity
  character `χ(p) = (−1) ^ p` with the one-bit Hadamard Gram identity `H₁ᵀH₁ = 2I`,
  `w1_orthogonality`), Agda `extension:agda` "walsh orthonormal" (0, false). theoremsearch, the
  frame-theory statements above retrieved by `paper_filter` (2409.03423 and 1712.07267).
  theoremsearch, three phrasings (coefficients equal integrals iff orthonormal; Walsh orthonormality
  forcing Haar measure on level-`n` cylinders; one `formal`, "basis representation equals inner
  product with basis vector iff orthonormal": `OrthonormalBasis.repr_apply_apply` and neighbours, no
  converse). LeanExplore ("coordinates of a basis equal inner products with basis vectors if and only
  if the basis is orthonormal": `OrthonormalBasis.repr_apply_apply`, `OrthonormalBasis.inner_eq_ite`,
  no converse; "integral of constant one equals one implies probability measure": `integral_one`,
  `lintegral_one` and neighbours, no such implication). Each null is evidence about those queries.
- § G, the marginal characterization (`walsh_orthonormal_iff_integral_comp_toZModPow_eq`). Corpus:
  `integral_comp_toZModPow` (`ZeroParadox/Valuation/PadicKozyrev.lean`, ℂ-valued), the `haarZp`
  side: the integral of a function of the residue is the uniform average over `ZMod (p ^ n)`. Lean,
  both files read in full at the commit (2026-12-02), not elaborated (PARTLY VERIFIED):
  `x1xhlol/collatz-two-coordinate-obstruction@a7275d5`, `formal-sharp-haar/source/PadicHaarCylinder.lean`,
  `padicThreeHaar_projection_eq_uniform`: the push-forward of `padicThreeHaar` (defined in that file as
  `Measure.addHaarMeasure ⊤`) under `toZModPow k` is the uniform measure on `ZMod (3 ^ k)`, the Haar side at `p = 3`;
  in `formal-sharp-haar/source/SyracuseCylinderTransitions.lean` there, `padic_projection_map_eq`
  gives equal push-forwards under `toZModPow k` from equal masses on every residue class mod `3 ^ k`.
  Neither names an orthonormal family. The abstract fact is Fourier analysis on a compact abelian
  group; statement text only (theoremsearch, 2026-12-02, the pages not opened): Borel probability
  regular measures on a locally compact abelian group with equal Fourier transforms are equal
  (Wojcik, arXiv:1307.5597, Theorem 4). Read from the filed page, not statement text: the
  Weyl-criterion form, a measurable function from a locally compact amenable group to a compact
  metrizable abelian group is equidistributed iff every non-trivial character of the target group
  has mean zero along it (Meyerovitch, arXiv:2210.01429, Lemma 3.4 (Weyl's equidistribution criterion), p. 5). Finite-cube neighbours, statement text only: on `{0,1}^k`, a
  nonnegative `f` (and not identically 0) whose Fourier coefficients of order 1 to `r` vanish gives a measure whose moments of
  the coordinates up to order `r` equal the uniform measure's (Kolountzakis, Markakis and Mehta,
  arXiv:math/0504246, Theorem 3.9); Vazirani's XOR lemma, the distance of a distribution on the cube
  from uniform bounded by its biases at the nonempty sets, source read at the commit, not elaborated
  (`cslib-community/cslib-frontier@7f249175`, `CslibFrontier/Probability/SmallBias.lean`,
  `Cslib.BitString.four_mul_dist_uniform_sq_le_sum_bias_sq`). The link, ours, stated in neither: the products `walsh U`,
  `U ⊆ range n`, read through the binary digits of the residue, are the characters of `(ℤ/2)^n`
  under digitwise `xor`, not of the additive group `ZMod (2 ^ n)` (digit 1 is not multiplicative
  under `+`, the § B control); by `walsh_mul_walsh`, orthonormality under `μ` says
  `∫ walsh U (padicTape x) ∂μ` is 1 at `U = ∅` and 0 at every other `U ⊆ range n`; the digit
  bijection `ZMod (2 ^ n) ≃ (ℤ/2)^n`, a bijection of sets, carries the uniform measure to the uniform
  measure; so orthonormality says the push-forward of `μ` to the residues has the uniform measure's
  Fourier transform on `(ℤ/2)^n`, and uniqueness gives the agreement side.
  `walsh_orthonormal_iff_integral_comp_toZModPow_eq` is then an instance at one depth `n`, for every
  measure `μ` (no probability hypothesis; each side forces total mass 1 at `f = 1`). Not located as
  of 2026-12-02, searched as follows: that equivalence for Walsh products under an arbitrary measure,
  on ℤ_[2], the tape or `[0, 1]`. `exact?` in a scratch file importing the WalshCoin build of
  commit `c67f69ff`, on the iff and on "equal integrals of every residue function give equal
  push-forwards to `ZMod (2 ^ n)`": two "could not close the goal". theoremsearch, three phrasings
  varied by axis (vocabulary: characters of a finite abelian group orthonormal in `L²(μ)` iff `μ` is
  the uniform measure, hits: orthogonality under Haar measure only; polarity: a probability measure
  on the p-adic integers uniform on every `ℤ/p^nℤ` is Haar measure, hits: Haar measure's uniqueness
  under translation, measures uniform on residue classes of a scheme; the Walsh form: the first `2^n`
  Walsh functions orthonormal under a measure iff it gives mass `2^{−n}` to each dyadic interval,
  hits: orthonormality under Lebesgue measure only) and one `formal` (the push-forward of Haar
  measure on the p-adic integers to `ZMod (p ^ n)` is uniform: `AddEquiv.isAddHaarMeasure_map`,
  `PadicInt.toZModPow`, no such statement). GitHub code search, `extension:lean`: `toZModPow
  Measure.map` (47, `incomplete_results: false`; the `x1xhlol` files above), `haar toZModPow
  integral` (118, false; first page: Haar-side residue integrals on ℤ_[3] and in `openai/math`),
  `orthonormal toZModPow` (9, false; none an orthonormality statement on residues) and `profinite
  haar measure "quotient" uniform` (313, false; first page: uniform residue projections of Haar
  measure on profinite integers, none with a measure other than Haar's). That uniform depth-`n`
  marginals at every `n` determine `haarZp` is not stated here. Each null is evidence about those
  queries.

## Fences

- The tape is `ℕ → Bool` with `S` finite. The finite-depth expansion on ℤ_[2] is stated
  (`exists_walsh_expansion`, § F), with its coordinates as `haarZp` integrals
  (`walshCellBasis_repr_eq_integral`, § G); completeness in `L²` (density of the products as `n → ∞`) and an
  expansion on the tape side are not stated here.
- The 2-adic statements are about `padicTape` and `haarZp`; continuity and the digits above 1 under `+`
  are not stated here. Additive characters of ℤ_p: `ZeroParadox/Valuation/PadicCharacter.lean`.
- Footprints: every declaration is `[propext, Classical.choice, Quot.sound]` except `sets4`,
  `[propext, Quot.sound]`, and `cardTab`, `[propext]`.
