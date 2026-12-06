# The fair coin's ladder: prior art, directions and fences

Ride-along for `ZeroParadox/Information/FairCoinLadder.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the directions of each implication, the prior art and the fences.

## What the file states, as conditionals

The four levels, § A to § D, are conditions on the bias `p ≤ 1` of `trials p hp`, the independent coin on
`ℕ → Bool`. The `±1` coordinates of § E have their own section below.

- § A. If ⊥ of `L` has a first step and `0 < p ≤ 1`, almost every tape gives the snap
  (`snap_ae_of_firstStep`, `ZeroParadox/Information/TwoRequirements.lean`, not restated). The `p = 1`
  CONTROL has binary entropy 0 and meets that hypothesis.
- § B. `ae_ne_every_ref_iff`: (for every reference tape `t`, almost every tape differs from `t`) iff
  `0 < p < 1`, the quantifier over `t` inside the left side; `ae_ne_every_ref_iff_entropy_pos` states the right side as `0 < binEntropy p`. Both
  directions. "Differs from `t`" is "fires read against `t`" (`exists_xorOffset_true_iff`).
- § C. `firstStep_law_ref_free_iff`: (for every `t` and every finite stage, the law of the first-step
  time read against `t` (`det (xorOffset t w)`) equals the law read against ⊥ of `ℕ → Bool` (`det w`))
  iff `p = 1/2`; `firstStep_law_ref_free_iff_maxEnt` states the right side as
  `binEntropy p = log 2`. Both directions.
- § D. `kraft_bound_iff`: (for every prefix-free decoder `D` and every `c`, the coding bound
  `trials p hp (compressibleTapes D c) ≤ 2⁻ᶜ`) iff `p = 1/2`; `kraft_bound_iff_maxEnt` states it with
  `binEntropy p = log 2`. Both directions.

## Directions

- A and B, one way between them: B implies `0 < p`, which is A's coin hypothesis; A's hypothesis does
  not imply B (the `p = 1` CONTROL meets A and fails B).
- B and C, one way: C implies `p = 1/2`, which implies B; B does not imply C (the `p = 1/4` CONTROL).
- C and D: each is equivalent to `p = 1/2`, so they are equivalent to each other within the coin family.
  Neither `firstStep_law_ref_free_iff` nor `kraft_bound_iff` is proved for measures outside the
  family `trials p hp` (the Haar-uniqueness statement below concerns invariance under every
  `xorOffset t`, not these two conditions). The failure of D's bound does extend beyond the family:
  `not_kraft_of_heavy` applies to any measure `μ` on `ℕ → Bool` such that, for some symbol `b` and
  some `q > 1/2`, `μ (constBlock b 0 n) = q ^ n` for every `n`, that is, the run of `n` copies of `b`
  from stage 0 has mass `q ^ n` at every length `n`.
- `snap_ae_and_ref_free` conjoins A and C under `binEntropy p = log 2`; one way, and only the C conjunct
  uses maximality.
- C within the translation results: `firstStep_law_ref_free_iff_forall_measurePreserving` states C iff
  every `xorOffset t` preserves `trials p hp`; that is `xorOffset_measurePreserving_iff`
  (`ZeroParadox/Information/Dial.lean` § X) restricted to the first-step event. Standard term: the fair
  coin `fairTape` is the normalized Haar measure of the Cantor group `ℕ → Bool`, the unique
  translation-invariant probability measure on it (`forall_xorOffset_measurePreserving_iff`, Dial § X).
- D's backward direction is `fairTape_compressibleTapes_le` (`ZeroParadox/Information/MaxEntropy.lean`
  § IV); its forward direction is `not_kraft_of_heavy`: when one symbol has chance `q > 1/2`, the decoder
  with the one-word domain `[false]` sending it to `c + 1` copies of that symbol breaks the bound at a `c`
  with `(1/2)^c < q^(c+1)` (`exists_pow_gap`).

## Prior art

- Corpus (pointed to, not restated). § X of `ZeroParadox/Information/Dial.lean`: `xorOffset`,
  `det_xorOffset_eq_ofNat_iff`, `xorOffset_measurePreserving_fair`, `fair_wait_offset` (the `p = 1/2` half of
  C, on every set of wait values), `xorOffset_measurePreserving_iff`, `forall_xorOffset_measurePreserving_iff`.
  `ZeroParadox/Information/FinSuppHaar.lean`: finitely supported translations, or single-coordinate flips,
  already force `fairTape`. `ZeroParadox/Information/MaxEntropy.lean`: `eq_half_of_maxEntropy` (one way of
  `maxEnt_iff_half`), `maxEntropy_mlRandom_and_snap_ae`, `PrefixFree`, `compressibleTapes`,
  `kraft_measure`, `fairTape_compressibleTapes_le`, `ae_incompressible`. `dial_entropy_pos_iff`,
  `trials_support_null` (Dial § IX).
- Mathlib, pinned. `Real.binEntropy_eq_log_two` (`maxEnt_iff_half` is its `NNReal` form). Haar uniqueness,
  `MeasureTheory.Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure`, used through Dial § X.
  `MeasureTheory.Measure.ae_ne`: under `NullSingletonClass μ`, almost every point differs from `a`;
  located by `exact?` on B's backward shape. B's backward direction is that fact at `trials p hp`, whose
  singletons are null for `0 < p < 1` (`trials_support_null`). Kraft's inequality: `InformationTheory.IsPrefixFree` and
  `InformationTheory.IsPrefixFree.tsum_one_div_card_pow_length_le_one`
  (`Mathlib/InformationTheory/Coding/PrefixFree.lean`, `Mathlib/InformationTheory/Coding/Kraft.lean`,
  citing Cover and Thomas, Chapter 5); Mathlib's `IsPrefixFree` has the same body as the corpus's
  `PrefixFree`, and the corpus's `kraft_measure` is the measure form proved separately. `exact?` did not
  close C's forward direction or `maxEnt_iff_half` at the pinned Mathlib (2026-12-01).
- Other provers. Isabelle/HOL, `HOL/Probability/Product_PMF.thy`, `pmf_of_set_Pow_conv_bernoulli`: a finite
  product of fair Bernoulli coins is the uniform distribution on the powerset (fragment read through GitHub
  code search, not compared); the finite counterpart of the fair coin's uniformity. Lean,
  `DigitalEuan/GLM`, `src/lean/RequestProject/GLM/Rule30/Invariance.lean`: rule 30 preserves the fair-coin
  measure (fragment read, not compared); an invariance of the fair coin under one map, not a
  characterization of the bias.
- Not located as of 2026-12-01, searched as follows: a characterization of the bias of an independent coin by
  the law of the first disagreement with every reference sequence, or by a Kraft-type coding bound over all
  prefix-free decoders. Searched: corpus grep for the probe's declaration names, `xorOffset`, `compressibleTapes`;
  pinned Mathlib grep for `binEntropy`, `Kraft`, `isAddHaarMeasure_eq_of_isProbabilityMeasure`, `Cantor`
  under `MeasureTheory` and `Probability`; `exact?` on three shapes; GitHub code search: Lean
  "bernoulli MeasurePreserving xor", "infinitePi isAddHaarMeasure", "kraft compressible bernoulli"; Agda
  "fair coin" "translation invariant"; Isabelle "bernoulli 1/2 shift invariant uniform cantor" and
  "bernoulli_pmf 1/2 uniform"; Coq "bernoulli xor invariant 1/2". Each null is evidence about those queries.
  The prior-art review of 2026-12-01 then ran the literature ladder (theoremsearch, LeanExplore, Reservoir
  and GitHub code search per assistant) and did not locate either characterization.
- Literature, from that review. D's backward direction shares the counting argument of the textbook
  incompressibility bound, and is a different statement: Shen, Uspensky and Vereshchagin, *Kolmogorov
  Complexity and Algorithmic Randomness* (AMS, 2017), Theorem 5 and the remark after it (fewer than
  `2 ^ n` strings have plain complexity below `n`, so among the strings of length `n` the fraction of
  complexity below `n − c` is below `2⁻ᶜ`), and Ferbus-Zanda and Grigorieff, arXiv 0801.0354,
  Proposition 20 (the proportion of `c`-incompressible strings of length `n` is at least `1 − 2⁻ᶜ`),
  both checked in their PDFs, 2026-12-01. Those count the strings of one length by the plain
  complexity of one optimal machine; D bounds the measure of a union over all prefix lengths, for
  every prefix-free decoder. Stated for every prefix code, as D is: the no-hypercompression
  inequality, Kontoyiannis and Verdú, arXiv 1212.2668, Theorem 5 (for any prefix code `f` and
  `τ ≥ 0`, `P[ℓ(f(X)) < ı_X(X) − τ] ≤ 2^−τ`), and McGoff, arXiv 1006.1325, Lemma 5.1 (the same form
  for a shift-invariant `μ`); statement text only, PDFs not read. Miller and Rute, arXiv 1509.00524,
  Proposition 2.2 (`μ`-randomness iff `KM^μ ≥ −log μ − C` on every prefix, `KM^μ` being complexity
  relative to `μ`; statement text only) frames why a bound against literal length singles out the
  uniform measure.
- kolmogorov-complexity-lean at the pin, already a dependency. `Kolmogorov.measurePreserving_bitComplement_uniform`
  (`KolmogorovMathlib/AlgorithmicRandomness/RandomnessConservation.lean`): bitwise complement preserves
  `uniformMeasure`, C's backward direction at the single translation by the all-`true` tape (source
  read at the pin; its module is not built here, so not elaborated).
  `Kolmogorov.uniformMeasure_setOf_exists_prefix_KA_add_lt_le`
  (`KolmogorovMathlib/MonotoneComplexity/LevinSchnorrMass.lean`, elaborated by `#check`): the uniform
  measure of the sequences with a prefix of length `n` whose a-priori complexity `KA` is below `n − c`
  is at most `2⁻ᶜ`, the closest formal analogue of D's backward direction
  (`fairTape_compressibleTapes_le`), for one universal complexity rather than every prefix-free decoder.

## Fences

- "Maximally complex" is a `Reading:`. What is measured is a symmetry (C) and a coding bound against literal
  length (D), each equivalent to `binEntropy p = log 2`. At § A it is not load-bearing: the `p = 1` coin snaps
  almost surely, with mean `wait + 1` equal to 1, against `p⁻¹` at every `p ≤ 1` (`lintegral_wait_succ`).
- D is the MEASURE-level bound, one level per `c`. The almost-every form, "for each prefix-free `D`, almost
  every tape is `D`-incompressible" (`ae_incompressible`), is proved at `p = 1/2` only; that it fails at a
  biased `0 < p < 1` is not proved here. `D` ranges over every function on words, not an optimal prefix
  machine, so nothing here is a statement about Kolmogorov complexity.
- C is stated at finite stages `n`; the stage ⊤ (never firing) is not in its quantifier.
- The two-pole reading (occurrence's law independent of the reference tape at the maximal-entropy coin,
  completely dependent on it at `p = 1`) is a `Reading:`; its two ends are statements: `firstStep_law_ref_free_iff`
  and the § B `example` giving mass 1 against ⊥ of `ℕ → Bool` and mass 0 against the all-`true` tape at `p = 1`.
  At `p = 0` the firing mass against ⊥ of `ℕ → Bool` is 0 (`dial_fire_jump`), so occurrence itself fails there.
- Nothing here constructs a tape law for ⊥ of `L`; `BotHasFirstStep L` stays a hypothesis.
- `Classical.choice` appears in every declaration's footprint, `[propext, Classical.choice, Quot.sound]`, the
  footprint of `snap_ae_of_firstStep`.

## § E. The `±1` coordinates, and the digit law on ℤ_[2]

`sgnCoord i w` is `1` where stage `i` fires and `-1` elsewhere: the Rademacher-type coordinate of the
tape. § E of `FairCoinLadder.lean` holds the coordinate results; the measure identity they are carried
to ℤ_[2] by is § XI of `ZeroParadox/Information/PoleWithinEnsemble.lean`.

### What is stated, as conditionals

- `Statement:` `integral_sgnCoord_mul`: for `p ≤ 1` and `i ≠ j`, `∫ sgnCoord i * sgnCoord j ∂(trials p hp)
  = (2p - 1)²`. `integral_sgnCoord`: the mean is `2p - 1`. `integral_sgnCoord_sq`: the square integrates
  to 1 at every `p`.
- `Statement:` `sgnCoord_orthogonal_iff`: for `p ≤ 1` and `i ≠ j`, the uncentred inner product is 0 iff
  `p = 1/2`; both directions.
- `Statement:` `sgnCoord_cov_zero` and its Mathlib form `sgnCoord_covariance_eq_zero`: for `p ≤ 1` and
  `i ≠ j`, the covariance (the inner product of the centred coordinates) is 0 at every `p`.
- `Statement:` `padic_sgnDigit_orthonormal`: on ℤ_[2] under `haarZp`, `x ↦ sgnCoord i (padicTape x)` and
  `x ↦ sgnCoord j (padicTape x)` integrate against each other to 1 if `i = j` and 0 otherwise.
- `Statement:` `padicTape_measurePreserving` (`PoleWithinEnsemble.lean` § XI): `padicTape` is measure
  preserving from `haarZp` on ℤ_[2] to `fairTape`; `map_padicTape_haarZp` states it as an equation of
  measures. Its first-firing-time marginal is `haarZp_padicTape_det_eq_trials` (§ X), recovered there as
  an `example`.

### Directions

- `padicTape_measurePreserving` implies `haarZp_padicTape_det_eq_trials` (the § XI `example`).
- `padic_sgnDigit_orthonormal` is `padicTape_measurePreserving` composed with the `p = 1/2` cases of
  `integral_sgnCoord_sq` and `sgnCoord_orthogonal_iff`; it uses only the backward direction of the iff.
- `Statement:` `(2p - 1)²` is the product of the two means (`integral_sgnCoord`), so `sgnCoord_cov_zero`
  says the whole off-diagonal uncentred inner product is the product of the means: the bias moves the
  mean, not the off-diagonal covariance. On the diagonal the variance is `1 - (2p - 1)²` (the `example`
  before `padic_sgnDigit_orthonormal`). At `p = 0` and `p = 1` the off-diagonal uncentred inner product
  is 1 (the CONTROLs).
- `Reading:` CARRIER and INVARIANT, the two charts. Uncentred, orthogonality holds iff `p = 1/2`;
  centred, it holds at every `p`. INVARIANT for the off-diagonal covariance, CARRIER for the uncentred
  product, which needs the fair coin.

### Controls

- `p = 0` and `p = 1`, `i ≠ j`: the inner product is 1, not 0.
- `p = 1/4`, `i ≠ j`: the inner product is `1/4`, and the covariance is 0, so the covariance claim
  does not need the fair coin and the orthogonality claim does.
- `i = j` under `fairTape`: the inner product is 1, so the diagonal is excluded from the iff.
- `dirac 0` on ℤ_[2] (`PoleWithinEnsemble.lean` § XI): a probability measure giving the preimage of the
  length-1 cylinder of `padicTape 0` mass 1, where `fairTape` gives that cylinder `1/2`; so
  `padicTape_measurePreserving` consumes Haar measure, not probability alone.
- First unjustified step: none inside the Lean. It is in the reading below, at "copy".

### Prior art

- Corpus. `PoleWithinEnsemble.lean` § X cites Kabluchko and Marynych, arXiv:2311.05369, eq. (2.1), for Haar
  measure on ℤ_p as the law of the i.i.d. uniform digit series, and its § X docstring records the full
  statement as not stated there; § XI states it. `DepthIsWait.lean` § V cites Kingsbery, Levin, Preygel and
  Silva, arXiv:math/0701899, Example 3.3, for the digit homeomorphism `padicTapeHomeo`.
- Prior formalizations of `padicTape_measurePreserving`, both by GitHub code search, source read at the
  commit, type not elaborated (PARTLY VERIFIED). `LeanPool/lean-pool@c7c63d0`,
  `LeanPool/Collatz/Bernoulli.lean`: `Collatz.TwoAdic.bits_measurePreserving : MeasurePreserving bits μ
  bernoulli`, the binary digit map `bits y i = decide (par (shift^[i] y) = 1)` from Haar measure on ℤ_[2]
  to the product of fair coins, proved through `ofBits_measurePreserving` and a π-system of balls
  (`LeanPool/Collatz/Haar.lean`); `visvirial/collatz-conjecture-lean@e87dd97` has files of the same
  names and author with matching fragments (snippets read, not compared).
  `rwst/lean-code@a58c1a4`, `BL/ShiftBernoulli.lean`: the private `map_dig`, Haar measure on ℤ_[2] mapped by
  the digit map `dig x n = toZMod (S^[n] x)` is the i.i.d. uniform product on `ℕ → ZMod 2`, used for
  `BL.S_bernoulli`. Both digit maps are the binary digits; `padicTape` reads the same digits off
  `appr` (`appr_eq_iff_padicTape_eq`), and no theorem here identifies it with either.
- Mathlib, pinned. No `MeasurableSpace` or Haar measure on `PadicInt`, not located as of 2026-12-01,
  searched as follows: the pin's `Mathlib/` for `MeasurableSpace`, `MeasureSpace`, `BorelSpace` or
  `IsAddHaarMeasure` applied to `PadicInt` or `ℤ_[`, and `Mathlib/MeasureTheory/` for either name, no
  hits. `Mathlib/NumberTheory/Padics/Measure/` holds `AbstractMeasure`, continuous linear maps on
  `C(X, R)`, p-adic measures in a different sense (consistent with
  `PadicHaar.lean`'s prior-art block; the LeanExplore hits `PadicInt.instMeasureSpace` and
  `PadicInt.instIsAddHaarMeasure` below are FLT's, `FLT/HaarMeasure/MeasurableSpacePadics.lean`, which
  that block credits); "Rademacher" occurs only as Rademacher's differentiation theorem.
  Used: `PiNat.isTopologicalBasis_cylinders`, `IsTopologicalBasis.borel_eq_generateFrom`,
  `ext_of_generate_finite`, `ProbabilityTheory.covariance`, `covariance_eq_sub`. The standard general
  form of `sgnCoord_covariance_eq_zero` is `ProbabilityTheory.IndepFun.covariance_eq_zero` (independent
  `L²` variables have covariance 0), here computed directly. `exact?` did not close the measure-preserving
  statement or the `(2p - 1)²` integral (probe run, 2026-12-01).
- Literature. Rademacher orthonormality, textbook: Niouar, Boukara, Ramdane and Bentaleb, arXiv:2406.19517,
  Corollary 4.12 (in Riesz spaces, the integral of a product of two distinct Rademacher functions is 0
  and of a square is the unit `e` of the Riesz space), statement text only.
- The standard framing of § E is p-biased Fourier analysis: O'Donnell, *Analysis of Boolean Functions*,
  Definition 8.39, as cited by Polarnova/FABL (the book was not read). Formalized in
  `Polarnova/FABL@164f830`, `FABL/Chapter08/BiasedAnalysis.lean`, source read at that commit, types not
  elaborated (PARTLY VERIFIED): `productMean_biasedSignPMF_monomial` (the p-biased moment of a Walsh
  monomial over `S` is `biasMean p ^ |S|`, with `biasMean p = 1 - 2p`; at `|S| = 2` this is the
  `(2p - 1)²` of `integral_sgnCoord_mul`), `biasedSiteFourierFunction_orthonormal` (the one-site family
  `1`, standardized sign is orthonormal at every `0 < p < 1`), `biasedSignPMF_one_half_eq_uniform` (at
  `p = 1/2` the biased sign law is uniform). FABL's sign is `-1` with probability `p`, so its mean
  `1 - 2p` is the negative of `integral_sgnCoord`'s `2p - 1`.
- Searched 2026-12-01. GitHub code search, `extension:lean`: "rademacher orthonormal" (219,
  `incomplete_results: false`), "PadicInt haar MeasurePreserving" (65, false), "rademacher bernoulli
  integral_mul" (13, false), "PadicInt infinitePi bernoulli" (5, false), "ℤ_[2]" "ℕ → Bool"
  MeasurePreserving (6, false). Leads read as snippets only: `facebookresearch/atlas-lean`
  `LDScoreDesignSequence.lean` (i.i.d. centred unit-variance coordinates orthonormal in `L²`),
  `RemyDegenne/Maiti2026Power` `Probability/Rademacher.lean` (product integrals through
  `IndepFun.integral_mul_eq_mul_integral`), `openai/math` `BackwardIntertwiners/HaarBase.lean` (Haar
  measure on `PadicInt 2`). Isabelle `extension:thy` "rademacher orthonormal" (0, false) and "haar padic
  digits bernoulli" (0, false); Coq `extension:v` "rademacher Qed" (52, false, every read hit Rademacher's
  differentiation theorem or Rademacher complexity); Agda `extension:agda` "rademacher" (10, false, the
  same). theoremsearch, three phrasings, one `formal` (Mathlib's `IndepFun.integral_mul'`,
  `iIndepFun.integral_fun_prod_comp`). LeanExplore, two phrasings: `PadicInt.instMeasureSpace`,
  `PadicInt.instIsAddHaarMeasure`, `ProbabilityTheory.bernoulliMeasure`, no digit-map or Rademacher
  statement. Archives not downloaded; Reservoir not run for this item.

### Fences

- "The tape is an orthogonal copy of the cells at the same depth" is a `Reading:` (Tim's). What is
  proved is that `padicTape` is measure preserving and that the `±1` digit functions are orthonormal on
  ℤ_[2] under Haar measure.
- The depth-`n` cells are the `2 ^ n` balls of radius `2 ^ (-n)`; their indicators span a space of
  dimension `2 ^ n`. The digit functions below depth `n` are `n` functions, so they span `n` of those
  `2 ^ n` dimensions. The `2 ^ n` Walsh products over the digits below `n` are a basis of the
  functions of the depth-`n` residue (`exists_walsh_expansion`, `walshCellBasis`,
  `ZeroParadox/Information/WalshCoin.lean` § F); in that basis the `n` single-digit products are the
  digit functions up to sign, and the remaining `2 ^ n - n` basis vectors are the constant and the
  products of two or more digits. No Walsh product with a digit `≥ n` is a function of the depth-`n`
  residue (`walsh_padicTape_cell_iff`, same file, § G, stated on agreement of `appr n`;
  `toZModPow_eq_iff_appr_eq`, § F, for the residue form).
- Multiplicative under 2-adic addition: the `±1` function of digit 0, `x ↦ -sgnCoord 0 (padicTape x)`,
  is, and that of digit 1 is not, by the carry of `1 + 1 = 2` (the `example`s at the end of § E).
  Continuity and the other digits are not stated here. Every continuous additive character of ℤ_p with
  values in ℂ is a `paChar` (`continuous_addChar_eq_paChar`, `ZeroParadox/Valuation/PadicBallWave.lean`);
  each `paChar` is additive (`paChar_add`, `ZeroParadox/Valuation/PadicCharacter.lean`).
  The digit functions are orthogonal by independence and zero mean, with full support; `kozWavelet_orthogonal`
  (`ZeroParadox/Valuation/PadicWavelet.lean`) is orthogonality by disjoint support. No theorem links the two.
- Ordinal log cells are not 2-adic balls; nothing here concerns them.
- Footprints: every § E and § XI declaration is `[propext, Classical.choice, Quot.sound]` except
  `isPiSystem_cylinders`, `[propext, Quot.sound]`.
