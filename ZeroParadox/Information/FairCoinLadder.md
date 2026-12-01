# The fair coin's ladder: prior art, directions and fences

Ride-along for `ZeroParadox/Information/FairCoinLadder.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the directions of each implication, the prior art and the fences.

## What the file states, as conditionals

All four levels are conditions on the bias `p ≤ 1` of `trials p hp`, the independent coin on `ℕ → Bool`.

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
