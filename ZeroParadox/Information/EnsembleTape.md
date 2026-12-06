# The ensemble at depth `n` against one tape's prefix: directions, controls and prior art

Ride-along for `ZeroParadox/Information/EnsembleTape.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the directions of each implication, the controls, the prior art
and the fences.

Write `K` for plain Kolmogorov complexity (`Kolmogorov.plainK`, kolmogorov-complexity-lean at the pin),
`K(n)` for `plainKNat U n`, `w↾n` for `cantorPrefix w n`, and "the cube at depth `n`" for the finite set
`stringsOfLength n` of all `2 ^ n` bit strings of length `n` (`card_stringsOfLength`), whose plain
complexity as a finite-set model is the library's `plainSetComplexity` (plain complexity of the code of
the uniform distribution on the set). Every complexity bound here takes an optimal `U`
(`isOptimalConditional U`); `tapeCx_code_odd`, `cantorPrefix_const`, `const_prefix_computable` and
`tapeFloor_code_computable_iff` mention no `U`.

## What the file states, as conditionals

- § I. `fullCube_plainSetComplexity_le` and `plainKNat_le_fullCube_plainSetComplexity`: the cube at depth
  `n` and the number `n` bound each other's complexity up to one additive constant. No tape is involved.
- § II. `const_prefix_within_const`: for the constant tape at `b` the prefix `w↾n` and `n` bound each
  other's complexity up to one constant. At `b = false` that tape is ⊥ of `ℕ → Bool`. The same prefix
  is the image of every length-`n` string under the zero pole corner of
  `ZeroParadox/Computability/IterateComplexity.md` § IV; the `example` after `pole_corner_kolmogorov`
  in `ZeroParadox/Computability/ComputationCannotBe.lean` § XIII states that link.
- § III. `MLRandom_prefix_breaks_bridge`: if `w` is Martin-Löf random for the fair coin, then no `c` has
  `K(w↾n) ≤ K(n) + c` for all `n`. No computability hypothesis.
- § IV. `tapeInfinitudeFloor w`, an `InfinitudeFloor ℕ` (floor `0` of ℕ, members `2 ^ (n + 1)`), equal to
  `v2` at even points and carrying `w↾m` at the odd point `2m + 1` (`tapeCx_code_odd`).
  `prefix_bound_of_tapeFloor_bound`: if its code meets the bound of `plainK_cx_code_le`, so does `w`'s
  prefix map. `tapeFloor_code_computable_iff`: its code is computable iff `w`'s prefix map is.
  `tapeFloor_breaks_bridge`: for Martin-Löf random fair `w` the code breaks the bound and is not
  computable. `exists_infinitudeFloor_breaks_bridge`: for every optimal `U` some `InfinitudeFloor ℕ` has
  such a code (the tape from `exists_MLRandom`, which names none).
- § V. `ensemble_vs_tape` conjoins § I, § III, the `b = false` case of § II, and `bot_not_MLRandom`.
- § VI. The cube is the depth-`n` support of `fairTape`, its length-`n` strings of nonzero
  prefix-cylinder mass (`depthSupport_fairTape`, from `fairTape_prefixCyl`), so § I's bound is a bound
  on a readout of `fairTape` (`fairTape_depthSupport_plainSetComplexity`). The same holds at every
  `trials p hp` with `0 < p < 1`: its depth-`n` support is the cube
  (`depthSupport_trials_of_pos_of_lt_one`) and meets the same bound
  (`trials_depthSupport_plainSetComplexity`). CONTROL: the depth-`n` support of `trials 0 hp`, the
  point mass at ⊥ of `ℕ → Bool`, is the single string of `n` falses (`depthSupport_trials_zero`); it
  also meets the bound both ways (the `example` after it), while the two supports have `2 ^ n` and `1`
  members (the next `example`), so it is the bound on the support's complexity that does not separate
  the two laws. The fair coin's Martin-Löf random members do: every Martin-Löf random fair tape breaks
  `K(w↾n) ≤ K(n) + c`, for every `c` at some `n` (`ensemble_vs_tape`, second conjunct), while ⊥ of `ℕ → Bool`, the
  one point of the support of `trials 0 hp` (`bot_support_three`, first conjunct), keeps it (third
  conjunct) and is not Martin-Löf random for the fair coin (fourth conjunct, `bot_not_MLRandom`). For
  `trials 0 hp`, where ⊥ of `ℕ → Bool` carries mass 1, it is Martin-Löf random
  (`bot_MLRandom_trials_zero`), through `MLRandom_of_atom`: for any measure on `ℕ → Bool`, a point of
  positive mass is Martin-Löf random in the corpus's blind-test sense (`MLRandom`,
  `ZeroParadox/Information/TwoRequirements.lean` § II). Its general form is `avoidsTests_of_atom`: for
  any class of tests whose members satisfy the level bound `μ (U m) ≤ 2⁻ᵐ`, a point of positive mass
  avoids every test in the class. The level bound is used only to make each test's intersection
  `⋂ m, U m` `μ`-null, and `avoidsTests_of_atom_of_null` states the theorem for every class with null
  intersections, from which `avoidsTests_of_atom` is derived. Under `fairTape` that class is strictly
  wider (a separation witness: the test `U m = univ` for `m ≤ 1`, `∅` after, has an empty intersection
  and breaks the level bound at level 1, the `example` after `avoidsTests_of_atom_of_null`); under the
  zero measure every test meets the level bound and every test has a null intersection, so there the
  two classes coincide (the next two `example`s together). `MLRandom_of_atom` is the case
  `MLTest μ`, whose test enumeration does not consult `μ`. So for a non-computable `μ` this is the
  corpus's notion, not that of Shen, Uspensky and Vereshchagin, who state the atom case for a
  computable measure (§ 5.9.1, p. 176; their further claim, that such a point is a computable sequence,
  is not formalized here; Reimann and Slaman credit it to Levin 1970, their Proposition 3.3, p. 7).
  Reimann and Slaman, "Measures and their random reals", arXiv:0802.2705v2, note the atom case for
  arbitrary probability measures, on p. 1 in other words and in § 3.1, p. 6, as "every real x is
  trivially μ-random if it is a μ-atom", with tests enumerable in a representation of `μ`; their
  Definition 3.1 (p. 6) bounds, for each `n`, the sum of the `μ`-masses of the cylinders of the strings
  in the test's `n`-th set, strings of any length, by `2⁻ⁿ`, which implies the level bound of
  `avoidsTests_of_atom` by subadditivity (one way), and their test class itself is not formalized here.
  CONTROL for the level bound: the constant test at `{w}` catches `w` and lacks the level bound under
  every `μ` with `μ {w} > 0` (the two `example`s after `avoidsTests_of_atom`: at level 1 under
  `Measure.dirac w`, and for every such `μ`). The converse of
  `MLRandom_of_atom` fails: some tape is Martin-Löf random for `fairTape` and has `fairTape`-mass 0
  (a CONTROL `example` in § VI). Every tape is random for its own point mass (an `example`, an
  instance of `MLRandom_of_atom`: a reach witness, not a control).
  The complement map `w ↦ fun n => !(w n)` pushes `trials p hp` forward to `trials (1 - p)` at every
  `p ≤ 1` (`map_complement_trials`), a different law exactly when `p ≠ 1/2`: for `p ≠ 1/2` the CONTROL
  `example`, and at `p = 1/2` the `example` fixing `fairTape` (the case `t = ⊤` of
  `xorOffset_measurePreserving_iff` gives both directions, below). It sends ⊥ of `ℕ → Bool`
  (all-false) to ⊤ of `ℕ → Bool` (all-true) (an `example`, about the map on points). At `p = 0` it
  sends the point mass at ⊥ of `ℕ → Bool` to the point mass at ⊤ of `ℕ → Bool`; at `p = 1/2` it
  fixes `fairTape` and still exchanges the points ⊥ and ⊤ of `ℕ → Bool`. The same map is `xorOffset ⊤`
  (an `example` in `ZeroParadox/BottomCannotBe.lean`), so it preserves the law only at `p = 1/2`
  (`xorOffset_measurePreserving_iff`, `ZeroParadox/Information/Dial.lean` § X). `Reading:` (ruling 49)
  the `not` acts on the readout, a ruler flip.
  Membership alone does not separate them: `n` falses, the prefix of ⊥ of `ℕ → Bool`, lies in the
  depth-`n` support of `fairTape` (an `example` at the end of § VI). The other controls there: the
  zero measure has empty depth-`n` support, and `trials 1 hp`, the point mass at ⊤ of `ℕ → Bool`, has
  the single string of `n` trues.

That the prefix map of a Martin-Löf random fair tape is not computable is `MLRandom_prefix_not_computable`
(`ZeroParadox/Valuation/KolmogorovComputableBounds.lean`) and is not re-declared here; § IV's non-computability conjunct is about the code
of `tapeInfinitudeFloor w`, obtained from § III through `plainK_cx_code_le`.

The copy-coupling counterpart of § III is `clock_vs_copy`
(`ZeroParadox/Information/ConservationRandomInput.lean` § III): at a Martin-Löf random fair `w`, a run
appending `w↾t` to its start breaks every `K(t) + c`, while a run firing a computable map once per
success of `w↾t` keeps `Nat.size t + c`.

## Directions

- Computable map ⇒ bound holds: the library's `plainK_map_le`, in the corpus as `plainK_code_le_plainKNat`
  (`ZeroParadox/Valuation/KolmogorovValuation.lean`). § I's forward half and § II's forward half are
  instances. Read backwards: bound fails ⇒ map not computable, which is how § IV gets non-computability.
- § I's reverse half runs because the depth is read back from the cube's code by a computable map (the
  length of the first listed string). The CONTROL after it shows the reverse fails when the depth cannot
  be read back.
- § III runs from randomness to failure of the bound, never back: the converse is not stated here.
- § IV runs from the floor's code to the tape (`prefix_bound_of_tapeFloor_bound`), one way; computability
  transfers both ways (`tapeFloor_code_computable_iff`).
- § VI runs from the law to the finite set, never back: every `trials p hp` with `0 < p < 1` has the
  same depth-`n` support and the same set bound (`depthSupport_trials_of_pos_of_lt_one`,
  `trials_depthSupport_plainSetComplexity`). The topological form is `trials_support_univ`, and the
  infinite-depth trichotomy is `bot_support_three` (`ZeroParadox/Information/PoleWithinEnsemble.lean`).
  Across `trials`, the set readout sorts laws into three at every depth `n ≥ 1`: the point mass at ⊥ of `ℕ → Bool`
  (`depthSupport_trials_zero`), full support, and the point mass at ⊤ of `ℕ → Bool` (the `example` at
  the end of § VI). It does not single out `fairTape` or maximal entropy.

## Controls

- The constant map `n ↦` code of the depth-`0` cube: the reverse bound of § I fails for it (the `example`
  after `plainKNat_le_fullCube_plainSetComplexity`, through `not_plainKNat_le_plainK_code`). The step that
  is not justified without § I's decoding is "the code determines `n`".
- ⊥ of `ℕ → Bool`: the floor construction of § IV at it has a computable code (the `example` after
  `exists_infinitudeFloor_breaks_bridge`), so the class itself forces neither side; it is not Martin-Löf
  random (`bot_not_MLRandom`), and its prefix map keeps the bound (§ II).
- Optimality of `U` is a hypothesis of every bound here; the existing control for it is
  `codeAvoiding_reverse_holds` (`ZeroParadox/Valuation/KolmogorovValuation.lean`), under which every
  `encENat` code has `plainK` equal to `⊤`. No control for it is built in this file.
- First unjustified step in the reading that § I measures the "minimal face" of
  `tape_totality_two_faces` (`ZeroParadox/Information/BottomTotality.lean`). That theorem's `Reading:`
  (CARRIER) puts the minimal face in two charts: on the point (⊥ of `ℕ → Bool` is not Martin-Löf
  random, `bot_not_MLRandom`) and on the law (one condition, the unique `p` with
  `binEntropy p = log 2`, fixes it); the maximal face sits on almost every member (incompressible,
  `ae_incompressible`). The sentence "no description length is measured" is the `Reading:` of
  `law_two_faces` (`ZeroParadox/Information/Dial.lean` § VI), about the law: minimal in description,
  one condition fixing it, is maximal in entropy. § I measures the description complexity of the
  cube, a finite set, not of the measure `fairTape` as a description; § VI identifies that cube as
  `fairTape`'s depth-`n` support, so § I measures a finite readout of the law, and the § VI CONTROL
  shows that the readout of `trials 0 hp` is also within one constant of `K(n)` both ways, though it
  has `1` member against the cube's `2 ^ n`: it is the bound on the support's complexity that does
  not separate the two laws.
  `Statement:` § II puts the prefixes of ⊥ of `ℕ → Bool` within a constant of `K(n)`, and § III puts
  a random member's prefixes above `K(n) + c` for every `c` at some `n`. The plain set complexity of
  `fairTape`'s depth-`n` support (the cube, § VI) is within an additive constant of `K(n)`
  (`fairTape_depthSupport_plainSetComplexity`). In plain `K`, a random member's prefixes are maximal
  only as a rate, `K(w↾n)/n → 1` (`brudno_fair_of_MLRandom`); the constant-level form
  `n ≤ K(w↾n) + c` fails in plain complexity for every infinite binary sequence, since one constant
  `d` gives `K(w↾n) ≤ n − log n + d` at infinitely many `n` (Shen, Uspensky and Vereshchagin,
  Problem 54, p. 44: the result was published by Martin-Löf for conditional complexity, and a
  reference to earlier unpublished work was given for the unconditional form; the Problem's hint
  points to Theorems 95 and 99, and Theorem 99, § 5.6, p. 155, states and proves the unconditional
  form). In the pinned library it is
  `plainK_prefix_le_length_sub_logb_infinitely_often`
  (`KolmogorovMathlib/MonotoneComplexity/PlainPrefixDips.lean`): for `isOptimalConditional U`, one
  real `c` has, for every `w`, infinitely many `n` with `(plainK U (w↾n)).toNat ≤ n − logb 2 n + c`.
  Every theorem of § III to § V stated for a Martin-Löf random fair tape `w` takes that randomness as
  a hypothesis, and the rate `K(w↾n)/n → 1` (`brudno_fair_of_MLRandom`) is derived from it. In prefix
  complexity, for an optimal prefix-free machine `V` (`IsOptimalPrefixConditional V`, a different
  hypothesis from the `isOptimalConditional U` of every bound above), that hypothesis is equivalent
  to `∃ c, ∀ n, n ≤ KPPlain V (w↾n) + c`: the Levin–Schnorr criterion in prefix form (Shen,
  Uspensky and Vereshchagin, Theorem 94(d), p. 151, and Theorem 92, p. 148), in the corpus as
  `MLRandom_fair_iff_le_KPPlain` (`ZeroParadox/Information/BrudnoBridge.lean`) and in the pinned
  library as `isMartinLofRandom_uniform_iff_le_KPPlain_cantorPrefix`
  (`KolmogorovMathlib/MonotoneComplexity/LevinSchnorr/Criteria.lean`, on the library's own `IsMartinLofRandom
  uniformMeasure`).
  `Reading:` CARRIER: in the point chart this file measures both faces in `K`, on two yardsticks, not
  one: the support face is the complexity of a finite set, the member face that of one tape's
  prefixes, and plain and prefix complexity stay apart. In this file the member face is tied to the
  fair-coin law only through the Martin-Löf hypothesis above.

## Prior art (2026-12-01)

- kolmogorov-complexity-lean, at the pin, read in source and used: `allStrings`, `stringsOfLength`,
  `card_stringsOfLength` (`KolmogorovMathlib/Complexity/Incompressibility.lean`); `plainSetComplexity`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/PlainProfile.lean`); `codedUniformOn`,
  `canonicalFinsetList`; `canonicalUniformCodeOfList_canonicalFinsetList`
  (`KolmogorovMathlib/AlgorithmicStatistics/TwoPart/CurveRealization.lean`); `dataPoints_codedUniformOn`
  (`KolmogorovMathlib/AlgorithmicStatistics/TwoPart/DescriptionShift.lean`).
  The forward half of § I in other forms is in the library: `plainSetComplexity_fullCube_le_KPPlain_natCode`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/BudgetedCornerLengthScale.lean`, plain set
  complexity against the prefix complexity of `natCode n`), `setComplexity_fullCube_le_KPPlain_natCode`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/LemmaUpwardCruxReduction.lean`, prefix form) and
  `plainSetComplexity_fullCube_le_logSlack`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/FullCube.lean`); source read,
  those three modules are not built here, so not elaborated. The reverse half of § I against a set
  complexity: not located as of 2026-12-01, searched by grep over the library source for
  `natCode n`, `plainKNat _ n` or `Nat.bits n` followed by `≤` and a set complexity.
- Library, computability of sequences by initial-segment complexity, source read, not used:
  `computable_iff_condK_prefix_bounded`
  (`KolmogorovMathlib/Complexity/InfiniteSequences/MonotoneComparison.lean`),
  `computable_of_plainK_prefix_le_log`
  (`KolmogorovMathlib/Complexity/InfiniteSequences/PrefixComplexity.lean`),
  `computable_iff_KMOf_prefixes_bounded` (`KolmogorovMathlib/MonotoneComplexity/MonotoneAPriori.lean`),
  `computable_iff_KA_prefixes_bounded` (`KolmogorovMathlib/MonotoneComplexity/APrioriComplexity.lean`),
  and `cantorPrefix_const_false`
  (`KolmogorovMathlib/MonotoneComplexity/PlainMonotoneSeparation.lean`), the `b = false` case of
  `cantorPrefix_const`.
- Literature, statement text through theoremsearch, PDFs not read. G. Davie, arXiv 2208.00423, Theorem
  3.2: a sequence is computable iff some `d` has `C(α↾n) ≤ C(n) + d` for all `n`; his Theorem 3.7,
  marked there as Chaitin's, states the same with `C(0ₙ)`, the complexity of `n` zeros, in place of
  `C(n)`. V. Vovk and D. Pavlovic, "Universal probability-free prediction", arXiv 1603.04283,
  Theorem 20, statement text through theoremsearch, PDF not read: `𝐂(oⁿ) = C(n) + O(1)`, with prefix and
  a-priori forms beside it. The bold `𝐂` is not plain `C`: their Theorem 5 states `𝐂(σ) ≤ C(|σ|) + O(1)`
  for every finite data sequence `σ`, a bound plain complexity fails on incompressible strings. The
  definition of `𝐂` is in the unread PDF. So Theorem 20 is adjacent to `const_prefix_within_const`
  rather than the same statement.
  M. Ferbus-Zanda and S. Grigorieff, arXiv 0801.0289, Theorem 25: computability of a sequence is
  equivalent to `|K(a₀…aₙ) − K(n)| ≤ O(1)` among other conditions. § III is consistent with these and is
  derived differently, from the fair-coin rate `brudno_fair_of_MLRandom`. P. Gács, J. Tromp and
  P. Vitányi, "Algorithmic Statistics", arXiv math/0006233, Lemma 3.9: a set written `S_n` is a minimal
  sufficient statistic for every `x` with `K(x) = n + K(n)` up to a constant; the definition of `S_n` was
  not read, so it is not identified here with the cube. Standard name adopted: the cube at depth `n` as a
  finite-set model in algorithmic statistics, with `plainSetComplexity` its model complexity.
- Searched, null, each evidence about the query only: corpus grep of `ZeroParadox/` for `ensembleCode`,
  `cantorPrefix`, `structure function`, `sufficient statistic`, `tapeInfinitudeFloor`, `breaks_bridge`,
  and for every declaration name of this file (no prior declaration). `exact?` on four shapes at the pin:
  § I reverse (heartbeat timeout at 200000, recorded NOT RUN), § I forward, § III, `cantorPrefix_const`
  (no result). theoremsearch: two informal phrasings (the cube's complexity against `K(n)`;
  computability iff initial-segment bound) and one formal ("Martin-Löf random sequence prefix
  complexity is not bounded by complexity of the length plus a constant", Lean hits unrelated), plus
  one on sufficient statistics. LeanExplore: two phrasings, no Kolmogorov hit. Reservoir `kolmogorov`:
  the pinned library and an unrelated extension-theorem package. GitHub code search: Lean
  `cantorPrefix plainK Computable` (31 hits on 2026-12-01, `incomplete_results: false`, all in the pinned library's
  upstream); Lean `"structure function" Kolmogorov stringsOfLength` outside the library (0); Coq
  `Kolmogorov complexity prefix computable sequence Lemma` (0); Isabelle `Kolmogorov complexity random
  sequence prefix` (0); Agda `Kolmogorov complexity prefix` (4, unrelated prose). Known-adjacent
  repositories of `tools/process/prior-art.md` § 2-CS not read: their listed overlaps (coalgebras,
  conatural numbers) do not include complexity.

## Prior art for § VI (2026-12-02)

- Algorithmic statistics, the framing § VI joins: A. Shen, V. A. Uspensky and N. Vereshchagin,
  *Kolmogorov Complexity and Algorithmic Randomness*, AMS Mathematical Surveys and Monographs 220
  (2017), Chapter 14, pp. 425-432 read in a text extraction of the PDF. § 14.1, pp. 425-426: a device
  that produced only zeros is explained by a singleton, a random-looking output by "the set of all
  strings"; a model for `x` is a finite set `A` containing `x`, judged by its complexity `C(A)` and the
  randomness deficiency `log|A| − C(x|A)`. p. 427: a hypothesis may be a distribution with finite
  support, and if `P(x) = 0` the deficiency is infinite; Problem 348 passes from a distribution `P` to
  the set `{y : P(y) ≥ p}`. p. 428: a distribution is a finite object, the list of pairs `(x, P(x))`
  over its support. p. 430, Problem 349: if a sequence is Martin-Löf random for a computable measure,
  every `n`-bit prefix is `(O(log n), O(log n))`-stochastic. § 14.3, p. 432, Figure 52: for an `n`-bit
  `x` the set `P_x` of (complexity, log-size) pairs of its finite-set models contains `(0, n)`, for the
  set of all `n`-bit strings, "with logarithmic precision", and `(C(x), 0)`, for the singleton `{x}`.
  So the cube and the singleton as the two extreme finite-set models are the field's framing. The
  book's passage from a distribution to a finite set is the superlevel set `{y : P(y) ≥ p}` (Problem
  348, p. 427); the support appears as the finite representation of a distribution, the list of pairs
  `(x, P(x))` over it (p. 428). What § VI adds: (a) additive-constant precision both ways, the plain
  set complexity of the cube within `K(n) ± c`, where the book states the `(0, n)` corner with
  logarithmic precision; the library has a forward half at constant precision on the prefix scale,
  `plainSetComplexity_fullCube_le_KPPlain_natCode`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/BudgetedCornerLengthScale.lean`, plain set
  complexity of the cube at most the prefix complexity `KPPlain` of `natCode n` plus a constant),
  while the two-sided bound against plain `K(n)`, both halves, is proved here (§ I:
  `fullCube_plainSetComplexity_le` forward, `plainKNat_le_fullCube_plainSetComplexity` reverse; the
  reverse half not located in the library, Prior art above), and no step here composes the library's
  prefix-scale half with a plain half into one bound; (b) the finite set is an infinite product
  measure's depth-`n` support, the exact set of strings of nonzero mass, rather than a rounded
  superlevel set `{y : P(y) ≥ p}` as in Problem 348: `depthSupport` is a definition, and the theorems compute its value
  (`depthSupport_fairTape`, `depthSupport_trials_of_pos_of_lt_one`, `depthSupport_trials_zero`); (c) the `trials 0 hp` CONTROL is proved: the singleton
  support meets the same `K(n)` bound both ways while the two supports have `2 ^ n` and `1` members,
  the log-size coordinate of `P_x`.
- Standard measure fact: the fair-coin product measure gives every cylinder of length `n` mass `2⁻ⁿ`,
  and for `0 < p < 1` the `p`-coin product measure gives every cylinder positive mass, so these
  measures have full support on Cantor space; § VI reads that at depth `n`. In the corpus:
  `fairTape_prefixCyl` (`ZeroParadox/Information/MaxEntropy.lean`), `trials_cyl_pos` and the
  topological support `trials_support_univ` (`ZeroParadox/Information/PoleWithinEnsemble.lean`). Mathlib
  at the pin: `MeasureTheory.Measure.pi.isOpenPosMeasure` (finite products) and
  `MeasureTheory.Measure.support_eq_univ`; a finite-depth support `Finset` not located as of 2026-12-02
  (grep of the pinned Mathlib and kolmogorov-complexity-lean for `cylinder` with `≠ 0`, positive-mass
  support definitions; `exact?` on `fairTape (prefixCyl s) ≠ 0`, no result). The library's
  `codedUniformOn_support` (`KolmogorovMathlib/AlgorithmicStatistics/CodedFiniteDistribution.lean`): the support of the
  uniform model on a set is that set. The library's singleton-model bounds, source read at the pin,
  those modules not built here: `plainSetComplexity_singleton_le_plainK`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/StrongProfile.lean`) and
  `plainSetComplexity_singleton_le_plainK_add_const`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/BudgetedStochasticity.lean`), each:
  for optimal `V` some `c` has `plainSetComplexity V {x} ≤ plainK V x + c` for every `x`. The forward
  half of the `trials 0 hp` CONTROL also follows from that bound at `x` = `n` falses together with § II
  (`cantorPrefix_const`, `const_prefix_within_const`); the `example` proves it directly through
  `plainK_code_le_plainKNat`. formal-applied-math/formal-mathfin
  `MathFin/Models/Binomial/PathMeasure.lean` at `0804cdc4`, file read: `coinFlipMeasure_flips_preimage_pos`,
  for `0 < q < 1` every length-`N` flip sequence has positive mass under `coinFlipMeasure q`, the
  infinite product of Bernoulli(`q`) on `ℕ → Bool`.
- Searched, null, evidence about the query only: corpus grep of `ZeroParadox/` for `depthSupport`,
  `filter` with `prefixCyl` or `cylinder`; GitHub code search Lean `infinitePi support cylinder
  bernoulli` (17), `"stringsOfLength" support measure` (6, the pinned library and one unrelated), Coq
  (0), Isabelle (0), Agda `cantor space measure cylinder` (3, unrelated); theoremsearch, statement
  text only, two phrasings (full support of Bernoulli(1/2) on Cantor space; formal, support of an
  infinite product); LeanExplore, one phrasing. A third theoremsearch phrasing, the
  structure-function uniform model, returned no matching statement; that null is about the query
  only, and the Shen, Uspensky and Vereshchagin chapter above is the source.

## Prior art for `avoidsTests_of_atom` and `map_complement_trials` (2026-12-03)

- The atom case: Reimann and Slaman (on-disk PDF of arXiv:0802.2705v2, pp. 1, 6 and 7 read) and Shen,
  Uspensky and Vereshchagin § 5.9.1 (cited above). C. P. Porter, "Trivial measures are not so trivial",
  arXiv 1503.06332 (on-disk PDF, pp. 3-5 read): Proposition 2.8 (i)-(ii), p. 4, for a computable
  measure `μ` an atom of `μ` is computable and is `μ`-Martin-Löf random (his Definition 2.5, p. 3,
  includes the level bound `μ(U_i) ≤ 2⁻ⁱ`, on a uniformly computable sequence of effectively open
  classes); the remark after it says part (ii) holds for every randomness notion he considers, "since
  for each such definition, the non-random sequences are captured in some set of μ-measure zero". That
  remark is the informal null-set form, for computable `μ`, of `avoidsTests_of_atom_of_null`, which is
  stated for any measure and any class with null intersections. Standard name adopted: atom (a point
  of positive mass). The null-intersection condition is a weakening of Porter's generalized
  `μ`-Martin-Löf test (his Definition 2.13, p. 5: a uniformly computable sequence of effectively open
  classes with `lim μ(U_i) = 0`, the tests of weak 2-randomness; Porter credits weak 2-randomness to
  Kurtz's 1981 dissertation, not retrieved), with the effectivity dropped as well: `lim μ(U_i) = 0`
  gives a `μ`-null intersection, since the intersection lies inside every `U_i`, and the converse is
  not claimed here (the tests here are arbitrary sequences of sets, not required to decrease). Porter
  notes there that each such test's intersection is a `μ`-null `Π⁰₂` class;
  `avoidsTests_of_atom_of_null` asks only that the intersection be null, with no effectivity and no
  limit condition.
- The complement pushforward: `facebookresearch/atlas-lean` at
  `da9b479e19b3604c25ac0b3c7ccda8a4cedc996f`,
  `MathlibExt/Probability/Percolation/Universality/DualConfigLaw.lean`, read through the GitHub API, not
  elaborated: `map_complement`, negating every coordinate pushes its Bernoulli product measure `ℙ_p` on
  configurations indexed by edges of `ℤ²` to `ℙ_{1-p}`, through `Measure.infinitePi_map_pi`, with
  `selfDual_density_iff` (`1 - p = p ↔ p = 2⁻¹`; the form with `1/2`, over ℝ, is
  `selfDual_density_iff_real`). The one-coordinate form is in the same repository at the same commit,
  `MathlibExt/Probability/Percolation/Universality/STT.lean`, `bernoulliMeasure_map_not` (negating a
  `bernoulliMeasure p hp` bit gives `bernoulliMeasure (1 - p)`), read through the GitHub API, not
  elaborated. `map_complement_trials` is the same statement for
  `trials p hp` on `ℕ → Bool`, built on `PMF.bernoulli`, and the name follows that file. Mathlib at the
  pin: `ProbabilityTheory.map_bernoulliMeasure` (the pushforward of `bernoulliMeasure x y p` by `f` is
  `bernoulliMeasure (f x) (f y) p`, one coordinate) and `Measure.infinitePi_map_pi`. `PMF.bernoulli`
  is deprecated at the pin in favour of `ProbabilityTheory.bernoulliMeasure`. A pushforward of
  `PMF.bernoulli` by `not`: not located as of 2026-12-04, searched as follows: grep of the pinned
  Mathlib for theorem names joining `bernoulli` with `not`, `neg`, `compl`, `swap`, `symm` or `one_sub`
  (2026-12-03); every `bernoulli` hit in `Mathlib/Probability/ProbabilityMassFunction/` read (the
  definition, `bernoulli_apply`, `support_bernoulli`, `mem_support_bernoulli_iff`,
  `bernoulli_expectation`, `binomial_one_eq_bernoulli`; none a pushforward by `not`); `exact?` on
  `(PMF.bernoulli p hp).map (fun b => !b) = PMF.bernoulli (1 - p) _`, no result.
- Searched, null or count evidence about the query only. Corpus grep of `ZeroParadox/` for
  `of_atom`, `AvoidsTests`, `level bound`, `positive mass` with random or test, and for the complement
  map (`fun w n => !`, `complement`, `map_not`, `xorOffset`): the corpus neighbours are
  `xorOffset_measurePreserving_iff` (`ZeroParadox/Information/Dial.lean` § X) and `swap_not_separates`
  (`ZeroParadox/DieCannotBe.lean`). `exact?` at the pin on the `avoidsTests_of_atom` and `map_complement_trials` statement
  shapes and on the one-coordinate `PMF.bernoulli` form: no result. GitHub code search: Lean `MartinLof atom` (0), `MartinLofRandom atom
  OR "positive mass" OR "measure_singleton" random test` (0), `infinitePi bernoulli map not` (167,
  `incomplete_results: false`; the atlas-lean file above among them); Coq `"Martin-Lof" random atom
  measure` (0); Isabelle `bernoulli product complement "1 - p"` (5, none a pushforward statement).
  theoremsearch: three phrasings for the atom case (two informal, one formal: Mathlib measurable-atom
  lemmas only) and three for the complement (two informal, one formal: Mathlib `setBernoulli`
  neighbours only).

## Footprints (§§ I to VI, 2026-12-02, `#print axioms`)

`tapeCx`: no axioms. `cantorPrefix_const`, `natBits_decodeBits_append_true`: `[propext, Quot.sound]`.
Every other declaration: `[propext, Classical.choice, Quot.sound]`. Where the choice enters is not traced
here.

## Fences

- Nothing here is about the measure `fairTape` as a description: § I measures a finite set, which
  § VI shows is `fairTape`'s depth-`n` support.
- § III is one direction; that a bound failure implies randomness is not stated.
- § IV shows the class `InfinitudeFloor` does not force computability of the code. The reason is that
  an `InfinitudeFloor ℕ` constrains `cx` only at the floor and at the members (`cx_floor_eq_iSup`,
  `cx_member_strictMono`); every other point is free data, and `tapeInfinitudeFloor w` writes the tape
  into the odd points; the `example` CONTROL at the end of § IV of the Lean file sets `cx` to `⊤` at
  every odd point of `natV2InfinitudeFloor` and still has an `InfinitudeFloor ℕ`. § IV says nothing about `v2`, `cxQ2`, `towerCx` or any other named valuation,
  whose codes are untouched.
- That one object is both the cube's face and a random member's face is a `Reading:`, not a theorem here.
