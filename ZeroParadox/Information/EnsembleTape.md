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
  on a readout of `fairTape` (`fairTape_depthSupport_plainSetComplexity`). CONTROL: the depth-`n`
  support of `trials 0 hp`, the point mass at ⊥ of `ℕ → Bool`, is the single string of `n` falses
  (`depthSupport_trials_zero`), and it meets the same bound both ways (the `example` after it); the
  two laws are told apart by their members (§ III and § II), not by this bound.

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
  shows that readout is equally simple for `trials 0 hp`.
  `Reading:` CARRIER, in the point chart this file does measure both faces in `K`: § II puts the
  prefixes of ⊥ of `ℕ → Bool` within a constant of `K(n)`, and § III puts a random member's prefixes
  above `K(n) + c` for every `c` at some `n`. Two yardsticks, not one: the support face is within an
  additive constant of `K(n)`; the member face is maximal only as a rate, `K(w↾n)/n → 1`
  (`brudno_fair_of_MLRandom`), and `n ≤ K(w↾n) + c` is not stated here.

## Prior art (2026-12-01)

- kolmogorov-complexity-lean, at the pin, read in source and used: `allStrings`, `stringsOfLength`,
  `card_stringsOfLength` (`KolmogorovMathlib/Complexity/Incompressibility.lean`); `plainSetComplexity`
  (`KolmogorovMathlib/AlgorithmicStatistics/StrongModels/PlainProfile.lean`); `codedUniformOn`,
  `canonicalFinsetList`; `canonicalUniformCodeOfList_canonicalFinsetList`
  (`TwoPart/CurveRealization.lean`); `dataPoints_codedUniformOn` (`TwoPart/DescriptionShift.lean`).
  The forward half of § I in other forms is in the library: `plainSetComplexity_fullCube_le_KPPlain_natCode`
  (`StrongModels/BudgetedCornerLengthScale.lean`, plain set complexity against the prefix complexity of
  `natCode n`), `setComplexity_fullCube_le_KPPlain_natCode` (`StrongModels/LemmaUpwardCruxReduction.lean`,
  prefix form) and `plainSetComplexity_fullCube_le_logSlack` (`StrongModels/FullCube.lean`); source read,
  those three modules are not built here, so not elaborated. The reverse half of § I against a set
  complexity: not located as of 2026-12-01, searched by grep over the library source for
  `natCode n`, `plainKNat _ n` or `Nat.bits n` followed by `≤` and a set complexity.
- Library, computability of sequences by initial-segment complexity, source read, not used:
  `computable_iff_condK_prefix_bounded` (`Complexity/InfiniteSequences/MonotoneComparison.lean`),
  `computable_of_plainK_prefix_le_log` (`Complexity/InfiniteSequences/PrefixComplexity.lean`),
  `computable_iff_KMOf_prefixes_bounded` (`MonotoneComplexity/MonotoneAPriori.lean`),
  `computable_iff_KA_prefixes_bounded` (`MonotoneComplexity/APrioriComplexity.lean`), and
  `cantorPrefix_const_false` (`MonotoneComplexity/PlainMonotoneSeparation.lean`), the `b = false` case of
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

- Standard: the fair-coin product measure gives every cylinder of length `n` mass `2⁻ⁿ`, so it has full
  support on Cantor space; § VI is that fact read at depth `n`, and the contribution here is only the
  link to § I. In the corpus: `fairTape_prefixCyl` (`ZeroParadox/Information/MaxEntropy.lean`) and the
  topological support `trials_support_univ` (`ZeroParadox/Information/PoleWithinEnsemble.lean`). Mathlib
  at the pin: `MeasureTheory.Measure.pi.isOpenPosMeasure` (finite products) and
  `MeasureTheory.Measure.support_eq_univ`; a finite-depth support `Finset` not located as of 2026-12-02
  (grep of the pinned Mathlib and kolmogorov-complexity-lean for `cylinder` with `≠ 0`, positive-mass
  support definitions; `exact?` on `fairTape (prefixCyl s) ≠ 0`, no result). The library's
  `codedUniformOn_support` (`AlgorithmicStatistics/CodedFiniteDistribution.lean`): the support of the
  uniform model on a set is that set. GitHub code search, docstring fragment read, file not read:
  formal-applied-math/formal-mathfin `MathFin/Models/Binomial/PathMeasure.lean` (at `0804cdc4`), "Full
  support on cylinders. For `0 < q < 1`, every finite flip sequence has positive probability."
- Searched, null, evidence about the query only: corpus grep of `ZeroParadox/` for `depthSupport`,
  `filter` with `prefixCyl` or `cylinder`; GitHub code search Lean `infinitePi support cylinder
  bernoulli` (17), `"stringsOfLength" support measure` (6, the pinned library and one unrelated), Coq
  (0), Isabelle (0), Agda `cantor space measure cylinder` (3, unrelated); theoremsearch, three
  phrasings (full support of Bernoulli(1/2) on Cantor space; the structure-function uniform model;
  formal, support of an infinite product), statement text only; LeanExplore, one phrasing.

## Footprints (2026-12-01, `#print axioms`)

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
