# What the choice index's cases cost: the table, prior art and what is open

Ride-along documentation for [`ZeroParadox/Category/ChoicePrices.lean`](ChoicePrices.lean). The Lean file holds the
declarations and a statement per declaration; where the two would overlap, **the Lean is authoritative**. Case
numbers are those of `ZeroParadox/Category/ChoiceCannotBe.lean` § IV; the `NInf` row is from its § III.

## The table

The **price** of a case is a principle, or a conjunction of principles, set against the case's statement by implication.
* "Exact": the statement and the price are proved equivalent.
* "Not exact": no equivalence is proved here, and the cell gives the arrows that are. It does not say that one fails.
* "Free": the column's hypothesis proves the statement.
* "Not determined": nothing is claimed.

`Statement:` each cell, "not determined" aside, follows from the declarations named in its last column. Where a price is a
conjunction, a hypothesis that is one conjunct leaves the other (the `example` of § I). Every type is a `Type`, except in the
Kuratowski row.

* EM, WEM: `ExcludedMiddle`, `WeakExcludedMiddle`. MP, LPO: `MarkovPrinciple`, `LPO`.
* AC!: unique choice, at every type (`UniqueChoice`) or into `Bool` only (`UCAt Bool`). The fourth column says which one is
  assumed; where it says neither, none is used. At one codomain: into `Prop` it holds outright (`PerCarrier.ucProp`), and into ℕ
  it is AC! into `Bool` (`PerCarrier.ucAt_nat_iff_bool`). The same comparison for choice functions on inhabited predicates:
  `PerCarrier.zermeloAt_nat_iff_cf`.
* AC! (well-ordered): functional relation reification on well-ordered domains (`FRRWellOrdered`). **Open: in Lean, does excluded
  middle alone give it?** This is the question whether excluded middle alone gives case 1, comparability of well-orders: the two are
  equivalent (the second `example` after `comparable_iff`). If excluded middle gave AC! at every type the answer would be yes
  (the third `example`); the reverse is not proved. No proof and no refutation of the implication itself was located as of
  2026-12-22, searched in this corpus for `FRRWellOrdered` and `WellOrdersComparable`, and outside it in theoremsearch (two informal
  phrasings), LeanExplore (one), GitHub code search (one query each in Lean, Rocq and literate Agda) and the open web (one query).
* RAC: relational choice (`RelationalChoice`).

| case | price | price given EM | price given AC! | pointer |
|---|---|---|---|---|
| 1, comparability of well-orders | EM ∧ AC! (well-ordered), exact | AC! (well-ordered), exact | EM, exact (AC! at every type) | `comparable_iff` and the `example` after it |
| 2, a map with no fixed point | not exact: it gives WEM, and WEM ∧ AC! into `Bool` gives it | not exact: AC! into `Bool` gives it | WEM, exact (AC! into `Bool`) | `wem_of_fixedPointFree`, `fixedPointFree_all_iff_wem_of_uniqueChoice`, the first `example` of § V |
| 3, a cover of ⊥ gives a two-point first interval | EM, exact | free | EM, exact | `botCovered_botIntervalTwo_all_iff_em` |
| 4, a decision of definedness, as data | EM ∧ AC! into `Bool`, exact; that is the choice fragment | AC! into `Bool`, exact | EM, exact (AC! into `Bool`) | `registeredDecidable_all_iff_choiceFragment`, `PerCarrier.cf_iff_em_and_ucBool` |
| 5, a selector, as data | RAC ∧ AC! at every type, exact; that is `ZermeloAC` | RAC ∧ AC! at every type, exact; EM drops nothing, since RAC gives it | RAC, exact (AC! at every type) | `selectedData_all_iff_zermeloAC`, `zermeloAC_iff_relationalChoice_and_uniqueChoice`, `em_of_relationalChoice` and the `example` after it |
| 6, `loopDeadEnds` is `Same` as `omegaLoop` | EM, exact | free | EM, exact | `loopDeadEnds_same_omegaLoop_all_iff_em` |
| 7, the machine trichotomy | EM, exact | free | EM, exact | `machine_trichotomy_all_iff_em` |
| 8, four statements on bit tapes | MP, exact, each | free | MP, exact, each | the four `example`s after `shift_of_not_eventuallyConst_of_mp` in `ZeroParadox/Category/ChoiceCannotBe.lean` § IV, `markovPrinciple_of_lpo`, `lpo_of_excludedMiddle` |
| 9, three distinct points | EM, exact | free | EM, exact | `three_of_not_runClose_all_iff_em` |
| 10, `flipLoops` is an involution | EM, exact | free | EM, exact | `flipLoops_flipLoops_all_iff_em` |
| 11, not accessible iff reached from a cycle | EM, exact | free | EM, exact | `not_acc_iff_reaches_cycle_all_iff_em` |
| 12, the orbit dichotomy | EM, exact | free | EM, exact | `orbit_dichotomy_all_iff_em` |
| 13, ⊥ ⋖ ⊤ makes every point ⊥ or ⊤ | EM, exact | free | EM, exact | `bot_covBy_top_two_all_iff_em` |
| 14, run-to-arrival | not exact: it gives decidable bar induction, and dependent choice on decidable-equality types under ¬¬ | dependent choice on decidable-equality types, exact | not determined | `bid_of_arrivesClosure`, `nnDC_of_arrivesClosure`, `arrivesClosure_iff_dc_of_em` |
| 15, descent lands | EM, exact | free | EM, exact | `PerCarrier.descentAt_all_iff_em` |
| 15, order dual | EM, exact | free | EM, exact | `PerCarrier.climbAt_all_iff_em` |
| `CovBy.Icc_eq` | EM, exact | free | EM, exact | `covBy_Icc_eq_all_iff_em` |
| a corner under ¬¬ is a corner, on `Bool` | EM, exact | free | EM, exact | the `example` after `Motion.corner_of_not_not_classical` in `ZeroParadox/DieCannotBe.lean` § I |
| a corner gives a loop or a climb | EM, exact | free | EM, exact | `corner_loop_or_climb_all_iff_em` |
| not one-to-one gives fan-in, on ℕ | MP, exact | free | MP, exact | `exists_fanIn_nat_iff_mp`, `markovPrinciple_of_lpo`, `lpo_of_excludedMiddle` |
| the same, on every type | EM, exact | free | EM, exact | `exists_fanIn_all_iff_em` |
| Kuratowski-finite heredity | EM, exact | free | EM, exact | `kfinHereditary_all_iff_em` |
| a decision of every proposition, as data | EM ∧ AC! into `Bool`, exact | AC! into `Bool`, exact | EM, exact (AC! into `Bool`) | `PerCarrier.decAll_iff_em_and_ucBool` |
| a decision of every negation, as data | WEM ∧ AC! into `Bool`, exact | AC! into `Bool`, exact | WEM, exact (AC! into `Bool`) | `PerCarrier.decNotAll_iff_wem_and_ucBool`, `wem_of_excludedMiddle` |
| an order isomorphism `NInf ≃o WithTop ℕ` exists | LPO ∧ `DecidedSearchChoice`, exact | `DecidedSearchChoice`, exact | LPO, exact (AC! into `Bool`) | `nonempty_nInf_iso_iff` and the two `example`s after it |

`DecidedSearchChoice` is unique choice into `Bool` restricted to one question, "is this tape `true` somewhere", on the tapes
where that question is decided. Case 14 given unique choice was not worked on.

**Not settled here.** Whether functional relation reification on well-ordered domains gives unique choice at every type: it
is not shown to be weaker, and what is proved is the opposite arrow (`frrWellOrdered_of_uniqueChoice`). Whether excluded middle
gives that restriction (the legend entry "AC! (well-ordered)"). Whether case 2 gives anything beyond WEM.

**Beside the table.** Case 1 with the relation `SameRank` in place of an embedding is EM: `sameRank_total_all_iff_em`, to be read
against `comparable_iff`; the work it joins is under "Case 1, compared by a relation" below. `Statement:` "every type that is not finite has a point" is EM
(`nonempty_of_not_finite_all_iff_em`); with "infinite" said as "ℕ maps in one-to-one" a point is there with no hypothesis (the
`example` after it).

## Is unique choice really a second item? Open for Lean

A price written EM ∧ AC! has two separate items only if EM does not already give AC!. For Lean's choice-free fragment that is
**open**: the sources below, each read in part, give neither a proof nor a refutation, and nothing in the table claims one. No proof
and no refutation for Lean was located as of 2026-12-22, searched in theoremsearch (two informal phrasings), LeanExplore (one),
the open web (one query) and GitHub code search in Lean (one query, `"unique choice" "excluded middle" language:Lean`). That query
returned four files; each was read, and none proves or refutes that excluded middle gives unique choice.

* A neighbouring question, open for Lean: dbccpage/omega_codex at `ee60c403`, item OWE-200 (`dag/derivations/01_pregenesis/owe_200_readme.md`), asks which of
  excluded middle, its weak form, Boolean comprehension, unique choice into `Bool` and unique choice Lean proves from
  `propext` and `Quot.sound`: "The five unrestricted verdicts remain open." It asks for proofs outright, not from EM. The link: a
  proof of unique choice there would answer the question here yes, and a proof that EM does not give unique choice would show
  that unique choice is not provable there. Its `AssemblyLogic.lean` has, inside one
  interpretation and with excluded middle in the metatheory, the first two true and the last three false (`five_on_terms`).
* For Rocq: M. Baillon, Y. Forster, D. Kirst, A. Mahboubi and P.-M. Pédrot, "Not Choosing Is Still a Choice", FSCD 2026,
  LIPIcs 378, 5:1-5:23, doi:10.4230/LIPIcs.FSCD.2026.5, § 11 ("Future work and open questions"), p. 5:18, states an interest in
  consistency proofs, for minimal or full CIC, of two lists of principles, one with both excluded middle and Church's thesis. By its Fact 30, p. 5:12,
  excluded middle and unique choice, each for Π⁰₁ predicates on ℕ, refute Church's thesis.
* Proved for another type theory: M. Contente and M. E. Maietti, arXiv:2407.04161v4, Cor 6.8, p. 18: the classical versions of
  both levels of the Minimalist Foundation do not validate unique choice from ℕ to ℕ.
* Fails in a model: M. E. Maietti, F. Pasquali and G. Rosolini, Log. Methods Comput. Sci. 15(2:21) (2019), arXiv:1802.06400,
  p. 21:2 and Remark 4.11, p. 21:17: in the logic of strong subobjects of assemblies, which is boolean, unique choice fails, on
  the natural numbers too. It is a categorical logic, not presented there as a model of CIC or of Lean.
* A caution: M. Carneiro, arXiv:2609.23143v1, abstract and Thm 1.1, p. 2: in Lean's type theory with no axioms, excluded middle
  proves the consistency of ZF, by large elimination of the accessibility predicate. So "propositions do not eliminate into
  types" is not by itself an argument that excluded middle yields no functions there.

## One instance under double negation

`Statement:` what is proved, case by case. "One instance" fixes the data of the case. For a case not listed, nothing is claimed.

* The instance holds under ¬¬: case 6 (`notNot_loopDeadEnds_same`), case 7 (`notNot_machine_trichotomy`), case 8 for
  `exists_startBit_iff` (`notNot_startBit`), case 9 (`notNot_three_of_not_runClose`), case 10 (`notNot_flipLoops_flipLoops`), case 11
  (`notNot_not_acc_iff_cycle`), case 12 (`notNot_orbit_dichotomy`), case 13 at one point (`notNot_bot_or_top`), and case 15's stopping
  step (`PerCarrier.nnStop_of_wf`).
* The instance at `Prop` under ¬¬ is ¬¬EM: case 3 (`notNot_cutPiece_prop_iff`), and case 13's conclusion for all points at once
  (`notNot_two_points_prop_iff`).
* The instance at one motion on `Prop` under ¬¬ is ¬¬ of the choice fragment: case 4 (`notNot_registeredDecidable_prop_iff`).

## Prior art

Cited, not claimed. No formalization below was type-checked here.

**The method.** Sorting theorems by a logical principle, a function existence principle, or both is constructive reverse
mathematics: H. Ishihara, "Reverse Mathematics in Bishop's Constructive Mathematics", Philosophia Scientiæ CS 6 (2006), p. 44, "by
logical principles, function existence axioms and their combinations". The FSCD paper above gives "an atlas" of
such results (p. 5:4), over a base that does not prove unique choice, mechanised in Rocq; among them EM ∧ AC! is the price of a left inverse for
every injection from an inhabited type (Fact 32, p. 5:13, with proof irrelevance) and of a computational Cantor-Bernstein
theorem (Fact 37, p. 5:14, with function extensionality and proof irrelevance). In Lean, dbccpage/omega_codex has such prices; its files, and what
they contain of the two data rows, are in `ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations". Also in Lean,
the-omega-institute/omegamath at `93d7f72bbe69bc9efd3998a77985b37d11b93285`, `src/OmegaChecks/InitInventory/Logic.lean`,
`EmbeddingRange.existsIff`: a left inverse for every injection from a nonempty type, over types in `Type`, iff excluded middle and
unique choice, the latter as a section of every family of inhabited subsingletons (`UniqueSections`). It is the Lean counterpart
of Fact 32.

**Case 1: the programme it joins.** That comparability of well-orders costs a function existence principle is known.
* T. Kihara, A. Marcone and A. Pauly, "Searching for an analogue of ATR₀ in the Weihrauch lattice", arXiv:1812.01549v2, Theorem 5.5,
  p. 17 (Definitions 5.1 and 5.2, p. 16): comparability of countable well-orderings is strongly Weihrauch equivalent to unique
  choice on Baire space. Their problem returns the embedding onto an initial segment.
* The background in reverse mathematics, read in J. L. Hirst, "A survey of the reverse mathematics of ordinal arithmetic", Theorem 4,
  p. 3: over RCA₀, comparability of countable well orderings by a map onto an initial segment is equivalent to ATR₀. Hirst credits
  the announcement to Friedman and points to Simpson's book, Theorem V.6.8, for the result; neither was read here.
* Related: J. L. Goh, arXiv:1905.06868v1, Corollary 6.4, p. 22, has the same Weihrauch degree when an order-preserving embedding
  suffices; S. Sanders, arXiv:2602.06728, Theorem 2.7, p. 10, prices comparability of certain well-orderings on sets of reals in
  higher-order reverse mathematics. Each read in part.
* In Agda: MPhoenix1/synthetic-proof-theory at `a2f1f97c32bcf5d72840340c4a5cbb00adc9cad8`,
  `src/SPT/Cubical/OrdinalGeometry/Arithmetic/Comparison/Strength.agda`, `comparable` and `trichotomy`: over countable well-orders,
  each presented with an enumeration and a function that compares two of its own points, comparability, as data, is
  the limited principle of omniscience.

`comparable_iff` is a result of that kind in another setting, and differs from Theorem 5.5 as follows. It is in Lean, where
propositions are separate from data. It ranges over all well-orders on a `Type`, not only countable ones. Excluded middle is a
priced item of its own. The function item is `FRRWellOrdered`, on well-ordered domains. The relation is provable equivalence, not
reducibility between problems.

**Case 1: its two arrows.** N. Kraus, F. Nordvall Forsberg and C. Xu, arXiv:2104.02549, have both in homotopy type theory: for their
ordinals, connexity of ≤ is equivalent to excluded middle (Theorem 1, p. 6; Theorem 38(d) and its last sentence, p. 25). Unique choice
is a theorem there (the FSCD paper, p. 5:3), so theirs is the counterpart of the cell "EM, exact (AC! at every type)". How the
arrow to EM is taken over is at `ZeroParadox/Ordinal/OrdinalChoiceEssential.md`. The arrow from EM has further neighbours.
* In Rocq: D. Kirst and F. Rech, "The Generalised Continuum Hypothesis Implies the Axiom of Choice in Coq", CPP 2021, Lemma 5.5 and
  Thm 5.10, PDF p. 8 (read in part). They compare well-orders from excluded middle, meet the same obstacle ("If we were to
  assume some form of unique choice, we could directly reify R into a function"), and avoid it because their orders live in a
  power type. `Reading:` `sameRank_total_of_em` is their route with the function left out.
* In Lean: google-deepmind/formal-papers at `c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823`,
  `PaperLib/SetTheory/Ordinal/ConstructiveOrdinal/Basic.lean`, `lt_trichotomy_of_excludedMiddle`: excluded middle, as a hypothesis,
  gives trichotomy of isomorphism classes of extensional well-founded orders. The function is built with `Classical.choose` in
  the extensionality field of `preOrdinal`, on which that theorem rests.

`comparable_iff` was not located as of 2026-12-22. Searched: theoremsearch, four informal phrasings and one formal; LeanExplore,
two phrasings; the Reservoir package index; GitHub code search in Lean, Rocq, Agda and Isabelle; and the open web.

**Case 1, compared by a relation.** `sameRank_total_all_iff_em` joins formalized work; that excluded middle is the price of comparing
ordinals, with no map from one to the other asked for, is known.
* robdockins/ordinals at `439e04dcd61241b2cb3b6f26cbf6969633a8c9e9`, in Rocq with a Lean 4 port. `order_total_iff_EM`
  (`Ordinal/Classical.v`; `lean/ConstructiveOrdinals/Classical.lean`): "x ≤ y or y < x", for every two ordinals, iff excluded
  middle. The ordinals are trees and the two orders are propositions defined by recursion. `wf_order_type_simulates`
  (`Ordinal/WellFounded.v`; `lean/ConstructiveOrdinals/WellFounded.lean`): ≤ between the ordinals of two well-founded relations
  iff some total relation simulates the first relation in the second. What differs here: the statement ranges over well-orders on a
  `Type`, not over trees; it matches back and forth, not by one-way simulation; and both its alternatives are weak, where the second
  one there is strict. Neither statement was derived from the other here.
* metamath/set.mm at `86387b870abebc4eba43e872bb622e9b2095eb82`, `iset.mm`, Metamath's intuitionistic database. `exmidontri2or`
  (J. Kingdon, 2024): `EXMID` iff, for all ordinals x and y, x ⊆ y or y ⊆ x. `exmidontri` (the same author and date): `EXMID` iff,
  for all ordinals x and y, x ∈ y or x = y or y ∈ x. One arrow each: `exmidontriim`, from `EXMID` to that trichotomy, given there as
  Lemma 10.4.1 of the HoTT book; `ordtriexmid` (M. Carneiro and J. Kingdon, 2018), from trichotomy to φ ∨ ¬φ; `ordtri2or2exmid`
  (J. Kingdon, 2021), from comparability by ⊆ to φ ∨ ¬φ. An ordinal there is a transitive set of transitive sets (`df-iord`, `df-on`).
  By the comment at `df-exmid`, `EXMID` means that every proposition is decidable if full separation is assumed, and that every
  bounded one is if bounded separation is assumed instead. What differs here, from both equivalences: the statement ranges over
  well-orders on a `Type`, matched by a bisimulation, not over transitive sets. The sets are compared by ⊆ in `exmidontri2or`, whose two
  alternatives are weak, as here, and by ∈ and = in `exmidontri`. `sameRank_total_all_iff_em` was not derived here from either of the
  two, nor either of them from it.
* The arrow from excluded middle, in Lean: M. Carneiro, the paper above, § 2, p. 3, and § 7, p. 9; digama0/ConZF at
  `ac9f5938defe171bcdbef7e5469bc4a489392c17`, `ConZF/Ord.lean`, `IsOrd.trichotomy`. Ordinals are transitive sets of transitive sets, in a
  type of trees compared up to bisimulation, and excluded middle, as a hypothesis, orders them linearly by membership. Kirst and
  Rech's Thm 5.10, above, is this arrow with functions, for orders in a power type.
* The arrow from excluded middle, in Agda: martinescardo/TypeTopology at `c3bb0ec5aff0119279d2520e56c433d705494137`,
  `source/Ordinals/Notions.lagda` (M. Escardó; the proof is dated 11 January 2021 there), `trichotomy`: with function extensionality,
  excluded middle gives trichotomy of every well-order, there a proposition-valued, well-founded, extensional and transitive
  relation. `source/Ordinals/WellOrderingPrinciple.lagda` (M. Escardó, 2022) applies it to the ordinal of ordinals, inside the proof
  of `choice-function-gives-well-ordering`. `source/OrderedTypes/ZornsLemma.lagda` (Kelton OBrien, 2024), `⊲-is-trichotomous`,
  reaches trichotomy of the ordinal of ordinals from excluded middle through the same `trichotomy`, inside a proof of Zorn's lemma. The
  last two modules assume univalence and propositional truncations.
* The arrow from excluded middle, in Rocq: HoTT/Coq-HoTT at `87162471d24cac1e2fbad6c8d0877f8818f86f59`,
  `theories/Sets/Ordinals.v`, `trichotomy_ordinal`: excluded middle gives a < b or a = b or b < a for any two points of one ordinal,
  there a set with a proposition-valued, extensional, well-founded and transitive relation. `Ordinal_is_ordinal`: from propositional
  resizing and univalence, the type of ordinals is itself an ordinal. `Reading:` the first applied to the second gives trichotomy of
  the ordinals; that file does not state the combination.
* An arrow to excluded middle, in Lean: zariuq/MeTTapedia at `adf800a1698f7b77b2258f08e96b78fa3ba36ec1`,
  `lean/mettapedia/Mettapedia/SetTheory/OpenTower/Strength/ClosedLevels.lean`, `em_of_closedRel_trichotomy`: from comparability, by
  membership or equality, of one `ClosedRel` set that has ∅ as a member with every `ClosedRel` set. `ClosedRel`
  (`lean/mettapedia/Mettapedia/SetTheory/OpenTower/InternalTower.lean`) says that a set is transitive and closed under union, power
  set, and those images of its members, under a function on sets, that are subsets of it.
* With functions: the equivalence of Kraus, Nordvall Forsberg and Xu, and the formal-papers theorem, both above.

`SameRank r s a b` says that some bisimulation of `r` and `s` relates the points `a` and `b`. This is pointed bisimilarity:
`pbisimilar` in `Ordinal/Aczel.v`, `PBisimilar` in `lean/ConstructiveOrdinals/Aczel.lean`, of the Dockins development.

The statement `sameRank_total_all_iff_em` itself was not located as of 2026-12-22. Searched: theoremsearch, three informal phrasings and
one formal; LeanExplore, two phrasings; the Reservoir index, two words; GitHub code search in Lean, Agda, Rocq and Isabelle; one
open-web query, which led to the Metamath theorems above; and `exact?` against this corpus and Mathlib. Repositories cited in this
corpus that touch ordinals, well-orders, choice or excluded middle were also searched on that date, at their default branches, by a
text pattern: declarations about totality, trichotomy or comparability, in source files that mention both excluded middle and
ordinals, well-orders, simulations or bisimulations. For dbccpage/omega_codex and isabelle-prover/mirror-afp-devel it was GitHub
code search only. HoTT/Coq-HoTT was not part of the pattern search; the file cited above was read. TypeTopology's `trichotomy` and
`⊲-is-trichotomous`, above, are among what the pattern search returned; the pattern misses a statement worded otherwise.

**Case 5.** Relational choice and the split are standard.
* In Rocq: `RelationalChoice_on` and `fun_choice_iff_rel_choice_and_functional_rel_reification`, in the standard library's
  `theories/Logic/ChoiceFacts.v` (read at `f9dc4743`), and Fact 27, p. 5:12, of the FSCD paper.
  `zermeloAC_iff_relationalChoice_and_uniqueChoice` is that split with Zermelo's form in place of the functional one.
* In Lean: google-deepmind/formal-papers-2024 at `386f845dce130a8604f86e8df99303918c544a9f`,
  `arxiv/2404.18351/Papers/arxiv_2404_18351/MainTheorem.lean`, `dependentChoice_iff_choiceGraph_and_uniqueChoice`: the split for
  families of types. Every family of nonempty types has a section, iff every such family has a total single-valued graph and unique
  choice holds. Here the split is stated without families: a choice function on the inhabited predicates of each type, relations
  between two types, and a choice function on the uniquely satisfied predicates of each type. That is a difference of form; none in strength is claimed.
* In Lean: zwlgzwlg/Logical-Maps at `b14b597811df13d53cbf2413f20af4d5bc245c23`,
  `logical-maps/topics/classicism/lean/Classicism/Results/Records/Choice.lean`. Functional choice from relational choice and plenitude,
  which is unique choice (`relational_choice_and_plenitude_imply_functional_choice_r`), and back
  (`functional_choice_r_implies_relational_choice_r`, from functional choice into `τ → Prop`, and
  `functional_choice_r_implies_plenitude_r`), each at types admitted by that project's type classes. The same file derives a
  transversal for every equivalence relation from relational choice and extensionality
  (`relational_choice_and_extensionality_imply_transversal_choice`), and relational choice from transversals
  (`transversal_choice_r_implies_relational_choice_r`), with excluded middle in both proofs; a neighbour of `exists_subset_bijOn_all_iff_relationalChoice`.
* Excluded middle: Fact 28, p. 5:12, of the FSCD paper: given propositional extensionality, excluded middle is equivalent to
  relational choice into `Bool` from every type. `em_of_relationalChoice` is one direction of it, from the stronger hypothesis of
  relational choice at every pair of types; its argument is `pred_ext_and_rel_choice_imp_EM` in the Rocq standard library's
  `theories/Logic/Diaconescu.v` (read at `f9dc4743`). The predicate form in `relationalChoice_iff_predicates` is, at `Bool`,
  equivalent to the conclusion of `AC_bool_subset_to_bool` there (the `example` after it).
* P. Martin-Löf, "100 years of Zermelo's axiom of choice: what was the problem with it?", Theorem I, p. 6, proves Zermelo's axiom,
  the extensional axiom of choice, the splitting of epimorphisms and unique representatives of equivalence classes equivalent in
  constructive type theory; there the intensional axiom of choice is a theorem, so the relational form is not set apart.

`exists_subset_bijOn_all_iff_relationalChoice` prices a Mathlib lemma, `Set.exists_subset_bijOn`. That phrasing was not seen in
the parts read of `ChoiceFacts.v`, `Diaconescu.v`, the FSCD paper, Martin-Löf's paper and the Logical-Maps file.

**The `NInf` row.** M. H. Escardó, TypeTopology `Taboos/LPO.lagda` (retrieved 2026-10-30): if the canonical map from ℕ + 𝟙 to ℕ∞ is an
equivalence then LPO holds (`ι𝟙-is-equiv-gives-LPO`), and with function extensionality the converse (`LPO-gives-ι𝟙-is-equiv`). LPO there is a
decision, data, so no second item appears.
* With an order: `source/Ordinals/ConvergentSequence.lagda` in the same library (M. Escardó, 2018; read at `604f15d8`), assuming univalence:
  ℕ∞ ⊴ ω + 1, as ordinals, iff LPO (`ℕ∞-⊴-ω+𝟙-gives-LPO`, `LPO-gives-ℕ∞-⊴-ω+𝟙-gives`), and LPO gives an equivalence of the two ordinals
  (`ℕ∞-is-successor₁`). LPO there is the same decision, as data.
* With a bijection in place of an order isomorphism: C. Pradic, arXiv:2507.05028v2, § 1.1, p. 2, remarks that ℕ∞ ≅ ℕ is equivalent
  to LPO. `nnnninfen` in metamath/set.mm at `86387b870abebc4eba43e872bb622e9b2095eb82`, `iset.mm` (J. Kingdon, 2025), proves it as
  equinumerosity of ω and ℕ∞, in set theory, crediting that remark.
* For the restriction in `DecidedSearchChoice`, compare Fact 30 of the FSCD paper, and G. Vafeiadou, "A comparison of minimal systems for
  constructive analysis", arXiv:1808.00383v1, Corollary 3.3, p. 8: over two systems of two-sorted intuitionistic arithmetic, countable
  unique choice is equivalent to quantifier-free countable choice together with a schema, that every decidable predicate on ℕ has a
  characteristic function. `DecidedSearchChoice` asks for a characteristic function of one predicate, on the tapes where it is decided.
  Two neighbours that do not restrict unique choice to decided tapes: `AUC_LPO_SLPO`, in the Rocq code of the FSCD paper
  (inria-cambium/not-choosing-is-still-a-choice at `7bdf6483`, `theories/choices.v`), where unique choice from `nat -> bool` into `bool`
  turns LPO into a decision, inhabited; and `uniqueChoiceBool_iff_decided_readout`, in dbccpage/omega_codex at `ee60c403`,
  `fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean`, where unique choice into `Bool` holds iff one function to `Bool` reads off
  every decided proposition.

**"Every type that is not finite has a point".** Two neighbours of `nonempty_of_not_finite_all_iff_em`. H. Diener, *Constructive Reverse
Mathematics*, arXiv:1804.05495v3, Proposition 1.1.1, p. 10: excluded middle iff every subset of {0} that is not empty is inhabited.
`exmidn0m` in `iset.mm` (J. Kingdon, 2023), at the metamath/set.mm commit cited above for `nnnninfen`: `EXMID` iff every set is empty or inhabited. The hypothesis here
is "not finite", and the statement ranges over types, not sets.
