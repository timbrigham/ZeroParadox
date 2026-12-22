# What the choice index's cases cost: the table, prior art and what is open

Ride-along documentation for [`ZeroParadox/Category/ChoicePrices.lean`](ChoicePrices.lean). The Lean file holds the
declarations and a statement per declaration; where the two would overlap, **the Lean is authoritative**. Case
numbers are those of `ZeroParadox/Category/ChoiceCannotBe.lean` § IV; the `NInf` row is from its § III.

## The table

`Statement:` each cell is a theorem named in the last column, or follows from it. Where a price is a conjunction, a
hypothesis that is one conjunct leaves the other (the `example` of § I). "Exact" means that an equivalence is proved.
"Free" means that the column's hypothesis proves the statement. Every type is a `Type`, except in the Kuratowski row.

* EM, WEM: `ExcludedMiddle`, `WeakExcludedMiddle`. MP, LPO: `MarkovPrinciple`, `LPO`.
* AC!: unique choice, at every type (`UniqueChoice`) or into `Bool` only (`UCAt Bool`). The fourth column says which one is
  assumed; where it says neither, none is used.
* AC! (well-ordered): functional relation reification on well-ordered domains (`FRRWellOrdered`).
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
| 8, four statements on bit tapes | MP, exact, each | free | MP, exact, each | the four `example`s of case 8, `markovPrinciple_of_lpo`, `lpo_of_excludedMiddle` |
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
| not one-to-one gives fan-in, on ℕ | MP, exact | free | MP, exact | `exists_fanIn_nat_iff_mp` |
| the same, on every type | EM, exact | free | EM, exact | `exists_fanIn_all_iff_em` |
| Kuratowski-finite heredity | EM, exact | free | EM, exact | `kfinHereditary_all_iff_em` |
| a decision of every proposition, as data | EM ∧ AC! into `Bool`, exact | AC! into `Bool`, exact | EM, exact (AC! into `Bool`) | `PerCarrier.decAll_iff_em_and_ucBool` |
| a decision of every negation, as data | WEM ∧ AC! into `Bool`, exact | AC! into `Bool`, exact | WEM, exact (AC! into `Bool`) | `PerCarrier.decNotAll_iff_wem_and_ucBool` |
| an order isomorphism `NInf ≃o WithTop ℕ` exists | LPO ∧ `DecidedSearchChoice`, exact | `DecidedSearchChoice`, exact | LPO, exact (AC! into `Bool`) | `nonempty_nInf_iso_iff` and the two `example`s after it |

`DecidedSearchChoice` is unique choice into `Bool` restricted to one question, "is this tape `true` somewhere", on the tapes
where that question is decided. Case 14 given unique choice was not worked on.

**Not settled here.** Whether functional relation reification on well-ordered domains gives unique choice at every type: it
is not shown to be weaker, and only the opposite arrow is proved (`frrWellOrdered_of_uniqueChoice`). Whether case 2 gives
anything beyond WEM.

**Two lemmas beside the table.** Excluded middle alone compares any two well-orders by a relation (`sameRank_total_of_em`).
`Reading:` in case 1 the function item is spent on the word "embedding". `Statement:` "every type that is not finite has a point" is EM
(`nonempty_of_not_finite_all_iff_em`); with "infinite" said as "ℕ maps in one-to-one" a point is there with no hypothesis (the
`example` after it).

## Is unique choice really a second item? Open for Lean

A price written EM ∧ AC! has two separate items only if EM does not already give AC!. For Lean's choice-free fragment that is
**open** as of 2026-12-21, as far as located, and nothing in the table claims it. Each source below was read in part.

* Open for Lean: dbccpage/omega_codex at `ee60c403`, item OWE-200 (`dag/derivations/01_pregenesis/owe_200_readme.md`), asks which of
  excluded middle, its weak form, Boolean comprehension, unique choice into `Bool` and unique choice Lean proves from
  `propext` and `Quot.sound`: "The five unrestricted verdicts remain open." Its `AssemblyLogic.lean` has, inside one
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
they contain of the two data rows, are in `ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations".

**Case 1.** The arrow to EM is Kraus, Nordvall Forsberg and Xu, cited at `ZeroParadox/Ordinal/OrdinalChoiceEssential.md`. The
arrow from EM has a neighbour in Rocq: D. Kirst and F. Rech, "The Generalised Continuum Hypothesis Implies the Axiom of
Choice in Coq", CPP 2021, Lemma 5.5 and Thm 5.10, PDF p. 8 (read in part). They compare well-orders from excluded middle, meet
the same obstacle ("If we were to assume some form of unique choice, we could directly reify R into a function"), and avoid
it because their orders live in a power type. `Reading:` `sameRank_total_of_em` is their route with the function left out. The
equivalence `comparable_iff` was not located as of 2026-12-21, searched in theoremsearch (informal phrasings only; some calls
timed out), LeanExplore, GitHub code search in Lean, Agda, Rocq and Isabelle, and the open web.

**Case 5.** Relational choice and the split are standard: `RelationalChoice_on` and
`fun_choice_iff_rel_choice_and_functional_rel_reification` in the Rocq standard library's `theories/Logic/ChoiceFacts.v` (read at
`f9dc4743`), and Fact 27, p. 5:12, of the FSCD paper; `zermeloAC_iff_relationalChoice_and_uniqueChoice` is that split with
Zermelo's form in place of the functional one. The predicate form in `relationalChoice_iff_predicates` is, at `Bool`,
`AC_bool_subset_to_bool` in `theories/Logic/Diaconescu.v`, where `pred_ext_and_rel_choice_imp_EM` is the argument of
`em_of_relationalChoice`. P. Martin-Löf, "100 years of Zermelo's axiom of choice: what was the problem with it?", Theorem I, p. 6,
proves Zermelo's axiom, the extensional axiom of choice, the splitting of epimorphisms and unique representatives of
equivalence classes equivalent in constructive type theory; there the intensional axiom of choice is a theorem, so the
relational form is not set apart. `exists_subset_bijOn_all_iff_relationalChoice` prices a
Mathlib lemma, `Set.exists_subset_bijOn`, by the same principle; none of these three sources lists that phrasing, in the parts read.

**The `NInf` row.** M. H. Escardó, TypeTopology `Taboos/LPO.lagda` (retrieved 2026-10-30): if the canonical map from ℕ + 𝟙 to ℕ∞ is an
equivalence then LPO holds (`ι𝟙-is-equiv-gives-LPO`), and with function extensionality the converse (`LPO-gives-ι𝟙-is-equiv`). LPO there is a
decision, data, so no second item appears. For the restriction in `DecidedSearchChoice`, compare Fact 30 of the FSCD paper.
