# Choice and the framework: the long form of the choice index

Long form of `ZeroParadox/Category/ChoiceCannotBe.lean`. A § number not attached to another
document's name refers to that file.

## Formal Overview (AI-assisted)

**How this index differs from the other `*CannotBe` indexes.** Those index the framework's OWN objects and
faces — the bottom role ⊥, the snap, ε₀, computation. `Classical.choice` is **not** a framework object. It
is an ambient axiom of Lean's kernel, present whether or not this project exists. So `ChoiceCannotBe.lean`
indexes something different: **the framework's relationship to choice** — where choice is provably not
needed, what choice must not be confused with, and what is actually established about it here. Nothing below
should be read as the framework claiming choice as one of its constructions, or as a claim about choice in
general.

### The headline fence — read this before anything else

`Statement:` CARRIER. On every one-point compactification `OnePoint X` of an inhabited `X`, given a point
`x₀ : X`, a selector constant on the pole orbit of `x₀` exists with no axioms (`chart_selection_is_freeG`,
which takes `x₀` as an argument, so empty `X` is not covered); one selector for every inhabited predicate
on `Bool` is, by definition, the choice fragment (`uniformChartSelection_iff_choiceFragment`).

The ordinary English word "choice" — an act of picking, adopting a point of view, selecting a chart —
and the Lean axiom `Classical.choice` are **not the same thing**, and conflating them is this
framework's standing temptation. The literature that separates them:

> **Diaconescu (1975)**: in a topos, the axiom of choice implies excluded middle. **Goodman–Myhill
> (1978, p. 461)** give the analogue in intuitionistic set theory. Diaconescu's theorem is stated as an
> **equivalence** — a coequalizer of two nonintersecting monomorphisms has a section *iff* subobjects
> have complements (p. 176); the choice direction is
> the corollary, "AC implies that every subobject has a complement" (p. 178). The theorem already
> concerns a two-point shape, since such a
> coequalizer has fibres of at most two points; Goodman–Myhill state the restriction explicitly, choice
> "for sets B, C of at most two elements". With unique choice into `Bool`, `ChoiceFragment` and excluded
> middle are inter-derivable (see `ZeroParadox/Category/ExcludedMiddleBridge.lean`, the `example` after
> `em_of_choiceFragment`).
>
> **Lawvere (1964/65)**, the antecedent: his author commentary to *An Elementary Theory of the Category
> of Sets (Long Version) with Commentary* (Reprints in TAC 11, 2005, p. 5) says that among the results
> of the 1965 manuscript "is the fact that the axiom of choice implies classical logic", later proved by
> Diaconescu "under the strong hypothesis that the ambient category is a topos", while the manuscript
> derives the topos property from choice as well. Read in the reprint's commentary only; the
> manuscript's own proof was not checked against that description here.
>
> **Cohen (1963)**, with Fraenkel–Mostowski: *full* AC is strictly stronger than excluded middle. This
> is an independence result about ZF, **not** anything Diaconescu proved — do not attribute it to him.
> The support computation of the second Fraenkel model, without the model and without an
> independence claim: `ZeroParadox/Category/ChoiceSymmetry.lean`.

So *full* choice is strictly stronger than excluded middle, which is in turn strictly stronger than the
constructive base. **The restricted fragment is a different matter, and the distinction matters here.**
`ZeroParadox/Category/ExcludedMiddleBridge.lean`'s `ChoiceFragment` is a choice principle into the
two-element `Bool` — a chooser on every inhabited predicate on `Bool` — so in a topos, which always has
unique choice (E. J. Dubuc and M. Szyld, Tannaka Theory for Topos, arXiv:1510.01775v1, Prop. 1.24,
p. 10), it is *equivalent* to excluded middle (see `ZeroParadox/Category/ExcludedMiddleBridge.lean`,
the `example` after `em_of_choiceFragment`).
In Lean without unique choice, the natural construction of the fragment from excluded middle alone
fails to elaborate, dying at `Decidable (S true)`, and closes under `classical`. **That failure
measures that construction, not the fragment** — a failed elaboration is not a negative result, and a
formal independence claim would need a metatheoretic argument outside Lean (the home file
`ZeroParadox/Category/ExcludedMiddleBridge.lean` states this limit explicitly). `Reading:` a candidate
explanation of the apparent gap between that equivalence and that failed construction is
**Lean's `Prop`/`Type` stratification**, not anything in Diaconescu's theorem. The fragment's chooser
returns data, a `Bool` (`ChoiceFragment`), while `ExcludedMiddle` is `Prop`-valued, and Lean's
stratification does not let `Or` in `Prop` eliminate into `Bool`. A topos also distinguishes its
truth-value object from 1 + 1 (they coincide exactly when it is Boolean); there unique choice holds
(Dubuc and Szyld, cited above), so a decided proposition determines an element of 1 + 1 (this form not
located in a source as of 2026-11-01; searched in topos-theory notes and theses held locally and on the
open web, while the theorem-search and Lean-library queries targeted unique choice, not this form), and
without unique choice the equivalence need not carry over to Lean. Whether the fragment is derivable
from `ExcludedMiddle` in Lean without `Classical.choice` and without a unique-choice hypothesis is not
established here, so this explanation is a candidate, not a finding. The topos-side equivalence of the
fragment with excluded middle, earlier in this paragraph, is Diaconescu's argument; nothing in it is
claimed here. Every evocative reading in the framework's prose — "choice is which way you view the
self-dual split", "reading the pole as the floor is an act of choice" — is a **model** of the
choice-versus-no-choice distinction, never the axiom itself. Where such a reading has been made precise
(`ZeroParadox/Valuation/PoleChartSelection.lean`), the honest result was that the built object **refutes** the naive
form: selection there is free. Excluded middle comes from an assumed principle, one selector for every
inhabited predicate on `Bool` (`em_of_uniformChartSelection`), not from a pole being undecided
(`poleAdmissible_selector`). The same distinction is drawn in
`ZeroParadox/Category/DoubleNegationNucleus.lean` (the double-negation nucleus is the *excluded-middle*
modality, not choice) and `ZeroParadox/Category/ExcludedMiddleBridge.lean` (excluded middle does not make
every Heyting algebra Boolean; the scope is `Prop`).

### No count is recorded here, deliberately

**`ChoiceCannotBe.lean` and this long form state no figure for how many declarations carry
`Classical.choice`, and none should be added
to it.** Three reasons follow, in order of importance.

**A count mixes Mathlib's choice with this framework's.** Many choice footprints traced so far come from
a Mathlib construction — the `Ordinal` order instance and operations (`Ordinal.instLinearOrder`, `nfp`,
`omega0`, `epsilon`; the `Ordinal` type itself measures `[propext, Quot.sound]`), `NONote.repr`, the
recursion-theorem proof, `disjoint_assoc` and `disjoint_left_comm`, arbitrary-type decidability, a `ℚ`
division-ring instance, in one case a single tactic call. **Not all: `ZeroParadox/Category/Lawvere.lean`'s bare `classical` in
`fixedPointFree_of_nontrivial` is the framework's own, and § IV classifies it ESSENTIAL, on the
premise stated there** — the cost is in stating the swap over types **whose equality is not decidable**
(the swap is `if x = b₀ then b₁ else b₀`;
decidable equality is exactly what the § IV escape restores), which is the framework's chosen
generality, not Mathlib's. `ZeroParadox/Die.lean`'s bare `classical`s in
`botCovered_botIntervalTwo_classical`, `Motion.registeredDecidable_of_classical` and
`Motion.selectedTotal_of_classical` (the last also calling `Classical.choose` directly) are the
framework's own as well, and § IV classifies each
ESSENTIAL on the same premise (cases 3 to 5), with a per-instance escape beside each; so is the
`by_cases` in `ZeroParadox/Settheory/HypersetOrder.lean`'s `MemGraph.loopDeadEnds_same_omegaLoop`
(case 6), beside which § IV records no escape, and the `by_cases`, `by_contra` and
`Classical.byContradiction` in the theorems of cases 7 to 13 and 15 (`machine_trichotomy`; the four bit-tape
statements of case 8, `exists_startBit_iff`, `tapeIso_fires_iff`, `exists_first_nonzero` and
`shift_of_not_eventuallyConst`; `Motion.three_of_not_runClose`; `MemGraph.flipLoops_flipLoops`;
`Motion.not_acc_iff_reaches_cycle`; `orbit_dichotomy`; `bot_covBy_top_two`; `descent_lands`); § VI says why
case 14 is not counted. Four of those proofs
also reach `Classical.choice` through library lemmas: `shift_of_not_eventuallyConst` through
`Classical.not_not._simp_2`, declared in `Mathlib.Tactic.Push` as the equation form of Lean core's
`Classical.not_not`, by the proof's `push Not` (an auto-generated name, measured 2026-12-11); `Motion.not_acc_iff_reaches_cycle` through
Mathlib's `Finite.wellFounded_of_trans_of_irrefl`; `orbit_dichotomy` through Mathlib's
`Set.not_subsingleton_iff`, `Set.infinite_of_injective_forall_mem` and `instInfiniteNat`; and
`bot_covBy_top_two` through Mathlib's `eq_or_ne` (`ZeroParadox/AxiomProfile.lean` § 0). So a corpus-wide
total still mixes the two sources and still reads as a property of this project, which is reason enough
not to record one; but it is not true that the framework contributes none.

**It invites precisely the wrong conclusion.** A large choice-carrying fraction reads as "most of this
framework is non-constructive." The load-bearing fact is the opposite and much narrower: **T-SNAP, the
core, is axiom-free** (`t_snap_derived` — no axioms at all, not even `propext`). Beyond it the picture
is mixed and the categories are what matter, not a total: some footprints are *accidental* (a choice-free
re-proof exists — the entries labelled ACCIDENTAL in § I), the footprints of the proofs whose
principles § IV's counted cases reduce to taboos (well-order comparability, spent in `InitialSeg.total`;
`fixedPointFree_of_nontrivial`; `botCovered_botIntervalTwo_classical`;
`Motion.registeredDecidable_of_classical`; `Motion.selectedTotal_of_classical`;
`MemGraph.loopDeadEnds_same_omegaLoop`; and the theorems of cases 7 to 13 and 15), and of the framework's
proofs whose principles its rows without a number reduce, are **ESSENTIAL** on its premise, some are **STATEMENT-CARRIED** (the statement itself carries choice), and others are
**UNCLASSIFIED**, meaning nobody has tried. A count collapses those four into one number and loses the
only distinction that carries information.

**And in practice the number will not stay right.** A figure is true of the build it was measured on and
goes stale as further files land; citing one that is not regenerated at the moment of use is the error,
and a docstring cannot regenerate anything.

What is true, and is what this long form asserts instead (the members are labelled in
`ZeroParadox/Category/ChoiceCannotBe.lean`): **the framework is not choice-free; the core is
(`t_snap_derived`, no axioms at all); footprints are sorted here into four classes — accidental,
essential, statement-carried, unclassified — and § I's ACCIDENTAL entries and § IV name cases in the
first two, § I and § III in the third.** No fraction is given, for the reason stated above.

**A universal negative is the most dangerous sentence shape in a `CannotBe` index:**
the `#check` lines cannot overclaim, but prose quantified over *the whole framework* is falsified by
any single future commit and nothing mechanical notices.
**Write "none located as of <date>", never "none exists."**

**If you want a count, measure it — do not look for one to cite.** `ZeroParadox` files
print footprints with `#print axioms`, most of them in a `PurityCheck` section, and some files print none; a full
build emits one report per `#print axioms` line. A long name wraps the axiom list onto further lines, which the
`with choice` pattern below misses. From the
repository root (PowerShell), as two separate calls:

```
lake build 2>&1 | Out-File -FilePath build.log -Encoding utf8
```
```
$all = Get-Content build.log | Select-String -Pattern "depends on axioms|does not depend on any axioms"
"total:       $($all.Count)"
"with choice: $(($all | Where-Object { $_ -match 'Classical.choice' }).Count)"
"axiom-free:  $(($all | Where-Object { $_ -match 'does not depend' }).Count)"
$f = $all | ForEach-Object { if ($_ -match '(ZeroParadox[/\\][^:]+\.lean)') { $matches[1] } } |
     Sort-Object -Unique
"files:       $($f.Count)"
```

**The build must be a full one.** `lake build` emits `#print axioms` lines only for modules it builds or
replays in that invocation, so a targeted build (`lake build ZeroParadox.Some.Module`) undercounts, and a
count taken before later files were added is stale the moment they land. Re-run the whole snippet at the
moment you cite it.

The counts are of emitted *reports*, so a declaration printed in more than one file is counted once
per report; the total therefore exceeds the number of distinct declarations. Whatever it returns is a
fact about the build you just ran, not a fact to carry anywhere.

**The survey is partial, and that is the honest caveat that matters.** Only some footprints have been
traced to a source and classified; much of the corpus is unexamined. **Not every footprint is
accidental** — § IV counts reductions to taboos (`em_of_wellOrder_comparable`, `wem_of_fixedPointFree`,
`wem_of_botCovered_botIntervalTwo`, `Motion.em_of_registeredDecidable`, `Motion.em_of_selectedData`,
`MemGraph.em_of_loopDeadEnds_same_omegaLoop`, `em_of_machine_trichotomy`, the four Markov reductions
of case 8, `Motion.em_of_three_of_not_runClose`, `MemGraph.em_of_flipLoops_flipLoops`,
`Motion.em_of_not_acc_iff_reaches_cycle`, `wem_of_orbit_dichotomy`, `em_of_bot_covBy_top_two`, `PerCarrier.em_of_descentAt_all`), which make the footprints of the proofs of those principles essential on the premise stated there. For the same
reason no count is recorded above, **do not quantify the examined fraction either**; it moves with every commit.

### Accidental versus essential

* **ACCIDENTAL** — a choice-free re-proof exists. Detected by *re-proving*, which is the only
  demonstration available: `dneg_inf_distrib` (§ I) is the worked example — Mathlib's
  `compl_compl_inf_distrib` reports `Classical.choice`, and the re-proof of its statement `[propext]`.
  `ZeroParadox/Ordinal/SyntacticCollapse.md` records another: a single tactic call was the whole footprint.
* **ESSENTIAL** — the PRINCIPLE (the theorem's statement, not one proof of it) implies a constructive
  taboo by a choice-free reduction, and so has no choice-free proof GIVEN that the taboo is not derivable
  without choice. A taboo here is a principle not provable over an intuitionistic base: excluded middle;
  a choice fragment, which implies it (`em_of_choiceFragment`); or a strictly weaker one such as weak
  excluded middle, which excluded middle implies (`wem_of_excludedMiddle`) and which does not imply
  excluded middle intuitionistically (Jankov 1968, "The calculus of the weak law of excluded middle",
  Math. USSR-Izv. 2(5) 997-1004; checked through a secondary source, not read); or Markov's
  principle, which the limited principle of omniscience implies (`markovPrinciple_of_lpo`,
  `ZeroParadox/Category/LawvereTaboo.lean` § V; § II's ladder) and which is not provable
  intuitionistically: "there is a Kripke Model showing that MP is not constructively derivable"
  (D. Bridges, E. Palmgren and H. Ishihara, "Constructive Mathematics", Stanford Encyclopedia of
  Philosophy, revision of 2022-08-25, § 2, citing Bridges and Richman 1987, pp. 137-138, not read).
  Lean's choice-free
  fragment is not plain intuitionistic logic, so the § IV premise is what carries that non-provability
  over to it. Reaching a weaker taboo is a weaker implication and needs a stronger premise. **Cases,
  and the premise, are in § IV** (its rows without a number that reduce the principle of a framework proof, and `em_of_wellOrder_comparable`, `wem_of_fixedPointFree`,
  `wem_of_botCovered_botIntervalTwo`, `Motion.em_of_registeredDecidable`, `Motion.em_of_selectedData`,
  `MemGraph.em_of_loopDeadEnds_same_omegaLoop`, `em_of_machine_trichotomy`, the four Markov reductions of case 8, `Motion.em_of_three_of_not_runClose`, `MemGraph.em_of_flipLoops_flipLoops`, `Motion.em_of_not_acc_iff_reaches_cycle`, `wem_of_orbit_dichotomy`, `em_of_bot_covBy_top_two`, `PerCarrier.em_of_descentAt_all`). Detected by *reducing* — deriving a taboo from the
  principle — which is the mirror image of the accidental test: accidental is shown by re-proving
  without choice, essential by showing that re-proving without choice would prove a taboo. Note this is
  a statement about the PRINCIPLE, not about any one proof of it: `#print axioms` on a proof reports that
  proof's footprint and can never witness the principle's necessity, which is exactly why the essential
  side needs a reduction instead of a measurement.
* **STATEMENT-CARRIED** — the statement's own type carries `Classical.choice`: a theorem that only
  assumes the statement and proves `True` already reports it (the statement control). No proof can
  remove it, so neither ACCIDENTAL nor ESSENTIAL can be asked of it. What can be asked is whether a
  restatement, on a carrier whose statements are choice-free, holds without choice. Detected by the
  statement control; members are listed in § I/§ III of `ZeroParadox/Category/ChoiceCannotBe.lean`
  where measured there, and otherwise in the file that measures them: `decoration_unique` carries it
  through its `[Fintype V]` binder under the instances the pinned Mathlib supplies, with its statement
  controls in the `DecorationUniverse` `[ZP-CUSTOM]` line of `ZeroParadox/Settheory/APG.lean` (ZP-J AFA
  Addendum, Section V). Membership is relative to those instances (§ III, STATEMENT-CARRIED IS
  INSTANCE-RELATIVE).

"The statement" in STATEMENT-CARRIED is the term as written, which is what the statement control
measures; a definitionally equal respelling whose own statement is choice-free is a restatement in
the bin's sense (example: `le_total` on `Ordinal.{0}` versus its respelling over the bare `le`
relation, `ZeroParadox/Ordinal/OrdinalChoiceEssential.md`).

The same split between a statement's and a proof's reach of `Classical.choice` is drawn across Mathlib
by V. Gonzalez, "Where Formal Libraries Spend Their Axioms", Zenodo 2026, doi:10.5281/zenodo.21769846
(page numbers from v1.0.3, doi:10.5281/zenodo.21866855), § 4 (p. 8) and § 8 (p. 14): a theorem whose
statement mentions something choice-dependent "cannot be made choice-free however it is proved" (cited, not claimed).
This long form states the same split for its own statements in its own voice: STATEMENT-CARRIED
above ("No proof can remove it").

Prior art for the distinction and its methods: constructive reverse mathematics, which classifies
theorems ("to classify [over intuitionistic logic] various theorems … by logical principles") and whose
taboo direction (a theorem
implying a constructively dubious principle) is the essential test above. Overview read: Hannes Diener,
*Constructive Reverse Mathematics*, arXiv:1804.05495v3 (2020), pp. 4-6, which quotes that aim from
Hajime Ishihara, *Reverse mathematics in Bishop's constructive mathematics*, Philosophia Scientiæ
CS 6 (2006) 43-59 (named there; retrieved 2026-10-07 and read for § "Per-carrier calibrations" below). Joint chapter: Hannes Diener and Hajime Ishihara,
*Bishop-Style Constructive Reverse Mathematics*, in *Handbook of Computability and Complexity in
Analysis*, Theory and Applications of Computability (Springer, 2021) 347-365,
doi:10.1007/978-3-030-59234-9_10 (bibliographic record checked at Crossref 2026-10-04; text not
retrieved).
These are cited, not claimed.

### Per-carrier calibrations

`ZeroParadox/Category/ChoiceCannotBe.lean` § VII points at `ZeroParadox/Category/ChoicePerCarrier.lean`, which states
§ IV cases at ONE carrier and compares each with an operator at that carrier. The organization is this project's;
the method is not, nor are the operators credited below. Some operators are defined in that file with no source
cited, `SelectorAt` (case 5) and `PartialThird` (case 9) among them. A related programme is M. H. Escardó, "Infinite sets that satisfy
the principle of omniscience in any variety of constructive mathematics", J. Symbolic Logic 78(3) (2013), § 1 and
Lemma 2.2 (numbering of the author's preprint, pp. 1 and 3): omniscience of one set `X`, which for `X = ℕ` is the limited
principle of omniscience. Per-type definitions of omniscience principles are formalized in agda/cubical at `374ed762`
(`Cubical/Axiom/Omniscience.agda`: `LPO A`, `WLPO A`) and agda-unimath at `6ccc9c78`
(`foundation.principle-of-omniscience`: `is-omniscient`; `logic.markovian-types`: `is-markovian`); read, not
type-checked. Per-point decided equality is Escardó's isolated point ("Compact totally separated types",
arXiv:2609.10447v3, Def 3.2, p. 14; Ex 3.3(5): the point ∞ of ℕ∞ is isolated iff WLPO). Restricting a principle to a
formula class is H. Diener, *Constructive Reverse Mathematics*, arXiv:1804.05495v3, § 8.6, Prop 8.6.1. The
counter-carriers built from a proposition follow the taboo-carrier method of T. de Jong, TypeTopology
`Ordinals/Taboos.lagda` at `c3bb0ec5` (read, not type-checked). These are cited, not claimed.

Lean developments located beside the table below (read, not type-checked; cited, not claimed).

dbccpage/omega_codex at `ee60c4034a970c9988065dfabeaf165e56e47adc`, `fm/lean/Math/WitnessedDifference/`, has the data-axis row.
`LocatedCellPrices.lean`: a Boolean characteristic function for every predicate on every `Type` is excluded middle together
with unique choice into `Bool` (`boolComp_iff`), and for every negated predicate it is weak excluded middle together with
unique choice into `Bool` (`negBoolComp_iff`). These are `decAll_iff_em_and_ucBool` and `decNotAll_iff_wem_and_ucBool` here, by
the two `example`s after the second and `ucAt_iff_frr`. `ChoicePrinciplePrices.lean`: a Boolean characteristic function for every pointwise decided
predicate is unique choice into `Bool` (`partialTests_iff_uniqueChoiceBool`; compare `ucBool_iff_decidedChoice_all`), and choice
over `Fin n` holds with no hypothesis (`fin_total_rel_has_selector`). The two files also have equivalences at one type, among them
`edge_located_iff` and `pointed_initial_iff_decidableEq`.

johnny-shaman/Sign at `3abcd34511542f7c65ac0ac2af03c2568f9fb74b`, `formal/lean/SignMath/Sorting.lean`. At one arbitrary pointed type it
has one operator, equality with the base point decided (`DecidesPoint`), equivalent to surjectivity of a comparison map
(`canon_surjective_iff`) and to a presentation as `Option X` (`decidesPoint_iff_plus`). Over every pointed type in `Type` that
operator is excluded middle (`lem_iff_decidesPoint`), and its weak form weak excluded middle (`wlem_iff`). On a quotient of
`Bool` built from a proposition `P` it is `P ∨ ¬ P` (`decidesPoint_AP_iff`), and so is a section of the quotient map
(`section_AP_iff`). A later section of the file derives the limited principle of omniscience and its weak form, as data,
from sorting functions on delayed values, and conversely (from the weak form, on a finite type with decidable equality).

the-omega-institute/omegamath at `93d7f72bbe69bc9efd3998a77985b37d11b93285`, `src/OmegaChecks/InitInventory/`.
`Conditional.lean` pairs many declarations of Lean's `Init` library with a principle each gives under a stated condition,
excluded middle and its weak form among the principles. Among the equivalences stated at one arbitrary carrier: at a field,
`a⁻¹ = 0 ∨ a * a⁻¹ = 1` for every `a` is equivalent to decided equality (`inverseBranchesIffEquality`,
`FieldNormalization.lean`); at a chain-complete order, closure of the admissible predicates under `∨` is equivalent to
`BinaryUpperBounds` (`orIffUpperBounds`, `Order.lean`). That a zero product has a zero factor,
assumed over every field on a `Type`, gives `¬¬ P → P` (`productZero`), at a field built from `P` given `¬¬ P` (`quotientField`).

A table that sets different theorems of one development each against its own operator at one carrier, and sorts the
counter-carriers into the two kinds below, was not located as of 2026-12-21, the files named above included. Searched: theoremsearch, informal and formal; LeanExplore; the
Reservoir package index; GitHub code search in Lean, Agda, Rocq and Isabelle; and the sources of
jonwashburn/actual-mathematics-public, Eloitor/Constructive-Analysis-in-Lean, MPhoenix1/synthetic-proof-theory,
uds-psl/coq-synthetic-computability and zariuq/MeTTapedia. The full sources of TypeTopology, agda-unimath and agda/cubical,
at the commits named here, were grepped for the omniscience principles, Markov's principle, weak decidability, weak
excluded middle and `¬¬`-stability; the matching lines were read, not every file, and two agda-unimath listings only in part.

**The split of a decider.** `dec_iff_weak_and_stable`: `q ∨ ¬ q` iff `q` is weakly decidable (`¬ q ∨ ¬¬ q`) and
`¬¬`-stable (`¬¬ q → q`). TypeTopology at `c3bb0ec5`, `UF/NotNotStablePropositions.lagda`, has decidable gives stable
(`decidable-types-are-¬¬-stable`, M. H. Escardó) and weakly decidable with stable gives decidable
(`¬¬-stable-weakly-decidable-types-are-decidable`, F. Bakke); read, not type-checked. The remaining leg, decidable gives
weakly decidable, is `decidable-types-are-closed-under-negations` (`NotionsOfDecidability/Decidable.lagda`, same commit).
At one tape, the split is `lpoAt_iff_decBot_and_mpAt`: the limited principle of
omniscience there is decided equality with ⊥ of `ℕ → Bool` plus Markov's principle there. The proof of Lemma 1 of
J. R. Moschovakis, "Note on Π⁰ₙ₊₁-LEM, Σ⁰ₙ₊₁-LEM and Σ⁰ₙ₊₁-DNE", arXiv:1807.10472v1, p. 1, displays the right-to-left
half for one formula `R`, and uses that decidable predicates are `¬¬`-stable; it does not state the leg from the limited
principle to the weak one. The uniform form is H. Ishihara 2006, § 6 Prop 10 item 1, p. 53, an equivalence; its
right-to-left half is `lpo_of_wlpo_of_markovPrinciple` and its two left-to-right halves `wlpo_of_lpo` and
`markovPrinciple_of_lpo` (`ZeroParadox/Category/LawvereTaboo.lean` § V); Sign's `Sorting.lean`, above, has it as
`lpo_iff_wlpo_mp`. That Markov's principle does not give the limited
principle uniformly is Diener § 7.1, the diagram on p. 101 (RUSS satisfies MP and ¬LPO; cited, not claimed);
`uniform_mp_to_lpo_iff` locates the missing piece at decided equality with ⊥ of `ℕ → Bool`.

| § IV case | at one carrier, the statement is | operator | status | pointer |
|---|---|---|---|---|
| 1 | comparability with the one-point order `Pt` | subsingleton or a minimal element | exact against `Pt` | `comparable_pt_carrier_iff`, `comparablePt_iff_em` |
| 2 | a map with no fixed point on `Glue p` | apartness of the glued point | exact at `Glue p` | `fpf_glue_iff`, `fpf_glue_iff_apart` |
| 3 | a cover of the order's ⊥ gives a two-point first interval | a cover of the order's ⊥ gives one with equality to both endpoints decided on its interval | exact | `cutPiece_carrier_iff` |
| 4 | a decision of definedness on every motion | carrier-indexed choice, plus excluded middle if the carrier has a point | exact; at `Empty` it holds outright (the `example` after the second pointer) | `registeredDecidable_carrier_iff`, `registeredDecidable_carrier_iff_em_and` |
| 5 | a data selector of OVER on every motion | `SelectorAt` | exact to `SelectorAt`; see open items | `selectedData_carrier_iff` |
| 6 | `loopDeadEnds A` is `Same` as `omegaLoop` | "has a member" decided on the reachable part | exact | `loopDeadEnds_same_omegaLoop_carrier_iff` |
| 7 | the machine trichotomy | decided equality | exact (§ VI) | `machine_trichotomy_carrier_iff` |
| 8, `exists_startBit_iff` | the statement at a tape `w` | Markov's principle at `w` | exact | `startBit_tape_iff` |
| 8, `tapeIso_fires_iff` and `exists_first_nonzero` | the statement at a point `y` of `End` | Markov's principle at the tape `tapeIso y` | exact | `tapeIso_fires_at_iff`, `first_nonzero_at_iff` |
| 8, `shift_of_not_eventuallyConst` | the statement at the transformed tape `firedOdd r` | Markov's principle at `r` | exact there | `shift_transform_iff` |
| 9 | case 9 over every motion on `α`, `RunCloseThree α` | implied by `¬¬`-stability of `Three α`; implies `PartialThird α` | one way each; exact at `Bool ⊕ PLift q`, where it is `¬¬ q → q` | `runCloseThree_of_dne_three`, `partialThird_of_runCloseThree`, `runCloseThree_sumPLift_iff` |
| 10 | `flipLoops` is an involution | `¬¬`-stability of `SoleSelf`, decided at self-members | exact | `flipLoops_flipLoops_carrier_iff` |
| 11 | on a finite carrier, not accessible iff a cycle below | `¬¬`-stability of `CycleBelow` | exact per relation and point | `not_acc_iff_nn_cycleBelow`, `s11_iff_stable` |
| 12 | an invariant set is a subsingleton or infinite | for each admissible map, equality with its fixed point decided, and a subsingleton carrier or weak excluded middle | exact | `d12At_iff`, `d12_iff`; as a decided "is a subsingleton", `d12_iff_decided_subsingleton` |
| 13 | under `⊥ ⋖ ⊤` in `β`, every point of `β` is ⊥ or ⊤ | decided equality | exact, no axioms | `two_iff_decEq`, `b13_iff_decEq` |
| 15 | `descent_lands`'s conclusion at one order | a stopping step; on a well-founded order, Markov's principle along orbits | exact | `descentAt_iff_orbitStab`, `orbitStab_iff_orbitMP` |
| data axis | a decision of every proposition | excluded middle plus unique choice into `Bool` | exact; in omega_codex, above | `decAll_iff_em_and_ucBool`, `ucBool_iff_decidedChoice_all` |

"Admissible" in row 12 is `Admissible`. "Unique choice into `Bool`" is `UCAt Bool`, the truncation of the data `UCData Bool`,
and the data form is the one `fixedPointFree_all_iff_wem_of_uniqueChoice` takes as its hypothesis; it is not `UCBool` of
`ZeroParadox/Category/ChoiceCantorTopology.lean`, which is uniform continuity. The standard name of its relational form
(`FRR`, `ucAt_iff_frr`) is functional relation reification (`FunctionalRelReification_on` in the Rocq standard library's
`theories/Logic/ChoiceFacts.v`, read at `f9dc4743`). The right-to-left half of the data-axis row concludes `DecAll`, the
truncation of the conclusion `forall P:Prop, {P} + {~ P}` of that file's `constructive_definite_descr_excluded_middle`, from
excluded middle, which that theorem assumes too, and definite description at `Bool`, truncated, where that theorem assumes
it at every type, as data; the file credits the idea of its proof to Chicli, Pottier and Simpson, and the citation
is at the last `Reading:` of § II of `ZeroParadox/Category/ExcludedMiddleBridge.lean`.

**Case 12, at one map.** `d12At_iff` puts no hypothesis on the equality of the carrier, and
`d12At_iff_of_eventuallyPeriodic` has the same equivalence for a map that need not be one-to-one, with a fixed point and no
other eventually periodic point. The device that gives the weak-excluded-middle part of its forward half, a set defined with a
proposition, is standard (Diener, *Constructive Reverse Mathematics*, arXiv:1804.05495v3, proof of Prop 1.1.1, p. 11); the decided
equality comes from an orbit instead (`decided_and_of_d12At`). Neighbours, cited, not claimed:
* zariuq/MeTTapedia at `adf800a1698f7b77b2258f08e96b78fa3ba36ec1`,
  `lean/mettapedia/Mettapedia/OSLF/NativeTypes/GeneratedLogic/SetMembershipExcludedMiddle.lean` (read, not type-checked):
  `emptyOrNonEmpty_weakMiddle_proofTerms`, at each hereditary term with a member (`IsHF`), the sentence that every split of the set
  has a first part that is empty or not empty and weak excluded middle imply each other, by derivations inside a set theory. There
  is no map there, and the question is "empty", not "subsingleton".
* P. Aczel, B. van den Berg, J. Granström and P. Schuster, "Are there enough injective sets?", arXiv:1111.5180v1, Lemma 6,
  pp. 4-5: in constructive set theory, an injective set with one element to which equality is decided and a second, different
  element gives weak excluded middle for restricted formulas. Theorem 8, p. 5, makes it an equivalence: that principle holds iff
  there is a discrete injective set with at least 2 elements. There it is the set that is injective, in the sense of extending
  maps into it, and no map of the set to itself is given.
* T. de Jong, arXiv:2106.05064v5, Prop 22, p. 7: in a nontrivial pointed dcpo, if equality with the least element is decidable then weak
  excluded middle follows.
* T. de Jong and M. H. Escardó, arXiv:2102.08812v5, Thm 37, p. 10: for a universe 𝓥, there is a nontrivial locally
  small `δ_𝓥`-complete poset with decidable equality iff weak excluded middle in 𝓥 holds.

Neither `d12At_iff` nor `d12At_iff_of_eventuallyPeriodic` was located outside this project as of 2026-12-22, searched in Mathlib (`exact?` included),
theoremsearch, LeanExplore, the Reservoir index, GitHub code search in Lean, Agda, Rocq and Isabelle, Metamath's `iset.mm`, the open web, and the citations
of the nearest papers.

**Case 15, uniformly.** Over every partial order on a `Type` whose `<` is well-founded, each of these is excluded middle:
`descent_lands`'s conclusion (`descentAt_all_iff_em`); its stopping step (`orbitStab_all_iff_em`); and the chain condition
`DescendingHalts`, that every descending sequence has a term equal to its successor (`descendingHalts_all_iff_em`).
Double-negated, the stopping step holds on each such order with no axioms (`nnStop_of_wf`). The order dual,
`climb_lands_of_wfGT`'s conclusion where `>` is well-founded, is excluded middle too (`climbAt_all_iff_em`).

The chain condition, and its gap from well-foundedness, belong to the constructive literature on Noetherian orders; cited,
not claimed.
* `DescendingHalts` is the condition defining the Richman-Seidenberg class: H. Perdry and P. Schuster, "Constructing
  Gröbner bases for Noetherian rings", Math. Struct. Comput. Sci. 24(2) (2014), doi:10.1017/s0960129513000509, § 1.1,
  p. 4 of the accepted manuscript, which takes every partial order to be decidable; p. 2 credits the condition to Richman
  1974 and Seidenberg 1974, neither retrieved here.
* Well-foundedness of `<` is, up to order dual, the Martin-Löf Noetherian condition of G. Buriola, *Proof-Theoretical
  Aspects of Well Quasi-Orders and Phase Transitions in Arithmetical Provability* (PhD thesis, University of Trento, 2024),
  § 3.2.1, Def 3.6, pp. 67-68. The thesis says there that it implies the Richman-Seidenberg condition "only in the case that
  equality of comparable elements is decidable" (p. 68), and Thm 3.1 (pp. 68-69) has the implication in that case;
  `descendingHalts_of_decEqComparable` is that implication, up to order dual.
* I. Blechschmidt, arXiv:2111.03685, § 3.9, p. 34: a weakly descending sequence of naturals intuitionistically has a term
  equal to its successor, while its being eventually constant is the limited principle of omniscience.
* For rings whose finitely generated ideals have decided membership the implication is
  `strongly_discrete__ML_RS_noetherian` in Rocq (`theories/noetherian_alt.v` of DmxLarchey/Hilbert-Basis-Theorem at
  `4a3e96e0`; read, not type-checked).
* A neighbour, not the same statement: § 4.1 of `theories/Logic/ClassicalFacts.v` in the Rocq standard library at `831c10c4`
  (read, not type-checked) proves that every inhabited predicate on `ℕ` having a least element is equivalent to excluded middle
  (`unrestricted_minimization_entails_excluded_middle`, `excluded_middle_entails_unrestricted_minimization`).

The equivalences with excluded middle over every such order were not located as of 2026-12-21, searched in those sources, in
theoremsearch, LeanExplore and the Reservoir index, and by GitHub code search in Lean, Agda, Rocq and Isabelle.

**Stability of fixedness, and independence of premise.** `Q2Principle` says that on a well-founded order `¬¬`-stability of
fixedness gives the stopping step. It is independence of premise over `ℕ` for a negated premise, restricted to a matrix that
is `¬¬`-stable and passes from `n` to `n + 1` (`q2Principle_iff_ipNegStable`). Cited, not claimed: independence of premise
for a negated premise is a scheme over Heyting arithmetic, underivable there although the corresponding rule is admissible
(J. van Oosten, "Realizability and Independence of Premiss", note, 2004, p. 1), and T. Nemoto and M. Rathjen,
arXiv:1911.08027v1, Thm 1.3(i), p. 2, prove the rule for finite types over `ℕ` in intuitionistic set theories. With neither premise nor matrix restricted,
independence of premise is `IndependenceOfGeneralPremises` in the Rocq standard library (`theories/Logic/ClassicalFacts.v` at
`831c10c4`), stated there for an inhabited type; Y. Forster, arXiv:2009.00416v2, Lemma 40, p. 11, derives the limited
principle of omniscience from Markov's principle and that unrestricted form at `ℕ`.
Neither the equivalence nor a name for the restriction on the matrix was located as of 2026-12-21, searched in theoremsearch
(three phrasings, one formal), LeanExplore (one phrasing), GitHub code search in Lean, Agda, Rocq and Isabelle, and the open
web (two queries).

**Counter-carriers**, of two kinds.
* NOT SUFFICIENT: the expected operator holds and the case still costs a taboo.
  * Decided equality holds and does not suffice: every inhabited finite carrier, `Unit` included, for case 11
    (`s11Carrier_iff_em`); `Option ℕ` for case 12 (`optionNat_decEq_and_d12_iff_wem`); `lpoRel c`, whose order is decidable
    too, for case 1 (`lpo_of_comparable`, `lpo_of_decidable_comparable`); `selfQ q`, on `Fin 1`, for cases 6 and 10
    (`loopDeadEnds_selfQ_iff`, `flipLoops_selfQ_iff`); `Bool` for case 4 (`registeredDecidable_bool_iff_em`);
    `Bool ⊕ PLift q` for case 9 (`decEq_sumPLift`, `runCloseThree_sumPLift_iff`).
  * Equality with ⊥ of `NN` alone is decided and does not suffice for case 13 (`nn_decEqBot_and_b13_iff_em`).
  * Decided self-loops do not suffice for case 10: `twoQ q` (`decidedLoops_twoQ`, `wem_instance_of_involution_twoQ`); over
    every graph that implication is weak excluded middle (`decidedLoops_imp_involution_iff_wem`).
  * Well-foundedness and weakly decided fixedness, both given `¬¬ q`, do not suffice for case 15: `QCar q` (`qcar_wf`,
    `wdecFix_qcar`, `orbitStab_qcar_iff`).
* NOT NECESSARY: the case holds outright and the expected operator would be a taboo.
  * Decided equality, for case 2: `Prop × Bool` (`fpf_propBool`, `em_of_decEq_propBool`).
  * "Has a member" decided at every node, for case 6: `unreach q` (`unreach_same`, `decidedMember_unreach_iff`).
  * Decided self-loops, for case 10: `bothQ q` (`flipLoops_bothQ`, `decidedLoops_bothQ_iff`); over every graph that
    implication is excluded middle (`involution_imp_decidedLoops_iff_em`).
  * Decided fixedness, for case 15: `PImp` (`pimp_descentAt`, `em_of_decFix_pimp`).
  * Decided equality, for case 15: `PDisc`, where the case follows by `descentAt_of_decFix` (`pdisc_wf`, `pdisc_decFix`,
    `em_of_decEq_pdisc`).

Of neither kind, since the case costs a taboo there and no expected operator is shown to hold: `Glue p` for case 2
(`fpf_glue_iff`), `Prop` and `Propᵒᵈ` for case 3 (`cutPiece_prop_iff`, `cutPiece_propDual_iff_em`), and the quotient of
`propQuotSetoid q` for case 12 (`em_q_of_d12_propQuot`; for the map `propQuotShift q`, exactly, `d12At_propQuotShift_iff`).

The case-1 witness adapts the proof of KNX arXiv:2104.02549v2, Thm 38, (d) ⇒ LEM, p. 26, already cited at
`ZeroParadox/Ordinal/OrdinalChoiceEssential.md`: they compare `P + P` with `1` for a proposition `P` and reach excluded
middle; `lpoRel c` puts two points at each place where the tape `c` is `true`, and reaches the limited principle.

For case 10 at `selfQ q`, which is `¬¬ q → q` (`flipLoops_selfQ_iff`), a uniform neighbour is M. H. Escardó, TypeTopology
`Higgs/Rigidity.lagda` at `c3bb0ec5` (read, not type-checked; cited, not claimed): an automorphism of `Ω` other than the
identity gives excluded middle (`Ω-automorphism-distinct-from-𝕚𝕕-gives-EM`). That file attributes its main lemma to
D. Higgs and cites P. T. Johnstone (1979) and P. Freyd (1987); neither was read here.
The law of case 10 for two subsets `A` and `B`, either both inhabited, or `A` empty:
`ZeroParadox/Category/ShapeSwap.md`.

**Escapes.** Case 2: one isolated point (`fpf_of_isolated`), taken as data (`Isolated`), so it is compared with
`DecidableEq` and not with the proposition `DecEqP`. Case 3: decided equality on the down-set of one cover
(`cutPiece_of_decided_downset`). Case 15, on a well-founded order: decided fixedness (`orbitStab_of_decFix`), which decided
equality of comparable elements gives (`decFix_of_decEqComparable`). Cases 6 and 10 live on graphs on `Fin n`, where equality
is decided outright and does not suffice (`selfQ q` above), and their escapes decide something else:
`loopDeadEnds_same_omegaLoop_of_decidedMember` (case 6) and `flipLoops_flipLoops_of_decidedSoleSelf` (case 10).

**Case 1, over every pair of well-orders**, is exact: `ChoicePrices.comparable_iff` (`ZeroParadox/Category/ChoicePrices.lean`;
the table of prices, and what is open there: `ZeroParadox/Category/ChoicePrices.md`).

**The self-copy principle, over every infinite `Type`**, is exact: `SelfCopyPrice.scrAll_iff`
(`ZeroParadox/Computability/SelfCopyPrice.lean`; the table, and what is open there: `ZeroParadox/Computability/SelfCopyPrice.md`).

**Open, each with its first unjustified step.** No proof and no refutation of these was located as of 2026-12-21 in this
corpus (`ZeroParadox/**/*.lean` and `*.md`), searched for the names `CutPiece`, `SelectorAt`, `ZermeloAt` and
`PartialThird`, and for theorems taking `ExcludedMiddle` or `WeakExcludedMiddle` as a hypothesis; no search
outside the corpus was run for cases 3, 5 and 9. Case 1 has its own record, inside and outside the corpus, where its item points.
* Case 1, `ExcludedMiddle → WellOrdersComparable`: it is equivalent to `ExcludedMiddle → FRRWellOrdered` (an `example`
  after `ChoicePrices.comparable_iff`), and what is missing is that arrow. The question and its search record are in
  `ZeroParadox/Category/ChoicePrices.md`, at the legend entry "AC! (well-ordered)".
* Case 3, `WeakExcludedMiddle → CutPiece Prop`: it is equivalent to `WeakExcludedMiddle → ¬¬ ExcludedMiddle` (the
  `example` after `cutPiece_prop_iff`), and what is missing is that arrow.
* Case 5, `SelectorAt α → ZermeloAt α` on the original carrier: making selections at different points agree when
  their subsets are equal; `zermeloAt_of_selectedData_shift` gets it only on `(α → Prop) × Option α`.
* Case 9, the exact operator: from `PartialThird α`, an `Or.elim` into `α`.

### What this index does NOT do

It does **not** claim the framework is choice-free — it is not. It does **not** claim any
footprint is provably removable beyond the specific cases actually re-proved. **On the negative side,
for the necessity of a PRINCIPLE, the non-removability results it claims, given § IV's premise, are
reductions to taboos in § IV: the rows it lists after case 15 without a number, and its numbered
cases (`em_of_wellOrder_comparable`,
`wem_of_fixedPointFree`, `wem_of_botCovered_botIntervalTwo`, `Motion.em_of_registeredDecidable`,
`Motion.em_of_selectedData`, `MemGraph.em_of_loopDeadEnds_same_omegaLoop`, `em_of_machine_trichotomy`, the four Markov reductions of case 8, `Motion.em_of_three_of_not_runClose`, `MemGraph.em_of_flipLoops_flipLoops`, `Motion.em_of_not_acc_iff_reaches_cycle`, `wem_of_orbit_dichotomy`, `em_of_bot_covBy_top_two`, `PerCarrier.em_of_descentAt_all`), and none comes from a
measurement**. § IV lists `em_of_covBy_Icc_eq`
beside them and does not count it: its `classical` is Mathlib's rather than written in framework
source, and no framework proof names `CovBy.Icc_eq` (the search is recorded at that site). The numbers in
§ IV are labels, not a count of every essential case; its list is not claimed complete, and § V points at further
reductions. § IV's cases are **reductions**: `#print axioms` on a proof reports **that proof's**
footprint, never **the principle's** necessity. A choice-carrying proof is evidence about how the proof
was written, and nothing more; what § IV does instead is derive a taboo from the principle.
STATEMENT-CARRIED is a different question, decided by measuring the statement (the statement control),
not any proof of it.
