# Exchanging two subsets without excluded middle: tables and prior art

Ride-along documentation for [`ZeroParadox/Category/ShapeSwap.lean`](ShapeSwap.lean). The Lean file holds the
declarations and a statement per declaration; where the two would overlap, **the Lean is authoritative**.

`swapCol A B` is the transposition of the subsets `A` and `B` in the powerset of a type `X`. "The law at `E`" is
`UndoesAt A B E`: exchanging twice gives `E` back. EM, WEM, WLPO are `ExcludedMiddle`, `WeakExcludedMiddle`, `WLPO`; each is
a hypothesis, a conclusion or a side of an equivalence, never an axiom used.

## The law at one subset

| shapes | pointer |
|---|---|
| `A`, `B` inhabited | `inv_iff_inhabited` |
| `A` empty | `inv_iff_empty` |
| `∅` and `{b}` on `Fin n`: `flipLoops`, case 10 of `ZeroParadox/Category/ChoiceCannotBe.lean` § IV | `flipCol_same_swapCol` and the `example` deriving `flipCol_flipCol_iff` |
| `∅` and `{y}`, at the step set of a motion | `motion_inv_iff` |

## The law at every subset

`Statement:` each row is an equivalence. Left to right, the law gives the principle; right to left, the principle is assumed and
gives the law.

| shapes | the law at every subset | pointer |
|---|---|---|
| `∅` and an inhabited `B` | EM | `total_empty_iff_em` |
| `{a}` and `{b}`, `a ≠ b` | both points isolated (equality with each is decided), and WEM | `total_singletons_iff` |
| `{a}` and `{b}`, `a ≠ b`, both points assumed isolated | WEM | `total_singletons_iff_wem` |
| `A` with two different points, `B` inhabited and different | EM | `total_twoPoint_iff_em` |
| `∅` and `{0}` in ℕ, at the `Bool`-valued subsets only | WLPO | `decided_nat_iff_wlpo` |

## What an implication at every subset costs

| implication, at every `E` | shapes | principle | pointer |
|---|---|---|---|
| "`E` is `{b}`" is `¬¬`-stable ⇒ the law | `∅`, `{b}`, with a point `c ≠ b` | WEM, exact | `stable_imp_inv_iff_wem` |
| the law ⇒ "`E` is `{b}`" is decided | `∅`, `{b}` | WEM, exact | `inv_imp_dec_iff_wem` |
| the law ⇒ "`E` is `A`" is `¬¬`-stable | inhabited | gives EM | `em_of_inv_imp_stable` |
| the law ⇒ membership in `E` is decided | inhabited, with an inhabited subset different from both | gives EM | `em_of_recover_third` |
| the law ⇒ membership in `E` is decided | `∅` and an inhabited `B`, with an inhabited subset other than `B` | gives EM | `em_of_recover_third_empty` |
| the law ⇒ membership in `E` is decided | `∅` and the full subset of `Unit` | WEM, exact | `recover_unit_iff_wem` |

"Exact": both arrows are proved. "Gives EM": only the arrow to EM is stated.

`Reading:` the two membership rows giving EM say little about the exchange: `em_of_recover`, which proves them, mentions no
exchange, and the control in § VII gets EM from the identity in the same way.

## Two points of a type

| statement | pointer |
|---|---|
| the relational swap of `a ≠ b`, followed by itself, is the identity iff `a` and `b` are isolated | `transposeRel_inv_iff_isolated` |
| for `a ≠ b`, a function that exchanges them, fixes the rest and is an involution makes `a` isolated, over every `Type`: EM, exact | `isolated_of_swapFn_iff_em`, with the witness `isSwapFn_notSet` |
| such a function exists on `Prop` for `True` and `False`: EM, exact | `swapFn_prop_iff_em` |

`Reading:` the first two rows differ in what is given. The relation is defined by cases on equality with `a` and `b`; a
function with the same values need not come from such a definition.

## Prior art

Cited, not claimed. Outside formal sources were read, not type-checked. "Not located" below means as of 2026-12-23,
searched as listed at the end.

**The law at one subset.** The split "is `A`, is `B`, or neither" is known. A. B. Booij, M. H. Escardó, P. L. Lumsdaine and
M. Shulman, arXiv:1701.05617, p. 9, state it for the universe of types and two non-equivalent types, assuming excluded middle,
propositional truncation and function extensionality; UniMath/agda-unimath at
`6ccc9c78`, `foundation/transpositions-isolated-elements.lagda.md`,
`is-in-split-full-subtype-distinct-isolated-elements`, has it for two isolated points. What is added here is the law at one
subset as an equivalence, with no classical principle assumed (`inv_iff_inhabited`, `inv_iff_empty`); that was not located. The case
of `∅` and a singleton on a finite type was already in this corpus (`flipCol_flipCol_iff`).

**One set empty: EM.** The argument is known.
* Booij et al., on maps of the universe to itself. Theorem 16 (p. 12): a left-cancellable map sending the one-point type to the empty
  one gives double-negation elimination, assuming propositional extensionality. Lemma 19 and Theorem 20 (p. 13): a left-cancellable
  map, respectively an automorphism, sending some inhabited type to the empty one gives excluded middle, assuming univalence and
  propositional truncations. Theorem 10 (p. 9) is the other direction, for the empty and one-point types.
* HoTT/Coq-HoTT at `87162471`, `theories/Universes/Automorphisms.v`, `lem_from_aut_type_inhabited_empty`: the automorphism form in
  Rocq, univalence assumed.
* The case split behind this shape is in Metamath: metamath/set.mm at `414fbc0e`, `iset.mm`, `exmidsssnc`: for a set `B`, excluded
  middle iff every subset of `{B}` is `∅` or `{B}`.
* For `X` a point the map is negation on propositions: martinescardo/TypeTopology at `604f15d8`, `Higgs/Rigidity`.
* What is added here: one definable map, for `∅` and an inhabited `B`, without univalence, as an equivalence (`total_empty_iff_em`).

**One set with two points: EM.** Not located.

**Two singletons: isolated points and WEM.** Not located, with the points assumed isolated or not. Known results near it, none of which mentions an exchange:
* nLab, "De Morgan topos": a list of conditions on a topos equivalent to `¬φ ∨ ¬¬φ` for every formula `φ`, among them that every
  `¬¬`-sheaf is decidable.
* T. de Jong, arXiv:2301.12405v8, Theorem 6.2.24 (p. 140): for a universe 𝓥, there is a nontrivial locally small `δ_𝓥`-complete
  poset with decidable equality iff WEM holds in 𝓥. In Lean: google-deepmind/formal-papers-2023 at `b8813007`,
  `arxiv/2301.12405/Papers/arxiv_2301_12405/PredicativityPosets.lean`, `nontrivial_decEq_iff_weakExcludedMiddle`;
  its proof uses `Classical.indefiniteDescription`.
* Booij et al., Theorem 6 (p. 6), assuming function extensionality for functions into the empty type: WEM iff some family of maps
  `X → 2`, one for each type `X` and invariant under equivalence, takes different values at two isolated points `x : X` and `y : Y`.
* T. de Jong, arXiv:2112.14052, Proposition 2.21: deciding equality with the least element of a nontrivial pointed dcpo gives WEM;
  one direction.

This null is weaker than the others: P. T. Johnstone's 1979 list of conditions equivalent to De Morgan's law was not read; the nLab
page reproduces part of it.

**ℕ: WLPO.** The core is known.
* TypeTopology at `604f15d8`, `TypeTopology/FailureOfTotalSeparatedness.lagda`, `weakly-isolated-point-of-Cantor-gives-WLPO`.
* M. H. Escardó, arXiv:2609.10447v3, p. 32: the Cantor type is discrete iff WLPO.
* Horsocrates/theory-of-systems-coq at `f8cae960`, `equality_on_level1_without_a_witness_is_WLPO`: deciding whether two binary sequences agree
  everywhere, iff WLPO.
* What is added here is the packaging, as the law for `∅` and `{0}`; that was not located.

**The relational swap.** That isolated points give an involutive swap is known: TypeTopology at `604f15d8`, `Factorial/Swap.lagda`,
`swap-involutive`; agda-unimath at `6ccc9c78`, `is-involution-transposition-isolated-elements`. The converse was not located. It is a
short consequence of the relation having a value at every point (`transposeRel_total_iff`). A text near it, dbccpage/omega_codex at
`ee60c403`, `fm/lean/Aleph/0.4.4.0.96.PostMergeReviewChecks.lean`, says that decidable equality buys the
transposition, uniformly in the type, and that on `Nat → Bool` a fixed-point-free involution uses none.

**A function that swaps two points.** The equivalence of `isolated_of_swapFn_iff_em` was not located, nor was its witness, the subsets
of `Bool` with at most one element.
* Near it: on types, Booij et al., Theorem 16; on propositions, TypeTopology `Higgs/Rigidity`,
  `Ω-automorphism-that-maps-⊤-to-⊥-gives-EM`.
* Near its conclusion: nLab, "excluded middle": excluded middle iff every pointed set is free.
* Two known involutions exchange points that are not assumed isolated, but move other points, so they do not meet the hypothesis:
  TypeTopology `TypeTopology/Cantor.lagda`, `Cantor-swap-involutive`; omega_codex `involution_without_decidable_eq`.

**Searched, 2026-12-23.** This corpus; the pinned Mathlib, by text and by `exact?`; theoremsearch, informal and formal; LeanExplore; the
Reservoir index; GitHub code search in Lean, Agda, Rocq and Isabelle (the Lean query for WLPO came back incomplete); the text of 120
downloaded repositories, with TypeTopology and agda-unimath searched separately; Metamath's `iset.mm` and `set.mm`; the open web and
nLab; and the citations of the nearest papers.
