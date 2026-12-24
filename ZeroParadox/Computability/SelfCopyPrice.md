# The price of a self-copy map with exactly one fixed point: the table, prior art and what is open

Ride-along documentation for [`ZeroParadox/Computability/SelfCopyPrice.lean`](SelfCopyPrice.lean). The Lean file holds the
declarations and a statement per declaration; where the two would overlap, **the Lean is authoritative**.

## The principles

Every type is an `X : Type`, and "infinite" is Mathlib's `Infinite`, which means "not `Finite`".

* **S** (`SCRAll`): the ∀-closure of `exists_selfCopyRef_of_infinite` (`ZeroParadox/Computability/SelfCopyReference.lean`).
* **E** (`NatEmb`): every infinite type embeds ℕ. The two Dedekind-infinite spellings are `DedMissed` and `DedNotOnto`.
* **F** (`FixFree`): every infinite type has a one-to-one self-map with no fixed point. Its permutation form is `FixFreePerm`.
* `CountableChoice` is defined in the file. `ExcludedMiddle`, `ChoiceFragment`, `ZermeloAC`, `DecAll`, `UCAt` (unique choice into
  one type) and `UniqueChoice` (at every type) are the corpus's, from `ZeroParadox/Category/`.

## The table

Each row is the content of the declaration in its last column, and nothing more.

| assumed | statement | pointer |
|---|---|---|
| nothing | S ⟺ E ∧ F | `scrAll_iff` |
| nothing | S ⟺ `DedNotOnto` ∧ F | `scrAll_iff_dedNotOnto_and_fixFree` |
| nothing | (E ⟹ S) ⟺ (E ⟹ F) | `clause_cost` |
| `DecAll` | the same split, at one type | `scr_iff_perType` |
| nothing | `DedMissed` ⟺ E | `dedMissed_iff_natEmb` |
| nothing | E ⟺ `DedNotOnto` ∧ `ExcludedMiddle` | `natEmb_iff_dedNotOnto_and_em` |
| `UniqueChoice` | F ⟺ `FixFreePerm` | `fixFree_iff_fixFreePerm` |
| `UniqueChoice` | S ⟺ E ∧ `FixFreePerm` | `scrAll_iff_natEmb_and_fixFreePerm` |
| `CountableChoice` | E ⟺ `ChoiceFragment` | `natEmb_iff_choiceFragment_of_cc` |
| `CountableChoice` | S ⟺ `ChoiceFragment` ∧ F | `scrAll_iff_of_cc` |
| `CountableChoice`, `UCAt Bool` | S ⟺ F | `scrAll_iff_fixFree` |

One-way bounds:

| from | to | pointer |
|---|---|---|
| S | `ExcludedMiddle`; `ChoiceFragment` | `em_of_scrAll`; `choiceFragment_of_scrAll` |
| E | `DecAll`; functional relation reification from ℕ | `decAll_of_natEmb`; `frr_nat_of_natEmb` |
| F | `ExcludedMiddle` | `em_of_fixFree` |
| F, only for the types that ℕ embeds in | `ExcludedMiddle` | `em_of_fixFree_on_natEmb` |
| `NatEmbToSCR` (ℕ embeds ⟹ a `SelfCopyRef` map) | `ExcludedMiddle` | `em_of_natEmbToSCR` |
| `DedNotOnto` | ¬¬ `DecAll` | `nn_decAll_of_dedNotOnto` |
| `CountableChoice` ∧ `DecAll` | E | `natEmb_of_cc_decAll` |
| `ZermeloAC` | S | `scrAll_of_zermeloAC` |

**Where unique choice enters the permutation form.** With excluded middle alone the file builds the permutation as a relation
(`exists_fixFree_permGraph_of_em`); `UCAt` at the type turns the relation into a function (`exists_fixFree_perm_iff`).
From `FixFreePerm` to F nothing is assumed (`fixFree_of_fixFreePerm`).

## Classification

S is **ESSENTIAL** in the sense of `ZeroParadox/Category/ChoiceCannotBe.md`, "Accidental versus essential": the reductions are
`em_of_scrAll` and `choiceFragment_of_scrAll`. It is not STATEMENT-CARRIED: `#print axioms SCRAll` reports no axioms.

A proof's footprint is a separate measurement. In the file's `PurityCheck`, the one declaration reporting `Classical.choice` is
`scrAll_classical`, which restates the corpus theorem; every other one reports a subset of `propext` and `Quot.sound`.

`Reading:` CARRIER. The controls of § VIII separate the two halves on finite types: `Bool` and `Fin 3` have a one-to-one self-map
with no fixed point and no `SelfCopyRef` map; `Unit` has neither.

## The set-theoretic readings

The ZF principles below are readings of E and `FixFreePerm`. They are statements about sets with classical logic; the Lean ones
quantify over `Type`, in a logic where excluded middle and unique choice are hypotheses. They are not claimed to be the same
statements. Form numbers are Howard and Rubin's as Banerjee gives them; the Howard-Rubin book was not read.

* E reads as Form 9, "every Dedekind-finite set is finite".
* `FixFreePerm` reads as EPWFP, that every infinite set has a permutation without fixed points (A. Banerjee,
  arXiv:2109.05914v4, § 1.2.1).

**Dependent choice, a cited consequence, not kernel-checked.** In ZFA, dependent choice does not give the no-fixed-point
principle. This combines two theorems, cited at their arXiv versions, about one model, the countable partition model: EPWFP
fails there (Banerjee, arXiv:2109.05914v4, Theorem 4.8(2)), and dependent choice holds there (Venkataramani,
arXiv:2610.29752v1, Theorem 9.4). The claim is for ZFA only: no transfer to ZF was located as of 2026-12-23, searched as below.

## Prior art

* **The two halves.** EPWFP and its strengthening ISAE (the permutation is its own inverse) are studied by E. Tachtsis, "On the
  existence of permutations of infinite sets without fixed points in set theory without choice", Acta Math. Hungar. 157, 281-300.
  That paper was not read; it is cited through Banerjee, whose Lemma 4.4 credits to its Theorem 3.1 that Form 3 (2m = m) gives
  ISAE and ISAE gives EPWFP. Added here: the conjunction with E, and its equivalence with S.
* **The permutation form, classically, in Lean.** `exists_derangement_of_nontrivial`, a private lemma in google-deepmind/formal-papers
  at commit 820146a0f38fccf07517ea32af5a3bb91f4d3ddc, `PaperLib/Combinatorics/VertexSpan/Metric.lean`: every type with two different
  points has a permutation without fixed points. Its proof is classical; here the principles used are hypotheses.
* **Higgs's involution theorem.** `higgs` is Denis Higgs's theorem that a one-to-one self-map of the truth values is an involution.
  martinescardo/TypeTopology at `604f15d8` has it in Agda as `higgs-involution-theorem` (`source/Higgs/InvolutionTheorem.lagda`),
  attributing the proof to Scedrov. Added here: its use in `nn_decAll_of_dedNotOnto`.
* **The tower behind the upper bound.** `closedTower_cmp`: with excluded middle, if `s` only adds, then for generated `A` and `B`,
  `B ⊆ A` or `s A ⊆ B`. This is known.
  * In Mathlib, `Mathlib/Order/BourbakiWitt.lean`, by F. Mortimore, following Lang's *Algebra*: for any `f` with `x ≤ f x` on a
    partial order where every nonempty chain has a supremum, `IsExtremePt.bot_eq_of_le_or_map_le` with
    `IsExtremePt.mem_bot_iff_isExtremePt` gives the comparison, and `IsExtremePt.bot_isChain` the linear order. For the step
    `SuccChain` only: `ChainClosure.total` (`Mathlib/Order/CompleteLattice/Chain.lean`), in a file ported from Isabelle.
  * In Rocq, G. Smolka, S. Schäfer and C. Doczkal, "Transfinite Constructions in Classical Type Theory", ITP 2015: assuming
    excluded middle, towers are linearly ordered (Theorem 37). Their file `bourbaki.v`
    (https://www.ps.uni-saarland.de/extras/itp15/) has the comparison itself, `Bourbaki`, and says its proof follows Bourbaki
    1949, which was not read. Also in Rocq, D. Pous, damien-pous/partial-orders at
    `bbb1759fe428349f3b9c3dacda182decc7ff5699`, `theories/lfp.v`, module `BourbakiWitt`: from excluded middle, the comparison
    (`linear_chain_strong`) and the linear order (`linear_chain`), for a partial order generated by an extensive map and existing
    suprema; he credits his second proof to J. Jacobs. In Isabelle,
    `HOL/Library/Bourbaki_Witt_Fixpoint.thy`, by A. Lochbihler, follows Smolka, Schäfer and Doczkal.
  * For classes of sets: ProofWiki, "G-Tower is Nest/Lemma 2" (https://proofwiki.org/wiki/G-Tower_is_Nest/Lemma_2).
  * The proof here is the argument of the two private lemmas before `ChainClosure.total`, for any `s` that only adds. Excluded
    middle is a hypothesis, and the axioms are `propext` and `Quot.sound`.
* **Excluded middle in the tower's linear order.** `closedTower_total_iff_em`: the linear order, asked of every type and every
  step that only adds, is excluded middle, exactly; one step on `Bool` is enough (`closedTower_fillStep_total_iff_em`). The
  equivalence was not located, as of 2026-12-23. Searched: this corpus, the pinned Mathlib, theoremsearch, LeanExplore, the Reservoir
  index, GitHub code search in Lean, Agda, Rocq and Isabelle, 23 downloaded repositories, Metamath's `iset.mm`, the open web.
  * Closest found: the same file of D. Pous. His proof uses excluded middle through one lemma, `choose`, and the file shows that the lemma
    gives excluded middle, already on `bool`. It does not state that the linear order itself gives it back, which is what is
    proved here.
  * A. Bauer and P. L. Lumsdaine, "On the Bourbaki–Witt principle in toposes", arXiv:1201.0340, § 3.3: Lang proves, "classically
    but without choice", that his least closed subset is a chain. No equivalence with excluded middle is stated for that step.
  * F. Dacar, "A modified version of the proof of Bourbaki–Witt theorem in Lang's *Algebra*"
    (https://dis.ijs.si/france/notes/Lang--Bourbaki-Witt.pdf), gives the form of both uses of excluded middle in the proof that the
    tower is a chain; no result there says whether they are necessary.
  * For ordinals: N. Kraus, F. Nordvall Forsberg and C. Xu, arXiv:2104.02549: in homotopy type theory, `≤` on the ordinals is connex
    iff excluded middle holds. In Metamath's `iset.mm`, `exmidontri2or`: excluded middle iff any two ordinals are comparable by
    inclusion (cited in `ZeroParadox/Category/ChoicePrices.md`). In this corpus, for well-orders, the
    arrow to excluded middle: `em_of_wellOrder_comparable`; the exact form, `comparable_iff`, is excluded middle together with
    functional relation reification on well-ordered domains (`ZeroParadox/Category/ChoicePrices.lean`).
* **Truth values and finiteness.** Metamath's `iset.mm` has `pw1fin` (the set of truth values is finite iff excluded middle holds)
  and `pw1ninf` (the naturals never embed in it), the facts behind testing E at `Prop`. Added here: `decAll_of_natEmb`, whose
  conclusion is `DecAll`, the truncation of a decision of every proposition.
* **Finite or infinite.** Metamath's `inffiexmid`: if every set is finite or has the naturals embedded in it, excluded middle
  holds. Its hypothesis is a disjunction; that of `em_of_natEmb` is an implication from "not finite".
* **A map that moves a point.** TypeTopology at `604f15d8`, `Ω-automorphism-apart-from-id-gives-EM` (`source/Higgs/Rigidity.lagda`):
  an automorphism of the truth values that moves some point gives excluded middle. It concerns one type; `em_of_fixFree` takes F at
  every infinite type.
* **Injections and surjections.** C. Pradic and C. E. Brown, arXiv:1904.09193, Proposition 1.2: if an injection from an inhabited A
  to B always gives a surjection from B to A, excluded middle holds. A neighbour with a different hypothesis.

**Not located as of 2026-12-23**: the equivalence `scrAll_iff`, its per-type form `scr_iff_perType`, and the exact statements
`decAll_of_natEmb` and `em_of_fixFree`. Classically the equivalence has a short argument, so it is recorded here as a
calibration and not as a deep result. Searched as follows: this corpus; Mathlib, by text search and `exact?`; GitHub code
search in Lean, Agda, Rocq and Isabelle; 130 related repositories in three phrasings; Metamath's `set.mm` and `iset.mm`;
theoremsearch, informal and formal; LeanExplore; the Reservoir index; the open web; and the citations of Tachtsis, Banerjee, and
Pradic and Brown.

## What is open here

Not determined in this file; no claim is made either way:

* whether excluded middle gives `DecAll`, and so, over countable choice, whether it gives E (`em_gap_of_cc`);
* whether `DedNotOnto` alone gives excluded middle;
* whether F gives E when `CountableChoice` or `UCAt Bool` is not assumed (`scrAll_iff_fixFree` assumes both);
* whether `NatEmbToSCR` gives `UCAt Bool`;
* whether F, or `DecAll`, gives `FixFreePerm` without unique choice.

No separation between these principles is proved in the file.
