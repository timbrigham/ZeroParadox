# Joints, and the limit roles of a self-map from both ends: sources, directions and fences

Ride-along for `ZeroParadox/Order/DieJoints.lean`, § VII. The map properties, the implications among
them and the method are known and are credited below. What § VII adds is the limit roles, and the list
of what occurs together with them.

## The question, in plain terms

Take a monotone map `g` on a complete lattice and run it: `s (n + 1) = g (s n)`. A *role from below* is
filled when some run climbs forever, and its least upper bound is a point it never reaches and is the
least fixed point of `g`: at or above the start in the relative form (`ReachedFromBelow`), in the whole
lattice in the strict form (`StrictlyReachedFromBelow`). A *role from above* is the same thing read in
the order dual (`ReachedFromAbove`, `StrictlyReachedFromAbove`): a run descends forever toward a
greatest fixed point. An engineer's reading: a loop that gets closer to its exit value on every pass and
never holds it.

The table asks which yes/no combinations of seven map properties and these four roles occur.

## The words

| Column | Condition, for every `x` |
| --- | --- |
| idempotent | `g (g x) = g x` |
| extensive, contractive | `x ≤ g x`, `g x ≤ x` |
| tensive, dually tensive | `g x = g (x ⊓ g x)`, `g x = g (x ⊔ g x)` |
| increasing, decreasing | `g x ≤ g (g x)`, `g (g x) ≤ g x` |

"Increasing" and "decreasing" compare one step with two steps. They are not `Monotone` and `Antitone`;
every map in the table is monotone.

## What the file states, and which way each implication runs

| Declaration | Direction |
| --- | --- |
| `PinnedLimitAbove.isJoint` | in a partial order, an occupant of the role from below is a joint; one way |
| `PinnedLimitAbove.isDualJoint` | in a partial order, an occupant of the role from above is a dual joint, through `isJoint_toDual_iff`; one way |
| `not_pinnedLimitAbove_of_map_map_le` | `g (g x) ≤ g x` at one stage `x` of a run, the start for instance: that run fills no role from below; one way |
| `not_pinnedLimitAbove_dual_of_le_map_map` | the same from above, with `g x ≤ g (g x)`; one way |
| `not_reachedFromBelow_of_decreasing` | decreasing rules out the role from below; one way |
| `not_reachedFromAbove_of_increasing` | increasing rules out the role from above; one way |
| `not_property_of_reached_both` | on a lattice, both roles filled: all seven properties fail; one way |
| `HasPattern.rules` | on a lattice in any universe, the pattern of a monotone map satisfies `PatternRules`; one way |
| `exists_hasPattern_iff` | a pattern occurs if and only if it satisfies `PatternRules`; both ways |
| `card_patternRules` | 34 of the 2048 patterns satisfy the rules |
| `card_patternRules_no_role` | 14 of the 128 patterns of the seven properties satisfy them with no role filled |

The exclusions assume a partial order and no monotonicity, and `not_property_of_reached_both` assumes a
lattice and no monotonicity. The reason is short: if `g (g x) ≤ g x` at a stage `x` of a climbing run,
the next two stages are each at or below the other, so they are equal, the run stops there, and its
least upper bound is a stage.

For the "if" half of `exists_hasPattern_iff`, a finite lattice supplies the seven properties, a map on
`Unit` or `ℕ∞` supplies the role from below, the order dual of another supplies the role from above, and
the witness is the product of the three.

## Controls

- Add-one on `ℕ∞` fills the role from below and is not decreasing; at 0 of `ℕ∞` it would need 2 ≤ 1.
  So the hypothesis of `not_reachedFromBelow_of_decreasing` cannot be dropped.
- The same map on `ℕ∞ᵒᵈ` fills the role from above and is not increasing. So the hypothesis of
  `not_reachedFromAbove_of_increasing` cannot be dropped.
- All four roles at once do occur, so the two hypotheses of `not_property_of_reached_both` can hold
  together.

Each is an `example` at the end of § VII.

## Fences

- `exists_hasPattern_iff` ranges over complete lattices in `Type` and monotone self-maps. It says that
  a pattern occurs, not how often, nor on which lattice.
- The converse of `PinnedLimitAbove.isJoint` is not stated.
- Footprints are the purity block at the end of the `.lean` file. The exclusions,
  `not_property_of_reached_both` and `HasPattern.rules` carry no `Classical.choice`; the table and its
  counts do.

## Sources

- B. Ganter, *Order* 40 (2023), 455-468. The seven properties are his vocabulary for order-preserving
  self-maps of a complete lattice. Theorem 1 (p. 459, with its duals) gives the implications among them;
  they are the first seven clauses of `PatternRules`. His item 4 and its dual have *idempotent* where our
  clauses 6 and 7 have *decreasing* and *increasing*; given the other clauses the two forms are
  equivalent (the `example` after `PatternRules`). The theorem also says that examples falsify the
  other implications, so the completeness of the seven-property part of the table is his. Figure 1
  (p. 459) is the result of an attribute exploration, the method of formal concept analysis that this
  table follows. We count 14 nodes in it, the number in `card_patternRules_no_role`.
- B. Ganter, "Order-embedded Complete Lattices", CLA 2018 (CEUR 2123), 153-165: an earlier form, with the
  same properties in Definition 1 (p. 153) and the implications in Proposition 1 and Figure 1 (p. 154).
- H. J. A. M. Heijmans, *SIAM Review* 37 (1995), 1-36: an older source, in mathematical morphology.
  Definition 4.1 (p. 15), for an increasing (in our words monotone) operator on a complete lattice, names
  a *filter* (idempotent), an *underfilter* (our decreasing), an *overfilter* (our increasing), an
  *inf-overfilter* (our tensive) and a *sup-underfilter* (our dually tensive); extensive and idempotent is
  a *closing*, contractive and idempotent an *opening*. The list under it has these implications: a map is
  a filter iff it is an overfilter and an underfilter; extensive implies inf-overfilter, and that implies
  overfilter; openings and closings are inf-overfilters and sup-underfilters. Matheron, in the 1988 volume
  edited by Serra, is credited by Heijmans with starting this theory. The limit roles, and a table with
  them, were not located in Heijmans's § 4.2. His § 4.3, "Iteration" (pp. 16-18), treats limits of iterates
  on a complete lattice: the infimum of the powers of an anti-extensive (our contractive) operator, and the
  lim sup and lim inf of iterates.
- Z. Shmuely, *J. Combin. Theory Ser. A* 21 (1976), 369-383. The words increasing and decreasing, and
  idempotent if and only if both, are on p. 369. On p. 375 the powers of a decreasing map go down and
  those of an increasing map go up, from which the two exclusions follow shortly. Lemma 1.4 on that page,
  credited there to Tarski, gives the least fixed point above `x` when `x ≤ f x`.
- A. Revenko and S. O. Kuznetsov, "Attribute Exploration of Properties of Functions on Ordered Sets",
  CLA 2010, 313-324: the same method applied to properties of functions on the subsets of a finite set.
- Read as an abstract only: A. Revenko and S. O. Kuznetsov, "Attribute Exploration of Properties of
  Functions on Sets", *Fundamenta Informaticae* 115 (2012), 377-394, doi:10.3233/fi-2012-660.
- P. Cousot and R. Cousot, *Pacific J. Math.* 82 (1979), 43-57, a neighbour of the role from below.
  Corollary 3.3 (p. 47): for a monotone `F` on a complete lattice and a start `D ≤ F D`, the transfinite
  iteration from `D` is increasing and stationary, and its limit is the least fixed point of `F` at or
  above `D`. The role asks in addition that the least upper bound of the finite stages be that fixed
  point and not be a stage. With the start at ⊥ of the carrier this is closure ordinal ω, credited at
  `pinnedLimit_iff_closure_omega` (`ZeroParadox/Die.lean`).

## Search record (2026-12-25)

The combined list with the limit roles was not located as of 2026-12-25, searched as follows.

- This corpus, for "tensive", "joint classification" and "order-preserving self-maps".
- The pinned Mathlib. The nearest results are `Monotone.antitone_iterate_of_map_le` and
  `Monotone.monotone_iterate_of_le_map`, whose hypothesis compares `x` with `f x` at one point.
  `ClosureOperator` and `Nucleus` bundle extensive with idempotent. `exact?` did not close tensive ⇒
  increasing, nor that a climbing run of a decreasing map attains its least upper bound; it timed out on
  the one-step form of the latter and on extensive ⇒ tensive, which is no answer. A search of `Mathlib/`
  for the letters "tensive" outside "extensive" and "intensive" has no hit. For the lines
  `f (f x) ≤ f x` and `f x ≤ f (f x)`, any names for `f` and `x`, it has four hits for the first, in
  `Mathlib/Order/Closure.lean` (`ClosureOperator.mk'`) and `Mathlib/Order/Nucleus.lean` (`Nucleus`),
  and none for the second. LeanExplore, "self-map with f (f x) ≤ f x for every x, decreasing operator",
  returned `ClosureOperator` constructors.
- GitHub code search for "tensive" with "idempotent": Lean 186, Agda 5, Isabelle 14 and Coq 49 results,
  the first five of each seen; the matches were "extensive" and closure operators.
- The words of mathematical morphology. `Mathlib/` for "overfilter", "underfilter" and "morphological",
  either case of the first letter: no hit. LeanExplore, "morphological filter on a complete lattice:
  idempotent increasing operator, overfilter, underfilter, inf-overfilter": no confident match, `Nucleus`
  and `ClosureOperator` nearest. GitHub code search: "inf-overfilter", "sup-underfilter" or "morphological
  filter" in Lean, and "overfilter" with "underfilter" in Agda, Coq and Isabelle: no result. The 84 pinned
  repositories: two files with "morphological filter", both about image filtering.
- 84 pinned public repositories, for "tensive": two files, both broken words. Metamath `set.mm` and
  `iset.mm`: no such term.
- theoremsearch in one informal and one formal phrasing; Reservoir for "closure operator" (one unrelated
  package); one web search; and the OpenAlex record of Ganter 2023, which lists 7 references and no
  citing work.
