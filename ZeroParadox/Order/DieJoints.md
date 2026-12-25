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
| `PinnedLimitAbove.isJoint` | an occupant of the role from below is a joint; one way |
| `PinnedLimitAbove.isDualJoint` | an occupant of the role from above is a dual joint, through `isJoint_toDual_iff`; one way |
| `not_reachedFromBelow_of_decreasing` | decreasing rules out the role from below; one way |
| `not_reachedFromAbove_of_increasing` | increasing rules out the role from above; one way |
| `not_property_of_reached_both` | both roles filled: all seven properties fail; one way |
| `exists_hasPattern_iff` | a pattern occurs if and only if it satisfies `PatternRules`; both ways |
| `card_patternRules` | 34 of the 2048 patterns satisfy the rules |
| `card_patternRules_no_role` | 14 of the 128 patterns of the seven properties satisfy them with no role filled |

The two exclusions assume a partial order and no monotonicity. The reason is short: along a climbing run
of a decreasing map, every stage after the first is both at or above and at or below stage 1, so the run
stops there and its least upper bound is a stage.

For the "if" half of `exists_hasPattern_iff`, a finite lattice supplies the seven properties, a map on
`Unit` or `ℕ∞` supplies the role from below, the order dual of another supplies the role from above, and
the witness is the product of the three.

## Controls

- Add-one on `ℕ∞` fills the role from below and is not decreasing; at 0 of `ℕ∞` it would need 2 ≤ 1.
  So the hypothesis of `not_reachedFromBelow_of_decreasing` cannot be dropped.
- The same map on `ℕ∞ᵒᵈ` fills the role from above and is not increasing. So the hypothesis of
  `not_reachedFromAbove_of_increasing` cannot be dropped.
- All four roles at once do occur, so `not_property_of_reached_both` is not vacuous.

Each is an `example` at the end of § VII.

## Fences

- `exists_hasPattern_iff` ranges over complete lattices in `Type` and monotone self-maps. It says that
  a pattern occurs, not how often, nor on which lattice.
- The converse of `PinnedLimitAbove.isJoint` is not stated.
- Footprints are the purity block at the end of the `.lean` file. The two exclusions and
  `not_property_of_reached_both` carry no `Classical.choice`; the table and its counts do.

## Sources

- B. Ganter, *Order* 40 (2023), 455-468. The seven properties are his vocabulary for order-preserving
  self-maps of a complete lattice. Theorem 1 (p. 459, with its duals) gives the implications among them;
  they are the first seven clauses of `PatternRules`. Figure 1 (p. 459) is the result of an attribute
  exploration, the method of formal concept analysis that this table follows. We count 14 nodes in it,
  the number in `card_patternRules_no_role`.
- Z. Shmuely, *J. Combin. Theory Ser. A* 21 (1976), 369-383. The words increasing and decreasing, and
  idempotent if and only if both, are on p. 369. On p. 375 the powers of a decreasing map go down and
  those of an increasing map go up, from which the two exclusions follow shortly. Lemma 1.4 on that page,
  credited there to Tarski, gives the least fixed point above `x` when `x ≤ f x`.
- A. Revenko and S. Kuznetsov, CLA 2010: the same method applied to properties of functions on the
  subsets of a finite set.
- Read as abstracts only: Revenko and Kuznetsov (2012), and the 2026 paper
  doi:10.1134/s1995080226618710.

## Search record (2026-12-25)

The combined list with the limit roles was not located as of 2026-12-25, searched as follows.

- This corpus, for "tensive", "joint classification" and "order-preserving self-maps".
- The pinned Mathlib. The nearest results are `Monotone.antitone_iterate_of_map_le` and
  `Monotone.monotone_iterate_of_le_map`, whose hypothesis compares `x` with `f x` at one point.
  `ClosureOperator` and `Nucleus` bundle extensive with idempotent. `exact?` did not close tensive ⇒
  increasing, nor that a climbing run of a decreasing map attains its least upper bound; it timed out on
  the one-step form of the latter and on extensive ⇒ tensive, which is no answer. LeanExplore in two
  phrasings returned the iterate lemmas and `ClosureOperator`.
- GitHub code search for "tensive" with "idempotent": Lean 186, Agda 5, Isabelle 14 and Coq 49 results,
  the first five of each seen; the matches were "extensive" and closure operators.
- 84 pinned public repositories, for "tensive": two files, both broken words. Metamath `set.mm` and
  `iset.mm`: no such term.
- theoremsearch in one informal and one formal phrasing; Reservoir for "closure operator" (one unrelated
  package); one web search; and the OpenAlex record of Ganter 2023, which lists 7 references and no
  citing work.
