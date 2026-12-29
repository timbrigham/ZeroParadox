# AdjoinedConverse: an absorbing point and a new identity

Ride-along companion to `ZeroParadox/Algebra/AdjoinedConverse.lean`. Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XIV.

## What is proved

`G` is an additive group. Adjoin one point in two ways: a point that absorbs addition, as the error value of a common meadow does (`errAdd`), or a new
additive identity (`WithZero G`, as in `ZeroParadox/Algebra/TwoZeros.lean`). In each, one step adds any element.

- With the absorbing point, a step from `x` to `y` exists iff `x` absorbing gives `y` absorbing (`errStep_iff`). With the new zero, it exists
  iff `y` the new zero gives `x` the new zero (`zeroStep_iff`).
- So each relation is the converse of the other, the extra points matched and `G` fixed (`errStep_converse`). For nontrivial `G`
  no injective map, so no bijection, matches them without the reversal (`no_unreversed_match`).
- With both points adjoined, exchanging them reverses the relation (`bothStep_exchange`).

`Reading:` the absorbing point can be entered and not left; the new zero can be left and not entered. They are one role with the arrow turned round.

## Controls

- The relations are converse; the additions are not carried to each other by any bijection, for nontrivial `G` (an `example`).
- Only addition is used. Under multiplication both extra points absorb.

## Sources

- Both structures are Clifford semigroups, that is, strong semilattices of groups, and the relation, turned round, is the preorder read from the semilattice
  of idempotents: A. Bulatov, M. Kozik, P. Mayr and M. Steindl, arXiv:1603.09333v2, p. 8, Theorem 4.4 (credited there to Clifford), Definition 4.5 and Lemma 4.6(3).
  Each structure has two idempotents, with `G` at opposite ends of the chain; the converse follows. That the preorder is divisibility is formal in
  google-deepmind/formal-papers-2023 at commit `b8813007`, `cliffordLE_iff_exists_mul` (read, not built).
- Adjoining an identity, and adjoining an absorbing element, to any semigroup: M. B. Nathanson, "Adjoining identities and zeros to semigroups",
  arXiv:math/0610572v2, p. 1.
- Written multiplicatively, `errStep_iff` is Mathlib's `GroupWithZero.dvd_iff`.
- Both constructions side by side, for rings, and the carrier with both points: P. F. Faul, A. Goswami, G. Joubert and G. Manuell, arXiv:2411.12318,
  Definitions 3.6 and 3.8, pp. 5-6, and Example 3.10, p. 6.
- For a ring with unit, `x - x = (1 - 1) x` in both. This is known: the same paper, Proposition 4.1, p. 6, and the proof of Proposition 4.3, p. 7; for the
  common meadow it is axiom (PM4) of J. Dias and B. Dinis, arXiv:2311.05460, p. 2.

## Search

Not located as of 2026-12-29: the converse stated for these two structures, and the reversal with both points. Each is a short consequence of the known
description above. Searched as follows: this corpus; the pinned Mathlib; local papers; theoremsearch, informal and formal phrasings; GitHub code search for Lean, Rocq, Agda and
Isabelle; pinned public repositories; Metamath; the open web. A null result says nothing about what exists.
