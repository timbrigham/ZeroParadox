# Position replication: prior art, carriers and controls

Ride-along for `ZeroParadox/Order/PerspectiveReplication.lean`. The Lean file holds the declarations,
the Engineer's Take and a `Statement:` per declaration; this file holds the standard framing and the
carriers.

## The two predicates and how they relate

- The predicates `AccessShrinks` and `NoPositionReplicates` are defined in § I of the Lean file.
- One way only: `noPositionReplicates_of_accessShrinks`. The converse fails: `MOmegaStem`
  (`mOmegaStem_noPositionReplicates`, `mOmegaStem_not_accessShrinks`; the last `example` of § V).
- Finite carriers satisfy both (`accessShrinks_of_finite`, `noPositionReplicates_of_finite`).
- ℕ and `Ordinal` satisfy neither: every principal up-set `Set.Ici p` is order-isomorphic to the whole
  carrier (`natIciIso`, `ordinalIciIso`; `not_noPositionReplicates_nat`, `not_accessShrinks_nat`,
  `not_noPositionReplicates_ordinal`, `not_accessShrinks_ordinal`).
- `AccessShrinks` is not determined by cardinality: ℕ and `MOmega` are both countably infinite, and
  only `MOmega` satisfies it (the `example` in § V of the Lean file).

Statement: CARRIER. DA-3-C1 ("no position within an instantiation replicates the outside view") depends
on its reading:

- Read as set inclusion: `t_snap_accessible_proper_subset` (`ZeroParadox/Order/Snap.lean`), at every
  position other than the least element of a ZP semilattice (its hypothesis excludes that element). At the
  least element itself the up-set is the whole carrier (Mathlib's `Set.Ici_bot`), so there the outside view is replicated. The
  `example` in § V of the Lean file runs it on ℕ under `max`, where ⊥ of ℕ is 0.
- Read as either predicate: it holds or fails by carrier, per the list above. So a theorem that uses either
  predicate takes it as an explicit hypothesis.

## Carriers

- `MOmega`: `bot`, one atom per natural number, `top`. The Lean builds a join-semilattice
  (`SemilatticeSup` with `OrderBot`). This is the `M_n` shape (`bot`, `n` pairwise incomparable atoms, `top`) with ℕ-many atoms.
  Its ZP-A semilattice is `mOmegaZPS`, and ZP-A's induced order is its own order (`mOmega_zps_eq`).
- `MOmegaStem`: `MOmega` with a point `stem` inserted between `bot` and the atoms. Its ZP-A semilattice
  is `mOmegaStemZPS` (`mOmegaStem_zps_eq`). It fails `AccessShrinks` (`mOmegaStem_not_accessShrinks`)
  and satisfies `NoPositionReplicates` (`mOmegaStem_noPositionReplicates`).

## Standard framing

- A ranked poset of finite type in which every principal order filter is isomorphic to the whole is
  called **upho** (upper homogeneous finite), a notion Gao, Guo, Seetharaman, Seidel credit to Richard Stanley:
  *The Rank-Generating Functions of Upho Posets*, arXiv:2011.01916, Def. 2.1 (their Ex. 2.1 is ℕ). `natIciIso` and `ordinalIciIso` give that filter property
  for ℕ and `Ordinal`. `Ordinal` is not upho in that paper's sense: finite type (every rank finite, p. 3)
  makes a poset a countable union of finite sets, and `Ordinal` is uncountable (`Uncountable.not_countable`
  closes `¬ Countable Ordinal.{0}`, scratch check 2026-11-30).
- For ℕ, `natIciIso n` has the type of Mathlib's `Nat.Subtype.orderIsoOfNat (Set.Ici n)`
  (`Mathlib/Order/OrderIsoNat.lean`, at Mathlib `56a00585`: every infinite `s : Set ℕ` is
  order-isomorphic to ℕ), and the two are the same map, since order isomorphisms between well-orders are
  unique (a scratch `Subsingleton.elim` `example` compiled 2026-11-30). `natIciIso` is the explicit map
  `a ↦ n + a`; `#print axioms` (2026-11-30) gives `[propext, Quot.sound]` for it and
  `[propext, Classical.choice, Quot.sound]` for `Nat.Subtype.orderIsoOfNat`.
- For `Ordinal`, `ordinalIciIso o` has the type of Mathlib's
  `Ordinal.enumOrdOrderIso (Set.Ici o) (not_bddAbove_Ici o)` (`Mathlib/SetTheory/Ordinal/Enum.lean`: every
  unbounded `s : Set Ordinal` is order-isomorphic to `Ordinal`), and the two are the same map by the same
  uniqueness (a scratch `Subsingleton.elim` `example` at universe 0 compiled 2026-11-30). `ordinalIciIso`
  is the explicit map `a ↦ o + a`; `#print axioms` (2026-11-30) gives `[propext, Classical.choice, Quot.sound]` for both.
- For countable linear orders, Freund and Manca's **weak well order** (arXiv:2304.03021, Def. 1.1)
  forbids embedding an initial segment into a proper initial segment of itself: the down-set analogue.
- One direction links `AccessShrinks` to **Dedekind-infinity** (a set equinumerous with a proper subset):
  a failure of `AccessShrinks` at a point `p` other than the least element ⊥ of the carrier makes
  `Set.Ici p`, which omits that least element, a proper subset of the same cardinality, so a carrier failing
  `AccessShrinks` is Dedekind-infinite. This is the argument of the proof of Lemma 2.1 of arXiv:2011.01916
(p. 3), made there for upho posets. The converse fails: `MOmega` is countably infinite (`mOmega_mk`) and
  satisfies `AccessShrinks` (`mOmega_accessShrinks`). Scratch `example`s compiled 2026-11-30 for each step:
  `Set.Ici p ⊂ Set.univ` with `#(Set.Ici p) = #α` from `p ≠ ⊥` and `¬ #(Set.Ici p) < #α`;
  `¬ AccessShrinks α → Infinite α`; and `Infinite MOmega ∧ AccessShrinks MOmega`. Mathlib's `IsDedekindFiniteMonoid` (`a * b = 1 → b * a = 1`) is the monoid form, related to
  sets through the monoid of self-maps `Function.End α`: scratch `example`s compiled 2026-11-30 show it holds
  for `Function.End α` at finite `α`, and fails for `Function.End ℕ` (successor and predecessor).
- A standard name for `NoPositionReplicates` itself: not located as of 2026-11-28, searched as follows:
  theoremsearch (three phrasings, one with `formality: "formal"`), lean-explore, one web search, and a
  grep of the pinned Mathlib for order embeddings and isomorphisms into `Set.Ici`.
