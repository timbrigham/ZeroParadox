# Position replication: prior art, carriers and controls

Ride-along for `ZeroParadox/Order/PerspectiveReplication.lean`. The Lean file holds the declarations,
the Engineer's Take and a `Statement:` per declaration; this file holds the standard framing and the
carriers.

## The two predicates and how they relate

- `AccessShrinks α`: each point other than ⊥ of `α` has an up-set `Set.Ici p` of cardinality below `#α`.
- `NoPositionReplicates α`: no such up-set admits an order embedding `α ↪o Set.Ici p`.
- One way only: `noPositionReplicates_of_accessShrinks`. The converse fails: `MOmegaStem`
  (`mOmegaStem_noPositionReplicates`, `mOmegaStem_not_accessShrinks`; the last `example` of § V).
- Finite carriers satisfy both (`accessShrinks_of_finite`, `noPositionReplicates_of_finite`).
- ℕ and `Ordinal` satisfy neither: every up-set is order-isomorphic to the whole carrier
  (`natIciIso`, `ordinalIciIso`; `not_noPositionReplicates_nat`, `not_accessShrinks_nat`,
  `not_noPositionReplicates_ordinal`, `not_accessShrinks_ordinal`).
- `AccessShrinks` is not determined by cardinality: ℕ and `MOmega` are both countably infinite, and
  only `MOmega` satisfies it (the `example` in § V of the Lean file).

Reading: CARRIER. DA-3-C1 ("no position within an instantiation replicates the outside view") has two charts.
Read as SET INCLUSION, the up-set of a point other than `ZPSemilattice.bot` is a proper subset of the
up-set of `ZPSemilattice.bot` (`t_snap_accessible_proper_subset`, `ZeroParadox/Order/Snap.lean`), in
every ZP semilattice, ℕ under `max` with 0 included (the `example` in § V of the Lean file). Read as either predicate here
(`AccessShrinks`, `NoPositionReplicates`), the universal over carriers is false on ℕ and on
`Ordinal`, so it is a property an order has or lacks and belongs in an explicit hypothesis on any
theorem that uses it.

## Carriers

- `MOmega`: `bot`, one atom per natural number, `top`: the length-2 lattice of the `M_n` shape
  (`bot`, `n` pairwise incomparable atoms, `top`) with ℕ-many atoms. Its ZP-A semilattice is `mOmegaZPS`, and
  ZP-A's induced order is its own order (`mOmega_zps_eq`).
- `MOmegaStem`: `MOmega` with a point `stem` inserted between `bot` and the atoms. Its ZP-A semilattice
  is `mOmegaStemZPS` (`mOmegaStem_zps_eq`). The up-set of `stem` is countably infinite, and the up-set of no
  point other than `bot` holds a strict chain of four points, which the carrier does.

## Standard framing

- A ranked poset of finite type in which every principal order filter is isomorphic to the whole is
  called **upho** (upper homogeneous), a notion Gao, Guo, Seetharaman, Seidel credit to Richard Stanley:
  *The Rank-Generating Functions of Upho Posets*, arXiv:2011.01916, Def. 2.1 (their Ex. 2.1 is ℕ). `natIciIso` and `ordinalIciIso` give that filter property
  for ℕ and `Ordinal`; `Ordinal` is not of finite type, so it is not upho in that paper's sense.
- For countable linear orders, Freund and Manca's **weak well order** (arXiv:2304.03021, Def. 1.1)
  forbids embedding an initial segment into a proper initial segment of itself: the down-set analogue.
- The cardinal shadow of a failure of `AccessShrinks` is **Dedekind-infinity** (a set equinumerous with
  a proper subset). Mathlib's `IsDedekindFiniteMonoid` is an unrelated monoid notion.
- A standard name for `NoPositionReplicates` itself: not located as of 2026-11-28, searched as follows:
  theoremsearch (three phrasings, one with `formality: "formal"`), lean-explore, one web search, and a
  grep of the pinned Mathlib for order embeddings and isomorphisms into `Set.Ici`.
