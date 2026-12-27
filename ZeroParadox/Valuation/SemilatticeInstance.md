# SemilatticeInstance — ZP-I: Inside Zero

Ride-along companion to `ZeroParadox/Valuation/SemilatticeInstance.lean`.

## Theorem T-IZ, stated exactly

A sequence `S : ℕ → Q₂` with `‖Sₙ‖ ≤ 2⁻ⁿ` **converges to 0 in Q₂** (`t_iz_cauchy`, whose
conclusion is the convergence; Cauchy follows from it; `t_inside_zero` is the same with an unused
guard `S 0 ≠ 0`). That convergence is the whole of what `t_iz_cauchy` states; it is the first conjunct of
`t_iz_complete`, the T-IZ that `CLAIMS.md` ratifies. In this file `S` is linked to a
depth index `depths : ℕ → ℕ` (a strict state sequence in `ℕ`, in `h_strict_from_r1_t3`) only by the
modelling hypothesis `IsDepthChain`, or its weaker form `TracksDepth`; no theorem in this file takes a
chain in any other `ZPSemilattice`. `ZeroParadox/Valuation/ScaleRealization.lean` reaches strict
valuation ascent along a realized orbit `n ↦ ρ (scale^[n] x)` from equivariance and a nonzero start
`ρ x ≠ 0` (`realized_strict`).

⚠ **Two further readings, neither part of the statement: occupancy takes a choice of join, novelty is retired:**

1. **Occupancy** — reading that limit as an OCCUPANT of the ⊥ role, the join-identity of a
   `ZPSemilattice`. This is not merely unproved. `ZPSemilattice ℚ_[2]` does not synthesize, so
   the join-identity is **not statable** of the limit: a type error, not a missing lemma. A join
   on ℚ₂ can be chosen, through a well-ordering, and then its ⊥ fills the role, and any point can
   be that ⊥ (the CONTROL `example` after `c_t_iz_null_balance`): that SOME join makes the limit
   its ⊥ is proved, and reading the limit as the occupant takes a choice of a particular join; which
   point fills the role depends on the join chosen. An identity between the limit and
   ⊥ of another semilattice is ill-typed (MC-1). Under doubling, a step defined from ℚ₂'s ring
   operations with no join picked, the die's role `Motion.SelfOnlyAt` (`ZeroParadox/Die.lean`, a
   point that steps to itself and to nothing else) has 0 as its only occupant (the `example` after
   the CONTROL); under squaring, also defined from the ring operations, 1 occupies it as well (the
   CONTROL after that), so the occupant follows the step. All three statements carry
   `Classical.choice`, from Mathlib's ℚ₂ itself (measured 2026-11-03: any statement over ℚ_[2],
   even `x = x`, prints `Classical.choice`; the first CONTROL also uses a well-ordering), so the contrast between doubling
   and the chosen join is one of which structure is picked, not of the axiom footprint.
2. **Novelty** — reading that occupant as the chain's own *successor* null. This is C-DA2, retired in `CLAIMS.md` (in the
   ℤ_[2] chart the return is to the same 0, `snap_arc_z2_loop`), and the `t_iz_limit_is_new_null` gloss in `ZeroParadox/Order/SnapCannotBe.lean` forbids citing that theorem as its witness.

So there are four parts, and `CLAIMS.md`'s T-IZ row is the ratified statement of them:
**convergence PROVED · role-recognition PROVED as an implication · occupancy takes a CHOICE of
join (which point fills the join-identity role depends on the join chosen) · novelty RETIRED
(C-DA2).** Beside them, the die
role under doubling is occupied by 0 alone, PROVED (and occupied by 0 and 1 under squaring).

## What `t_iz_complete` is, and what it is not

It carries all four formal steps in one theorem **as a CONJUNCTION, not a chain**. Its signature
takes `S : ℕ → Q₂` and, separately, a `terminal` in an arbitrary Kleene-structured semilattice
`L'` with the role property handed in as `h_role`. **Nothing relates the two objects.**

The anonymous `example` beside the theorem is the NO-GO gauge: it discharges the whole
conjunction with `S` the constant `0` in Q₂ and `terminal` at `MachinePhase` — a two-element type
with no map to or from the 2-adics. A theorem that said anything about the 2-adic limit could not
be satisfied that way.

⚠ Two measurements worth keeping, both from running rather than reading. The unlinkedness is
**not** an artifact of degenerate inputs: it still discharges at `S n = 2ⁿ` (nonzero at every
stage) with `ε₀' = MachinePhase.running`. And the `L'` interface is **not** empty of demands — discharging
at `ℕ` fails on `KleeneStructure`/`AFAStructure`, so "arbitrary semilattice" understates it; it is
an arbitrary *Kleene-structured* one.

## What `HasNoTop` does, and what it does not

⚠ This is the ORDER property `HasNoTop` (`ZeroParadox/Order/Lattice.lean`), **not ZP-A's R1**.
ZP-A's R1 is the no-subtraction restriction, and `t_snap_irreversible` cites it in that sense.

`HasNoTop L := ∀ x : L, ∃ y : L, le x y ∧ x ≠ y` says a strictly greater element always exists, so
no chain halts for want of anywhere to go. That is AVAILABILITY, and it is all it is.

What makes a *particular* chain ascend is `IsStrictStateSequence`, and that is the hypothesis
`h_strict_from_r1_t3` actually binds. `HasNoTop` appears nowhere in its signature.

The NO-GO gauge in § Ib exhibits the gap twice. `ℕ` has no top (`nat_has_no_top`) and the constant
chain is a state sequence *in that same lattice* that never moves; and a second, generic example
proves the stalling half holds at **any** element of **any** `ZPSemilattice`. So availability fails
to force occurrence in every lattice where the question can even be posed — the same distinction
`tsnap_holds_but_nothing_moves` makes for T-SNAP.

Do not correct an overstatement here by deleting the property from the account; that is the
retraction overshooting (`DC-30`). It is load-bearing, for its own conclusion.

⚠ **No-top does NOT put the limit outside `L`.** Whether a chain's limit escapes its carrier is a
property of the particular lattice, never a consequence of no-top: the ordinals under `max` have no
top, and the chain `n ↦ (n : Ordinal)` has least upper bound ω, which is *inside* `Ordinal`. The
framework's own `InfinitudeFloor` declares `floor : α` and `member : ℕ → α` in the SAME type and
defines the floor's complexity as the supremum of the climbers'. `tower_height_floor_reconciliation`
(`ZeroParadox/Valuation/TowerHeightFloor.lean`) carries the account this folder uses: two
carrier-specific closures — ε₀ in `Ordinal`, 0 in `ℤ_[2]` — co-witnessed by one construction and
held apart by the map `cnfToZp2` (its order behaviour along the tower: the docstring of
`tower_height_floor_reconciliation`), never identified.

**The chain approaches the 2-adic depth of zero by its own forward motion, not by reversing
direction.** No inverse operation is used, and none is available in the lattice — the signature has
`join` and `bot` and nothing else. ⚠ **But that is not why the convergence holds.** `t_iz_cauchy`
binds `(S : ℕ → Q₂)` and `h_bound` and nothing else, with no lattice anywhere in its signature, and
`Q₂` is a field in which subtraction elaborates. What forces convergence is the norm bound, which
traces back to the assumed strict ascent. The lattice's lack of subtraction is a fact about where
the chain lives, not about why its image converges.

## The null-balance theorem carries less than its name suggests

`c_t_iz_null_balance` proves exactly one thing: `S ≠ ⊥ → ¬(∀ x, join S x = x)`. The join-identity
role is **exclusive to ⊥** — one direction, inside one semilattice.

It does **not** carry the additive balance `0 + x + (−x) = 0`, and that identity is not statable in a
`ZPSemilattice` at all: the signature has `join` and `bot` and no additive inverse.

Nor does it establish that the 2-adic limit *occupies* the role. `#synth ZPSemilattice ℚ_[2]` fails
(verified by running), so `∀ x, join S x = x` is not a well-formed proposition of that limit — a type
error, not a missing lemma — until a join is chosen, and a chosen join makes any point its ⊥ (the
CONTROL `example` after the theorem). Occupancy takes a choice of join, and which point fills the
role depends on the join chosen; reading the occupant as a successor ⊥′ is retired (C-DA2).

## The layer's components

- **§ I** Cauchy convergence — the topological core (inherits `Classical.choice` from Mathlib analysis)
- **§ Ib** `h_strict` from `IsDepthChain` + `IsStrictStateSequence` — closes R-IZ-A (proved)
- **§ II** Valuation-complexity bridge — refuted (status and counterexample: `CLAIMS.md`); T-IZ never
  depended on it (it goes through `t_iz_cauchy`)
- **§ III** The T-IZ theorem and the ⊥ role, role half only (`t_iz_limit_is_new_null`), proved; that
  the return is to a NEW bottom is C-DA2, retired
- **§ III-B** `t_iz_complete` — the four steps via the AFA/Kleene path (proved)
- **§ III-C** `t_iz_complete_from_axioms` — the depth-chain bridge (proved). Its hypotheses are
  NOT all ZP-A conditions: only `IsStrictStateSequence` is, and it constrains the depth index.
  `hS` (nowhere zero) and `IsDepthChain` live in ℚ_[2], and `IsDepthChain` binds no semilattice.
  `t_iz_complete_of_depthChain` proves the same conclusion without `hS`.
  ⚠ Both still carry `h_role` explicitly, which is the one hypothesis nothing here grounds.

## The Kolmogorov bridge is refuted, and T-IZ never used it

**Refuted (status and counterexample: `CLAIMS.md`); T-IZ never depended on it (it goes through
`t_iz_cauchy`).** `t_iz_complete` computes no Kolmogorov complexity either: its step 4 is
`IsQuineAtom (bot : L')`, discharged from class fields alone. That is a fact about this proof route,
not a demonstration that the AFA/Kleene path and the K/AIT path are one property:
`da1_paths_unified` is a *conjunction* of two witnesses, and ZP-K states that the two sides cannot
be equated in Lean (different types). Its step 6 is the role half only (`t_iz_limit_is_new_null`).

## Dependencies

ZP-E (full synthesis: ZP-A, ZP-B, ZP-C, ZP-D), ZP-K (`KleeneStructure`), plus
`Mathlib.Analysis.SpecificLimits.Basic` for the geometric `tendsto` lemmas.

## § III-C, the depth-chain bridge, in full

`t_iz_complete` is formally complete without this section; it exists as a transparency layer for a
reviewer who wants to trace the chain from its hypotheses to convergence. Convergence alone takes one
hypothesis, that the valuation climbs at every step (`padic_tendsto_zero_of_valuation_strict`). The bound
`‖Sₙ‖ ≤ (2⁻¹)ⁿ` follows from two, `IsDepthChain` and `IsStrictStateSequence` (`t_iz_h_bound_of_depthChain`);
`t_iz_complete_of_depthChain` takes those two and `h_role`. `IsDepthChain` lives in ℚ₂ and no ZP-A condition
discharges it. The weaker `TracksDepth` in its place gives
the same bound (`t_iz_h_bound_of_tracksDepth`). `t_iz_h_bound_from_depth_chain` and
`t_iz_complete_from_axioms`, worked through below, also ask that the chain is nowhere zero (`hS`).

The gap it closes is one factor wide. `t_iz_complete` takes `h_bound : ∀ n, ‖Sₙ‖ ≤ (2⁻¹)ⁿ`. The §Ib
theorems derive strict valuation growth from IsDepthChain plus IsStrictStateSequence, but `t_iz_r1_t3_geometric_bound`
produces `‖Sₙ‖ ≤ ‖S₀‖ · (2⁻¹)ⁿ` — one `‖S₀‖` factor short of that.

The bridge absorbs the factor: `IsDepthChain` forces `(S 0).valuation = depths 0 ≥ 0`, which for `S 0 ≠ 0`
means `‖S 0‖₂ = 2^{-depths(0)} ≤ 1`. Multiplying through by `‖S 0‖ ≤ 1` recovers the exact `(2⁻¹)ⁿ`
bound.
