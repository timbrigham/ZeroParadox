# Axiom Profile — what the choice footprint actually says

Ride-along for `ZeroParadox/AxiomProfile.lean`. The `.lean` file is the checkable artifact — build it
and read the `#print axioms` output. This file carries the argument about how to read that output,
which is where the mistakes have been.

## The core is choice-free, and "choice-free" has two strengths

**The central theorem — the Binary Snap (T-SNAP) — depends on no axioms at all.** The lattice algebra
(ZP-A) and the Quine-atom self-reference keystone (ZP-J) are likewise choice-free.

Keep the two tiers apart:

* `does not depend on any axioms` — T-SNAP, the lattice, the Quine atom. Not even propositional
  extensionality.
* `[propext, Quot.sound]` — choice-free, but using propositional extensionality and quotient
  soundness, both Lean 4 standard.

## Where `Classical.choice` enters

It appears **mostly** in the layers that *realize* these results inside standard analytic structures —
p-adic topology, Hilbert space, ordinals, computability, category theory — **mostly** inherited from
Mathlib's classically-built libraries, shown in § III for honest contrast. It also appears in the die
(`ZeroParadox/Die.lean`: the order-free motion and its premises, importing no face file; the order
premises are stated over partial orders with a least element), which realizes nothing. There it is
partly the die's own (below) and partly inherited from Mathlib's computability layer: the statement
of the computable-registration variant, `Motion.RegisteredComputable`, carries it (below).

⚠ **Not entirely inherited (measured), and on the premise in `ZeroParadox/Category/ChoiceCannotBe.lean`
§ IV not entirely removable (reduced).** The measurements below name the axioms each proof uses, and
reading the source settles where they come from; necessity rests on the reductions of
`ZeroParadox/Category/ChoiceCannotBe.lean` § IV, as the next paragraphs say:

| measured | footprint |
|---|---|
| `no_witness_of_nontrivial` | `[propext, Classical.choice, Quot.sound]` |
| `no_witness_of_fixedPointFree` | *does not depend on any axioms* |
| `fixedPointFree_of_nontrivial` | `[propext, Classical.choice, Quot.sound]` |
| `wem_of_fixedPointFree` | `[propext, Quot.sound]` |
| `em_of_wellOrder_comparable` | `[propext, Quot.sound]` |
| `botCovered_botIntervalTwo_classical` | `[propext, Classical.choice, Quot.sound]` |
| `wem_of_botCovered_botIntervalTwo` | `[propext]` |
| `Motion.registeredDecidable_of_classical` | `[propext, Classical.choice, Quot.sound]` |
| `Motion.em_of_registeredDecidable` | *does not depend on any axioms* |
| `Motion.selectedTotal_of_classical` | `[propext, Classical.choice, Quot.sound]` |
| `Motion.em_of_selectedData` | `[propext, Quot.sound]` |
| `MemGraph.loopDeadEnds_same_omegaLoop` | `[propext, Classical.choice, Quot.sound]` |
| `MemGraph.em_of_loopDeadEnds_same_omegaLoop` | `[propext]` |
| `machine_trichotomy` | `[propext, Classical.choice, Quot.sound]` |
| `em_of_machine_trichotomy` | `[propext]` |
| `exists_startBit_iff` | `[propext, Classical.choice, Quot.sound]` |
| `mp_of_exists_startBit_iff` | `[propext]` |
| `tapeIso_fires_iff` | `[propext, Classical.choice, Quot.sound]` |
| `mp_of_tapeIso_fires_iff` | `[propext, Quot.sound]` |
| `exists_first_nonzero` | `[propext, Classical.choice, Quot.sound]` |
| `mp_of_exists_first_nonzero` | `[propext]` |
| `shift_of_not_eventuallyConst` | `[propext, Classical.choice, Quot.sound]` |
| `mp_of_shift_of_not_eventuallyConst` | `[propext, Quot.sound]` |
| `Motion.three_of_not_runClose` | `[propext, Classical.choice, Quot.sound]` |
| `Motion.em_of_three_of_not_runClose` | *does not depend on any axioms* |
| `MemGraph.flipLoops_flipLoops` | `[propext, Classical.choice, Quot.sound]` |
| `MemGraph.em_of_flipLoops_flipLoops` | `[propext]` |
| `Motion.not_acc_iff_reaches_cycle` | `[propext, Classical.choice, Quot.sound]` |
| `Motion.em_of_not_acc_iff_reaches_cycle` | `[propext, Quot.sound]` |
| `orbit_dichotomy` | `[propext, Classical.choice, Quot.sound]` |
| `wem_of_orbit_dichotomy` | `[propext, Quot.sound]` |
| `bot_covBy_top_two` | `[propext, Classical.choice, Quot.sound]` |
| `em_of_bot_covBy_top_two` | `[propext]` |
| `descent_lands` | `[propext, Classical.choice, Quot.sound]` |
| `PerCarrier.em_of_descentAt_all` | `[propext, Quot.sound]` |

Every row is printed by `ZeroParadox/AxiomProfile.lean` § 0.

**Own:** the category-theory face takes its choice from a bare `classical` written in
framework source (`ZeroParadox/Category/Lawvere.lean`), not from Mathlib, and so do the die's
cut-to-piece at the least element of a partial order (`botCovered_botIntervalTwo_classical`), its
decision of where UP is defined (`Motion.registeredDecidable_of_classical`) and its selector of OVER
(`Motion.selectedTotal_of_classical`, whose proof also calls `Classical.choose` directly), all in
`ZeroParadox/Die.lean`; `MemGraph.loopDeadEnds_same_omegaLoop`
(`ZeroParadox/Settheory/HypersetOrder.lean`) takes its choice from a `by_cases` on whether a node has a
member, also written in framework source; and so do the theorems of cases 7 to 13 and 15 of
`ZeroParadox/Category/ChoiceCannotBe.lean` § IV (its § VI says why case 14 is not counted there),
from a `by_cases`, `by_contra` or
`Classical.byContradiction` each (`machine_trichotomy`, `exists_startBit_iff`, `tapeIso_fires_iff`,
`exists_first_nonzero`, `shift_of_not_eventuallyConst`, `Motion.three_of_not_runClose`,
`MemGraph.flipLoops_flipLoops`, `Motion.not_acc_iff_reaches_cycle`, `orbit_dichotomy`,
`bot_covBy_top_two`, `descent_lands`). Four of those are inherited as well, through library lemmas their proofs call
that carry `Classical.choice`: `shift_of_not_eventuallyConst` through
`Classical.not_not._simp_2` (an auto-generated name, declared in `Mathlib.Tactic.Push`, the equation
form of Lean core's `Classical.not_not`, reached by the proof's `push Not`; measured 2026-12-11), `Motion.not_acc_iff_reaches_cycle` through Mathlib's
`Finite.wellFounded_of_trans_of_irrefl`, `orbit_dichotomy` through Mathlib's
`Set.not_subsingleton_iff`, `Set.infinite_of_injective_forall_mem` and `instInfiniteNat`, and
`bot_covBy_top_two` through Mathlib's `eq_or_ne` (measured 2026-12-10, as the PROVENANCE comment in
`ZeroParadox/AxiomProfile.lean` § 0 records).

**Inherited, in the die:** `Motion.RegisteredComputable` and the theorems stated with it; their
footprints are printed in the purity block of `ZeroParadox/Die.lean`. `Motion.RegisteredComputable`
is a definition whose value is its statement, so its printed footprint is the statement's. The
choice enters through `Primcodable.bool`, the encoding of the `Bool` codomain, and not through
`Computable` itself: a statement assuming only `∃ d : ℕ → Bool, Computable d` carries
`Classical.choice`, while one assuming `∃ d : ℕ → ℕ, Computable d` is `[propext, Quot.sound]` (the two
statement-control `example`s after `#print axioms Computable.const` in `ZeroParadox/DieCannotBe.lean`
§ IX, with the measurement). The `ℕ`-valued variant and the footprint of the proof it uses are there
too.

⚠ **Do not read `no_witness_of_fixedPointFree`'s axiom-freedom as evidence the choice is avoidable.**
It is not a purer proof of the same statement — it *takes* a fixed-point-free map as a hypothesis,
where `fixedPointFree_of_nontrivial` *constructs* one. Purity of the consumer says nothing about the
supplier, and composing them returns `[propext, Classical.choice, Quot.sound]`. `LawvereTaboo.lean`
§ III reduces the general statement to weak excluded middle, so the `classical` there is
**essential** in the sense, and on the premise, of `ZeroParadox/Category/ChoiceCannotBe.lean` § IV.

**Reductions, not measurements:** `wem_of_fixedPointFree`, `em_of_wellOrder_comparable`,
`wem_of_botCovered_botIntervalTwo`, `Motion.em_of_registeredDecidable`, `Motion.em_of_selectedData`,
`MemGraph.em_of_loopDeadEnds_same_omegaLoop`, and the reductions of cases 7 to 13 and 15 (the `em_`, `mp_`
and `wem_` rows of the table above from `em_of_machine_trichotomy` on) each reduce a principle to a taboo, and they are themselves choice-free — a reduction that used choice
would establish nothing. What they make essential, and the premise it rests on, is stated once in
`ZeroParadox/Category/ChoiceCannotBe.lean` § IV.

⚠⚠ **Provenance and necessity are independent axes.** The reductions sit on *both* sides of
provenance: `fixedPointFree_of_nontrivial` and the die's `botCovered_botIntervalTwo_classical`,
`Motion.registeredDecidable_of_classical` and `Motion.selectedTotal_of_classical` spend the
framework's own bare `classical` (the last also `Classical.choose`, directly), and
`MemGraph.loopDeadEnds_same_omegaLoop` a `by_cases` written in framework source, and the theorems of
cases 7 to 13 and 15 a `by_cases`, `by_contra` or `Classical.byContradiction` written there, four of them
also library lemmas' (above), while well-order comparability spends **Mathlib's**, in
`InitialSeg.total`. **So, on § IV's premise, an
inherited dependence can be essential**, and *inherited* is not a synonym for *removable*.

| | own | inherited |
|---|---|---|
| **essential** (on § IV's premise) | `fixedPointFree_of_nontrivial`, `botCovered_botIntervalTwo_classical`, `Motion.registeredDecidable_of_classical`, `Motion.selectedTotal_of_classical`, `MemGraph.loopDeadEnds_same_omegaLoop`, the theorems of cases 7 to 13 and 15 | well-order comparability; beside their own, `shift_of_not_eventuallyConst`, `Motion.not_acc_iff_reaches_cycle`, `orbit_dichotomy`, `bot_covBy_top_two` |
| **statement-carried** (statement control, measured 2026-10-08; for `Motion.RegisteredComputable`, its printed footprint in `ZeroParadox/Die.lean`) | — | `c3_irreversible`, `t4_snap_orthogonal`, `fD_functor`, `fC_functor`, `snap_dichotomy`, `quine_dichotomy`; in the die, `Motion.RegisteredComputable` |
| **open** | — | the remaining analytic layers (e.g. `fB_functor`, whose statement is choice-free) |

The row answers necessity: **essential** means that the principle a theorem proves needs
`Classical.choice` at all, on § IV's premise. The column answers provenance: where the proof in hand
takes its choice from. In the essential row neither column names a route that is itself shown
necessary: for the four theorems in both columns of that row, the library lemmas are one route their
proofs take, and the framework's own `by_cases`, `by_contra` or `Classical.byContradiction` is another,
and the reduction says only that, on that premise, every proof of the principle reaches
`Classical.choice` by some route. In the statement-carried row the inherited dependence is forced by
the statement itself (below).

⚠ **A proof's footprint never establishes a principle's necessity.** `#print axioms` on a proof
reports what that proof used, not what a proof must use. (The statement control is a different
measurement: it establishes that no proof of a statement as written can drop the choice,
STATEMENT-CARRIED.) The accidental side needs an **exhibited clean proof**; the essential
side needs a **reduction**. So the reductions are the evidence on the necessity side, which
becomes "not removable" only on § IV's premise. Provenance (own versus inherited) is a separate question,
settled by the footprint table above read against the source.

For the statement-carried row no proof can drop the choice (`ZeroParadox/Category/ChoiceCannotBe.md`,
STATEMENT-CARRIED); the open question there is a restatement on a carrier whose statements are
choice-free. The ε₀ results of `ZeroParadox/Ordinal/Epsilon0MinMax.lean` and
`ZeroParadox/Ordinal/SnapNucleus.lean` are statement-carried too, though not rows of the table (their
statement controls, `epsilon0EqNfpBotStatement`, `epsilon0MinMaxStatement`,
`snapNucleusNonemptyStatement` and `snapNucleusBotStatement`, are printed in those files); for them
the restatement's two readings and the search record are in `ZeroParadox/Ordinal/SnapNucleus.md`
§ "Axiom footprint". Whether the *remaining* analytic-layer dependence is removable is an open question (UNCLASSIFIED) — see the README
Question Register and the `choice-probe` experiment, which found it mostly incidental in the one layer
classified so far. None of it is load-bearing for the core claims: those (`ZeroParadox/AxiomProfile.lean`
§ I) are proved without choice.
