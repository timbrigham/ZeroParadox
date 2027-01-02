# ZP-E formal inserts, and what T-SNAP does and does not carry

Overview for `ZeroParadox/Order/Snap.lean`. The Lean file holds the declarations, the Engineer's Take and
the per-declaration commentary; the results are described at each declaration, not listed again here.

## The three formal inserts

Cross-framework synthesis of ZP-A through ZP-D. Provides three formal inserts:

- DA-1 (Instantiation as Execution), closed given DP-2. Given its precondition, that the
  configuration reaching P₀ is a running machine's current configuration (Sense B) and not an inert
  string, c₀ → c₁ is D7's (T-SNAP Step 3), and DP-2 with `da1_minimal_path` shows the two
  configurations distinct while returning the same output value. DA-1 consumes the precondition and
  does not supply it; for occurrence, see the DA-1 row of `CLAIMS.md`. Three paths argue for the
  precondition and none derives it (ZP-E, DA-1 insert § IV):
  - Path 1 (structural, ZP-J T-EXEC + ZP-K): nothing external to ⊥ can execute ⊥, so if ⊥ executes
    at all, the executor is ⊥ itself; the premise "nothing external can execute ⊥" is the framework's
    requirement, not a theorem. That rules out an external executor, not an inert ⊥. Its Lean
    counterpart is `da1_closed_concrete`, which proves IsQuineAtom (bot : MachinePhase) and nothing
    computational. The self-executing reading splits: its identity half is retired, no code being
    equated with ⊥ and the code chart having its own occupants of the die's Quine-atom role, step by
    step: under the behaviour step `evalStepMotion` never a single code
    (`evalStepMotion_not_selfOnlyAt`), under its quotient by equal `eval` a class of codes for
    computable `eval`-respecting maps (`codes_vs_classes`), and under the self-printing step a single
    code (`exists_selfPrintsStepMotion_selfOnlyAt`), `ZeroParadox/Computability/Kleene.lean` § IX and § IX-b
    (the four levels: `ZeroParadox/Computability/Occurrence.md`, "Consequence 1");
    for whether ⊥ of `MachinePhase` actually executes, see the DA-1 row of `CLAIMS.md`.
  - Path 2 (informational), in two charts; the point chart's `Statement:` COINCIDENCE is named below. Depth chart, ZP-C L-INF: surprisal is unbounded in the
    ball-hierarchy depth n while each value is finite (`l_inf`, `ZeroParadox/Information/Surprisal.lean`).
    Point chart: at 0 of ℚ₂, the one point in every ball B(0, 2⁻ⁿ) of the chain centred at 0
    (`fB_bottom_is_limit`), the 2-adic additive valuation is ⊤ (`padic_addVal_bot`,
    `ZeroParadox/Valuation/ValuationAFA_Padic.lean`); `Statement:` COINCIDENCE, the floor carrying ⊤ at
    one point, is `infinitude_forces_infinite_complexity` at `q2InfinitudeFloor`. ⊥ of `MachinePhase`, c₀,
    corresponds to that point (the `l_inf` docstring). From this the framework argues that no finite
    interpreter holds ⊥ as a static description. The step from there to executing is a bridge principle of its own,
    which the framework does not adopt, which is neither AX-B1 nor a setting of the dial (⊥ of `L`'s chance of changing state, `p` or the stage chances `q n`), and which is not a premise of the Snap.
  - Path 3 (computational, ZP-C D1 + AIT): incompressibility rules out a shorter external
    generator, not an inert string, so this path does not derive executing from incompressibility.
    Its Lean counterpart is the machinePhaseKleene instance's botCode_is_quine field, a KleeneStructure
    requirement that constant codes also meet, not a witness of execution and not a second
    independent proof. Kolmogorov complexity is in the build for infinite tapes
    (`ZeroParadox/Information/BrudnoBridge.lean`, restating kolmogorov-complexity-lean:
    `MLRandom_fair_iff_le_KPPlain`, `brudno_fair_of_MLRandom`), and for each fixed prefix-free decoder
    almost every fair tape is incompressible (`ae_incompressible`, conjunct 2 of
    `tape_totality_two_faces`). The finite-string bound K(x | n) ≥ |x| at P₀ and a definition of P₀ are not
    stated in the corpus (not located as of 2026-11-24, searched: `def`/`theorem`/`lemma`/`abbrev` names
    matching Kolmogorov, incompress, P₀, P0 and entropyRate, and the text `condK`, over
    `ZeroParadox/**/*.lean`). The pinned kolmogorov-complexity-lean defines `Kolmogorov.condK`, so the
    bound is expressible there.

  The Lean counterparts of Paths 1 and 3 are carried together by `da1_paths_unified` as a
  conjunction; that they name one structural fact is the framework's reading. ZP-K states what is
  and is not proved.
- DA-2 (Instantiation Succession): algebraic characterisation of the ⊥ role across instantiations
- DA-3 (Perspective-Relative Cardinality): DA-3-D1 as a definition; DA-3-C1 is a
  candidate claim and is not formalised here

## T-SNAP, and the retirement of AX-1

AX-1 (Binary Snap Causality) is retired. Its content was split in two: the SHAPE of the snap is proved,
as Theorem T-SNAP; for whether the snap OCCURS, see the DA-1 row of `CLAIMS.md`.
`tsnap_holds_but_nothing_moves` shows T-SNAP does not carry it. Here the Binary Snap is ⊥ → ε₀ with ε₀
the running phase c₁ of MachinePhase, the first state above ⊥ in the discrete-state chart. The cross-framework link is
established by giving `MachinePhase` (`ZeroParadox/Information/Surprisal.lean`) a `ZPSemilattice`
instance, which makes the join conjunct of T-SNAP a direct consequence of the semilattice bottom law
`bot_join` (`ZeroParadox/Order/Lattice.lean`). `t_snap_given` states two of T-SNAP's premises as
hypotheses: CC-1 (the start at ⊥) and occurrence at the first step.

## Once off a minimal point, a climbing sequence stays away from it

In plain terms: take a sequence that never goes down in a partial order, and a point with nothing below
it, a minimal point. The framework's case is the least point, ⊥ of the order: a least point is minimal
(`IsBot.isMin`). If at some stage the sequence is not at that point, it is never at it afterwards, and
the point is not the greatest lower bound of what remains. Where the sets `Set.Ici a` are closed, it is
not the limit either. An engineer's reading: a counter that only goes up stays at or above the value it
had when it left its minimum, and that value is a floor that is not at or below the minimum.

| Declaration | Direction |
| --- | --- |
| `monotone_off_isMin` | monotone, and off a minimal point `b` at stage `m`: never at `b` from `m` on, and `b` is the greatest lower bound of no later tail; one way |
| `monotone_off_isMin_not_clusterPt` | the same hypotheses, with the sets `Set.Ici a` closed: `b` is not a cluster point, hence not the limit; one way |
| `antitone_off_isMax`, `antitone_off_isMax_not_clusterPt` | the other end, by order dual: a descending sequence and a maximal point; one way |
| `state_sequence_off_bot` | the ZP form: a state sequence (`IsStateSequence`) and ⊥ of `L`, in the order `zpSemilatticeSup` builds, through T3 (`state_sequence_monotone`); one way |

The converse fails: 1, 2, 1, 2, … on ℕ stays away from 0 of ℕ and is not monotone.

Minimal is weaker than least: in two copies of ℕ with no relation between them, the 0 of the first copy
is minimal and not least, and the rule covers it (an `example` beside the rule).

### Controls

Each is an `example` beside the rule, and each is named for the hypothesis it tests.

- Monotone: doubling from 1 in ℤ_[2] is never 0 of ℤ_[2] and tends to it, its sizes strictly falling. This
  tests the limit half. Comparing by size it drops the partial order as well (1 and -1 have the same size).
- Minimal: -1, 0, 1, … on ℤ is off 0 of ℤ and then at it; 0 of ℤ is not minimal.
- Antisymmetry: on `Bool` with every pair related, an alternating sequence leaves a least point and
  returns.
- Closed `Set.Ici a`: in the indiscrete topology on ℕ the constant sequence at 1 tends to 0 of ℕ.

### Scope

The minimal point is that of the order in use. Compare elements of ℤ_[2] by size: 0 of ℤ_[2] is least
and doubling descends toward it, so the hypothesis that the sequence is monotone fails. That comparison
is also only a preorder (1 and -1 have the same size), so the partial-order hypothesis fails there too;
the sizes themselves lie in a linear order. By divisibility 0 of ℤ_[2] is greatest and doubling climbs
toward it. The snap arc's images in ℤ_[2] return in the limit to the same 0 they start from
(`snap_arc_z2_loop`, `ZeroParadox/Ordinal/CnfBridge.lean`).

Nearby statements: `join_run_never_returns` (`ZeroParadox/Valuation/PolePassage.lean`), the
never-at-⊥-of-`L` half for a join run from stage 1; the no-later-stage `example` for state sequences in
`ZeroParadox/DieCannotBe.lean`; `c3_irreversible` (`ZeroParadox/Valuation/Padic.lean`), about continuous
paths; `unit_orbit_not_tendsto_zero` (`ZeroParadox/Valuation/ContractionRate.lean`), about norm-one
multipliers on ℚ_[2]. Three in `ZeroParadox/Information/Dial.lean` are about sets and families, with no
sequence: on a linear order where ⊥ is covered, no set avoiding ⊥ has ⊥ as greatest lower bound (an
`example`); the next `example` there has the same exclusion on `WithBot (Bool × Bool)`, which is not
linear; and `bool_bot_not_isGLB`, later in the file, has it for nonempty families in `Bool`. The near relative
in Mathlib is `IsGLB.isPredPrelimit_of_notMem`, on a linear order: a greatest lower bound of a set that
does not contain it is covered by no element (`Order.IsPredPrelimit`).

### Credit and search record (2026-12-25)

These are short consequences of standard order facts. Maps with `x ≤ g x` are called extensive,
inflationary or progressive; that their iterates climb is Mathlib's
`Function.monotone_iterate_of_id_le`. The nearest Mathlib lemma known for the limit half is
`Monotone.ge_of_tendsto`: a monotone function on a directed order lies below its limit. For the greatest
lower bound half it is `Monotone.map_isLeast`, one step away: `(hs.map_isLeast isLeast_Ici).isGLB` says
that the greatest lower bound of the tail from `k` is `s k`.

The not-approached half as a statement of its own was not located as of 2026-12-25, searched as follows.

- This corpus: the never-at-the-least-point half is in the statements above; for the other half, the three
  in `Dial.lean` are the nearest.
- The pinned Mathlib: `exact?`, with `import Mathlib`, closed none of four goals. For `s : ℕ → α`
  monotone in a partial order, `b` minimal and `s m ≠ b`: `s n ≠ b` from `m ≤ n`;
  `¬ IsGLB (s '' Set.Ici m) b`; and, with `ClosedIciTopology α`, `¬ Tendsto s atTop (𝓝 b)`. For `s`
  monotone in a preorder with `ClosedIciTopology α`: `s m ≤ b` from `MapClusterPt b atTop s`.
  LeanExplore, "a monotone sequence that leaves a minimal element never returns to it and does not
  converge to it": no confident match.
- GitHub code search: "inflationary" with "fixed point" in Agda (15 results, 10 seen), Isabelle (2) and
  Coq (58, 10 seen), and "≤ f x" with "≠ ⊥" and iterate in Lean (17, 10 seen): none states it.
- 84 pinned public repositories: as of 2026-12-25, 226 files contain the words `Monotone`, `IsGLB` and
  `Ici`, and no line in them matches `¬ ?IsGLB`.
- Metamath `set.mm` and `iset.mm`, for the three names of such maps: 0. theoremsearch, informal and
  formal phrasings: fixed-point theorems, and suprema and limits of monotone sequences. Reservoir, a
  local index of papers, and one web search: nothing.

## When nothing crosses the edge of a minimal point

In plain terms: take a map that never moves a point down, a point `b` with nothing below it, and the set
of all the other points. Nothing in that set is ever sent to `b`. Something outside it can be sent in, and
the only point outside is `b` itself. So the set exchanges nothing with the rest exactly when `b` does not
move.

A set that is its own preimage under a map is called completely invariant; a set that the map sends into
itself is called forward invariant. An engineer's reading: forward invariant is a one-way valve, completely
invariant is a wall.

| Declaration | Direction |
| --- | --- |
| `inflationary_mapsTo_off_isMin` | `x ≤ g x` everywhere and `b` minimal: the points other than `b` are forward invariant; one way |
| `preimage_off_isMin_eq_iff` | for such a `g`, they are completely invariant iff `g b = b`; both directions |
| `run_stays_iff_preimage_eq` | a run from `b`, with a map of that kind at each stage that may differ from stage to stage, stays at `b` iff they are completely invariant under the map of every stage; both directions |
| `state_sequence_stays_iff` | the ZP form: joins that may differ at each stage, from ⊥ of `L`; both directions |
| `monotone_leaves_start_once` | a monotone sequence in a partial order that is somewhere off its starting point leaves that point at exactly one stage, minimal or not; one way |

`Reading:` taking the snap as the step off ⊥ of `L`, a run that snaps has a stage at which the points other
than ⊥ of `L` are forward invariant and not completely invariant. They are never left, and they are entered
once. That the snap occurs is not in these statements; for that, see the DA-1 row of `CLAIMS.md`.

Controls, each an `example` beside the declarations. In the first three the map fixes the point named, and
the other points are neither forward invariant nor completely invariant, so each breaks both
`inflationary_mapsTo_off_isMin` and `preimage_off_isMin_eq_iff`.

- `x ≤ g x`: the constant map to `false` on `Bool`, at the minimal point `false`.
- Minimal: `x ↦ max x 0` on ℤ, at 0 of ℤ; it has `x ≤ g x` everywhere.
- Antisymmetry: on `Bool` with every pair related, the constant map to `false`, at `false`; it has `x ≤ g x`
  everywhere, and `false` is minimal.
- For `monotone_leaves_start_once`: 0, 1, 0, 1, … on ℕ is not monotone and leaves 0 more than once; on
  `Bool` with every pair related, an alternating sequence is monotone and leaves `false` more than once.

That a run stays at `b` iff every stage's map fixes `b` needs no order (an `example`). The order is what
turns "fixes `b`" into complete invariance, and what makes the leaving happen once.

The other end, a map that never moves a point up and a maximal point, is an `example` by order dual.

Nearby statements: `never_floor_of_le_map` (`ZeroParadox/Givens.lean`), forward invariance of the
points that are not least, in any preorder; `reverse_selfOnlyAt_ofFun_iff` (`ZeroParadox/Information/ForgetConfirm.lean`), the
preimage condition at the single point, with no order; `oneWay_closed_iff` and `oneWay_not_complemented`
(`ZeroParadox/Die.lean`), one-way closure for a motion on two states; `joinMotion_faces` (`ZeroParadox/Order/SnapMotion.lean`), that ⊥ of `α`
leaves under the join with `a` iff `a` is not ⊥ of `α`.

### Credit and search record (2027-01-01)

These are short consequences of standard facts. The names:

- Forward invariant and completely invariant: R. Stankewitz, "Completely invariant sets of normality for
  rational semigroups", arXiv:math/9810099v1, Definition 2, p. 2, where completely invariant asks that the
  image and the preimage both lie in the set; that is the same as the set being its own preimage.
- For maps that change with the stage, the corresponding names are in P. Chiranjeevi and R. Gupta, "Various
  notions of topological transitivity in non-autonomous and generic dynamical systems", arXiv:2501.11359v1. A
  non-autonomous discrete dynamical system there is a compact metric space with a sequence of continuous maps
  (p. 2); neither assumption is made here. A set sent into itself by the map of every stage is strong +
  invariant, and one that contains its preimage under every stage's map is strong − invariant, Definition 2.2
  (ii) and (iv), p. 5. Their Lemma 2.6 (ii), pp. 8 and 9, for surjective maps, says that a set is its own
  preimage under every stage's map iff it is both, the condition in `run_stays_iff_preimage_eq`.
- In program logic a predicate that holds forever once established is called stable: L. C. Paulson,
  "Mechanizing UNITY in Isabelle", p. 2 of the author's copy.

Forward invariance is one step from Mathlib: `IsMin.eq_of_le` gives it at a minimal point, and
`ne_bot_of_le_ne_bot` at a least element. In program logic, `strict_increasingD` in Isabelle's
`HOL/UNITY/UNITY.thy` (seL4/isabelle at `fa7495c0`) says that if a function of the state with values in the
naturals never falls under any action of a program, then "greater than `z`" is stable; at `z = 0`, with the
state itself as the function, it is the same line on the naturals. Mathlib's
`Nat.exists_not_and_succ_of_not_zero_of_exists` gives a stage at which the sequence leaves, and
`Monotone.eq_of_ge_of_le`, that a monotone map is constant between two equal values, gives that there is only
one. The nearest relative located in another project is in TauCetiProject/TauCeti at `a58a4a25`,
`TauCeti/Data/Fin/Crossing.lean`: along a finite monotone path in a preorder at most one step crosses a given
value (`Monotone.eq_of_castSucc_le_and_lt_succ`), and on a linear order a path that starts at or below a value
and ends above it has a decreasing step or crosses the value in exactly one step. Here the sequence is infinite,
the order is partial and the value is the start.

Not located as worded, as of 2027-01-01, searched as follows: `preimage_off_isMin_eq_iff`,
`run_stays_iff_preimage_eq`, `state_sequence_stays_iff` and `monotone_leaves_start_once`. The searches were run
for the first two and for the fourth in a form with a minimal start; the third is an instance of the second.
`exact?` and the searches in the last item were run for the fourth as it stands.

- This corpus: the statements under "Nearby statements".
- The pinned Mathlib: `exact?`, with `import Mathlib`, closed none of the first, second and fourth; it was not
  tried on the third, which is an instance of the second.
- GitHub code search, with results in brackets; where more than ten, the first ten were seen. Lean,
  by file extension: "inflationary IsMin MapsTo" (0), "inflationary bot IsFixedPt iterate" (63); by GitHub's
  language label: "stable unless UNITY" (79). By extension, Agda: "inflationary fixed minimal" (7); Rocq:
  "inflationary Lemma Qed bottom" (4); Isabelle: "inflationary bottom minimal" (0). None of those seen states
  them.
- GigaLean, snapshot `snap-745f2ca816b190d5`, by name fragment: "inflationary" and "nonautonomous" (each cut
  off at 100), "preimage_compl_singleton" (2), "unique_crossing" (cut off at 40), "stable_unless" and
  "leaves_once" (0). None of those seen states them.
- Pinned public repositories, 87 of them as of 2027-01-01, for files with "inflationary" or "progressive",
  with "minimal", "IsMin" or "bottom", and with "fixed" or "iterate": 146, the first 20 seen; none of those
  states them. A GitHub search for "inflationary" limited to 16 of the repositories this project cites,
  not all of them, in two queries: 52 and 126 results, 30 seen of each; none of those seen states them.
- Metamath `set.mm` and `iset.mm` at `08c56fb6`: "inflationary", "progressive" and "nonautonomous", 0.
- theoremsearch, informal and formal phrasings; LeanExplore, data of 2026-07-14; a local index of papers; web
  searches: lemmas on order, fixed points, preimages, complements and monotone sequences, and definitions.
  Acosta and Gómez-Ramos, "Invariant sets in nonautonomous discrete dynamical systems" (Topology and its
  Applications, 2025), was not read.
- Reservoir, by package name, description and keywords: "fixed point" (0), "transition system" (1), "temporal
  logic" (1), "dynamical" (3). Of these only mcdoll/DynamicalSystems was opened, at `6b37ab42`, searched by
  pattern: it has forward invariance over a set of times, not these statements.
- `monotone_leaves_start_once` without minimality. GitHub code search in Lean, by file extension, this project
  left out: "∃! n" Monotone "n + 1" "≠" (133, ten seen); "Monotone" "∃! n" "= b" "succ" "unique" PartialOrder
  (23, ten seen); "eq_of_ge_of_le" "∃!" Monotone, Mathlib left out too (2, both in TauCeti, the relative above).
  In Agda, Rocq and Isabelle, two phrasings each, one unrelated result in all. GigaLean, same snapshot, by name
  fragment: "unique_jump" (7), "unique_transition" (10), "unique_step" (64), "existsUnique" with "Monotone" (3),
  "eq_of_ge_of_le" (2); "crossing" with "Monotone" timed out, so it says nothing. The pinned repositories, as of
  2027-01-01: 37 declarations with "Monotone" and a unique existence, 20 seen. LeanExplore, theoremsearch, the
  index of papers, Reservoir and one web search. None of those seen states it.
