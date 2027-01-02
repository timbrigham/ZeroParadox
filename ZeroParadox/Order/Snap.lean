import ZeroParadox.Order.Lattice
import ZeroParadox.Valuation.Padic
import ZeroParadox.Information.Surprisal
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Order.Atoms
import Mathlib.Tactic
import ZeroParadox.Order.AdjointTemplate

/-!
# ZP-E: Bridge Document

## Engineer's Take

By wiring together the state changes out of ZPC and the mandatory increments in
ZPA, it turned AX-1 into a theorem we can prove instead of an axiom. In
programming you can have a state change eventually return to non-running.
However, once a program is executed, it's executed. It doesn't change the fact
that it executed at one point in the past. DA-1, DA-2, and DA-3 need to be
treated as forward references. These were not solved until a much later point.
DA-1 is addressed in ZPJ and ZPK. DA-2 is addressed in ZPI.

---

## Formal Overview
AX-1 is retired: the SHAPE of the snap is proved (`t_snap_derived`, `t_snap_given`), and that the snap OCCURS follows
from the occurrence commitment together with DA-1, not from T-SNAP (`tsnap_holds_but_nothing_moves`).
`Reading:` CARRIER — the occurrence commitment, in two charts. Execution chart: instantiation occurs (Sense B, a
running configuration). Slot chart: the realized run has fired at least once, the hypothesis `hw` of
`t_snap_of_fires_once` (`ZeroParadox/Information/CrossingTrials.lean` § VIII), which, with `φ` sending `false` to ⊥ of
`L` and `true` to a point other than ⊥ of `L`, gives `t_snap_given`'s `hcc1` and `hocc`; if `0 < p ≤ 1` firing has probability one (`trials_fires_once`), and a particular tape need not fire (the
all-`false` tape). `Reading:` CARRIER — the two charts correspond; a firing is not proved to be an execution event. The firing step is the step at which the waiting computation `toComp (det w)` halts (`toComp_det_results_iff_slotRun`); that is when, not what.
The inserts DA-1, DA-2, DA-3 and the cross-framework link: `ZeroParadox/Order/Snap.md`.
-/

namespace ZeroParadox

open ZeroParadox ZPSemilattice
open ZeroParadox

/-! ## I. MachinePhase as a ZPSemilattice

The formal cross-framework bridge. ZPC's MachinePhase (two-element type: initial,
running) satisfies all four ZPA axioms A1–A4. Under this instance:
- bot  = initial = c₀  (⊥ of `MachinePhase`)
- join = the binary maximum (running absorbs; initial is identity)
- ε₀   = running = c₁  (the state off ⊥ of `MachinePhase`)
This makes T-SNAP type-theoretically grounded: ⊥ ∨ ε₀ = ε₀ is definitional. -/

-- [ZP-CUSTOM] instance: ZPSemilattice MachinePhase | reason: The cross-framework bridge. MachinePhase is one of two two-element inductives in ZeroParadox/Information/Surprisal.lean (the other is BinaryState); giving it a ZPSemilattice instance makes T-SNAP (bot_join applied to MachinePhase) a direct consequence of ZP-A's A4. AX-1 is retired: its shape is proved as T-SNAP, and that the snap occurs is stated separately: it follows from the occurrence commitment (instantiation occurs) together with DA-1 (closed given DP-2). No Mathlib lattice instance exists for MachinePhase.
instance machinePhaseZPS : ZPSemilattice MachinePhase where
  join x y := match x, y with
    | .initial, y       => y
    | x,        .initial => x
    | .running, .running => .running
  bot := .initial
  join_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  join_comm  := by intro x y;   cases x <;> cases y              <;> rfl
  join_idem  := by intro x;     cases x                          <;> rfl
  bot_join   := by intro x;     cases x                          <;> rfl

-- `Statement:` CONTROL, the carrier does not fix which phase is ⊥: with the join flipped (running the
-- identity, initial absorbing) `MachinePhase` carries another `ZPSemilattice` whose ⊥ is `c₁`.
-- `l_run` (c₀ ≠ c₁) holds under either instance.
example : ∃ inst : ZPSemilattice MachinePhase, inst.bot = c₁ :=
  ⟨{ join := fun x y => match x, y with
        | .running, y => y
        | x, .running => x
        | .initial, .initial => .initial
     bot := .running
     join_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
     join_comm := by intro x y; cases x <;> cases y <;> rfl
     join_idem := by intro x; cases x <;> rfl
     bot_join := by intro x; cases x <;> rfl }, rfl⟩

-- `Statement:` this carrier HAS a top: `running` has nothing strictly above it, so ZP-A's optional
-- hypothesis `HasNoTop` fails here. AX-G1's no-terminal half is therefore not supplied by ZP-A.
example : ¬ HasNoTop MachinePhase := by
  intro h; obtain ⟨y, hle, hne⟩ := h MachinePhase.running
  cases y <;> simp_all [ZPSemilattice.le]

/-! ## I-DA1. DA-1 — Derived Proposition: Instantiation as Execution

Given its precondition, that the configuration reaching P₀ is a running machine's current
configuration (Sense B), one act of instantiation moves the machine from c₀ to c₁ with the same
output value (ZP-E, DA-1 insert § IV). The precondition is what the occurrence commitment asserts; DA-1
consumes it and does not supply it, and c₀ → c₁ given it is D7's. Formal core: DP-2 and
`da1_minimal_path` (§ VI), which takes no hypothesis. Paths 1 to 3 argue for the precondition and
none derives it: `ZeroParadox/Order/Snap.md`. -/

/-! ## II. T-SNAP — the Shape of the Binary Snap (AX-1 is retired)

Status: DERIVED — cross-framework.
Dependencies: l_run and tq_ih (`t_snap_derived`); ZPA A4, bot_join (`t_snap_join`, `t_snap_given`). -/

/-- T-SNAP (algebraic core): In any ZPSemilattice, ⊥ joined with ε₀ gives ε₀.
    The Binary Snap ⊥ → ε₀ is modelled as the join ⊥ ∨ ε₀ = ε₀.
    Immediate from A4 (bot_join). -/
theorem t_snap_join {L : Type*} [ZPSemilattice L] (ε₀ : L) :
    join (bot : L) ε₀ = ε₀ :=
  bot_join ε₀

/-- T-SNAP (concrete): In the MachinePhase semilattice, c₀ ∨ c₁ = c₁.
    The Binary Snap is exactly the join transition initial → running. -/
theorem t_snap_machine : join c₀ c₁ = c₁ := rfl

/-- T-SNAP (derived): Assembly theorem.
    (1) c₀ ≠ c₁  — ZPC L-RUN: c₀ ≠ c₁, so the step from ⊥ of `MachinePhase` (c₀) to c₁ is a state change off it.
    (2) c₁ ≠ c₀  — ZPC TQ-IH: the same fact read from c₁.
    (3) join c₀ c₁ = c₁  — the snap is a valid join transition (A4/bot_join).
    Conclusion: the Binary Snap's shape is derived; that it occurs follows from the occurrence
    commitment together with DA-1. -/
theorem t_snap_derived :
    c₀ ≠ c₁ ∧ c₁ ≠ c₀ ∧ join c₀ c₁ = c₁ :=
  ⟨l_run, tq_ih, rfl⟩

/-! ### NO-GO gauge — T-SNAP constrains the SHAPE of a transition, not that one occurs

`t_snap_derived` is `⟨l_run, tq_ih, rfl⟩`, where `l_run` is `by decide`: it proves the two
phases are distinct and that the join absorbs, and neither asserts that the machine ever moves.
The counter-model below makes that checkable: T-SNAP is *true* in a dynamics where nothing happens.
Occurrence follows from the occurrence commitment together with DA-1; the step from unbounded
surprisal to executing is a separate, unadopted bridge principle (ZP-E, DA-1 Path 2). The
computational face: `ZeroParadox/Computability/Occurrence.lean`. -/

/-- A dynamics on machine phases under which nothing ever changes. -/
def stuckPhase : MachinePhase → MachinePhase := id

/-- **The gauge.** T-SNAP holds while nothing moves: the phases are distinct, the join
    absorbs, and every state is a fixed point of the dynamics. So T-SNAP cannot be cited as
    showing the snap *occurs*. -/
theorem tsnap_holds_but_nothing_moves :
    (c₀ ≠ c₁ ∧ c₁ ≠ c₀ ∧ join c₀ c₁ = c₁) ∧ (∀ p : MachinePhase, stuckPhase p = p) :=
  ⟨t_snap_derived, fun _ => rfl⟩

/-- T-SNAP with two of its commitments as hypotheses, over any ZPSemilattice: CC-1 (`hcc1`, the
    sequence starts at ⊥) and occurrence at the first step (`hocc`, the step at index 1 is taken).
    The two inequalities restate `hocc`; only the join conjunct is derived, from A4 (`bot_join`). -/
theorem t_snap_given {L : Type*} [ZPSemilattice L] (S : ℕ → L)
    (hcc1 : S 0 = bot) (hocc : S 1 ≠ S 0) :
    S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1 :=
  ⟨fun h => hocc h.symm, hocc, by rw [hcc1]; exact bot_join _⟩

-- Statement: in the occurrence commitment's slot chart, `t_snap_of_fires_once`
-- (`ZeroParadox/Information/CrossingTrials.lean` § VIII) supplies `hcc1` and `hocc` from a tape that
-- fired at least once, with `φ` sending `false` to ⊥ of `L` and `true` to a point other than ⊥ of
-- `L`; its sequence steps once, at index 1, and stays, so it is not an
-- `IsStrictStateSequence` (the example in `ZeroParadox/Order/SnapCannotBe.lean` § II).

-- Statement: `t_snap_derived` is the instance at the sequence `c₀, c₁, c₁, …`, chosen to move: `hcc1` is `rfl` and `hocc` is `c₁ ≠ c₀`.
example : c₀ ≠ c₁ ∧ c₁ ≠ c₀ ∧ join c₀ c₁ = c₁ :=
  t_snap_given (fun n => if n = 0 then c₀ else c₁) rfl (by decide)

-- Statement: `MachinePhase` does not discharge `hocc`: a state sequence in it starts at ⊥ and never steps. Generic form: over any ZPSemilattice the constant sequence is a state sequence and not a strict one, the no-top NO-GO gauge in `ZeroParadox/Valuation/SemilatticeInstance.lean`.
example : ∃ S : ℕ → MachinePhase, S 0 = bot ∧ IsStateSequence S ∧ ∀ n, S (n + 1) = S n :=
  ⟨fun _ => bot, rfl, ⟨fun _ => bot, fun _ => (bot_join bot).symm⟩, fun _ => rfl⟩

-- Statement: without `hocc` the conclusion fails; the sequence that stays at ⊥ refutes it.
example : ¬ ∀ S : ℕ → MachinePhase, S 0 = bot → S 0 ≠ S 1 := fun h => h (fun _ => bot) rfl rfl

-- Statement: without `hcc1` (and with no dynamics) the join conjunct fails.
example : ¬ ∀ S : ℕ → MachinePhase, S 1 ≠ S 0 → join (S 0) (S 1) = S 1 := fun h =>
  absurd (h (fun n => if n = 0 then c₁ else c₀) (by decide)) (by decide)

-- Statement: given the dynamics instead of CC-1, the shape holds at any step that is taken.
example {L : Type*} [ZPSemilattice L] (S : ℕ → L) (hS : IsStateSequence S) (n : ℕ)
    (hocc : S (n + 1) ≠ S n) : S n ≠ S (n + 1) ∧ join (S n) (S (n + 1)) = S (n + 1) :=
  ⟨fun h => hocc h.symm, state_sequence_monotone S hS n⟩

-- Statement: `hocc` forces at least two points in the carrier (`Nontrivial L`).
example {L : Type*} [ZPSemilattice L] (S : ℕ → L) (hocc : S 1 ≠ S 0) : Nontrivial L :=
  ⟨⟨S 1, S 0, hocc⟩⟩

/-- ZP-A's induced order D1 (`le x y ↔ join x y = y`) as Mathlib's `SemilatticeSup`, by `SemilatticeSup.mk'`
    from A1–A3. An `abbrev` (a reducible def), not an instance: a carrier such as ℕ has its own. -/
abbrev zpSemilatticeSup (L : Type*) [ZPSemilattice L] : SemilatticeSup L :=
  @SemilatticeSup.mk' L ⟨join⟩ join_comm join_assoc join_idem

/-- `bot` is least in that order, by A4 (`bot_join`). -/
abbrev zpOrderBot (L : Type*) [ZPSemilattice L] : @OrderBot L (zpSemilatticeSup L).toLE :=
  @OrderBot.mk L (zpSemilatticeSup L).toLE ⟨bot⟩ bot_join

-- Statement: that order is D1, by definition.
example {L : Type*} [ZPSemilattice L] (x y : L) : (zpSemilatticeSup L).le x y ↔ le x y := Iff.rfl

/-- T-SNAP with a third commitment, the cover `hcov`: `S 1` covers `S 0` in ZP-A's induced order.
    With CC-1 (`hcc1`) the step is a cover of `bot`, AX-B1's form (`HasFirstStep`). No binder of
    `t_snap_given` supplies `hcov` (the ℕ run in `ZeroParadox/Order/SnapCannotBe.lean`).
    Reading: prior art, Winskel, *Event structures*, LNCS 255 (1987), p. 336: a cover adds one event
    to a configuration, and each strict inclusion `x ⊂ y` passes through a cover of `x` (Lemma
    1.1.11, p. 329). A run's step here need not be one, so `hcov` is assumed. -/
theorem t_snap_given_cover {L : Type*} [ZPSemilattice L] (S : ℕ → L)
    (hcc1 : S 0 = bot) (hocc : S 1 ≠ S 0) (hcov : letI := zpSemilatticeSup L; S 0 ⋖ S 1) :
    (S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
      letI := zpSemilatticeSup L; (bot : L) ⋖ S 1 :=
  ⟨t_snap_given S hcc1 hocc, hcc1 ▸ hcov⟩

-- Statement: so `S 1` is an atom, by Mathlib's `bot_covBy_iff` (`[propext, Classical.choice, Quot.sound]`).
example {L : Type*} [ZPSemilattice L] (S : ℕ → L) (hcc1 : S 0 = bot) (hocc : S 1 ≠ S 0)
    (hcov : letI := zpSemilatticeSup L; S 0 ⋖ S 1) :
    letI := zpSemilatticeSup L; letI := zpOrderBot L; IsAtom (S 1) := by
  letI := zpSemilatticeSup L; letI := zpOrderBot L
  exact bot_covBy_iff.1 (t_snap_given_cover S hcc1 hocc hcov).2

-- Statement: `hcov` implies `hocc`, since a cover is strict. The converse fails: the ℕ run in
-- `ZeroParadox/Order/SnapCannotBe.lean`.
example {L : Type*} [ZPSemilattice L] (S : ℕ → L) (hcov : letI := zpSemilatticeSup L; S 0 ⋖ S 1) :
    S 1 ≠ S 0 := by
  letI := zpSemilatticeSup L; exact hcov.1.ne'

-- Statement: at any step, a cover is an atom of the up-set above the state it leaves, the
-- iterative bottom `S n` (Mathlib's `covBy_iff_atom_Ici`).
example {L : Type*} [ZPSemilattice L] (S : ℕ → L) (n : ℕ)
    (hcov : letI := zpSemilatticeSup L; S n ⋖ S (n + 1)) :
    letI := zpSemilatticeSup L; IsAtom (⟨S (n + 1), hcov.le⟩ : Set.Ici (S n)) := by
  letI := zpSemilatticeSup L; exact (covBy_iff_atom_Ici hcov.le).1 hcov

/-- Statement: in `MachinePhase`, `t_snap_derived`'s run `c₀, c₁, c₁, …` meets all three binders
    of `t_snap_given_cover`: the T-SNAP triple holds and `c₁` covers ⊥ of `MachinePhase` (= `c₀`)
    in ZP-A's induced order. -/
theorem t_snap_derived_cover : (c₀ ≠ c₁ ∧ c₁ ≠ c₀ ∧ join c₀ c₁ = c₁) ∧
    letI := zpSemilatticeSup MachinePhase; (bot : MachinePhase) ⋖ c₁ := by
  refine t_snap_given_cover (fun n => if n = 0 then c₀ else c₁) rfl (by decide) ?_
  letI := zpSemilatticeSup MachinePhase
  refine ⟨⟨rfl, by decide⟩, fun c h1 h2 => ?_⟩
  cases c
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

-- Statement: the sequence that stays at ⊥ fails `hcov`, and its `S 1` is not an atom.
example {L : Type*} [ZPSemilattice L] :
    letI := zpSemilatticeSup L; letI := zpOrderBot L;
      ¬ ((bot : L) ⋖ bot) ∧ ¬ IsAtom (bot : L) := by
  letI := zpSemilatticeSup L; letI := zpOrderBot L
  exact ⟨fun h => lt_irrefl _ h.1, fun h => h.1 rfl⟩

-- Statement: `t_snap_given` needs no cover: on `ℚ≥0` under `max`, a densely ordered join-semilattice whose ⊥
-- is 0 of `ℚ≥0`, the triple holds at the step 0 → 1/2 while nothing covers 0 (compare `t_snap_derived_cover`).
example :
    letI : ZPSemilattice NNRat := ⟨max, 0, max_assoc, max_comm, max_self, fun x => max_eq_right (zero_le (a := x))⟩
    ((0 : NNRat) ≠ 1 / 2 ∧ (1 / 2 : NNRat) ≠ 0 ∧ join (0 : NNRat) (1 / 2) = 1 / 2) ∧
      ¬ ∃ y : NNRat, @CovBy NNRat (zpSemilatticeSup NNRat).toLT 0 y := by
  letI : ZPSemilattice NNRat := ⟨max, 0, max_assoc, max_comm, max_self, fun x => max_eq_right (zero_le (a := x))⟩
  have key : ∀ a b : NNRat, @LT.lt NNRat (zpSemilatticeSup NNRat).toLT a b ↔ a < b := fun a b => by
    show (max a b = b ∧ ¬ max b a = a) ↔ a < b
    rw [max_eq_right_iff, max_eq_right_iff]
    exact ⟨fun h => not_le.1 h.2, fun h => ⟨h.le, not_le.2 h⟩⟩
  refine ⟨t_snap_given (fun n => if n = 0 then 0 else 1 / 2) rfl (by norm_num), ?_⟩
  rintro ⟨y, h⟩
  obtain ⟨c, h1, h2⟩ := exists_between ((key 0 y).1 h.1)
  exact h.2 ((key 0 c).2 h1) ((key c y).2 h2)

/-- T-SNAP (irreversibility): Algebraic form of ZP-A R1 (no subtraction operator).
    If x ≼ y and x ≠ y, no join from y can return to x.
    A different fact. `Statement:` CARRIER: total disconnectedness forbids a continuous path between
    distinct points, either way round, so it supplies no direction (`disconnectedness_forbids_path`,
    `ZeroParadox/Valuation/BranchingSnapChain.lean`).

    **Scope — which slot ⊥ occupies changes the answer (Tim, 2026-07-31).** The statement is
    parametric in `x y`, holding at every comparable pair, and
    `ZeroParadox/Valuation/IrreversibilityProbe.lean` (§ "Order face — forced in every model")
    grades it accordingly: *"just
    antisymmetry — it holds in every model, so it is forced by the order axioms, not independent."*
    ⊥ can occupy either slot, and the two instances behave oppositely:
    * `y := ⊥` — `le x ⊥` and `x ≠ ⊥` cannot both hold, so this instance is **vacuous**. ⊥'s
      down-set is the singleton `{⊥}`: there is nothing below it to subtract.
    * `x := ⊥` — `le ⊥ y` holds for every `y` (`bot_le`), so for any `y ≠ ⊥` the instance is
      **live**, and says no join from `y` returns to the bottom. This is the framework's headline
      reading, indexed at `ZeroParadox/Order/SnapCannotBe.lean` (the `t_snap_irreversible` line).
      The direction is the order's: `disconnectedness_forbids_path` holds either way round.

    `Reading:` R1 has two faces here — its *subtraction* face is empty at ⊥ and has content at every
    other element, while its *no-return* face is exactly the snap's
    irreversibility. Directionality needs two comparable points; at ⊥ alone `le` is reflexive only,
    so there is no strict pair. Where ⊥ has a cover, `⊥ ⋖ a` (`HasFirstStep`,
    `ZeroParadox/Reals/OrderedField.lean`) is a first strict pair; `ℚ≥0` under `max` has strict pairs
    and no cover of its ⊥ (the `example` before this theorem) — note the order:
    `ZPSemilattice`'s `le` is a def with no `LT` instance, so `⋖` over it is stated in the order
    `zpSemilatticeSup` builds (`t_snap_given_cover`). -/
theorem t_snap_irreversible {L : Type*} [ZPSemilattice L] {x y : L}
    (hle : le x y) (hne : x ≠ y) :
    ¬∃ z : L, join y z = x := by
  intro ⟨z, hz⟩
  -- If join y z = x, then y ≼ x: join y x = join y (join y z) = join (join y y) z
  --   = join y z = x. So le y x. Combined with le x y, antisymmetry gives x = y.
  have hyx : le y x := show join y x = x by
    rw [← hz, ← join_assoc, join_idem]
  exact hne (le_antisymm hle hyx)

-- Statement: an inflationary map on a partial order undoes no strict step, and fixes every maximal
-- point, a greatest one included (for closure operators, Mathlib's `ClosureOperator.closure_top`).
example {α : Type*} [PartialOrder α] (f : α → α) (hf : ∀ x, x ≤ f x) :
    (∀ x y, x < y → f y ≠ x) ∧ ∀ t, IsMax t → f t = t :=
  ⟨fun _ y hxy h => absurd (h ▸ hf y) (not_le_of_gt hxy), fun t ht => (ht.eq_of_le (hf t)).symm⟩

-- Statement: `t_snap_irreversible` is that first half at `f := (· ⊔ z)`, in the order
-- `zpSemilatticeSup` builds; neither ⊥ of `L` nor a valuation enters.
example {L : Type*} [ZPSemilattice L] {x y : L} (hle : le x y) (hne : x ≠ y) (z : L) :
    join y z ≠ x := by
  letI := zpSemilatticeSup L
  intro h
  exact absurd (h ▸ (le_sup_left : y ≤ y ⊔ z)) (not_le_of_gt (lt_of_le_of_ne hle hne))

-- Statement: the other chart: a map deflationary in the ZP order fixes ⊥ of `L` (Mathlib form,
-- in an `OrderBot`: `le_bot_iff`).
example {L : Type*} [ZPSemilattice L] (f : L → L) (hf : ∀ x, le (f x) x) : f bot = bot :=
  le_antisymm (hf _) (bot_le _)

-- Reading: two opposed arrows meeting at ⊥ of `L`. Join climbs away from it and cannot return;
-- a deflationary map, such as scale in the ℕ∞ model, descends toward it and fixes it (whether it
-- arrives there: the scale-iteration example in `ZeroParadox/Settheory/Model.lean`).

/-- `Statement:` for a monotone `s : ℕ → α` in a partial order and a minimal point `b` of `α`
    (`IsMin`; a least point is minimal, `IsBot.isMin`): if `s m ≠ b`, then `s n ≠ b` at every stage
    `n ≥ m`, and `b` is the greatest lower bound of no tail `s '' Set.Ici k` with `k ≥ m`. One way.
    No step map and no topology is assumed. -/
theorem monotone_off_isMin {α : Type*} [PartialOrder α] {s : ℕ → α} {b : α} {m : ℕ}
    (hs : Monotone s) (hb : IsMin b) (hm : s m ≠ b) :
    (∀ n, m ≤ n → s n ≠ b) ∧ ∀ k, m ≤ k → ¬ IsGLB (s '' Set.Ici k) b :=
  have key : ¬ s m ≤ b := fun h => hm (_root_.le_antisymm h (hb h))
  ⟨fun _ hn h => key (h ▸ hs hn), fun _ hk h =>
    key (h.2 (by rintro _ ⟨n, hn, rfl⟩; exact hs (hk.trans hn)))⟩

/-- `Statement:` if moreover the sets `Set.Ici a` are closed (`ClosedIciTopology α`), then `b` is not a
    cluster point of `s`, hence not its limit. One way. Nearest Mathlib lemma known for the limit half:
    `Monotone.ge_of_tendsto` (a monotone net lies below its limit). -/
theorem monotone_off_isMin_not_clusterPt {α : Type*} [PartialOrder α] [TopologicalSpace α]
    [ClosedIciTopology α] {s : ℕ → α} {b : α} {m : ℕ}
    (hs : Monotone s) (hb : IsMin b) (hm : s m ≠ b) :
    ¬ MapClusterPt b Filter.atTop s ∧ ¬ Filter.Tendsto s Filter.atTop (nhds b) := by
  have key : ¬ MapClusterPt b Filter.atTop s := fun h =>
    have hle : s m ≤ b := isClosed_Ici.mem_of_mapClusterPt h
      ((Filter.eventually_ge_atTop m).mono fun _ hn => hs hn)
    hm (_root_.le_antisymm hle (hb hle))
  exact ⟨key, fun h => key h.mapClusterPt⟩

/-- `Statement:` the other end, by order dual: an antitone `s` off a maximal point `t` of `α` (a greatest
    point is maximal, `IsTop.isMax`) at stage `m` is off `t` at every stage `n ≥ m`, and `t` is the least
    upper bound of no tail from `k ≥ m`. -/
theorem antitone_off_isMax {α : Type*} [PartialOrder α] {s : ℕ → α} {t : α} {m : ℕ}
    (hs : Antitone s) (ht : IsMax t) (hm : s m ≠ t) :
    (∀ n, m ≤ n → s n ≠ t) ∧ ∀ k, m ≤ k → ¬ IsLUB (s '' Set.Ici k) t :=
  monotone_off_isMin (α := αᵒᵈ) (s := s) (fun _ _ h => hs h) (fun _ h => ht h) hm

/-- `Statement:` and where the sets `Set.Iic a` are closed (`ClosedIicTopology α`), `t` is not a cluster
    point of that `s`, hence not its limit. -/
theorem antitone_off_isMax_not_clusterPt {α : Type*} [PartialOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] {s : ℕ → α} {t : α} {m : ℕ}
    (hs : Antitone s) (ht : IsMax t) (hm : s m ≠ t) :
    ¬ MapClusterPt t Filter.atTop s ∧ ¬ Filter.Tendsto s Filter.atTop (nhds t) :=
  monotone_off_isMin_not_clusterPt (α := αᵒᵈ) (s := s) (fun _ _ h => hs h) (fun _ h => ht h) hm

-- Statement: minimal is weaker than least. In `ℕ ⊕ ℕ`, two copies of ℕ with no relation between them,
-- `Sum.inl 0` is minimal and not least, and a monotone sequence is off it at stage 1.
example : IsMin (Sum.inl 0 : ℕ ⊕ ℕ) ∧ ¬ IsBot (Sum.inl 0 : ℕ ⊕ ℕ) ∧
    Monotone (fun n : ℕ => (Sum.inl n : ℕ ⊕ ℕ)) ∧ (Sum.inl 1 : ℕ ⊕ ℕ) ≠ Sum.inl 0 := by
  refine ⟨?_, fun h => Sum.not_inl_le_inr (h (Sum.inr 0)), Sum.inl_mono, by simp⟩
  rintro (x | x) h
  · exact Sum.inl_le_inl_iff.2 (Nat.zero_le x)
  · exact absurd h Sum.not_inr_le_inl

/-- `Statement:` the ZP form, through T3 (`state_sequence_monotone`): a state sequence off ⊥ of `L` at
    stage `m` is off ⊥ of `L` at every stage `n ≥ m`, and in the order `zpSemilatticeSup` builds ⊥ of
    `L` is the greatest lower bound of no tail from `k ≥ m`. One way. The first half for a join run from
    `m = 1` is `join_run_never_returns` (`ZeroParadox/Valuation/PolePassage.lean`). -/
theorem state_sequence_off_bot {L : Type*} [ZPSemilattice L] {S : ℕ → L} (hS : IsStateSequence S)
    {m : ℕ} (hm : S m ≠ bot) :
    letI := zpSemilatticeSup L
    (∀ n, m ≤ n → S n ≠ bot) ∧ ∀ k, m ≤ k → ¬ IsGLB (S '' Set.Ici k) bot := by
  let _ := zpSemilatticeSup L
  have mono : Monotone S := fun a b hab => by
    induction hab with
    | refl => exact ZPSemilattice.le_refl _
    | step _ ih => exact ZPSemilattice.le_trans ih (state_sequence_monotone S hS _)
  exact monotone_off_isMin mono (IsBot.isMin ZPSemilattice.bot_le) hm

-- Statement: a run of a map with `x ≤ g x` everywhere is monotone, so the rule applies to it.
example {α : Type*} [PartialOrder α] {g : α → α} (hg : ∀ x, x ≤ g x) {s : ℕ → α}
    (hs : ∀ n, s (n + 1) = g (s n)) {b : α} (hb : IsMin b) {m : ℕ} (hm : s m ≠ b) :
    ∀ n, m ≤ n → s n ≠ b :=
  (monotone_off_isMin (monotone_nat_of_le_succ fun n => hs n ▸ hg _) hb hm).1

-- Statement: CONTROL, `Monotone` is needed for the limit half. Doubling from 1 in ℤ_[2] is never 0 of
-- ℤ_[2] and tends to 0 of ℤ_[2]; its sizes strictly fall and tend to 0 of `ℝ≥0`, the least size. By
-- divisibility, where 0 of ℤ_[2] is greatest, the same run climbs.
example : (∀ n : ℕ, (2 : ℤ_[2]) ^ n ≠ 0) ∧
    Filter.Tendsto (fun n : ℕ => (2 : ℤ_[2]) ^ n) Filter.atTop (nhds 0) ∧
    StrictAnti (fun n : ℕ => ‖(2 : ℤ_[2]) ^ n‖₊) ∧
    Filter.Tendsto (fun n : ℕ => ‖(2 : ℤ_[2]) ^ n‖₊) Filter.atTop (nhds 0) ∧ IsBot (0 : NNReal) ∧
    (∀ n : ℕ, (2 : ℤ_[2]) ^ n ∣ 2 ^ (n + 1)) ∧ ∀ x : ℤ_[2], x ∣ 0 := by
  have h : ‖(2 : ℤ_[2])‖₊ = 2⁻¹ := NNReal.eq (by simpa using PadicInt.norm_p (p := 2))
  have ht : Filter.Tendsto (fun n : ℕ => (2 : ℤ_[2]) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by rw [← coe_nnnorm, h]; norm_num)
  refine ⟨fun n => pow_ne_zero n two_ne_zero, ht, strictAnti_nat_of_succ_lt fun n => ?_,
    by simpa using ht.nnnorm, fun _ => zero_le, fun n => pow_dvd_pow 2 n.le_succ, dvd_zero⟩
  rw [nnnorm_pow, nnnorm_pow, h]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) n.lt_succ_self

-- Statement: CONTROL, `IsMin b` is needed: -1, 0, 1, … on ℤ is monotone, is off 0 of ℤ at stage 0 and
-- at 0 of ℤ at stage 1; 0 of ℤ is not minimal.
example : Monotone (fun n : ℕ => (n : ℤ) - 1) ∧ ((0 : ℕ) : ℤ) - 1 ≠ 0 ∧ ((1 : ℕ) : ℤ) - 1 = 0 ∧
    ¬ IsMin (0 : ℤ) :=
  ⟨fun a b h => by simpa using h, by norm_num, by norm_num, not_isMin 0⟩

-- Statement: CONTROL, antisymmetry is needed: in the preorder on `Bool` relating every pair, the
-- alternating sequence is monotone, `false` is least, so minimal, and the sequence leaves `false` and
-- returns.
example : ∃ inst : Preorder Bool, @Monotone ℕ Bool _ inst (fun n => n % 2 == 0) ∧
    @IsBot Bool inst.toLE false ∧ (0 % 2 == 0) ≠ false ∧ (1 % 2 == 0) = false :=
  ⟨{ le := fun _ _ => True, le_refl := fun _ => trivial, le_trans := fun _ _ _ _ _ => trivial,
      lt := fun _ _ => False, lt_iff_le_not_ge := fun _ _ => by simp },
    fun _ _ _ => trivial, fun _ => trivial, by decide, by decide⟩

-- Statement: CONTROL, closed `Set.Ici a` is needed for the limit half: in the indiscrete topology on ℕ
-- the constant sequence at 1 tends to 0 of ℕ.
example : ∃ t : TopologicalSpace ℕ, Filter.Tendsto (fun _ : ℕ => 1) Filter.atTop (@nhds ℕ t 0) :=
  ⟨⊤, by rw [nhds_top]; exact Filter.tendsto_top⟩

-- Statement: the converse fails: 1, 2, 1, 2, … on ℕ is never 0 of ℕ, which is the greatest lower bound
-- of no tail, and is not monotone.
example : (∀ n : ℕ, 1 + n % 2 ≠ 0) ∧ (∀ k, ¬ IsGLB ((fun n : ℕ => 1 + n % 2) '' Set.Ici k) 0) ∧
    ¬ Monotone (fun n : ℕ => 1 + n % 2) :=
  ⟨fun n => by omega, fun k h => absurd (h.2 (show 1 ∈ _ by rintro _ ⟨n, -, rfl⟩; simp)) (by decide),
    fun h => absurd (h (show 1 ≤ 2 by decide)) (by decide)⟩

-- Reading: the rule is read against the minimal points of the order in use; for the framework's ⊥, the
-- least point. By size, 0 of ℤ_[2] is least and doubling descends toward it, so `Monotone` fails; by
-- divisibility 0 of ℤ_[2] is greatest and doubling climbs toward it. The snap arc's images return in
-- the limit to the same 0 of ℤ_[2] (`snap_arc_z2_loop`, `ZeroParadox/Ordinal/CnfBridge.lean`).

/-- `Statement:` a map `g` with `x ≤ g x` everywhere sends the points other than a minimal point `b` to
    points other than `b`. One way. -/
theorem inflationary_mapsTo_off_isMin {α : Type*} [PartialOrder α] {g : α → α} (hg : ∀ x, x ≤ g x)
    {b : α} (hb : IsMin b) : Set.MapsTo g {x | x ≠ b} {x | x ≠ b} :=
  fun x hx h => hx (_root_.le_antisymm (h ▸ hg x) (hb (h ▸ hg x)))

/-- `Statement:` for a map `g` with `x ≤ g x` everywhere and a minimal point `b`, the set of points other
    than `b` is its own preimage under `g` (a completely invariant set) iff `g b = b`. Both directions. -/
theorem preimage_off_isMin_eq_iff {α : Type*} [PartialOrder α] {g : α → α} (hg : ∀ x, x ≤ g x)
    {b : α} (hb : IsMin b) : g ⁻¹' {x | x ≠ b} = {x | x ≠ b} ↔ g b = b := by
  refine ⟨fun h => by_contra fun hc => ?_, fun h => ?_⟩
  · have : b ∈ {x | x ≠ b} := h ▸ (show b ∈ g ⁻¹' {x | x ≠ b} from hc)
    exact this rfl
  · ext x
    exact ⟨fun hx hxb => hx (by rw [hxb, h]), fun hx => inflationary_mapsTo_off_isMin hg hb hx⟩

/-- `Statement:` a run from a minimal point `b`, whose map `g n` may differ at each stage and has
    `x ≤ g n x` everywhere, stays at `b` iff at every stage the set of points other than `b` is its own
    preimage under `g n`. Both directions. -/
theorem run_stays_iff_preimage_eq {α : Type*} [PartialOrder α] {g : ℕ → α → α} (hg : ∀ n x, x ≤ g n x)
    {b : α} (hb : IsMin b) {s : ℕ → α} (h0 : s 0 = b) (hs : ∀ n, s (n + 1) = g n (s n)) :
    (∀ n, s n = b) ↔ ∀ n, g n ⁻¹' {x | x ≠ b} = {x | x ≠ b} := by
  simp only [preimage_off_isMin_eq_iff (hg _) hb]
  refine ⟨fun h n => by simpa [hs, h n] using h (n + 1), fun h n => ?_⟩
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ih, h]

/-- `Statement:` a monotone sequence in a partial order that starts at `b` and is somewhere off it has
    exactly one stage at `b` whose next stage is not at `b`. The point `b` need not be minimal. -/
theorem monotone_leaves_start_once {α : Type*} [PartialOrder α] {s : ℕ → α} (hs : Monotone s) {b : α}
    (h0 : s 0 = b) (hm : ∃ m, s m ≠ b) : ∃! n, s n = b ∧ s (n + 1) ≠ b := by
  obtain ⟨m, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => s n ≠ b)
    (not_not.2 h0) hm
  have key : ∀ i j, s (i + 1) ≠ b → i < j → s j ≠ b := fun i j hi hij hj =>
    hi (_root_.le_antisymm (hj ▸ hs hij) (h0 ▸ hs (Nat.zero_le _)))
  refine ⟨m, ⟨not_not.1 h1, h2⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  rcases lt_trichotomy j m with h | h | h
  · exact absurd (not_not.1 h1) (key j m hj' h)
  · exact h
  · exact absurd hj (key m j h2 h)

/-- `Statement:` the ZP form: joins with `α n`, which may differ at each stage, from ⊥ of `L`. The
    sequence stays at ⊥ of `L` iff at every stage the points other than ⊥ of `L` are their own preimage
    under the join with `α n`. Both directions. -/
theorem state_sequence_stays_iff {L : Type*} [ZPSemilattice L] {S α : ℕ → L} (h0 : S 0 = bot)
    (hS : ∀ n, S (n + 1) = join (S n) (α n)) :
    (∀ n, S n = bot) ↔ ∀ n, (fun x => join x (α n)) ⁻¹' {x | x ≠ bot} = {x | x ≠ bot} := by
  let _ := zpSemilatticeSup L
  exact run_stays_iff_preimage_eq (g := fun n x => join x (α n)) (fun n x => (le_sup_left : x ≤ x ⊔ α n))
    (IsBot.isMin ZPSemilattice.bot_le) h0 hS

-- Statement: the other end, by order dual: a map with `g x ≤ x` everywhere and a maximal point `t`.
example {α : Type*} [PartialOrder α] {g : α → α} (hg : ∀ x, g x ≤ x) {t : α} (ht : IsMax t) :
    g ⁻¹' {x | x ≠ t} = {x | x ≠ t} ↔ g t = t :=
  preimage_off_isMin_eq_iff (α := αᵒᵈ) hg (fun _ h => ht h)

-- Statement: on `MachinePhase`, the join with `c₁` moves `c₀`, and the points other than `c₀` are not
-- their own preimage under it.
example : join c₀ c₁ ≠ c₀ ∧ (fun x => join x c₁) ⁻¹' {x | x ≠ c₀} ≠ {x | x ≠ c₀} :=
  ⟨by decide, fun h => absurd (show c₀ ∈ {x | x ≠ c₀} from h ▸ (show join c₀ c₁ ≠ c₀ by decide))
    (fun h => h rfl)⟩

-- Statement: CONTROL, `x ≤ g x` is needed in `inflationary_mapsTo_off_isMin` and in
-- `preimage_off_isMin_eq_iff`: the constant map to `false` on `Bool` fixes the minimal point `false`, and
-- the points other than `false` are neither sent into themselves nor their own preimage.
example : IsMin false ∧ (fun _ : Bool => false) false = false ∧
    ¬ Set.MapsTo (fun _ : Bool => false) {x | x ≠ false} {x | x ≠ false} ∧
    (fun _ : Bool => false) ⁻¹' {x | x ≠ false} ≠ {x | x ≠ false} :=
  ⟨fun _ _ => Bool.false_le _, rfl, fun h => h (show true ≠ false by decide) rfl,
    fun h => (h.symm ▸ (show true ∈ {x | x ≠ false} by decide) :
      true ∈ (fun _ : Bool => false) ⁻¹' {x | x ≠ false}) rfl⟩

-- Statement: CONTROL, antisymmetry is needed in the same two: in the preorder on `Bool` relating every
-- pair, `false` is minimal and that constant map has `x ≤ g x` everywhere.
example : ∃ inst : Preorder Bool, (∀ x, @LE.le Bool inst.toLE x false) ∧ @IsMin Bool inst.toLE false ∧
    ¬ Set.MapsTo (fun _ : Bool => false) {x | x ≠ false} {x | x ≠ false} ∧
    (fun _ : Bool => false) ⁻¹' {x | x ≠ false} ≠ {x | x ≠ false} :=
  ⟨{ le := fun _ _ => True, le_refl := fun _ => trivial, le_trans := fun _ _ _ _ _ => trivial,
      lt := fun _ _ => False, lt_iff_le_not_ge := fun _ _ => by simp },
    fun _ => trivial, fun _ _ => trivial, fun h => h (show true ≠ false by decide) rfl,
    fun h => (h.symm ▸ (show true ∈ {x | x ≠ false} by decide) :
      true ∈ (fun _ : Bool => false) ⁻¹' {x | x ≠ false}) rfl⟩

-- Statement: CONTROL, `IsMin b` is needed in the same two: `x ↦ max x 0` on ℤ has `x ≤ g x` everywhere
-- and fixes 0 of ℤ, and the points other than 0 are neither sent into themselves nor their own preimage.
example : (∀ x : ℤ, x ≤ max x 0) ∧ max (0 : ℤ) 0 = 0 ∧
    ¬ Set.MapsTo (fun x : ℤ => max x 0) {x | x ≠ 0} {x | x ≠ 0} ∧
    (fun x : ℤ => max x 0) ⁻¹' {x | x ≠ 0} ≠ {x | x ≠ 0} :=
  ⟨fun x => le_max_left x 0, by decide, fun h => h (show (-1 : ℤ) ≠ 0 by decide) (by decide),
    fun h => (h.symm ▸ (show (-1 : ℤ) ∈ {x : ℤ | x ≠ 0} by decide) :
      (-1 : ℤ) ∈ (fun x : ℤ => max x 0) ⁻¹' {x | x ≠ 0}) (by decide)⟩

-- Statement: CONTROL, `Monotone` is needed in `monotone_leaves_start_once`: 0, 1, 0, 1, … on ℕ does not
-- have exactly one stage at 0 whose next stage is off 0.
example : ¬ ∃! n : ℕ, n % 2 = 0 ∧ (n + 1) % 2 ≠ 0 := fun h =>
  absurd (h.unique (y₁ := 0) (y₂ := 2) (by decide) (by decide)) (by decide)

-- Statement: CONTROL, antisymmetry is needed in `monotone_leaves_start_once`: in the preorder on `Bool`
-- relating every pair, the alternating sequence from `false` is monotone, and the same conclusion fails.
example : ∃ inst : Preorder Bool, @Monotone ℕ Bool _ inst (fun n => n % 2 == 1) ∧
    ¬ ∃! n : ℕ, (n % 2 == 1) = false ∧ ((n + 1) % 2 == 1) ≠ false :=
  ⟨{ le := fun _ _ => True, le_refl := fun _ => trivial, le_trans := fun _ _ _ _ _ => trivial,
      lt := fun _ _ => False, lt_iff_le_not_ge := fun _ _ => by simp },
    fun _ _ _ => trivial, fun h => absurd (h.unique (y₁ := 0) (y₂ := 2) (by decide) (by decide)) (by decide)⟩

-- Statement: no order is needed for this half: for any maps `g n`, the run from `b` stays at `b` iff
-- every `g n` fixes `b`.
example {α : Type*} {g : ℕ → α → α} {b : α} {s : ℕ → α} (h0 : s 0 = b)
    (hs : ∀ n, s (n + 1) = g n (s n)) : (∀ n, s n = b) ↔ ∀ n, g n b = b :=
  ⟨fun h n => by have e := hs n; rw [h n, h (n + 1)] at e; exact e.symm, fun h n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs, ih, h]⟩

-- Statement: for `a ≠ ⊥` of `α`, the join map `· ⊔ a` has no upper adjoint
-- (`no_upper_adjoint_of_moves_bot`).
example {α : Type*} [SemilatticeSup α] [OrderBot α] {a : α} (ha : a ≠ ⊥) :
    ¬ ∃ g : α → α, GaloisConnection (fun x => x ⊔ a) g :=
  no_upper_adjoint_of_moves_bot (by simpa using ha)

/-- `Statement:` on a linear order with a least element, `y ↦ if y ≤ a then ⊥ else y` is the lower
adjoint of the join map `· ⊔ a`. -/
theorem sup_lower_gc_linear {α : Type*} [LinearOrder α] [OrderBot α] (a : α) :
    GaloisConnection (fun y => if y ≤ a then ⊥ else y) (fun x => x ⊔ a) := by
  intro y x
  by_cases hy : y ≤ a
  · simp only [hy, ↓reduceIte, _root_.bot_le, true_iff]; exact hy.trans le_sup_right
  · simp only [hy, ↓reduceIte]
    constructor
    · intro h; exact h.trans le_sup_left
    · intro h
      rcases le_total x a with hxa | hxa
      · rw [sup_eq_right.2 hxa] at h; exact absurd h hy
      · rwa [sup_eq_left.2 hxa] at h

-- Statement: Mathlib, on a co-Heyting algebra `· \ a` is the lower adjoint of `a ⊔ ·` (`sdiff_le_iff`).
example {α : Type*} [GeneralizedCoheytingAlgebra α] (a : α) :
    GaloisConnection (fun y => y \ a) (fun x => a ⊔ x) := fun _ _ => sdiff_le_iff

/-- `Statement:` on `MachinePhase` in the order `zpSemilatticeSup` builds, the constant map to `c₀`
is the lower adjoint of `x ↦ join x c₁`, and no `g` has `le (join x c₁) y ↔ le x (g y)`. -/
theorem machinePhase_snap_adjoints :
    letI := zpSemilatticeSup MachinePhase
    GaloisConnection (fun _ : MachinePhase => c₀) (fun x => join x c₁) ∧
    ¬ ∃ g : MachinePhase → MachinePhase, ∀ x y, le (join x c₁) y ↔ le x (g y) := by
  refine ⟨?_, ?_⟩
  · intro y x
    show join c₀ x = x ↔ join y (join x c₁) = join x c₁
    cases x <;> cases y <;> decide
  · rintro ⟨g, hg⟩
    have := (hg c₀ c₀).2 (show join c₀ (g c₀) = g c₀ by cases g c₀ <;> rfl)
    exact absurd (show join (join c₀ c₁) c₀ = c₀ from this) (by decide)

/-- `Statement:` the diamond: ⊥, three atoms `a1 a2 a3`, ⊤. -/
inductive DiamondM3 | bot | a1 | a2 | a3 | top deriving DecidableEq

/-- `Statement:` the join of `DiamondM3`. -/
def DiamondM3.join : DiamondM3 → DiamondM3 → DiamondM3
  | .bot, y => y
  | x, .bot => x
  | .a1, .a1 => .a1
  | .a2, .a2 => .a2
  | .a3, .a3 => .a3
  | _, _ => .top

/-- `Statement:` `DiamondM3` with `DiamondM3.join` and `DiamondM3.bot` is a `ZPSemilattice`. -/
instance instZPSemilatticeDiamondM3 : ZPSemilattice DiamondM3 where
  join := DiamondM3.join
  bot := .bot
  join_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  join_comm := by intro x y; cases x <;> cases y <;> rfl
  join_idem := by intro x; cases x <;> rfl
  bot_join := by intro x; cases x <;> rfl

/-- `Statement:` CONTROL for `sup_lower_gc_linear`: on `DiamondM3`, no `l` has
`le (l y) x ↔ le y (join x a1)`. -/
theorem m3_join_no_lower_adjoint :
    ¬ ∃ l : DiamondM3 → DiamondM3, ∀ y x, le (l y) x ↔ le y (join x DiamondM3.a1) := by
  rintro ⟨l, hl⟩
  have h2 := (hl DiamondM3.top DiamondM3.a2).2 rfl
  have h3 := (hl DiamondM3.top DiamondM3.a3).2 rfl
  have hb := (hl DiamondM3.top DiamondM3.bot)
  cases h : l DiamondM3.top <;> rw [h] at h2 h3 hb <;> revert h2 h3 hb <;>
    unfold ZeroParadox.ZPSemilattice.le <;> decide

/-! ### The diamond M3 and the pentagon N5 as Mathlib lattices
`Statement:` on a finite bounded lattice, `· ⊔ a` has a lower adjoint iff `a` distributes over binary
meets (`gc_sup_iff_finite`, `ZeroParadox/Order/AdjointTemplate.lean` § VI); below, that test run on
`DiamondM3` (textbook name M3) and `PentagonN5` (textbook name N5). -/

/-- `Statement:` the order of `DiamondM3` as a Boolean test: ⊥ of `DiamondM3` below every point, every
point below its ⊤, each atom below itself only. -/
def DiamondM3.leb : DiamondM3 → DiamondM3 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a1, .a1 => true
  | .a2, .a2 => true
  | .a3, .a3 => true
  | _, _ => false

/-- `Statement:` the meet of `DiamondM3`. -/
def DiamondM3.meet : DiamondM3 → DiamondM3 → DiamondM3
  | .top, y => y
  | x, .top => x
  | .a1, .a1 => .a1
  | .a2, .a2 => .a2
  | .a3, .a3 => .a3
  | _, _ => .bot

/-- `Statement:` `DiamondM3` has five points. -/
instance instFintypeDiamondM3 : Fintype DiamondM3 :=
  ⟨⟨[DiamondM3.bot, DiamondM3.a1, DiamondM3.a2, DiamondM3.a3, DiamondM3.top], by decide⟩, fun x => by cases x <;> decide⟩

/-- `Statement:` `x ≤ y` on `DiamondM3` is `DiamondM3.leb x y = true`. -/
instance instLEDiamondM3 : LE DiamondM3 := ⟨fun x y => DiamondM3.leb x y = true⟩

/-- `Statement:` that order is decidable. -/
instance instDecidableLEDiamondM3 : DecidableRel (α := DiamondM3) (· ≤ ·) :=
  fun x y => inferInstanceAs (Decidable (DiamondM3.leb x y = true))

/-- `Statement:` it is a partial order. -/
instance instPartialOrderDiamondM3 : PartialOrder DiamondM3 where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- `Statement:` a lattice with join `DiamondM3.join` and meet `DiamondM3.meet`. -/
instance instLatticeDiamondM3 : Lattice DiamondM3 where
  sup := DiamondM3.join
  inf := DiamondM3.meet
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- `Statement:` bounded, with ⊥ `DiamondM3.bot` and ⊤ `DiamondM3.top`. -/
instance instBoundedOrderDiamondM3 : BoundedOrder DiamondM3 where
  top := .top
  bot := .bot
  le_top := by decide
  bot_le := by decide

/-- `Statement:` ZP-A's induced order on `DiamondM3` is this lattice order. -/
theorem m3_zp_le_iff (x y : DiamondM3) : le x y ↔ x ≤ y := by
  show DiamondM3.join x y = y ↔ x ≤ y; exact sup_eq_right

/-- `Statement:` `DiamondM3` is not distributive. -/
theorem m3_not_distrib : ¬ ∀ x y z : DiamondM3, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z := by decide

/-- `Statement:` on `DiamondM3`, `· ⊔ a` has a lower adjoint iff `a` is ⊥ or ⊤ of `DiamondM3`. -/
theorem m3_gc_sup_iff (a : DiamondM3) :
    (∃ l : DiamondM3 → DiamondM3, GaloisConnection l (· ⊔ a)) ↔ (a = .bot ∨ a = .top) := by
  rw [gc_sup_iff_finite]; revert a; decide

/-- `Statement:` on `DiamondM3` at `a = a1`: for `y` in `{a2, a3, ⊤}` the minimal `x` with
`y ≤ x ⊔ a1` are exactly `a2` and `a3`; for `y` in `{⊥, a1}` the only one is ⊥ of `DiamondM3`. -/
theorem m3_fork_shape :
    (∀ y : DiamondM3, (y = .a2 ∨ y = .a3 ∨ y = .top) →
      ∀ m, Minimal (fun x => y ≤ x ⊔ DiamondM3.a1) m ↔ (m = .a2 ∨ m = .a3)) ∧
    (∀ y : DiamondM3, (y = .bot ∨ y = .a1) →
      ∀ m, Minimal (fun x => y ≤ x ⊔ DiamondM3.a1) m ↔ m = .bot) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases hy with rfl | rfl | rfl <;> simp only [Minimal] <;> decide
  · rcases hy with rfl | rfl <;> simp only [Minimal] <;> decide

/-- `Statement:` on `DiamondM3`, `· ⊓ a` has an upper adjoint iff `a` is ⊥ or ⊤ of `DiamondM3`. -/
theorem m3_gc_inf_iff (a : DiamondM3) :
    (∃ u : DiamondM3 → DiamondM3, GaloisConnection (· ⊓ a) u) ↔ (a = .bot ∨ a = .top) := by
  rw [gc_inf_iff_finite]; revert a; decide

/-- `Statement:` the pentagon: `bot < p < q < top`, `bot < r < top`, `r` incomparable to `p`, `q`. -/
inductive PentagonN5 | bot | p | q | r | top deriving DecidableEq

/-- `Statement:` the order of `PentagonN5` as a Boolean test. -/
def PentagonN5.leb : PentagonN5 → PentagonN5 → Bool
  | .bot, _ => true
  | _, .top => true
  | .p, .p => true
  | .p, .q => true
  | .q, .q => true
  | .r, .r => true
  | _, _ => false

/-- `Statement:` the join of `PentagonN5`. -/
def PentagonN5.join (x y : PentagonN5) : PentagonN5 :=
  if PentagonN5.leb x y then y else if PentagonN5.leb y x then x else .top

/-- `Statement:` the meet of `PentagonN5`. -/
def PentagonN5.meet (x y : PentagonN5) : PentagonN5 :=
  if PentagonN5.leb x y then x else if PentagonN5.leb y x then y else .bot

/-- `Statement:` `PentagonN5` has five points. -/
instance instFintypePentagonN5 : Fintype PentagonN5 :=
  ⟨⟨[PentagonN5.bot, PentagonN5.p, PentagonN5.q, PentagonN5.r, PentagonN5.top], by decide⟩, fun x => by cases x <;> decide⟩

/-- `Statement:` `x ≤ y` on `PentagonN5` is `PentagonN5.leb x y = true`. -/
instance instLEPentagonN5 : LE PentagonN5 := ⟨fun x y => PentagonN5.leb x y = true⟩

/-- `Statement:` that order is decidable. -/
instance instDecidableLEPentagonN5 : DecidableRel (α := PentagonN5) (· ≤ ·) :=
  fun x y => inferInstanceAs (Decidable (PentagonN5.leb x y = true))

/-- `Statement:` it is a partial order. -/
instance instPartialOrderPentagonN5 : PartialOrder PentagonN5 where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- `Statement:` a lattice with join `PentagonN5.join` and meet `PentagonN5.meet`. -/
instance instLatticePentagonN5 : Lattice PentagonN5 where
  sup := PentagonN5.join
  inf := PentagonN5.meet
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- `Statement:` bounded, with ⊥ `PentagonN5.bot` and ⊤ `PentagonN5.top`. -/
instance instBoundedOrderPentagonN5 : BoundedOrder PentagonN5 where
  top := .top
  bot := .bot
  le_top := by decide
  bot_le := by decide

/-- `Statement:` `PentagonN5` with `⊔` and ⊥ of `PentagonN5` is a `ZPSemilattice`. -/
instance instZPSemilatticePentagonN5 : ZPSemilattice PentagonN5 :=
  ⟨(· ⊔ ·), ⊥, fun x y z => sup_assoc x y z, fun x y => sup_comm x y, fun x => sup_idem x,
    fun x => bot_sup_eq x⟩

/-- `Statement:` ZP-A's induced order on `PentagonN5` is this lattice order. -/
theorem n5_zp_le_iff (x y : PentagonN5) : le x y ↔ x ≤ y := by
  show x ⊔ y = y ↔ x ≤ y; exact sup_eq_right

/-- `Statement:` `PentagonN5` is not distributive. -/
theorem n5_not_distrib : ¬ ∀ x y z : PentagonN5, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z := by decide

/-- `Statement:` on `PentagonN5`, `· ⊔ a` has a lower adjoint iff `a ≠ p`. -/
theorem n5_gc_sup_iff (a : PentagonN5) :
    (∃ l : PentagonN5 → PentagonN5, GaloisConnection l (· ⊔ a)) ↔ a ≠ .p := by
  rw [gc_sup_iff_finite]; revert a; decide

/-- `Statement:` CONTROL beside `m3_join_no_lower_adjoint`: on the `ZPSemilattice` `PentagonN5` no `l`
has `le (l y) x ↔ le y (join x p)`. -/
theorem n5_zp_join_no_lower_adjoint :
    ¬ ∃ l : PentagonN5 → PentagonN5, ∀ y x, le (l y) x ↔ le y (join x PentagonN5.p) := by
  rintro ⟨l, hl⟩
  refine (n5_gc_sup_iff PentagonN5.p).1 ⟨l, fun y x => ?_⟩ rfl
  have := hl y x; rw [n5_zp_le_iff, n5_zp_le_iff] at this; exact this

/-- `Statement:` on `PentagonN5` at `a = p`: the minimal `x` with `q ≤ x ⊔ p` are exactly `q` and `r`;
for every `y ≠ q` any two minimal `x` with `y ≤ x ⊔ p` are equal. -/
theorem n5_fork_shape :
    (∀ m : PentagonN5, Minimal (fun x => PentagonN5.q ≤ x ⊔ PentagonN5.p) m ↔ (m = .q ∨ m = .r)) ∧
    ∀ y : PentagonN5, y ≠ .q → ∀ m m',
      Minimal (fun x => y ≤ x ⊔ PentagonN5.p) m → Minimal (fun x => y ≤ x ⊔ PentagonN5.p) m' →
        m = m' := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [Minimal]; decide
  · cases y <;> first | exact absurd rfl hy | (simp only [Minimal]; decide)

/-- `Statement:` on `PentagonN5`, `· ⊓ a` has an upper adjoint iff `a ≠ q`. -/
theorem n5_gc_inf_iff (a : PentagonN5) :
    (∃ u : PentagonN5 → PentagonN5, GaloisConnection (· ⊓ a) u) ↔ a ≠ .q := by
  rw [gc_inf_iff_finite]; revert a; decide

-- Statement: CONTROL, the distributive four-point square `Bool × Bool`: every `· ⊔ a` has a lower
-- adjoint, the co-Heyting difference `· \ a` (Mathlib `sdiff_le_iff`).
example : ∀ a : Bool × Bool, ∃ l : Bool × Bool → Bool × Bool, GaloisConnection l (· ⊔ a) :=
  fun a => ⟨(· \ a), fun y x => by rw [sdiff_le_iff, sup_comm]⟩

/-! ### The atoms of `DiamondM3`, per route -/

/-- `Statement:` in `DiamondM3`, the minimal points strictly above ⊥ of `DiamondM3` are exactly `a1`,
`a2`, `a3`. -/
theorem m3_minimal_above_bot_iff (x : DiamondM3) :
    Minimal (fun y => ⊥ < y) x ↔ (x = .a1 ∨ x = .a2 ∨ x = .a3) := by
  let _ : DecidableLT DiamondM3 := decidableLTOfDecidableLE
  revert x; simp only [Minimal]; decide

-- Statement: they are the atoms of `DiamondM3` (Mathlib `IsAtom`), and there is one.
example : (∀ x : DiamondM3, IsAtom x ↔ (x = .a1 ∨ x = .a2 ∨ x = .a3)) ∧
    ∃ x : DiamondM3, Minimal (fun y => ⊥ < y) x := by
  let _ : DecidableLT DiamondM3 := decidableLTOfDecidableLE
  exact ⟨by unfold IsAtom; decide, ⟨.a1, (m3_minimal_above_bot_iff _).2 (Or.inl rfl)⟩⟩

/-- `Statement:` in `DiamondM3` no point is least among the points strictly above ⊥ of `DiamondM3`. -/
theorem m3_no_least_above_bot : ¬ ∃ m : DiamondM3, IsLeast {x | ⊥ < x} m := by
  let _ : DecidableLT DiamondM3 := decidableLTOfDecidableLE
  simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq]; decide

/-- `Statement:` on the route `⊥ < a < ⊤` through an atom `a` of `DiamondM3`, `a` is the least point of
`{⊥, a, ⊤}` strictly above ⊥ of `DiamondM3`. -/
theorem m3_route_least (a : DiamondM3) (ha : a = .a1 ∨ a = .a2 ∨ a = .a3) :
    IsLeast {x | (x = ⊥ ∨ x = a ∨ x = ⊤) ∧ ⊥ < x} a := by
  let _ : DecidableLT DiamondM3 := decidableLTOfDecidableLE
  simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq]; revert a; decide

-- Statement: CONTROL, the distributive square `Bool × Bool`: the minimal points strictly above ⊥ of
-- `Bool × Bool` are exactly `(true, false)` and `(false, true)`, and none is least.
example : (∀ x : Bool × Bool, Minimal (fun y => ⊥ < y) x ↔ (x = (true, false) ∨ x = (false, true))) ∧
    ¬ ∃ m : Bool × Bool, IsLeast {x | ⊥ < x} m := by
  let _ : DecidableLT (Bool × Bool) := decidableLTOfDecidableLE
  simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq]; simp only [Minimal]; decide

-- Reading: CARRIER — the first-step role has one occupant per route and no single least occupant on
-- the joined carrier; a least-element readout cannot display a multi-valued answer.

/-! ### The lines of the two-bit plane `ZMod 2 × ZMod 2`, ordered as `DiamondM3` -/

/-- `Statement:` the subspace of `ZMod 2 × ZMod 2` named by each point of `DiamondM3`: ⊥ and ⊤ of the
subspace lattice, and the spans of `(1, 0)`, `(0, 1)`, `(1, 1)` for `a1`, `a2`, `a3`. -/
noncomputable def twoBitLine : DiamondM3 → Submodule (ZMod 2) (ZMod 2 × ZMod 2)
  | .bot => ⊥
  | .a1 => Submodule.span (ZMod 2) {(1, 0)}
  | .a2 => Submodule.span (ZMod 2) {(0, 1)}
  | .a3 => Submodule.span (ZMod 2) {(1, 1)}
  | .top => ⊤

/-- `Statement:` `twoBitLine x ≤ twoBitLine y ↔ x ≤ y`. -/
theorem twoBitLine_le_iff (x y : DiamondM3) : twoBitLine x ≤ twoBitLine y ↔ x ≤ y := by
  cases x <;> cases y <;>
    simp only [twoBitLine, IsConcreteLE.le_iff, Submodule.mem_span_singleton, Submodule.mem_bot,
      Submodule.mem_top] <;> decide

/-- `Statement:` every subspace of `ZMod 2 × ZMod 2` is `twoBitLine x` for some `x`. -/
theorem twoBitLine_surjective : Function.Surjective twoBitLine := by
  intro W
  have key : ∀ v : ZMod 2 × ZMod 2, v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by decide
  have z : ((0, 0) : ZMod 2 × ZMod 2) ∈ W := W.zero_mem
  have e1 : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
  have e2 : ((1, 0) : ZMod 2 × ZMod 2) + (1, 1) = (0, 1) := by decide
  have e3 : ((0, 1) : ZMod 2 × ZMod 2) + (1, 1) = (1, 0) := by decide
  by_cases h10 : ((1, 0) : ZMod 2 × ZMod 2) ∈ W <;> by_cases h01 : ((0, 1) : ZMod 2 × ZMod 2) ∈ W <;>
    by_cases h11 : ((1, 1) : ZMod 2 × ZMod 2) ∈ W
  · refine ⟨.top, SetLike.ext fun v => ?_⟩
    rcases key v with rfl | rfl | rfl | rfl <;>
      exact iff_of_true (by simp only [twoBitLine, Submodule.mem_top]) ‹_›
  · exact absurd (show ((1, 1) : ZMod 2 × ZMod 2) ∈ W by rw [← e1]; exact W.add_mem h10 h01) h11
  · exact absurd (show ((0, 1) : ZMod 2 × ZMod 2) ∈ W by rw [← e2]; exact W.add_mem h10 h11) h01
  · refine ⟨.a1, SetLike.ext fun v => ?_⟩
    rcases key v with rfl | rfl | rfl | rfl <;>
      first
        | exact iff_of_true (by simp only [twoBitLine, Submodule.mem_span_singleton]; decide) ‹_›
        | exact iff_of_false (by simp only [twoBitLine, Submodule.mem_span_singleton]; decide) ‹_›
  · exact absurd (show ((1, 0) : ZMod 2 × ZMod 2) ∈ W by rw [← e3]; exact W.add_mem h01 h11) h10
  · refine ⟨.a2, SetLike.ext fun v => ?_⟩
    rcases key v with rfl | rfl | rfl | rfl <;>
      first
        | exact iff_of_true (by simp only [twoBitLine, Submodule.mem_span_singleton]; decide) ‹_›
        | exact iff_of_false (by simp only [twoBitLine, Submodule.mem_span_singleton]; decide) ‹_›
  · refine ⟨.a3, SetLike.ext fun v => ?_⟩
    rcases key v with rfl | rfl | rfl | rfl <;>
      first
        | exact iff_of_true (by simp only [twoBitLine, Submodule.mem_span_singleton]; decide) ‹_›
        | exact iff_of_false (by simp only [twoBitLine, Submodule.mem_span_singleton]; decide) ‹_›
  · refine ⟨.bot, SetLike.ext fun v => ?_⟩
    rcases key v with rfl | rfl | rfl | rfl <;>
      first
        | exact iff_of_true (by simp only [twoBitLine, Submodule.mem_bot]; decide) ‹_›
        | exact iff_of_false (by simp only [twoBitLine, Submodule.mem_bot]; decide) ‹_›

/-- `Statement:` `twoBitLine` as an order isomorphism from `DiamondM3` onto the lattice of subspaces of
`ZMod 2 × ZMod 2`. -/
noncomputable def twoBitLineIso : DiamondM3 ≃o Submodule (ZMod 2) (ZMod 2 × ZMod 2) where
  toEquiv := Equiv.ofBijective twoBitLine
    ⟨fun x y h => _root_.le_antisymm ((twoBitLine_le_iff x y).1 h.le) ((twoBitLine_le_iff y x).1 h.ge),
      twoBitLine_surjective⟩
  map_rel_iff' := fun {a b} => twoBitLine_le_iff a b

-- Statement: so every subspace of `ZMod 2 × ZMod 2` is ⊥, ⊤, or the span of `(1, 0)`, `(0, 1)` or
-- `(1, 1)`.
example (W : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :
    W = ⊥ ∨ W = ⊤ ∨ W = Submodule.span (ZMod 2) {(1, 0)} ∨ W = Submodule.span (ZMod 2) {(0, 1)} ∨
      W = Submodule.span (ZMod 2) {(1, 1)} := by
  obtain ⟨d, rfl⟩ := twoBitLine_surjective W
  cases d
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inr (Or.inl rfl)

-- Statement: any two of the three lines meet in ⊥ and join to ⊤ of the subspace lattice.
example : twoBitLine .a1 ⊓ twoBitLine .a2 = ⊥ ∧ twoBitLine .a1 ⊔ twoBitLine .a2 = ⊤ ∧
    twoBitLine .a1 ⊓ twoBitLine .a3 = ⊥ ∧ twoBitLine .a1 ⊔ twoBitLine .a3 = ⊤ ∧
    twoBitLine .a2 ⊓ twoBitLine .a3 = ⊥ ∧ twoBitLine .a2 ⊔ twoBitLine .a3 = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (show twoBitLineIso _ ⊓ twoBitLineIso _ = _; rw [← OrderIso.map_inf]; rfl)
      | (show twoBitLineIso _ ⊔ twoBitLineIso _ = _; rw [← OrderIso.map_sup]; rfl)

-- Statement: CONTRAST over `ZMod 3`: the spans of `(1, 0)`, `(0, 1)`, `(1, 1)`, `(1, 2)` are four
-- pairwise distinct subspaces of `ZMod 3 × ZMod 3`.
example : Function.Injective (fun i : Fin 4 => Submodule.span (ZMod 3)
    {(![(1, 0), (0, 1), (1, 1), (1, 2)] : Fin 4 → ZMod 3 × ZMod 3) i}) := by
  intro i j hij
  have h : ∀ i j : Fin 4, i ≠ j → ¬ ∃ a : ZMod 3,
      a • (![(1, 0), (0, 1), (1, 1), (1, 2)] : Fin 4 → ZMod 3 × ZMod 3) j =
        (![(1, 0), (0, 1), (1, 1), (1, 2)] : Fin 4 → ZMod 3 × ZMod 3) i := by decide
  by_contra hne
  apply h i j hne
  rw [← Submodule.mem_span_singleton]
  have hij' : Submodule.span (ZMod 3) {(![(1, 0), (0, 1), (1, 1), (1, 2)] : Fin 4 → ZMod 3 × ZMod 3) i} =
      Submodule.span (ZMod 3) {(![(1, 0), (0, 1), (1, 1), (1, 2)] : Fin 4 → ZMod 3 × ZMod 3) j} := hij
  rw [← hij']
  exact Submodule.mem_span_singleton_self _

/-! ## III. DA-2 — Instantiation Succession

DA-2: A state S satisfies the structural ⊥ role for instantiation I_{n+1} iff
∀ x, join S x = x — i.e., S is an additive identity under join (A4 characterisation).
By da2_bottom_characterization, this uniquely identifies S as ⊥ within ONE semilattice.
`Reading:` that the terminal state of Iₙ (≠ ⊥ₙ) plays the ⊥ role of I_{n+1} is DA-2's occupancy, a
commitment, not derived (`CLAIMS.md`). A non-⊥ value can be ⊥ of another carrier (ε₀ is ⊥ of
`Set.Ici ε₀`, `ZeroParadox/Ordinal/Epsilon0CannotBe.lean` § I-b). Reading that ⊥ as a NEW one (C-DA2) is retired (`CLAIMS.md`): in ℤ_[2] the arc
reapproaches the same 0 (`snap_arc_z2_loop`). -/

/-- DA-2 (algebraic): The ⊥ role is uniquely characterised by A4.
    S satisfies "∀ x, join S x = x" if and only if S = bot. -/
theorem da2_bottom_characterization {L : Type*} [ZPSemilattice L] (S : L) :
    (∀ x : L, join S x = x) ↔ S = bot := by
  constructor
  · intro h
    -- join S bot = bot  (hypothesis at x = bot)
    -- S = join bot S    (A4: bot_join)
    --   = join S bot    (A2: join_comm)
    --   = bot           (above)
    calc S = join bot S   := (bot_join S).symm
      _    = join S bot   := join_comm bot S
      _    = bot          := h bot
  · intro h
    subst h
    exact bot_join

/-- C-DA2 (Conditional Claim). `Statement:` a non-⊥ state cannot satisfy the join-identity —
    the contrapositive of the role fact, inside ONE semilattice.
    `Reading:` taking S to play the ⊥ role for a DISTINCT successor instantiation is retired
    (`CLAIMS.md`, C-DA2) and was never this statement (`ZeroParadox/Order/SnapCannotBe.lean` § IV).
    Nothing here builds a second semilattice or a second bottom, and it is not a novelty witness. -/
theorem c_da2_novelty {L : Type*} [ZPSemilattice L] (S : L)
    (hS_not_bot : S ≠ bot) :
    ¬(∀ x : L, join S x = x) := by
  rw [da2_bottom_characterization]
  exact hS_not_bot

/-! ## IV. DA-3 — Perspective-Relative Cardinality (DA-3-D1)

DA-3-D1: The accessible cardinality of a position p in semilattice L is the cardinality of the set of
states reachable from p by the partial order ≼. For finite L it is smaller off ⊥ of L (the finite
`example` of § V); on ℕ it is the same at 1 as at 0 (`ZeroParadox/Order/SnapCannotBe.lean` § III).

DA-3-C1 (candidate claim: appearance of absolute cardinality is an artifact of treating L
as having a view from outside; CANDIDATE in ZP-E v2.0, deferred to OQ-E2) has two readings: set
inclusion is the theorem `t_snap_accessible_proper_subset` (below); the predicate readings
fail on ℕ and `Ordinal`, so are hypotheses (`ZeroParadox/Order/PerspectiveReplication.lean`). -/

/-- DA-3-D1: Accessible cardinality from position p — the Cardinal of states ≽ p. -/
noncomputable def da3_accessibleCardinality {L : Type*} [ZPSemilattice L] (p : L) : Cardinal :=
  Cardinal.mk { x : L // le p x }

/-! ## V. T-SNAP (Accessible Shrink) — Structural Content of the Binary Snap

T-SNAP's algebraic core (join ⊥ ε₀ = ε₀, `t_snap_join`, from A4) is an identity
on the join operation. The deeper result is what the snap does to reachability:
before the snap, ⊥ can reach ALL of L; after the snap, ε₀ can reach only a proper
subset. This is the inverse face of the Zero Paradox: ⊥ is the universal source,
yet transitioning away from it permanently forecloses access to ⊥ itself. -/

section
-- [ZP port] Lean 4.35: `⊂` on `Set` now elaborates to `<` from `Set.instCompleteAtomicBooleanAlgebra`,
-- which carries `Classical.choice`; erasing the two Boolean-algebra instances here routes it through the
-- choice-free `Set.instDistribLattice` (`[propext, Quot.sound]`), the 4.30 footprint.
attribute [-instance] Set.instCompleteAtomicBooleanAlgebra Set.instBooleanAlgebra

/-- T-SNAP (accessible states shrink): the Binary Snap strictly narrows the set of
    reachable states. From ⊥, every element of L is accessible (A4: bot_le x always).
    From ε₀, only {x | ε₀ ≤ x} is accessible — a proper subset, since ⊥ is excluded:
    if le ε₀ ⊥ then le_antisymm (with le ⊥ ε₀, always true) gives ⊥ = ε₀,
    contradicting hne. This is the structural content beyond t_snap_machine := rfl.
    As cardinals: smaller for finite `L` (the `example` after this section), not on ℕ (the CONTROL
    beside `da3_accessibleCardinality` in `ZeroParadox/Order/SnapCannotBe.lean` § III). -/
theorem t_snap_accessible_proper_subset {L : Type*} [ZPSemilattice L] {ε₀ : L}
    (hne : (bot : L) ≠ ε₀) :
    {x : L | le ε₀ x} ⊂ {x : L | le bot x} := by
  constructor
  · intro x _; exact bot_le x
  · intro h
    exact hne (le_antisymm (bot_le ε₀) (h (bot_le bot)))
end

-- `Statement:` for finite `L` and `bot ≠ ε`, the accessible cardinality from `ε` is strictly smaller
-- than from ⊥ of `L` (Mathlib `Set.Finite.card_lt_card`).
example {L : Type*} [ZPSemilattice L] [Finite L] {ε : L} (h : (bot : L) ≠ ε) :
    da3_accessibleCardinality ε < da3_accessibleCardinality (bot : L) := by
  unfold da3_accessibleCardinality
  have hlt := Set.Finite.card_lt_card (Set.toFinite {x : L | le bot x})
    (t_snap_accessible_proper_subset h)
  have e1 : (Nat.card {x : L | le ε x} : Cardinal) = Cardinal.mk {x : L // le ε x} := Nat.cast_card
  have e2 : (Nat.card {x : L | le bot x} : Cardinal) = Cardinal.mk {x : L // le bot x} :=
    Nat.cast_card
  rw [← e1, ← e2]
  exact_mod_cast hlt

-- `Statement:` `t_snap_accessible_proper_subset` at any pair: the up-set of `y` is a proper subset of the up-set of `x` iff
-- `le x y` and `x ≠ y`; both directions (Mathlib `Set.Ici_ssubset_Ici`).
example {L : Type*} [ZPSemilattice L] {x y : L} :
    ({z | le y z} ⊂ {z | le x z}) ↔ (le x y ∧ x ≠ y) :=
  letI := zpSemilatticeSup L
  (Set.Ici_ssubset_Ici (a := y) (b := x)).trans lt_iff_le_and_ne

/-! ## VI. DP-2 — Execution Distinguishability and DA-1 Lean Formalization

DP-2 (Design Principle — Execution Distinguishability): Machine states carry execution
history independently of output values. A machine in state c₁ can output ⊥ (the null
value) while being in a configuration entirely distinct from a machine in state c₀: before and
after, equal values and different machine states (`dp2_execution_distinguishability`).

This separates two things the narrative might conflate: the *value* a machine produces
(which can be ⊥ in both cases) and the *machine state* (c₀ before execution, c₁ after).

DA-1's minimal-path form is `da1_minimal_path` below: it takes no hypothesis and does not
carry that the step is taken; given DA-1's precondition, c₀ → c₁ is D7's (ZP-E, T-SNAP
Step 3). Reading the returned null as a NEW null (C-DA2) is retired (`CLAIMS.md`). -/

/-! ### NO-GO gauge — `TrackedOutput` is a RECORD, not a requirements class. Two `MachinePhase`
fields and no laws, so any pair inhabits it and nothing can fail to be one. Its content is the
*separation* it enforces at use sites — output value distinct from machine state — not membership.
Flagged because `check_classes.py` keys on the `structure` keyword. -/

/-- A machine output tagged with the state that produced it.
    Separates the output value (what the machine returns) from the machine state
    (where the machine is). This structure is the formal content of DP-2. -/
structure TrackedOutput where
  value : MachinePhase   -- the value the machine returns
  state : MachinePhase   -- the machine state producing it
  deriving DecidableEq

/-- The pre-instantiation configuration: null value, c₀ machine state. -/
def preInstantiation : TrackedOutput := ⟨c₀, c₀⟩

/-- The post-instantiation configuration: null value returned, c₁ machine state — the same
    output value as preInstantiation in a different machine state. A record of the state after
    the step; it does not assert the step is taken (`tsnap_holds_but_nothing_moves`). -/
def postInstantiation : TrackedOutput := ⟨c₀, c₁⟩

/-- DP-2 (formal content): pre- and post-instantiation states are provably distinct
    even when both produce the null value ⊥. Execution history is encoded in the
    machine state, not the output value. -/
theorem dp2_execution_distinguishability :
    preInstantiation.value = postInstantiation.value ∧
    preInstantiation.state ≠ postInstantiation.state :=
  ⟨rfl, by decide⟩

/-- DA-1 Minimal Path. `Statement:` the pre-instantiation configuration (state c₀) and the
    post-instantiation configuration (state c₁) are DISTINCT while sharing an output value, so the
    output cannot show whether the step was taken. It takes no hypothesis and **does not carry that
    the step is taken** (`tsnap_holds_but_nothing_moves`). `Reading:` given DA-1's precondition,
    that the configuration reaching P₀ is a running machine's (Sense B), which is what the
    occurrence commitment asserts and which DA-1 consumes and does not supply, c₀ → c₁ is D7's
    (ZP-E, T-SNAP Step 3); this theorem is DA-1's formal core given DP-2. -/
theorem da1_minimal_path :
    let before := preInstantiation
    let after  := postInstantiation
    before.value = after.value ∧   -- same output value (both ⊥)
    before.state ≠ after.state ∧   -- distinct machine states
    before.state = c₀ ∧            -- before: pre-execution null
    after.state  = c₁ :=           -- after: the post-instantiation record's state
  ⟨rfl, by decide, rfl, rfl⟩

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox ZeroParadox ZPSemilattice ZeroParadox

#print axioms t_snap_join
#print axioms t_snap_machine
#print axioms t_snap_derived
#print axioms t_snap_given
#print axioms zpSemilatticeSup
#print axioms zpOrderBot
#print axioms t_snap_given_cover
#print axioms t_snap_derived_cover
#print axioms t_snap_irreversible
#print axioms monotone_off_isMin
#print axioms monotone_off_isMin_not_clusterPt
#print axioms antitone_off_isMax
#print axioms antitone_off_isMax_not_clusterPt
#print axioms state_sequence_off_bot
#print axioms inflationary_mapsTo_off_isMin
#print axioms preimage_off_isMin_eq_iff
#print axioms run_stays_iff_preimage_eq
#print axioms monotone_leaves_start_once
#print axioms state_sequence_stays_iff
#print axioms sup_lower_gc_linear
#print axioms machinePhase_snap_adjoints
#print axioms DiamondM3
#print axioms DiamondM3.join
#print axioms instZPSemilatticeDiamondM3
#print axioms m3_join_no_lower_adjoint
#print axioms DiamondM3.leb
#print axioms DiamondM3.meet
#print axioms instFintypeDiamondM3
#print axioms instLEDiamondM3
#print axioms instDecidableLEDiamondM3
#print axioms instPartialOrderDiamondM3
#print axioms instLatticeDiamondM3
#print axioms instBoundedOrderDiamondM3
#print axioms m3_zp_le_iff
#print axioms m3_not_distrib
#print axioms m3_gc_sup_iff
#print axioms m3_fork_shape
#print axioms m3_gc_inf_iff
#print axioms PentagonN5
#print axioms PentagonN5.leb
#print axioms PentagonN5.join
#print axioms PentagonN5.meet
#print axioms instFintypePentagonN5
#print axioms instLEPentagonN5
#print axioms instDecidableLEPentagonN5
#print axioms instPartialOrderPentagonN5
#print axioms instLatticePentagonN5
#print axioms instBoundedOrderPentagonN5
#print axioms instZPSemilatticePentagonN5
#print axioms n5_zp_le_iff
#print axioms n5_not_distrib
#print axioms n5_gc_sup_iff
#print axioms n5_zp_join_no_lower_adjoint
#print axioms n5_fork_shape
#print axioms n5_gc_inf_iff
#print axioms m3_minimal_above_bot_iff
#print axioms m3_no_least_above_bot
#print axioms m3_route_least
#print axioms twoBitLine
#print axioms twoBitLine_le_iff
#print axioms twoBitLine_surjective
#print axioms twoBitLineIso
#print axioms da2_bottom_characterization
#print axioms c_da2_novelty
#print axioms t_snap_accessible_proper_subset
#print axioms dp2_execution_distinguishability
#print axioms da1_minimal_path

end PurityCheck
