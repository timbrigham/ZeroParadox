import ZeroParadox.Order.Snap
import ZeroParadox.Ordinal.CnfBridge
import ZeroParadox.Valuation.SemilatticeInstance
import ZeroParadox.Valuation.SnapDichotomy
import ZeroParadox.Reals.OrderedField
import ZeroParadox.Multihomed.BoundaryOrder
import ZeroParadox.Multihomed.BoundaryBridge
import ZeroParadox.Information.CrossingTrials
import ZeroParadox.Valuation.PolePassage
import ZeroParadox.Valuation.BallLine
import ZeroParadox.Reals.ConnectedNoFirstStep
import ZeroParadox.Information.TwoRequirements
import ZeroParadox.Information.MaxEntropy
import ZeroParadox.Information.SnapEpsilonZero
import ZeroParadox.Information.TapeHalting
import ZeroParadox.Information.PoleWithinEnsemble
import ZeroParadox.Valuation.TowerTapeSnap
import ZeroParadox.Information.StartBit
import ZeroParadox.Settheory.QuineDichotomy
import ZeroParadox.Information.Dial
import ZeroParadox.Multihomed.TwoAdicBend
import ZeroParadox.Order.PerspectiveReplication
import ZeroParadox.Order.SnapMotion
import ZeroParadox.Order.CoverGap
import ZeroParadox.Valuation.DenseValueSet
import ZeroParadox.Information.FairCoinLadder
import ZeroParadox.Order.AdjointTemplate
import ZeroParadox.State.QubitSign
import ZeroParadox.Reals.ResolutionFirstStep

/-!
# Machine-checked characterization index of the snap ⊥ → ε₀ — what the snap IS and IS NOT

The snap leg of the trio with `ZeroParadox/BottomCannotBe.lean` and
`ZeroParadox/Ordinal/Epsilon0CannotBe.lean`. `#check` lines plus anonymous `example`s, its only proofs;
every gloss is `Statement:` or `Reading:`. ⊥ and ε₀ are roles, each relative to a named structure.

Bedrock: shape **derived**, not an axiom (`t_snap_derived`; AX-1 is retired, and the snap occurs given the occurrence commitment and DA-1); **one-way** (`t_snap_irreversible`); in the
2-adic chart the arc returns to the **same** 0 of ℤ_[2] (`snap_arc_z2_loop`). The reading "a new bottom" (C-DA2) is retired: `CLAIMS.md`, § IV.

## Engineer's Take

A canonical official representation of what the snap can and cannot be. Defined in Lean and referenced
by the proof assistant during development.
-/

section SnapCannotBeIndex

/-! ### § I. What the snap IS NOT — not an axiom, not reversible, not a return to the same `TrackedOutput` configuration -/
#check @ZeroParadox.t_snap_derived                    -- Statement: in `MachinePhase`, `c₀ ≠ c₁ ∧ c₁ ≠ c₀ ∧ join c₀ c₁ = c₁` — the shape (AX-1 is retired); that the snap occurs follows from the occurrence commitment together with DA-1, not from this line, and the next line is why
#check @ZeroParadox.tsnap_holds_but_nothing_moves     -- Statement: in `MachinePhase`, T-SNAP's statement holds together with a dynamics `stuckPhase` in which every phase is fixed, so T-SNAP is not an occurrence claim
-- `Statement:` a state sequence in `MachinePhase` that starts at its ⊥ `c₀` and never steps exists: the `example` in `ZeroParadox/Order/Snap.lean` stating that `MachinePhase` does not discharge `hocc` (`∃ S, S 0 = bot ∧ IsStateSequence S ∧ ∀ n, S (n + 1) = S n`).
#check @ZeroParadox.t_snap_irreversible              -- Statement: in any `ZPSemilattice`, for `le x y` and `x ≠ y`, no `z` has `join y z = x`. Reading: at `x := bot` and `y` any state above it (c₁ in `MachinePhase`, which the discrete chart names ε₀), no join from `y` returns to that semilattice's ⊥. The statement mentions neither ⊥ nor the snap
#check @ZeroParadox.monotone_off_isMin               -- Statement: in a partial order, a monotone sequence off a minimal point `b` of `α` (a least point is one, `IsBot.isMin`) at stage `m` is off `b` at every stage `n ≥ m`, and `b` is the greatest lower bound of no tail from `k ≥ m`; one way (`ZeroParadox/Order/Snap.lean`, with its controls)
#check @ZeroParadox.monotone_off_isMin_not_clusterPt  -- Statement: where the sets `Set.Ici a` are closed, that `b` is not a cluster point of the sequence, hence not its limit; one way
#check @ZeroParadox.antitone_off_isMax               -- Statement: the order dual: an antitone sequence off a maximal point `t` of `α` at stage `m` is off `t` at every stage `n ≥ m`, and `t` is the least upper bound of no tail from `k ≥ m`
#check @ZeroParadox.antitone_off_isMax_not_clusterPt  -- Statement: where the sets `Set.Iic a` are closed, that `t` is not a cluster point of the sequence, hence not its limit
#check @ZeroParadox.state_sequence_off_bot           -- Statement: the ZP form: a state sequence off ⊥ of `L` at stage `m` is off ⊥ of `L` at every stage `n ≥ m`, and in ZP-A's induced order ⊥ of `L` is the greatest lower bound of no tail from `k ≥ m`. Reading: about the least point of that order; in ℤ_[2] by size the arc's images start at 0 of ℤ_[2], are nonzero from stage 1 on, and from there descend to that same 0 (`snap_arc_z2_loop`, § IV)
#check @ZeroParadox.preimage_off_isMin_eq_iff        -- Statement: for a map `g` with `x ≤ g x` everywhere and a minimal point `b`, the set of points other than `b` is its own preimage under `g` iff `g b = b`; both directions. It is always sent into itself (`inflationary_mapsTo_off_isMin`)
#check @ZeroParadox.state_sequence_stays_iff         -- Statement: joins that may differ at each stage, from ⊥ of `L`: the sequence stays at ⊥ of `L` iff at every stage the points other than ⊥ of `L` are their own preimage under that stage's join; both directions. Generic form: `run_stays_iff_preimage_eq`
#check @ZeroParadox.monotone_leaves_start_once       -- Statement: a monotone sequence in a partial order that is somewhere off its starting point has exactly one stage at that point whose next stage is off it. That it is somewhere off it is a hypothesis
#check @ZeroParadox.no_upper_adjoint_of_moves_bot    -- Statement: on a partial order with a least element, a self-map `f` with `f ⊥ ≠ ⊥` (⊥ of `α`) is not a lower adjoint, that is, has no upper adjoint (Mathlib `GaloisConnection.l_bot`). Statement: COINCIDENCE, such a map can still be undone from below: successor on `ℕ` moves 0, so has no upper adjoint, and truncated predecessor, its lower adjoint, undoes it (the `example` after `no_lower_adjoint_of_moves_top`, `ZeroParadox/Order/AdjointTemplate.lean`). A different statement from `t_snap_irreversible`
#check @ZeroParadox.snapNucleus_no_upper_adjoint      -- Statement: no `g` has `GaloisConnection snapNucleus g` on `Ordinal`, since `snapNucleus` moves ⊥ of `Ordinal`; its lower adjoint `snapLower` (`snapLower_gc`) exists (`ZeroParadox/Ordinal/SnapNucleus.lean`, indexed in `ZeroParadox/Ordinal/Epsilon0CannotBe.lean` § VII)
#check @ZeroParadox.sup_lower_gc_linear               -- Statement: on a linear order with a least element, `y ↦ if y ≤ a then ⊥ else y` is the lower adjoint of the join map `· ⊔ a` (`ZeroParadox/Order/Snap.lean`)
#check @ZeroParadox.machinePhase_snap_adjoints        -- Statement: on `MachinePhase`, the constant map to `c₀` is the lower adjoint of `x ↦ join x c₁`, and no `g` has `le (join x c₁) y ↔ le x (g y)`
#check @ZeroParadox.m3_join_no_lower_adjoint          -- Statement: CONTROL, on the `ZPSemilattice` `DiamondM3` no `l` has `le (l y) x ↔ le y (join x a1)`
#check @ZeroParadox.gc_sup_iff_finite                 -- Statement: on a finite bounded lattice, `· ⊔ a` has a lower adjoint iff `(x ⊓ y) ⊔ a = (x ⊔ a) ⊓ (y ⊔ a)` for all `x y`; both directions (`ZeroParadox/Order/AdjointTemplate.lean` § VI)
#check @ZeroParadox.forall_gc_sup_iff_distrib_finite  -- Statement: on a finite bounded lattice, every `· ⊔ a` has a lower adjoint iff the lattice is distributive; both directions
#check @ZeroParadox.distrib_of_forall_gc_sup          -- Statement: on any lattice, if every `· ⊔ a` has a lower adjoint then the lattice is distributive; one way, no finiteness hypothesis
#check @ZeroParadox.gc_sup_iff_unique_minimal         -- Statement: on a `WellFoundedLT` lattice, `· ⊔ a` has a lower adjoint iff for every `y` the set `{x | y ≤ x ⊔ a}` has exactly one minimal element; both directions
#check @ZeroParadox.cl_join_no_lower_adjoint          -- Statement: CONTROL, on the infinite distributive lattice `CL` the map `· ⊔ ↑(toDual {0})` has no lower adjoint
#check @ZeroParadox.m3_gc_sup_iff                     -- Statement: on `DiamondM3` (textbook name M3), `· ⊔ a` has a lower adjoint iff `a` is ⊥ or ⊤ of `DiamondM3` (`ZeroParadox/Order/Snap.lean`)
#check @ZeroParadox.m3_fork_shape                     -- Statement: on `DiamondM3` at `a = a1`, for `y` in `{a2, a3, ⊤}` the minimal `x` with `y ≤ x ⊔ a1` are exactly `a2` and `a3`; for `y` in `{⊥, a1}` the only one is ⊥ of `DiamondM3`
#check @ZeroParadox.n5_gc_sup_iff                     -- Statement: on `PentagonN5` (textbook name N5), `· ⊔ a` has a lower adjoint iff `a ≠ p`
#check @ZeroParadox.n5_zp_join_no_lower_adjoint       -- Statement: CONTROL, on the `ZPSemilattice` `PentagonN5` no `l` has `le (l y) x ↔ le y (join x p)`
#check @ZeroParadox.n5_fork_shape                     -- Statement: on `PentagonN5` at `a = p`, the minimal `x` with `q ≤ x ⊔ p` are exactly `q` and `r`; for every `y ≠ q` any two minimal `x` with `y ≤ x ⊔ p` are equal
#check @ZeroParadox.m3_gc_inf_iff                     -- Statement: on `DiamondM3`, `· ⊓ a` has an upper adjoint iff `a` is ⊥ or ⊤ of `DiamondM3`
#check @ZeroParadox.n5_gc_inf_iff                     -- Statement: on `PentagonN5`, `· ⊓ a` has an upper adjoint iff `a ≠ q`
#check @ZeroParadox.m3_no_least_above_bot             -- Statement: in `DiamondM3` no point is least among the points strictly above ⊥ of `DiamondM3`; the minimal ones are `a1`, `a2`, `a3` (`m3_minimal_above_bot_iff`, `ZeroParadox/Order/Snap.lean`)
#check @ZeroParadox.m3_route_least                    -- Statement: for an atom `a` of `DiamondM3`, `a` is the least point of `{⊥, a, ⊤}` strictly above ⊥ of `DiamondM3`
#check @ZeroParadox.twoBitLineIso                      -- Statement: an order isomorphism from `DiamondM3` onto the lattice of subspaces of `ZMod 2 × ZMod 2`
#check @ZeroParadox.dp2_execution_distinguishability  -- Statement: `preInstantiation` and `postInstantiation` share the output value and differ in machine state. Reading: the post-snap null and the pre-snap null are distinct instances in `TrackedOutput`; in the ℤ₂ chart the arc reapproaches the SAME 0 (`snap_arc_z2_loop`, § IV)
#check @ZeroParadox.da1_minimal_path                  -- Statement: the two configurations are DISTINCT while sharing an output value, with states `c₀` before and `c₁` after. It does NOT carry that the step is taken, and irrecoverability is not in it — see the fence in its home docstring

/-! ### § II. What the snap IS — the SHAPE of the join transition ⊥ → ε₀; that it occurs follows from the occurrence commitment and DA-1 -/
#check @ZeroParadox.t_snap_join                       -- Statement: in any `ZPSemilattice`, `join bot x = x` for every `x` (A4, `bot_join`); the binder is named ε₀. Reading: the algebraic core ⊥ ∨ ε₀ = ε₀
#check @ZeroParadox.t_snap_machine                    -- Statement: in `MachinePhase`, `join c₀ c₁ = c₁` (initial → running)
#check @ZeroParadox.t_snap_given                      -- Statement: over any ZPSemilattice, `S 0 = bot` (CC-1) and `S 1 ≠ S 0` (occurrence at the first step) give `t_snap_derived`'s shape at S 0, S 1; the inequalities restate `hocc`, and only the join comes from A4. No binder makes `S 1` an atom above `S 0`, and the step is assumed (`hocc`), not forced. Two commitments are the binders; `t_snap_derived` is its MachinePhase instance at a sequence chosen to move, and `MachinePhase` does not discharge `hocc`
-- Reading: CARRIER — the occurrence commitment, in two charts. Execution chart: instantiation occurs (Sense B,
--   a running configuration). Slot chart: the realized run has fired at least once, the hypothesis
--   `hw` of `t_snap_of_fires_once` (`ZeroParadox/Information/CrossingTrials.lean` § VIII).
#check @ZeroParadox.t_snap_of_fires_once             -- Statement: if `φ : Bool → L` sends `false` to ⊥ of `L` and `true` to a point other than ⊥ of `L`, and the tape `w` fires at some stage (`hw`), then `φ ∘ firedRun w hw` meets `t_snap_given`'s `hcc1` and `hocc` and is a state sequence; one way
#check @ZeroParadox.trials_fires_once                -- Statement: if `0 < p ≤ 1`, the tapes that fire at some stage have `trials p hp` measure one; it names no tape
#check @ZeroParadox.exists_startBit_iff              -- Statement: a tape has a first `true` iff it is not ⊥ of `ℕ → Bool`, so `hw` of `t_snap_of_fires_once` holds exactly at the tapes other than ⊥ of `ℕ → Bool`. Reading: the start bit (`ZeroParadox/Information/StartBit.lean`)
-- `Statement:` CONTROL, a particular tape need not fire: the all-`false` tape fires at no stage.
example : ¬ ∃ k, (fun _ => false : ℕ → Bool) k = true := fun ⟨_, h⟩ => Bool.false_ne_true h
-- `Statement:` occurrence once: for every `φ`, the sequence `φ ∘ firedRun` is not strict: it repeats
-- from index 1, so it is not an `IsStrictStateSequence` (ZP-A's proper ascent at every step).
example {L : Type*} [ZeroParadox.ZPSemilattice L] (φ : Bool → L) (w : ℕ → Bool) (hw : ∃ k, w k = true) :
    ¬ ZeroParadox.ZPSemilattice.IsStrictStateSequence (φ ∘ ZeroParadox.firedRun w hw) := fun h => by
  have a : ZeroParadox.firedRun w hw 1 = true := (ZeroParadox.firedRun_spec w hw).2 0
  have b : ZeroParadox.firedRun w hw 2 = true := (ZeroParadox.firedRun_spec w hw).2 1
  exact h.2 1 (show φ (ZeroParadox.firedRun w hw 1) = φ (ZeroParadox.firedRun w hw 2) by rw [a, b])
-- Reading: CARRIER — the two charts correspond: a firing is read as an instantiation. That correspondence is
--   not proved; a firing is not shown to be an execution event.
#check @ZeroParadox.toComp_det_results_iff_slotRun   -- Statement: `toComp (det w)` halts at exactly step `n` iff `slotRun w` is `false` at `n` and `true` at `n + 1`; both directions. Reading: the firing step is the step at which the waiting computation `toComp (det w)` halts; that is when, not what (`ZeroParadox/Information/TapeHalting.lean`)
-- Reading: CARRIER. "⊥ → ε₀" in the lines that use c₁ (`t_snap_derived`, `t_snap_machine`) is the
--   discrete-state chart, where ε₀ names the first state above ⊥ (c₁ in `MachinePhase`), and "atom above
--   ⊥" is a claim in that chart only. `t_snap_join`, `t_snap_irreversible` and
--   `t_snap_accessible_proper_subset` are generic: they hold at other points too, `t_snap_join` at ⊥
--   itself. The ordinal ε₀ is indexed in `ZeroParadox/Ordinal/Epsilon0CannotBe.lean`: the operator
--   α ↦ ω^α seeded at the base ⊥ (`epsilon0_eq_nfp_bot`), least fixed point AND tower supremum at once
--   (`epsilon0_min_eq_max`), never ⊥ (`epsilon0_ne_bot`). One order, restricted to two carriers, gives
--   two answers on covering. On all ordinals ⊥ ⋖ ε₀ is FALSE: 1 lies strictly between (first example).
--   On the carrier {0} ∪ {fixed points of α ↦ ω^α}, where 0 is adjoined by definition (`Or.inl`), ε₀
--   DOES cover ⊥, since no fixed point lies below it (`nothing_between_is_a_step`; last example).
example : ¬ ((⊥ : Ordinal) ⋖ Ordinal.epsilon 0) := fun h =>
  h.2 (show (⊥ : Ordinal) < 1 by rw [Ordinal.bot_eq_zero]; exact zero_lt_one)
    (lt_trans Ordinal.one_lt_omega0 (Ordinal.omega0_lt_epsilon 0))
-- `Statement:` ε₀ is a limit ordinal: it is not minimal (`Ordinal.epsilon_pos`) and covers no ordinal
-- at all (no `b` has `b ⋖ ε₀`).
example : Order.IsSuccLimit (Ordinal.epsilon 0) := by
  refine Order.IsSuccPrelimit.isSuccLimit_of_not_isMin ?_ (not_isMin_iff.2 ⟨0, Ordinal.epsilon_pos 0⟩)
  rw [Ordinal.isSuccPrelimit_iff_omega0_dvd, ← Ordinal.omega0_opow_epsilon 0]
  simpa only [Ordinal.opow_one] using
    Ordinal.opow_dvd_opow Ordinal.omega0 (Order.one_le_iff_pos.2 (Ordinal.epsilon_pos 0))
example : (⟨0, Or.inl rfl⟩ : {o : Ordinal | o = 0 ∨ Ordinal.omega0 ^ o = o}) ⋖
    ⟨Ordinal.epsilon 0, Or.inr ZeroParadox.epsilon0_is_fixedpoint⟩ := by
  refine ⟨Ordinal.epsilon_pos 0, ?_⟩
  rintro ⟨c, hc | hc⟩ h0 hε
  · exact (ne_of_gt (show (0 : Ordinal) < c from h0)) hc
  · exact ZeroParadox.nothing_between_is_a_step c hε hc
-- `Statement:` `t_snap_given`'s binders and AX-B1's `HasFirstStep` form do not supply the cover. On ℕ
-- (join `max`, ⊥ = 0) the run 0, 2, 2, … meets `hcc1`, `hocc` and `HasFirstStep 0`, and `S 1` does not
-- cover `S 0`: 1 lies between.
example : let S : ℕ → ℕ := fun n => if n = 0 then 0 else 2
    S 0 = ZeroParadox.ZPSemilattice.bot ∧ S 1 ≠ S 0 ∧ ZeroParadox.HasFirstStep (0 : ℕ) ∧
      ¬ (S 0 ⋖ S 1) :=
  ⟨rfl, by decide, ⟨1, Nat.lt_succ_self 0, fun c h1 h2 => by omega⟩,
    fun h => h.2 (c := 1) (by decide) (by decide)⟩
-- `Statement:` on ℕ the run 0, 2, 4, … starts at ⊥ = 0 and is a state sequence, every point has a
-- first step, and no step of the run is a cover. Reading: a first step at ⊥ does not select the run's
-- steps.
open ZeroParadox ZeroParadox.ZPSemilattice in
example :
    let S : ℕ → ℕ := fun n => 2 * n
    S 0 = bot ∧ IsStateSequence S ∧ (∀ m : ℕ, HasFirstStep m) ∧ ∀ n, ¬ (S n ⋖ S (n + 1)) := by
  refine ⟨rfl, ⟨fun n => 2 * (n + 1), fun n => ?_⟩,
    fun m => ⟨m + 1, Nat.lt_succ_self m, fun c h1 h2 => by omega⟩,
    fun n h => h.2 (c := 2 * n + 1) (by dsimp only; omega) (by dsimp only; omega)⟩
  show 2 * (n + 1) = max (2 * n) (2 * (n + 1))
  omega
#check @ZeroParadox.t_snap_given_cover              -- Statement: `t_snap_given` with the cover as a third hypothesis `hcov`, in ZP-A's induced order (`zpSemilatticeSup`); concludes `t_snap_given`'s triple and `bot ⋖ S 1`, the latter `hcov` transported along `hcc1`, and `hocc` follows from `hcov`. The run above meets every binder but `hcov`
-- `Statement:` the run above, in that order: 2 does not cover 0. The order is passed with `@`, since
-- a `letI` loses to ℕ's own `<`.
example : ¬ @CovBy ℕ (ZeroParadox.zpSemilatticeSup ℕ).toLT 0 2 := fun h =>
  h.2 (c := 1) ⟨show ZeroParadox.ZPSemilattice.join 0 1 = 1 by decide,
      show ¬ ZeroParadox.ZPSemilattice.join 1 0 = 0 by decide⟩
    ⟨show ZeroParadox.ZPSemilattice.join 1 2 = 2 by decide,
      show ¬ ZeroParadox.ZPSemilattice.join 2 1 = 1 by decide⟩
#check @ZeroParadox.snap_of_two_requirements          -- Statement: if ⊥ of `L` has a first step in ZP-A's induced order (`BotHasFirstStep L`) and the tape `w` avoids every zero-block test for `trials p hp` with `0 < p` (`ZeroBlockTypical`), then some `φ : Bool → L` and some proof `hw` that `w` fires make `S := φ ∘ firedRun w hw` a state sequence with `S 0 = bot` and `S 1 ≠ S 0` that carries `t_snap_given_cover`'s conclusion, the triple and `bot ⋖ S 1`; one way. `φ` is built from the cover's witness; no map from ⊥ of `L` to a tape appears
-- Reading: CARRIER — the slot chart's `hw` from typicality of one tape, the cover from AX-B1's form on `L`, each a
--   hypothesis and neither discharged (the `NNReal` and all-`false` controls in `ZeroParadox/Information/TwoRequirements.lean`).
#check @ZeroParadox.snap_of_firstStep_MLRandom        -- Statement: the same conclusion with `ZeroBlockTypical` replaced by Martin-Löf randomness for `trials p hp` (`MLRandom`, defined in `ZeroParadox/Information/TwoRequirements.lean`), which implies it (`zeroBlockTypical_of_MLRandom`); one way. No tape is named and ⊥ of `L` is not claimed random
#check @ZeroParadox.phase_snap_of_MLRandom            -- Statement: CORNER, on `WithBot Ordinal` under join `max` (`ZeroParadox/Information/SnapEpsilonZero.lean`): if `w` is Martin-Löf random for `trials p hp` with `0 < p`, some run starting at ⊥ of `WithBot Ordinal` has `S 1` covering that ⊥, equal to the snap `↑0 ≠ ↑ε₀`, and sent to `↑ε₀` by `phaseUpAndOver.up`; one way
#check @ZeroParadox.epsilonOrZero_snap_of_MLRandom    -- Statement: COVER, on `EpsilonOrZero`, the subtype `{o : Ordinal // o = 0 ∨ ω ^ o = o}` (the carrier of the ε₀-covers-0 `example` earlier in this section), under join `max`: if `w` is as above, some run starting at `epsilonOrZero_bot`, ⊥ of `EpsilonOrZero` (value 0 of `Ordinal`), has `S 1` covering it with value ε₀ ≠ 0; one way. The two are related by `epsilonOrZeroIsoLanding_spec`, and neither is the snap's only form
#check @ZeroParadox.phase_snap_of_fires               -- Statement: the CORNER conclusion for every firing tape, no randomness hypothesis, with the map fixed (`phaseSnapMap`: `false` to ⊥ of `WithBot Ordinal`, `true` to `↑0`); one way
#check @ZeroParadox.epsilonOrZero_snap_of_fires       -- Statement: the COVER conclusion for every firing tape, no randomness hypothesis, with the map fixed (`epsilonOrZeroSnapMap`: `false` to ⊥ of `EpsilonOrZero`, `true` to ε₀); one way
#check @ZeroParadox.firedRun_indep                    -- Statement: every two firing tapes give the same `firedRun`
#check @ZeroParadox.snap_ae_of_firstStep              -- Statement: if ⊥ of `L` has a first step (`BotHasFirstStep L`) and `0 < p ≤ 1`, then for `trials p hp`-almost every tape `w` some `φ` and `hw` give `snap_of_two_requirements`'s conclusion; one way. Almost every, not every: the all-`false` tape never fires. No map from ⊥ of `L` to a tape or to `trials p hp` appears
-- `Statement:` at `L := MachinePhase` the first step is proved (`t_snap_derived_cover`), so there
-- `snap_ae_of_firstStep` needs only `0 < p ≤ 1`; almost every tape, not every.
open ZeroParadox ZeroParadox.ZPSemilattice MeasureTheory in
example (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ∀ᵐ w ∂(trials p hp), ∃ (φ : Bool → MachinePhase) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup MachinePhase; (bot : MachinePhase) ⋖ S 1) :=
  snap_ae_of_firstStep ⟨c₁, t_snap_derived_cover.2⟩ p hp hp0
#check @ZeroParadox.mlRandom_and_snap_ae             -- Statement: `snap_ae_of_firstStep` (general in `L`, hypothesis `BotHasFirstStep L`), with `MLRandom (trials p hp) w` conjoined: almost every tape is Martin-Löf random for `trials p hp` and gives that conclusion; one way
#check @ZeroParadox.maxEntropy_mlRandom_and_snap_ae    -- Statement: the same, with `0 < p` replaced by `binEntropy p = log 2`, the maximum-entropy coin `p = 1/2` (`ZeroParadox/Information/MaxEntropy.lean`); one way. No tape law of ⊥ of `L` is constructed, and `BotHasFirstStep L` stays a hypothesis
-- Reading: CARRIER — firing somewhere, in two charts (`ZeroParadox/Information/PoleWithinEnsemble.lean` § IX).
--   Quotient chart, modulo `trials p hp`-null sets: for `0 < p` it is exactly ⊤ of `Germ (ae (trials p hp)) Prop`.
--   Pointwise chart: it fails at ⊥ of `ℕ → Bool` and at no other tape (the § II CONTROL `example` in that file);
--   for `0 < p` that tape is null, and the quotient forgets it along with every other null set. Neither is THE chart.
--   Prior art: on measurable predicates the quotient is the Boolean algebra underlying the measure algebra (Fremlin, *Measure Theory* Vol. 3, §321H).
#check @ZeroParadox.snap_ae_fixed_phi                 -- Statement: if `0 < p ≤ 1` and `φ : Bool → L` sends `false` to ⊥ of `L` and `true` elsewhere, almost every tape fires and gives `t_snap_of_fires_once`'s conclusion; one way. Against `snap_ae_of_firstStep` above it has no `BotHasFirstStep L` hypothesis AND no cover `bot ⋖ S 1` in its conclusion, and `φ` is given (with hypotheses on `φ false` and `φ true`) rather than produced, so it is not that line with one hypothesis fewer. No map from ⊥ of `L` to a tape appears
#check @ZeroParadox.fires_ae_eq_univ                  -- Statement: if `0 < p ≤ 1`, the firing set is `trials p hp`-a.e. equal to `Set.univ`
#check @ZeroParadox.fires_germ_eq_top                 -- Statement: if `0 < p ≤ 1`, "fires somewhere" is ⊤ of `Germ (ae (trials p hp)) Prop`
#check @ZeroParadox.snap_germ_eq_top                  -- Statement: under `snap_ae_fixed_phi`'s hypotheses, "fires and gives `t_snap_of_fires_once`'s conclusion" is ⊤ of `Germ (ae (trials p hp)) Prop`; a fact about the quotient, not about every tape
#check @ZeroParadox.snap_fails_at_allFalse            -- Statement: CONTROL, for every `φ`, the all-`false` tape (⊥ of `ℕ → Bool`) has no firing proof, so no `φ ∘ firedRun` from it steps at index 1
#check @ZeroParadox.ae_but_not_every                  -- Statement: CONTROL, if `0 < p ≤ 1`, almost every tape fires and not every tape does
#check @ZeroParadox.fires_germ_pure_bot               -- Statement: CONTROL, along `pure` at the all-`false` tape, "fires somewhere" is ⊥ of that filter's germs
#check @ZeroParadox.never_fires_ae_zero               -- Statement: CONTROL, `trials 0 hp`-almost every tape fires nowhere
#check @ZeroParadox.fires_germ_eq_bot_zero            -- Statement: CONTROL, at `p = 0`, "fires somewhere" is ⊥ of `Germ (ae (trials 0 hp)) Prop`
#check @ZeroParadox.germ_top_ne_bot                   -- Statement: CONTROL, ⊤ ≠ ⊥ in `Germ (ae (trials p hp)) Prop` for every `p ≤ 1`: the quotient is not degenerate
#check @ZeroParadox.dial_jump_into_L                  -- Statement: the dial (`ZeroParadox/Information/Dial.lean`): if `φ : Bool → L` sends `false` to ⊥ of `L` and `true` elsewhere, at `p = 0` almost every image run `φ ∘ slotRun w` is ⊥ of `L` at every stage, and for `0 < p ≤ 1` almost every one is somewhere not ⊥ of `L`; forward maps only
#check @ZeroParadox.dial_digital_limit                -- Statement: the mass of "fires within the first `n` stages", `1 - (1 - p) ^ n` and continuous in `p`, tends as `n → ∞` to the switch, 0 at `p = 0` and 1 for `p > 0`; not uniformly on `(0, 1]` (`dial_not_uniform`)
#check @ZeroParadox.schedule_fires_of_tsum_top        -- Statement: with independent stage chances `q n` (`fadingTrials`) whose sum diverges, some stage fires with probability one; `schedule_never_pos`: with a convergent sum and every `q n < 1`, with positive probability no stage fires
#check @ZeroParadox.schedule_snap_ae                  -- Statement: `snap_ae_of_firstStep` with `trials p hp` replaced by `fadingTrials q hq` whose chances sum to ∞: if ⊥ of `L` has a first step, almost every tape gives a run stepping off ⊥ of `L` to a cover; one way
#check @ZeroParadox.stepOff_mass                      -- Statement: the dial (`ZeroParadox/Information/Dial.lean` § IV): for every carrier `L`, no assumption beyond the `ZPSemilattice` structure, the `trials p hp` mass of `stepOff L`, `snap_ae_of_firstStep`'s event, is 1 if ⊥ of `L` has a first step (`BotHasFirstStep L`) and `p ≠ 0`, and 0 otherwise
#check @ZeroParadox.stepOff_ae_iff                    -- Statement: at `0 < p ≤ 1`, almost every tape is in `stepOff L` iff `BotHasFirstStep L`; both directions
#check @ZeroParadox.linear_stepOff_mass_one_iff       -- Statement: on a linear order with a least element (join `max`), that mass is 1 iff the order has an atom (`IsAtom`, via `bot_covBy_iff`) and `p ≠ 0`
#check @ZeroParadox.dense_stepOff_mass_zero           -- Statement: one way: densely ordered gives mass 0 at every `p`; CONTROL `W := WithTop (WithTop NNReal)` is not densely ordered (`W_not_dense`) and its ⊥ has no first step (`W_not_firstStep`), so the converse fails
#check @ZeroParadox.zero_mass_two_causes              -- Statement: the mass of `stepOff` is 0 at `p = 0` on `Bool` (join `||`), where almost every tape never fires, and at `0 < p ≤ 1` on `NNReal` (join `max`), where almost every tape fires
#check @ZeroParadox.boolNInfL_stepOff_mass            -- Statement: on `Bool × ℕ∞ᵒᵈ` (product order, join `⊔`) the mass of `stepOff` is the switch, while ⊥ of `Bool × ℕ∞ᵒᵈ` is also the limit of a run of covers (`boolNInfL_bot_cover_and_limit`); CONTROL `nInfDual_stepOff_mass`: 0 on `ℕ∞ᵒᵈ` alone
#check @ZeroParadox.boolN2_stepOff_mass               -- Statement: the same on `Bool × N2`, `N2` the norm image of ℤ_[2] in `ℝ≥0` (`e2 : ℕ∞ᵒᵈ ≃o N2`, `normN2_eq_e2_q2Val`): the mass of `stepOff` is the switch, while ⊥ of `Bool × N2` is also the limit of a run of covers (`boolN2_bot_cover_and_limit`)
#check @ZeroParadox.log2Chart_stepOff_mass_zero       -- Statement: on `WithBot ℤ`, the target of `Int.log 2` extended by ⊥ (`log2WithBot`, `ZeroParadox/Information/Dial.lean` § XV), each `k` is covered by `k + 1` and the mass of `stepOff` is 0 at every `p` (`withBotInt_no_atom`)
#check @ZeroParadox.carrier_readout_stepOff_mass      -- Statement: the mass of `stepOff` is 0 at every `p` on `NNReal` (join `max`) and the switch on ℕ under `natZPSemilattice` (join `max`), the carrier of the dyadic readouts `obsCeil`, `obsFloor` (`ZeroParadox/Reals/ResolutionFirstStep.lean`)
#check @ZeroParadox.obsCeil_eq_one_iff                -- Statement: the ceiling readout at resolution `2⁻ⁿ` is 1 exactly on `0 < x`, `x · 2ⁿ ≤ 1`, and 0 exactly at 0 (`obsCeil_eq_zero_iff`)
#check @ZeroParadox.q2_norm_not_mem_Ioo               -- Statement: no norm of `ℚ_[2]` lies in an open band `(2 ^ k, 2 ^ (k + 1))`; the nonzero norms are the left ends (`q2_log2_norm`)
-- Reading: CARRIER, mass 0 alone does not tell the dial at 0 from ⊥ of the carrier having no first step (⊥ of `Bool` has one, `bool_botHasFirstStep`; ⊥ of `NNReal` has none, `nnreal_not_botHasFirstStep`).
#check @ZeroParadox.lintegral_wait                    -- Statement: the mean of `wait` (stages before the first firing) under `trials p hp` is `p⁻¹ - 1` in `ℝ≥0∞`: for `0 < p`, the geometric distribution's mean `(1 - p)/p`; at `p = 0`, ⊤ of `ℝ≥0∞`, where Mathlib's `geometricMeasure 0` is `Measure.dirac 0`, mean 0
#check @ZeroParadox.wait_mean_existsUnique            -- Statement: every `y : ℝ≥0∞`, ⊤ included, is the mean of `wait` at exactly one `p ≤ 1` (`wait_mean_surj`, `wait_mean_inj`)
#check @ZeroParadox.dial_pinned_faces                 -- Statement: if `binEntropy p > 0` (equivalently `0 < p < 1`, `dial_entropy_pos_iff`), "some stage fires" has mass 1 and every tape, ⊥ of `ℕ → Bool` among them, is in the support of `trials p hp` and null
#check @ZeroParadox.fair_wait_offset                  -- Statement: under `fairTape`, the wait to the first disagreement with a tape `t` (`det_xorOffset_eq_ofNat_iff`) has the law of the wait from ⊥ of `ℕ → Bool`; `xorOffset_measurePreserving_iff`: for `p ≤ 1` and `t` not ⊥ of `ℕ → Bool`, `xorOffset t` preserves `trials p hp` only at `p = 1/2`
#check @ZeroParadox.forall_xorOffset_measurePreserving_iff -- Statement: a probability measure on `ℕ → Bool` is preserved by every translation `xorOffset t` iff it is `fairTape`, the Cantor group's normalized Haar measure (`fairTape_isAddHaarMeasure`, `eq_fairTape_of_forall_xorOffset`); ⊥ of `ℕ → Bool` stays the least tape in the pointwise order (`bot_le`)
#check @ZeroParadox.ae_ne_every_ref_iff               -- Statement: for `p ≤ 1`, for every reference tape `t`, `trials p hp`-almost every tape differs from `t` (fires read against `t`, `exists_xorOffset_true_iff`) iff `0 < p < 1`, iff positive binary entropy (`ae_ne_every_ref_iff_entropy_pos`); both directions (`ZeroParadox/Information/FairCoinLadder.lean` § B)
#check @ZeroParadox.firstStep_law_ref_free_iff        -- Statement: for `p ≤ 1`, the law of the first-step time read against `t` equals the law read against ⊥ of `ℕ → Bool` at every finite stage, for every `t`, iff `p = 1/2`, iff `binEntropy p = log 2` (`firstStep_law_ref_free_iff_maxEnt`), iff every `xorOffset t` preserves `trials p hp` (`firstStep_law_ref_free_iff_forall_measurePreserving`); both directions; CONTROLs `p = 1/4` and `p = 1` fail
#check @ZeroParadox.snap_ae_and_ref_free              -- Statement: if `BotHasFirstStep L` and `binEntropy p = log 2`, almost every tape gives the snap and the first-step law is the same against every reference tape; one way, and only the second conjunct uses maximality
#check @ZeroParadox.kraft_bound_iff                   -- Statement: for `p ≤ 1`, `trials p hp (compressibleTapes D c) ≤ 2⁻ᶜ` for every prefix-free decoder `D` and every `c` iff `p = 1/2` (`kraft_bound_iff_maxEnt`: iff `binEntropy p = log 2`); both directions. `D` ranges over all functions on words, not an optimal machine
#check @ZeroParadox.sgnCoord_orthogonal_iff           -- Statement: for `p ≤ 1` and `i ≠ j`, `∫ sgnCoord i * sgnCoord j ∂(trials p hp) = 0` iff `p = 1/2`; both directions; the covariance of `sgnCoord i` and `sgnCoord j` is 0 at every `p ≤ 1` (`sgnCoord_covariance_eq_zero`) (`ZeroParadox/Information/FairCoinLadder.lean` § E)
-- Reading: CARRIER, `snap_ae_of_firstStep` above needs only `0 < p ≤ 1`, so maximal complexity is not load-bearing for occurrence (the `p = 1` CONTROL in § A of `ZeroParadox/Information/FairCoinLadder.lean`); maximal entropy is load-bearing for the first-step law not depending on the reference tape (`firstStep_law_ref_free_iff`), and at `p = 1` the firing mass is 1 against ⊥ of `ℕ → Bool` and 0 against the all-`true` tape (the § B `example` there)
-- Reading: CARRIER, the tower tape fed to the snap as a family indexed by chart, never a union
--   (`ZeroParadox/Valuation/TowerTapeSnap.lean`): `tapeIso` carries `towerTape [] x` to a tape `ℕ → Bool`.
#check @ZeroParadox.towerTape_fires_iff               -- Statement: `tapeIso (towerTape [] x)` fires iff `x ≠ botEnd`; at `botEnd` it is ⊥ of `ℕ → Bool` (`towerTape_floor_allFalse`)
#check @ZeroParadox.towerTape_snap_pointwise          -- Statement: pointwise chart, under `snap_ae_fixed_phi`'s hypotheses on `φ`, every seed `x ≠ botEnd` gives `t_snap_of_fires_once`'s conclusion on its tower tape
#check @ZeroParadox.towerTape_snap_ae                 -- Statement: almost-everywhere chart, if `0 < p ≤ 1`, for `trials p hp`-almost every tape `w` the seed `tapeIso.symm w` does; one way. `snap_germ_eq_top` above is the quotient form of `snap_ae_fixed_phi` on the bare tape `w`, not of this seed statement
#check @ZeroParadox.towerTapes_null                   -- Statement: CONTROL, if `0 < p ≤ 1`, the set of tower tapes is `trials p hp`-null
-- Reading: CARRIER, the law sits on the seed `tapeIso.symm w`, not on the packed tower tape.
-- `Statement:` on `Set Bool` (join `∪`, ⊥ = ∅) `∅` has two distinct covers in that order, with join
-- `Set.univ`, so `hcov` does not fix the target; on a carrier with its own linear order,
-- `axb1_gives_unique_target` fixes the cover in that order. Reading: prior art, Winskel, *Event
-- structures*, LNCS 255 (1987). `Set Bool` is, up to renaming events, the configuration domain of
-- Example 1.1.6 p. 328, concurrency, the "little square"; Example 1.1.5 p. 327, conflict, is the
-- contrast, two covers of ∅ with no join; within the class every pair has a join (next example), so
-- 1.1.5's shape does not arise.
example : letI : ZeroParadox.ZPSemilattice (Set Bool) :=
      ⟨(· ∪ ·), ∅, Set.union_assoc, Set.union_comm, Set.union_self, Set.empty_union⟩
    @CovBy (Set Bool) (ZeroParadox.zpSemilatticeSup (Set Bool)).toLT ∅ {true} ∧
      @CovBy (Set Bool) (ZeroParadox.zpSemilatticeSup (Set Bool)).toLT ∅ {false} ∧
      ({true} : Set Bool) ≠ {false} ∧ ({true} : Set Bool) ∪ {false} = Set.univ := by
  letI : ZeroParadox.ZPSemilattice (Set Bool) :=
    ⟨(· ∪ ·), ∅, Set.union_assoc, Set.union_comm, Set.union_self, Set.empty_union⟩
  have key : ∀ a b : Set Bool,
      @LT.lt (Set Bool) (ZeroParadox.zpSemilatticeSup (Set Bool)).toLT a b ↔ a ⊂ b := fun _ _ =>
    and_congr Set.union_eq_right (not_congr Set.union_eq_right)
  have cov : ∀ b : Bool, @CovBy (Set Bool) (ZeroParadox.zpSemilatticeSup (Set Bool)).toLT ∅ {b} :=
    fun b => ⟨(key _ _).2 (Set.empty_covBy_singleton b).1,
      fun _ h1 h2 => (Set.empty_covBy_singleton b).2 ((key _ _).1 h1) ((key _ _).1 h2)⟩
  exact ⟨cov true, cov false, fun h => absurd (h ▸ Set.mem_singleton true) (by simp),
    by ext b; cases b <;> simp⟩
-- `Statement:` in ZP-A's induced order any two states, so any two covers of `bot`, have `join a b` as
-- least upper bound: the join is total.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (a b : L) :
    letI := ZeroParadox.zpSemilatticeSup L; IsLUB {a, b} (ZeroParadox.ZPSemilattice.join a b) := by
  letI := ZeroParadox.zpSemilatticeSup L; exact isLUB_pair
#check @Set.covBy_iff_exists_insert                   -- Statement: `s ⋖ t ↔ ∃ a ∉ s, insert a s = t`. Reading: the powerset form of Winskel's one-event characterisation of a cover (p. 336)
-- `Statement:` a two-state carrier does supply the cover: if every state is ⊥ or `a`, a step off ⊥ lands on `a`
-- and every state is `S 0` or `S 1`. `MachinePhase` is such a carrier, with `a = c₁`.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (a : L)
    (h2 : ∀ x : L, x = ZeroParadox.ZPSemilattice.bot ∨ x = a) (S : ℕ → L)
    (hcc1 : S 0 = ZeroParadox.ZPSemilattice.bot) (hocc : S 1 ≠ S 0) :
    S 1 = a ∧ ∀ x : L, x = S 0 ∨ x = S 1 := by
  have h1 : S 1 = a := (h2 (S 1)).resolve_left fun h => hocc (h.trans hcc1.symm)
  exact ⟨h1, fun x => (h2 x).imp (fun h => h.trans hcc1.symm) (fun h => h.trans h1.symm)⟩
example : ∀ x : ZeroParadox.MachinePhase, x = ZeroParadox.ZPSemilattice.bot ∨ x = ZeroParadox.c₁ := by
  intro x; cases x; exacts [Or.inl rfl, Or.inr rfl]
-- `Statement:` on `MachinePhase`, under `trivialSelfApp`, ⊥ of `MachinePhase` (c₀) is the only point
-- in the Quine-atom role, ⊥ has a first step, ZP-A's order is linear, and c₁ is the only cover of ⊥
-- in that order, proved by cases (`axb1_gives_unique_target` needs a `LinearOrder`, not built here).
-- Reading: occupancy under `trivialSelfApp` holds on every `ZPSemilattice`, so it does not give
-- branching; branching needs two covers of ⊥, as on `Set Bool` above.
open ZeroParadox ZeroParadox.ZPSemilattice in
example :
    (letI : AbstractSelfApp MachinePhase := trivialSelfApp MachinePhase
     ∀ y : MachinePhase, (Motion.ofFun (AbstractSelfApp.selfApp (L := MachinePhase))).SelfOnlyAt y ↔ y = bot) ∧
    BotHasFirstStep MachinePhase ∧ (∀ x y : MachinePhase, le x y ∨ le y x) ∧
    (letI := zpSemilatticeSup MachinePhase; ∀ a : MachinePhase, (bot : MachinePhase) ⋖ a → a = c₁) := by
  refine ⟨fun y => ?_, ⟨c₁, t_snap_derived_cover.2⟩, ?_, ?_⟩
  · exact @selfApp_quine_role_iff _ _ (trivialSelfApp MachinePhase) y
  · intro x y; cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro a ha; cases a
    · exact absurd ha.1 (@lt_irrefl _ (zpSemilatticeSup MachinePhase).toPreorder _)
    · rfl
#check @bot_covBy_iff                                 -- Statement: in any partial order with a least element ⊥ (`OrderBot`), `⊥ ⋖ a ↔ IsAtom a`; an atom's two halves are `a ≠ ⊥` and nothing strictly between, a different pair from the ordinal ε₀'s least fixed point and tower supremum
#check @covBy_iff_atom_Ici                            -- Statement: `a ⋖ b ↔ IsAtom ⟨b, _⟩ : Set.Ici a`; a cover is an atom measured from the bottom of `Set.Ici a`
-- `Statement:` the ℕ run's step 0 → 2 lands on an atom one rung up: 2 is not an atom of `Set.Ici 0`,
-- and it is an atom of `Set.Ici 1`.
example : ¬ @IsAtom (Set.Ici (0 : ℕ)) _ Set.Ici.orderBot ⟨2, Nat.zero_le 2⟩ ∧
    @IsAtom (Set.Ici (1 : ℕ)) _ Set.Ici.orderBot ⟨2, (by decide : (1 : ℕ) ≤ 2)⟩ := by
  have h02 : (0 : ℕ) ≤ 2 := Nat.zero_le 2
  have h12 : (1 : ℕ) ≤ 2 := by decide
  have c12 : (1 : ℕ) ⋖ 2 := ⟨by decide, fun c h1 h2 => by omega⟩
  exact ⟨fun h => ((covBy_iff_atom_Ici h02).2 h).2 (c := 1) (by decide) (by decide),
    (covBy_iff_atom_Ici h12).1 c12⟩
#check @ZeroParadox.zp_snap_as_motion                 -- Statement: in a `ZPSemilattice`, under `t_snap_given`'s binders, the map `x ↦ join x (S 1)` sends `S 0` to `S 1` (T-SNAP's join conjunct), its fixed points are the up-set `{x | le (S 1) x}` of `t_snap_accessible_proper_subset`, and ⊥ of `L` is not among them (`ZeroParadox/Order/SnapMotion.lean`)
#check @ZeroParadox.joinMotion_faces                  -- Statement: under `Motion.ofFun (· ⊔ a)`, ⊥ of `α` leaves iff `a ≠ ⊥`, and `a` steps to itself only
#check @ZeroParadox.joinMap_injective                 -- Statement: `a ↦ (fun x => x ⊔ a)` is one-to-one; no least element is assumed
#check @ZeroParadox.snapNucleus_ne_joinMap            -- Statement: `snapNucleus` on `Ordinal` is not the join map `x ↦ x ⊔ ε₀`: under the join map `ε₀ + 1` would be fixed, and it is not a fixed point of `α ↦ ω ^ α`

/-! ### § III. What the snap DOES — it narrows reachability, permanently -/
#check @ZeroParadox.t_snap_accessible_proper_subset   -- Statement: in any `ZPSemilattice`, for `bot ≠ ε₀` (any such element), the up-set of ε₀ is a proper subset of the up-set of `bot`. Reading: `bot` is not in the smaller set
#check @ZeroParadox.da2_bottom_characterization       -- Statement: the ⊥ role within one `ZPSemilattice`: `(∀ x, join S x = x) ↔ S = bot`
#check @ZeroParadox.da3_accessibleCardinality         -- Statement: a definition, the cardinality of the up-set `{x // le p x}` of `p`. Reading: reachable cardinality is position-relative
-- `Statement:` CONTROL, on ℕ (join `max`) the up-set of 1 is a proper subset of the up-set of ⊥ = 0 and
-- has the same cardinality: a proper subset need not be smaller as a cardinal. The finite case, where it
-- is: the `example` after `t_snap_accessible_proper_subset` in `ZeroParadox/Order/Snap.lean`.
open ZeroParadox ZeroParadox.ZPSemilattice in
example : da3_accessibleCardinality (1 : ℕ) = da3_accessibleCardinality (bot : ℕ) ∧
    {x : ℕ | le 1 x} ⊂ {x : ℕ | le bot x} := by
  have hle : ∀ p x : ℕ, le p x ↔ p ≤ x := fun p x => by
    show max p x = x ↔ p ≤ x
    exact max_eq_right_iff
  refine ⟨?_, t_snap_accessible_proper_subset (by decide)⟩
  unfold da3_accessibleCardinality
  refine Cardinal.mk_congr
    { toFun := fun x => ⟨x.1 - 1, (hle _ _).2 (Nat.zero_le _)⟩
      invFun := fun x => ⟨x.1 + 1, (hle _ _).2 (by omega)⟩
      left_inv := fun x => Subtype.ext (by have := (hle _ _).1 x.2; simp only; omega)
      right_inv := fun x => Subtype.ext (by simp only; omega) }
#check @ZeroParadox.NoPositionReplicates              -- Statement: a PREDICATE, no up-set above a point other than ⊥ of `α` admits an order embedding of `α`; implied by `AccessShrinks` (`noPositionReplicates_of_accessShrinks`), holds on finite carriers, fails on ℕ and `Ordinal` (`not_noPositionReplicates_nat`, `not_noPositionReplicates_ordinal`), and does not imply `AccessShrinks` (`mOmegaStem_noPositionReplicates`). Reading: a reading of DA-3-C1, for explicit hypotheses only (`ZeroParadox/Order/PerspectiveReplication.lean`)
-- `Statement:` `Nonempty (ZPSemilattice (Set ℝ))`, and the covers of ∅ in `Set ℝ`'s inclusion order
-- (the singletons) are not countable. The first conjunct holds for every nonempty type (the
-- well-ordering `example` in `ZeroParadox/Order/Lattice.lean`); the instance in the proof term is `∪`
-- with ⊥ = ∅, whose induced order is inclusion, but the type does not carry it.
example : Nonempty (ZeroParadox.ZPSemilattice (Set ℝ)) ∧
    ¬ ({a : Set ℝ | (∅ : Set ℝ) ⋖ a}).Countable := by
  refine ⟨⟨⟨(· ∪ ·), ∅, Set.union_assoc, Set.union_comm, Set.union_self, Set.empty_union⟩⟩,
    fun h => ?_⟩
  have hinj : Function.Injective (fun r : ℝ => ({r} : Set ℝ)) :=
    fun _ _ e => Set.singleton_eq_singleton_iff.1 e
  have hsub : Set.range (fun r : ℝ => ({r} : Set ℝ)) ⊆ {a : Set ℝ | (∅ : Set ℝ) ⋖ a} := by
    rintro _ ⟨r, rfl⟩; exact Set.empty_covBy_singleton r
  have hc : (Set.range (fun r : ℝ => ({r} : Set ℝ))).Countable := h.mono hsub
  have : (Set.univ : Set ℝ).Countable := by
    have := hc.preimage_of_injOn (f := fun r : ℝ => ({r} : Set ℝ)) (fun _ _ _ _ e => hinj e)
    simpa using this
  exact Cardinal.not_countable_real this

/-! ### § IV. The return: whatever fills the ⊥ role is that ⊥, and the 2-adic realization is a loop at the same 0 of ℤ_[2] (the "new bottom" reading, C-DA2, is retired: `CLAIMS.md`) -/
#check @ZeroParadox.c_da2_novelty                     -- Statement: contrapositive of the role fact, in one `ZPSemilattice`: a state `≠ bot` cannot satisfy the join-identity. It says nothing about a second semilattice; the "distinct successor instantiation" reading is retired (`CLAIMS.md`, C-DA2)
#check @ZeroParadox.snap_arc_z2_loop                  -- Statement: the `cnfToZp2` image of tower stage 0 is ℤ_[2]'s 0, every stage `n ≥ 1` has a nonzero image, and the images tend to that same 0
#check @ZeroParadox.arc_q2Val                         -- Statement: read by `q2Val`, those images are ⊤ of `ℕ∞` at stage 0, `n` at every stage `n ≥ 1`, and tend to ⊤, which is `q2Val` of ℤ_[2]'s 0 (`q2Val_bot`; `ZeroParadox/Valuation/PolePassage.lean`)
#check @ZeroParadox.no_path_zero_infty                -- Statement: no continuous path in `Sphere` (`OnePoint ℚ_[2]`) runs from 0 of `ℚ_[2]` to ∞ of `Sphere`. Reading: the loop returns to 0 of `ℚ_[2]` without passing ∞ of `Sphere` (`arc_never_meets_infty`); its `rInv` image is the loop at ∞ (`rInv_arcS`)
#check @ZeroParadox.padic_tendsto_zero_of_valuation_strict -- Statement: for any prime p, a sequence in `ℚ_[p]` whose valuation climbs at every step tends to 0 of `ℚ_[p]`; no other hypothesis
#check @ZeroParadox.t_iz_geometric_bound_of_ne_zero   -- Statement: for any prime p, in `ℚ_[p]`, that climb and `S 0 ≠ 0` give `‖S n‖ ≤ ‖S 0‖ * (p⁻¹) ^ n` for every `n`
#check @ZeroParadox.t_iz_complete_of_depthChain       -- Statement: for `IsDepthChain S depths` and `IsStrictStateSequence depths`, S tends to 0 of `ℚ_[2]`; terminal = bot of `L'` comes from the hypothesis `h_role` alone. Of the terms of S only `S 0` can be 0
#check @ZeroParadox.t_iz_h_bound_of_tracksDepth       -- Statement: for the weaker `TracksDepth S depths` and `IsStrictStateSequence depths`, `‖S n‖ ≤ (2⁻¹) ^ n` for every `n`
#check @ZeroParadox.t_iz_limit_is_new_null            -- Statement: role half only, in any `ZPSemilattice`: (∀ x, join terminal x = x) → terminal = bot of that semilattice. Novelty is NOT in this statement; do not cite it as the novelty witness

/-! ### § V. WHERE the snap is RULED OUT — and what only removes the obstruction

Reading: CARRIER. These lines BOUND the snap; none supplies it. ZP-F rules it out in every ordered
field; ZP-B removes the topological obstruction in ℚ_p without replacing it. The first step is AX-B1,
a precondition (chart choice). Its conditional form is a property a carrier has or lacks: `Bool` and `ℕ` have
it, `ℝ` lacks it (the examples beside `HasFirstStep`, `ZeroParadox/Reals/OrderedField.lean`); the
precondition is that the framework's carrier has it. AX-B1 holds at every state with anything above it:
each has a first distinct state above it, with nothing strictly between. A state with nothing above it
owes no step. -/
#check @ZeroParadox.axb1_gives_unique_target          -- Statement: on a LINEAR order, AX-B1 at `bot` gives exactly one cover; the `Set Bool` control beside it in `ZeroParadox/Reals/OrderedField.lean` has two
#check @ZeroParadox.HasFirstStep                      -- Statement: an ORDER predicate — `∃ a, bot ⋖ a`, Mathlib's covering relation. ⚠ `LT ℚ_[2]` does not synthesize (probed at p = 2, the `#check_failure` in `ZeroParadox/BottomCannotBe.lean` § ROLE), so this is not statable of ℚ₂ until an order is supplied (the norm preorder of `ZeroParadox/BottomCannotBe.lean` § ROLE); the p-adic line below fences NORM values, a different predicate
#check @ZeroParadox.f_snap_blocked                    -- Statement: over `Field + LinearOrder + IsStrictOrderedRing`, every positive ε₀ admits a smaller positive δ; the binder ε₀ is any positive element of `F`, a candidate first step above `F`'s 0, not the ordinal
#check @ZeroParadox.f_snap_impossible                 -- Statement: hence no such field has a least positive element. No Archimedean hypothesis appears in the binders
#check @ZeroParadox.axb1_fails_in_ordered_field       -- Statement: `¬ HasFirstStep (0 : F)`. Reading: AX-B1 is what supplies the step; an ordered field lacks it, and that the framework's carrier has it is the precondition
#check @ZeroParadox.axb1_fails_everywhere_iff_dense   -- Statement: the obstruction CHARACTERIZED, over a bare `Preorder` with no field and no topology — `DenselyOrdered α ↔ ∀ bot, ¬ HasFirstStep bot`. `axb1_fails_in_ordered_field` directly above is an instance of its right-hand side; `f_snap_impossible` is the same fact in the halving vocabulary, not an instance of this statement. Reading: CARRIER — density is what obstructs a first step — connectedness is a topological fence (on ℝ, Mathlib's `PreconnectedSpace ℝ` instance, used by the ℝ `example` in `ZeroParadox/Reals/ConnectedNoFirstStep.lean`; `real_no_snap`, not totally disconnected, is weaker); on a linear order with its order topology it implies this one (`no_firstStep_of_preconnected`), and not conversely
#check @ZeroParadox.no_firstStep_of_preconnected      -- Statement: on a linear order with its order topology, preconnected gives `¬ HasFirstStep bot` at every `bot`; Mathlib's `denselyOrdered_of_preconnectedSpace` in `HasFirstStep` form, at `[propext, Quot.sound]`. Reading: on one linearly ordered carrier the topological fence implies the order fence, not conversely (the ℚ control in `ZeroParadox/Reals/ConnectedNoFirstStep.lean`)
#check @ZeroParadox.preconnected_iff_no_firstStep     -- Statement: on a conditionally complete linear order with its order topology, `PreconnectedSpace α ↔ ∀ bot, ¬ HasFirstStep bot`; the completeness binder carries the backward direction (ℚ is dense and not preconnected)
#check @ZeroParadox.cover_at_zero_iff_not_dense      -- Statement: at one point, in a linearly ordered additive commutative group: `HasFirstStep 0` iff the order is not dense; no Archimedean hypothesis (`ZeroParadox/Valuation/PolePassage.lean` § VI)
#check @ZeroParadox.cover_at_zero_iff_int             -- Statement: with `[Archimedean G]` added, `HasFirstStep 0` iff `G ≃+o ℤ`
#check @ZeroParadox.hasFirstStep_zero_iff_exists_covBy_zero -- Statement: in a partially ordered additive commutative group, `HasFirstStep 0` iff some `c ⋖ 0`; negation carries `0 ⋖ b` to `-b ⋖ 0` (`neg_covBy_neg_iff`, `ZeroParadox/State/QubitSign.lean` § IV)
#check @ZeroParadox.int_neg_one_covBy_zero            -- Statement: in ℤ, `-1 ⋖ 0` and `0 ⋖ 1`, and `OrderIso.neg ℤ` sends `0` to `0` and `1` to `-1`
#check @ZeroParadox.zp_orderIso_dual_fixes_bot_iff    -- Statement: CONTROL: on a `ZPSemilattice L` in the order `zpSemilatticeSup L` builds, an order isomorphism `L ≃o Lᵒᵈ` fixes ⊥ of `L` iff `Subsingleton L`. Reading: CARRIER — the snap's carrier with two or more points has no negation fixing its ⊥; ℤ, where `OrderIso.neg` fixes `0`, has no least element
-- Statement: in a linearly ordered Archimedean additive commutative group `G`, `Nonempty (G ≃+o ℤ)` gives some `c ⋖ 0`.
example {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Archimedean G]
    (h : Nonempty (G ≃+o ℤ)) : ∃ c : G, c ⋖ 0 :=
  ZeroParadox.hasFirstStep_zero_iff_exists_covBy_zero.1 (ZeroParadox.cover_at_zero_iff_int.2 h)
#check @ZeroParadox.hahnArc_loop                      -- Statement: CONTROL, on `HahnSeries ℚ ℚ`, value group ℚ (no first step at 0), `addVal` of `hahnArc` is ⊤ at stage 0, finite after, and eventually above every rational. Reading: CARRIER — density refuses the value group a first step and does not refuse the valuation loop ⊤ → finite → ⊤
#check @ZeroParadox.ballLine_covBy                    -- Statement: in `Set.range ballLine`, the closed balls of radius `2^(-n)` about 0 of `ℚ_[2]` under inclusion, `ballLine (n + 1) ⋖ ballLine n` (`ZeroParadox/Valuation/BallLine.lean`)
#check @ZeroParadox.end_bot_no_first_step             -- Statement: in `WithBot (WithTop ℤ)`, that line with both ends adjoined, ⊥ has no first step. Reading: CARRIER — the first step lives at the vertices, not at the ends
#check @ZeroParadox.end_top_covers_nothing            -- Statement: in `WithBot (WithTop ℤ)`, nothing is covered by ⊤
#check @ZeroParadox.radiusPath                        -- Statement: CONTROL, a path in `ℝ≥0∞` from 0 to ⊤; `ℝ≥0∞` is densely ordered, so 0 has no first step there (`axb1_fails_everywhere_iff_dense`). Reading: CARRIER — the radius order joins the ends and has no first step; read back as balls, a positive radius lands on a vertex (`closedBall_eq_ballLine`)
#check @ZeroParadox.accPt_ballRadii_iff               -- Statement: the radii `ballRadii = {2 ^ (-n) | n : ℤ}` of the vertices, in `ℝ≥0∞`, have accumulation points exactly 0 and ⊤ of `ℝ≥0∞`, and each radius is an isolated point (`ballRadii_discrete`). Reading: CARRIER — the radii are discrete away from the two ends and accumulate only at them, the ends at which `WithBot (WithTop ℤ)` has no cover (`end_bot_no_first_step`, `end_top_covers_nothing`); ℤ in ℝ, the control beside it, accumulates nowhere. No first step is supplied, and AX-B1 stays a precondition (chart choice)
#check @ZeroParadox.real_no_snap                      -- Statement: CARRIER — ℝ is NOT totally disconnected
#check @ZeroParadox.padic_snaps                       -- Statement: CARRIER — ℚ_p IS totally disconnected. Reading: this removes the obstruction and supplies no first step — norms accumulate at 0 in ANY non-trivially normed field (Mathlib `NormedField.exists_norm_lt`), ℝ included, so that half is not p-adic
#check @ZeroParadox.totallyDisconnected_not_imp_firstStep -- Statement: ℂ_[2] is totally disconnected and no value in its set of nonzero norm values has a first step; ℚ_[2]'s has `‖2‖ ⋖ 1` (`cp2_q2_separation`, `ZeroParadox/Valuation/DenseValueSet.lean`). Reading: CARRIER, one way: total disconnectedness does not supply the step, non-density of the value set does
#check @ZeroParadox.snap_dichotomy                    -- Statement: every ℚ_p is totally disconnected and ℝ is not, and for NONTRIVIAL absolute values on ℚ, real and p-adic are exclusive and exhaustive (Ostrowski). ⚠ SCOPE: completions of ℚ only
#check @ZeroParadox.spanGap_eq_zero_iff_interval      -- Statement: for `S ⊆ ℝ` closed, bounded and nonempty, span minus material (`ediam S - volume S`) is 0 iff `S = Icc (sInf S) (sSup S)`; controls `spanGap_cantorSet` (= 1) and `irr_unit_spanGap_zero_not_ordConnected` (closedness needed) (`ZeroParadox/Reals/ConnectedNoFirstStep.lean`)
#check @ZeroParadox.q2_arc_zero                       -- Statement: every continuous `γ : ℝ → ℚ_[2]` has `eVariationOn` 0 on every set; in ℂ the unit circle's arc over `[0, θ]` is `θ` (`arc_unitCirc`) and every finite chord sum falls short of it (`chordSum_lt`) (`ZeroParadox/Multihomed/TwoAdicBend.lean` § VIII)

/-! ### § VI. The up-and-over shape's climbing kind — OVER is a cover, UP is a closure; two orders on one boundary model -/
#check @ZeroParadox.UpAndOver                         -- Statement: a structure on a partial order: a closure operator `up`, a corner (a closed `y`, a cover `y ⋖ b`, `up b ≠ b`), and a cover at every non-maximal closed point
-- `Statement:` the `cover` field is `HasFirstStep`, asked at each non-maximal closed point of `up` (a landing).
example {α : Type} [PartialOrder α] (U : ZeroParadox.UpAndOver α) {y : α} (hy : U.up.IsClosed y)
    (hmax : ¬ IsMax y) : ZeroParadox.HasFirstStep y := U.cover y hy hmax
#check @ZeroParadox.UpAndOver.exists_next_landing_of_cover_at -- Statement: for a closure operator `c` and `HasFirstStep y`, some cover `b` of `y` has `c b` closed and `y < c b`. Reading: the hypothesis form of the `cover` field, which `UpAndOver.exists_next_landing` reads off the structure
#check @ZeroParadox.UpAndOver.isLeast_landing_of_gateway -- Statement: for a closure operator `c` on a partial order, `y < b` and `∀ z, y < z → b ≤ z` give `IsLeast {z | c.IsClosed z ∧ y < z} (c b)`; folklore (`ClosureOperator.closure_min`, `CovBy.Ioi_eq`)
#check @ZeroParadox.UpAndOver.over_needed_iff         -- Statement: under the same hypotheses, `c b ≠ c y ↔ c.IsClosed y`. Reading: floor below, OVER then UP; floor above, UP alone
-- `Statement:` `phase_epsilon0_isLeast_landing_above_floor` from `isLeast_landing_of_gateway` at the cover
-- `phase_floor_covBy_snap` (`CovBy.Ioi_eq`) and the value `phaseUp_snap`; UP moves the snap `↑0`.
open ZeroParadox in
example : IsLeast {x : WithBot Ordinal | phaseUpAndOver.up.IsClosed x ∧ phaseEquivWithBot Phase.floor < x}
      (epsilonZero : WithBot Ordinal) ∧
    phaseUpAndOver.up (phaseEquivWithBot snap) ≠ phaseEquivWithBot snap := by
  refine ⟨?_, fun h => phase_floor_snap_epsilon0_ne.1 (h.symm.trans phaseUp_snap)⟩
  rw [← phaseUp_snap]
  exact UpAndOver.isLeast_landing_of_gateway _ phase_floor_covBy_snap.lt fun w hw => by
    rw [← Set.mem_Ici, ← phase_floor_covBy_snap.Ioi_eq]; exact hw
#check @ZeroParadox.UpAndOver.isEmpty_of_denselyOrdered -- Statement: no densely ordered carrier carries an `UpAndOver`; the corner's cover is refused. Reading: as § V refuses ℝ a first step
example : IsEmpty (ZeroParadox.UpAndOver ℝ) := ZeroParadox.UpAndOver.isEmpty_of_denselyOrdered
#check @ZeroParadox.lift_covBy_iff                    -- Statement: in the preorder lifted along `f` into a linear order, `a ⋖ b` iff `f a < f b` and no value `f c` lies strictly between them (`ZeroParadox/Order/CoverGap.lean`)
#check @ZeroParadox.rd_unique_cover                   -- Statement: the only covering pair in `RD` (the subtype of `ℝ ×ₗ Bool` holding every `(r, false)` and the one point `(0, true)`) is `emb 0 ⋖ delta`
#check @ZeroParadox.cover_at_zero_mirror              -- Statement: in the norm order on `ℚ_[2]`, 0 of `ℚ_[2]` has no first step; in `RD`, `emb 0` has one, and it is the only cover of `RD`
#check @ZeroParadox.ordinalUpAndOver                  -- Statement: `Ordinal` carries it: `up` is `nfp (ω^·)` (`snapNucleus`), covers by `Order.succ`, the corner at ε₀ and `succ ε₀`
#check @ZeroParadox.phase_floor_covBy_snap            -- Statement: floor-below order, `WithBot Ordinal`: its ⊥ (the boundary model's floor) is covered by the snap `↑0` (OVER)
#check @ZeroParadox.phaseUp_snap                      -- Statement: floor-below order: `phaseUpAndOver.up` sends `↑0` to `↑ε₀` (UP)
#check @ZeroParadox.phase_epsilon0_isLeast_landing_above_floor -- Statement: floor-below order: `↑ε₀` is the least closed point (landing) of that `up` strictly above ⊥ of `WithBot Ordinal`
#check @ZeroParadox.phase_floor_snap_epsilon0_ne      -- Statement: in `WithBot Ordinal`, the snap `↑0` ≠ `↑ε₀`, and its ⊥ differs from both
#check @ZeroParadox.phaseEquivWithTop_floor_covers_nothing -- Statement: floor-above order, `WithTop Ordinal`: the boundary model's floor is ⊤ and covers nothing
#check @ZeroParadox.phaseTop_epsilon0_isLeast_landing_above_snap -- Statement: floor-above order: the snap `↑0` is ⊥ of `WithTop Ordinal`, and `↑ε₀` is the least `snapNucleusTop`-closed point strictly above it
-- Reading: CARRIER. The two orders are a dichotomy over one boundary model, neither of them THE order.
--   In each, `↑ε₀` is the first closed point (landing) of the closure above that order's ⊥. On all of `Ordinal`, ⊥ ⋖ ε₀ is false
--   (§ II); in `WithBot Ordinal`, ⊥ to `↑ε₀` is one OVER (a cover) followed by one UP (the closure).

/-! ### § VII. The boundary model as a coalgebra — well-founded part and recursion (`ZeroParadox/Multihomed/BoundaryBridge.lean`) -/
#check @ZeroParadox.childRel_phase_eq                 -- Statement: the child relation of `phaseCoalg` is `phaseRel`
#check @ZeroParadox.phase_wfPart                      -- Statement: the well-founded part of `phaseCoalg` is every point except the boundary model's floor `Phase.floor`
#check @ZeroParadox.phase_not_recursive               -- Statement: `phaseCoalg` is not a recursive coalgebra (`IsRecursiveCoalg`)
#check @ZeroParadox.ascent_recursive                  -- Statement: the ascent coalgebra on `Ordinal` (children of `o` are the `a < o`) is recursive

end SnapCannotBeIndex
