-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): in the execution chart, the two poles under a step function σ → Option σ, departing (stepping onward) and staying (halted or looping in place), also at MachinePhase with the step function free; in the halting chart, the dial-zero pole of the waiting computation toComp (det w), where halting is the step off and never halting the stay. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.Snap
import ZeroParadox.Computability.Occurrence
import ZeroParadox.Information.PoleWithinEnsemble
import Mathlib.Computability.StateTransition
import Mathlib.Tactic

/-!
# Staying and departing: the execution chart, and the halting chart at dial zero

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
Execution chart (§§ I–II): staying (an absorbing state) is halting or looping in place. Halting
chart (§ III): for `toComp (det w)`, halting is the step off ⊥ of `ℕ → Bool` (`Reading:` INVERSION,
the reverse of § I). Controls (§ IV).
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open ZPSemilattice MeasureTheory NInf

/-! ### § I. Execution chart: staying and departing, under any step function -/

section General
variable {σ : Type*}

/-- `Statement:` under a step function `f`, every configuration reachable from `s` is `s` iff `f`
halts at `s` or loops in place there; both directions. Right to left, the halted case is Mathlib's
`StateTransition.eval_maximal` applied at `s ∈ eval f s`, and the looping case is `loop_is_a_trap`. -/
theorem stays_iff_extremal (f : σ → Option σ) (s : σ) :
    (∀ t, StateTransition.Reaches f s t → t = s) ↔ (f s = none ∨ LoopsInPlace f s) := by
  constructor
  · intro h
    cases hs : f s with
    | none => exact Or.inl rfl
    | some s' =>
      have e : s' = s := h s' (Relation.ReflTransGen.single (show s' ∈ f s by rw [hs]; rfl))
      exact Or.inr (by unfold LoopsInPlace; rw [hs, e])
  · rintro (h0 | hl) t ht
    · induction ht with
      | refl => rfl
      | tail _ hstep ih => subst ih; rw [h0] at hstep; cases hstep
    · exact loop_is_a_trap f hl ht

/-- `Statement:` `s` reaches a configuration other than itself iff its one step goes to a
configuration other than `s`; both directions. -/
theorem departs_iff_steps_onward (f : σ → Option σ) (s : σ) :
    (∃ t, StateTransition.Reaches f s t ∧ t ≠ s) ↔ ∃ s', f s = some s' ∧ s' ≠ s := by
  constructor
  · rintro ⟨t, ht, hne⟩
    cases hs : f s with
    | none => exact absurd ((stays_iff_extremal f s).2 (Or.inl hs) t ht) hne
    | some s' =>
      refine ⟨s', rfl, fun e => hne ((stays_iff_extremal f s).2 (Or.inr ?_) t ht)⟩
      unfold LoopsInPlace; rw [hs, e]
  · rintro ⟨s', hs', hne⟩
    exact ⟨s', Relation.ReflTransGen.single (show s' ∈ f s by rw [hs']; rfl), hne⟩

end General

/-! ### § II. Execution chart at `MachinePhase`, the step function a free argument -/

/-- `Statement:` for every step function `g` on `MachinePhase`: T-SNAP's triple holds; ⊥ of
`MachinePhase` (`c₀`) reaches a state other than `c₀` iff `g c₀ = some c₁` (both directions);
`g c₀ ≠ some c₁` iff `g` halts or loops in place at `c₀` (both directions); and if
`g c₀ ≠ some c₁`, every state reachable from `c₀` is `c₀` (one way). `Reading:` CARRIER — "the
machine runs" (DA-1's precondition, Sense B) is the proposition `g c₀ = some c₁`, an argument here
and never a class field; both settings are admissible and the theorem does not say which holds. -/
theorem machinePhase_exec_poles (g : MachinePhase → Option MachinePhase) :
    (c₀ ≠ c₁ ∧ c₁ ≠ c₀ ∧ join c₀ c₁ = c₁) ∧
    ((∃ t, StateTransition.Reaches g c₀ t ∧ t ≠ c₀) ↔ g c₀ = some c₁) ∧
    (g c₀ ≠ some c₁ ↔ (g c₀ = none ∨ LoopsInPlace g c₀)) ∧
    (g c₀ ≠ some c₁ → ∀ t, StateTransition.Reaches g c₀ t → t = c₀) := by
  have hx : ∀ x : MachinePhase, x ≠ c₀ ↔ x = c₁ := by
    intro x; cases x <;> decide
  have run : (∃ t, StateTransition.Reaches g c₀ t ∧ t ≠ c₀) ↔ g c₀ = some c₁ := by
    rw [departs_iff_steps_onward]
    constructor
    · rintro ⟨s', hs', hne⟩; rw [hs', (hx s').1 hne]
    · intro h; exact ⟨c₁, h, by decide⟩
  have stay : g c₀ ≠ some c₁ ↔ (g c₀ = none ∨ LoopsInPlace g c₀) := by
    rw [← stays_iff_extremal]
    constructor
    · intro h t ht
      cases t with
      | initial => rfl
      | running => exact absurd (run.1 ⟨c₁, ht, by decide⟩) h
    · intro h hg
      obtain ⟨t, ht, hne⟩ := run.2 hg
      exact hne (h t ht)
  exact ⟨t_snap_derived, run, stay, fun h => (stays_iff_extremal g c₀).2 (stay.1 h)⟩

/-! ### § III. The halting chart (tape and slot), not the execution chart, at dial zero -/

/-- `Statement:` for `trials 0 hp`-almost every tape `w`, `toComp (det w)` never terminates; one way.
`Reading:` INVERSION — here the waiting computation HALTING is the step off ⊥ of `ℕ → Bool` and
running forever is the stay; in DA-1's Sense B the machine RUNNING is the step's precondition. -/
theorem toComp_det_never_halts_ae_zero (hp : (0 : NNReal) ≤ 1) :
    ∀ᵐ w ∂(trials 0 hp), ¬ (toComp (det w)).Terminates := by
  filter_upwards [never_fires_ae_zero hp] with w hw
  exact fun h => hw ((toComp_det_terminates_iff w).1 h)

/-! ### § IV. Controls -/

-- Statement: CONTROL, the run pole is occupied: under `_ ↦ some c₁`, `c₀` reaches `c₁ ≠ c₀`.
example : ∃ t, StateTransition.Reaches (fun _ : MachinePhase => some c₁) c₀ t ∧ t ≠ c₀ :=
  (machinePhase_exec_poles _).2.1.2 rfl

-- Statement: CONTROL, the stay pole's halted face: under `_ ↦ none`, `c₀` reaches only itself and is
-- its own value (`eval_of_halted`).
example : (∀ t, StateTransition.Reaches (fun _ : MachinePhase => (none : Option MachinePhase)) c₀ t →
      t = c₀) ∧
    c₀ ∈ StateTransition.eval (fun _ : MachinePhase => (none : Option MachinePhase)) c₀ :=
  ⟨(machinePhase_exec_poles _).2.2.2 (by simp), eval_of_halted _ _ rfl⟩

-- Statement: CONTROL, the stay pole's looping face: under `some ∘ stuckPhase`, `c₀` reaches only
-- itself and its evaluation is empty (`eval_of_loop_is_empty`).
example : (∀ t, StateTransition.Reaches (some ∘ stuckPhase) c₀ t → t = c₀) ∧
    ∀ b, b ∉ StateTransition.eval (some ∘ stuckPhase) c₀ :=
  ⟨(machinePhase_exec_poles _).2.2.2 (by decide), eval_of_loop_is_empty _ _ rfl⟩

-- Statement: CONTROL, on `Unit` every step function stays: departing needs a second state.
example (f : Unit → Option Unit) : ¬ ∃ t, StateTransition.Reaches f () t ∧ t ≠ () :=
  fun ⟨_, _, hne⟩ => hne rfl

-- Statement: CONTROL, § I is not vacuous on an infinite carrier: on `ℕ` the successor departs
-- from `0`.
example : ∃ t, StateTransition.Reaches (fun n : ℕ => some (n + 1)) 0 t ∧ t ≠ 0 :=
  (departs_iff_steps_onward _ 0).2 ⟨1, rfl, by decide⟩

-- Statement: CONTROL, § III needs `p = 0`: at `0 < p ≤ 1` the never-halting set is not almost
-- every tape (`toComp_det_halts_ae`).
example (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ¬ ∀ᵐ w ∂(trials p hp), ¬ (toComp (det w)).Terminates := by
  intro h
  obtain ⟨w, h1, ⟨_, h2⟩⟩ := (h.and (toComp_det_halts_ae p hp hp0)).exists
  exact h1 ⟨_, h2.mem⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms stays_iff_extremal
#print axioms departs_iff_steps_onward
#print axioms machinePhase_exec_poles
#print axioms toComp_det_never_halts_ae_zero
end PurityCheck
