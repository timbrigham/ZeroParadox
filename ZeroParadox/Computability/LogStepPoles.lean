-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): one `Ordinal.log ω` step as a step function `Ordinal → Option Ordinal`; its staying configurations are 0 of `Ordinal` and the epsilon numbers, and each one's basin is its cell. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Ordinal.CnfLogFibres
import ZeroParadox.Computability.ExecutionPoles
import Mathlib.Tactic

/-!
# One `log ω` step in the execution chart

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I `logStep α := some (log ω α)` under `ZeroParadox/Computability/ExecutionPoles.lean` § I: its
staying configurations (absorbing states) are the fixed points of `log ω`, each reached exactly from
its cell. § II `logStep'`, undefined at 0: the same set, 0 halting. Long form: `LogStepPoles.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Ordinal

universe u

/-! ### § I. The total step -/

/-- `Statement:` one `Ordinal.log ω` step as a total step function. -/
noncomputable def logStep (α : Ordinal.{u}) : Option Ordinal.{u} := some (log ω α)

/-- `Statement:` under `some ∘ g`, `Reaches a b ↔ ∃ n, g^[n] a = b`. -/
theorem reaches_some_iff {σ : Type*} (g : σ → σ) (a b : σ) :
    StateTransition.Reaches (fun x => some (g x)) a b ↔ ∃ n, g^[n] a = b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨n, rfl⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      simpa [eq_comm] using hstep
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ?_
      rw [Function.iterate_succ_apply']
      show _ ∈ some _
      rfl

/-- `Statement:` under `logStep`, `α` reaches only itself iff `α = 0 ∨ ω ^ α = α`. -/
theorem logStep_stays_iff (α : Ordinal.{u}) :
    (∀ t, StateTransition.Reaches logStep α t → t = α) ↔ α = 0 ∨ ω ^ α = α := by
  rw [stays_iff_extremal, ← log_fixed_iff]
  simp [logStep, LoopsInPlace]

/-- `Statement:` under `logStep`, `α` reaches some `t ≠ α` iff `¬ (α = 0 ∨ ω ^ α = α)`. -/
theorem logStep_departs_iff (α : Ordinal.{u}) :
    (∃ t, StateTransition.Reaches logStep α t ∧ t ≠ α) ↔ ¬ (α = 0 ∨ ω ^ α = α) := by
  rw [departs_iff_steps_onward, ← log_fixed_iff]
  simp [logStep]

/-- `Statement:` `logStep` never halts: its staying face is looping in place. -/
example (α : Ordinal.{u}) : logStep α ≠ none := by simp [logStep]

/-- `Statement:` for `e = 0 ∨ ω ^ e = e` and `e ≤ α`,
`Reaches logStep α e ↔ α < nfp (ω^·) (succ e)`. -/
theorem logStep_reaches_iff {e : Ordinal.{u}} (he : e = 0 ∨ ω ^ e = e) (α : Ordinal.{u})
    (h1 : e ≤ α) :
    StateTransition.Reaches logStep α e ↔ α < nfp (fun a => ω ^ a) (Order.succ e) := by
  rw [show (logStep : Ordinal.{u} → Option Ordinal.{u}) = fun x => some (log ω x) from rfl,
    reaches_some_iff]
  exact basin_iff ((log_fixed_iff e).2 he) α h1

/-! ### § II. The partial step, undefined at 0 -/

/-- `Statement:` `log ω` as a step function returning `none` at 0. -/
noncomputable def logStep' (α : Ordinal.{u}) : Option Ordinal.{u} :=
  if α = 0 then none else some (log ω α)

/-- `Statement:` under `logStep'`, `α` reaches only itself iff `α = 0 ∨ ω ^ α = α`. -/
theorem logStep'_stays_iff (α : Ordinal.{u}) :
    (∀ t, StateTransition.Reaches logStep' α t → t = α) ↔ α = 0 ∨ ω ^ α = α := by
  rw [stays_iff_extremal]
  rcases eq_or_ne α 0 with rfl | h0
  · simp [logStep']
  · simp only [logStep', h0, ite_false, LoopsInPlace, reduceCtorEq, false_or, Option.some.injEq]
    exact log_omega0_eq_self_iff_opow_eq h0

/-- `Statement:` at 0 of `Ordinal`, `logStep'` halts and `logStep` loops in place. -/
example : logStep' (0 : Ordinal.{u}) = none ∧ logStep (0 : Ordinal.{u}) = some 0 :=
  ⟨by simp [logStep'], by simp [logStep, log_zero_right]⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms logStep
#print axioms reaches_some_iff
#print axioms logStep_stays_iff
#print axioms logStep_departs_iff
#print axioms logStep_reaches_iff
#print axioms logStep'
#print axioms logStep'_stays_iff
end PurityCheck
