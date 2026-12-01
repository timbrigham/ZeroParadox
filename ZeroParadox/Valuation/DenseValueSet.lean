-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the value set of the 2-adic complex numbers ℂ_[2] is densely ordered, so total disconnectedness does not give a first step; ℚ_[2] is the discrete control. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.CoverGap
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# A dense value set: total disconnectedness does not give a first step

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

`Statement:` CARRIER. § I ℂ_[2] and ℚ_[2] totally disconnected; § II no cover in ℂ_[2]'s norm order;
§ III its value set dense, ℚ_[2]'s not; § IV the separation. Long form: `DenseValueSet.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ### § I. Both carriers are totally disconnected -/

-- Statement: ℂ_[2] and ℚ_[2] are totally disconnected, by the same instance route (ultrametric).
example : TotallyDisconnectedSpace ℂ_[2] := inferInstance
example : TotallyDisconnectedSpace ℚ_[2] := inferInstance

/-! ### § II. ℂ_[2]'s norm order has no cover -/

/-- `Statement:` between two distinct norm values of ℂ_[2] lies a third norm value. -/
theorem cp2_norm_between {a b : ℂ_[2]} (h : ‖a‖ < ‖b‖) :
    ∃ c : ℂ_[2], ‖a‖ < ‖c‖ ∧ ‖c‖ < ‖b‖ := by
  have hb : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg _) h
  by_cases ha : a = 0
  · subst ha
    obtain ⟨c, hc0, hcb⟩ := NormedField.exists_norm_lt ℂ_[2] hb
    exact ⟨c, by rw [norm_zero]; exact hc0, hcb⟩
  · have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a * b) (by norm_num : 0 < 2)
    have hcn : ‖c‖ ^ 2 = ‖a‖ * ‖b‖ := by rw [← norm_pow, hc, norm_mul]
    have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
    refine ⟨c, ?_, ?_⟩
    · by_contra hle; push Not at hle
      have : ‖c‖ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hc0 hle 2
      nlinarith
    · by_contra hle; push Not at hle
      have : ‖b‖ ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ hb.le hle 2
      nlinarith

/-- `Statement:` in the order on ℂ_[2] lifted along the norm, no pair is a cover. -/
theorem cp2_norm_lift_no_covBy (a b : ℂ_[2]) :
    ¬ @CovBy ℂ_[2] (Preorder.lift (fun y : ℂ_[2] => ‖y‖)).toLT a b := by
  intro h
  obtain ⟨hab, hn⟩ := (lift_covBy_iff _ a b).1 h
  obtain ⟨c, h1, h2⟩ := cp2_norm_between hab
  exact hn c ⟨h1, h2⟩

/-! ### § III. The value sets -/

/-- `Statement:` the norms of the nonzero elements of ℂ_[2], with the order of ℝ. -/
abbrev Cp2ValueSet : Type := {r : ℝ // ∃ x : ℂ_[2], x ≠ 0 ∧ ‖x‖ = r}

/-- `Statement:` the norms of the nonzero elements of ℚ_[2], with the order of ℝ. -/
abbrev Q2ValueSet : Type := {r : ℝ // ∃ x : ℚ_[2], x ≠ 0 ∧ ‖x‖ = r}

/-- `Statement:` `Cp2ValueSet` is densely ordered. -/
theorem cp2ValueSet_dense : DenselyOrdered Cp2ValueSet := by
  refine ⟨fun ⟨r, a, ha, hr⟩ ⟨s, b, hb, hs⟩ hrs => ?_⟩
  subst hr hs
  have hlt : ‖a‖ < ‖b‖ := hrs
  obtain ⟨c, h1, h2⟩ := cp2_norm_between hlt
  have hc : c ≠ 0 := by
    rintro rfl; rw [norm_zero] at h1; exact absurd h1 (not_lt.2 (norm_nonneg _))
  exact ⟨⟨‖c‖, c, hc, rfl⟩, h1, h2⟩

/-- `Statement:` no element of `Cp2ValueSet` has a first step, the value 1 included (through
`axb1_fails_everywhere_iff_dense`). -/
theorem cp2ValueSet_no_firstStep (r : Cp2ValueSet) : ¬ HasFirstStep r :=
  axb1_fails_everywhere_iff_dense.1 cp2ValueSet_dense r

/-- `Statement:` in `Q2ValueSet`, the norm of 2 is covered by 1. -/
theorem q2ValueSet_half_covBy_one :
    (⟨‖(2 : ℚ_[2])‖, 2, two_ne_zero, rfl⟩ : Q2ValueSet) ⋖ ⟨1, 1, one_ne_zero, norm_one⟩ := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using (Padic.norm_p (p := 2))
  refine ⟨show ‖(2 : ℚ_[2])‖ < 1 by rw [h2]; norm_num, ?_⟩
  rintro ⟨r, x, hx, rfl⟩ h1 h2'
  have h1' : ‖(2 : ℚ_[2])‖ < ‖x‖ := h1
  have h2'' : ‖x‖ < 1 := h2'
  have := q2_norm_gap two_ne_zero h1'
  rw [h2] at this; linarith

/-- `Statement:` `Q2ValueSet` is not densely ordered. -/
theorem q2ValueSet_not_dense : ¬ DenselyOrdered Q2ValueSet := fun h =>
  axb1_fails_everywhere_iff_dense.1 h _ ⟨_, q2ValueSet_half_covBy_one⟩

-- Statement: Mathlib's name for the property ℚ_[2] has here is a discrete valuation,
-- `ValuativeRel.IsDiscrete` (a maximal value below 1); ℚ_[2] carries the instance.
example : ValuativeRel.IsDiscrete ℚ_[2] := inferInstance

/-! ### § IV. The separation -/

/-- `Statement:` ℂ_[2] and ℚ_[2] are both totally disconnected; `Cp2ValueSet` is dense and no value
has a first step; `Q2ValueSet` is not dense and some value has one. -/
theorem cp2_q2_separation :
    TotallyDisconnectedSpace ℂ_[2] ∧ TotallyDisconnectedSpace ℚ_[2] ∧
    (DenselyOrdered Cp2ValueSet ∧ ∀ r : Cp2ValueSet, ¬ HasFirstStep r) ∧
    (¬ DenselyOrdered Q2ValueSet ∧ ∃ r : Q2ValueSet, HasFirstStep r) :=
  ⟨inferInstance, inferInstance, ⟨cp2ValueSet_dense, cp2ValueSet_no_firstStep⟩,
    ⟨q2ValueSet_not_dense, ⟨_, _, q2ValueSet_half_covBy_one⟩⟩⟩

/-- `Statement:` the implication from total disconnectedness of ℂ_[2] to a first step in its value
set is false. `Reading:` CARRIER, one way: total disconnectedness does not give the step; non-density
of the value set is what does (`axb1_fails_everywhere_iff_dense`). -/
theorem totallyDisconnected_not_imp_firstStep :
    ¬ (TotallyDisconnectedSpace ℂ_[2] → ∃ r : Cp2ValueSet, HasFirstStep r) :=
  fun h => by obtain ⟨r, hr⟩ := h inferInstance; exact cp2ValueSet_no_firstStep r hr

-- Statement: CONTROL, in the norm order on ℚ_[2] there is a cover at every doubling step
-- (`q2_norm_lift_covBy_double`), unlike ℂ_[2] (`cp2_norm_lift_no_covBy`).
example : ∃ a b : ℚ_[2], @CovBy ℚ_[2] (Preorder.lift (fun y : ℚ_[2] => ‖y‖)).toLT a b :=
  ⟨2 * 1, 1, q2_norm_lift_covBy_double 1 one_ne_zero⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
-- Every footprint is `[propext, Classical.choice, Quot.sound]`: `Cp2ValueSet` and `Q2ValueSet`
-- already carry it, inherited from Mathlib's norms on `ℂ_[2]`, `ℚ_[2]` and the reals.
#print axioms cp2_norm_between
#print axioms cp2_norm_lift_no_covBy
#print axioms Cp2ValueSet
#print axioms Q2ValueSet
#print axioms cp2ValueSet_dense
#print axioms cp2ValueSet_no_firstStep
#print axioms q2ValueSet_half_covBy_one
#print axioms q2ValueSet_not_dense
#print axioms cp2_q2_separation
#print axioms totallyDisconnected_not_imp_firstStep
end PurityCheck
