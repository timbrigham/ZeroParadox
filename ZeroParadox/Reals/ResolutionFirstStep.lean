-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): reading the non-negative reals at a finite
-- dyadic resolution; the readout's carrier has a first step at 0 and the carrier does not. Curated
-- results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.Dial
import ZeroParadox.Multihomed.CategoricalBridge

/-!
# A first step in the readout: the non-negative reals rounded at resolution `2⁻ⁿ`

## Engineer's Take

what if the discreetness here is the minimal observable? I don't know how to say this.. The act of
observation plays into it

---

## Formal Overview (AI-assisted)
Dyadic ceiling and floor readouts of `NNReal` into ℕ; 0 of ℕ has a first step where 0 of `NNReal` has
none, and under `natZPSemilattice` the step-off mass is the switch. Directions, prior art and fences:
`ZeroParadox/Reals/ResolutionFirstStep.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Filter Topology MeasureTheory ProbabilityTheory

/-! ## § I — The two readouts -/

/-- `Statement:` read `x` at resolution `2⁻ⁿ`, rounding up. -/
noncomputable def obsCeil (n : ℕ) (x : NNReal) : ℕ := ⌈x * 2 ^ n⌉₊

/-- `Statement:` read `x` at resolution `2⁻ⁿ`, rounding down. -/
noncomputable def obsFloor (n : ℕ) (x : NNReal) : ℕ := ⌊x * 2 ^ n⌋₊

/-- `Statement:` 0 of `NNReal` has no first step; 0 of ℕ has one (`0 ⋖ 1`). -/
theorem carrier_vs_readout : ¬ HasFirstStep (0 : NNReal) ∧ HasFirstStep (0 : ℕ) :=
  ⟨axb1_fails_everywhere_iff_dense.mp inferInstance 0, ⟨_, Order.covBy_succ 0⟩⟩

/-- `Statement:` the ceiling readout is monotone. -/
theorem obsCeil_mono (n : ℕ) : Monotone (obsCeil n) := fun _ _ h =>
  Nat.ceil_mono (mul_le_mul_of_nonneg_right h zero_le)

/-- `Statement:` the ceiling readout is 0 exactly at 0; both directions. -/
theorem obsCeil_eq_zero_iff (n : ℕ) (x : NNReal) : obsCeil n x = 0 ↔ x = 0 := by
  unfold obsCeil
  rw [Nat.ceil_eq_zero]
  constructor
  · intro h
    have h2 : (0 : NNReal) < 2 ^ n := pow_pos (by norm_num) n
    have : x * 2 ^ n = 0 := le_antisymm h zero_le
    rcases mul_eq_zero.mp this with hx | hx
    · exact hx
    · exact absurd hx (ne_of_gt h2)
  · rintro rfl; simp

/-- `Statement:` every natural number is a ceiling reading. -/
theorem obsCeil_surjective (n : ℕ) : Function.Surjective (obsCeil n) := by
  intro k
  refine ⟨(k : NNReal) / 2 ^ n, ?_⟩
  unfold obsCeil
  have h2 : (2 : NNReal) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [div_mul_cancel₀ _ h2, Nat.ceil_natCast]

/-- `Statement:` the ceiling reading is 1 exactly on `0 < x`, `x · 2ⁿ ≤ 1`; both directions. -/
theorem obsCeil_eq_one_iff (n : ℕ) (x : NNReal) :
    obsCeil n x = 1 ↔ 0 < x ∧ x * 2 ^ n ≤ 1 := by
  unfold obsCeil
  rw [Nat.ceil_eq_iff (by norm_num)]
  have h2 : (0 : NNReal) < 2 ^ n := pow_pos (by norm_num) n
  simp only [Nat.cast_one, Nat.cast_zero, tsub_self]
  constructor
  · rintro ⟨hlt, hle⟩
    refine ⟨?_, hle⟩
    rcases eq_or_lt_of_le (zero_le : (0 : NNReal) ≤ x) with h | h
    · rw [← h, zero_mul] at hlt; exact absurd hlt (lt_irrefl 0)
    · exact h
  · rintro ⟨hx, hle⟩
    exact ⟨mul_pos hx h2, hle⟩

/-- `Statement:` the floor reading is 0 exactly on `x · 2ⁿ < 1`; both directions. -/
theorem obsFloor_eq_zero_iff (n : ℕ) (x : NNReal) : obsFloor n x = 0 ↔ x * 2 ^ n < 1 := by
  unfold obsFloor
  exact Nat.floor_eq_zero

/-! ## § II — Refinement -/

/-- `Statement:` `x ≤ obsCeil n x / 2ⁿ < x + 1 / 2ⁿ`. -/
theorem obsCeil_close (n : ℕ) (x : NNReal) :
    x ≤ (obsCeil n x : NNReal) / 2 ^ n ∧ (obsCeil n x : NNReal) / 2 ^ n < x + 1 / 2 ^ n := by
  have h2 : (0 : NNReal) < 2 ^ n := pow_pos (by norm_num) n
  unfold obsCeil
  constructor
  · rw [le_div_iff₀ h2]; exact Nat.le_ceil _
  · rw [div_lt_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ (ne_of_gt h2)]
    exact Nat.ceil_lt_add_one zero_le

/-- `Statement:` the tick `1 / 2ⁿ` tends to 0. -/
theorem tick_tendsto_zero : Tendsto (fun n : ℕ => (1 : NNReal) / 2 ^ n) atTop (𝓝 0) := by
  simp only [one_div, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ## § III — The readout's carrier on the dial -/

/-- `Statement:` under `natZPSemilattice` (join `max`, bottom 0), ZP-A's induced order on ℕ is ℕ's own. -/
theorem natZP_le_iff (x y : ℕ) :
    @LE.le ℕ (@zpSemilatticeSup ℕ natZPSemilattice).toLE x y ↔ x ≤ y := by
  show max x y = y ↔ x ≤ y
  exact max_eq_right_iff

/-- `Statement:` under `natZPSemilattice`, ⊥ of ℕ has a first step. -/
theorem nat_botHasFirstStep : @BotHasFirstStep ℕ natZPSemilattice :=
  (linearMaxZPS_botHasFirstStep_iff (0 : ℕ) Nat.zero_le).2 ⟨1, Nat.zero_lt_one, fun _ h1 h2 => by omega⟩

/-- `Statement:` under `natZPSemilattice`, the `trials p hp` mass of `stepOff` is 0 at `p = 0` and 1 at
    every `0 < p ≤ 1`. -/
theorem readout_stepOff_mass (p : NNReal) (hp : p ≤ 1) :
    trials p hp (@stepOff ℕ natZPSemilattice) = if p = 0 then 0 else 1 := by
  rw [@stepOff_of_firstStep ℕ natZPSemilattice nat_botHasFirstStep, dial_fire_jump]

/-- `Statement:` the step-off mass is 0 at every `p` on `NNReal` (join `max`) and the switch on ℕ
    (join `max`). -/
theorem carrier_readout_stepOff_mass :
    (∀ p (hp : p ≤ 1), trials p hp (@stepOff NNReal nnrealMaxZPS) = 0) ∧
    (∀ p (hp : p ≤ 1), trials p hp (@stepOff ℕ natZPSemilattice) = if p = 0 then 0 else 1) :=
  ⟨fun p hp => by
    rw [@stepOff_of_not_firstStep NNReal nnrealMaxZPS nnreal_not_botHasFirstStep]; simp,
   readout_stepOff_mass⟩

-- `Reading:` CARRIER — the first step sits in the readout's carrier ℕ, not in `NNReal`; no map from ⊥ of
-- ℕ back to `NNReal` is claimed, and each mass is a theorem about its own carrier.

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms obsCeil
#print axioms obsFloor
#print axioms carrier_vs_readout
#print axioms obsCeil_mono
#print axioms obsCeil_eq_zero_iff
#print axioms obsCeil_surjective
#print axioms obsCeil_eq_one_iff
#print axioms obsFloor_eq_zero_iff
#print axioms obsCeil_close
#print axioms tick_tendsto_zero
#print axioms natZP_le_iff
#print axioms nat_botHasFirstStep
#print axioms readout_stepOff_mass
#print axioms carrier_readout_stepOff_mass

end PurityCheck
