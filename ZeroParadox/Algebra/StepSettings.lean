-- the maps `x ↦ c * x + z` on a ring `K` with a new zero (`WithZero K`), `c` in `K`, `z` in `WithZero K` (`z = 0`, the new zero: nothing is added). Three settings of such a step, over `ℂ`: the size of `c`, its angle, and whether anything was added. Under composition, for nonzero multipliers, sizes multiply, angles add, and "something was added" is an "or", so it never cancels. For left-regular `c` the step is injective iff nothing was added. On a normed field, distances are resized by the size of `c`, whatever is added; where a point goes is not decided by the size (controls).
import ZeroParadox.Algebra.TwoZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Multiply, turn, add: three settings of one step on a ring with a new zero

## Engineer's Take

A companion to `ZeroParadox/Algebra/TwoZeros.lean`. See the Engineer's Take there.

---

## Formal Overview (AI-assisted)

For `c` a unit these maps form the semidirect product of the units of `K` with the additive monoid `WithZero K`.
Size and angle under iteration: `ZeroParadox/Multihomed/BendDie.lean`. Credits: `StepSettings.md`.
-/

set_option maxHeartbeats 400000

open ZeroParadox.TwoZeros Filter

namespace ZeroParadox.StepSettings

/-! ## § I. The step, and chaining -/

section Ring
variable {K : Type*} [Ring K]

/-- `Statement:` `x ↦ c * x + z` on `WithZero K`. -/
def step (c : K) (z x : WithZero K) : WithZero K := (c : WithZero K) * x + z

/-- `Statement:` on `K`, with `z` in `K`, the step is `x ↦ c * x + z` of `K`. -/
theorem step_base (c z x : K) : step c z x = ((c * x + z : K) : WithZero K) := by
  rw [step, ← WithZero.coe_mul]; rfl

/-- `Statement:` the new zero goes to `z`. -/
theorem step_zero (c : K) (z : WithZero K) : step c z 0 = z := by simp [step]

/-- `Statement:` if `z` is in `K`, the new zero and the old zero go to the same point. -/
theorem step_merges (c z : K) : step c (z : WithZero K) 0 = step c z (oldZero K) := by
  rw [step_zero, step_base, mul_zero, zero_add]

/-- `Statement:` composition: multipliers multiply, and the added terms combine to `c * z' + z`. -/
theorem step_comp (c c' : K) (z z' x : WithZero K) :
    step c z (step c' z' x) = step (c * c') ((c : WithZero K) * z' + z) x := by
  rw [step, step, step, mul_add, ← mul_assoc, ← WithZero.coe_mul, add_assoc]

/-- `Statement:` a composite adds nothing iff neither step adds anything. -/
theorem added_eq_zero_iff (c : K) (z z' : WithZero K) :
    (c : WithZero K) * z' + z = 0 ↔ z = 0 ∧ z' = 0 := by
  rw [ZeroParadox.TwoZeros.add_eq_zero_iff, and_comm]
  refine and_congr_right fun _ => ?_
  induction z' using WithZero.recZeroCoe with
  | zero => simp
  | coe a => rw [← WithZero.coe_mul]; simp only [WithZero.coe_ne_zero]

/-- `Statement:` the map determines `c` and `z`. -/
theorem step_ext {c c' : K} {z z' : WithZero K} (h : step c z = step c' z') : c = c' ∧ z = z' := by
  have hz : z = z' := by rw [← step_zero c z, h, step_zero]
  subst hz
  refine ⟨?_, rfl⟩
  have h1 := congrFun h ((1 : K) : WithZero K)
  induction z using WithZero.recZeroCoe with
  | zero => simpa [step] using h1
  | coe a =>
    rw [step_base, step_base, mul_one, mul_one] at h1
    exact add_right_cancel (WithZero.coe_inj.1 h1)

/-! ## § II. What adding costs -/

/-- `Statement:` for left-regular `c`, equivalent: the step is injective; it fixes the new zero; the new zero
    is in its range; nothing is added. Only the first uses the hypothesis on `c`. -/
theorem step_tfae {c : K} (hc : IsLeftRegular c) (z : WithZero K) :
    List.TFAE [Function.Injective (step c z), step c z 0 = 0, ∃ x, step c z x = 0, z = 0] := by
  tfae_have 1 → 4 := fun h => by
    induction z using WithZero.recZeroCoe with
    | zero => rfl
    | coe a => exact absurd (h (step_merges c a)).symm WithZero.coe_ne_zero
  tfae_have 4 → 1 := by
    rintro rfl x y h
    simp only [step, add_zero] at h
    induction x using WithZero.recZeroCoe with
    | zero =>
      induction y using WithZero.recZeroCoe with
      | zero => rfl
      | coe b => rw [mul_zero, ← WithZero.coe_mul] at h; exact absurd h.symm WithZero.coe_ne_zero
    | coe a =>
      induction y using WithZero.recZeroCoe with
      | zero => rw [mul_zero, ← WithZero.coe_mul] at h; exact absurd h WithZero.coe_ne_zero
      | coe b =>
        rw [← WithZero.coe_mul, ← WithZero.coe_mul] at h
        exact congrArg _ (hc (WithZero.coe_inj.1 h))
  tfae_have 2 ↔ 4 := by rw [step_zero]
  tfae_have 2 → 3 := fun h => ⟨0, h⟩
  tfae_have 3 → 4 := fun ⟨_, h⟩ => ((ZeroParadox.TwoZeros.add_eq_zero_iff _ _).1 h).2
  tfae_finish

/-- `Statement:` for `c` a unit, the step is a bijection iff nothing is added. -/
theorem step_bijective_iff (c : Kˣ) (z : WithZero K) : Function.Bijective (step (c : K) z) ↔ z = 0 := by
  constructor
  · exact fun h => ((step_tfae c.isUnit.isRegular.left z).out 1 4).1 h.1
  · rintro rfl
    have k : ∀ d e : K, d * e = 1 → ∀ x, step d 0 (step e 0 x) = x := fun d e h x => by
      rw [step_comp, h, mul_zero, add_zero, step, add_zero, WithZero.coe_one, one_mul]
    exact Function.bijective_iff_has_inverse.2 ⟨step (c⁻¹ : Kˣ) 0, k _ _ c.inv_mul, k _ _ c.mul_inv⟩

-- Statement: for left-regular `c` and `z` in `K`, the step merges the new zero with the old zero and no other pair.
example {c : K} (hc : IsLeftRegular c) (z : K) (x y : WithZero K) : step c z x = step c z y ↔
    x = y ∨ (x = 0 ∧ y = oldZero K) ∨ (x = oldZero K ∧ y = 0) := by
  have k : ∀ a : K, step c z 0 = step c z a ↔ a = 0 := fun a => by
    rw [step_zero, step_base, WithZero.coe_inj, eq_comm, add_eq_right]
    exact ⟨fun h => hc (h.trans (mul_zero c).symm), fun h => by rw [h, mul_zero]⟩
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => simp
    | coe b => rw [k]; simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => rw [eq_comm, k]; simp
    | coe b =>
      rw [step_base, step_base, WithZero.coe_inj, add_left_inj]
      refine ⟨fun h => .inl (congrArg _ (hc h)), ?_⟩
      rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
      · rw [WithZero.coe_inj.1 h]
      · exact absurd h WithZero.coe_ne_zero
      · exact absurd h WithZero.coe_ne_zero

-- Statement: CONTROL, the hypothesis on `c` is used: for nontrivial `K`, times `0` of `K` adds nothing and is
-- not injective.
example [Nontrivial K] : ¬ Function.Injective (step (0 : K) 0) := fun h => by
  have e : step (0 : K) 0 ((0 : K) : WithZero K) = step 0 0 ((1 : K) : WithZero K) := by
    rw [step, step, ← WithZero.coe_mul, ← WithZero.coe_mul, zero_mul, zero_mul]
  exact zero_ne_one (WithZero.coe_inj.1 (h e))

-- Statement: CONTROL, the new zero is used: on `K` itself every step with `c` a unit is a bijection.
example (c : Kˣ) (z : K) : Function.Bijective fun x : K => c * x + z :=
  Function.bijective_iff_has_inverse.2 ⟨fun y => ↑c⁻¹ * (y - z), fun x => by simp, fun y => by simp⟩

end Ring

/-! ## § III. The three settings over `ℂ` -/

/-- `Statement:` for nonzero multipliers, under composition the sizes multiply, the angles add, and
    "something was added" is an "or". -/
theorem settings_comp {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) (z z' : WithZero ℂ) :
    ‖c * c'‖ = ‖c‖ * ‖c'‖ ∧ ((c * c').arg : Real.Angle) = c.arg + c'.arg ∧
      ((c : WithZero ℂ) * z' + z ≠ 0 ↔ z ≠ 0 ∨ z' ≠ 0) :=
  ⟨norm_mul _ _, Complex.arg_mul_coe_angle hc hc', by rw [Ne, added_eq_zero_iff]; tauto⟩

/-- `Statement:` the settings are independent: every positive size, angle and answer to "was something
    added?" occur together. -/
theorem settings_independent {r : ℝ} (hr : 0 < r) (θ : Real.Angle) (added : Prop) :
    ∃ (c : ℂ) (z : WithZero ℂ), ‖c‖ = r ∧ (c.arg : Real.Angle) = θ ∧ (z ≠ 0 ↔ added) := by
  classical
  induction θ using Real.Angle.induction_on with
  | _ t =>
    refine ⟨r * (Complex.cos t + Complex.sin t * Complex.I), if added then oldZero ℂ else 0, ?_, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    · simpa using Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (t : Real.Angle)
    · split_ifs with h <;> simp [h]

-- Statement: CONTROL: the settings are not the whole step: adding `0` and adding `1` agree on all three.
example : step (1 : ℂ) (oldZero ℂ) ≠ step 1 ((1 : ℂ) : WithZero ℂ) := fun h =>
  zero_ne_one (WithZero.coe_inj.1 (step_ext h).2)

/-! ## § IV. What the size decides: gaps, not places -/

/-- `Statement:` on a normed field, distances are multiplied by the size of `c`, whatever is added. -/
theorem dist_step {F : Type*} [NormedField F] (c z x y : F) :
    dist (c * x + z) (c * y + z) = ‖c‖ * dist x y := by
  rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]

-- Statement: CONTROL: with something added, the size does not decide where a point goes: size one, and the
-- orbit of `0` of `ℝ` tends to infinity;
example : ‖(1 : ℝ)‖ = 1 ∧ Tendsto (fun n : ℕ => (fun x : ℝ => 1 * x + 1)^[n] 0) atTop atTop := by
  refine ⟨norm_one, ?_⟩
  have : ∀ n : ℕ, (fun x : ℝ => 1 * x + 1)^[n] 0 = n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
  simpa [this] using tendsto_natCast_atTop_atTop (R := ℝ)
-- and size two, with `-1` fixed.
example : ‖(2 : ℝ)‖ = 2 ∧ (2 : ℝ) * (-1) + 1 = -1 := by norm_num

end ZeroParadox.StepSettings

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.StepSettings
#print axioms step
#print axioms step_base
#print axioms step_zero
#print axioms step_merges
#print axioms step_comp
#print axioms added_eq_zero_iff
#print axioms step_ext
#print axioms step_tfae
#print axioms step_bijective_iff
#print axioms settings_comp
#print axioms settings_independent
#print axioms dist_step
end PurityCheck
