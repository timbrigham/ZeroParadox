-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): every closed ball about 0 of `ℚ_[2]` is a scaled copy of the unit ball, and inversion carries those balls onto the neighbourhoods of ∞ of the 2-adic sphere. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Valuation.BallLine
import ZeroParadox.Valuation.RiemannSphere
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Tactic

/-!
# Full copies at 0 of `ℚ_[2]`, carried by inversion to ∞ of the 2-adic sphere

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I `ball_copy`: scaled copies at 0 of `ℚ_[2]`. § II `rInv_mem_Ninf_iff`: inversion carries them to
∞ of `Sphere`. § III the real chart. Prior art: `ZeroParadox/Valuation/FullCopy.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Filter Topology OnePoint Pointwise

/-! ### § I. Every ball about 0 of `ℚ_[2]` is a scaled copy of the unit ball -/

-- Statement: `‖2 ^ n‖ = 2 ^ (-n)` in `ℚ_[2]` is `givens_norm_two_zpow` (`ZeroParadox/Givens.lean`), the
-- `p = 2` case of Mathlib's `Padic.norm_p_zpow`.
example (n : ℤ) : ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-n) := by
  simpa using Padic.norm_p_zpow (p := 2) n

-- Statement: `x ↦ 2 ^ n * x` is Mathlib's `DilationEquiv.mulLeft`, and it scales every distance by
-- `2 ^ (-n)`.
example (n : ℤ) (x : ℚ_[2]) :
    DilationEquiv.mulLeft ((2 : ℚ_[2]) ^ n) (zpow_ne_zero _ two_ne_zero) x = (2 : ℚ_[2]) ^ n * x :=
  rfl
example (n : ℤ) (x y : ℚ_[2]) :
    dist ((2 : ℚ_[2]) ^ n * x) ((2 : ℚ_[2]) ^ n * y) = (2 : ℝ) ^ (-n) * dist x y := by
  have h : ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-n) := by simpa using Padic.norm_p_zpow (p := 2) n
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, h]

-- Statement: in set form, `2 ^ n • ballLine 0 = ballLine n` (Mathlib's `smul_closedBall'`).
example (n : ℤ) : (2 : ℚ_[2]) ^ n • ballLine 0 = ballLine n := by
  have h : ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-n) := by simpa using Padic.norm_p_zpow (p := 2) n
  rw [ballLine, ballLine, smul_closedBall' (zpow_ne_zero _ two_ne_zero), smul_zero, h, neg_zero,
    zpow_zero, mul_one]

/-- `Statement:` `x ↦ 2 ^ n * x` maps `ballLine 0` bijectively onto `ballLine n`. -/
theorem ball_copy (n : ℤ) :
    Set.BijOn (fun x : ℚ_[2] => (2 : ℚ_[2]) ^ n * x) (ballLine 0) (ballLine n) := by
  have h2 : (2 : ℚ_[2]) ^ n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have hn : ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-n) := by simpa using Padic.norm_p_zpow (p := 2) n
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have key : ∀ x : ℚ_[2], x ∈ ballLine 0 ↔ (2 : ℚ_[2]) ^ n * x ∈ ballLine n := by
    intro x
    simp only [ballLine, Metric.mem_closedBall, dist_zero_right, norm_mul, hn, neg_zero, zpow_zero]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  refine ⟨fun x hx => (key x).1 hx, fun x _ y _ hxy => mul_left_cancel₀ h2 hxy, fun y hy => ?_⟩
  refine ⟨((2 : ℚ_[2]) ^ n)⁻¹ * y, (key _).2 ?_, ?_⟩
  · rwa [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  · show (2 : ℚ_[2]) ^ n * (((2 : ℚ_[2]) ^ n)⁻¹ * y) = y
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]

-- Statement: the additive form inside `ℤ_[2]`: `t ↦ t * 2 ^ n` is a `ℤ_[2]`-linear isomorphism onto the
-- ideal `2 ^ n ℤ_[2]` (Mathlib's `LinearEquiv.toSpanNonzeroSingleton`).
noncomputable example (n : ℕ) : ℤ_[2] ≃ₗ[ℤ_[2]] (ℤ_[2] ∙ (2 : ℤ_[2]) ^ n) :=
  LinearEquiv.toSpanNonzeroSingleton ℤ_[2] ℤ_[2] _ (pow_ne_zero _ two_ne_zero)

-- Statement: control, the ambient norm separates the copies: `2 ^ n` lies in `ballLine n` and not in
-- `ballLine (n + 1)`.
example (n : ℤ) : (2 : ℚ_[2]) ^ n ∈ ballLine n ∧ (2 : ℚ_[2]) ^ n ∉ ballLine (n + 1) := by
  have h2 : (2 : ℚ_[2]) ^ n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have hv : ((2 : ℚ_[2]) ^ n).valuation = n := by
    rw [Padic.valuation_zpow, (by simp : (2 : ℚ_[2]).valuation = 1), mul_one]
  rw [mem_ballLine_iff_le_valuation h2, mem_ballLine_iff_le_valuation h2, hv]
  omega
-- Reading: CARRIER. "A ball about 0 cannot tell how close to 0 it sits" holds in the structural sense,
-- as a set bijection (`ball_copy`), a `ℤ_[2]`-linear isomorphism onto `2 ^ n ℤ_[2]`, and a dilation of
-- ratio `2 ^ (-n)` (the `example`s above it), and fails in the measured sense: the norm of `ℚ_[2]`
-- places each copy (the control).

/-! ### § II. Inversion carries the balls about 0 of `ℚ_[2]` onto the neighbourhoods of ∞ of `Sphere`

`Reading:` INVERSION. 0 of `ℚ_[2]` and ∞ of `Sphere` are distinct and exchanged (`rInv_swaps`); the
statements here transport neighbourhoods along that exchange and identify no two points. -/

/-- `Statement:` inversion maps the neighbourhood filter of 0 of `ℚ_[2]` in `Sphere` onto that of ∞. -/
theorem rInv_map_nhds_zero :
    Filter.map rInv (𝓝 (OnePoint.some (0 : ℚ_[2]))) = 𝓝 (∞ : Sphere) := by
  have h := rInvHomeo.map_nhds_eq (OnePoint.some (0 : ℚ_[2]))
  rw [rInv_swaps.1] at h
  exact h

/-- `Statement:` for nonzero `x`, `x ∈ ballLine n` iff `2 ^ n ≤ ‖x⁻¹‖`. -/
theorem inv_mem_ballLine_iff {x : ℚ_[2]} (hx : x ≠ 0) (n : ℤ) :
    x ∈ ballLine n ↔ (2 : ℝ) ^ n ≤ ‖x⁻¹‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [ballLine, Metric.mem_closedBall, dist_zero_right, norm_inv, zpow_neg]
  rw [le_inv_comm₀ (zpow_pos (by norm_num) _) hpos]

/-- `Statement:` level `n` at ∞ of `Sphere`: the points with `2 ^ n ≤ sNorm`, ∞ included. -/
noncomputable def Ninf (n : ℤ) : Set Sphere := {z | (2 : ENNReal) ^ n ≤ sNorm z}

/-- `Statement:` `rInv x ∈ Ninf n` iff `x ∈ ballLine n`, for every `x` of `ℚ_[2]`, 0 included. -/
theorem rInv_mem_Ninf_iff (n : ℤ) (x : ℚ_[2]) :
    rInv (OnePoint.some x) ∈ Ninf n ↔ x ∈ ballLine n := by
  have hc : (2 : ENNReal) ^ (-n) = (((2 : NNReal) ^ (-n) : NNReal) : ENNReal) := by
    rw [ENNReal.coe_zpow two_ne_zero]; rfl
  simp only [Ninf, Set.mem_ofPred_eq, sNorm_rInv]
  rw [ENNReal.le_inv_iff_le_inv, ← ENNReal.zpow_neg, hc]
  show ((‖x‖₊ : NNReal) : ENNReal) ≤ _ ↔ _
  rw [ENNReal.coe_le_coe, ballLine, Metric.mem_closedBall, dist_zero_right, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_zpow, NNReal.coe_ofNat]

/-- `Statement:` `rInv` maps the image of `ballLine n` in `Sphere` onto `Ninf n`. -/
theorem rInv_image_ballLine (n : ℤ) :
    rInv '' ((↑) '' ballLine n : Set Sphere) = Ninf n := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (rInv_mem_Ninf_iff n x).2 hx
  · intro hz
    have hz' : rInv (rInv z) = z := rInv_involutive z
    by_cases h : rInv z = ∞
    · exfalso
      have h0 : z = OnePoint.some 0 := by rw [← hz', h, rInv_infty]
      have hpos : (0 : ENNReal) < 2 ^ n := ENNReal.zpow_pos two_ne_zero ENNReal.ofNat_ne_top _
      have hz0 : (2 : ENNReal) ^ n ≤ sNorm (OnePoint.some 0) := h0 ▸ hz
      have hs : sNorm (OnePoint.some (0 : ℚ_[2])) = 0 := by simp [sNorm]
      rw [hs] at hz0
      exact hpos.ne' (nonpos_iff_eq_zero.1 hz0)
    · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h
      refine ⟨OnePoint.some x, ⟨x, (rInv_mem_Ninf_iff n x).1 ?_, rfl⟩, ?_⟩
      · rw [hx, hz']; exact hz
      · rw [hx, hz']

/-- `Statement:` every `Ninf n` is a neighbourhood of ∞ of `Sphere`. -/
theorem Ninf_mem_nhds_infty (n : ℤ) : Ninf n ∈ 𝓝 (∞ : Sphere) := by
  rw [← rInv_image_ballLine, ← rInv_map_nhds_zero]
  apply Filter.image_mem_map
  rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq]
  exact Filter.image_mem_map (Metric.closedBall_mem_nhds (0 : ℚ_[2]) (zpow_pos two_pos _))

/-! ### § III. The real chart: order copies at 0 and at ∞, measured apart by the metric -/

/-- `Statement:` for `r > 0`, `x ↦ x / r` is an order isomorphism `(0, r) ≃o (0, 1)`. -/
noncomputable def realZeroCopy {r : ℝ} (hr : 0 < r) : Set.Ioo (0 : ℝ) r ≃o Set.Ioo (0 : ℝ) 1 := by
  refine StrictMono.orderIsoOfSurjective (fun x => ⟨x.1 / r, div_pos x.2.1 hr,
    (div_lt_one hr).2 x.2.2⟩)
    (fun x y h => show x.1 / r < y.1 / r from div_lt_div_of_pos_right (show x.1 < y.1 from h) hr) ?_
  intro y
  refine ⟨⟨y.1 * r, mul_pos y.2.1 hr, by nlinarith [y.2.2]⟩, Subtype.ext ?_⟩
  show y.1 * r / r = y.1
  field_simp

/-- `Statement:` `x ↦ x - a` is an order isomorphism `(a, ∞) ≃o (0, ∞)`. -/
noncomputable def realInftyTail (a : ℝ) : Set.Ioi a ≃o Set.Ioi (0 : ℝ) := by
  refine StrictMono.orderIsoOfSurjective
    (fun x => ⟨x.1 - a, show (0 : ℝ) < x.1 - a from sub_pos.2 x.2⟩)
    (fun x y h => show x.1 - a < y.1 - a from sub_lt_sub_right (show x.1 < y.1 from h) a) ?_
  intro y
  exact ⟨⟨y.1 + a, show a < y.1 + a by linarith [show (0 : ℝ) < y.1 from y.2]⟩,
    Subtype.ext (by simp)⟩

/-- `Statement:` `x ↦ x⁻¹` is an order isomorphism from `(0, 1)` onto the order dual of `(1, ∞)`. -/
noncomputable def realInv : Set.Ioo (0 : ℝ) 1 ≃o (Set.Ioi (1 : ℝ))ᵒᵈ := by
  refine StrictMono.orderIsoOfSurjective
    (fun x => OrderDual.toDual (⟨x.1⁻¹, one_lt_inv₀ x.2.1 |>.2 x.2.2⟩ : Set.Ioi (1 : ℝ))) ?_ ?_
  · intro x y h
    show (⟨y.1⁻¹, _⟩ : Set.Ioi (1 : ℝ)) < ⟨x.1⁻¹, _⟩
    exact inv_strictAnti₀ x.2.1 h
  · intro y
    have hy : (1 : ℝ) < (OrderDual.ofDual y).1 := (OrderDual.ofDual y).2
    have hy0 : (0 : ℝ) < (OrderDual.ofDual y).1 := lt_trans one_pos hy
    refine ⟨⟨(OrderDual.ofDual y).1⁻¹, inv_pos.2 hy0, inv_lt_one_of_one_lt₀ hy⟩, ?_⟩
    apply OrderDual.ofDual.injective
    exact Subtype.ext (inv_inv _)

-- Statement: control, `(0, 1/2)` and `(0, 1)` have different diameters in `ℝ`, so no isometry joins them.
example : Metric.diam (Set.Ioo (0 : ℝ) (1 / 2)) ≠ Metric.diam (Set.Ioo (0 : ℝ) 1) := by
  rw [Real.diam_Ioo (by norm_num), Real.diam_Ioo (by norm_num)]; norm_num

-- Statement: control, at 0 of `Ordinal` the order separates: `0 ⋖ 1`, so `(0, 1)` is empty there.
example : (0 : Ordinal) ⋖ 1 := by
  simpa using Order.covBy_succ (0 : Ordinal)
-- Reading: CARRIER. In `ℝ` the order does not tell copies apart: `(0, r)` is a copy of `(0, 1)`
-- (`realZeroCopy`), `(a, ∞)` of `(0, ∞)` (`realInftyTail`), and `(0, 1)` of `(1, ∞)` with the order
-- REVERSED (`realInv`); the metric tells copies at the same end apart (the diameter control, `(0, 1/2)`
-- against `(0, 1)`). In `Ordinal` the order alone tells.

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms ball_copy
#print axioms rInv_map_nhds_zero
#print axioms inv_mem_ballLine_iff
#print axioms Ninf
#print axioms rInv_mem_Ninf_iff
#print axioms rInv_image_ballLine
#print axioms Ninf_mem_nhds_infty
#print axioms realZeroCopy
#print axioms realInftyTail
#print axioms realInv
end PurityCheck
