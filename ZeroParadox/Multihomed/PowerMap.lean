-- the power map `z ↦ z ^ n` on `OnePoint ℂ` (Mathlib's `OnePoint.map`, `∞ ↦ ∞`): its fibres have `n` points over `w ≠ 0` of ℂ, one turn-orbit, and one point over 0 of ℂ and over ∞ of `OnePoint ℂ`, exactly those two for `n ≥ 2`; the scalings that preserve it are the `n`-th roots of unity; and in `ℚ_[2]` the fibre of `z ↦ z ^ 2` over 2 is empty.
import ZeroParadox.Multihomed.TwoAdicBend
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The power map on `OnePoint ℂ`: fibres, branch points and the turns

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

Formal Overview (AI-assisted), citations and prior art: the ride-along `PowerMap.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Polynomial Function

/-- `Statement:` the power map `z ↦ z ^ n` on ℂ, extended to `OnePoint ℂ` by `∞ ↦ ∞`. -/
noncomputable def powOnePoint (n : ℕ) : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map (fun z : ℂ => z ^ n)

/-! ## § I. Fibres -/

/-- `Statement:` for `0 < n` and `w ≠ 0` of ℂ, exactly `n` points `z` of ℂ have `z ^ n = w`. -/
theorem pow_fibre_ncard_of_ne_zero {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) :
    {z : ℂ | z ^ n = w}.ncard = n := by
  classical
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hset : {z : ℂ | z ^ n = w} = ((nthRoots n w).toFinset : Set ℂ) := by
    ext z; simp [Multiset.mem_toFinset, mem_nthRoots hn]
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hw),
    hζ.card_nthRoots, ite_eq_left_of_eq_true _ _ (eq_true ⟨α, hα⟩)]

/-- `Statement:` for `0 < n`, the only point `z` of ℂ with `z ^ n = 0` is `0` of ℂ. -/
theorem pow_fibre_zero {n : ℕ} (hn : 0 < n) : {z : ℂ | z ^ n = 0} = {0} := by
  ext z; simp [pow_eq_zero_iff hn.ne']

/-- `Statement:` the fibre of `powOnePoint n` over `∞` of `OnePoint ℂ` is `{∞}`. -/
theorem powOnePoint_fibre_infty (n : ℕ) :
    powOnePoint n ⁻¹' {OnePoint.infty} = {OnePoint.infty} := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [powOnePoint]
  | coe z => simp [powOnePoint]

/-- `Statement:` the fibre of `powOnePoint n` over a point `w` of ℂ is the image in `OnePoint ℂ` of
    `{z | z ^ n = w}`. -/
theorem powOnePoint_fibre_coe (n : ℕ) (w : ℂ) :
    powOnePoint n ⁻¹' {OnePoint.some w} = OnePoint.some '' {z : ℂ | z ^ n = w} := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [powOnePoint]
  | coe z => simp [powOnePoint]

/-- `Statement:` for `2 ≤ n`, the fibre of `powOnePoint n` over `y` has exactly one point iff `y` is
    `0` of ℂ or `∞` of `OnePoint ℂ`. -/
theorem powOnePoint_fibre_ncard_one_iff {n : ℕ} (hn : 2 ≤ n) (y : OnePoint ℂ) :
    (powOnePoint n ⁻¹' {y}).ncard = 1 ↔ y = OnePoint.some 0 ∨ y = OnePoint.infty := by
  have hn0 : 0 < n := by omega
  induction y using OnePoint.rec with
  | infty => simp [powOnePoint_fibre_infty]
  | coe w =>
    rw [powOnePoint_fibre_coe, Set.ncard_image_of_injective _ OnePoint.coe_injective]
    by_cases hw : w = 0
    · subst hw; rw [pow_fibre_zero hn0]; simp
    · rw [pow_fibre_ncard_of_ne_zero hn0 hw]; simp [hw]; omega

/-- `Statement:` CONTROL `n = 1`: every fibre of `powOnePoint 1` has exactly one point. -/
theorem powOnePoint_one_fibre_ncard (y : OnePoint ℂ) : (powOnePoint 1 ⁻¹' {y}).ncard = 1 := by
  induction y using OnePoint.rec with
  | infty => simp [powOnePoint_fibre_infty]
  | coe w =>
    rw [powOnePoint_fibre_coe, Set.ncard_image_of_injective _ OnePoint.coe_injective]
    simp

/-! ## § II. A fibre is one orbit of the turn `bendTurn n` -/

/-- `Statement:` for `0 < n` and `z₀ ^ n = w`, `z ^ n = w` iff `z = bendTurn n ^ k * z₀` for some
    `k < n`. -/
theorem pow_fibre_eq_orbit_bendTurn {n : ℕ} (hn : 0 < n) {w z₀ : ℂ} (h0 : z₀ ^ n = w) (z : ℂ) :
    z ^ n = w ↔ ∃ k < n, z = bendTurn n ^ k * z₀ := by
  have hξ : IsPrimitiveRoot (bendTurn n) n := by
    rw [bendTurn_eq]; exact Complex.isPrimitiveRoot_exp n hn.ne'
  rw [← mem_nthRoots hn, hξ.nthRoots_eq h0]
  simp only [Multiset.mem_map, Multiset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

-- Statement: the same for any primitive `n`-th root of unity `ξ`, by Mathlib's
-- `IsPrimitiveRoot.nthRoots_eq`.
example {n : ℕ} (hn : 0 < n) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) {w z₀ : ℂ} (h0 : z₀ ^ n = w)
    (z : ℂ) : z ^ n = w ↔ ∃ k < n, z = ξ ^ k * z₀ := by
  rw [← mem_nthRoots hn, hξ.nthRoots_eq h0]
  simp only [Multiset.mem_map, Multiset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-! ## § III. The scalings that preserve the power map -/

/-- `Statement:` `(c z) ^ n = z ^ n` for every `z` of ℂ iff `c ^ n = 1`. -/
theorem pow_scale_symm_iff (n : ℕ) (c : ℂ) : (∀ z : ℂ, (c * z) ^ n = z ^ n) ↔ c ^ n = 1 := by
  constructor
  · intro h; simpa using h 1
  · intro h z; rw [mul_pow, h, one_mul]

/-- `Statement:` for `c ≠ 0`, `powOnePoint n ∘ lmScale c = powOnePoint n` on `OnePoint ℂ` iff
    `c ^ n = 1`. -/
theorem powOnePoint_scale_symm_iff (n : ℕ) {c : ℂ} (hc : c ≠ 0) :
    powOnePoint n ∘ lmScale c hc = powOnePoint n ↔ c ^ n = 1 := by
  rw [← pow_scale_symm_iff]
  constructor
  · intro h z
    have := congrFun h (OnePoint.some z)
    simp only [comp_apply, lm_scale_some, powOnePoint, OnePoint.map_some] at this
    exact OnePoint.coe_injective this
  · intro h
    funext x
    induction x using OnePoint.rec with
    | infty =>
      show powOnePoint n (lmScale c hc OnePoint.infty) = powOnePoint n OnePoint.infty
      rw [lm_scale_infty]
    | coe z =>
      show powOnePoint n (lmScale c hc (OnePoint.some z)) = powOnePoint n (OnePoint.some z)
      rw [lm_scale_some]
      simp only [powOnePoint, OnePoint.map_some, h z]

/-! ## § IV. One-point fibres and fixed points of a scaling -/

/-- `Statement:` for `2 ≤ n` and any `c ≠ 0`, `c ≠ 1` of ℂ (a turn or not), the fibre of
    `powOnePoint n` over `y` has one point iff `y` is a fixed point of `lmScale c`. -/
theorem powOnePoint_branch_iff_isFixedPt {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : c ≠ 0) (hc1 : c ≠ 1)
    (y : OnePoint ℂ) :
    (powOnePoint n ⁻¹' {y}).ncard = 1 ↔ IsFixedPt (lmScale c hc) y := by
  rw [powOnePoint_fibre_ncard_one_iff hn, scale_isFixedPt_iff hc hc1]

-- Statement: CONTROL: `c = 2`, no root of unity (`2 ^ 2 ≠ 1`), has the same fixed points; the
-- coincidence is not specific to the turns.
example (y : OnePoint ℂ) :
    (powOnePoint 2 ⁻¹' {y}).ncard = 1 ↔ IsFixedPt (lmScale (2 : ℂ) two_ne_zero) y :=
  powOnePoint_branch_iff_isFixedPt le_rfl two_ne_zero (by norm_num) y

-- Statement: `2` is no root of unity in ℂ: it does not have finite order.
example : ¬ IsOfFinOrder (2 : ℂ) := fun h => by
  have := h.norm_eq_one
  norm_num at this

/-- `Statement:` for `0 < n`, `powOnePoint n x` is `0` of ℂ or `∞` of `OnePoint ℂ` iff `x` is. -/
theorem powOnePoint_zero_infty_iff {n : ℕ} (hn : 0 < n) (x : OnePoint ℂ) :
    (powOnePoint n x = OnePoint.some 0 ∨ powOnePoint n x = OnePoint.infty) ↔
      (x = OnePoint.some 0 ∨ x = OnePoint.infty) := by
  induction x using OnePoint.rec with
  | infty => simp [powOnePoint]
  | coe z => simp [powOnePoint, pow_eq_zero_iff hn.ne']

/-! ## § V. The 2-adic contrast: an empty fibre -/

/-- `Statement:` no `x` of `ℚ_[2]` has `x ^ 2 = 2`. -/
theorem q2_two_not_sq : ¬ ∃ x : ℚ_[2], x ^ 2 = 2 := by
  rintro ⟨x, hx⟩
  have h1 := congrArg Padic.valuation hx
  rw [Padic.valuation_pow] at h1
  have h2 : Padic.valuation (2 : ℚ_[2]) = 1 := by
    have := Padic.valuation_p (p := 2)
    exact_mod_cast this
  rw [h2] at h1
  push_cast at h1
  omega

-- Statement: no `x` of `ℚ_[2]` has `x ^ 2 = -1`: `tb_sq_ne_neg_one`
-- (`ZeroParadox/Multihomed/TwoAdicBend.lean`).
example : ¬ ∃ x : ℚ_[2], x ^ 2 = -1 := fun ⟨x, hx⟩ => tb_sq_ne_neg_one x hx

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms powOnePoint
#print axioms pow_fibre_ncard_of_ne_zero
#print axioms pow_fibre_zero
#print axioms powOnePoint_fibre_infty
#print axioms powOnePoint_fibre_coe
#print axioms powOnePoint_fibre_ncard_one_iff
#print axioms powOnePoint_one_fibre_ncard
#print axioms pow_fibre_eq_orbit_bendTurn
#print axioms pow_scale_symm_iff
#print axioms powOnePoint_scale_symm_iff
#print axioms powOnePoint_branch_iff_isFixedPt
#print axioms powOnePoint_zero_infty_iff
#print axioms q2_two_not_sq
end PurityCheck
