-- finite orders of Möbius maps over a field `K`: for `n ≥ 2` with `n ≠ 0` in `K`, a matrix has order exactly `n` as a map of `OnePoint K` iff its trace squared over its determinant is `2 + z + z⁻¹` for a primitive `n`-th root of unity `z` in the algebraic closure, and some matrix has order `n` iff `z + z⁻¹` is in `K`; the orders are `1, 2, 3, 4, 6` over `ℚ` and over `ℚ_[2]`, and every positive `n` over `ℝ` and `ℂ`; in characteristic `p` the only finite order divisible by `p` is `p`; controls.
import ZeroParadox.Multihomed.CornerCentralizer
import ZeroParadox.Multihomed.TurnOrder
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# The finite orders of Möbius maps

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

The order of a matrix as a permutation of `OnePoint K` (`OnePoint.instGLAction`): for a matrix that does not
act as the identity, read off its trace and determinant; and the set of finite orders that occur, per field.
-/

set_option maxHeartbeats 400000

open scoped OnePoint
open OnePoint

namespace ZeroParadox.MobiusOrder

open ZeroParadox.CornerCentralizer

/-! ## § I. The order of a matrix as a map -/

section Field
variable {K : Type*} [Field K] [DecidableEq K]

/-- `Statement:` the order of `M` as a map: the order of the permutation `y ↦ M • y` of `OnePoint K`, `0` when no positive power of it is the identity. -/
noncomputable abbrev mapOrder (M : GL (Fin 2) K) : ℕ :=
  orderOf (MulAction.toPerm M : Equiv.Perm (OnePoint K))

/-- `Statement:` a matrix acts as the identity iff it is diagonal with equal diagonal entries. -/
theorem acts_trivially_iff (P : GL (Fin 2) K) :
    (∀ y : OnePoint K, P • y = y) ↔ P 1 0 = 0 ∧ P 0 1 = 0 ∧ P 1 1 = P 0 0 := by
  refine ⟨entries_of_smul_eq_self, fun ⟨c, b, d⟩ y => ?_⟩
  have e : ∀ i j, P i j = P 0 0 * (1 : GL (Fin 2) K) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [c, b, d]
  rw [smul_eq_of_entries e y, one_smul]

/-- `Statement:` the `k`-th power of the map of `M` is the identity iff the matrix `M ^ k` acts as the identity. -/
theorem toPerm_pow_eq_one_iff (M : GL (Fin 2) K) (k : ℕ) :
    (MulAction.toPerm M : Equiv.Perm (OnePoint K)) ^ k = 1 ↔ ∀ y : OnePoint K, (M ^ k) • y = y := by
  have h : (MulAction.toPerm M : Equiv.Perm (OnePoint K)) ^ k = MulAction.toPerm (M ^ k) :=
    (map_pow (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)) M k).symm
  rw [h, Equiv.ext_iff]; rfl

/-- `Statement:` `M` has order `1` as a map iff it acts as the identity. -/
theorem mapOrder_eq_one_iff (M : GL (Fin 2) K) : mapOrder M = 1 ↔ ∀ y : OnePoint K, M • y = y := by
  rw [mapOrder, orderOf_eq_one_iff, Equiv.ext_iff]; rfl

/-- `Statement:` the sequence `0, 1, t, t ^ 2 - d, …` in which each term is `t` times the last less `d` times the one before. -/
def powCoef (t d : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | k + 2 => t * powCoef t d (k + 1) - d * powCoef t d k

omit [DecidableEq K] in
/-- `Statement:` `M ^ (k + 1)` is `powCoef (k + 1)` times `M`, less `det M * powCoef k` times the identity matrix, entry by entry. -/
theorem pow_entries (M : GL (Fin 2) K) (k : ℕ) (i j : Fin 2) :
    (M ^ (k + 1)) i j = powCoef M.val.trace M.val.det (k + 1) * M i j -
      M.val.det * powCoef M.val.trace M.val.det k * (1 : GL (Fin 2) K) i j := by
  induction k generalizing i j with
  | zero => simp [powCoef]
  | succ k ih =>
    have s : (M ^ (k + 1 + 1)) i j = (M ^ (k + 1)) i 0 * M 0 j + (M ^ (k + 1)) i 1 * M 1 j := by
      rw [pow_succ M (k + 1)]; simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [s, ih i 0, ih i 1, powCoef]
    generalize powCoef M.val.trace M.val.det (k + 1) = u
    generalize powCoef M.val.trace M.val.det k = v
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `Statement:` over any field, the `k`-th power of the map of `M` is the identity iff `powCoef k` is `0` or `M` acts as the identity. -/
theorem pow_trivial_iff (M : GL (Fin 2) K) (k : ℕ) :
    (MulAction.toPerm M : Equiv.Perm (OnePoint K)) ^ k = 1 ↔
      powCoef M.val.trace M.val.det k = 0 ∨ ∀ y : OnePoint K, M • y = y := by
  rw [toPerm_pow_eq_one_iff, acts_trivially_iff, acts_trivially_iff]
  cases k with
  | zero => simp [powCoef]
  | succ k =>
    have a := pow_entries M k 1 0
    have b := pow_entries M k 0 1
    have c := pow_entries M k 0 0
    have d := pow_entries M k 1 1
    simp only [Units.val_one, Matrix.one_apply_eq, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, mul_zero, sub_zero, mul_one] at a b c d
    rw [a, b, c, d]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : powCoef M.val.trace M.val.det (k + 1) = 0
      · exact Or.inl h
      · exact Or.inr ⟨(mul_eq_zero.1 h1).resolve_left h, (mul_eq_zero.1 h2).resolve_left h,
          mul_left_cancel₀ h (by linear_combination h3)⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · simp [h]
      · simp [h1, h2, h3]

/-! ## § II. The order from two eigenvalues, in an extension -/

section Extension
variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq K] in
/-- `Statement:` in an extension `L` where `l + m = t` and `l * m = d`: `(l - m) * powCoef k = l ^ k - m ^ k`. -/
theorem powCoef_of_ne {t d : K} {l m : L} (ht : l + m = algebraMap K L t) (hd : l * m = algebraMap K L d) :
    ∀ k : ℕ, (l - m) * algebraMap K L (powCoef t d k) = l ^ k - m ^ k
  | 0 => by simp [powCoef]
  | 1 => by simp [powCoef]
  | k + 2 => by
    have a := powCoef_of_ne ht hd k
    have b := powCoef_of_ne ht hd (k + 1)
    rw [powCoef, map_sub, map_mul, map_mul, ← ht, ← hd]
    linear_combination (l + m) * b - l * m * a

omit [DecidableEq K] in
/-- `Statement:` in an extension `L` where `l + l = t` and `l * l = d`: `powCoef (k + 1) = (k + 1) * l ^ k`. -/
theorem powCoef_of_eq {t d : K} {l : L} (ht : l + l = algebraMap K L t) (hd : l * l = algebraMap K L d) :
    ∀ k : ℕ, algebraMap K L (powCoef t d (k + 1)) = (k + 1) * l ^ k
  | 0 => by simp [powCoef]
  | 1 => by simp [powCoef, ← ht]; ring
  | k + 2 => by
    have a := powCoef_of_eq ht hd k
    have b := powCoef_of_eq ht hd (k + 1)
    rw [powCoef, map_sub, map_mul, map_mul, ← ht, ← hd, a, b]
    push_cast; ring

/-- `Statement:` if `M` has two different eigenvalues `l`, `m` in an extension `L` of `K`, its order as a map is the order of `l / m`. -/
theorem mapOrder_of_ne (M : GL (Fin 2) K) {l m : L} (ht : l + m = algebraMap K L M.val.trace)
    (hd : l * m = algebraMap K L M.val.det) (hne : l ≠ m) : mapOrder M = orderOf (l / m) := by
  have hD : algebraMap K L M.val.det ≠ 0 := (map_ne_zero _).2 M.det_ne_zero
  have hm : m ≠ 0 := fun h => hD (by rw [← hd, h, mul_zero])
  have hid : ¬ ∀ y : OnePoint K, M • y = y := by
    rw [acts_trivially_iff]
    rintro ⟨h1, h2, h3⟩
    rw [Matrix.trace_fin_two, h3, map_add] at ht
    rw [Matrix.det_fin_two, h1, h2, h3, mul_zero, sub_zero, map_mul] at hd
    have : (l - m) ^ 2 = 0 := by linear_combination (l + m + 2 * algebraMap K L (M 0 0)) * ht - 4 * hd
    exact hne (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  have e := powCoef_of_ne ht hd k
  rw [pow_trivial_iff, or_iff_left hid, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hm), ← sub_eq_zero (a := l ^ k), ← e,
    mul_eq_zero, or_iff_right (sub_ne_zero.2 hne), map_eq_zero]

/-- `Statement:` if `M` has a repeated eigenvalue and does not act as the identity, its order as a map is the characteristic of `K` (`0`: infinite order). -/
theorem mapOrder_of_eq (M : GL (Fin 2) K) {l : L} (ht : l + l = algebraMap K L M.val.trace)
    (hd : l * l = algebraMap K L M.val.det) (hid : ¬ ∀ y : OnePoint K, M • y = y) (p : ℕ) [CharP K p] :
    mapOrder M = p := by
  have hl : l ≠ 0 := by
    rintro rfl
    exact (map_ne_zero (algebraMap K L)).2 M.det_ne_zero (by rw [← hd, mul_zero])
  have key : ∀ k, (MulAction.toPerm M : Equiv.Perm (OnePoint K)) ^ k = 1 ↔ p ∣ k := fun k => by
    rw [pow_trivial_iff, or_iff_left hid, ← CharP.cast_eq_zero_iff K p]
    cases k with
    | zero => simp [powCoef]
    | succ k =>
      rw [← map_eq_zero (algebraMap K L), powCoef_of_eq ht hd, mul_eq_zero, or_iff_left (pow_ne_zero _ hl),
        ← map_eq_zero (algebraMap K L)]
      simp
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key p).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one _))

end Extension

omit [DecidableEq K] in
/-- `Statement:` in an algebraically closed extension of `K` the trace and determinant of `M` are the sum and product of some `l`, `m`. -/
theorem exists_eigenvalues (A : Type*) [Field A] [IsAlgClosed A] [Algebra K A] (M : GL (Fin 2) K) :
    ∃ l m : A, l + m = algebraMap K A M.val.trace ∧ l * m = algebraMap K A M.val.det := by
  generalize algebraMap K A M.val.trace = t
  generalize algebraMap K A M.val.det = d
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d).degree = 2 := by compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hl
  exact ⟨l, t - l, by ring, by linear_combination -hl⟩

/-! ## § III. Exact order by trace, over any field -/

/-- `Statement:` in any extension `L`: if `trace ^ 2 / det = 2 + z + z⁻¹` for a primitive `n`-th root of unity `z` in `L` and `2 ≤ n`, then `M` has order `n` as a map. -/
theorem mapOrder_of_primitiveRoot {L : Type*} [Field L] [Algebra K L] {n : ℕ} (hn : 2 ≤ n)
    (M : GL (Fin 2) K) {z : L} (hz : IsPrimitiveRoot z n)
    (h : algebraMap K L (M.val.trace ^ 2 / M.val.det) = 2 + z + z⁻¹) : mapOrder M = n := by
  obtain ⟨l, m, ht, hd⟩ := exists_eigenvalues (AlgebraicClosure L) M
  obtain ⟨w, hw⟩ : ∃ w, w = algebraMap L (AlgebraicClosure L) z := ⟨_, rfl⟩
  have hwp : IsPrimitiveRoot w n := hw ▸ hz.map_of_injective (algebraMap L (AlgebraicClosure L)).injective
  have hw0 : w ≠ 0 := hwp.ne_zero (by omega)
  have hw1 : w ≠ 1 := hwp.ne_one (by omega)
  have h' := congrArg (algebraMap L (AlgebraicClosure L)) h
  rw [← IsScalarTower.algebraMap_apply, map_div₀, map_pow, ← ht, ← hd, map_add, map_add, map_inv₀, ← hw,
    map_ofNat] at h'
  have hlm : l * m ≠ 0 := by rw [hd]; exact (map_ne_zero _).2 M.det_ne_zero
  have hl : l ≠ 0 := left_ne_zero_of_mul hlm
  have hm : m ≠ 0 := right_ne_zero_of_mul hlm
  have e : (l - w * m) * (w * l - m) = 0 := by
    field_simp at h'
    linear_combination h'
  have hne : l ≠ m := by
    rintro rfl
    have : l ^ 2 * (w - 1) ^ 2 = 0 := by linear_combination -e
    simp [hl, sub_eq_zero, hw1] at this
  rw [mapOrder_of_ne M ht hd hne]
  rcases mul_eq_zero.1 e with h1 | h1
  · rw [show l / m = w by rw [div_eq_iff hm]; linear_combination h1]
    exact hwp.eq_orderOf.symm
  · rw [show l / m = w⁻¹ by rw [div_eq_iff hm]; field_simp; linear_combination h1]
    exact hwp.inv.eq_orderOf.symm

/-- `Statement:` over any field, for `2 ≤ n` with `n ≠ 0` in `K`: `M` has order exactly `n` as a map iff `trace ^ 2 / det = 2 + z + z⁻¹` for some primitive `n`-th root of unity `z` in `AlgebraicClosure K`. -/
theorem mapOrder_eq_iff {n : ℕ} (hn : 2 ≤ n) (h0 : (n : K) ≠ 0) (M : GL (Fin 2) K) :
    mapOrder M = n ↔ ∃ z : AlgebraicClosure K, IsPrimitiveRoot z n ∧
      algebraMap K (AlgebraicClosure K) (M.val.trace ^ 2 / M.val.det) = 2 + z + z⁻¹ := by
  refine ⟨fun h => ?_, fun ⟨z, hz, e⟩ => mapOrder_of_primitiveRoot hn M hz e⟩
  obtain ⟨l, m, ht, hd⟩ := exists_eigenvalues (AlgebraicClosure K) M
  have hlm : l * m ≠ 0 := by rw [hd]; exact (map_ne_zero _).2 M.det_ne_zero
  have hl : l ≠ 0 := left_ne_zero_of_mul hlm
  have hm : m ≠ 0 := right_ne_zero_of_mul hlm
  have hid : ¬ ∀ y : OnePoint K, M • y = y := fun e => by
    rw [← mapOrder_eq_one_iff] at e; omega
  have hne : l ≠ m := by
    rintro rfl
    obtain ⟨p, hp⟩ := CharP.exists K
    have := mapOrder_of_eq M ht hd hid p
    exact h0 (by rw [← h, this]; exact CharP.cast_eq_zero K p)
  rw [mapOrder_of_ne M ht hd hne] at h
  refine ⟨l / m, h ▸ IsPrimitiveRoot.orderOf _, ?_⟩
  rw [map_div₀, map_pow, ← ht, ← hd]
  field_simp; ring

omit [DecidableEq K] in
/-- `Statement:` when `n ≠ 0` in `K`, `AlgebraicClosure K` has a primitive `n`-th root of unity. -/
theorem exists_root {n : ℕ} (h0 : (n : K) ≠ 0) : ∃ z : AlgebraicClosure K, IsPrimitiveRoot z n := by
  have : NeZero (n : AlgebraicClosure K) := ⟨by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]; exact (map_ne_zero _).2 h0⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ n

/-- `Statement:` when `2 + z + z⁻¹` is one `c` of `K` for every primitive `n`-th root of unity `z`, `2 ≤ n` and `n ≠ 0` in `K`: `M` has order `n` as a map iff `trace ^ 2 = c * det`. -/
theorem mapOrder_eq_iff_trace {n : ℕ} (hn : 2 ≤ n) (h0 : (n : K) ≠ 0) (c : K)
    (hc : ∀ z : AlgebraicClosure K, IsPrimitiveRoot z n → 2 + z + z⁻¹ = algebraMap K _ c) (M : GL (Fin 2) K) :
    mapOrder M = n ↔ M.val.trace ^ 2 = c * M.val.det := by
  rw [mapOrder_eq_iff hn h0, ← div_eq_iff M.det_ne_zero]
  constructor
  · rintro ⟨z, hz, e⟩
    exact (algebraMap K (AlgebraicClosure K)).injective (e.trans (hc z hz))
  · intro e
    obtain ⟨z, hz⟩ := exists_root h0
    exact ⟨z, hz, by rw [e, hc z hz]⟩

end Field

/-! ## § IV. Sums `z + z⁻¹` for small orders -/

section Sums
variable {L : Type*} [Field L]

/-- `Statement:` the `m`-th power of a primitive `2m`-th root of unity is `-1`, for `0 < m`. -/
theorem half_pow {z : L} {m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z (2 * m)) : z ^ m = -1 :=
  (hz.pow (by omega) (mul_comm 2 m)).eq_neg_one_of_two_right

/-- `Statement:` `z + z⁻¹ = -1` for a primitive cube root of unity `z` in a field. -/
theorem sum_three {z : L} (hz : IsPrimitiveRoot z 3) : z + z⁻¹ = -1 := by
  have h0 := hz.ne_zero (by norm_num)
  have h := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  field_simp; linear_combination h

/-- `Statement:` `z + z⁻¹ = 0` for a primitive fourth root of unity `z` in a field. -/
theorem sum_four {z : L} (hz : IsPrimitiveRoot z 4) : z + z⁻¹ = 0 := by
  have h0 := hz.ne_zero (by norm_num)
  have h := half_pow (m := 2) (by norm_num) hz
  field_simp; linear_combination h

/-- `Statement:` `z + z⁻¹ = 1` for a primitive sixth root of unity `z` in a field. -/
theorem sum_six {z : L} (hz : IsPrimitiveRoot z 6) : z + z⁻¹ = 1 := by
  have h0 := hz.ne_zero (by norm_num)
  have h := half_pow (m := 3) (by norm_num) hz
  have h1 : z + 1 ≠ 0 := fun e => hz.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
    (by linear_combination (z - 1) * e)
  have h2 : z ^ 2 - z + 1 = 0 := (mul_eq_zero.1 (by linear_combination h :
    (z + 1) * (z ^ 2 - z + 1) = 0)).resolve_left h1
  field_simp; linear_combination h2

/-- `Statement:` `(z + z⁻¹) ^ 2 = 2` for a primitive eighth root of unity `z` in a field. -/
theorem sum_eight {z : L} (hz : IsPrimitiveRoot z 8) : (z + z⁻¹) ^ 2 = 2 := by
  have h0 := hz.ne_zero (by norm_num)
  have h := half_pow (m := 4) (by norm_num) hz
  field_simp; linear_combination h

/-- `Statement:` `x = z + z⁻¹` satisfies `x ^ 3 - 3 x + 1 = 0` for a primitive ninth root of unity `z` in a field. -/
theorem sum_nine {z : L} (hz : IsPrimitiveRoot z 9) : (z + z⁻¹) ^ 3 - 3 * (z + z⁻¹) + 1 = 0 := by
  have h0 := hz.ne_zero (by norm_num)
  have h := sum_three (hz.pow (by norm_num) (show 9 = 3 * 3 by norm_num))
  rw [← inv_pow] at h
  have e : z * z⁻¹ = 1 := mul_inv_cancel₀ h0
  linear_combination h + 3 * (z + z⁻¹) * e

/-- `Statement:` `(z + z⁻¹) ^ 2 = 3` for a primitive twelfth root of unity `z` in a field. -/
theorem sum_twelve {z : L} (hz : IsPrimitiveRoot z 12) : (z + z⁻¹) ^ 2 = 3 := by
  have h0 := hz.ne_zero (by norm_num)
  have h := sum_six (hz.pow (by norm_num) (show 12 = 2 * 6 by norm_num))
  rw [← inv_pow] at h
  have e : z * z⁻¹ = 1 := mul_inv_cancel₀ h0
  linear_combination h + 2 * e

/-- `Statement:` a subring holding `z + z⁻¹` holds `z ^ k + (z ^ k)⁻¹` for every `k`. -/
theorem sum_pow_mem (S : Subring L) {z : L} (h0 : z ≠ 0) (h : z + z⁻¹ ∈ S) : ∀ k : ℕ, z ^ k + (z ^ k)⁻¹ ∈ S
  | 0 => by simpa using S.add_mem S.one_mem S.one_mem
  | 1 => by simpa using h
  | k + 2 => by
    have e : z ^ (k + 2) + (z ^ (k + 2))⁻¹ =
        (z + z⁻¹) * (z ^ (k + 1) + (z ^ (k + 1))⁻¹) - (z ^ k + (z ^ k)⁻¹) := by field_simp; ring
    rw [e]
    exact S.sub_mem (S.mul_mem h (sum_pow_mem S h0 h (k + 1))) (sum_pow_mem S h0 h k)

end Sums

/-! ## § V. Orders 2, 3, 4 and 6 by trace -/

section Trace
variable {K : Type*} [Field K] [DecidableEq K]

/-- `Statement:` over any field, `M` has order `2` as a map iff its trace is `0` and it does not act as the identity. -/
theorem mapOrder_two_iff (M : GL (Fin 2) K) :
    mapOrder M = 2 ↔ M.val.trace = 0 ∧ ¬ ∀ y : OnePoint K, M • y = y := by
  have h := pow_trivial_iff M 2
  simp only [powCoef, mul_one, mul_zero, sub_zero] at h
  constructor
  · intro e
    have hid : ¬ ∀ y : OnePoint K, M • y = y := fun i => by rw [← mapOrder_eq_one_iff] at i; omega
    exact ⟨(h.1 (orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq e))).resolve_right hid, hid⟩
  · rintro ⟨t, hid⟩
    exact orderOf_eq_prime (h.2 (Or.inl t)) fun e => hid ((mapOrder_eq_one_iff M).1 (orderOf_eq_one_iff.2 e))

/-- `Statement:` over any field, `M` has order `3` as a map iff its trace squared is its determinant and it does not act as the identity. -/
theorem mapOrder_three_iff (M : GL (Fin 2) K) :
    mapOrder M = 3 ↔ M.val.trace ^ 2 = M.val.det ∧ ¬ ∀ y : OnePoint K, M • y = y := by
  have h := pow_trivial_iff M 3
  simp only [powCoef, mul_one, mul_zero, sub_zero, ← sq, sub_eq_zero] at h
  constructor
  · intro e
    have hid : ¬ ∀ y : OnePoint K, M • y = y := fun i => by rw [← mapOrder_eq_one_iff] at i; omega
    exact ⟨(h.1 (orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq e))).resolve_right hid, hid⟩
  · rintro ⟨t, hid⟩
    exact orderOf_eq_prime (h.2 (Or.inl t)) fun e => hid ((mapOrder_eq_one_iff M).1 (orderOf_eq_one_iff.2 e))

/-- `Statement:` when `2 ≠ 0`, `M` has order `2` as a map iff its trace is `0`. -/
theorem mapOrder_two_iff_trace (h2 : (2 : K) ≠ 0) (M : GL (Fin 2) K) : mapOrder M = 2 ↔ M.val.trace = 0 := by
  rw [mapOrder_eq_iff_trace le_rfl (by exact_mod_cast h2) 0 (fun z hz => by
    rw [hz.eq_neg_one_of_two_right]; norm_num), zero_mul, sq_eq_zero_iff]

/-- `Statement:` when `3 ≠ 0`, `M` has order `3` as a map iff its trace squared is its determinant. -/
theorem mapOrder_three_iff_trace (h3 : (3 : K) ≠ 0) (M : GL (Fin 2) K) :
    mapOrder M = 3 ↔ M.val.trace ^ 2 = M.val.det := by
  rw [mapOrder_eq_iff_trace (by norm_num) (by exact_mod_cast h3) 1 (fun z hz => by
    rw [map_one]; linear_combination sum_three hz), one_mul]

/-- `Statement:` when `2 ≠ 0`, `M` has order `4` as a map iff its trace squared is twice its determinant. -/
theorem mapOrder_four_iff_trace (h2 : (2 : K) ≠ 0) (M : GL (Fin 2) K) :
    mapOrder M = 4 ↔ M.val.trace ^ 2 = 2 * M.val.det :=
  mapOrder_eq_iff_trace (by norm_num) (by
    rw [show ((4 : ℕ) : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) 2 (fun z hz => by
    rw [map_ofNat]; linear_combination sum_four hz) M

/-- `Statement:` when `2 ≠ 0` and `3 ≠ 0`, `M` has order `6` as a map iff its trace squared is three times its determinant. -/
theorem mapOrder_six_iff_trace (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (M : GL (Fin 2) K) :
    mapOrder M = 6 ↔ M.val.trace ^ 2 = 3 * M.val.det :=
  mapOrder_eq_iff_trace (by norm_num) (by
    rw [show ((6 : ℕ) : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3) 3 (fun z hz => by
    rw [map_ofNat]; linear_combination sum_six hz) M

/-- `Statement:` over any field, a matrix acting as a corner swap has order `2` as a map. -/
theorem mapOrder_of_actsAsSwap {M : GL (Fin 2) K} (h : ActsAsSwap M) : mapOrder M = 2 :=
  (mapOrder_two_iff M).2 ⟨(swap_trace_discr h).1, fun hid =>
    (anharmonic_sort (one_mem _) fun y => (hid y).symm).2 (Or.inl h) rfl⟩

/-- `Statement:` over any field, a matrix acting as the turn or its inverse has order `3` as a map. -/
theorem mapOrder_of_actsAsTurn {M : GL (Fin 2) K} (h : ActsAsTurn M) : mapOrder M = 3 :=
  (mapOrder_three_iff M).2 ⟨(turn_trace_discr h).1, fun hid =>
    (anharmonic_sort (one_mem _) fun y => (hid y).symm).2 (Or.inr h) rfl⟩

/-! ## § VI. Characteristic `p` -/

/-- `Statement:` the matrix `[[1, 1], [0, 1]]` in `GL (Fin 2) K`; it acts as `x ↦ x + 1` (`shift_coe`). -/
def shift : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- `Statement:` `shift` acts on `K` as `x ↦ x + 1`. -/
theorem shift_coe (x : K) : (shift : GL (Fin 2) K) • (x : OnePoint K) = ((x + 1 : K) : OnePoint K) := by
  rw [smul_some_eq_ite]; simp [shift, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- `Statement:` in characteristic `p`, `shift` has order `p` as a map; in characteristic `0`, infinite order, recorded as `0`. -/
theorem mapOrder_shift (p : ℕ) [CharP K p] : mapOrder (shift : GL (Fin 2) K) = p := by
  refine mapOrder_of_eq (L := K) (l := 1) _ ?_ ?_ ?_ p
  · simp [shift, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]
  · simp [shift, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  · rw [acts_trivially_iff]; simp [shift, Matrix.GeneralLinearGroup.mkOfDetNeZero]

omit [DecidableEq K] in
/-- `Statement:` in characteristic `p`, for `0 < n` with `p ∣ n`, `AlgebraicClosure K` has no primitive `n`-th root of unity. -/
theorem no_root_of_char (p : ℕ) [CharP K p] {n : ℕ} (hn : 0 < n) (hp : p ∣ n) (z : AlgebraicClosure K) :
    ¬ IsPrimitiveRoot z n := fun h => by
  have : NeZero n := ⟨hn.ne'⟩
  have : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  exact h.neZero'.out ((CharP.cast_eq_zero_iff (AlgebraicClosure K) p n).2 hp)

/-- `Statement:` in prime characteristic `p`, if the order of `M` as a map is finite and divisible by `p`, it is `p`. -/
theorem mapOrder_eq_char (p : ℕ) [Fact p.Prime] [CharP K p] {M : GL (Fin 2) K} (h0 : mapOrder M ≠ 0)
    (hp : p ∣ mapOrder M) : mapOrder M = p := by
  obtain ⟨l, m, ht, hd⟩ := exists_eigenvalues (AlgebraicClosure K) M
  by_cases hne : l = m
  · subst hne
    refine mapOrder_of_eq M ht hd (fun e => ?_) p
    rw [(mapOrder_eq_one_iff M).2 e] at hp
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp)
  · exfalso
    rw [mapOrder_of_ne M ht hd hne] at h0 hp
    have : NeZero (orderOf (l / m)) := ⟨h0⟩
    have : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
    exact (IsPrimitiveRoot.orderOf (l / m)).neZero'.out ((CharP.cast_eq_zero_iff (AlgebraicClosure K) p _).2 hp)

/-! ## § VII. Which orders occur -/

/-- `Statement:` the positive `n` that are the order, as a map of `OnePoint K`, of some matrix in `GL (Fin 2) K`; such an `n` "occurs" over `K`. -/
def mobiusOrders (K : Type*) [Field K] [DecidableEq K] : Set ℕ :=
  {n | 0 < n ∧ ∃ M : GL (Fin 2) K, mapOrder M = n}

/-- `Statement:` in prime characteristic `p`, `p` occurs over `K`. -/
theorem char_mem_mobiusOrders (p : ℕ) [Fact p.Prime] [CharP K p] : p ∈ mobiusOrders K :=
  ⟨(Fact.out : p.Prime).pos, shift, mapOrder_shift p⟩

/-- `Statement:` in prime characteristic `p`, no multiple of `p` other than `p` occurs over `K`. -/
theorem not_mem_of_char (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (hp : p ∣ n) (hn : n ≠ p) :
    n ∉ mobiusOrders K := by
  rintro ⟨h0, M, rfl⟩; exact hn (mapOrder_eq_char p h0.ne' hp)

/-- `Statement:` when `x + 2 ≠ 0`, the matrix `[[x + 1, -1], [1, 1]]` in `GL (Fin 2) K`. -/
def sumMat (x : K) (h : x + 2 ≠ 0) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![x + 1, -1; 1, 1]
    (by rw [Matrix.det_fin_two_of]; convert h using 1; ring)

omit [DecidableEq K] in
/-- `Statement:` the trace and the determinant of `sumMat x` are both `x + 2`. -/
theorem sumMat_trace_det (x : K) (h : x + 2 ≠ 0) :
    (sumMat x h).val.trace = x + 2 ∧ (sumMat x h).val.det = x + 2 := by
  constructor
  · simp [sumMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]; ring
  · simp [sumMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]; ring

section Extension
variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq K] in
/-- `Statement:` if `x` in `K` is `z + z⁻¹` for a primitive `n`-th root of unity `z` in an extension, `3 ≤ n`, then `x + 2 ≠ 0`. -/
theorem sum_add_two_ne_zero {n : ℕ} (hn : 3 ≤ n) {z : L} (hz : IsPrimitiveRoot z n) {x : K}
    (hx : algebraMap K L x = z + z⁻¹) : x + 2 ≠ 0 := by
  intro e
  have h0 : z ≠ 0 := hz.ne_zero (by omega)
  have e' := congrArg (algebraMap K L) e
  rw [map_add, hx, map_ofNat, map_zero] at e'
  field_simp at e'
  have h1 : (z + 1) ^ 2 = 0 := by linear_combination e'
  have h2 : z + 1 = 0 := by simpa using h1
  exact hz.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by omega) (by linear_combination (z - 1) * h2)

/-- `Statement:` if `x` in `K` is `z + z⁻¹` for a primitive `n`-th root of unity `z` in an extension, `3 ≤ n`, then `[[x + 1, -1], [1, 1]]` has order `n` as a map. -/
theorem mapOrder_sumMat {n : ℕ} (hn : 3 ≤ n) {z : L} (hz : IsPrimitiveRoot z n) {x : K}
    (hx : algebraMap K L x = z + z⁻¹) : mapOrder (sumMat x (sum_add_two_ne_zero hn hz hx)) = n := by
  have h := sum_add_two_ne_zero hn hz hx
  refine mapOrder_of_primitiveRoot (by omega) _ hz ?_
  rw [(sumMat_trace_det x h).1, (sumMat_trace_det x h).2, sq, mul_div_cancel_right₀ _ h, map_add, hx, map_ofNat]
  ring

end Extension

/-- `Statement:` `1` occurs over every field. -/
theorem one_mem_mobiusOrders : 1 ∈ mobiusOrders K :=
  ⟨one_pos, 1, (mapOrder_eq_one_iff 1).2 fun y => one_smul _ y⟩

/-- `Statement:` `2` occurs over every field. -/
theorem two_mem_mobiusOrders : 2 ∈ mobiusOrders K :=
  ⟨two_pos, mob0i, mapOrder_of_actsAsSwap (Or.inr (Or.inl mob0i_smul))⟩

/-- `Statement:` `3` occurs over every field. -/
theorem three_mem_mobiusOrders : 3 ∈ mobiusOrders K :=
  ⟨three_pos, mobTurn, mapOrder_of_actsAsTurn (Or.inl fun _ => rfl)⟩

/-- `Statement:` for `0 < n`, if some `x` in `K` is `z + z⁻¹` for a primitive `n`-th root of unity `z` in an extension, then `n` occurs over `K`. -/
theorem mem_mobiusOrders_of_sum {L : Type*} [Field L] [Algebra K L] {n : ℕ} (hn : 0 < n) {z : L}
    (hz : IsPrimitiveRoot z n) {x : K} (hx : algebraMap K L x = z + z⁻¹) : n ∈ mobiusOrders K := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h
  · exact one_mem_mobiusOrders
  · exact two_mem_mobiusOrders
  · exact ⟨hn, _, mapOrder_sumMat h hz hx⟩

/-- `Statement:` over any field, when `n ≠ 0` in `K`: `n` occurs iff `z + z⁻¹` is in `K` for some primitive `n`-th root of unity `z` in `AlgebraicClosure K`. -/
theorem mem_mobiusOrders_iff {n : ℕ} (h0 : (n : K) ≠ 0) : n ∈ mobiusOrders K ↔
    ∃ z : AlgebraicClosure K, IsPrimitiveRoot z n ∧ ∃ x : K, algebraMap K _ x = z + z⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => h0 (by rw [e, Nat.cast_zero])
  refine ⟨fun ⟨_, M, hM⟩ => ?_, fun ⟨z, hz, x, hx⟩ => mem_mobiusOrders_of_sum hn hz hx⟩
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
  · exact ⟨1, IsPrimitiveRoot.one, 2, by rw [map_ofNat]; norm_num⟩
  · obtain ⟨z, hz, e⟩ := (mapOrder_eq_iff h h0 M).1 hM
    exact ⟨z, hz, M.val.trace ^ 2 / M.val.det - 2, by rw [map_sub, e, map_ofNat]; ring⟩

omit [DecidableEq K] in
/-- `Statement:` for two primitive `n`-th roots of unity `z`, `w` in an extension, `0 < n`: if `z + z⁻¹` is in `K`, so is `w + w⁻¹`. -/
theorem sum_mem_of_sum_mem {L : Type*} [Field L] [Algebra K L] {n : ℕ} (hn : 0 < n) {z w : L}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) (h : ∃ x : K, algebraMap K L x = z + z⁻¹) :
    ∃ x : K, algebraMap K L x = w + w⁻¹ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hw.pow_eq_one
  exact sum_pow_mem (algebraMap K L).range (hz.ne_zero hn.ne') h k

/-- `Statement:` over any field, when `n ≠ 0` in `K`: `n` occurs iff `z + z⁻¹` is in `K` for every primitive `n`-th root of unity `z` in `AlgebraicClosure K`. -/
theorem mem_mobiusOrders_iff_forall {n : ℕ} (h0 : (n : K) ≠ 0) : n ∈ mobiusOrders K ↔
    ∀ z : AlgebraicClosure K, IsPrimitiveRoot z n → ∃ x : K, algebraMap K _ x = z + z⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => h0 (by rw [e, Nat.cast_zero])
  rw [mem_mobiusOrders_iff h0]
  constructor
  · rintro ⟨z, hz, hx⟩ w hw; exact sum_mem_of_sum_mem hn hz hw hx
  · intro h; obtain ⟨z, hz⟩ := exists_root h0; exact ⟨z, hz, h z hz⟩

/-- `Statement:` every divisor of an order that occurs over `K` occurs over `K`. -/
theorem mem_mobiusOrders_of_dvd {d n : ℕ} (hn : n ∈ mobiusOrders K) (hd : d ∣ n) : d ∈ mobiusOrders K := by
  obtain ⟨h0, M, hM⟩ := hn
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at h0
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h0), M ^ k, ?_⟩
  have e : (MulAction.toPerm (M ^ k) : Equiv.Perm (OnePoint K)) = MulAction.toPerm M ^ k :=
    map_pow (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)) M k
  have hM' : orderOf (MulAction.toPerm M : Equiv.Perm (OnePoint K)) = d * k := hM
  rw [mapOrder, e, orderOf_pow_of_dvd hk (by rw [hM']; exact Dvd.intro_left _ rfl), hM',
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk)]

/-- `Statement:` a field homomorphism applied to the entries of `M` keeps its order as a map. -/
theorem mapOrder_map {L : Type*} [Field L] [DecidableEq L] (f : K →+* L) (M : GL (Fin 2) K) :
    mapOrder (Matrix.GeneralLinearGroup.map f M) = mapOrder M := by
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  rw [toPerm_pow_eq_one_iff, toPerm_pow_eq_one_iff, acts_trivially_iff, acts_trivially_iff, ← map_pow]
  simp only [Matrix.GeneralLinearGroup.map_apply, map_eq_zero, f.injective.eq_iff]

/-- `Statement:` an order that occurs over `K` occurs over every field `K` maps to. -/
theorem mobiusOrders_mono {L : Type*} [Field L] [DecidableEq L] (f : K →+* L) :
    mobiusOrders K ⊆ mobiusOrders L :=
  fun _ ⟨hn, M, hM⟩ => ⟨hn, _, (mapOrder_map f M).trans hM⟩

/-- `Statement:` the order of every element of `K` of finite order occurs over `K`. -/
theorem torsionOrders_subset : torsionOrders K ⊆ mobiusOrders K := by
  rintro n ⟨u, hu, rfl⟩
  exact mem_mobiusOrders_of_sum (L := K) hu.orderOf_pos (IsPrimitiveRoot.orderOf u) rfl

/-- `Statement:` when `2 ≠ 0`, `8` occurs over `K` iff `2` is a square in `K`. -/
theorem eight_mem_iff (h2 : (2 : K) ≠ 0) : 8 ∈ mobiusOrders K ↔ ∃ x : K, x ^ 2 = 2 := by
  have h8 : ((8 : ℕ) : K) ≠ 0 := by
    rw [show ((8 : ℕ) : K) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
  rw [mem_mobiusOrders_iff h8]
  constructor
  · rintro ⟨z, hz, x, hx⟩
    exact ⟨x, (algebraMap K (AlgebraicClosure K)).injective (by rw [map_pow, hx, sum_eight hz, map_ofNat])⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := exists_root h8
    have e : algebraMap K (AlgebraicClosure K) x ^ 2 = (z + z⁻¹) ^ 2 := by
      rw [← map_pow, hx, sum_eight hz, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · exact ⟨z, hz, x, e⟩
    · exact ⟨z, hz, -x, by rw [map_neg, e, neg_neg]⟩

/-- `Statement:` when `2 ≠ 0` and `3 ≠ 0`, `12` occurs over `K` iff `3` is a square in `K`. -/
theorem twelve_mem_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : 12 ∈ mobiusOrders K ↔ ∃ x : K, x ^ 2 = 3 := by
  have h12 : ((12 : ℕ) : K) ≠ 0 := by
    rw [show ((12 : ℕ) : K) = 2 ^ 2 * 3 by norm_num]; exact mul_ne_zero (pow_ne_zero _ h2) h3
  rw [mem_mobiusOrders_iff h12]
  constructor
  · rintro ⟨z, hz, x, hx⟩
    exact ⟨x, (algebraMap K (AlgebraicClosure K)).injective (by rw [map_pow, hx, sum_twelve hz, map_ofNat])⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := exists_root h12
    have e : algebraMap K (AlgebraicClosure K) x ^ 2 = (z + z⁻¹) ^ 2 := by
      rw [← map_pow, hx, sum_twelve hz, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · exact ⟨z, hz, x, e⟩
    · exact ⟨z, hz, -x, by rw [map_neg, e, neg_neg]⟩

/-- `Statement:` when `2 ≠ 0`, `4` occurs over `K`, and `6` does when also `3 ≠ 0`. -/
theorem four_six_mem (h2 : (2 : K) ≠ 0) : 4 ∈ mobiusOrders K ∧ ((3 : K) ≠ 0 → 6 ∈ mobiusOrders K) := by
  constructor
  · obtain ⟨z, hz⟩ := exists_root (K := K) (n := 4)
      (by rw [show ((4 : ℕ) : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
    exact mem_mobiusOrders_of_sum (by norm_num) hz (x := 0) (by rw [map_zero, sum_four hz])
  · intro h3
    obtain ⟨z, hz⟩ := exists_root (K := K) (n := 6)
      (by rw [show ((6 : ℕ) : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3)
    exact mem_mobiusOrders_of_sum (by norm_num) hz (x := 1) (by rw [map_one, sum_six hz])

end Trace

/-! ## § VIII. The orders over `ℚ_[2]`, `ℚ`, `ℝ` and `ℂ` -/

section Padic

/-- `Statement:` a positive `n` with no prime factor above `3`, not divisible by `8`, `9` or `12`, is one of `1, 2, 3, 4, 6`. -/
theorem eq_of_no_factor {n : ℕ} (hn : 0 < n) (hp : ∀ p, p.Prime → 5 ≤ p → ¬ p ∣ n) (h8 : ¬ 8 ∣ n)
    (h9 : ¬ 9 ∣ n) (h12 : ¬ 12 ∣ n) : n ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  have key : ∀ m, 0 < m → m ∣ n → Nat.Coprime m 6 → m = 1 := fun m _ hm hc => by
    by_contra h1
    obtain ⟨p, pp, hpm⟩ := Nat.exists_prime_and_dvd h1
    have h5 : ¬ 5 ≤ p := fun h => hp p pp h (hpm.trans hm)
    have hc' : Nat.Coprime p 6 := Nat.Coprime.coprime_dvd_left hpm hc
    have := pp.two_le
    interval_cases p <;> revert hc' pp <;> decide
  obtain ⟨a, m, h2m, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at h2m
  obtain ⟨b, q, h3q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hq : q = 1 := by
    refine key q (Nat.pos_of_ne_zero (by rintro rfl; simp at h3q)) ⟨2 ^ a * 3 ^ b, by ring⟩ ?_
    rw [show 6 = 2 * 3 by norm_num]
    refine Nat.Coprime.mul_right ?_ ?_
    · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h => h2m (h.mul_left _)).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3q).symm
  subst hq
  have ha : a < 3 := not_le.1 fun h => h8 ((pow_dvd_pow 2 h).mul_right _)
  have hb : b < 2 := not_le.1 fun h => h9 (((pow_dvd_pow 3 h).mul_right 1).mul_left _)
  interval_cases a <;> interval_cases b <;> simp_all

/-- `Statement:` for `w ≠ 0` in a field, `w ^ m` times `1` plus the sums `w ^ k + w ^ (-k)` for `k` from `1` to `m` is the sum of `w ^ k` for `k` from `0` to `2 m`. -/
theorem sym_sum {L : Type*} [Field L] {w : L} (h0 : w ≠ 0) (m : ℕ) :
    w ^ m * (1 + ∑ k ∈ Finset.range m, (w ^ (k + 1) + (w ^ (k + 1))⁻¹)) = ∑ k ∈ Finset.range (2 * m + 1), w ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ]
    simp only [pow_succ _ (_ : ℕ), ← Finset.sum_mul] at ih ⊢
    rw [← ih]
    field_simp
    ring

/-- `Statement:` the inclusion of `ℤ_[2]` in `AlgebraicClosure ℚ_[2]`. -/
noncomputable def padicIncl : ℤ_[2] →+* AlgebraicClosure ℚ_[2] :=
  (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp PadicInt.Coe.ringHom

/-- `Statement:` `padicIncl` is injective. -/
theorem padicIncl_injective : Function.Injective padicIncl :=
  (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective.comp Subtype.val_injective

open Classical in
/-- `Statement:` if `n` occurs over `ℚ_[2]`, then `z + z⁻¹` is in `ℤ_[2]` for some primitive `n`-th root of unity `z` in `AlgebraicClosure ℚ_[2]`. -/
theorem exists_padicInt_sum {n : ℕ} (h : n ∈ mobiusOrders ℚ_[2]) :
    ∃ z : AlgebraicClosure ℚ_[2], IsPrimitiveRoot z n ∧ ∃ y : ℤ_[2], padicIncl y = z + z⁻¹ := by
  obtain ⟨z, hz, x, hx⟩ := (mem_mobiusOrders_iff (Nat.cast_ne_zero.2 h.1.ne')).1 h
  have hi : IsIntegral ℤ (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) x) := by
    rw [hx]; exact (hz.isIntegral h.1).add (hz.inv.isIntegral h.1)
  have hi' : IsIntegral ℤ x := (isIntegral_algHom_iff
    ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).toIntAlgHom) (algebraMap ℚ_[2] _).injective).1 hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hi'.tower_top (A := ℤ_[2]))
  exact ⟨z, hz, y, by rw [← hx, ← hy]; rfl⟩

/-- `Statement:` `2` is not a square in `ℤ_[2]`. -/
theorem padicInt_no_root_eight (y : ℤ_[2]) : y ^ 2 ≠ 2 := fun h => by
  have e := congrArg (PadicInt.toZModPow (p := 2) 2) h
  rw [map_pow, map_ofNat] at e
  revert e; generalize PadicInt.toZModPow (p := 2) 2 y = r; revert r; decide

/-- `Statement:` `3` is not a square in `ℤ_[2]`. -/
theorem padicInt_no_root_twelve (y : ℤ_[2]) : y ^ 2 ≠ 3 := fun h => by
  have e := congrArg (PadicInt.toZModPow (p := 2) 2) h
  rw [map_pow, map_ofNat] at e
  revert e; generalize PadicInt.toZModPow (p := 2) 2 y = r; revert r; decide

/-- `Statement:` `x ^ 3 - 3 x + 1` has no root in `ℤ_[2]`. -/
theorem padicInt_no_root_nine (y : ℤ_[2]) : y ^ 3 - 3 * y + 1 ≠ 0 := fun h => by
  have e := congrArg (PadicInt.toZMod (p := 2)) h
  rw [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] at e
  revert e; generalize PadicInt.toZMod (p := 2) y = r; revert r; decide

/-- `Statement:` `y ^ 3 - 3 y` is twice an element of `ℤ_[2]`, for every `y` in `ℤ_[2]`. -/
theorem padicInt_even (y : ℤ_[2]) : ∃ u : ℤ_[2], y ^ 3 - 3 * y = 2 * u := by
  have h : PadicInt.toZMod (p := 2) (y ^ 3 - 3 * y) = 0 := by
    rw [map_sub, map_mul, map_pow, map_ofNat]
    generalize PadicInt.toZMod (p := 2) y = r; revert r; decide
  have h' : y ^ 3 - 3 * y ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h'
  exact_mod_cast h'

open Classical in
/-- `Statement:` no `n > 1` prime to `6` occurs over `ℚ_[2]`. -/
theorem not_mem_mobiusOrders_q2 {n : ℕ} (h1 : 1 < n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    n ∉ mobiusOrders ℚ_[2] := by
  intro hn
  obtain ⟨z, hz, y, hy⟩ := exists_padicInt_sum hn
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  obtain ⟨u, hu⟩ := padicInt_even y
  have hw : IsPrimitiveRoot (z ^ 3) n :=
    hz.pow_of_coprime 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  have hw0 : z ^ 3 ≠ 0 := pow_ne_zero _ hz0
  obtain ⟨w, hwdef⟩ : ∃ w, w = z ^ 3 := ⟨_, rfl⟩
  have hs : w + w⁻¹ = padicIncl (2 * u) := by
    rw [← hu, map_sub, map_mul, map_pow, map_ofNat, hy, hwdef]; field_simp; ring
  rw [← hwdef] at hw hw0
  have even : ∀ k : ℕ, (∃ v, w ^ k + (w ^ k)⁻¹ = padicIncl (2 * v)) ∧ ∃ v, w ^ (k + 1) + (w ^ (k + 1))⁻¹ = padicIncl (2 * v) := by
    intro k
    induction k with
    | zero => exact ⟨⟨1, by rw [map_mul, map_one, map_ofNat]; norm_num⟩, u, by simpa using hs⟩
    | succ k ih =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := ih
      refine ⟨⟨b, hb⟩, 2 * u * b - a, ?_⟩
      have e : w ^ (k + 1 + 1) + (w ^ (k + 1 + 1))⁻¹ =
        (w + w⁻¹) * (w ^ (k + 1) + (w ^ (k + 1))⁻¹) - (w ^ k + (w ^ k)⁻¹) := by field_simp; ring
      rw [e, hs, hb, ha, ← map_mul, ← map_sub]; congr 1; ring
  choose v hv using fun k => (even k).2
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hsum := sym_sum hw0 m
  rw [← hm, hw.geom_sum_eq_zero h1, mul_eq_zero, or_iff_right (pow_ne_zero _ hw0)] at hsum
  simp only [hv, ← map_sum, ← Finset.mul_sum] at hsum
  rw [← map_one padicIncl, ← map_add, ← map_zero padicIncl] at hsum
  have e := congrArg (PadicInt.toZMod (p := 2)) (padicIncl_injective hsum)
  rw [map_add, map_mul, map_one, map_ofNat, map_zero, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero] at e
  exact one_ne_zero e

open Classical in
/-- `Statement:` the finite orders of Möbius maps over `ℚ_[2]` are exactly `1, 2, 3, 4, 6`; the finite orders of elements of `ℚ_[2]` are `1, 2` (`torsionOrders_q2`). -/
theorem mobiusOrders_q2 : mobiusOrders ℚ_[2] = {1, 2, 3, 4, 6} := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have h3 : (3 : ℚ_[2]) ≠ 0 := three_ne_zero
  apply Set.Subset.antisymm
  · intro n hn
    refine eq_of_no_factor hn.1 (fun p pp h5 hd => ?_) (fun hd => ?_) (fun hd => ?_) (fun hd => ?_)
    · exact not_mem_mobiusOrders_q2 (by omega)
        (fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).1 h; omega)
        (fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).1 h; omega)
        (mem_mobiusOrders_of_dvd hn hd)
    · obtain ⟨z, hz, y, hy⟩ := exists_padicInt_sum (mem_mobiusOrders_of_dvd hn hd)
      exact padicInt_no_root_eight y (padicIncl_injective (by rw [map_pow, hy, sum_eight hz, map_ofNat]))
    · obtain ⟨z, hz, y, hy⟩ := exists_padicInt_sum (mem_mobiusOrders_of_dvd hn hd)
      exact padicInt_no_root_nine y (padicIncl_injective (by rw [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero, hy, sum_nine hz]))
    · obtain ⟨z, hz, y, hy⟩ := exists_padicInt_sum (mem_mobiusOrders_of_dvd hn hd)
      exact padicInt_no_root_twelve y (padicIncl_injective (by rw [map_pow, hy, sum_twelve hz, map_ofNat]))
  · rintro n (rfl | rfl | rfl | rfl | rfl)
    exacts [one_mem_mobiusOrders, two_mem_mobiusOrders, three_mem_mobiusOrders, (four_six_mem h2).1,
      (four_six_mem h2).2 h3]

/-- `Statement:` the finite orders of Möbius maps over `ℚ` are exactly `1, 2, 3, 4, 6`. -/
theorem mobiusOrders_rat : mobiusOrders ℚ = {1, 2, 3, 4, 6} := by
  classical
  apply Set.Subset.antisymm
  · exact (mobiusOrders_mono (algebraMap ℚ ℚ_[2])).trans_eq mobiusOrders_q2
  · rintro n (rfl | rfl | rfl | rfl | rfl)
    exacts [one_mem_mobiusOrders, two_mem_mobiusOrders, three_mem_mobiusOrders, (four_six_mem two_ne_zero).1,
      (four_six_mem two_ne_zero).2 three_ne_zero]

/-- `Statement:` every positive `n` is the order of a Möbius map over `ℂ`. -/
theorem mobiusOrders_complex : mobiusOrders ℂ = {n | 0 < n} :=
  Set.Subset.antisymm (fun _ h => h.1) (torsionOrders_complex ▸ torsionOrders_subset)

/-- `Statement:` every positive `n` is the order of a Möbius map over `ℝ`; the finite orders of elements of `ℝ` are `1, 2` (`torsionOrders_real`). -/
theorem mobiusOrders_real : mobiusOrders ℝ = {n | 0 < n} := by
  refine Set.Subset.antisymm (fun _ h => h.1) fun n (hn : 0 < n) => ?_
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  refine mem_mobiusOrders_of_sum (L := ℂ) hn hz (x := 2 * Real.cos (2 * Real.pi / n)) ?_
  rw [← Complex.exp_neg, Complex.coe_algebraMap]
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

end Padic

/-! ## § IX. CONTROLS: orders 3, 8 and 12 over `ℚ` with a square root of `-1` adjoined, and 8 over `ZMod 3` -/

section Gauss

section General
variable {K : Type*} [Field K]

/-- `Statement:` for `i ≠ 0`, the matrix `[[0, i], [1, 0]]` in `GL (Fin 2) K`, acting as `x ↦ i / x`. -/
def invMat (i : K) (hi : i ≠ 0) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, i; 1, 0] (by simpa [Matrix.det_fin_two_of] using hi)

variable {L : Type*} [Field L] [Algebra K L]

/-- `Statement:` when `2 ≠ 0` and `i ^ 2 = -1` in `K`, a square root of `i` in an extension is a primitive eighth root of unity. -/
theorem primitive_eight {i : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) {s : L} (hs : s ^ 2 = algebraMap K L i) :
    IsPrimitiveRoot s 8 := by
  have h2' : (2 : L) ≠ 0 := by rw [← map_ofNat (algebraMap K L) 2]; exact (map_ne_zero _).2 h2
  have h4 : s ^ 4 = -1 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs, ← map_pow, hi, map_neg, map_one]
  rw [show 8 = 2 ^ (2 + 1) by norm_num]
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow ?_ ?_)
  · rw [show 2 ^ 2 = 4 by norm_num, h4]; exact fun e => h2' (by linear_combination -e)
  · rw [show 2 ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, h4]; norm_num

/-- `Statement:` for `i ≠ 0` in `K` and `s` in an extension `L` with `s ^ 2 = i`, the map `x ↦ i / x` on `OnePoint L` fixes exactly `s` and `-s`. -/
theorem invMat_fixed_iff [DecidableEq L] {i : K} (hi : i ≠ 0) {s : L} (hs : s ^ 2 = algebraMap K L i) (y : OnePoint L) :
    Matrix.GeneralLinearGroup.map (algebraMap K L) (invMat i hi) • y = y ↔
      y = (s : OnePoint L) ∨ y = ((-s : L) : OnePoint L) := by
  have hs0 : s ≠ 0 := fun e => (map_ne_zero (algebraMap K L)).2 hi (by rw [← hs, e]; ring)
  induction y using OnePoint.rec with
  | infty => rw [smul_infty_eq_ite]; simp [invMat, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe x =>
    rw [smul_some_eq_ite]
    by_cases hx : x = 0
    · subst hx; simp [invMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, hs0.symm, hs0]
    · simp only [invMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, OnePoint.coe_eq_coe,
        ← sq_eq_sq_iff_eq_or_eq_neg, hs]
      suffices algebraMap K L i = x * x ↔ x ^ 2 = algebraMap K L i by simpa [hx, div_eq_iff hx]
      rw [← sq, eq_comm]

/-- `Statement:` over any field, for `i ≠ 0`, the map `x ↦ i / x` has order `2`. -/
theorem mapOrder_invMat [DecidableEq K] {i : K} (hi : i ≠ 0) : mapOrder (invMat i hi) = 2 := by
  refine (mapOrder_two_iff _).2 ⟨?_, fun h => ?_⟩
  · simp [invMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]
  · have := ((acts_trivially_iff _).1 h).1
    simp [invMat, Matrix.GeneralLinearGroup.mkOfDetNeZero] at this

open IntermediateField in
/-- `Statement:` for `i ^ 2 = -1` in `K` and `s ^ 2 = i` in an extension, every primitive eighth root of unity there generates over `K` the same field as `s` and `-s`. -/
theorem adjoin_eight_eq {i : K} (hi : i ^ 2 = -1) {s z : L} (hs : s ^ 2 = algebraMap K L i)
    (hz : IsPrimitiveRoot z 8) : adjoin K {z} = adjoin K {s, -s} := by
  have h4 := half_pow (m := 4) (by norm_num) hz
  have hi' : algebraMap K L i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have hi0 : algebraMap K L i ≠ 0 := fun e => by rw [e] at hi'; norm_num at hi'
  have h : z = s ∨ z = -s ∨ z = algebraMap K L i * s ∨ z = -(algebraMap K L i * s) := by
    have : (z ^ 2 - s ^ 2) * (z ^ 2 - (algebraMap K L i * s) ^ 2) = 0 := by
      rw [mul_pow, hs, hi']; linear_combination h4 - hi'
    rcases mul_eq_zero.1 this with h | h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h) with h | h <;> simp [h]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h) with h | h <;> simp [h]
  have key : ∀ S : IntermediateField K L, z ∈ S ↔ s ∈ S := fun S => by
    have m : algebraMap K L i * s ∈ S ↔ s ∈ S :=
      ⟨fun h => by simpa [hi0] using S.mul_mem (S.inv_mem (S.algebraMap_mem i)) h, S.mul_mem (S.algebraMap_mem i)⟩
    rcases h with h | h | h | h <;> rw [h] <;> simp only [neg_mem_iff, m]
  apply le_antisymm
  · rw [adjoin_simple_le_iff, key]; exact subset_adjoin K _ (by simp)
  · rw [adjoin_le_iff]
    have := (key (adjoin K {z})).1 (mem_adjoin_simple_self K z)
    rintro _ (rfl | rfl)
    exacts [this, neg_mem this]

end General

/-- `Statement:` no rational squares to `-1`, in the form the field instance on `QuadraticAlgebra ℚ (-1) 0` needs; local to this file. -/
local instance factGauss : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- `Statement:` `ℚ` with a square root of `-1` adjoined. -/
abbrev Gauss : Type := QuadraticAlgebra ℚ (-1) 0

/-- `Statement:` `2` is not a square in `Gauss`. -/
theorem two_not_sq_gauss (x : Gauss) : x ^ 2 ≠ 2 := by
  intro h
  have a := congrArg QuadraticAlgebra.re h
  have b := congrArg QuadraticAlgebra.im h
  have r2 : QuadraticAlgebra.re (2 : Gauss) = 2 := rfl
  have i2 : QuadraticAlgebra.im (2 : Gauss) = 0 := rfl
  simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, r2, i2] at a b
  have c : x.re * x.im = 0 := by linear_combination b / 2
  rcases mul_eq_zero.1 c with c | c
  · rw [c] at a; nlinarith [sq_nonneg x.im]
  · have h2 : ¬ IsSquare (2 : ℚ) := by norm_num
    exact h2 ⟨x.re, by rw [c] at a; linear_combination -a⟩

/-- `Statement:` the element `i` of `Gauss`. -/
def gaussI : Gauss := ⟨0, 1⟩

/-- `Statement:` `gaussI ^ 2 = -1`. -/
theorem gaussI_sq : gaussI ^ 2 = -1 := by
  rw [sq]; ext <;> simp [gaussI]

/-- `Statement:` `gaussI` is not `0`. -/
theorem gaussI_ne_zero : gaussI ≠ 0 := fun h => by
  have := gaussI_sq; rw [h] at this; norm_num at this

/-- `Statement:` no Möbius map over `Gauss` has order `8`. -/
theorem eight_not_mem_gauss : 8 ∉ mobiusOrders Gauss := fun h => by
  obtain ⟨x, hx⟩ := (eight_mem_iff two_ne_zero).1 h
  exact two_not_sq_gauss x hx

open IntermediateField in
/-- `Statement:` CONTROL: no Möbius map over `Gauss` has order `8`, though the Möbius map `x ↦ i / x`, of order `2`, fixes in an extension `L` exactly the square roots `s`, `-s` of `i`, and every primitive eighth root of unity in `L` generates the field `s` and `-s` generate. -/
theorem gauss_eight_control {L : Type*} [Field L] [Algebra Gauss L] [DecidableEq L] {s z : L}
    (hs : s ^ 2 = algebraMap Gauss L gaussI) (hz : IsPrimitiveRoot z 8) :
    8 ∉ mobiusOrders Gauss ∧ mapOrder (invMat gaussI gaussI_ne_zero) = 2 ∧
      (∀ y : OnePoint L, Matrix.GeneralLinearGroup.map (algebraMap Gauss L) (invMat gaussI gaussI_ne_zero) • y = y ↔
        y = (s : OnePoint L) ∨ y = ((-s : L) : OnePoint L)) ∧
      adjoin Gauss {z} = adjoin Gauss {s, -s} :=
  ⟨eight_not_mem_gauss, mapOrder_invMat _, invMat_fixed_iff _ hs, adjoin_eight_eq gaussI_sq hs hz⟩

/-- `Statement:` such `s` and `z` exist in `AlgebraicClosure Gauss`, with `z = s`. -/
example : ∃ s : AlgebraicClosure Gauss, s ^ 2 = algebraMap Gauss _ gaussI ∧ IsPrimitiveRoot s 8 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Gauss (AlgebraicClosure Gauss) gaussI) two_pos
  exact ⟨s, hs, primitive_eight gaussI_sq two_ne_zero hs⟩

/-- `Statement:` `3` is not a square in `Gauss`. -/
theorem three_not_sq_gauss (x : Gauss) : x ^ 2 ≠ 3 := by
  intro h
  have a := congrArg QuadraticAlgebra.re h
  have b := congrArg QuadraticAlgebra.im h
  have r2 : QuadraticAlgebra.re (3 : Gauss) = 3 := rfl
  have i2 : QuadraticAlgebra.im (3 : Gauss) = 0 := rfl
  simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, r2, i2] at a b
  have c : x.re * x.im = 0 := by linear_combination b / 2
  rcases mul_eq_zero.1 c with c | c
  · rw [c] at a; nlinarith [sq_nonneg x.im]
  · have h2 : ¬ IsSquare (3 : ℚ) := by norm_num
    exact h2 ⟨x.re, by rw [c] at a; linear_combination -a⟩

open IntermediateField in
/-- `Statement:` CONTROL: over `Gauss`, order `3` occurs and order `12` does not, though a primitive cube root and a primitive twelfth root of unity in an extension `L` generate the same field. -/
theorem gauss_three_twelve_control {L : Type*} [Field L] [Algebra Gauss L] {w z : L}
    (hw : IsPrimitiveRoot w 3) (hz : IsPrimitiveRoot z 12) :
    3 ∈ mobiusOrders Gauss ∧ 12 ∉ mobiusOrders Gauss ∧ adjoin Gauss {w} = adjoin Gauss {z} := by
  refine ⟨three_mem_mobiusOrders, fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (twelve_mem_iff two_ne_zero three_ne_zero).1 h
    exact three_not_sq_gauss x hx
  have h6 := half_pow (m := 6) (by norm_num) hz
  have hi : algebraMap Gauss L gaussI ^ 2 = -1 := by rw [← map_pow, gaussI_sq, map_neg, map_one]
  have h3 : z ^ 3 = algebraMap Gauss L gaussI ∨ z ^ 3 = -algebraMap Gauss L gaussI :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hi, ← h6]; ring)
  have h4 : IsPrimitiveRoot (z ^ 4) 3 := hz.pow (by norm_num) (by norm_num)
  have : NeZero 3 := ⟨by norm_num⟩
  have hm : ∀ S : IntermediateField Gauss L, z ^ 3 ∈ S := fun S => by
    rcases h3 with h | h <;> rw [h]
    · exact S.algebraMap_mem _
    · exact neg_mem (S.algebraMap_mem _)
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    obtain ⟨k, -, e⟩ := h4.eq_pow_of_pow_eq_one hw.pow_eq_one
    rw [← e]; exact pow_mem (pow_mem (mem_adjoin_simple_self _ _) _) _
  · rw [adjoin_simple_le_iff]
    obtain ⟨k, -, e⟩ := hw.eq_pow_of_pow_eq_one h4.pow_eq_one
    have hz0 := hz.ne_zero (by norm_num)
    have : z = z ^ 4 * (z ^ 3)⁻¹ := by field_simp
    rw [this, ← e]
    exact mul_mem (pow_mem (mem_adjoin_simple_self _ _) _) (inv_mem (hm _))

/-- `Statement:` such roots exist in `AlgebraicClosure Gauss`. -/
example : ∃ w z : AlgebraicClosure Gauss, IsPrimitiveRoot w 3 ∧ IsPrimitiveRoot z 12 := by
  have : NeZero ((3 : ℕ) : AlgebraicClosure Gauss) := ⟨by norm_num⟩
  have : NeZero ((12 : ℕ) : AlgebraicClosure Gauss) := ⟨by norm_num⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure Gauss) 3
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure Gauss) 12
  exact ⟨w, z, hw, hz⟩

/-- `Statement:` CONTROL for `mem_mobiusOrders_iff`: no Möbius map over `ZMod 3` has order `8`. -/
theorem eight_not_mem_zmod3 : 8 ∉ mobiusOrders (ZMod 3) := fun h =>
  absurd ((eight_mem_iff (by decide)).1 h) (by decide)

end Gauss

/-! ## § X. CONTROLS: what fails when a hypothesis is dropped, and converses that fail -/

section Controls
variable {K : Type*} [Field K] [DecidableEq K]

/-- `Statement:` CONTROL for `mapOrder_of_ne` without `l ≠ m`: over `ℚ`, `shift` has `l = m = 1`, and its order is not the order of `1 / 1`. -/
example : (1 : ℚ) + 1 = algebraMap ℚ ℚ (shift : GL (Fin 2) ℚ).val.trace ∧
    (1 : ℚ) * 1 = algebraMap ℚ ℚ (shift : GL (Fin 2) ℚ).val.det ∧
    mapOrder (shift : GL (Fin 2) ℚ) ≠ orderOf ((1 : ℚ) / 1) := by
  rw [mapOrder_shift 0]
  simp [shift, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- `Statement:` CONTROL for `mapOrder_of_eq` without "not the identity": over `ℚ`, of characteristic `0`, the identity matrix has `l = 1` twice and order `1`. -/
example : (1 : ℚ) + 1 = algebraMap ℚ ℚ (1 : GL (Fin 2) ℚ).val.trace ∧
    (1 : ℚ) * 1 = algebraMap ℚ ℚ (1 : GL (Fin 2) ℚ).val.det ∧ mapOrder (1 : GL (Fin 2) ℚ) = 1 :=
  ⟨by simp; norm_num, by simp, (mapOrder_eq_one_iff 1).2 fun y => one_smul _ y⟩

/-- `Statement:` CONTROL for `mapOrder_eq_iff` at `n = 1`: over `ℚ`, some matrix has the value `2 + 1 + 1⁻¹` and does not have order `1`; the proof uses `shift`. -/
example : ∃ M : GL (Fin 2) ℚ, (∃ z : AlgebraicClosure ℚ, IsPrimitiveRoot z 1 ∧
    algebraMap ℚ (AlgebraicClosure ℚ) (M.val.trace ^ 2 / M.val.det) = 2 + z + z⁻¹) ∧ mapOrder M ≠ 1 := by
  refine ⟨shift, ⟨1, IsPrimitiveRoot.one, ?_⟩, by rw [mapOrder_shift 0]; norm_num⟩
  norm_num [shift, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- `Statement:` CONTROL for `mapOrder_eq_iff` and `mem_mobiusOrders_iff` without `n ≠ 0` in `K`: in prime characteristic `p`, `shift` has order `p`, and `AlgebraicClosure K` has no primitive `p`-th root of unity. -/
example (p : ℕ) [Fact p.Prime] [CharP K p] : mapOrder (shift : GL (Fin 2) K) = p ∧ p ∈ mobiusOrders K ∧
    ¬ ∃ z : AlgebraicClosure K, IsPrimitiveRoot z p :=
  ⟨mapOrder_shift p, char_mem_mobiusOrders p,
    fun ⟨z, hz⟩ => no_root_of_char p (Fact.out : p.Prime).pos dvd_rfl z hz⟩

/-- `Statement:` CONTROL for `mem_mobiusOrders_iff_forall` without `n ≠ 0` in `K`: over `ZMod 3` and `n = 9` the right side holds for want of roots, and no map has order `9`. -/
example : (∀ z : AlgebraicClosure (ZMod 3), IsPrimitiveRoot z 9 → ∃ x : ZMod 3, algebraMap _ _ x = z + z⁻¹) ∧
    9 ∉ mobiusOrders (ZMod 3) :=
  ⟨fun z hz => absurd hz (no_root_of_char 3 (by norm_num) (by norm_num) z), not_mem_of_char 3 (by norm_num) (by norm_num)⟩

/-- `Statement:` CONTROL for `mapOrder_sumMat` at `n = 2`: over `ℚ`, `z + z⁻¹` is `-2` for `z = -1`, and the matrix `[[x + 1, -1], [1, 1]]` at `x = -2` has determinant `0`. -/
example : IsPrimitiveRoot (-1 : ℚ) 2 ∧ (-1 : ℚ) + (-1)⁻¹ = -2 ∧ (!![(-2 : ℚ) + 1, -1; 1, 1]).det = 0 :=
  ⟨IsPrimitiveRoot.neg_one 0 (by norm_num), by norm_num, by norm_num [Matrix.det_fin_two_of]⟩

/-- `Statement:` CONTROL for `mapOrder_two_iff` and `mapOrder_two_iff_trace`: when `2 = 0` the identity matrix has trace `0` and not order `2`. -/
example (h2 : (2 : K) = 0) : (1 : GL (Fin 2) K).val.trace = 0 ∧ mapOrder (1 : GL (Fin 2) K) ≠ 2 :=
  ⟨by simpa [Matrix.trace_fin_two, one_add_one_eq_two] using h2,
    by rw [(mapOrder_eq_one_iff 1).2 fun y => one_smul _ y]; norm_num⟩

/-- `Statement:` CONTROL for `mapOrder_three_iff` and `mapOrder_three_iff_trace`: when `3 = 0` the identity matrix has trace squared equal to determinant and not order `3`. -/
example (h3 : (3 : K) = 0) : (1 : GL (Fin 2) K).val.trace ^ 2 = (1 : GL (Fin 2) K).val.det ∧
    mapOrder (1 : GL (Fin 2) K) ≠ 3 := by
  refine ⟨?_, by rw [(mapOrder_eq_one_iff 1).2 fun y => one_smul _ y]; norm_num⟩
  simp only [Units.val_one, Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.det_one]
  linear_combination h3

/-- `Statement:` CONTROL for `mapOrder_four_iff_trace` without `2 ≠ 0`: when `2 = 0`, `x ↦ 1 / x` satisfies the equation and has order `2`. -/
example (h2 : (2 : K) = 0) : (mob0i : GL (Fin 2) K).val.trace ^ 2 = 2 * (mob0i : GL (Fin 2) K).val.det ∧
    mapOrder (mob0i : GL (Fin 2) K) = 2 := by
  have h : ActsAsSwap (mob0i : GL (Fin 2) K) := Or.inr (Or.inl mob0i_smul)
  exact ⟨by rw [(swap_trace_discr h).1, h2]; ring, mapOrder_of_actsAsSwap h⟩

/-- `Statement:` CONTROL for `mapOrder_six_iff_trace`: when `2 = 0` the turn satisfies the equation and has order `3`; when `3 = 0`, `x ↦ 1 / x` satisfies it and has order `2`. -/
example : ((2 : K) = 0 → (mobTurn : GL (Fin 2) K).val.trace ^ 2 = 3 * (mobTurn : GL (Fin 2) K).val.det ∧
      mapOrder (mobTurn : GL (Fin 2) K) = 3) ∧
    ((3 : K) = 0 → (mob0i : GL (Fin 2) K).val.trace ^ 2 = 3 * (mob0i : GL (Fin 2) K).val.det ∧
      mapOrder (mob0i : GL (Fin 2) K) = 2) := by
  have h : ActsAsSwap (mob0i : GL (Fin 2) K) := Or.inr (Or.inl mob0i_smul)
  have t : ActsAsTurn (mobTurn : GL (Fin 2) K) := Or.inl fun _ => rfl
  exact ⟨fun h2 => ⟨by rw [(turn_trace_discr t).1]; linear_combination -(mobTurn : GL (Fin 2) K).val.det * h2,
    mapOrder_of_actsAsTurn t⟩, fun h3 => ⟨by rw [(swap_trace_discr h).1, h3]; ring, mapOrder_of_actsAsSwap h⟩⟩

/-- `Statement:` CONTROL for `eight_mem_iff` and `twelve_mem_iff`: over `ZMod 2`, `2` and `3` are squares and neither `8` nor `12` occurs; over `ZMod 3`, `3` is a square and `12` does not occur. -/
example : ((∃ x : ZMod 2, x ^ 2 = 2) ∧ 8 ∉ mobiusOrders (ZMod 2)) ∧
    ((∃ x : ZMod 2, x ^ 2 = 3) ∧ 12 ∉ mobiusOrders (ZMod 2)) ∧
    ((∃ x : ZMod 3, x ^ 2 = 3) ∧ 12 ∉ mobiusOrders (ZMod 3)) :=
  ⟨⟨by decide, not_mem_of_char 2 (by norm_num) (by norm_num)⟩, ⟨by decide, not_mem_of_char 2 (by norm_num) (by norm_num)⟩,
    ⟨by decide, not_mem_of_char 3 (by norm_num) (by norm_num)⟩⟩

/-- `Statement:` CONTROL for `four_six_mem`: over `ZMod 2` neither `4` nor `6` occurs, and over `ZMod 3` `6` does not. -/
example : 4 ∉ mobiusOrders (ZMod 2) ∧ 6 ∉ mobiusOrders (ZMod 2) ∧ 6 ∉ mobiusOrders (ZMod 3) :=
  ⟨not_mem_of_char 2 (by norm_num) (by norm_num), not_mem_of_char 2 (by norm_num) (by norm_num),
    not_mem_of_char 3 (by norm_num) (by norm_num)⟩

open Classical in
/-- `Statement:` CONTROL for `mapOrder_eq_char` without finite order: over `RatFunc (ZMod p)`, some matrix has an order that `p` divides and that is not `p`; the proof uses `x ↦ X * x`, of infinite order, recorded as `0`. -/
example (p : ℕ) [Fact p.Prime] : ∃ M : GL (Fin 2) (RatFunc (ZMod p)), p ∣ mapOrder M ∧ mapOrder M ≠ p := by
  let M : GL (Fin 2) (RatFunc (ZMod p)) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![RatFunc.X, 0; 0, 1] (by simp [Matrix.det_fin_two_of, RatFunc.X_ne_zero])
  have hX : ∀ k : ℕ, 0 < k → (RatFunc.X : RatFunc (ZMod p)) ^ k ≠ 1 := fun k hk e => by
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial (ZMod p)) _)] at e
    have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ e)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at this
    omega
  have h : mapOrder M = 0 := by
    rw [mapOrder_of_ne (L := RatFunc (ZMod p)) M (l := RatFunc.X) (m := 1)
      (by simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two])
      (by simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two])
      (by simpa using hX 1 one_pos), div_one]
    exact orderOf_eq_zero_iff'.2 hX
  exact ⟨M, by rw [h]; exact dvd_zero p, by rw [h]; exact (Fact.out : p.Prime).ne_zero.symm⟩

/-- `Statement:` CONTROL for `mobiusOrders_mono`: the inclusion can be strict, since `5` occurs over `ℝ` and not over `ℚ`. -/
example : 5 ∈ mobiusOrders ℝ ∧ 5 ∉ mobiusOrders ℚ := by
  rw [mobiusOrders_real, mobiusOrders_rat]; simp

/-- `Statement:` CONTROL for `mem_mobiusOrders_of_dvd`: multiples need not occur, since `4` occurs over `ℚ` and `8` does not. -/
example : 4 ∈ mobiusOrders ℚ ∧ 8 ∉ mobiusOrders ℚ := by rw [mobiusOrders_rat]; simp

open Classical in
/-- `Statement:` CONTROL for `not_mem_mobiusOrders_q2` without `¬ 3 ∣ n` or without `¬ 2 ∣ n`: `3` and `4` occur over `ℚ_[2]`. -/
example : 3 ∈ mobiusOrders ℚ_[2] ∧ 4 ∈ mobiusOrders ℚ_[2] := by rw [mobiusOrders_q2]; simp

/-- `Statement:` CONTROL for `torsionOrders_subset`: the inclusion can be strict, since `3` occurs over `ℝ` and no real number has order `3`. -/
example : 3 ∈ mobiusOrders ℝ ∧ 3 ∉ torsionOrders ℝ := by rw [mobiusOrders_real, torsionOrders_real]; simp

/-- `Statement:` over `ℂ` the inclusion `torsionOrders_subset` is an equality. -/
example : torsionOrders ℂ = mobiusOrders ℂ := by rw [torsionOrders_complex, mobiusOrders_complex]

/-- `Statement:` CONTROL for `primitive_eight` without `2 ≠ 0`: in `ZMod 2`, `1 ^ 2 = -1`, and `1` is not a primitive eighth root of unity. -/
example : (1 : ZMod 2) ^ 2 = -1 ∧ ¬ IsPrimitiveRoot (1 : ZMod 2) 8 :=
  ⟨by decide, fun h => h.ne_one (by norm_num) rfl⟩

open IntermediateField in
/-- `Statement:` CONTROL for `adjoin_eight_eq` without `i ^ 2 = -1`: over `ℝ` with `i = 1` and `s = 1`, a primitive eighth root of unity in `ℂ` generates more than `1` and `-1` do. -/
example {z : ℂ} (hz : IsPrimitiveRoot z 8) : (1 : ℂ) ^ 2 = algebraMap ℝ ℂ 1 ∧ adjoin ℝ {z} ≠ adjoin ℝ {1, -1} := by
  refine ⟨by simp, fun h => ?_⟩
  have hz' : z ∈ (⊥ : IntermediateField ℝ ℂ) := by
    have hle : adjoin ℝ {(1 : ℂ), -1} ≤ ⊥ := by
      rw [adjoin_le_iff]; rintro _ (rfl | rfl)
      exacts [one_mem _, neg_mem (one_mem _)]
    exact hle (h ▸ mem_adjoin_simple_self ℝ z)
  obtain ⟨r, rfl⟩ := mem_bot.1 hz'
  have h4 := half_pow (m := 4) (by norm_num) hz
  rw [← map_pow, ← map_one (algebraMap ℝ ℂ), ← map_neg] at h4
  have := (algebraMap ℝ ℂ).injective h4
  nlinarith [sq_nonneg (r ^ 2)]

end Controls

end ZeroParadox.MobiusOrder

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox.MobiusOrder
#print axioms mapOrder
#print axioms acts_trivially_iff
#print axioms toPerm_pow_eq_one_iff
#print axioms mapOrder_eq_one_iff
#print axioms powCoef
#print axioms pow_entries
#print axioms pow_trivial_iff
#print axioms powCoef_of_ne
#print axioms powCoef_of_eq
#print axioms mapOrder_of_ne
#print axioms mapOrder_of_eq
#print axioms exists_eigenvalues
#print axioms mapOrder_of_primitiveRoot
#print axioms mapOrder_eq_iff
#print axioms exists_root
#print axioms mapOrder_eq_iff_trace
#print axioms half_pow
#print axioms sum_three
#print axioms sum_four
#print axioms sum_six
#print axioms sum_eight
#print axioms sum_nine
#print axioms sum_twelve
#print axioms sum_pow_mem
#print axioms mapOrder_two_iff
#print axioms mapOrder_three_iff
#print axioms mapOrder_two_iff_trace
#print axioms mapOrder_three_iff_trace
#print axioms mapOrder_four_iff_trace
#print axioms mapOrder_six_iff_trace
#print axioms mapOrder_of_actsAsSwap
#print axioms mapOrder_of_actsAsTurn
#print axioms shift
#print axioms shift_coe
#print axioms mapOrder_shift
#print axioms no_root_of_char
#print axioms mapOrder_eq_char
#print axioms mobiusOrders
#print axioms char_mem_mobiusOrders
#print axioms not_mem_of_char
#print axioms sumMat
#print axioms sumMat_trace_det
#print axioms sum_add_two_ne_zero
#print axioms mapOrder_sumMat
#print axioms one_mem_mobiusOrders
#print axioms two_mem_mobiusOrders
#print axioms three_mem_mobiusOrders
#print axioms mem_mobiusOrders_of_sum
#print axioms mem_mobiusOrders_iff
#print axioms sum_mem_of_sum_mem
#print axioms mem_mobiusOrders_iff_forall
#print axioms mem_mobiusOrders_of_dvd
#print axioms mapOrder_map
#print axioms mobiusOrders_mono
#print axioms torsionOrders_subset
#print axioms eight_mem_iff
#print axioms twelve_mem_iff
#print axioms four_six_mem
#print axioms eq_of_no_factor
#print axioms sym_sum
#print axioms padicIncl
#print axioms padicIncl_injective
#print axioms exists_padicInt_sum
#print axioms padicInt_no_root_eight
#print axioms padicInt_no_root_twelve
#print axioms padicInt_no_root_nine
#print axioms padicInt_even
#print axioms not_mem_mobiusOrders_q2
#print axioms mobiusOrders_q2
#print axioms mobiusOrders_rat
#print axioms mobiusOrders_complex
#print axioms mobiusOrders_real
#print axioms invMat
#print axioms primitive_eight
#print axioms invMat_fixed_iff
#print axioms mapOrder_invMat
#print axioms adjoin_eight_eq
#print axioms factGauss
#print axioms Gauss
#print axioms two_not_sq_gauss
#print axioms gaussI
#print axioms gaussI_sq
#print axioms gaussI_ne_zero
#print axioms eight_not_mem_gauss
#print axioms gauss_eight_control
#print axioms three_not_sq_gauss
#print axioms gauss_three_twelve_control
#print axioms eight_not_mem_zmod3
end PurityCheck
