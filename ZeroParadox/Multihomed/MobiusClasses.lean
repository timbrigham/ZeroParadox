-- conjugacy classes in `PGL(2, K)`, `K` any field, sorted by order: two elements are conjugate iff both or neither are the identity, `trace ^ 2 / det` agrees, and, when the trace is `0`, the ratio of the determinants is a square; for `n > 2` with `n ≠ 0` in `K` there are `φ n / 2` classes of order `n` or none; the classes of order `2` match `Kˣ` modulo squares; the count for every order over `ZMod p`, `p` an odd prime, and for `n > 2` over `ℚ_[p]`; controls.
import ZeroParadox.Multihomed.MobiusOrderPadic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Conjugacy classes of Möbius maps by order

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Conjugacy in Mathlib's `Matrix.ProjGenLinGroup (Fin 2) K`, written `PGL(2, K)`: decided, for two elements other than the
identity, by trace and determinant; and the number of `ConjClasses` of each order.
-/

set_option maxHeartbeats 400000

open scoped OnePoint MatrixGroups
open Matrix

namespace ZeroParadox.MobiusClasses

open ZeroParadox.MobiusOrder ZeroParadox.MobiusOrderPadic

/-! ## § I. `PGL(2, K)` and the maps of `OnePoint K` -/

section Link
variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- `Statement:` a matrix is in the centre of `GL (Fin 2) K` iff it is diagonal with equal diagonal entries. -/
theorem mem_center_iff (M : GL (Fin 2) K) :
    M ∈ Subgroup.center (GL (Fin 2) K) ↔ M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = M 0 0 := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, rfl⟩; simp
  · rintro ⟨c, b, d⟩
    have h0 : M 0 0 ≠ 0 := fun e => M.det_ne_zero (by rw [Matrix.det_fin_two, c, b, d, e]; ring)
    refine ⟨Units.mk0 _ h0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [c, b, d]

/-- `Statement:` a matrix is in the centre of `GL (Fin 2) K` iff it acts as the identity on `OnePoint K`. -/
theorem mem_center_iff_smul (M : GL (Fin 2) K) :
    M ∈ Subgroup.center (GL (Fin 2) K) ↔ ∀ y : OnePoint K, M • y = y := by
  rw [mem_center_iff, acts_trivially_iff]

/-- `Statement:` two matrices have the same image in `PGL(2, K)` iff they act on `OnePoint K` as the same map. -/
theorem mk_eq_mk_iff_smul (M N : GL (Fin 2) K) :
    ProjGenLinGroup.mk M = ProjGenLinGroup.mk N ↔ ∀ y : OnePoint K, M • y = N • y := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ProjGenLinGroup.mk_eq_one, mem_center_iff_smul]
  refine forall_congr' fun y => ?_
  rw [mul_smul, inv_smul_eq_iff, eq_comm]

/-- `Statement:` the order of the image of `M` in `PGL(2, K)` is the order of `M` as a map. -/
theorem orderOf_mk (M : GL (Fin 2) K) : orderOf (ProjGenLinGroup.mk M) = mapOrder M := by
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  rw [← map_pow, ProjGenLinGroup.mk_eq_one, mem_center_iff_smul, toPerm_pow_eq_one_iff]

/-- `Statement:` the images of `M` and `N` in `PGL(2, K)` are conjugate iff the map of some matrix `P` over `K` carries the action of `M` on `OnePoint K` to that of `N`. -/
theorem isConj_mk_iff_smul (M N : GL (Fin 2) K) :
    IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N) ↔
      ∃ P : GL (Fin 2) K, ∀ y : OnePoint K, P • M • y = N • P • y := by
  have key : ∀ P : GL (Fin 2) K, ProjGenLinGroup.mk P * ProjGenLinGroup.mk M * (ProjGenLinGroup.mk P)⁻¹ =
      ProjGenLinGroup.mk N ↔ ∀ y : OnePoint K, P • M • y = N • P • y := fun P => by
    rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, mk_eq_mk_iff_smul]
    simp only [mul_smul]
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨P, rfl⟩ := ProjGenLinGroup.mk_surjective c
    exact ⟨P, (key P).1 hc⟩
  · rintro ⟨P, hP⟩; exact ⟨_, (key P).2 hP⟩

end Link

/-! ## § II. Conjugacy in `GL (Fin 2) K` -/

section Core
variable {K : Type*} [Field K]

/-- `Statement:` for `d ≠ 0`, the matrix `[[0, -d], [1, t]]` in `GL (Fin 2) K`. -/
def compMat (t d : K) (hd : d ≠ 0) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by simpa [Matrix.det_fin_two_of] using hd)

/-- `Statement:` for a matrix `M` outside the centre, some vector `(a, b)` is independent of its image under `M`. -/
theorem exists_cyclic {M : GL (Fin 2) K} (hM : M ∉ Subgroup.center (GL (Fin 2) K)) :
    ∃ a b : K, a * (M 1 0 * a + M 1 1 * b) - (M 0 0 * a + M 0 1 * b) * b ≠ 0 := by
  rw [mem_center_iff] at hM
  by_cases c : M 1 0 = 0
  · by_cases b : M 0 1 = 0
    · refine ⟨1, 1, fun h => hM ⟨c, b, ?_⟩⟩
      rw [c, b] at h; linear_combination h
    · exact ⟨0, 1, by simpa using b⟩
  · exact ⟨1, 0, by simpa using c⟩

/-- `Statement:` every matrix outside the centre of `GL (Fin 2) K` is conjugate to `compMat` of its trace and determinant. -/
theorem isConj_compMat {M : GL (Fin 2) K} (hM : M ∉ Subgroup.center (GL (Fin 2) K)) :
    IsConj M (compMat M.val.trace M.val.det M.det_ne_zero) := by
  obtain ⟨a, b, h⟩ := exists_cyclic hM
  refine IsConj.symm (isConj_iff.2 ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![a, M 0 0 * a + M 0 1 * b; b, M 1 0 * a + M 1 1 * b] (by rwa [Matrix.det_fin_two_of]), ?_⟩)
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- `Statement:` over any field, two matrices outside the centre of `GL (Fin 2) K` are conjugate there iff their traces and their determinants agree. -/
theorem isConj_iff_trace_det {M N : GL (Fin 2) K} (hM : M ∉ Subgroup.center (GL (Fin 2) K))
    (hN : N ∉ Subgroup.center (GL (Fin 2) K)) :
    IsConj M N ↔ M.val.trace = N.val.trace ∧ M.val.det = N.val.det := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact ⟨(Matrix.trace_units_conj c M.val).symm, (Matrix.det_units_conj c M.val).symm⟩
  · rintro ⟨ht, hd⟩
    have e : compMat M.val.trace M.val.det M.det_ne_zero = compMat N.val.trace N.val.det N.det_ne_zero := by
      simp only [ht, hd]
    exact (isConj_compMat hM).trans (e ▸ (isConj_compMat hN).symm)

/-- `Statement:` the images of `M` and `N` in `PGL(2, K)` are conjugate iff `M` is conjugate in `GL (Fin 2) K` to `N` times a nonzero scalar. -/
theorem isConj_mk_iff_scalar (M N : GL (Fin 2) K) :
    IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N) ↔
      ∃ k : Kˣ, IsConj M (N * Matrix.GeneralLinearGroup.scalar (Fin 2) k) := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨C, rfl⟩ := ProjGenLinGroup.mk_surjective c
    rw [← map_inv, ← map_mul, ← map_mul, eq_comm, ProjGenLinGroup.mk_eq_mk_iff] at hc
    obtain ⟨u, hu⟩ := hc
    exact ⟨u, C, hu.symm⟩
  · rintro ⟨k, C, hC⟩
    refine ⟨ProjGenLinGroup.mk C, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, eq_comm, ProjGenLinGroup.mk_eq_mk_iff]
    exact ⟨k, hC.symm⟩

/-- `Statement:` multiplying a matrix by a scalar `k` multiplies its trace by `k` and its determinant by `k ^ 2`. -/
theorem trace_det_mul_scalar (N : GL (Fin 2) K) (k : Kˣ) :
    (N * Matrix.GeneralLinearGroup.scalar (Fin 2) k).val.trace = k * N.val.trace ∧
      (N * Matrix.GeneralLinearGroup.scalar (Fin 2) k).val.det = (k : K) ^ 2 * N.val.det := by
  constructor
  · simp [Matrix.trace_fin_two]; ring
  · simp [Matrix.det_fin_two]; ring

/-- `Statement:` if the images of `M` and `N` in `PGL(2, K)` are conjugate, then for some `k ≠ 0` in `K` the trace of `M` is `k` times that of `N`, and the determinant `k ^ 2` times. -/
theorem exists_scale_of_isConj {M N : GL (Fin 2) K}
    (h : IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N)) :
    ∃ k : K, k ≠ 0 ∧ M.val.trace = k * N.val.trace ∧ M.val.det = k ^ 2 * N.val.det := by
  obtain ⟨k, hk⟩ := (isConj_mk_iff_scalar M N).1 h
  obtain ⟨c, hc⟩ := isConj_iff.1 hk
  have e := trace_det_mul_scalar N k
  refine ⟨k, k.ne_zero, ?_, ?_⟩
  · rw [← e.1, ← hc]; exact (Matrix.trace_units_conj c M.val).symm
  · rw [← e.2, ← hc]; exact (Matrix.det_units_conj c M.val).symm

/-- `Statement:` for `M` and `N` outside the centre: their images in `PGL(2, K)` are conjugate iff for some `k ≠ 0` in `K` the trace of `M` is `k` times that of `N`, and the determinant `k ^ 2` times. -/
theorem isConj_mk_iff_scale {M N : GL (Fin 2) K} (hM : M ∉ Subgroup.center (GL (Fin 2) K))
    (hN : N ∉ Subgroup.center (GL (Fin 2) K)) :
    IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N) ↔
      ∃ k : K, k ≠ 0 ∧ M.val.trace = k * N.val.trace ∧ M.val.det = k ^ 2 * N.val.det := by
  refine ⟨exists_scale_of_isConj, fun ⟨k, hk, ht, hd⟩ => (isConj_mk_iff_scalar M N).2 ⟨Units.mk0 k hk, ?_⟩⟩
  have hs : Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 k hk) ∈ Subgroup.center (GL (Fin 2) K) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨_, rfl⟩
  have e := trace_det_mul_scalar N (Units.mk0 k hk)
  exact (isConj_iff_trace_det hM fun h => hN ((Subgroup.mul_mem_cancel_right _ hs).1 h)).2
    ⟨ht.trans e.1.symm, hd.trans e.2.symm⟩

end Core

/-! ## § III. Conjugacy in `PGL(2, K)` by trace and determinant -/

section Decide
variable {K : Type*} [Field K]

/-- `Statement:` if the images of `M` and `N` in `PGL(2, K)` are conjugate, `trace ^ 2 / det` agrees. -/
theorem value_eq_of_isConj {M N : GL (Fin 2) K} (h : IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N)) :
    M.val.trace ^ 2 / M.val.det = N.val.trace ^ 2 / N.val.det := by
  obtain ⟨k, hk, ht, hd⟩ := exists_scale_of_isConj h
  rw [ht, hd, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

/-- `Statement:` if the images of `M` and `N` in `PGL(2, K)` are conjugate, `det M / det N` is a square in `K`. -/
theorem isSquare_of_isConj {M N : GL (Fin 2) K} (h : IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N)) :
    IsSquare (M.val.det / N.val.det) := by
  obtain ⟨k, hk, ht, hd⟩ := exists_scale_of_isConj h
  exact ⟨k, by rw [hd, mul_div_cancel_right₀ _ N.det_ne_zero, sq]⟩

variable [DecidableEq K]

/-- `Statement:` over any field, for `M` and `N` not acting as the identity, `M` with nonzero trace: their images in `PGL(2, K)` are conjugate iff `trace ^ 2 / det` agrees. -/
theorem isConj_mk_iff_value {M N : GL (Fin 2) K} (hM : ¬ ∀ y : OnePoint K, M • y = y)
    (hN : ¬ ∀ y : OnePoint K, N • y = y) (ht : M.val.trace ≠ 0) :
    IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N) ↔
      M.val.trace ^ 2 / M.val.det = N.val.trace ^ 2 / N.val.det := by
  refine ⟨value_eq_of_isConj, fun h => ?_⟩
  rw [← mem_center_iff_smul] at hM hN
  have hdM := M.det_ne_zero
  have hdN := N.det_ne_zero
  have htN : N.val.trace ≠ 0 := fun e => by
    rw [e, zero_pow two_ne_zero, zero_div, div_eq_zero_iff, or_iff_left hdM] at h
    exact ht (pow_eq_zero_iff two_ne_zero |>.1 h)
  rw [div_eq_div_iff hdM hdN] at h
  refine (isConj_mk_iff_scale hM hN).2 ⟨M.val.trace / N.val.trace, div_ne_zero ht htN, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ htN]
  · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 htN)]; linear_combination -h

/-- `Statement:` over any field, of any characteristic, for `M` and `N` of trace `0` not acting as the identity: their images in `PGL(2, K)` are conjugate iff `det M / det N` is a square in `K`. -/
theorem isConj_mk_iff_isSquare {M N : GL (Fin 2) K} (hM : ¬ ∀ y : OnePoint K, M • y = y)
    (hN : ¬ ∀ y : OnePoint K, N • y = y) (htM : M.val.trace = 0) (htN : N.val.trace = 0) :
    IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N) ↔ IsSquare (M.val.det / N.val.det) := by
  refine ⟨isSquare_of_isConj, fun ⟨k, hk⟩ => ?_⟩
  rw [← mem_center_iff_smul] at hM hN
  have hdN := N.det_ne_zero
  refine (isConj_mk_iff_scale hM hN).2 ⟨k, ?_, by rw [htM, htN, mul_zero], ?_⟩
  · rintro rfl; rw [mul_zero] at hk; exact div_ne_zero M.det_ne_zero hdN hk
  · rw [sq, ← hk, div_mul_cancel₀ _ hdN]

/-- `Statement:` over any field, for every `M` and `N`: their images in `PGL(2, K)` are conjugate iff both or neither act as the identity, `trace ^ 2 / det` agrees, and, if `M` has trace `0`, `det M / det N` is a square in `K`. -/
theorem isConj_mk_iff (M N : GL (Fin 2) K) :
    IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk N) ↔
      ((∀ y : OnePoint K, M • y = y) ↔ ∀ y : OnePoint K, N • y = y) ∧
      M.val.trace ^ 2 / M.val.det = N.val.trace ^ 2 / N.val.det ∧
      (M.val.trace = 0 → IsSquare (M.val.det / N.val.det)) := by
  have one : ∀ P : GL (Fin 2) K, (∀ y : OnePoint K, P • y = y) ↔ ProjGenLinGroup.mk P = 1 := fun P => by
    rw [← mem_center_iff_smul, ProjGenLinGroup.mk_eq_one]
  constructor
  · intro h
    refine ⟨?_, value_eq_of_isConj h, fun _ => isSquare_of_isConj h⟩
    rw [one, one]
    exact ⟨fun e => by rwa [e, isConj_one_right] at h, fun e => by rwa [e, isConj_one_left] at h⟩
  · rintro ⟨hi, hv, hs⟩
    by_cases hM : ∀ y : OnePoint K, M • y = y
    · rw [(one M).1 hM, (one N).1 (hi.1 hM)]
    · have hN := fun h => hM (hi.2 h)
      by_cases ht : M.val.trace = 0
      · refine (isConj_mk_iff_isSquare hM hN ht ?_).2 (hs ht)
        rw [ht, zero_pow two_ne_zero, zero_div, eq_comm, div_eq_zero_iff, or_iff_left N.det_ne_zero] at hv
        exact pow_eq_zero_iff two_ne_zero |>.1 hv
      · exact (isConj_mk_iff_value hM hN ht).2 hv

omit [DecidableEq K] in
/-- `Statement:` over any field, every element of `PGL(2, K)` is conjugate to its inverse. -/
theorem isConj_mk_inv (M : GL (Fin 2) K) :
    IsConj (ProjGenLinGroup.mk M) (ProjGenLinGroup.mk M)⁻¹ := by
  classical
  have hd := M.det_ne_zero
  have ed : (M⁻¹).val.det = M.val.det⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have et : (M⁻¹).val.trace = M.val.trace / M.val.det := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.trace_smul]
    simp [Matrix.trace_fin_two]; ring
  rw [← map_inv, isConj_mk_iff]
  refine ⟨⟨fun h y => inv_smul_eq_iff.2 (h y).symm, fun h y => (inv_smul_eq_iff.1 (h y)).symm⟩, ?_, fun _ => ⟨M.val.det, ?_⟩⟩
  · rw [et, ed]; field_simp
  · rw [ed, div_inv_eq_mul]

end Decide

/-! ## § IV. The classes of a given order -/

section Classes
variable (K : Type*) [Field K]

/-- `Statement:` the set of conjugacy classes of `PGL(2, K)` whose members have order `n`; `n = 0` stands for infinite order. -/
def classesOfOrder (n : ℕ) : Set (ConjClasses PGL(2, K)) :=
  ConjClasses.mk '' {g | orderOf g = n}

variable {K}

/-- `Statement:` the class of `g` is in `classesOfOrder K n` iff `g` has order `n`. -/
theorem mk_mem_classesOfOrder {n : ℕ} (g : PGL(2, K)) : ConjClasses.mk g ∈ classesOfOrder K n ↔ orderOf g = n := by
  refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
  rintro ⟨h, hh, e⟩
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
  rw [← hh]
  exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective h

/-- `Statement:` every class in `classesOfOrder K n` is the class of the image of some matrix of order `n` as a map. -/
theorem exists_rep_of_mem [DecidableEq K] {n : ℕ} {c : ConjClasses PGL(2, K)} (hc : c ∈ classesOfOrder K n) :
    ∃ M : GL (Fin 2) K, mapOrder M = n ∧ ConjClasses.mk (ProjGenLinGroup.mk M) = c := by
  obtain ⟨g, hg, rfl⟩ := hc
  obtain ⟨M, rfl⟩ := ProjGenLinGroup.mk_surjective g
  exact ⟨M, (orderOf_mk M).symm.trans hg, rfl⟩

/-- `Statement:` for `0 < n`, there is no class of order `n` iff `n` does not occur over `K` as the order of a Möbius map. -/
theorem classesOfOrder_eq_empty_iff [DecidableEq K] {n : ℕ} (hn : 0 < n) :
    classesOfOrder K n = ∅ ↔ n ∉ mobiusOrders K := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨-, M, hM⟩; exact h _ ((mk_mem_classesOfOrder (ProjGenLinGroup.mk M)).2 ((orderOf_mk M).trans hM))
  · intro h c hc
    obtain ⟨M, hM, -⟩ := exists_rep_of_mem hc
    exact h ⟨hn, M, hM⟩

/-- `Statement:` over any field there is exactly one class of order `1`. -/
theorem card_classesOfOrder_one : Nat.card (classesOfOrder K 1) = 1 := by
  have : classesOfOrder K 1 = {1} := by
    simp [classesOfOrder, orderOf_eq_one_iff, ConjClasses.one_eq_mk_one]
  rw [this, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- `Statement:` `trace ^ 2 / det`, as a function on `PGL(2, K)`. -/
def pglValue : PGL(2, K) → K :=
  Quotient.lift (s := QuotientGroup.leftRel (Subgroup.center (GL (Fin 2) K)))
    (fun M : GL (Fin 2) K => M.val.trace ^ 2 / M.val.det) fun M N h =>
      value_eq_of_isConj (by
        rw [show ProjGenLinGroup.mk M = ProjGenLinGroup.mk N from Quotient.sound h])

/-- `Statement:` `trace ^ 2 / det`, as a function on the conjugacy classes of `PGL(2, K)`. -/
def classValue : ConjClasses PGL(2, K) → K :=
  Quotient.lift (s := IsConj.setoid PGL(2, K)) pglValue fun g h e => by
    obtain ⟨M, rfl⟩ := ProjGenLinGroup.mk_surjective g
    obtain ⟨N, rfl⟩ := ProjGenLinGroup.mk_surjective h
    exact value_eq_of_isConj e

/-- `Statement:` `classValue` at the class of the image of `M` is `trace ^ 2 / det` of `M`. -/
theorem classValue_mk (M : GL (Fin 2) K) :
    classValue (ConjClasses.mk (ProjGenLinGroup.mk M)) = M.val.trace ^ 2 / M.val.det := rfl

/-- `Statement:` for `2 < n` with `n ≠ 0` in `K`, `trace ^ 2 / det` is a bijection from the classes of order `n` to the elements of `K` of the form `2 + z + z⁻¹`, `z` a primitive `n`-th root of unity in `AlgebraicClosure K`. -/
theorem bijOn_classValue {n : ℕ} (hn : 2 < n) (h0 : (n : K) ≠ 0) :
    Set.BijOn classValue (classesOfOrder K n) {v : K | ∃ z : AlgebraicClosure K, IsPrimitiveRoot z n ∧
      algebraMap K (AlgebraicClosure K) v = 2 + z + z⁻¹} := by
  classical
  refine ⟨fun c hc => ?_, fun c hc d hd e => ?_, fun v ⟨z, hz, hv⟩ => ?_⟩
  · obtain ⟨M, hM, rfl⟩ := exists_rep_of_mem hc
    exact (mapOrder_eq_iff hn.le h0 M).1 hM
  · obtain ⟨M, hM, rfl⟩ := exists_rep_of_mem hc
    obtain ⟨N, hN, rfl⟩ := exists_rep_of_mem hd
    have iM : ¬ ∀ y : OnePoint K, M • y = y := fun i => by rw [← mapOrder_eq_one_iff] at i; omega
    have iN : ¬ ∀ y : OnePoint K, N • y = y := fun i => by rw [← mapOrder_eq_one_iff] at i; omega
    have ht : M.val.trace ≠ 0 := fun t => by have := (mapOrder_two_iff M).2 ⟨t, iM⟩; omega
    exact ConjClasses.mk_eq_mk_iff_isConj.2 ((isConj_mk_iff_value iM iN ht).2 e)
  · have hx : algebraMap K (AlgebraicClosure K) (v - 2) = z + z⁻¹ := by
      rw [map_sub, hv, map_ofNat]; ring
    have h2 := sum_add_two_ne_zero (by omega) hz hx
    refine ⟨_, (mk_mem_classesOfOrder (ProjGenLinGroup.mk (sumMat (v - 2) h2))).2
      ((orderOf_mk _).trans (mapOrder_sumMat (by omega) hz hx)), ?_⟩
    rw [classValue_mk, (sumMat_trace_det _ h2).1, (sumMat_trace_det _ h2).2, sq, mul_div_cancel_right₀ _ h2]
    ring

end Classes

/-! ## § V. How many classes of order `n > 2` -/

section Count

/-- `Statement:` for nonzero `w`, `z` in a field, `w + w⁻¹ = z + z⁻¹` iff `w = z` or `w = z⁻¹`. -/
theorem add_inv_eq_iff {L : Type*} [Field L] {w z : L} (hw : w ≠ 0) (hz : z ≠ 0) :
    w + w⁻¹ = z + z⁻¹ ↔ w = z ∨ w = z⁻¹ := by
  constructor
  · intro h
    have h1 : (w - z) * (w * z - 1) = 0 := by
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 h2)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h2))
  · rintro (rfl | rfl)
    · rfl
    · rw [inv_inv, add_comm]

open Classical in
/-- `Statement:` in a field with a primitive `n`-th root of unity, `2 < n`, the primitive `n`-th roots of unity `z` give `φ n / 2` values `2 + z + z⁻¹`. -/
theorem card_image_value {L : Type*} [Field L] {n : ℕ} (hn : 2 < n) {z : L} (hz : IsPrimitiveRoot z n) :
    ((primitiveRoots n L).image fun w => 2 + w + w⁻¹).card = n.totient / 2 := by
  have h0 : 0 < n := by omega
  have key := Finset.card_eq_sum_card_image (fun w : L => 2 + w + w⁻¹) (primitiveRoots n L)
  rw [hz.card_primitiveRoots, Finset.sum_const_nat (m := 2)] at key
  · omega
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    have hw' := (mem_primitiveRoots h0).1 hw
    have w0 := hw'.ne_zero h0.ne'
    have hne : w ≠ w⁻¹ := fun e => by
      have : w ^ 2 = 1 := by rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ w0
      exact hw'.pow_ne_one_of_pos_of_lt two_ne_zero hn this
    rw [← Finset.card_pair hne]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, add_assoc, add_right_inj]
    constructor
    · rintro ⟨hu, e⟩
      exact (add_inv_eq_iff (((mem_primitiveRoots h0).1 hu).ne_zero h0.ne') w0).1 e
    · rintro (rfl | rfl)
      · exact ⟨hw, rfl⟩
      · exact ⟨(mem_primitiveRoots h0).2 hw'.inv, by rw [inv_inv, add_comm]⟩

variable {K : Type*} [Field K]

/-- `Statement:` for `2 < n` with `n ≠ 0` in `K`, if `n` occurs over `K` there are exactly `φ n / 2` classes of order `n`. -/
theorem card_classesOfOrder_of_mem [DecidableEq K] {n : ℕ} (hn : 2 < n) (h0 : (n : K) ≠ 0)
    (h : n ∈ mobiusOrders K) : Nat.card (classesOfOrder K n) = n.totient / 2 := by
  classical
  obtain ⟨z, hz⟩ := exists_root h0
  have hp : 0 < n := by omega
  rw [Nat.card_congr (bijOn_classValue hn h0).equiv, Nat.card_coe_set_eq, ← card_image_value hn hz,
    ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (algebraMap K (AlgebraicClosure K)).injective]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.mem_coe, mem_primitiveRoots hp]
  constructor
  · rintro ⟨x, ⟨w, hw, e⟩, rfl⟩; exact ⟨w, hw, e.symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx⟩ := (mem_mobiusOrders_iff_forall h0).1 h w hw
    have e : algebraMap K (AlgebraicClosure K) (x + 2) = 2 + w + w⁻¹ := by
      rw [map_add, hx, map_ofNat]; ring
    exact ⟨x + 2, ⟨w, hw, e⟩, e⟩

/-- `Statement:` in odd prime characteristic `p`, a matrix of order `p` as a map has nonzero trace and `trace ^ 2 / det = 4`. -/
theorem value_of_order_char [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p] (h2 : p ≠ 2) {M : GL (Fin 2) K}
    (h : mapOrder M = p) : M.val.trace ≠ 0 ∧ M.val.trace ^ 2 / M.val.det = 4 := by
  have pp : p.Prime := Fact.out
  have hv : M.val.trace ^ 2 / M.val.det = 4 := by
    obtain ⟨l, m, ht, hd⟩ := exists_eigenvalues (AlgebraicClosure K) M
    have hlm : l = m := by
      by_contra hne
      rw [mapOrder_of_ne M ht hd hne] at h
      exact no_root_of_char p pp.pos dvd_rfl (l / m) (h ▸ IsPrimitiveRoot.orderOf _)
    rw [div_eq_iff M.det_ne_zero]
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [map_pow, map_mul, map_ofNat, ← ht, ← hd, hlm]; ring
  refine ⟨fun t => ?_, hv⟩
  have i : ¬ ∀ y : OnePoint K, M • y = y := fun i => by
    rw [← mapOrder_eq_one_iff, h] at i; exact pp.one_lt.ne' i
  exact h2 (h.symm.trans ((mapOrder_two_iff M).2 ⟨t, i⟩))

/-- `Statement:` in odd prime characteristic `p`, the only class of order `p` is that of `x ↦ x + 1`. -/
theorem classesOfOrder_char (p : ℕ) [Fact p.Prime] [CharP K p] (h2 : p ≠ 2) :
    classesOfOrder K p = {ConjClasses.mk (ProjGenLinGroup.mk shift)} := by
  classical
  have i : ∀ M : GL (Fin 2) K, mapOrder M = p → ¬ ∀ y : OnePoint K, M • y = y := fun M h e => by
    rw [← mapOrder_eq_one_iff, h] at e; exact (Fact.out : p.Prime).one_lt.ne' e
  have hs := mapOrder_shift (K := K) p
  refine Set.eq_singleton_iff_unique_mem.2 ⟨(mk_mem_classesOfOrder _).2 ((orderOf_mk _).trans hs), fun c hc => ?_⟩
  obtain ⟨M, hM, rfl⟩ := exists_rep_of_mem hc
  have a := value_of_order_char p h2 hM
  exact ConjClasses.mk_eq_mk_iff_isConj.2 ((isConj_mk_iff_value (i M hM) (i _ hs) a.1).2
    (a.2.trans (value_of_order_char p h2 hs).2.symm))

/-- `Statement:` in odd prime characteristic `p`, there is exactly one class of order `p`. -/
theorem card_classesOfOrder_char (p : ℕ) [Fact p.Prime] [CharP K p] (h2 : p ≠ 2) :
    Nat.card (classesOfOrder K p) = 1 := by
  rw [classesOfOrder_char p h2, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- `Statement:` over any field, for every `n > 2` other than the characteristic: `φ n / 2` classes of order `n` if `n` occurs over `K`, and none if it does not. -/
theorem card_classesOfOrder [DecidableEq K] {n : ℕ} (hn : 2 < n) (hc : n ≠ ringChar K) :
    (n ∈ mobiusOrders K → Nat.card (classesOfOrder K n) = n.totient / 2) ∧
      (n ∉ mobiusOrders K → classesOfOrder K n = ∅) := by
  refine ⟨fun h => card_classesOfOrder_of_mem hn (fun e => ?_) h, (classesOfOrder_eq_empty_iff (by omega)).2⟩
  have hd := (ringChar.spec K n).1 e
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    exact not_mem_of_char (ringChar K) hd hc h
  · rw [hp, zero_dvd_iff] at hd; omega

/-- `Statement:` over any field, for every `n > 2`, the set of classes of order `n` is finite. -/
theorem finite_classesOfOrder {n : ℕ} (hn : 2 < n) : (classesOfOrder K n).Finite := by
  classical
  by_cases hc : n = ringChar K
  · have hp : n.Prime := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
      · rwa [hc]
      · omega
    have : Fact n.Prime := ⟨hp⟩
    have : CharP K n := hc ▸ ringChar.charP K
    rw [classesOfOrder_char n (by omega)]
    exact Set.finite_singleton _
  · by_cases h : n ∈ mobiusOrders K
    · refine Set.finite_of_ncard_pos ?_
      rw [← Nat.card_coe_set_eq, (card_classesOfOrder hn hc).1 h]
      have := Nat.totient_even hn
      have := Nat.totient_pos.2 (show 0 < n by omega)
      obtain ⟨k, hk⟩ := Nat.totient_even hn
      omega
    · rw [(card_classesOfOrder hn hc).2 h]; exact Set.finite_empty

end Count

/-! ## § VI. The classes of order 2 -/

section Two
variable {K : Type*} [Field K]

/-- `Statement:` the determinant modulo squares, a homomorphism from `PGL(2, K)` to `Kˣ` modulo squares. -/
def detClass : PGL(2, K) →* Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range :=
  ProjGenLinGroup.lift ((QuotientGroup.mk' _).comp Matrix.GeneralLinearGroup.det) <| by
    ext u
    refine (QuotientGroup.eq_one_iff _).2 ⟨u, ?_⟩
    ext; simp [sq]

/-- `Statement:` `detClass`, as a function on the conjugacy classes of `PGL(2, K)`. -/
def classDet : ConjClasses PGL(2, K) → Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range :=
  Quotient.lift (s := IsConj.setoid PGL(2, K)) detClass fun g h e => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 e
    rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]

/-- `Statement:` `classDet` at the class of the image of `M` is the determinant of `M` modulo squares. -/
theorem classDet_mk (M : GL (Fin 2) K) : classDet (ConjClasses.mk (ProjGenLinGroup.mk M)) =
    QuotientGroup.mk (Matrix.GeneralLinearGroup.det M) := rfl

/-- `Statement:` the determinants of `M` and `N` agree modulo squares iff `det M / det N` is a square in `K`. -/
theorem detClass_eq_iff (M N : GL (Fin 2) K) :
    (QuotientGroup.mk (Matrix.GeneralLinearGroup.det M) : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) =
      QuotientGroup.mk (Matrix.GeneralLinearGroup.det N) ↔ IsSquare (M.val.det / N.val.det) := by
  rw [eq_comm, QuotientGroup.eq]
  have e : (((Matrix.GeneralLinearGroup.det N)⁻¹ * Matrix.GeneralLinearGroup.det M : Kˣ) : K) =
      M.val.det / N.val.det := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_comm, ← div_eq_mul_inv]; rfl
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← e, ← hk]; simp [sq]⟩
  · rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [mul_zero] at hk; exact div_ne_zero M.det_ne_zero N.det_ne_zero hk
    exact ⟨Units.mk0 k hk0, Units.ext (by rw [e, hk]; simp [sq])⟩

/-- `Statement:` `invMat i` has trace `0` and determinant `-i`. -/
theorem invMat_trace_det {i : K} (hi : i ≠ 0) : (invMat i hi).val.trace = 0 ∧ (invMat i hi).val.det = -i := by
  simp [invMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- `Statement:` over any field, of any characteristic, the determinant modulo squares is a bijection from the classes of order `2` to `Kˣ` modulo squares. -/
theorem bijOn_classDet : Set.BijOn classDet (classesOfOrder K 2) Set.univ := by
  classical
  refine ⟨fun _ _ => Set.mem_univ _, fun c hc d hd e => ?_, fun u _ => ?_⟩
  · obtain ⟨M, hM, rfl⟩ := exists_rep_of_mem hc
    obtain ⟨N, hN, rfl⟩ := exists_rep_of_mem hd
    obtain ⟨tM, iM⟩ := (mapOrder_two_iff M).1 hM
    obtain ⟨tN, iN⟩ := (mapOrder_two_iff N).1 hN
    rw [classDet_mk, classDet_mk, detClass_eq_iff] at e
    exact ConjClasses.mk_eq_mk_iff_isConj.2 ((isConj_mk_iff_isSquare iM iN tM tN).2 e)
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    have h0 : -(u : K) ≠ 0 := neg_ne_zero.2 u.ne_zero
    refine ⟨_, (mk_mem_classesOfOrder (ProjGenLinGroup.mk (invMat _ h0))).2 ((orderOf_mk _).trans (mapOrder_invMat h0)), ?_⟩
    rw [classDet_mk]
    congr 1
    exact Units.ext ((invMat_trace_det h0).2.trans (neg_neg _))

/-- `Statement:` over any field, the classes of order `2` correspond one to one to `Kˣ` modulo squares, through `classDet`. -/
noncomputable def classesTwoEquiv : classesOfOrder K 2 ≃ Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range :=
  bijOn_classDet.equiv.trans (Equiv.Set.univ _)

/-- `Statement:` over any field, the number of classes of order `2` is the index of the squares in `Kˣ`; both are recorded as `0` when infinite. -/
theorem card_classesOfOrder_two :
    Nat.card (classesOfOrder K 2) = (powMonoidHom 2 : Kˣ →* Kˣ).range.index :=
  Nat.card_congr classesTwoEquiv

/-- `Statement:` over a finite field of characteristic other than `2` there are exactly two classes of order `2`. -/
theorem card_classesOfOrder_two_of_odd [Finite K] (h : ringChar K ≠ 2) : Nat.card (classesOfOrder K 2) = 2 := by
  have := Fintype.ofFinite K
  rw [card_classesOfOrder_two, IsCyclic.index_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card]
  have h2 := FiniteField.odd_card_of_char_ne_two h
  exact Nat.gcd_eq_right (by omega)

/-- `Statement:` over a field in which every element is a square there is exactly one class of order `2`. -/
theorem card_classesOfOrder_two_of_isSquare (h : ∀ x : K, IsSquare x) : Nat.card (classesOfOrder K 2) = 1 := by
  rw [card_classesOfOrder_two, Subgroup.index_eq_one, Subgroup.eq_top_iff']
  intro u
  obtain ⟨k, hk⟩ := h u
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact u.ne_zero hk
  exact ⟨Units.mk0 k hk0, Units.ext (by rw [hk]; simp [sq])⟩

/-- `Statement:` over a finite field of characteristic `2` there is exactly one class of order `2`. -/
theorem card_classesOfOrder_two_of_even [Finite K] (h : ringChar K = 2) : Nat.card (classesOfOrder K 2) = 1 :=
  card_classesOfOrder_two_of_isSquare (FiniteField.isSquare_of_char_two h)

/-- `Statement:` over `ZMod 2` there is exactly one class of order `2`. -/
theorem card_classesOfOrder_two_zmod_two : Nat.card (classesOfOrder (ZMod 2) 2) = 1 :=
  card_classesOfOrder_two_of_even (ZMod.ringChar_zmod_n 2)

end Two

/-! ## § VII. The counts over `ZMod p` and over `ℚ_[p]` -/

section Tables
variable (p : ℕ) [Fact p.Prime]

/-- `Statement:` `PGL(2, ZMod p)` has finitely many conjugacy classes, for `p` prime. -/
theorem finite_conjClasses_zmod : Finite (ConjClasses PGL(2, ZMod p)) := by
  have : Finite PGL(2, ZMod p) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  exact Finite.of_surjective _ ConjClasses.mk_surjective

/-- `Statement:` for `p` an odd prime and every `n`, the number of classes of order `n` over `ZMod p`: one for `n = 1`, two for `n = 2`, one for `n = p`, `φ n / 2` for any other divisor `n` of `p - 1` or of `p + 1`, and none for the rest. -/
theorem card_classesOfOrder_zmod (h2 : p ≠ 2) (n : ℕ) : Nat.card (classesOfOrder (ZMod p) n) =
    if n = 1 then 1 else if n = 2 then 2 else if n = p then 1
    else if n ∣ p - 1 ∨ n ∣ p + 1 then n.totient / 2 else 0 := by
  have pp : p.Prime := Fact.out
  have hr : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  split_ifs with h1 h2' hp hd
  · rw [h1]; exact card_classesOfOrder_one
  · rw [h2']; exact card_classesOfOrder_two_of_odd (by rwa [hr])
  · rw [hp]; exact card_classesOfOrder_char p h2
  · have h0 : n ≠ 0 := by
      rintro rfl
      have := pp.two_le
      rcases hd with hd | hd <;> rw [zero_dvd_iff] at hd <;> omega
    exact (card_classesOfOrder (by omega) (by rwa [hr])).1 (by rw [mobiusOrders_zmod]; exact Or.inr hd)
  · rcases Nat.eq_zero_or_pos n with rfl | h0
    · have : Finite PGL(2, ZMod p) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
      have e : classesOfOrder (ZMod p) 0 = ∅ := by
        simp [classesOfOrder, orderOf_eq_zero_iff, isOfFinOrder_of_finite]
      rw [e]; simp
    · rw [(classesOfOrder_eq_empty_iff h0).2 (by
        rw [mobiusOrders_zmod]; rintro (h | h); exacts [hp h, hd h])]
      simp

open Classical in
/-- `Statement:` for every prime `p` and every `n > 2`, over `ℚ_[p]`: `φ n / 2` classes of order `n` if `n` occurs, and none if it does not. -/
theorem card_classesOfOrder_padic {n : ℕ} (hn : 2 < n) :
    (n ∈ mobiusOrders ℚ_[p] → Nat.card (classesOfOrder ℚ_[p] n) = n.totient / 2) ∧
      (n ∉ mobiusOrders ℚ_[p] → classesOfOrder ℚ_[p] n = ∅) :=
  card_classesOfOrder hn (by rw [ringChar.eq_zero]; omega)

/-- `Statement:` for `p` prime with `5 ≤ p` and every `n > 2`, the number of classes of order `n` over `ℚ_[p]` is `φ n / 2` if `n` divides `p - 1` or `p + 1`, and `0` if not. -/
theorem card_classesOfOrder_padic_of_five_le (h5 : 5 ≤ p) {n : ℕ} (hn : 2 < n) :
    Nat.card (classesOfOrder ℚ_[p] n) = if n ∣ p - 1 ∨ n ∣ p + 1 then n.totient / 2 else 0 := by
  classical
  have h := card_classesOfOrder_padic p hn
  rw [mobiusOrders_padic p h5] at h
  split_ifs with hd
  · exact h.1 hd
  · rw [h.2 hd]; simp

/-- `Statement:` for every prime `p` and every `n > 2` with `p ∤ n`, there are as many classes of order `n` over `ℚ_[p]` as over `ZMod p`. -/
theorem card_padic_eq_card_zmod {n : ℕ} (hn : 2 < n) (hp : ¬ p ∣ n) :
    Nat.card (classesOfOrder ℚ_[p] n) = Nat.card (classesOfOrder (ZMod p) n) := by
  classical
  have h := card_classesOfOrder_padic p hn
  have h' := card_classesOfOrder (K := ZMod p) hn (by rw [ZMod.ringChar_zmod_n]; rintro rfl; exact hp dvd_rfl)
  rw [mem_padic_iff_mem_zmod p hp] at h
  by_cases hm : n ∈ mobiusOrders (ZMod p)
  · rw [h.1 hm, h'.1 hm]
  · rw [h.2 hm, h'.2 hm]; simp

end Tables

/-! ## § VIII. CONTROLS: what fails when a hypothesis is dropped, and one table computed -/

section Controls

/-- `Statement:` for `a * b ≠ 0`, the diagonal matrix with entries `a`, `b` in `GL (Fin 2) K`. -/
def diagMat {K : Type*} [Field K] (a b : K) (h : a * b ≠ 0) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, b] (by simpa [Matrix.det_fin_two_of] using h)

/-- `Statement:` `diagMat a b` has trace `a + b` and determinant `a * b`, and acts as the identity iff `a = b`. -/
theorem diagMat_facts {K : Type*} [Field K] [DecidableEq K] (a b : K) (h : a * b ≠ 0) :
    (diagMat a b h).val.trace = a + b ∧ (diagMat a b h).val.det = a * b ∧
      ((∀ y : OnePoint K, diagMat a b h • y = y) ↔ a = b) := by
  rw [acts_trivially_iff]
  simp [diagMat, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two, eq_comm]

/-- `Statement:` over any field, `shift` has trace `2` and determinant `1`, and does not act as the identity. -/
theorem shift_facts {K : Type*} [Field K] [DecidableEq K] : (shift : GL (Fin 2) K).val.trace = 2 ∧
    (shift : GL (Fin 2) K).val.det = 1 ∧ ¬ ∀ y : OnePoint K, (shift : GL (Fin 2) K) • y = y := by
  rw [acts_trivially_iff]
  simp [shift, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two, one_add_one_eq_two]

/-- `Statement:` `invMat i` does not act as the identity. -/
theorem invMat_not_trivial {K : Type*} [Field K] [DecidableEq K] {i : K} (hi : i ≠ 0) :
    ¬ ∀ y : OnePoint K, invMat i hi • y = y := ((mapOrder_two_iff _).1 (mapOrder_invMat hi)).2

/-- `Statement:` CONTROL for `isConj_iff_trace_det` without "outside the centre": over any field, the identity matrix and `shift` have the same trace and determinant and are not conjugate. -/
example {K : Type*} [Field K] : (1 : GL (Fin 2) K).val.trace = (shift : GL (Fin 2) K).val.trace ∧
    (1 : GL (Fin 2) K).val.det = (shift : GL (Fin 2) K).val.det ∧ ¬ IsConj (1 : GL (Fin 2) K) shift := by
  classical
  obtain ⟨t, d, i⟩ := shift_facts (K := K)
  refine ⟨by rw [t]; simp, by rw [d]; simp, fun h => i fun y => ?_⟩
  rw [isConj_one_right.1 h, one_smul]

/-- `Statement:` CONTROL for `isConj_mk_iff_value` without nonzero trace: over `ZMod 3`, `x ↦ 1 / x` and `x ↦ -1 / x` both have trace `0`, so value `0`, neither is the identity, and they are not conjugate. -/
theorem value_control_trace : (¬ ∀ y : OnePoint (ZMod 3), invMat (1 : ZMod 3) (by decide) • y = y) ∧
    (¬ ∀ y : OnePoint (ZMod 3), invMat (-1 : ZMod 3) (by decide) • y = y) ∧
    (invMat (1 : ZMod 3) (by decide)).val.trace = 0 ∧ (invMat (-1 : ZMod 3) (by decide)).val.trace = 0 ∧
    ¬ IsConj (ProjGenLinGroup.mk (invMat (1 : ZMod 3) (by decide))) (ProjGenLinGroup.mk (invMat (-1 : ZMod 3) (by decide))) := by
  have a : (1 : ZMod 3) ≠ 0 := by decide
  have b : (-1 : ZMod 3) ≠ 0 := by decide
  refine ⟨invMat_not_trivial a, invMat_not_trivial b, (invMat_trace_det a).1, (invMat_trace_det b).1, fun h => ?_⟩
  have := isSquare_of_isConj h
  rw [(invMat_trace_det a).2, (invMat_trace_det b).2] at this
  rw [show (-1 : ZMod 3) / -(-1) = -1 by rw [neg_neg, div_one]] at this
  revert this; decide

/-- `Statement:` CONTROL for `isConj_mk_iff_value` without "not the identity": over any field, the identity matrix and `shift` both have value `4`, nonzero trace when `2 ≠ 0`, and are not conjugate in `PGL(2, K)`. -/
theorem value_control_identity {K : Type*} [Field K] :
    (1 : GL (Fin 2) K).val.trace ^ 2 / (1 : GL (Fin 2) K).val.det = 4 ∧
    (shift : GL (Fin 2) K).val.trace ^ 2 / (shift : GL (Fin 2) K).val.det = 4 ∧
    ((2 : K) ≠ 0 → (1 : GL (Fin 2) K).val.trace ≠ 0 ∧ (shift : GL (Fin 2) K).val.trace ≠ 0) ∧
    ¬ IsConj (ProjGenLinGroup.mk (1 : GL (Fin 2) K)) (ProjGenLinGroup.mk shift) := by
  classical
  obtain ⟨t, d, i⟩ := shift_facts (K := K)
  have t1 : (1 : GL (Fin 2) K).val.trace = 2 := by simp
  refine ⟨by rw [t1]; norm_num, by rw [t, d]; norm_num, fun h => ⟨by rwa [t1], by rwa [t]⟩, fun h => i ?_⟩
  exact ((isConj_mk_iff _ _).1 h).1.1 fun y => one_smul _ y

/-- `Statement:` CONTROL for `exists_cyclic` and `isConj_compMat` without "outside the centre": over any field, no vector is independent of its image under the identity matrix, which is not conjugate to `compMat` of its trace and determinant. -/
example {K : Type*} [Field K] : (∀ a b : K, a * ((1 : GL (Fin 2) K) 1 0 * a + (1 : GL (Fin 2) K) 1 1 * b) -
      ((1 : GL (Fin 2) K) 0 0 * a + (1 : GL (Fin 2) K) 0 1 * b) * b = 0) ∧
    ¬ IsConj (1 : GL (Fin 2) K) (compMat (1 : GL (Fin 2) K).val.trace (1 : GL (Fin 2) K).val.det (1 : GL (Fin 2) K).det_ne_zero) := by
  refine ⟨fun a b => by simp, fun h => ?_⟩
  have := congrArg (fun M : GL (Fin 2) K => M 1 0) (isConj_one_right.1 h)
  simp [compMat, Matrix.GeneralLinearGroup.mkOfDetNeZero] at this

/-- `Statement:` CONTROL for `isConj_mk_iff_scale` without "outside the centre": over any field, the identity matrix and `shift` satisfy the right side with `k = 1`, and are not conjugate in `PGL(2, K)`. -/
example {K : Type*} [Field K] : (∃ k : K, k ≠ 0 ∧ (1 : GL (Fin 2) K).val.trace = k * (shift : GL (Fin 2) K).val.trace ∧
      (1 : GL (Fin 2) K).val.det = k ^ 2 * (shift : GL (Fin 2) K).val.det) ∧
    ¬ IsConj (ProjGenLinGroup.mk (1 : GL (Fin 2) K)) (ProjGenLinGroup.mk shift) := by
  classical
  obtain ⟨t, d, -⟩ := shift_facts (K := K)
  exact ⟨⟨1, one_ne_zero, by rw [t]; simp, by rw [d]; simp⟩, value_control_identity.2.2.2⟩

/-- `Statement:` CONTROL for `isConj_mk_inv` in `GL (Fin 2) K` in place of `PGL(2, K)`: some matrix over `ℚ` is not conjugate there to its inverse. -/
example : ∃ M : GL (Fin 2) ℚ, ¬ IsConj M M⁻¹ := by
  obtain ⟨t, d, -⟩ := diagMat_facts (2 : ℚ) 1 (by norm_num)
  refine ⟨diagMat (2 : ℚ) 1 (by norm_num), fun h => ?_⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have e : (diagMat (2 : ℚ) 1 (by norm_num)).val.det = ((diagMat (2 : ℚ) 1 (by norm_num))⁻¹).val.det := by
    rw [← hc]; exact (Matrix.det_units_conj c _).symm
  rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, d] at e
  norm_num at e

/-- `Statement:` CONTROL for `value_of_order_char` at `p = 2`: over `ZMod 2`, `x ↦ 1 / x` has order `2` and trace `0`. -/
example : mapOrder (invMat (1 : ZMod 2) one_ne_zero) = 2 ∧ (invMat (1 : ZMod 2) one_ne_zero).val.trace = 0 :=
  ⟨mapOrder_invMat _, (invMat_trace_det _).1⟩

/-- `Statement:` CONTROL for `card_classesOfOrder_of_mem` without `n` occurring: over `ℚ` there is no class of order `5`, while `φ 5 / 2 = 2`. -/
example : Nat.card (classesOfOrder ℚ 5) = 0 ∧ Nat.totient 5 / 2 = 2 := by
  refine ⟨?_, by decide⟩
  rw [(classesOfOrder_eq_empty_iff (by norm_num)).2 (by rw [mobiusOrders_rat]; simp)]; simp

/-- `Statement:` CONTROL for `isConj_mk_iff_isSquare` without trace `0`: over `ℚ`, `diag(1, 4)` and `diag(1, 9)` are not the identity as maps, their determinants have a square ratio, and they are not conjugate. -/
theorem square_control_trace : (¬ ∀ y : OnePoint ℚ, diagMat (1 : ℚ) 4 (by norm_num) • y = y) ∧
    (¬ ∀ y : OnePoint ℚ, diagMat (1 : ℚ) 9 (by norm_num) • y = y) ∧
    IsSquare ((diagMat (1 : ℚ) 4 (by norm_num)).val.det / (diagMat (1 : ℚ) 9 (by norm_num)).val.det) ∧
    ¬ IsConj (ProjGenLinGroup.mk (diagMat (1 : ℚ) 4 (by norm_num))) (ProjGenLinGroup.mk (diagMat (1 : ℚ) 9 (by norm_num))) := by
  obtain ⟨t, d, i⟩ := diagMat_facts (1 : ℚ) 4 (by norm_num)
  obtain ⟨t', d', i'⟩ := diagMat_facts (1 : ℚ) 9 (by norm_num)
  refine ⟨by rw [i]; norm_num, by rw [i']; norm_num, ⟨2 / 3, by rw [d, d']; norm_num⟩, fun h => ?_⟩
  have := value_eq_of_isConj h
  rw [t, d, t', d'] at this
  norm_num at this

/-- `Statement:` CONTROL for `isConj_mk_iff_isSquare` with trace `0` asked of one matrix only: over `ℚ`, `x ↦ -1 / x` has trace `0`, its determinant and that of `shift` have ratio `1`, and they are not conjugate. -/
example : (invMat (-1 : ℚ) (by norm_num)).val.trace = 0 ∧
    IsSquare ((invMat (-1 : ℚ) (by norm_num)).val.det / (shift : GL (Fin 2) ℚ).val.det) ∧
    ¬ IsConj (ProjGenLinGroup.mk (invMat (-1 : ℚ) (by norm_num))) (ProjGenLinGroup.mk shift) := by
  obtain ⟨t, d, -⟩ := shift_facts (K := ℚ)
  have e := invMat_trace_det (show (-1 : ℚ) ≠ 0 by norm_num)
  refine ⟨e.1, ⟨1, by rw [e.2, d]; norm_num⟩, fun h => ?_⟩
  have := value_eq_of_isConj h
  rw [e.1, t, d] at this
  norm_num at this

/-- `Statement:` CONTROL for `isConj_mk_iff_isSquare` without "not the identity": when `2 = 0`, the identity matrix and `x ↦ 1 / x` have trace `0` and determinants with a square ratio, and are not conjugate. -/
example {K : Type*} [Field K] (h2 : (2 : K) = 0) : (1 : GL (Fin 2) K).val.trace = 0 ∧
    (invMat (1 : K) one_ne_zero).val.trace = 0 ∧
    IsSquare ((1 : GL (Fin 2) K).val.det / (invMat (1 : K) one_ne_zero).val.det) ∧
    ¬ IsConj (ProjGenLinGroup.mk (1 : GL (Fin 2) K)) (ProjGenLinGroup.mk (invMat (1 : K) one_ne_zero)) := by
  classical
  have e := invMat_trace_det (one_ne_zero (α := K))
  refine ⟨by simpa using h2, e.1, ⟨1, ?_⟩, fun h => ?_⟩
  · rw [e.2, show (-1 : K) = 1 by linear_combination -h2]; simp
  · exact invMat_not_trivial one_ne_zero (((isConj_mk_iff _ _).1 h).1.1 fun y => one_smul _ y)

/-- `Statement:` CONTROL for `classesOfOrder_eq_empty_iff` at `n = 0`: over `ℚ` there is a class of infinite order, and `0` is not in `mobiusOrders ℚ`. -/
example : classesOfOrder ℚ 0 ≠ ∅ ∧ 0 ∉ mobiusOrders ℚ :=
  ⟨fun h => Set.eq_empty_iff_forall_notMem.1 h _
    ((mk_mem_classesOfOrder (ProjGenLinGroup.mk shift)).2 ((orderOf_mk _).trans (mapOrder_shift 0))),
    fun h => lt_irrefl _ h.1⟩

/-- `Statement:` `5` is prime, as an instance local to this file. -/
local instance mcFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `Statement:` `7` is prime, as an instance local to this file. -/
local instance mcFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `Statement:` CONTROL for `card_classesOfOrder` at the characteristic, and for `card_classesOfOrder_of_mem` and `bijOn_classValue` without `n ≠ 0` in `K`: over `ZMod 5`, order `5` occurs and has one class, while `φ 5 / 2 = 2` and no `v` is `2 + z + z⁻¹` for a primitive fifth root of unity `z`. -/
theorem count_control_char : 5 ∈ mobiusOrders (ZMod 5) ∧ Nat.card (classesOfOrder (ZMod 5) 5) = 1 ∧
    Nat.totient 5 / 2 = 2 ∧ {v : ZMod 5 | ∃ z : AlgebraicClosure (ZMod 5), IsPrimitiveRoot z 5 ∧
      algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)) v = 2 + z + z⁻¹} = ∅ :=
  ⟨char_mem_mobiusOrders 5, card_classesOfOrder_char 5 (by norm_num), by decide,
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨z, hz, _⟩ => no_root_of_char 5 (by norm_num) dvd_rfl z hz⟩

/-- `Statement:` CONTROL for `card_classesOfOrder` without `n > 2`: over `ZMod 7` orders `1` and `2` occur, with one and two classes, while `φ 1 / 2` and `φ 2 / 2` are `0`. -/
theorem count_control_two : (1 ∈ mobiusOrders (ZMod 7) ∧ Nat.card (classesOfOrder (ZMod 7) 1) = 1 ∧ Nat.totient 1 / 2 = 0) ∧
    2 ∈ mobiusOrders (ZMod 7) ∧ Nat.card (classesOfOrder (ZMod 7) 2) = 2 ∧ Nat.totient 2 / 2 = 0 :=
  ⟨⟨one_mem_mobiusOrders, card_classesOfOrder_one, by decide⟩, two_mem_mobiusOrders,
    card_classesOfOrder_two_of_odd (by rw [ZMod.ringChar_zmod_n]; norm_num), by decide⟩

/-- `Statement:` CONTROL for `bijOn_classValue` at `n = 2`: over `ZMod 7`, `trace ^ 2 / det` is not one to one on the classes of order `2`. -/
example : ¬ Set.InjOn classValue (classesOfOrder (ZMod 7) 2) := fun h => by
  have hv : ∀ c ∈ classesOfOrder (ZMod 7) 2, classValue c = 0 := fun c hc => by
    obtain ⟨M, hM, rfl⟩ := exists_rep_of_mem hc
    rw [classValue_mk, ((mapOrder_two_iff M).1 hM).1]; simp
  have h1 : (classesOfOrder (ZMod 7) 2).ncard ≤ 1 := by
    have := finite_conjClasses_zmod 7
    exact Set.ncard_le_one_iff_subsingleton.2 fun c hc d hd => h hc hd (by rw [hv c hc, hv d hd])
  rw [← Nat.card_coe_set_eq, count_control_two.2.2.1] at h1
  omega

/-- `Statement:` CONTROL for `add_inv_eq_iff` without `z ≠ 0`: in `ZMod 5`, `2 + 2⁻¹ = 0` and Lean's `0⁻¹ = 0` gives `0 + 0⁻¹ = 0`, while `2` is neither `0` nor `0⁻¹`. -/
example : (2 : ZMod 5) + 2⁻¹ = 0 + 0⁻¹ ∧ ¬ ((2 : ZMod 5) = 0 ∨ (2 : ZMod 5) = 0⁻¹) := by
  have e : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  rw [e, _root_.inv_zero]; decide

/-- `Statement:` CONTROL for `card_image_value` at `n = 2`: in `ℚ`, `-1` is a primitive second root of unity, so there is a value, while `φ 2 / 2 = 0`. -/
example : IsPrimitiveRoot (-1 : ℚ) 2 ∧ ((primitiveRoots 2 ℚ).image fun w => 2 + w + w⁻¹).card ≠ Nat.totient 2 / 2 := by
  have h : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  refine ⟨h, ?_⟩
  rw [show Nat.totient 2 / 2 = 0 by decide, Finset.card_ne_zero, Finset.image_nonempty]
  exact ⟨-1, (mem_primitiveRoots two_pos).2 h⟩

/-- `Statement:` CONTROL for `finite_classesOfOrder` without `n > 2`, and for `card_classesOfOrder_two_of_odd` without a finite field: over `ℚ` there are infinitely many classes of order `2`, and `Nat.card` records `0`. -/
theorem infinite_classesOfOrder_two_rat : (classesOfOrder ℚ 2).Infinite ∧ Nat.card (classesOfOrder ℚ 2) = 0 := by
  have h : (classesOfOrder ℚ 2).Infinite := by
    have ne : ∀ q : Nat.Primes, (q : ℚ) ≠ 0 := fun q => Nat.cast_ne_zero.2 q.2.ne_zero
    refine Set.infinite_of_injective_forall_mem
      (f := fun q : Nat.Primes => ConjClasses.mk (ProjGenLinGroup.mk (invMat (q : ℚ) (ne q)))) ?_
      fun q => (mk_mem_classesOfOrder _).2 ((orderOf_mk _).trans (mapOrder_invMat (ne q)))
    intro q r e
    obtain ⟨k, hk⟩ := isSquare_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 e)
    rw [(invMat_trace_det (ne q)).2, (invMat_trace_det (ne r)).2, neg_div_neg_eq, div_eq_iff (ne r)] at hk
    have hs : IsSquare (((q * r : ℕ)) : ℚ) := ⟨k * r, by push_cast; rw [hk]; ring⟩
    obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.1 hs
    have hqm : (q : ℕ) ∣ m := by
      rcases q.2.dvd_mul.1 (hm ▸ Dvd.intro _ rfl : (q : ℕ) ∣ m * m) with h | h <;> exact h
    obtain ⟨s, rfl⟩ := hqm
    have hqr : (q : ℕ) ∣ r := ⟨s * s, Nat.eq_of_mul_eq_mul_left q.2.pos (by rw [hm]; ring)⟩
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 r.2).1 hqr)
  exact ⟨h, by rw [Nat.card_coe_set_eq, h.ncard]⟩

/-- `Statement:` CONTROL for `card_classesOfOrder_two_of_even` without a finite field, and for `card_classesOfOrder_char` at `p = 2`: over `RatFunc (ZMod 2)`, of characteristic `2`, `x ↦ X / x` and `x ↦ 1 / x` have order `2` and are not conjugate, so there is not exactly one class of order `2`. -/
theorem ratFunc_control : orderOf (ProjGenLinGroup.mk (invMat (RatFunc.X : RatFunc (ZMod 2)) RatFunc.X_ne_zero)) = 2 ∧
    orderOf (ProjGenLinGroup.mk (invMat (1 : RatFunc (ZMod 2)) one_ne_zero)) = 2 ∧
    ¬ IsConj (ProjGenLinGroup.mk (invMat (RatFunc.X : RatFunc (ZMod 2)) RatFunc.X_ne_zero))
      (ProjGenLinGroup.mk (invMat (1 : RatFunc (ZMod 2)) one_ne_zero)) ∧
    Nat.card (classesOfOrder (RatFunc (ZMod 2)) 2) ≠ 1 := by
  classical
  have hX : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
  have a := (orderOf_mk _).trans (mapOrder_invMat hX)
  have b := (orderOf_mk _).trans (mapOrder_invMat (one_ne_zero (α := RatFunc (ZMod 2))))
  have hn : ¬ IsConj (ProjGenLinGroup.mk (invMat RatFunc.X hX))
      (ProjGenLinGroup.mk (invMat (1 : RatFunc (ZMod 2)) one_ne_zero)) := fun h => by
    obtain ⟨k, hk⟩ := isSquare_of_isConj h
    rw [(invMat_trace_det hX).2, (invMat_trace_det _).2, neg_div_neg_eq, div_one] at hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hX (by rw [hk, mul_zero])
    have := congrArg RatFunc.intDegree hk
    rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hk0 hk0] at this
    omega
  refine ⟨a, b, hn, fun h => hn (ConjClasses.mk_eq_mk_iff_isConj.1 ?_)⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one] at h
  obtain ⟨c, hc⟩ := h
  have a' := (mk_mem_classesOfOrder _).2 a
  have b' := (mk_mem_classesOfOrder _).2 b
  rw [hc, Set.mem_singleton_iff] at a' b'
  rw [a', b']

/-- `Statement:` CONTROL for `card_classesOfOrder_two_of_isSquare`: over `ZMod 3`, where `-1` is not a square, there are two classes of order `2`. -/
example : ¬ IsSquare (-1 : ZMod 3) ∧ Nat.card (classesOfOrder (ZMod 3) 2) = 2 :=
  ⟨by decide, card_classesOfOrder_two_of_odd (by rw [ZMod.ringChar_zmod_n]; norm_num)⟩

/-- `Statement:` CONTROL for `card_classesOfOrder_zmod` at `p = 2`: over `ZMod 2` there is one class of order `2`, where the formula gives two. -/
example : Nat.card (classesOfOrder (ZMod 2) 2) ≠ 2 := by rw [card_classesOfOrder_two_zmod_two]; norm_num

/-- `Statement:` CONTROL for `card_classesOfOrder_char` in characteristic `0`: over `ℚ`, `shift` has infinite order, recorded as `0`, and so does `x ↦ 2 x`, which is not conjugate to it. -/
example : orderOf (ProjGenLinGroup.mk (diagMat (2 : ℚ) 1 (by norm_num))) = 0 ∧
    orderOf (ProjGenLinGroup.mk (shift : GL (Fin 2) ℚ)) = 0 ∧
    ¬ IsConj (ProjGenLinGroup.mk (diagMat (2 : ℚ) 1 (by norm_num))) (ProjGenLinGroup.mk shift) := by
  obtain ⟨t, d, -⟩ := diagMat_facts (2 : ℚ) 1 (by norm_num)
  obtain ⟨t', d', -⟩ := shift_facts (K := ℚ)
  refine ⟨?_, (orderOf_mk _).trans (mapOrder_shift 0), fun h => ?_⟩
  · rw [orderOf_mk, mapOrder_of_ne (L := ℚ) _ (l := 2) (m := 1) (by rw [t]; rfl) (by rw [d]; rfl) (by norm_num),
      div_one, orderOf_eq_zero_iff']
    intro k hk e
    exact hk.ne' ((pow_eq_one_iff_of_nonneg (by norm_num) hk.ne').1 e |> fun h => by norm_num at h)
  · have := value_eq_of_isConj h
    rw [t, d, t', d'] at this
    norm_num at this

/-- `Statement:` CONTROL for `card_padic_eq_card_zmod` without `p ∤ n`: over `ZMod 5` there is one class of order `5`, and over `ℚ_[5]` there is none. -/
example : Nat.card (classesOfOrder (ZMod 5) 5) = 1 ∧ Nat.card (classesOfOrder ℚ_[5] 5) = 0 :=
  ⟨count_control_char.2.1, by rw [card_classesOfOrder_padic_of_five_le 5 le_rfl (by norm_num)]; decide⟩

/-- `Statement:` CONTROL for `card_padic_eq_card_zmod` without `n > 2`: over `ZMod 7` there are two classes of order `2`, and over `ℚ_[7]` the number is not two. -/
theorem padic_two_control : Nat.card (classesOfOrder (ZMod 7) 2) = 2 ∧ Nat.card (classesOfOrder ℚ_[7] 2) ≠ 2 := by
  classical
  refine ⟨count_control_two.2.2.1, fun h => ?_⟩
  have h7 : (7 : ℚ_[7]) ≠ 0 := by norm_num
  have v7 : Padic.valuation (7 : ℚ_[7]) = 1 := by exact_mod_cast Padic.valuation_p (p := 7)
  have val : ∀ k : ℚ_[7], (k * k) * (k * k) ≠ 7 * 7 := fun k e => by
    have hk : k ≠ 0 := by rintro rfl; norm_num at e
    have hkk := mul_ne_zero hk hk
    have e' := congrArg Padic.valuation e
    rw [Padic.valuation_mul hkk hkk, Padic.valuation_mul hk hk, Padic.valuation_mul h7 h7, v7] at e'
    omega
  have n1 : ¬ IsSquare (7 : ℚ_[7]) := fun ⟨k, hk⟩ => val k (by rw [← hk])
  have n2 : ¬ IsSquare (-7 : ℚ_[7]) := fun ⟨k, hk⟩ => val k (by rw [← hk]; ring)
  have n3 : ¬ IsSquare (-1 : ℚ_[7]) := fun ⟨k, hk⟩ => by
    have hn : ‖k‖ ≤ 1 := by
      have : ‖k‖ * ‖k‖ = 1 := by rw [← norm_mul, ← hk, norm_neg, norm_one]
      nlinarith [norm_nonneg k]
    obtain ⟨y, rfl⟩ : ∃ y : ℤ_[7], (y : ℚ_[7]) = k := ⟨⟨k, hn⟩, rfl⟩
    have e : y * y = -1 := Subtype.ext (by push_cast; exact hk.symm)
    have e' := congrArg (PadicInt.toZMod (p := 7)) e
    rw [map_mul, map_neg, map_one] at e'
    revert e'; generalize PadicInt.toZMod (p := 7) y = r; revert r; decide
  have mem : ∀ (i : ℚ_[7]) (hi : i ≠ 0), ConjClasses.mk (ProjGenLinGroup.mk (invMat i hi)) ∈ classesOfOrder ℚ_[7] 2 :=
    fun i hi => (mk_mem_classesOfOrder _).2 ((orderOf_mk _).trans (mapOrder_invMat hi))
  have ratio : ∀ (i j : ℚ_[7]) (hi : i ≠ 0) (hj : j ≠ 0), ConjClasses.mk (ProjGenLinGroup.mk (invMat i hi)) =
      ConjClasses.mk (ProjGenLinGroup.mk (invMat j hj)) → IsSquare (i / j) := fun i j hi hj e => by
    have := isSquare_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 e)
    rwa [(invMat_trace_det hi).2, (invMat_trace_det hj).2, neg_div_neg_eq] at this
  have o : (1 : ℚ_[7]) ≠ 0 := one_ne_zero
  have m : (-1 : ℚ_[7]) ≠ 0 := neg_ne_zero.2 o
  have a := fun e => n1 (by simpa only [div_one] using ratio 7 1 h7 o e)
  have b := fun e => n2 (by simpa only [div_neg, div_one] using ratio 7 (-1) h7 m e)
  have c := fun e => n3 (by simpa only [div_one] using ratio (-1) 1 m o e)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_two] at h
  obtain ⟨x, y, -, hs⟩ := h
  have m1 := mem 7 h7
  have m2 := mem 1 o
  have m3 := mem (-1) m
  rw [hs, Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3 <;>
    first
      | exact a (m1.trans m2.symm)
      | exact b (m1.trans m3.symm)
      | exact c (m3.trans m2.symm)

/-- `Statement:` CONTROL for `card_classesOfOrder_padic_of_five_le` without `5 ≤ p`: over `ℚ_[3]` there is one class of order `3`, and `3` divides neither `2` nor `4`. -/
example : Nat.card (classesOfOrder ℚ_[3] 3) = 1 ∧ ¬ (3 ∣ 3 - 1 ∨ 3 ∣ 3 + 1) := by
  classical
  exact ⟨((card_classesOfOrder_padic 3 (by norm_num)).1 three_mem_mobiusOrders).trans (by decide), by decide⟩

/-- `Statement:` over `ZMod 7` the numbers of classes of orders `1, 2, 3, 4, 6, 7, 8` are `1, 2, 1, 1, 1, 1, 2`, and there is no class of any other order. -/
theorem card_classesOfOrder_seven :
    ([1, 2, 3, 4, 6, 7, 8].map fun n => Nat.card (classesOfOrder (ZMod 7) n)) = [1, 2, 1, 1, 1, 1, 2] ∧
    ∀ n, n ∉ [1, 2, 3, 4, 6, 7, 8] → Nat.card (classesOfOrder (ZMod 7) n) = 0 := by
  simp only [card_classesOfOrder_zmod 7 (by norm_num)]
  refine ⟨by decide, fun n hn => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hd : ¬ (n ∣ 7 - 1 ∨ n ∣ 7 + 1) := fun h => by
    have : n ≤ 8 := by rcases h with h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
    interval_cases n <;> revert h <;> first | decide | omega
  simp [hn, hd]

end Controls

end ZeroParadox.MobiusClasses

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox.MobiusClasses
#print axioms mem_center_iff
#print axioms mem_center_iff_smul
#print axioms mk_eq_mk_iff_smul
#print axioms orderOf_mk
#print axioms isConj_mk_iff_smul
#print axioms compMat
#print axioms exists_cyclic
#print axioms isConj_compMat
#print axioms isConj_iff_trace_det
#print axioms isConj_mk_iff_scalar
#print axioms trace_det_mul_scalar
#print axioms exists_scale_of_isConj
#print axioms isConj_mk_iff_scale
#print axioms value_eq_of_isConj
#print axioms isSquare_of_isConj
#print axioms isConj_mk_iff_value
#print axioms isConj_mk_iff_isSquare
#print axioms isConj_mk_iff
#print axioms isConj_mk_inv
#print axioms classesOfOrder
#print axioms mk_mem_classesOfOrder
#print axioms exists_rep_of_mem
#print axioms classesOfOrder_eq_empty_iff
#print axioms card_classesOfOrder_one
#print axioms pglValue
#print axioms classValue
#print axioms classValue_mk
#print axioms bijOn_classValue
#print axioms add_inv_eq_iff
#print axioms card_image_value
#print axioms card_classesOfOrder_of_mem
#print axioms value_of_order_char
#print axioms classesOfOrder_char
#print axioms card_classesOfOrder_char
#print axioms card_classesOfOrder
#print axioms finite_classesOfOrder
#print axioms detClass
#print axioms classDet
#print axioms classDet_mk
#print axioms detClass_eq_iff
#print axioms invMat_trace_det
#print axioms bijOn_classDet
#print axioms classesTwoEquiv
#print axioms card_classesOfOrder_two
#print axioms card_classesOfOrder_two_of_odd
#print axioms card_classesOfOrder_two_of_isSquare
#print axioms card_classesOfOrder_two_of_even
#print axioms card_classesOfOrder_two_zmod_two
#print axioms finite_conjClasses_zmod
#print axioms card_classesOfOrder_zmod
#print axioms card_classesOfOrder_padic
#print axioms card_classesOfOrder_padic_of_five_le
#print axioms card_padic_eq_card_zmod
#print axioms diagMat
#print axioms diagMat_facts
#print axioms shift_facts
#print axioms invMat_not_trivial
#print axioms value_control_trace
#print axioms value_control_identity
#print axioms square_control_trace
#print axioms mcFactPrimeFive
#print axioms mcFactPrimeSeven
#print axioms count_control_char
#print axioms count_control_two
#print axioms infinite_classesOfOrder_two_rat
#print axioms ratFunc_control
#print axioms padic_two_control
#print axioms card_classesOfOrder_seven
end PurityCheck
