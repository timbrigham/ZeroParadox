import ZeroParadox.State.QubitSign
import ZeroParadox.Information.FairCoinLadder
import Mathlib.Algebra.Star.CHSH
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# The CHSH combination: at most 2 for commuting ±1 values, attained 2√2 on real 4 × 4 matrices at the Bell vector; and the Cartesian product of qubit planes has dimension 2n where the tensor product has 2^n

## Engineer's Take

"we still definitely need to hedge this appropriately. I'm all for building connections that show how these theories connect to quantum physics, and I don't think we can say today that it actually explains it, or that that's what reality is, all that good stuff. As for the math itself? That's a different story."

---
## Formal Overview (AI-assisted)
§ I Mathlib's `CHSH_inequality_of_comm` at commuting ±1 reals and `sgnCoord`; § II an `IsCHSHTuple`
in real `4 × 4` matrices, `tsirelson_inequality`, the Bell-vector value `2√2`; § III tensor against
Cartesian product. Prior art: Lean-QuantumInfo `Ket.MES_isEntangled`, `Ket.IsProd_iff_mul_eq_mul`.
`Reading:` statements about real matrices and functions; no claim about physical systems.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Matrix MeasureTheory
open scoped Kronecker TensorProduct

/-! ### § I. Commuting ±1 values: the bound 2 -/

/-- `Statement:` in a commutative monoid with trivial star, four elements squaring to `1` form an
    `IsCHSHTuple`. -/
theorem isCHSHTuple_of_sq_eq_one {R : Type*} [CommMonoid R] [StarMul R] [TrivialStar R]
    {a₀ a₁ b₀ b₁ : R} (h₀ : a₀ ^ 2 = 1) (h₁ : a₁ ^ 2 = 1) (h₂ : b₀ ^ 2 = 1) (h₃ : b₁ ^ 2 = 1) :
    IsCHSHTuple a₀ a₁ b₀ b₁ :=
  ⟨h₀, h₁, h₂, h₃, star_trivial _, star_trivial _, star_trivial _, star_trivial _,
    mul_comm _ _, mul_comm _ _, mul_comm _ _, mul_comm _ _⟩

/-- `Statement:` for reals squaring to `1`, `|a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁| ≤ 2`. -/
theorem chsh_abs_le_two_of_sq_eq_one {a₀ a₁ b₀ b₁ : ℝ} (h₀ : a₀ ^ 2 = 1) (h₁ : a₁ ^ 2 = 1)
    (h₂ : b₀ ^ 2 = 1) (h₃ : b₁ ^ 2 = 1) :
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 := by
  have hu := CHSH_inequality_of_comm a₀ a₁ b₀ b₁ (isCHSHTuple_of_sq_eq_one h₀ h₁ h₂ h₃)
  have hl := CHSH_inequality_of_comm (-a₀) (-a₁) b₀ b₁
    (isCHSHTuple_of_sq_eq_one (by rw [neg_sq, h₀]) (by rw [neg_sq, h₁]) h₂ h₃)
  rw [abs_le]; constructor <;> linarith

/-- `Statement:` for a probability measure `μ` and four real functions squaring to `1` at every
    point, the integral of `A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁` has absolute value at most `2`. -/
theorem chsh_integral_abs_le_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A₀ A₁ B₀ B₁ : Ω → ℝ) (h₀ : ∀ ω, A₀ ω ^ 2 = 1)
    (h₁ : ∀ ω, A₁ ω ^ 2 = 1) (h₂ : ∀ ω, B₀ ω ^ 2 = 1) (h₃ : ∀ ω, B₁ ω ^ 2 = 1) :
    |∫ ω, (A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω - A₁ ω * B₁ ω) ∂μ| ≤ 2 := by
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => A₀ ω * B₀ ω + A₀ ω * B₁ ω + A₁ ω * B₀ ω - A₁ ω * B₁ ω) (C := 2)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact chsh_abs_le_two_of_sq_eq_one (h₀ ω) (h₁ ω) (h₂ ω) (h₃ ω))
  simpa [Real.norm_eq_abs] using this

/-- `Statement:` `sgnCoord i w ^ 2 = 1`. -/
theorem sgnCoord_sq (i : ℕ) (w : ℕ → Bool) : sgnCoord i w ^ 2 = 1 := by
  simp only [sgnCoord]; split_ifs <;> norm_num

/-- `Statement:` at every word `w`, the CHSH combination of `sgnCoord i, j, k, l` is at most `2`. -/
theorem sgnCoord_chsh_le_two (i j k l : ℕ) (w : ℕ → Bool) :
    sgnCoord i w * sgnCoord k w + sgnCoord i w * sgnCoord l w + sgnCoord j w * sgnCoord k w
      - sgnCoord j w * sgnCoord l w ≤ 2 :=
  CHSH_inequality_of_comm _ _ _ _
    (isCHSHTuple_of_sq_eq_one (sgnCoord_sq i w) (sgnCoord_sq j w) (sgnCoord_sq k w)
      (sgnCoord_sq l w))

/-- `Statement:` under `trials p hp`, the integral of the CHSH combination of `sgnCoord i, j, k, l`
    has absolute value at most `2`. -/
theorem sgnCoord_chsh_integral (p : NNReal) (hp : p ≤ 1) (i j k l : ℕ) :
    |∫ w, (sgnCoord i w * sgnCoord k w + sgnCoord i w * sgnCoord l w + sgnCoord j w * sgnCoord k w
      - sgnCoord j w * sgnCoord l w) ∂(trials p hp)| ≤ 2 :=
  chsh_integral_abs_le_two _ _ _ _ _ (sgnCoord_sq i) (sgnCoord_sq j) (sgnCoord_sq k)
    (sgnCoord_sq l)

/-! ### § I-b. One commuting side suffices; diagonal observables read through Born weights -/

/-- `Statement:` in any star ring, the CHSH combination `S` of an `IsCHSHTuple` satisfies
    `S * S = 4 - (A₀ A₁ - A₁ A₀) (B₀ B₁ - B₁ B₀)`. `Reading:` the CHSH squaring identity; prior
    art: Axiomatic-AI/AxQMLib `CHSH_sq` (`ToMathlib/Algebra/Star/CHSH.lean`). -/
theorem chsh_mul_self {R : Type*} [Ring R] [StarRing R] {A₀ A₁ B₀ B₁ : R}
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) * (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) =
      4 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀) := by
  have a0 : A₀ * A₀ = 1 := by rw [← sq]; exact T.A₀_inv
  have a1 : A₁ * A₁ = 1 := by rw [← sq]; exact T.A₁_inv
  have b0 : B₀ * B₀ = 1 := by rw [← sq]; exact T.B₀_inv
  have b1 : B₁ * B₁ = 1 := by rw [← sq]; exact T.B₁_inv
  have a0' : ∀ X, A₀ * (A₀ * X) = X := fun X => by rw [← mul_assoc, a0, one_mul]
  have a1' : ∀ X, A₁ * (A₁ * X) = X := fun X => by rw [← mul_assoc, a1, one_mul]
  have c00 : ∀ X, B₀ * (A₀ * X) = A₀ * (B₀ * X) := fun X => by
    rw [← mul_assoc, ← T.A₀B₀_commutes, mul_assoc]
  have c01 : ∀ X, B₁ * (A₀ * X) = A₀ * (B₁ * X) := fun X => by
    rw [← mul_assoc, ← T.A₀B₁_commutes, mul_assoc]
  have c10 : ∀ X, B₀ * (A₁ * X) = A₁ * (B₀ * X) := fun X => by
    rw [← mul_assoc, ← T.A₁B₀_commutes, mul_assoc]
  have c11 : ∀ X, B₁ * (A₁ * X) = A₁ * (B₁ * X) := fun X => by
    rw [← mul_assoc, ← T.A₁B₁_commutes, mul_assoc]
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, c00, c01, c10, c11, a0', a1', a0, a1,
    b0, b1, mul_one]
  rw [show (4 : R) = 4 • (1 : R) by norm_num]
  abel

/-- `Statement:` in a star-ordered `ℝ`-algebra, a self-adjoint `S` with `S * S = 4` has `S ≤ 2`. -/
theorem le_two_of_mul_self_eq_four {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Algebra ℝ R] [IsOrderedModule ℝ R] {S : R} (hsa : star S = S)
    (hS : S * S = 4) : S ≤ 2 := by
  let P : R := 2 - S
  have hc : S * 2 = 2 * S := ((Commute.ofNat_left 2 S).eq).symm
  have idem : P * P = 4 * P := by
    simp only [P, sub_mul, mul_sub, hc, hS]
    rw [show (2 : R) * 2 = 4 by norm_num, show (4 : R) * 2 = 4 + 4 by norm_num,
      show (4 : R) * S = 2 * S + 2 * S by rw [← add_mul]; norm_num]
    abel
  have idem' : P = (1 / 4 : ℝ) • (P * P) := by
    have h : 4 * P = (4 : ℝ) • P := by simp [map_ofNat, Algebra.smul_def]
    rw [idem, h, ← mul_smul]
    simp
  have sa : star P = P := by simp only [P, star_sub, star_ofNat, hsa]
  have i₁ : 0 ≤ P := by
    simpa only [← idem', sa]
      using smul_nonneg (by simp : (0 : ℝ) ≤ 1 / 4) (star_mul_self_nonneg P)
  exact sub_nonneg.1 i₁

/-- `Statement:` the CHSH combination of an `IsCHSHTuple` is self-adjoint. -/
theorem chsh_star {R : Type*} [Ring R] [StarRing R] {A₀ A₁ B₀ B₁ : R}
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    star (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) = A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ := by
  simp only [star_add, star_sub, star_mul, T.A₀_sa, T.A₁_sa, T.B₀_sa, T.B₁_sa,
    ← T.A₀B₀_commutes, ← T.A₀B₁_commutes, ← T.A₁B₀_commutes, ← T.A₁B₁_commutes]

/-- `Statement:` in a star-ordered `ℝ`-algebra (no commutativity of the ring), if `A₀ A₁ = A₁ A₀`
    or `B₀ B₁ = B₁ B₀`, the CHSH combination is `≤ 2`. `Reading:` Mathlib's
    `CHSH_inequality_of_comm` assumes the whole ring commutative; one commuting side suffices. -/
theorem chsh_le_two_of_comm {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Algebra ℝ R] [IsOrderedModule ℝ R] {A₀ A₁ B₀ B₁ : R}
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) (h : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀) :
    A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ ≤ 2 := by
  refine le_two_of_mul_self_eq_four (chsh_star T) ?_
  rw [chsh_mul_self T]
  rcases h with h | h <;> simp [h]

/-- `Statement:` if the CHSH combination is not `≤ 2`, then `A₀ A₁ ≠ A₁ A₀` and `B₀ B₁ ≠ B₁ B₀`.
    `Reading:` the converse direction (non-commuting implies some violation) is NOT proved here. -/
theorem not_comm_of_chsh_not_le_two {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Algebra ℝ R] [IsOrderedModule ℝ R] {A₀ A₁ B₀ B₁ : R}
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) (hv : ¬ A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ ≤ 2) :
    A₀ * A₁ ≠ A₁ * A₀ ∧ B₀ * B₁ ≠ B₁ * B₀ :=
  ⟨fun h => hv (chsh_le_two_of_comm T (Or.inl h)), fun h => hv (chsh_le_two_of_comm T (Or.inr h))⟩

/-- `Statement:` for diagonal matrices, `v ⬝ᵥ (S *ᵥ v) = ∑ w, v w ^ 2 * (a₀ w b₀ w + a₀ w b₁ w +
    a₁ w b₀ w - a₁ w b₁ w)`, `S` the CHSH combination of `diagonal a₀, a₁, b₀, b₁`. -/
theorem diagonal_chsh_quadratic {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (a₀ a₁ b₀ b₁ v : Ω → ℝ) :
    v ⬝ᵥ ((diagonal a₀ * diagonal b₀ + diagonal a₀ * diagonal b₁ + diagonal a₁ * diagonal b₀
      - diagonal a₁ * diagonal b₁) *ᵥ v) =
      ∑ w, v w ^ 2 * (a₀ w * b₀ w + a₀ w * b₁ w + a₁ w * b₀ w - a₁ w * b₁ w) := by
  simp only [diagonal_mul_diagonal, diagonal_add, diagonal_sub, dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- `Statement:` for diagonal matrices with entries squaring to `1`, `v ⬝ᵥ (S *ᵥ v) ≤ 2 (v ⬝ᵥ v)`. -/
theorem diagonal_chsh_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {a₀ a₁ b₀ b₁ : Ω → ℝ}
    (h₀ : ∀ w, a₀ w ^ 2 = 1) (h₁ : ∀ w, a₁ w ^ 2 = 1) (h₂ : ∀ w, b₀ w ^ 2 = 1)
    (h₃ : ∀ w, b₁ w ^ 2 = 1) (v : Ω → ℝ) :
    v ⬝ᵥ ((diagonal a₀ * diagonal b₀ + diagonal a₀ * diagonal b₁ + diagonal a₁ * diagonal b₀
      - diagonal a₁ * diagonal b₁) *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
  rw [diagonal_chsh_quadratic, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have := (abs_le.1 (chsh_abs_le_two_of_sq_eq_one (h₀ w) (h₁ w) (h₂ w) (h₃ w))).2
  nlinarith [sq_nonneg (v w)]

/-- the Born weights `v w ^ 2` of a unit vector `v`, as a `PMF`. -/
noncomputable def bornPMF {Ω : Type*} [Fintype Ω] (v : Ω → ℝ) (hv : v ⬝ᵥ v = 1) : PMF Ω :=
  PMF.ofFintype (fun w => ENNReal.ofReal (v w ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => sq_nonneg (v w))]
    simp only [sq]
    rw [show (∑ w, v w * v w) = v ⬝ᵥ v from rfl, hv, ENNReal.ofReal_one])

/-- `Statement:` for `v ⬝ᵥ v = 1` and diagonal matrices, `v ⬝ᵥ (S *ᵥ v)` equals the integral of
    `a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁` against `(bornPMF v hv).toMeasure`. -/
theorem diagonal_chsh_eq_integral {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (a₀ a₁ b₀ b₁ v : Ω → ℝ) (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ ((diagonal a₀ * diagonal b₀ + diagonal a₀ * diagonal b₁ + diagonal a₁ * diagonal b₀
      - diagonal a₁ * diagonal b₁) *ᵥ v) =
      ∫ w, (a₀ w * b₀ w + a₀ w * b₁ w + a₁ w * b₀ w - a₁ w * b₁ w) ∂(bornPMF v hv).toMeasure := by
  rw [PMF.integral_eq_sum, diagonal_chsh_quadratic]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [bornPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sq_nonneg (v w))]

/-- `Statement:` for a unit `v` and diagonal entries squaring to `1`, `|v ⬝ᵥ (S *ᵥ v)| ≤ 2`, via
    `chsh_integral_abs_le_two`. -/
theorem diagonal_chsh_abs_le_two {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {a₀ a₁ b₀ b₁ : Ω → ℝ}
    (h₀ : ∀ w, a₀ w ^ 2 = 1) (h₁ : ∀ w, a₁ w ^ 2 = 1) (h₂ : ∀ w, b₀ w ^ 2 = 1)
    (h₃ : ∀ w, b₁ w ^ 2 = 1) (v : Ω → ℝ) (hv : v ⬝ᵥ v = 1) :
    |v ⬝ᵥ ((diagonal a₀ * diagonal b₀ + diagonal a₀ * diagonal b₁ + diagonal a₁ * diagonal b₀
      - diagonal a₁ * diagonal b₁) *ᵥ v)| ≤ 2 := by
  rw [diagonal_chsh_eq_integral _ _ _ _ _ hv]
  exact chsh_integral_abs_le_two _ _ _ _ _ h₀ h₁ h₂ h₃

/-- `Statement:` `diagonal a ⊗ₖ 1 = diagonal fun p => a p.1` on `Fin 2 × Fin 2`. -/
theorem diagonal_kronecker_one (a : Fin 2 → ℝ) :
    diagonal a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal fun p => a p.1 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]; simp

/-- `Statement:` `1 ⊗ₖ diagonal b = diagonal fun p => b p.2` on `Fin 2 × Fin 2`. -/
theorem one_kronecker_diagonal (b : Fin 2 → ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ diagonal b = diagonal fun p => b p.2 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]; simp

/-- `Statement:` for `diagonal aᵢ ⊗ₖ 1` and `1 ⊗ₖ diagonal bⱼ` with entries squaring to `1`, the
    CHSH quadratic form at `v` is `≤ 2 (v ⬝ᵥ v)`. -/
theorem kronecker_diagonal_chsh_le {a₀ a₁ b₀ b₁ : Fin 2 → ℝ}
    (h₀ : ∀ x, a₀ x ^ 2 = 1) (h₁ : ∀ x, a₁ x ^ 2 = 1) (h₂ : ∀ x, b₀ x ^ 2 = 1)
    (h₃ : ∀ x, b₁ x ^ 2 = 1) (v : Fin 2 × Fin 2 → ℝ) :
    v ⬝ᵥ (((diagonal a₀ ⊗ₖ 1) * (1 ⊗ₖ diagonal b₀) + (diagonal a₀ ⊗ₖ 1) * (1 ⊗ₖ diagonal b₁)
      + (diagonal a₁ ⊗ₖ 1) * (1 ⊗ₖ diagonal b₀) - (diagonal a₁ ⊗ₖ 1) * (1 ⊗ₖ diagonal b₁)) *ᵥ v)
      ≤ 2 * (v ⬝ᵥ v) := by
  have := diagonal_chsh_le (a₀ := fun p : Fin 2 × Fin 2 => a₀ p.1)
    (a₁ := fun p : Fin 2 × Fin 2 => a₁ p.1) (b₀ := fun p : Fin 2 × Fin 2 => b₀ p.2)
    (b₁ := fun p : Fin 2 × Fin 2 => b₁ p.2) (fun p => h₀ p.1) (fun p => h₁ p.1) (fun p => h₂ p.2)
    (fun p => h₃ p.2) v
  rw [diagonal_kronecker_one a₀, diagonal_kronecker_one a₁, one_kronecker_diagonal b₀,
    one_kronecker_diagonal b₁]
  exact this

/-! ### § II. Real 4 × 4 matrices: Tsirelson's bound, attained at the Bell vector -/

/-- `Statement:` the swap matrix `[[0,1],[1,0]]` (the real Pauli X matrix). -/
def pauliXR : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- `Statement:` the matrix `(1/√2) [[1,-1],[-1,-1]]`. -/
noncomputable def hadamardMinusR : Matrix (Fin 2) (Fin 2) ℝ := invSqrtTwo • !![1, -1; -1, -1]

/-- `Statement:` `hadamard = (1/√2) (pauliZR + pauliXR)` and
    `hadamardMinusR = (1/√2) (pauliZR - pauliXR)`. -/
theorem hadamard_eq_smul_pauliZR_add_pauliXR :
    hadamard = invSqrtTwo • (pauliZR + pauliXR) ∧
    hadamardMinusR = invSqrtTwo • (pauliZR - pauliXR) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hadamard_apply, hadamardPM, hadamardMinusR, pauliZR, pauliXR]

/-- `Statement:` `pauliZR * pauliZR = 1`. -/
theorem pauliZR_mul_self : pauliZR * pauliZR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZR, mul_apply, Fin.sum_univ_two]

/-- `Statement:` `pauliXR * pauliXR = 1`. -/
theorem pauliXR_mul_self : pauliXR * pauliXR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXR, mul_apply, Fin.sum_univ_two]

/-- `Statement:` `hadamardMinusR * hadamardMinusR = 1`. -/
theorem hadamardMinusR_mul_self : hadamardMinusR * hadamardMinusR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardMinusR, mul_apply, Fin.sum_univ_two] <;>
    linear_combination 2 * invSqrtTwo_mul_self

/-- `Statement:` `pauliZR ⊗ₖ 1`. -/
noncomputable def chshA₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := pauliZR ⊗ₖ 1

/-- `Statement:` `pauliXR ⊗ₖ 1`. -/
noncomputable def chshA₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := pauliXR ⊗ₖ 1

/-- `Statement:` `1 ⊗ₖ hadamard`. -/
noncomputable def chshB₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1 ⊗ₖ hadamard

/-- `Statement:` `1 ⊗ₖ hadamardMinusR`. -/
noncomputable def chshB₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1 ⊗ₖ hadamardMinusR

/-- `Statement:` `chshA₀ chshB₀ + chshA₀ chshB₁ + chshA₁ chshB₀ - chshA₁ chshB₁`. -/
noncomputable def chshOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  chshA₀ * chshB₀ + chshA₀ * chshB₁ + chshA₁ * chshB₀ - chshA₁ * chshB₁

/-- `Statement:` `chshA₀, chshA₁, chshB₀, chshB₁` form an `IsCHSHTuple` in real `4 × 4` matrices:
    each squares to `1`, each is self-adjoint, and each `chshAᵢ` commutes with each `chshBⱼ`. -/
theorem chsh_isCHSHTuple : IsCHSHTuple chshA₀ chshA₁ chshB₀ chshB₁ := by
  have hsym : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, Mᵀ = M →
      star (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = M ⊗ₖ 1 := by
    intro M hM
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
    simp [conjTranspose_eq_transpose_of_trivial, hM]
  have hsym' : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, Mᵀ = M →
      star ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M) = 1 ⊗ₖ M := by
    intro M hM
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
    simp [conjTranspose_eq_transpose_of_trivial, hM]
  have hc : ∀ M N : Matrix (Fin 2) (Fin 2) ℝ,
      (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (1 ⊗ₖ N) = (1 ⊗ₖ N) * (M ⊗ₖ 1) := by
    intro M N; rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc _ _, hc _ _, hc _ _, hc _ _⟩
  · rw [chshA₀, sq, ← mul_kronecker_mul, pauliZR_mul_self, one_mul, one_kronecker_one]
  · rw [chshA₁, sq, ← mul_kronecker_mul, pauliXR_mul_self, one_mul, one_kronecker_one]
  · rw [chshB₀, sq, ← mul_kronecker_mul, hadamard_mul_self, one_mul, one_kronecker_one]
  · rw [chshB₁, sq, ← mul_kronecker_mul, hadamardMinusR_mul_self, one_mul, one_kronecker_one]
  · exact hsym _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZR])
  · exact hsym _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXR])
  · exact hsym' _ hadamard_transpose
  · exact hsym' _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardMinusR])

open scoped MatrixOrder in
/-- `Statement:` in the Loewner order on real `4 × 4` matrices (`Matrix.instPartialOrder`),
    `chshOp ≤ √2 ^ 3 • 1`; the instance of Mathlib's `tsirelson_inequality` at `chsh_isCHSHTuple`. -/
theorem chsh_tsirelson : chshOp ≤ √2 ^ 3 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :=
  tsirelson_inequality _ _ _ _ chsh_isCHSHTuple

/-- `Statement:` `chshA₀` and `chshA₁` do not commute. -/
theorem chshA₀_mul_chshA₁_ne : chshA₀ * chshA₁ ≠ chshA₁ * chshA₀ := by
  intro h
  have := congrFun (congrFun h (0, 0)) (1, 0)
  simp [chshA₀, chshA₁, pauliZR, pauliXR, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two] at this
  norm_num at this

/-- `Statement:` `chshOp *ᵥ bellVecR = (2 * √2) • bellVecR`. -/
theorem chshOp_mulVec_bellVecR : chshOp *ᵥ bellVecR = (2 * √2) • bellVecR := by
  have hs := invSqrtTwo_eq_sqrt_two_div_two
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [chshOp, chshA₀, chshA₁, chshB₀, chshB₁, bellVecR, pauliZR, pauliXR, hadamard_apply,
      hadamardPM, hadamardMinusR, mul_apply, mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
    ring

/-- `Statement:` `bellVecR ⬝ᵥ (chshOp *ᵥ bellVecR) = 2 * √2 * (bellVecR ⬝ᵥ bellVecR)` and
    `bellVecR ⬝ᵥ bellVecR = 2`. -/
theorem chshOp_bellVecR :
    bellVecR ⬝ᵥ (chshOp *ᵥ bellVecR) = 2 * √2 * (bellVecR ⬝ᵥ bellVecR) ∧
    bellVecR ⬝ᵥ bellVecR = 2 := by
  refine ⟨by rw [chshOp_mulVec_bellVecR, dotProduct_smul, smul_eq_mul], ?_⟩
  simp [bellVecR, dotProduct, Fintype.sum_prod_type]

open scoped MatrixOrder in
/-- `Statement:` in the Loewner order on real `4 × 4` matrices, `¬ chshOp ≤ 2`. -/
theorem chshOp_not_le_two : ¬ chshOp ≤ 2 := by
  intro h
  have h1 := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg bellVecR
  have h2 : (2 - chshOp) *ᵥ bellVecR = (2 : ℝ) • bellVecR - chshOp *ᵥ bellVecR := by
    rw [sub_mulVec]; congr 1; ext p
    simp [mulVec, dotProduct, Matrix.ofNat_apply]
  rw [star_trivial, h2, dotProduct_sub, dotProduct_smul, chshOp_bellVecR.1, chshOp_bellVecR.2,
    smul_eq_mul] at h1
  have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  nlinarith

/-- `Statement:` CONTROL: `ket00R ⬝ᵥ (chshOp *ᵥ ket00R) = √2` and `ket00R ⬝ᵥ ket00R = 1`. -/
theorem chshOp_ket00R :
    ket00R ⬝ᵥ (chshOp *ᵥ ket00R) = √2 ∧ ket00R ⬝ᵥ ket00R = 1 := by
  have hs := invSqrtTwo_eq_sqrt_two_div_two
  constructor
  · simp [chshOp, chshA₀, chshA₁, chshB₀, chshB₁, ket00R, pauliZR, pauliXR, hadamard_apply,
      hadamardPM, hadamardMinusR, mul_apply, mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, hs]
  · simp [ket00R, dotProduct]

/-- `Statement:` CONTROL: for every `u v : Fin 2 → ℝ` and `x = fun p => u p.1 * v p.2`,
    `x ⬝ᵥ (chshOp *ᵥ x) ≤ √2 * (x ⬝ᵥ x)`. -/
theorem chshOp_product_le (u v : Fin 2 → ℝ) :
    (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ (chshOp *ᵥ fun p => u p.1 * v p.2) ≤
      √2 * ((fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ fun p => u p.1 * v p.2) := by
  have hs := invSqrtTwo_eq_sqrt_two_div_two
  have h0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp [chshOp, chshA₀, chshA₁, chshB₀, chshB₁, pauliZR, pauliXR, hadamard_apply,
      hadamardPM, hadamardMinusR, mul_apply, mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, hs]
  nlinarith [mul_nonneg h0 (sq_nonneg (u 0 * v 1 - u 1 * v 0)), sq_nonneg (u 0 * v 0),
    sq_nonneg (u 1 * v 1), sq_nonneg (u 0 * v 1), sq_nonneg (u 1 * v 0)]

open scoped MatrixOrder in
/-- `Statement:` `chshA₀ * chshA₁ ≠ chshA₁ * chshA₀ ∧ chshB₀ * chshB₁ ≠ chshB₁ * chshB₀`, from
    `chshOp_not_le_two` through `not_comm_of_chsh_not_le_two`. -/
theorem chsh_corpus_both_noncommuting :
    chshA₀ * chshA₁ ≠ chshA₁ * chshA₀ ∧ chshB₀ * chshB₁ ≠ chshB₁ * chshB₀ :=
  not_comm_of_chsh_not_le_two chsh_isCHSHTuple chshOp_not_le_two

/-- `Statement:` `chshOp * chshOp = 4 - (chshA₀ chshA₁ - chshA₁ chshA₀) (chshB₀ chshB₁ - chshB₁ chshB₀)`. -/
theorem chshOp_mul_self :
    chshOp * chshOp = 4 - (chshA₀ * chshA₁ - chshA₁ * chshA₀) * (chshB₀ * chshB₁ - chshB₁ * chshB₀) :=
  chsh_mul_self chsh_isCHSHTuple

/-! ### § III. Tensor product against Cartesian product -/

/-- `Statement:` the linear equivalence `(Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 × Fin 2 → ℝ)`,
    the composite of `TensorProduct.comm`, `TensorProduct.piScalarRight` and
    `LinearEquiv.curry` reversed. -/
noncomputable def qubitPairEquiv :
    (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) :=
  TensorProduct.comm ℝ _ _ ≪≫ₗ TensorProduct.piScalarRight ℝ ℝ (Fin 2 → ℝ) (Fin 2) ≪≫ₗ
    (LinearEquiv.curry ℝ ℝ (Fin 2) (Fin 2)).symm

/-- `Statement:` `qubitPairEquiv (u ⊗ₜ v) = fun p => u p.1 * v p.2`. -/
theorem qubitPairEquiv_tmul (u v : Fin 2 → ℝ) :
    qubitPairEquiv (u ⊗ₜ v) = fun p => u p.1 * v p.2 := by
  ext ⟨i, j⟩
  simp [qubitPairEquiv, TensorProduct.piScalarRight_apply, LinearEquiv.curry]

/-- `Statement:` `qubitPairEquiv` carries `TensorProduct.map (toLin' A) (toLin' B)` to
    `(A ⊗ₖ B) *ᵥ ·`. -/
theorem qubitPairEquiv_map (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (x : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) :
    qubitPairEquiv (TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) x) =
      (A ⊗ₖ B) *ᵥ qubitPairEquiv x := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.map_tmul, qubitPairEquiv_tmul, qubitPairEquiv_tmul]
    ext ⟨i, j⟩
    simp [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mulVec_add]

/-- `Statement:` no `u ⊗ₜ v` is sent by `qubitPairEquiv` to `bellVecR`; `ket0R ⊗ₜ ket0R` is sent
    to `ket00R` (control). -/
theorem bellVecR_not_pure_tensor :
    (¬ ∃ u v : Fin 2 → ℝ, qubitPairEquiv (u ⊗ₜ v) = bellVecR) ∧
    qubitPairEquiv (ket0R ⊗ₜ ket0R) = ket00R := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, h⟩
    exact bellVecR_not_product.1 ⟨u, v, fun i j => by rw [← h, qubitPairEquiv_tmul]⟩
  · rw [qubitPairEquiv_tmul]; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [ket00R, ket0R]

/-- `Statement:` the Cartesian product and the tensor product of two copies of `Fin 2 → ℝ` both
    have `finrank` `4`. -/
theorem finrank_qubit_two :
    Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) = 4 ∧
    Module.finrank ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) = 4 := by
  constructor
  · rw [Module.finrank_prod]; simp
  · rw [Module.finrank_tensorProduct]; simp

/-- `Statement:` for three copies of `Fin 2 → ℝ`, the Cartesian product has `finrank` `6` and the
    tensor product `8`. -/
theorem finrank_qubit_three :
    Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) = 6 ∧
    Module.finrank ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) = 8 := by
  constructor
  · rw [Module.finrank_prod, Module.finrank_prod]; simp
  · rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct]; simp

/-- `Statement:` `finrank ℝ (Fin n → Fin 2 → ℝ) = 2 * n`. -/
theorem finrank_qubit_pi (n : ℕ) : Module.finrank ℝ (Fin n → Fin 2 → ℝ) = 2 * n := by
  rw [Module.finrank_pi_fintype]; simp [mul_comm]

/-- `Statement:` the `PiTensorProduct` of `n` copies of `Fin 2 → ℝ` has `finrank` `2 ^ n`. -/
theorem finrank_qubit_piTensor (n : ℕ) :
    Module.finrank ℝ (PiTensorProduct ℝ fun _ : Fin n => Fin 2 → ℝ) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun _ : Fin n => Pi.basisFun ℝ (Fin 2))]
  simp

/-- `Statement:` for `3 ≤ n`, `finrank ℝ (Fin n → Fin 2 → ℝ)` is strictly less than the `finrank`
    of the `PiTensorProduct` of `n` copies of `Fin 2 → ℝ`.
    `Reading:` CARRIER: `Motion.prod` (`ZeroParadox/Die.lean`) pairs carriers by `×`, which adds
    dimensions; `bellVecR_not_pure_tensor` needs `⊗`, which multiplies them. The count `2 ^ n` is
    the number of subsets of `n` stages indexing the Walsh products (`walsh_image_powerset_range_succ`,
    `ZeroParadox/Information/WalshCoin.lean`). -/
theorem finrank_qubit_pi_lt_piTensor {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (Fin n → Fin 2 → ℝ) <
      Module.finrank ℝ (PiTensorProduct ℝ fun _ : Fin n => Fin 2 → ℝ) := by
  rw [finrank_qubit_pi, finrank_qubit_piTensor]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms isCHSHTuple_of_sq_eq_one
#print axioms chsh_abs_le_two_of_sq_eq_one
#print axioms chsh_integral_abs_le_two
#print axioms sgnCoord_sq
#print axioms sgnCoord_chsh_le_two
#print axioms sgnCoord_chsh_integral
#print axioms chsh_mul_self
#print axioms le_two_of_mul_self_eq_four
#print axioms chsh_star
#print axioms chsh_le_two_of_comm
#print axioms not_comm_of_chsh_not_le_two
#print axioms diagonal_chsh_quadratic
#print axioms diagonal_chsh_le
#print axioms bornPMF
#print axioms diagonal_chsh_eq_integral
#print axioms diagonal_chsh_abs_le_two
#print axioms diagonal_kronecker_one
#print axioms one_kronecker_diagonal
#print axioms kronecker_diagonal_chsh_le
#print axioms pauliXR
#print axioms hadamardMinusR
#print axioms hadamard_eq_smul_pauliZR_add_pauliXR
#print axioms pauliZR_mul_self
#print axioms pauliXR_mul_self
#print axioms hadamardMinusR_mul_self
#print axioms chshA₀
#print axioms chshA₁
#print axioms chshB₀
#print axioms chshB₁
#print axioms chshOp
#print axioms chsh_isCHSHTuple
#print axioms chsh_tsirelson
#print axioms chshA₀_mul_chshA₁_ne
#print axioms chshOp_mulVec_bellVecR
#print axioms chshOp_bellVecR
#print axioms chshOp_not_le_two
#print axioms chshOp_ket00R
#print axioms chshOp_product_le
#print axioms chsh_corpus_both_noncommuting
#print axioms chshOp_mul_self
#print axioms qubitPairEquiv
#print axioms qubitPairEquiv_tmul
#print axioms qubitPairEquiv_map
#print axioms bellVecR_not_pure_tensor
#print axioms finrank_qubit_two
#print axioms finrank_qubit_three
#print axioms finrank_qubit_pi
#print axioms finrank_qubit_piTensor
#print axioms finrank_qubit_pi_lt_piTensor

end PurityCheck
