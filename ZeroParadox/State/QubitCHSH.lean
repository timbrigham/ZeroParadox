import ZeroParadox.State.QubitSign
import ZeroParadox.Information.FairCoinLadder
import Mathlib.Algebra.Star.CHSH
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic

/-!
# The CHSH combination: at most 2 for commuting ±1 values, attained 2√2 on real 4 × 4 matrices at the Bell vector; and the Cartesian product of qubit planes has dimension 2n where the tensor product has 2^n

## Engineer's Take

"we still definitely need to hedge this appropriately. Time off building connections that show how these theories connect to quantum physics, but I don't think we can stay today actually explain it or that that's what reality is all that good stuff.. how other than math itself? That's a different story"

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
