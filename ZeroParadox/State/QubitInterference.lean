import ZeroParadox.Reals.MarkovSpectralGap
import ZeroParadox.Information.WalshCoin
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Real Hadamard matrix against the fair-coin step: same one-step Born weights, opposite two-step outcome; orthostochastic matrices are doubly stochastic; the Hadamard exchanges the line through |0⟩ with the line through |0⟩ + |1⟩

## Engineer's Take

"I'm wondering if this is something that is in the die or if it's in the motion of the die. Do you know what I mean... Trying to break things down into those two separate objects I think is exactly what we've been trying to align.. and the physics stuff might be that exact seam"

"we still definitely need to hedge this appropriately. I'm all for building connections that show how these theories connect to quantum physics, and I don't think we can say today that it actually explains it, or that that's what reality is, all that good stuff. As for the math itself? That's a different story."

---
## Formal Overview (AI-assisted)
`coinStep` is the transfer matrix of `fullMix` (`fullMix_transferMatrix_eq_coinStep`).
`Reading:` these are statements about real matrices; they share structure with the
quantum-information objects named here and make no claim about physical systems.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Matrix
open scoped Kronecker

/-! ### § I. Objects -/

/-- `Statement:` `1 / √2`, kept opaque so goals stay polynomial in it. -/
noncomputable def invSqrtTwo : ℝ := (Real.sqrt 2)⁻¹

/-- `Statement:` `invSqrtTwo * invSqrtTwo = 1 / 2`. -/
theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]

/-- `Statement:` the unnormalized Sylvester `±1` matrix `[[1,1],[1,-1]]`. -/
def hadamardPM : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

/-- `Statement:` the Hadamard gate `(1/√2) [[1,1],[1,-1]]`, as a real matrix. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℝ := invSqrtTwo • hadamardPM

/-- `Statement:` the fair-coin step: every column the uniform distribution on two outcomes. -/
noncomputable def coinStep : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/2; 1/2, 1/2]

/-- `Statement:` the orthogonal projection onto the line through `(1, -1)`, `[[1/2,-1/2],[-1/2,1/2]]`. -/
noncomputable def coinStepMinus : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, -1/2; -1/2, 1/2]

/-- `Statement:` the basis vector `|0⟩ = (1, 0)`, also the point mass at outcome `0`. -/
def ket0R : Fin 2 → ℝ := ![1, 0]

/-- `Statement:` the vector `|0⟩ + |1⟩ = (1, 1)`. -/
def ketPlusR : Fin 2 → ℝ := ![1, 1]

/-- `Statement:` the orthogonal projection onto the line through `ket0R`. -/
def proj0R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- `Statement:` the orthogonal projection onto the line through `(0, 1)`. -/
def proj1R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

/-- `Statement:` entrywise form of `hadamard`. -/
theorem hadamard_apply (i j : Fin 2) : hadamard i j = invSqrtTwo * hadamardPM i j := rfl

/-! ### § II. The Hadamard matrix is an orthogonal involution -/

/-- `Statement:` `hadamardPM` is a Hadamard matrix in Mathlib's sense (`Matrix.IsHadamard`). -/
theorem hadamardPM_isHadamard : hadamardPM.IsHadamard := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    fin_cases i <;> fin_cases j <;> simp [hadamardPM]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardPM, mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hadamardPM, mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `Statement:` `hadamard * hadamard = 1`. -/
theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard_apply, hadamardPM, mul_apply, Fin.sum_univ_two] <;>
    linear_combination 2 * invSqrtTwo_mul_self

/-- `Statement:` `hadamard` is symmetric. -/
theorem hadamard_transpose : hadamardᵀ = hadamard := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard_apply, hadamardPM]

/-- `Statement:` `hadamard` lies in the real orthogonal group. -/
theorem hadamard_mem_orthogonalGroup : hadamard ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', hadamard_transpose, hadamard_mul_self]

/-- `Statement:` `hadamard` sends `ket0R` to `(1/√2, 1/√2)`. -/
theorem hadamard_mulVec_ket0R : hadamard *ᵥ ket0R = ![invSqrtTwo, invSqrtTwo] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hadamard_apply, hadamardPM, ket0R]

/-- `Statement:` the Born weights (squared amplitudes) of `hadamard *ᵥ ket0R` are `1/2` and `1/2`. -/
example : (hadamard *ᵥ ket0R) 0 ^ 2 = 1 / 2 ∧ (hadamard *ᵥ ket0R) 1 ^ 2 = 1 / 2 := by
  rw [hadamard_mulVec_ket0R]; simp [sq, invSqrtTwo_mul_self]

/-! ### § III. The fair-coin step, and the bridge to `fullMix` -/

/-- `Statement:` `coinStep` is idempotent. -/
theorem coinStep_mul_self : coinStep * coinStep = coinStep := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coinStep, mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `Statement:` `coinStep` sends `ket0R` to the uniform distribution. -/
theorem coinStep_mulVec_ket0R : coinStep *ᵥ ket0R = ![1/2, 1/2] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, coinStep, ket0R]

/-- `Statement:` `coinStep` is the transfer matrix `P fullMix` (`ZeroParadox/Reals/PerronFrobenius.lean`,
    `ZeroParadox/Reals/MarkovSpectralGap.lean`), so the transfer operator `T fullMix` is `coinStep *ᵥ ·`. -/
theorem fullMix_transferMatrix_eq_coinStep :
    P fullMix = coinStep ∧ ∀ v : Fin 2 → ℝ, T fullMix v = coinStep *ᵥ v := by
  have hP : P fullMix = coinStep := by
    ext k j
    simp only [P, Matrix.of_apply, fullMix, fairCoinFin2, PMF.ofFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    fin_cases k <;> fin_cases j <;> norm_num [coinStep]
  refine ⟨hP, fun v => ?_⟩
  simp only [T, hP, Matrix.mulVecLin_apply]

/-! ### § IV. The separation -/

/-- `Statement:` same one-step Born weights from `ket0R`; two `hadamard` steps return to `ket0R`
    (outcome-1 weight `0`); two `coinStep` steps leave outcome-1 mass `1/2`. -/
theorem interference_separation :
    ((hadamard *ᵥ ket0R) 0 ^ 2 = (coinStep *ᵥ ket0R) 0 ∧
      (hadamard *ᵥ ket0R) 1 ^ 2 = (coinStep *ᵥ ket0R) 1) ∧
    ((hadamard * hadamard) *ᵥ ket0R = ket0R ∧ ((hadamard * hadamard) *ᵥ ket0R) 1 ^ 2 = 0) ∧
    ((coinStep * coinStep) *ᵥ ket0R) 1 = 1 / 2 := by
  have hH : (hadamard *ᵥ ket0R) 0 ^ 2 = 1 / 2 ∧ (hadamard *ᵥ ket0R) 1 ^ 2 = 1 / 2 := by
    rw [hadamard_mulVec_ket0R]; simp [sq, invSqrtTwo_mul_self]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hH.1, coinStep_mulVec_ket0R]; simp
  · rw [hH.2, coinStep_mulVec_ket0R]; simp
  · rw [hadamard_mul_self, one_mulVec]
  · rw [hadamard_mul_self, one_mulVec]; simp [ket0R]
  · rw [coinStep_mul_self, coinStep_mulVec_ket0R]; simp

/-- `Statement:` the outcome-1 entry after two steps is the sum over the intermediate outcome `k` of
    the route product `M 1 k * M k 0`. For `hadamard` the routes are `1/2` and `-1/2` and cancel; for
    `coinStep` they are `1/4` and `1/4` and add. The squared `hadamard` routes sum to the `coinStep`
    two-step mass; the cross term is `-1/2`. -/
theorem route_decomposition :
    ((hadamard * hadamard) *ᵥ ket0R) 1 = hadamard 1 0 * hadamard 0 0 + hadamard 1 1 * hadamard 1 0 ∧
    hadamard 1 0 * hadamard 0 0 = 1 / 2 ∧ hadamard 1 1 * hadamard 1 0 = -(1 / 2) ∧
    ((coinStep * coinStep) *ᵥ ket0R) 1 = coinStep 1 0 * coinStep 0 0 + coinStep 1 1 * coinStep 1 0 ∧
    coinStep 1 0 * coinStep 0 0 = 1 / 4 ∧ coinStep 1 1 * coinStep 1 0 = 1 / 4 ∧
    (hadamard 1 0 * hadamard 0 0) ^ 2 + (hadamard 1 1 * hadamard 1 0) ^ 2 =
      ((coinStep * coinStep) *ᵥ ket0R) 1 ∧
    (hadamard 1 0 * hadamard 0 0 + hadamard 1 1 * hadamard 1 0) ^ 2 = 0 ∧
    2 * (hadamard 1 0 * hadamard 0 0) * (hadamard 1 1 * hadamard 1 0) = -(1 / 2) := by
  have h10 : hadamard 1 0 * hadamard 0 0 = 1 / 2 := by
    simp [hadamard_apply, hadamardPM]; linear_combination invSqrtTwo_mul_self
  have h11 : hadamard 1 1 * hadamard 1 0 = -(1 / 2) := by
    simp [hadamard_apply, hadamardPM]; linear_combination invSqrtTwo_mul_self
  have hSS : ((coinStep * coinStep) *ᵥ ket0R) 1 = 1 / 2 := by
    rw [coinStep_mul_self, coinStep_mulVec_ket0R]; simp
  refine ⟨?_, h10, h11, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mulVec, dotProduct, mul_apply, Fin.sum_univ_two, ket0R]
  · simp [mulVec, dotProduct, mul_apply, Fin.sum_univ_two, ket0R]
  · simp [coinStep]; norm_num
  · simp [coinStep]; norm_num
  · rw [h10, h11, hSS]; norm_num
  · rw [h10, h11]; norm_num
  · rw [h10, h11]; norm_num

/-! ### § V. Orthostochastic matrices -/

/-- `Statement:` the entrywise square of a real orthogonal matrix (an orthostochastic matrix) is
    doubly stochastic. -/
theorem orthostochastic_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.orthogonalGroup ι ℝ) :
    A.map (· ^ 2) ∈ doublyStochastic ℝ ι := by
  have hl : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (A := A)).1 hA
  have hr : A * Aᵀ = 1 := mul_eq_one_comm.1 hl
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => by simp [sq_nonneg], fun i => ?_, fun j => ?_⟩
  · have := congrFun (congrFun hr i) i
    simpa [Matrix.mul_apply, sq] using this
  · have := congrFun (congrFun hl j) j
    simpa [Matrix.mul_apply, sq] using this

/-- `Statement:` the entrywise square of `hadamard` is `coinStep`. -/
theorem hadamard_entrywise_sq : hadamard.map (· ^ 2) = coinStep := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard_apply, hadamardPM, coinStep, sq,
    invSqrtTwo_mul_self]

/-- `Statement:` `coinStep` is doubly stochastic, as the instance of
    `orthostochastic_mem_doublyStochastic` at `hadamard`. -/
example : coinStep ∈ doublyStochastic ℝ (Fin 2) := by
  rw [← hadamard_entrywise_sq]; exact orthostochastic_mem_doublyStochastic hadamard_mem_orthogonalGroup

/-- `Statement:` an idempotent matrix in the orthogonal group, over any commutative ring, is `1`. -/
theorem orthogonal_idempotent_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : A ∈ Matrix.orthogonalGroup n R) (h : A * A = A) : A = 1 := by
  have hA' : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (A := A)).1 hA
  calc A = Aᵀ * A * A := by rw [hA', Matrix.one_mul]
    _ = Aᵀ * (A * A) := by rw [Matrix.mul_assoc]
    _ = 1 := by rw [h, hA']

/-- `Statement:` control: `coinStep` is not orthogonal, and it sends `(1, -1)` to `0`. -/
example : coinStep ∉ Matrix.orthogonalGroup (Fin 2) ℝ ∧ coinStep *ᵥ ![1, -1] = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun (congrFun (orthogonal_idempotent_eq_one h coinStep_mul_self) 0) 1
    simp [coinStep] at this
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, coinStep]

/-- `Statement:` control: `hadamard` is not idempotent. -/
example : hadamard * hadamard ≠ hadamard := by
  intro h
  have := orthogonal_idempotent_eq_one hadamard_mem_orthogonalGroup h
  have h01 := congrFun (congrFun this 0) 1
  simp [hadamard_apply, hadamardPM, invSqrtTwo] at h01

/-- `Statement:` `coinStep` is symmetric and idempotent (the orthogonal projection onto the line
    through `ketPlusR`), and the squared norm of its image of `ket0R` is `1/2`. -/
theorem coinStep_is_plus_projector :
    coinStepᵀ = coinStep ∧ coinStep * coinStep = coinStep ∧
    (coinStep *ᵥ ket0R) ⬝ᵥ (coinStep *ᵥ ket0R) = 1 / 2 := by
  refine ⟨?_, coinStep_mul_self, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [coinStep]
  · rw [coinStep_mulVec_ket0R]; simp [dotProduct, Fin.sum_univ_two]; norm_num

/-! ### § VI. The two measurement lines, exchanged -/

/-- `Statement:` INVERSION, witness `hadamard_mul_self`: the involution `hadamard` maps the line
    through `ket0R` onto the line through `ketPlusR` and back, and conjugation by it exchanges the two
    projections `proj0R` and `coinStep`.
    `Reading:` `hadamard` is a reversible motion carrying the basis line of `ket0R` to the line that
    `coinStep` projects onto, and back. -/
theorem hadamard_exchanges_lines :
    (ℝ ∙ ket0R).map (Matrix.toLin' hadamard) = ℝ ∙ ketPlusR ∧
    (ℝ ∙ ketPlusR).map (Matrix.toLin' hadamard) = ℝ ∙ ket0R ∧
    hadamard * proj0R * hadamard = coinStep ∧ hadamard * coinStep * hadamard = proj0R := by
  have hmap : ∀ v : Fin 2 → ℝ,
      (ℝ ∙ v).map (Matrix.toLin' hadamard) = ℝ ∙ (hadamard *ᵥ v) := fun v => by
    rw [Submodule.map_span, Set.image_singleton, Matrix.toLin'_apply]
  have hs : invSqrtTwo ≠ 0 := by simp [invSqrtTwo]
  have h0 : hadamard *ᵥ ket0R = invSqrtTwo • ketPlusR := by
    ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, hadamard_apply, hadamardPM, ket0R, ketPlusR]
  have hp : hadamard *ᵥ ketPlusR = (2 * invSqrtTwo) • ket0R := by
    ext i; fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two, hadamard_apply, hadamardPM, ket0R, ketPlusR]; ring
    · simp [mulVec, dotProduct, Fin.sum_univ_two, hadamard_apply, hadamardPM, ket0R, ketPlusR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmap, h0, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs)]
  · rw [hmap, hp, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero two_ne_zero hs))]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, hadamard_apply, hadamardPM, proj0R, coinStep] <;>
      nlinarith [invSqrtTwo_mul_self]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, hadamard_apply, hadamardPM, proj0R, coinStep]
    all_goals nlinarith [invSqrtTwo_mul_self]

/-- `Statement:` the projections onto the `ket0R` line and the `ketPlusR` line do not commute; the
    projections onto the two basis lines do (control). -/
theorem proj0R_coinStep_not_commute :
    proj0R * coinStep ≠ coinStep * proj0R ∧ proj0R * proj1R = proj1R * proj0R := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun (congrFun h 0) 1
    simp [proj0R, coinStep, mul_apply, Fin.sum_univ_two] at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [proj0R, proj1R, mul_apply, Fin.sum_univ_two]

/-- `Statement:` for either two-outcome measurement, the two Born weights (squared norms of the
    projections) sum to the squared norm of `v`. -/
theorem born_weights_sum (v : Fin 2 → ℝ) :
    (proj0R *ᵥ v) ⬝ᵥ (proj0R *ᵥ v) + (proj1R *ᵥ v) ⬝ᵥ (proj1R *ᵥ v) = v ⬝ᵥ v ∧
    (coinStep *ᵥ v) ⬝ᵥ (coinStep *ᵥ v) + (coinStepMinus *ᵥ v) ⬝ᵥ (coinStepMinus *ᵥ v) = v ⬝ᵥ v := by
  constructor
  · simp [mulVec, dotProduct, Fin.sum_univ_two, proj0R, proj1R]
  · simp [mulVec, dotProduct, Fin.sum_univ_two, coinStep, coinStepMinus]; ring

/-- `Statement:` the plus and minus projections sum to `1`; for a unit vector the two basis weights
    sum to `1`. -/
example (v : Fin 2 → ℝ) (hv : v ⬝ᵥ v = 1) :
    coinStep + coinStepMinus = 1 ∧ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [coinStep, coinStepMinus]
  · simpa [dotProduct, Fin.sum_univ_two, sq] using hv

/-! ### § VII. Two coordinates: what fails in `ZMod 2`, tensor products, Walsh characters -/

/-- `Statement:` no `1/2` and no `1/√2` in `ZMod 2`, and the `±1` Sylvester matrix there squares
    to `0`. -/
example :
    (¬ ∃ x : ZMod 2, 2 * x = 1) ∧ (¬ ∃ x : ZMod 2, 2 * (x * x) = 1) ∧
    (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![1, 1; 1, -1] = 0 := by
  refine ⟨by decide, by decide, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `Statement:` `hadamard ⊗ₖ hadamard` is an involution. -/
example : (hadamard ⊗ₖ hadamard) * (hadamard ⊗ₖ hadamard) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hadamard_mul_self, Matrix.one_kronecker_one]

/-- `Statement:` `hadamardPM ⊗ₖ hadamardPM` is a Hadamard matrix. -/
example : (hadamardPM ⊗ₖ hadamardPM).IsHadamard :=
  hadamardPM_isHadamard.kronecker hadamardPM_isHadamard

/-- `Statement:` the basis vector `|00⟩` on `Fin 2 × Fin 2`. -/
def ket00R : Fin 2 × Fin 2 → ℝ := fun p => if p = (0, 0) then 1 else 0

/-- `Statement:` the unnormalized Bell vector `|00⟩ + |11⟩`, `(1, 0, 0, 1)` on `Fin 2 × Fin 2`. -/
def bellVecR : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 else 0

/-- `Statement:` `hadamard ⊗ₖ hadamard` sends `ket00R` to the uniform vector `1/2`. -/
example : (hadamard ⊗ₖ hadamard) *ᵥ ket00R = fun _ => 1 / 2 := by
  ext ⟨i, i'⟩
  fin_cases i <;> fin_cases i' <;>
    simp [mulVec, dotProduct, ket00R, kroneckerMap_apply, hadamard_apply, hadamardPM] <;>
    linear_combination invSqrtTwo_mul_self

/-- `Statement:` `bellVecR` is not a product `u i * v j` of two vectors on `Fin 2`; `ket00R` is
    (control). -/
theorem bellVecR_not_product :
    (¬ ∃ u v : Fin 2 → ℝ, ∀ i j, bellVecR (i, j) = u i * v j) ∧
    ∃ u v : Fin 2 → ℝ, ∀ i j, ket00R (i, j) = u i * v j := by
  refine ⟨?_, ⟨ket0R, ket0R, fun i j => ?_⟩⟩
  · rintro ⟨u, v, h⟩
    have h00 : u 0 * v 0 = 1 := by rw [← h 0 0]; simp [bellVecR]
    have h11 : u 1 * v 1 = 1 := by rw [← h 1 1]; simp [bellVecR]
    have h01 : u 0 * v 1 = 0 := by rw [← h 0 1]; simp [bellVecR]
    have h10 : u 1 * v 0 = 0 := by rw [← h 1 0]; simp [bellVecR]
    have : (1 : ℝ) = 0 :=
      calc (1 : ℝ) = (u 0 * v 0) * (u 1 * v 1) := by rw [h00, h11]; norm_num
        _ = (u 0 * v 1) * (u 1 * v 0) := by ring
        _ = 0 := by rw [h01]; ring
    exact one_ne_zero this
  · fin_cases i <;> fin_cases j <;> simp [ket00R, ket0R]

/-- `Statement:` the stage set selected by a column index `(j, j')`. -/
def walshColSet (j j' : Fin 2) : Finset ℕ :=
  (if j = 1 then {0} else ∅) ∪ (if j' = 1 then {1} else ∅)

/-- `Statement:` the bit word read from a row index `(i, i')`. -/
def walshRowWord (i i' : Fin 2) : ℕ → Bool := fun k => if k = 0 then decide (i = 1) else decide (i' = 1)

/-- `Statement:` every entry of `hadamardPM ⊗ₖ hadamardPM` is a Walsh character `walsh S w` on two
    stages (`ZeroParadox/Information/WalshCoin.lean`). -/
theorem hadamardPM_kronecker_eq_walsh (i i' j j' : Fin 2) :
    (hadamardPM ⊗ₖ hadamardPM) (i, i') (j, j') = walsh (walshColSet j j') (walshRowWord i i') := by
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    simp [hadamardPM, walshColSet, walshRowWord, walsh, bitChar, kroneckerMap_apply]

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms invSqrtTwo
#print axioms invSqrtTwo_mul_self
#print axioms hadamardPM
#print axioms hadamard
#print axioms coinStep
#print axioms coinStepMinus
#print axioms ket0R
#print axioms ketPlusR
#print axioms proj0R
#print axioms proj1R
#print axioms hadamard_apply
#print axioms hadamardPM_isHadamard
#print axioms hadamard_mul_self
#print axioms hadamard_transpose
#print axioms hadamard_mem_orthogonalGroup
#print axioms hadamard_mulVec_ket0R
#print axioms coinStep_mul_self
#print axioms coinStep_mulVec_ket0R
#print axioms fullMix_transferMatrix_eq_coinStep
#print axioms interference_separation
#print axioms route_decomposition
#print axioms orthostochastic_mem_doublyStochastic
#print axioms hadamard_entrywise_sq
#print axioms orthogonal_idempotent_eq_one
#print axioms coinStep_is_plus_projector
#print axioms hadamard_exchanges_lines
#print axioms proj0R_coinStep_not_commute
#print axioms born_weights_sum
#print axioms ket00R
#print axioms bellVecR
#print axioms bellVecR_not_product
#print axioms walshColSet
#print axioms walshRowWord
#print axioms hadamardPM_kronecker_eq_walsh

end PurityCheck
