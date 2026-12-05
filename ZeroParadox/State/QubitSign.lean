import ZeroParadox.State.QubitMotion
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# The plane rotation matrix from cosine and sine: the half turn is `-1`, a quarter-turn offset is `quarterTurn`, the Hadamard is a rotation times a reflection; and in a plane chart of the 4-cycle `rot4`, two steps land on the antipode

## Engineer's Take

"How about instead of forcing a sign.. what if you rotate the motion 180° along the axis and offset it.. kind of like what you would do for a sign and a cosign"

---
## Formal Overview (AI-assisted)
§ I the rotation matrix `rotationMatrix θ`, the matrix of Mathlib's `rotation (Circle.exp θ)` in the
basis `Complex.basisOneI` and the value of `planeConformalMatrix (cos θ) (sin θ)`; § II the Hadamard
against it; § III a chart of `rot4` (`ZeroParadox/Information/Dial.lean`) into the plane and the
controls. `Reading:` statements about real matrices; they make no claim about physical systems.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Matrix

/-! ### § I. The rotation matrix -/

/-- `Statement:` the rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def rotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- `Statement:` `rotationMatrix θ` is the underlying matrix of Mathlib's
    `planeConformalMatrix (cos θ) (sin θ)`. -/
theorem rotationMatrix_eq_planeConformalMatrix (θ : ℝ) :
    rotationMatrix θ = (planeConformalMatrix (Real.cos θ) (Real.sin θ)
      (by rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero) : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix, planeConformalMatrix]

/-- `Statement:` `rotationMatrix θ` is the matrix, in the basis `Complex.basisOneI`, of Mathlib's
    `rotation (Circle.exp θ)` on `ℂ`. -/
theorem toMatrix_rotation_circleExp (θ : ℝ) :
    LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (rotation (Circle.exp θ)).toLinearEquiv = rotationMatrix θ := by
  rw [toMatrix_rotation, rotationMatrix_eq_planeConformalMatrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planeConformalMatrix, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- `Statement:` `rotationMatrix (θ + φ) = rotationMatrix θ * rotationMatrix φ`. -/
theorem rotationMatrix_add (θ φ : ℝ) :
    rotationMatrix (θ + φ) = rotationMatrix θ * rotationMatrix φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- `Statement:` `rotationMatrix 0 = 1`. -/
theorem rotationMatrix_zero : rotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- `Statement:` `rotationMatrix θ` lies in the real orthogonal group. -/
theorem rotationMatrix_mem_orthogonalGroup (θ : ℝ) :
    rotationMatrix θ ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.cos_sq_add_sin_sq θ]

/-- `Statement:` the determinant of `rotationMatrix θ` is `1`. -/
theorem det_rotationMatrix (θ : ℝ) : (rotationMatrix θ).det = 1 := by
  simp [rotationMatrix, det_fin_two]; nlinarith [Real.cos_sq_add_sin_sq θ]

/-- `Statement:` `rotationMatrix (π / 2) = quarterTurn`. -/
theorem rotationMatrix_pi_div_two : rotationMatrix (Real.pi / 2) = quarterTurn := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix, quarterTurn]

/-- `Statement:` `rotationMatrix π = -1`. -/
theorem rotationMatrix_pi : rotationMatrix Real.pi = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- `Statement:` `rotationMatrix (θ + π / 2) = rotationMatrix θ * quarterTurn`.
    `Reading:` the matrix form of `Real.sin_add_pi_div_two` and `Real.cos_add_pi_div_two`. -/
theorem rotationMatrix_add_pi_div_two (θ : ℝ) :
    rotationMatrix (θ + Real.pi / 2) = rotationMatrix θ * quarterTurn := by
  rw [rotationMatrix_add, rotationMatrix_pi_div_two]

/-- `Statement:` `rotationMatrix θ` commutes with `quarterTurn`. -/
theorem rotationMatrix_mul_quarterTurn_comm (θ : ℝ) :
    rotationMatrix θ * quarterTurn = quarterTurn * rotationMatrix θ := by
  rw [← rotationMatrix_pi_div_two, ← rotationMatrix_add, ← rotationMatrix_add, add_comm]

/-- `Statement:` `rotationMatrix (θ + π) = -rotationMatrix θ`. -/
theorem rotationMatrix_add_pi (θ : ℝ) : rotationMatrix (θ + Real.pi) = -rotationMatrix θ := by
  rw [rotationMatrix_add, rotationMatrix_pi]; simp

/-- `Statement:` `rotationMatrix (n * (π / 2)) = quarterTurn ^ n` for every natural `n`. -/
theorem rotationMatrix_nat_mul_pi_div_two (n : ℕ) :
    rotationMatrix (n * (Real.pi / 2)) = quarterTurn ^ n := by
  induction n with
  | zero => simp [rotationMatrix_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, rotationMatrix_add_pi_div_two, ih, pow_succ]

/-- `Statement:` `quarterTurn` is the integer matrix of Mathlib's `ModularGroup.S` cast to `ℝ`
    (whose square is `-1`: `ModularGroup.S_mul_S_eq`). -/
theorem quarterTurn_eq_modularGroup_S :
    quarterTurn = (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn, ModularGroup.coe_S]

/-! ### § II. The Hadamard is a rotation times a reflection, and is not a rotation -/

/-- `Statement:` the reflection `[[1, 0], [0, -1]]` (the real Pauli Z matrix). -/
def pauliZR : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `Statement:` `invSqrtTwo = √2 / 2`. -/
theorem invSqrtTwo_eq_sqrt_two_div_two : invSqrtTwo = Real.sqrt 2 / 2 := by
  rw [invSqrtTwo]; field_simp; rw [Real.sq_sqrt (by norm_num)]

/-- `Statement:` `hadamard = rotationMatrix (π / 4) * pauliZR` and
    `hadamard = pauliZR * rotationMatrix (-(π / 4))`. -/
theorem hadamard_eq_rotationMatrix_mul_pauliZR :
    hadamard = rotationMatrix (Real.pi / 4) * pauliZR ∧
    hadamard = pauliZR * rotationMatrix (-(Real.pi / 4)) := by
  constructor <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard_apply, hadamardPM, rotationMatrix, pauliZR, mul_apply, Fin.sum_univ_two,
        Real.cos_pi_div_four, Real.sin_pi_div_four, invSqrtTwo_eq_sqrt_two_div_two]

/-- `Statement:` the determinant of `hadamard` is `-1`, and `hadamard ≠ rotationMatrix θ` for every
    `θ`. -/
theorem hadamard_ne_rotationMatrix :
    hadamard.det = -1 ∧ ∀ θ : ℝ, hadamard ≠ rotationMatrix θ := by
  have hd : hadamard.det = -1 := by
    simp [det_fin_two, hadamard_apply, hadamardPM]; linear_combination (-2) * invSqrtTwo_mul_self
  refine ⟨hd, fun θ h => ?_⟩
  have h1 := det_rotationMatrix θ
  rw [← h, hd] at h1; norm_num at h1

/-! ### § III. The 4-cycle `rot4` in a plane chart -/

/-- `Statement:` the map sending `0, 1, 2, 3` to `(1, 0), (0, 1), (-1, 0), (0, -1)`. -/
def rot4PlaneChart : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

/-- `Statement:` `rot4PlaneChart (rot4 x) = quarterTurn *ᵥ rot4PlaneChart x` for every `x`. -/
theorem rot4PlaneChart_rot4 (x : Fin 4) :
    rot4PlaneChart (rot4 x) = quarterTurn *ᵥ rot4PlaneChart x := by
  fin_cases x <;> ext i <;> fin_cases i <;>
    simp [rot4PlaneChart, rot4, quarterTurn, mulVec, dotProduct, Fin.sum_univ_two]

/-- `Statement:` `rot4PlaneChart x = quarterTurn ^ x.val *ᵥ ket0R` for every `x`. -/
theorem rot4PlaneChart_eq_pow (x : Fin 4) :
    rot4PlaneChart x = (quarterTurn ^ x.val) *ᵥ ket0R := by
  fin_cases x <;> ext i <;> fin_cases i <;>
    simp [rot4PlaneChart, quarterTurn, ket0R, pow_succ, mulVec, dotProduct, mul_apply,
      Fin.sum_univ_two]

/-- `Statement:` `quarterTurn *ᵥ (quarterTurn *ᵥ v) = -v` for every `v`. -/
theorem quarterTurn_mulVec_mulVec (v : Fin 2 → ℝ) : quarterTurn *ᵥ (quarterTurn *ᵥ v) = -v := by
  rw [mulVec_mulVec, quarterTurn_separates.2.2.2.1, neg_mulVec, one_mulVec]

/-- `Statement:` for every map `c : Fin 4 → (Fin 2 → ℝ)` with `c (rot4 x) = quarterTurn *ᵥ c x` for
    all `x`, `c (rot4 (rot4 x)) = -c x` for all `x`. -/
theorem rot4_two_steps_neg_of_intertwines (c : Fin 4 → Fin 2 → ℝ)
    (hc : ∀ x, c (rot4 x) = quarterTurn *ᵥ c x) (x : Fin 4) : c (rot4 (rot4 x)) = -c x := by
  rw [hc, hc, quarterTurn_mulVec_mulVec]

/-- `Statement:` `rot4PlaneChart (rot4 (rot4 x)) = -rot4PlaneChart x` for every `x`. `Reading:` the
    plane labels are a CHART CHOICE: in this chart two steps of the one-way 4-cycle are `-1`;
    `rot4_parityChart` charts the same cycle with no sign; nothing here says the sign is forced. -/
theorem rot4PlaneChart_two_steps (x : Fin 4) :
    rot4PlaneChart (rot4 (rot4 x)) = -rot4PlaneChart x :=
  rot4_two_steps_neg_of_intertwines _ rot4PlaneChart_rot4 x

/-- `Statement:` the map `Fin 4 → (Fin 2 → ℝ)` sending `0, 1, 2, 3` to `(1, 0), (0, 1), (1, 1), 0`. -/
def rot4ZeroChart : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], 0]

/-- `Statement:` CONTROL: for every real `2 × 2` matrix `A`, it is not the case that
    `rot4ZeroChart (rot4 x) = A *ᵥ rot4ZeroChart x` for all `x`. -/
theorem rot4ZeroChart_no_intertwiner (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ ∀ x, rot4ZeroChart (rot4 x) = A *ᵥ rot4ZeroChart x := by
  intro h
  have := congrFun (h 3) 0
  simp [rot4ZeroChart, rot4] at this

/-- `Statement:` the map sending `x` to `(0, 1)` if `parity4 x` and to `(1, 0)` otherwise. -/
def rot4ParityChart (x : Fin 4) : Fin 2 → ℝ := if parity4 x then ![0, 1] else ![1, 0]

/-- `Statement:` CONTROL: `rot4ParityChart (rot4 x) = [[0,1],[1,0]] *ᵥ rot4ParityChart x` and
    `rot4ParityChart (rot4 (rot4 x)) = rot4ParityChart x` for every `x`. -/
theorem rot4_parityChart (x : Fin 4) :
    rot4ParityChart (rot4 x) = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ rot4ParityChart x ∧
    rot4ParityChart (rot4 (rot4 x)) = rot4ParityChart x := by
  constructor <;> fin_cases x <;> ext i <;> fin_cases i <;>
    simp [rot4ParityChart, parity4, rot4, mulVec, dotProduct, Fin.sum_univ_two]

/-- `Statement:` CONTROL: for every real `2 × 2` matrix `A` with `A * A = -1` and every map
    `c : Bool → (Fin 2 → ℝ)` with `c (!b) = A *ᵥ c b` for all `b`, `c = 0`. -/
theorem boolSwap_chart_eq_zero_of_mul_self_eq_neg_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (c : Bool → Fin 2 → ℝ) (hc : ∀ b, c (!b) = A *ᵥ c b) (hA : A * A = -1) : c = 0 := by
  funext b
  have h := hc (!b)
  rw [Bool.not_not, hc b, mulVec_mulVec, hA, neg_mulVec, one_mulVec] at h
  ext i
  have := congrFun h i
  simp only [Pi.neg_apply] at this
  simp only [Pi.zero_apply]
  linarith

/-- `Statement:` the map `Bool → (Fin 2 → ℝ)` sending `false` to `(1, 0)` and `true` to `(0, 1)`. -/
def boolSwapChart (b : Bool) : Fin 2 → ℝ := if b then ![0, 1] else ![1, 0]

/-- `Statement:` CONTROL: `boolSwapChart (!b) = [[0,1],[1,0]] *ᵥ boolSwapChart b` for every `b`, and
    `[[0,1],[1,0]] * [[0,1],[1,0]] = 1`. -/
theorem boolSwapChart_intertwines :
    (∀ b, boolSwapChart (!b) = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ boolSwapChart b) ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by
  refine ⟨fun b => ?_, ?_⟩
  · cases b <;> ext i <;> fin_cases i <;> simp [boolSwapChart, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- `Statement:` CONTROL: the entrywise square of `quarterTurn * quarterTurn` is `1` (one step:
    `quarterTurn_entrywise_sq`). -/
theorem halfTurn_entrywise_sq : (quarterTurn * quarterTurn).map (· ^ 2) = 1 := by
  rw [quarterTurn_separates.2.2.2.1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms rotationMatrix
#print axioms rotationMatrix_eq_planeConformalMatrix
#print axioms toMatrix_rotation_circleExp
#print axioms rotationMatrix_add
#print axioms rotationMatrix_zero
#print axioms rotationMatrix_mem_orthogonalGroup
#print axioms det_rotationMatrix
#print axioms rotationMatrix_pi_div_two
#print axioms rotationMatrix_pi
#print axioms rotationMatrix_add_pi_div_two
#print axioms rotationMatrix_mul_quarterTurn_comm
#print axioms rotationMatrix_add_pi
#print axioms rotationMatrix_nat_mul_pi_div_two
#print axioms quarterTurn_eq_modularGroup_S
#print axioms pauliZR
#print axioms invSqrtTwo_eq_sqrt_two_div_two
#print axioms hadamard_eq_rotationMatrix_mul_pauliZR
#print axioms hadamard_ne_rotationMatrix
#print axioms rot4PlaneChart
#print axioms rot4PlaneChart_rot4
#print axioms rot4PlaneChart_eq_pow
#print axioms quarterTurn_mulVec_mulVec
#print axioms rot4_two_steps_neg_of_intertwines
#print axioms rot4PlaneChart_two_steps
#print axioms rot4ZeroChart
#print axioms rot4ZeroChart_no_intertwiner
#print axioms rot4ParityChart
#print axioms rot4_parityChart
#print axioms boolSwap_chart_eq_zero_of_mul_self_eq_neg_one
#print axioms boolSwapChart
#print axioms boolSwapChart_intertwines
#print axioms halfTurn_entrywise_sq

end PurityCheck
