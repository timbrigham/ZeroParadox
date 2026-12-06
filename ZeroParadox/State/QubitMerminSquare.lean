import ZeroParadox.Information.WalshTensor
import Mathlib.Tactic

/-!
# The Weyl commutation relation on functions of binary words, and the Peres–Mermin square in real 4 × 4 matrices with no product-respecting assignment of values

## Engineer's Take

A real-qubit sub-file. See the Engineer's Take in `ZeroParadox/State/QubitCHSH.lean`.

---
## Formal Overview (AI-assisted)
§ I Weyl commutation `phaseZ_shiftX`, from `walsh_wordTape_levelFlip`; § II the Peres–Mermin square
`pm` in real `4 × 4` matrices over `pauliZR`, `pauliXR`; § III no real assignment respects its row
and column products. Both standard, formalized elsewhere; new here is the real form on the level flips
(`ZeroParadox/State/QubitMerminSquare.md`). `Reading:` real matrices only; no physical claim.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Matrix
open scoped Kronecker

/-! ### § I. The Weyl commutation relation on functions of words -/

/-- the shift (Pauli `X` string) at the levels `T`: `shiftX T f = f ∘ levelFlip T`. -/
def shiftX {n : ℕ} (T : Finset (Fin n)) (f : (Fin n → Fin 2) → ℝ) : (Fin n → Fin 2) → ℝ :=
  f ∘ levelFlip T

/-- the phase (Pauli `Z` string) at the stages `S`: multiplication by `walsh S ∘ wordTape`. -/
noncomputable def phaseZ {n : ℕ} (S : Finset ℕ) (f : (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) → ℝ :=
  fun w => walsh S (wordTape w) * f w

/-- `Statement:` `phaseZ S (shiftX T f) = (-1) ^ |S ∩ T| • shiftX T (phaseZ S f)`, the operator form of
`walsh_wordTape_levelFlip` (`ZeroParadox/Information/WalshTensor.lean` § E). -/
theorem phaseZ_shiftX {n : ℕ} (S : Finset ℕ) (T : Finset (Fin n)) (f : (Fin n → Fin 2) → ℝ) :
    phaseZ S (shiftX T f) =
      ((-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card) • shiftX T (phaseZ S f) := by
  funext w
  simp only [phaseZ, shiftX, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    walsh_wordTape_levelFlip]
  have hc : ((-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card) *
      ((-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-(walsh S (wordTape w) * f (levelFlip T w))) * hc

/-- `Statement:` `shiftX T (shiftX T f) = f`. -/
theorem shiftX_shiftX {n : ℕ} (T : Finset (Fin n)) (f : (Fin n → Fin 2) → ℝ) :
    shiftX T (shiftX T f) = f := by
  funext w
  simp only [shiftX, Function.comp_apply, levelFlip_involutive T w]

/-- `Statement:` `phaseZ S (phaseZ S f) = f`. -/
theorem phaseZ_phaseZ {n : ℕ} (S : Finset ℕ) (f : (Fin n → Fin 2) → ℝ) :
    phaseZ S (phaseZ S f) = f := by
  funext w
  simp only [phaseZ]
  rw [← mul_assoc, ← abs_mul_abs_self, abs_walsh, one_mul, one_mul]

/-- `Statement:` CONTROL: at `n = 1`, `S = {0}`, `T = {0}` and `f` the indicator of the word `0`,
`phaseZ S (shiftX T f) ≠ shiftX T (phaseZ S f)`. -/
theorem phaseZ_shiftX_ne :
    phaseZ {0} (shiftX ({0} : Finset (Fin 1)) (fun w => if w 0 = 0 then 1 else 0)) ≠
      shiftX ({0} : Finset (Fin 1)) (phaseZ {0} (fun w => if w 0 = 0 then 1 else 0)) := by
  intro h
  have := congrFun h ![1]
  simp [phaseZ, shiftX, levelFlip, walsh, wordTape, bitChar] at this
  norm_num at this

/-- `Statement:` `pauliZR * pauliXR = -(pauliXR * pauliZR)`. -/
theorem pauliZR_mul_pauliXR : pauliZR * pauliXR = -(pauliXR * pauliZR) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZR, pauliXR, mul_apply, Fin.sum_univ_two]

/-! ### § II. The Peres–Mermin square in real 4 × 4 matrices -/

/-- the real matrix `pauliXR * pauliZR = [[0, -1], [1, 0]]`. -/
def pauliXZR : Matrix (Fin 2) (Fin 2) ℝ := pauliXR * pauliZR

/-- the Peres–Mermin square, rows `X⊗1, 1⊗X, X⊗X` / `1⊗Z, Z⊗1, Z⊗Z` / `X⊗Z, Z⊗X, -(XZ⊗XZ)`. -/
def pm : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  ![![pauliXR ⊗ₖ 1, 1 ⊗ₖ pauliXR, pauliXR ⊗ₖ pauliXR],
    ![1 ⊗ₖ pauliZR, pauliZR ⊗ₖ 1, pauliZR ⊗ₖ pauliZR],
    ![pauliXR ⊗ₖ pauliZR, pauliZR ⊗ₖ pauliXR, -(pauliXZR ⊗ₖ pauliXZR)]]

/-- the column signs `1, 1, -1`. -/
def colSign : Fin 3 → ℝ := ![1, 1, -1]

/-- entrywise check on `Fin 2 × Fin 2`. -/
local macro "pm_tac" : tactic => `(tactic| (
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pm, pauliXZR, pauliXR, pauliZR, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, colSign]))

/-- `Statement:` every cell squares to `1`. -/
theorem pm_mul_self : ∀ i j, pm i j * pm i j = 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> pm_tac

/-- `Statement:` every cell is symmetric. -/
theorem pm_transpose : ∀ i j, (pm i j)ᵀ = pm i j := by
  intro i j; fin_cases i <;> fin_cases j <;> pm_tac

set_option maxHeartbeats 4000000 in
-- every ordered pair of cells is checked entry by entry
/-- `Statement:` the cells of one row commute pairwise. -/
theorem pm_row_comm : ∀ i j k, pm i j * pm i k = pm i k * pm i j := by
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | pm_tac

/-- `Statement:` every row product is `1`. -/
theorem pm_row_prod : ∀ i, pm i 0 * pm i 1 * pm i 2 = 1 := by
  intro i; fin_cases i <;> pm_tac

set_option maxHeartbeats 4000000 in
-- every ordered pair of cells is checked entry by entry
/-- `Statement:` the cells of one column commute pairwise. -/
theorem pm_col_comm : ∀ j i k, pm i j * pm k j = pm k j * pm i j := by
  intro j i k; fin_cases j <;> fin_cases i <;> fin_cases k <;> first | rfl | pm_tac

/-- `Statement:` the column products are `colSign j • 1`, that is `1, 1, -1`. -/
theorem pm_col_prod : ∀ j, pm 0 j * pm 1 j * pm 2 j = colSign j • 1 := by
  intro j; fin_cases j <;> pm_tac

-- Statement: `pauliXZR * pauliXZR = -1`, through `pauliZR_mul_pauliXR`. `Reading:` the row-3 and
-- column-3 products both pass through this step; the proofs above are entrywise and do not cite it.
example : pauliXZR * pauliXZR = -1 := by
  rw [pauliXZR, mul_assoc, ← mul_assoc pauliZR, pauliZR_mul_pauliXR, neg_mul, mul_neg,
    mul_assoc, pauliZR_mul_self, mul_one, pauliXR_mul_self]

-- Statement: the `(2, 2)` cell, read in `ℂ`, is `Y ⊗ Y` with `Y = [[0, -i], [i, 0]]`.
example : (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      !![0, -Complex.I; Complex.I, 0] = (pm 2 2).map (fun x : ℝ => (x : ℂ)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pm, pauliXZR, pauliXR, pauliZR, Matrix.kroneckerMap_apply]

-- Statement: and `Y = i • pauliXZR` in `ℂ`.
example : (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
    Complex.I • pauliXZR.map (fun x : ℝ => (x : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXZR, pauliXR, pauliZR]

/-! ### § III. Parity obstruction -/

/-- `Statement:` in a commutative monoid, a `3 × 3` grid whose rows multiply to `1` and whose
columns multiply to `1, 1, c` has `c = 1`. -/
theorem grid_col_eq_one {M : Type*} [CommMonoid M] (v : Fin 3 → Fin 3 → M) (c : M)
    (hr : ∀ i, v i 0 * v i 1 * v i 2 = 1)
    (hc : v 0 0 * v 1 0 * v 2 0 = 1 ∧ v 0 1 * v 1 1 * v 2 1 = 1 ∧ v 0 2 * v 1 2 * v 2 2 = c) :
    c = 1 := by
  obtain ⟨h0, h1, h2⟩ := hc
  have hrows : ∏ i, ∏ j, v i j = 1 := by
    simp [Fin.prod_univ_three, hr]
  have hcols : ∏ j, ∏ i, v i j = c := by
    simp only [Fin.prod_univ_three]; rw [h0, h1, h2]; simp
  rw [← hcols, Finset.prod_comm, hrows]

/-- `Statement:` no `ℤˣ`-valued grid has rows multiplying to `1` and columns to `1, 1, -1`. -/
theorem no_units_grid :
    ¬ ∃ v : Fin 3 → Fin 3 → ℤˣ, (∀ i, v i 0 * v i 1 * v i 2 = 1) ∧
      v 0 0 * v 1 0 * v 2 0 = 1 ∧ v 0 1 * v 1 1 * v 2 1 = 1 ∧ v 0 2 * v 1 2 * v 2 2 = -1 := by
  rintro ⟨v, hr, h0, h1, h2⟩
  have := grid_col_eq_one v (-1) hr ⟨h0, h1, h2⟩
  exact absurd this (by decide)

-- Statement: CONTROL: with the third column target `+1`, the all-ones grid meets every constraint.
example : ∃ v : Fin 3 → Fin 3 → ℤˣ, (∀ i, v i 0 * v i 1 * v i 2 = 1) ∧
    v 0 0 * v 1 0 * v 2 0 = 1 ∧ v 0 1 * v 1 1 * v 2 1 = 1 ∧ v 0 2 * v 1 2 * v 2 2 = 1 :=
  ⟨fun _ _ => 1, by simp⟩

/-- `Statement:` no real assignment `v` to the nine cells of `pm` satisfies
`Π pm = c • 1 → Π v = c` for every row and every column; the `±1`-valued assignments are a special
case. -/
theorem pm_no_noncontextual :
    ¬ ∃ v : Fin 3 → Fin 3 → ℝ,
      (∀ i (c : ℝ), pm i 0 * pm i 1 * pm i 2 = c • 1 → v i 0 * v i 1 * v i 2 = c) ∧
      (∀ j (c : ℝ), pm 0 j * pm 1 j * pm 2 j = c • 1 → v 0 j * v 1 j * v 2 j = c) := by
  rintro ⟨v, hr, hc⟩
  have hr' : ∀ i, v i 0 * v i 1 * v i 2 = 1 := fun i =>
    hr i 1 (by rw [pm_row_prod, one_smul])
  have hc' : ∀ j, v 0 j * v 1 j * v 2 j = colSign j := fun j => hc j _ (pm_col_prod j)
  have h := grid_col_eq_one v (-1) hr' ⟨by simpa [colSign] using hc' 0,
    by simpa [colSign] using hc' 1, by simpa [colSign] using hc' 2⟩
  norm_num at h

/-- `Statement:` CONTROL: for a grid of diagonal real matrices on an inhabited finite index, reading
every diagonal at one index `ω` respects every row and column product identity, and is `±1`-valued
when the entries are. -/
theorem diagonal_grid_assignment {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω : Ω)
    (d : Fin 3 → Fin 3 → Ω → ℝ) :
    ∃ v : Fin 3 → Fin 3 → ℝ,
      ((∀ i j x, d i j x ^ 2 = 1) → ∀ i j, v i j ^ 2 = 1) ∧
      (∀ i (c : ℝ), diagonal (d i 0) * diagonal (d i 1) * diagonal (d i 2) = c • 1 →
        v i 0 * v i 1 * v i 2 = c) ∧
      (∀ j (c : ℝ), diagonal (d 0 j) * diagonal (d 1 j) * diagonal (d 2 j) = c • 1 →
        v 0 j * v 1 j * v 2 j = c) := by
  refine ⟨fun i j => d i j ω, fun h i j => h i j ω, fun i c h => ?_, fun j c h => ?_⟩
  · have := congrFun (congrFun h ω) ω
    simpa [diagonal_mul_diagonal] using this
  · have := congrFun (congrFun h ω) ω
    simpa [diagonal_mul_diagonal] using this

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms shiftX
#print axioms phaseZ
#print axioms phaseZ_shiftX
#print axioms shiftX_shiftX
#print axioms phaseZ_phaseZ
#print axioms phaseZ_shiftX_ne
#print axioms pauliZR_mul_pauliXR
#print axioms pauliXZR
#print axioms pm
#print axioms colSign
#print axioms pm_mul_self
#print axioms pm_transpose
#print axioms pm_row_comm
#print axioms pm_row_prod
#print axioms pm_col_comm
#print axioms pm_col_prod
#print axioms grid_col_eq_one
#print axioms no_units_grid
#print axioms pm_no_noncontextual
#print axioms diagonal_grid_assignment

end PurityCheck
