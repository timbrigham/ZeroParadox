-- EXPERIMENTAL (branch scaffolding): functions on depth-`n` binary words as the `n`-fold tensor power of `Fin 2 → ℝ`; Walsh products and word indicators as pure tensors; the level-wise Hadamard as the `n`-fold Kronecker power. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.WalshCoin
import ZeroParadox.State.QubitCHSH
import ZeroParadox.Valuation.PadicTree
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
import Mathlib.Tactic

/-!
# Functions on depth-`n` binary words as an `n`-fold tensor power; Walsh products as pure tensors

## Engineer's Take

"I really think we've done work with  tensors before.  What was it?"

"The June work is what I was thinking about"

---

## Formal Overview (AI-assisted)
§ A tensor power over levels; § B Walsh products as pure tensors, level-wise Hadamard as Kronecker
power; § C words as tree vertices and residues; § D controls. Long form: `WalshTensor.md`.
`Reading:` a tensor PRODUCT over levels, not a tensor network (nothing contracted along edges).
-/

set_option maxHeartbeats 400000

open scoped TensorProduct
open PiTensorProduct Module

namespace ZeroParadox

/-! ### § A. The tensor power over levels -/

/-- the real functions on depth-`n` words as the `n`-fold tensor power of `Fin 2 → ℝ`, through
`PiTensorProduct.ofFinsuppEquiv'`. -/
noncomputable def levelEquiv (n : ℕ) :
    (⨂[ℝ] _ : Fin n, (Fin 2 → ℝ)) ≃ₗ[ℝ] ((Fin n → Fin 2) → ℝ) :=
  (PiTensorProduct.congr fun _ => (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 2)).symm) ≪≫ₗ
    PiTensorProduct.ofFinsuppEquiv' ≪≫ₗ Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n → Fin 2)

/-- `Statement:` `levelEquiv n (⨂ₜ i, f i) w = ∏ i, f i (w i)`. -/
theorem levelEquiv_tprod (n : ℕ) (f : Fin n → Fin 2 → ℝ) (w : Fin n → Fin 2) :
    levelEquiv n (⨂ₜ[ℝ] i, f i) w = ∏ i, f i (w i) := by
  simp [levelEquiv, PiTensorProduct.congr_tprod]

/-- the coordinate map of Mathlib's product basis `Basis.piTensorProduct` of the standard bases. -/
noncomputable def levelEquivB (n : ℕ) :
    (⨂[ℝ] _ : Fin n, (Fin 2 → ℝ)) ≃ₗ[ℝ] ((Fin n → Fin 2) → ℝ) :=
  (Basis.piTensorProduct fun _ : Fin n => Pi.basisFun ℝ (Fin 2)).equivFun

/-- `Statement:` `levelEquiv n = levelEquivB n`. -/
theorem levelEquiv_eq_levelEquivB (n : ℕ) : levelEquiv n = levelEquivB n := by
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  ext f w
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, levelEquiv_tprod,
    levelEquivB, Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply]
  simp

/-- `Statement:` the indicator of the word `w` is the image of the pure tensor of level indicators. -/
theorem levelEquiv_tprod_single (n : ℕ) (w : Fin n → Fin 2) :
    levelEquiv n (⨂ₜ[ℝ] i, Pi.single (w i) (1 : ℝ)) = Pi.single w 1 := by
  funext v
  rw [levelEquiv_tprod]
  by_cases h : v = w
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [h]

/-- `Statement:` at depth `n + 1`, a pure tensor's value is its first `n` factors' value at the first
`n` letters times the last factor at the last letter. -/
theorem levelEquiv_tprod_succ (n : ℕ) (f : Fin (n + 1) → Fin 2 → ℝ) (w : Fin (n + 1) → Fin 2) :
    levelEquiv (n + 1) (⨂ₜ[ℝ] i, f i) w =
      levelEquiv n (⨂ₜ[ℝ] i, f (Fin.castSucc i)) (fun i => w (Fin.castSucc i)) *
        f (Fin.last n) (w (Fin.last n)) := by
  rw [levelEquiv_tprod, levelEquiv_tprod, Fin.prod_univ_castSucc]

/-- the depth-`n` tensor power tensored with one more factor is the depth-`n + 1` tensor power. -/
noncomputable def addLevel (n : ℕ) :
    (⨂[ℝ] _ : Fin n, (Fin 2 → ℝ)) ⊗[ℝ] (⨂[ℝ] _ : Fin 1, (Fin 2 → ℝ)) ≃ₗ[ℝ]
      ⨂[ℝ] _ : Fin (n + 1), (Fin 2 → ℝ) :=
  PiTensorProduct.tmulEquiv ℝ (Fin 2 → ℝ) ≪≫ₗ
    PiTensorProduct.reindex ℝ (fun _ => Fin 2 → ℝ) finSumFinEquiv

/-! ### § B. Walsh products as pure tensors; the level-wise Hadamard -/

/-- the constant-one vector on `Fin 2`. -/
def levelOne : Fin 2 → ℝ := fun _ => 1

/-- the sign vector on `Fin 2`: `+1` at `0`, `-1` at `1`. -/
def levelSign : Fin 2 → ℝ := fun b => bitChar (decide (b = 1))

/-- the depth-`n` word as a tape, `false` from stage `n` on. -/
def wordTape {n : ℕ} (w : Fin n → Fin 2) : ℕ → Bool :=
  fun k => if h : k < n then decide (w ⟨k, h⟩ = 1) else false

/-- `Statement:` for `S ⊆ range n`, `walsh S (wordTape w)` is the image of the pure tensor with
`levelSign` at the levels in `S` and `levelOne` elsewhere. -/
theorem walsh_eq_levelEquiv_tprod {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (w : Fin n → Fin 2) :
    walsh S (wordTape w) =
      levelEquiv n (⨂ₜ[ℝ] i, if (i : ℕ) ∈ S then levelSign else levelOne) w := by
  rw [levelEquiv_tprod]
  have e : ∀ i : Fin n, (if (i : ℕ) ∈ S then levelSign else levelOne) (w i) =
      (fun k : ℕ => if k ∈ S then bitChar (wordTape w k) else 1) i := by
    intro i
    by_cases hi : (i : ℕ) ∈ S <;> simp [hi, levelSign, levelOne, wordTape]
  simp_rw [e]
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => if k ∈ S then bitChar (wordTape w k) else 1) n,
    Finset.prod_ite_mem, Finset.inter_eq_right.2 hS, walsh]

/-- `Statement:` `hadamardPM` sends the standard vector at `j` to `levelSign` if `j = 1`, else to
`levelOne`. -/
theorem hadamardPM_mulVec_single (j : Fin 2) :
    Matrix.mulVec hadamardPM (Pi.single j (1 : ℝ)) = if j = 1 then levelSign else levelOne := by
  funext i
  fin_cases i <;> fin_cases j <;>
    simp [hadamardPM, Matrix.mulVec, dotProduct, levelSign, levelOne, bitChar, Pi.single_apply]

/-- `hadamardPM` at every level, `PiTensorProduct.map`. -/
noncomputable def levelHadamard (n : ℕ) :
    (⨂[ℝ] _ : Fin n, (Fin 2 → ℝ)) →ₗ[ℝ] ⨂[ℝ] _ : Fin n, (Fin 2 → ℝ) :=
  PiTensorProduct.map fun _ => Matrix.mulVecLin hadamardPM

/-- `Statement:` the level-wise Hadamard of the indicator of `p` is `walsh S ∘ wordTape`, `S` the
levels where `p` is `1`. -/
theorem levelHadamard_single_eq_walsh {n : ℕ} (p : Fin n → Fin 2) (w : Fin n → Fin 2) :
    levelEquiv n (levelHadamard n (⨂ₜ[ℝ] i, Pi.single (p i) (1 : ℝ))) w =
      walsh ((Finset.univ.filter fun i => p i = 1).map Fin.valEmbedding) (wordTape w) := by
  have hS : ((Finset.univ.filter fun i => p i = 1).map Fin.valEmbedding) ⊆ Finset.range n := by
    intro k hk
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hk
    obtain ⟨i, -, rfl⟩ := hk
    exact Finset.mem_range.2 i.2
  rw [walsh_eq_levelEquiv_tprod hS, levelHadamard, PiTensorProduct.map_tprod, levelEquiv_tprod,
    levelEquiv_tprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm : ((i : ℕ) ∈ (Finset.univ.filter fun i => p i = 1).map Fin.valEmbedding) ↔ p i = 1 := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Fin.val_inj, exists_eq_right]
  rw [Matrix.mulVecLin_apply, hadamardPM_mulVec_single]
  by_cases hp : p i = 1 <;> simp [hp, hm]

/-- `Statement:` the `(w, p)` entry of the level-wise Hadamard is `∏ i, hadamardPM (w i) (p i)`, the
`n`-fold Kronecker power entrywise. -/
theorem levelHadamard_matrix (n : ℕ) (p w : Fin n → Fin 2) :
    levelEquiv n (levelHadamard n (⨂ₜ[ℝ] i, Pi.single (p i) (1 : ℝ))) w =
      ∏ i, hadamardPM (w i) (p i) := by
  rw [levelHadamard, PiTensorProduct.map_tprod, levelEquiv_tprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.mulVec_single]

/-! ### § C. Words as tree vertices and as residues -/

/-- the depth-`n` vertices of `tree` (`ZeroParadox/Valuation/PadicTree.lean`) as words. -/
noncomputable def depthLevelEquiv (n : ℕ) : {v : Vtx // depth v = n} ≃ (Fin n → Fin 2) :=
  Equiv.vectorEquivFin (Fin 2) n

/-- the word read as a residue mod `2 ^ n`, letter `i` the digit of `2 ^ i`. -/
def wordResidue (n : ℕ) (w : Fin n → Fin 2) : ZMod (2 ^ n) :=
  ((finFunctionFinEquiv w : ℕ) : ZMod (2 ^ n))

/-- `Statement:` `wordResidue n` is a bijection. -/
theorem wordResidue_bijective (n : ℕ) : Function.Bijective (wordResidue n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
  have ha := (finFunctionFinEquiv a).2
  have hb := (finFunctionFinEquiv b).2
  have := congrArg ZMod.val h
  simp only [wordResidue, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact finFunctionFinEquiv.injective (Fin.ext this)

/-- `Statement:` for `N : ℕ`, `padicTape N` at stage `k` is `true` iff the `k`-th binary digit of `N`
is `1`. -/
theorem padicTape_natCast (N k : ℕ) :
    padicTape (N : ℤ_[2]) k = decide (N / 2 ^ k % 2 = 1) := by
  have happr : ∀ j, (N : ℤ_[2]).appr j = N % 2 ^ j := fun j => by
    apply appr_two_eq_of _ _ _ (Nat.mod_lt _ (by positivity))
    refine ⟨((N / 2 ^ j : ℕ) : ℤ_[2]), ?_⟩
    have h : ((N : ℕ) : ℤ_[2]) = ((2 ^ j * (N / 2 ^ j) + N % 2 ^ j : ℕ) : ℤ_[2]) := by
      rw [Nat.div_add_mod]
    rw [h]; push_cast; ring
  simp only [padicTape, happr, Nat.mod_pow_succ]
  have hd : N / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : N / 2 ^ k % 2 <;> simp

/-- `Statement:` for `S ⊆ range n`, `walshCell n S (wordResidue n w) = walsh S (wordTape w)`. -/
theorem walshCell_wordResidue {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (w : Fin n → Fin 2) : walshCell n S (wordResidue n w) = walsh S (wordTape w) := by
  have hN := (finFunctionFinEquiv w).2
  unfold walshCell wordResidue
  rw [ZMod.val_natCast_of_lt hN]
  unfold walsh
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' : k < n := Finset.mem_range.1 (hS hk)
  congr 1
  rw [padicTape_natCast]
  simp only [wordTape, hk', ↓reduceDIte]
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv w) ⟨k, hk'⟩
  rw [Equiv.symm_apply_apply] at this
  rw [← this]
  simp [Fin.ext_iff]

/-- `Statement:` the basis vector `walshCellBasis n S`, read at the residue of `w`, is the image of
the pure tensor with `levelSign` at the levels in `S` and `levelOne` elsewhere. -/
theorem walshCellBasis_wordResidue (n : ℕ) (S : Cells n) (w : Fin n → Fin 2) :
    walshCellBasis n S (wordResidue n w) =
      levelEquiv n (⨂ₜ[ℝ] i, if (i : ℕ) ∈ S.1 then levelSign else levelOne) w := by
  rw [walshCellBasis_apply, walshCell_wordResidue (Finset.mem_powerset.1 S.2),
    walsh_eq_levelEquiv_tprod (Finset.mem_powerset.1 S.2)]

/-! ### § D. Controls -/

/-- the indicator of `{00, 11}` at depth `2`. -/
def bellIndicator : (Fin 2 → Fin 2) → ℝ := fun w => if w 0 = w 1 then 1 else 0

/-- `Statement:` CONTROL: `bellIndicator` is not the image of any pure tensor. -/
theorem bellIndicator_not_pure :
    ¬ ∃ f : Fin 2 → Fin 2 → ℝ, levelEquiv 2 (⨂ₜ[ℝ] i, f i) = bellIndicator := by
  rintro ⟨f, hf⟩
  have h : ∀ a b : Fin 2, f 0 a * f 1 b = bellIndicator ![a, b] := fun a b => by
    rw [← hf, levelEquiv_tprod, Fin.prod_univ_two]; rfl
  have h00 : f 0 0 * f 1 0 = 1 := by rw [h 0 0]; simp [bellIndicator]
  have h11 : f 0 1 * f 1 1 = 1 := by rw [h 1 1]; simp [bellIndicator]
  have h01 : f 0 0 * f 1 1 = 0 := by rw [h 0 1]; simp [bellIndicator]
  have h10 : f 0 1 * f 1 0 = 0 := by rw [h 1 0]; simp [bellIndicator]
  have : (1 : ℝ) = 0 :=
    calc (1 : ℝ) = (f 0 0 * f 1 0) * (f 0 1 * f 1 1) := by rw [h00, h11]; norm_num
      _ = (f 0 0 * f 1 1) * (f 0 1 * f 1 0) := by ring
      _ = 0 := by rw [h01]; ring
  exact one_ne_zero this

-- Statement: CONTROL: a Haar-type function at depth `2` (supported on the words starting `0`, sign on
-- the second letter) is also a pure tensor, so being a pure tensor does not single out Walsh products.
example : levelEquiv 2 (⨂ₜ[ℝ] i, ![Pi.single 0 (1 : ℝ), levelSign] i) =
    fun w => if w 0 = 0 then levelSign (w 1) else 0 := by
  funext w
  rw [levelEquiv_tprod, Fin.prod_univ_two]
  by_cases h : w 0 = 0 <;> simp [h, Pi.single_apply]

-- Statement: CONTROL: the Cartesian product of `n` copies of `Fin 2 → ℝ` has dimension `2 * n`; the
-- functions on depth-`n` words, the tensor power, `2 ^ n`.
example (n : ℕ) : Module.finrank ℝ (Fin n → Fin 2 → ℝ) = 2 * n := finrank_qubit_pi n
example (n : ℕ) : Module.finrank ℝ ((Fin n → Fin 2) → ℝ) = 2 ^ n := by
  rw [← (levelEquiv n).finrank_eq, finrank_qubit_piTensor]

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms levelEquiv
#print axioms levelEquiv_tprod
#print axioms levelEquivB
#print axioms levelEquiv_eq_levelEquivB
#print axioms levelEquiv_tprod_single
#print axioms levelEquiv_tprod_succ
#print axioms addLevel
#print axioms levelOne
#print axioms levelSign
#print axioms wordTape
#print axioms walsh_eq_levelEquiv_tprod
#print axioms hadamardPM_mulVec_single
#print axioms levelHadamard
#print axioms levelHadamard_single_eq_walsh
#print axioms levelHadamard_matrix
#print axioms depthLevelEquiv
#print axioms wordResidue
#print axioms wordResidue_bijective
#print axioms padicTape_natCast
#print axioms walshCell_wordResidue
#print axioms walshCellBasis_wordResidue
#print axioms bellIndicator
#print axioms bellIndicator_not_pure
end PurityCheck
