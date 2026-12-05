-- EXPERIMENTAL (branch scaffolding): functions on depth-`n` binary words as the `n`-fold tensor power of `Fin 2 → ℝ`; Walsh products and word indicators as pure tensors; the level-wise Hadamard as the `n`-fold Kronecker power. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.WalshCoin
import ZeroParadox.State.QubitCHSH
import ZeroParadox.Valuation.PadicTree
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
import Mathlib.GroupTheory.RegularWreathProduct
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

/-! ### § E. Symmetries: level flips and vertex flips -/

/-- `Statement:` `b + 1 + 1 = b` in `Fin 2`. -/
theorem fin2_add_one_add_one (b : Fin 2) : b + 1 + 1 = b := by fin_cases b <;> rfl

/-- the level flip: add `1` to the letters at the levels in `T`. -/
def levelFlip {n : ℕ} (T : Finset (Fin n)) (w : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i ∈ T then w i + 1 else w i

/-- `Statement:` `levelFlip T` is an involution. -/
theorem levelFlip_involutive {n : ℕ} (T : Finset (Fin n)) :
    Function.Involutive (levelFlip T) := by
  intro w; funext i
  unfold levelFlip
  by_cases h : i ∈ T
  · simp only [h, ↓reduceIte]; exact fin2_add_one_add_one _
  · simp only [h, ↓reduceIte]

/-- `Statement:` any two level flips commute. -/
theorem levelFlip_comm {n : ℕ} (T U : Finset (Fin n)) :
    levelFlip T ∘ levelFlip U = levelFlip U ∘ levelFlip T := by
  funext w i
  simp only [Function.comp_apply, levelFlip]
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [hT, hU]

/-- `Statement:` the tape of `levelFlip T w` is the tape of `w` xor the indicator of `T`. -/
theorem wordTape_levelFlip {n : ℕ} (T : Finset (Fin n)) (w : Fin n → Fin 2) :
    wordTape (levelFlip T w) =
      fun k => xor (wordTape w k) (decide (k ∈ T.map Fin.valEmbedding)) := by
  funext k
  unfold wordTape levelFlip
  by_cases hk : k < n
  · simp only [hk, dite_true]
    have hm : (k ∈ T.map Fin.valEmbedding) ↔ (⟨k, hk⟩ : Fin n) ∈ T := by
      simp only [Finset.mem_map, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro h; exact ⟨_, h, rfl⟩
    by_cases ht : (⟨k, hk⟩ : Fin n) ∈ T
    · simp only [ht, ↓reduceIte, decide_eq_true (hm.2 ht)]
      generalize w ⟨k, hk⟩ = b; fin_cases b <;> rfl
    · simp only [ht, ↓reduceIte]
      have : ¬ (k ∈ T.map Fin.valEmbedding) := fun h => ht (hm.1 h)
      simp [this]
  · have : k ∉ T.map Fin.valEmbedding := by
      simp only [Finset.mem_map, Fin.valEmbedding_apply]
      rintro ⟨a, -, rfl⟩; exact hk a.2
    simp [hk, this]

/-- `Statement:` `walsh S (wordTape (levelFlip T w)) = (-1) ^ |S ∩ T| * walsh S (wordTape w)`: every
Walsh product is an eigenvector of every level flip. -/
theorem walsh_wordTape_levelFlip {n : ℕ} (S : Finset ℕ) (T : Finset (Fin n)) (w : Fin n → Fin 2) :
    walsh S (wordTape (levelFlip T w)) =
      (-1) ^ (S ∩ T.map Fin.valEmbedding).card * walsh S (wordTape w) := by
  rw [wordTape_levelFlip, walsh_xor, mul_comm]
  congr 1
  unfold walsh
  simp only [bitChar, decide_eq_true_eq]
  rw [Finset.prod_ite_mem, Finset.prod_const]

/-- the swap of the two letters, as a linear map on `Fin 2 → ℝ`. -/
noncomputable def swapLin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun b : Fin 2 => b + 1)

/-- `Statement:` pulling back along `levelFlip T` is `PiTensorProduct.map` of `swapLin` at the levels in
`T` and the identity elsewhere, through `levelEquiv n`. -/
theorem levelFlip_pullback_eq_map {n : ℕ} (T : Finset (Fin n)) :
    (levelEquiv n).toLinearMap ∘ₗ
        PiTensorProduct.map (fun i => if i ∈ T then swapLin else LinearMap.id) =
      LinearMap.funLeft ℝ ℝ (levelFlip T) ∘ₗ (levelEquiv n).toLinearMap := by
  apply PiTensorProduct.ext
  refine MultilinearMap.ext fun f => ?_
  funext w
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, levelEquiv_tprod, LinearMap.funLeft_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ T <;> simp [h, swapLin, levelFlip, LinearMap.funLeft_apply]

/-- `Statement:` for `a ∉ T`, `levelFlip (insert a T) w = levelFlip {a} (levelFlip T w)`. -/
theorem levelFlip_insert {n : ℕ} (a : Fin n) (T : Finset (Fin n)) (ha : a ∉ T)
    (w : Fin n → Fin 2) : levelFlip (insert a T) w = levelFlip {a} (levelFlip T w) := by
  funext i
  simp only [levelFlip, Finset.mem_insert, Finset.mem_singleton]
  by_cases hi : i = a
  · subst hi; simp [ha]
  · simp [hi]

/-- `Statement:` the converse of `walsh_wordTape_levelFlip`: a real function on depth-`n` words that is
an eigenvector of every single-level flip is a scalar multiple of a Walsh product. -/
theorem eq_smul_walsh_of_levelFlip_eigen {n : ℕ} (f : (Fin n → Fin 2) → ℝ)
    (h : ∀ i : Fin n, ∃ c : ℝ, ∀ w, f (levelFlip {i} w) = c * f w) :
    ∃ S : Finset (Fin n), ∃ a : ℝ, ∀ w, f w = a * walsh (S.map Fin.valEmbedding) (wordTape w) := by
  choose c hc using h
  by_cases hf : ∀ w, f w = 0
  · exact ⟨∅, 0, fun w => by simp [hf w]⟩
  obtain ⟨w0, hw0⟩ := not_forall.1 hf
  have hsq : ∀ i, c i = 1 ∨ c i = -1 := by
    intro i
    have e := hc i (levelFlip {i} w0)
    rw [levelFlip_involutive, hc i w0] at e
    have : (c i * c i - 1) * f w0 = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h1 | h1
    · exact mul_self_eq_one_iff.1 (by linarith)
    · exact absurd h1 hw0
  have key : ∀ (T : Finset (Fin n)) w, f (levelFlip T w) = (∏ i ∈ T, c i) * f w := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro w
      have e : levelFlip (∅ : Finset (Fin n)) w = w := by funext i; simp [levelFlip]
      rw [e]; simp
    | insert a T ha ih =>
      intro w
      rw [levelFlip_insert a T ha, hc, ih, Finset.prod_insert ha]; ring
  refine ⟨Finset.univ.filter (fun i => c i = -1), f (fun _ => 0), fun w => ?_⟩
  have hw : w = levelFlip (Finset.univ.filter fun i => w i = 1) (fun _ => 0) := by
    funext i
    simp only [levelFlip, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : w i = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      show w i = 0
      revert h1; generalize w i = b; fin_cases b <;> decide
  conv_lhs => rw [hw, key]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_filter, walsh, Finset.prod_map, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hwt : wordTape w (Fin.valEmbedding i) = decide (w i = 1) := by
    simp [wordTape, i.2]
  rw [hwt]
  rcases hsq i with h1 | h1 <;> by_cases h2 : w i = 1 <;> simp [h1, h2, bitChar]

/-- the depth-`2` Haar-type function of § D: supported on the words starting `0`, sign on letter `1`. -/
noncomputable def haar2 (w : Fin 2 → Fin 2) : ℝ := if w 0 = 0 then levelSign (w 1) else 0

/-- `Statement:` CONTROL: `haar2` is not an eigenvector of the level-`0` flip. -/
theorem haar_not_levelFlip0_eigen :
    ¬ ∃ c : ℝ, ∀ w : Fin 2 → Fin 2, haar2 (levelFlip {0} w) = c * haar2 w := by
  rintro ⟨c, hc⟩
  have e : levelFlip {0} ![1, 0] = ![0, 0] := by decide
  have := hc ![1, 0]
  rw [e] at this
  simp [haar2, levelSign, bitChar] at this

/-- the vertex flip: flip letter `k` when the letters below `k` read `p`. -/
def vertexFlip {n : ℕ} (k : Fin n) (p : Fin n → Fin 2) (w : Fin n → Fin 2) : Fin n → Fin 2 :=
  if ∀ i : Fin n, i < k → w i = p i then Function.update w k (w k + 1) else w

/-- the vertex flip at the word `0`, depth `2`: flip letter `1` when letter `0` is `0`. -/
def vertexFlipAt0 : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) := vertexFlip 1 (fun _ => 0)

/-- `Statement:` `vertexFlipAt0 w = ![w 0, if w 0 = 0 then w 1 + 1 else w 1]`. -/
theorem vertexFlipAt0_apply (w : Fin 2 → Fin 2) :
    vertexFlipAt0 w = ![w 0, if w 0 = 0 then w 1 + 1 else w 1] := by
  revert w; decide

/-- `Statement:` pulling `levelOne ⊗ Pi.single 1 1` back along `vertexFlipAt0` gives `bellIndicator`. -/
theorem vertexFlipAt0_pullback_bell :
    (fun w => levelEquiv 2 (⨂ₜ[ℝ] i, ![levelOne, Pi.single (1 : Fin 2) (1 : ℝ)] i)
      (vertexFlipAt0 w)) = bellIndicator := by
  funext w
  rw [levelEquiv_tprod, Fin.prod_univ_two, vertexFlipAt0_apply]
  simp only [bellIndicator, Matrix.cons_val_zero, Matrix.cons_val_one, levelOne, one_mul]
  generalize w 0 = a; generalize w 1 = b
  fin_cases a <;> fin_cases b <;> simp

/-- `Statement:` pulling back along `vertexFlipAt0` is not `PiTensorProduct.map` of any family of linear
maps, through `levelEquiv 2`. `Reading:` a controlled flip (the CNOT shape, control value `0`). -/
theorem vertexFlipAt0_not_map :
    ¬ ∃ g : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ∀ t, levelEquiv 2 (PiTensorProduct.map g t) = fun w => levelEquiv 2 t (vertexFlipAt0 w) := by
  rintro ⟨g, hg⟩
  apply bellIndicator_not_pure
  refine ⟨fun i => g i (![levelOne, Pi.single (1 : Fin 2) (1 : ℝ)] i), ?_⟩
  rw [← vertexFlipAt0_pullback_bell, ← hg, PiTensorProduct.map_tprod]

/-- `Statement:` `vertexFlipAt0` is no level flip. -/
theorem vertexFlipAt0_ne_levelFlip : ∀ T : Finset (Fin 2), vertexFlipAt0 ≠ levelFlip T := by
  intro T h
  have h1 := congrFun (congrFun h ![1, 0]) 1
  have h2 := congrFun (congrFun h ![0, 0]) 1
  rw [vertexFlipAt0_apply] at h1 h2
  simp only [levelFlip] at h1 h2
  by_cases hT : (1 : Fin 2) ∈ T <;> simp [hT] at h1 h2

/-- `Statement:` `haar2 (vertexFlipAt0 w) = -haar2 w`. -/
theorem haar2_vertexFlipAt0 (w : Fin 2 → Fin 2) : haar2 (vertexFlipAt0 w) = -haar2 w := by
  rw [vertexFlipAt0_apply]
  simp only [haar2, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize w 0 = a; generalize w 1 = b
  fin_cases a <;> fin_cases b <;> simp [levelSign, bitChar]

/-- `Statement:` `haar2` is fixed by the vertex flip at the word `1`. -/
theorem haar2_vertexFlip_one (w : Fin 2 → Fin 2) :
    haar2 (vertexFlip 1 (fun _ => 1) w) = haar2 w := by
  have hv : ∀ w : Fin 2 → Fin 2, vertexFlip 1 (fun _ => 1) w =
      ![w 0, if w 0 = 1 then w 1 + 1 else w 1] := by decide
  rw [hv]
  simp only [haar2, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize w 0 = a; generalize w 1 = b
  fin_cases a <;> fin_cases b <;> simp

/-- `Statement:` the root flip and `vertexFlipAt0` do not commute at the word `00`. -/
theorem root_vertexFlipAt0_not_comm :
    vertexFlip 0 (fun _ => 0) (vertexFlipAt0 ![0, 0]) ≠
      vertexFlipAt0 (vertexFlip 0 (fun _ => 0) ![0, 0]) := by
  decide

-- Statement: at depth `2` the root flip is the level-`0` flip.
example : (vertexFlip (0 : Fin 2) (fun _ => 0)) = levelFlip {0} := by decide

-- Statement: Mathlib's `IteratedWreathProduct (Multiplicative (ZMod 2)) 2` has `8` elements.
example : Nat.card (IteratedWreathProduct (Multiplicative (ZMod 2)) 2) = 8 := by
  rw [IteratedWreathProduct.card]; simp

/-- `Statement:` `∑ i : Fin n, 2 ^ i + 1 = 2 ^ n` in `ℕ`. -/
theorem sum_two_pow_add_one (n : ℕ) : (∑ i : Fin n, 2 ^ (i : ℕ)) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; omega

/-- `Statement:` flipping every letter sends `wordResidue n w` to `-1 - wordResidue n w`.
`Reading:` the depth-`n` counterpart of `padicTape_neg_one_sub` (`ZeroParadox/Order/DieBranches.lean`
§ V). -/
theorem wordResidue_flipAll (n : ℕ) (w : Fin n → Fin 2) :
    wordResidue n (fun i => w i + 1) = -1 - wordResidue n w := by
  rw [eq_sub_iff_add_eq]
  unfold wordResidue
  rw [← Nat.cast_add, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply,
    ← Finset.sum_add_distrib]
  have hpt : ∀ i : Fin n, ((w i + 1 : Fin 2) : ℕ) * 2 ^ (i : ℕ) + (w i : ℕ) * 2 ^ (i : ℕ) =
      2 ^ (i : ℕ) := by
    intro i; generalize w i = b; fin_cases b <;> simp
  rw [Finset.sum_congr rfl fun i _ => hpt i]
  have h := sum_two_pow_add_one n
  have : ((∑ i : Fin n, 2 ^ (i : ℕ) : ℕ) : ZMod (2 ^ n)) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]
  linear_combination this

-- Statement: CONTROL: the level-`0` flip alone is not `r ↦ -1 - r` at depth `2` (the word `00`).
example : wordResidue 2 (levelFlip {0} ![0, 0]) ≠ -1 - wordResidue 2 ![0, 0] := by decide

/-! ### § F. Which bijections act factorwise -/

/-- a bijection of depth-`n` words preserving and reflecting agreement on the first `k` letters, every
`k ≤ n`: an automorphism of the depth-`n` binary tree, read on its leaves. -/
def IsTreeAut {n : ℕ} (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) : Prop :=
  Function.Bijective σ ∧ ∀ k : Fin (n + 1), ∀ w w' : Fin n → Fin 2,
    (∀ i : Fin n, i.val < k.val → σ w i = σ w' i) ↔ (∀ i : Fin n, i.val < k.val → w i = w' i)

/-- `σ` acts letter by letter: `(σ w) i = τ i (w i)`. -/
def IsProductMap {n : ℕ} (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) : Prop :=
  ∃ τ : Fin n → Fin 2 → Fin 2, ∀ w i, σ w i = τ i (w i)

/-- pulling back along `σ` is `PiTensorProduct.map g` for some family `g`, through `levelEquiv n`. -/
def ActsFactorwise {n : ℕ} (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) : Prop :=
  ∃ g : Fin n → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
    ∀ t, levelEquiv n (PiTensorProduct.map g t) = fun w => levelEquiv n t (σ w)

/-- `Statement:` `levelFlip T` is a product map. -/
theorem levelFlip_isProductMap {n : ℕ} (T : Finset (Fin n)) : IsProductMap (levelFlip T) :=
  ⟨fun i b => if i ∈ T then b + 1 else b, fun _ _ => rfl⟩

/-- `Statement:` `levelFlip T w i = levelFlip T w' i ↔ w i = w' i`. -/
theorem levelFlip_apply_eq_iff {n : ℕ} (T : Finset (Fin n)) (w w' : Fin n → Fin 2) (i : Fin n) :
    levelFlip T w i = levelFlip T w' i ↔ w i = w' i := by
  unfold levelFlip
  by_cases h : i ∈ T <;> simp [h]

/-- `Statement:` every level flip is a tree automorphism. -/
theorem levelFlip_isTreeAut {n : ℕ} (T : Finset (Fin n)) : IsTreeAut (levelFlip T) :=
  ⟨(levelFlip_involutive T).bijective, fun _ w w' =>
    forall_congr' fun i => imp_congr_right fun _ => levelFlip_apply_eq_iff T w w' i⟩

/-- `Statement:` a map `f : Fin 2 → Fin 2` with `f 0 ≠ f 1` is `b ↦ b + 1` if `f 0 = 1`, else the
identity. -/
theorem fin2_inj_cases :
    ∀ f : Fin 2 → Fin 2, f 0 ≠ f 1 → ∀ b, f b = if f 0 = 1 then b + 1 else b := by
  decide

/-- `Statement:` a map of depth-`n` words is a bijective product map iff it is a level flip. -/
theorem isProductMap_bijective_iff {n : ℕ} (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) :
    IsProductMap σ ∧ Function.Bijective σ ↔ ∃ T : Finset (Fin n), σ = levelFlip T := by
  constructor
  · rintro ⟨⟨τ, hτ⟩, hσ⟩
    have hne : ∀ i, τ i 0 ≠ τ i 1 := by
      intro i h
      have e : σ (fun _ => 0) = σ (Function.update (fun _ => 0) i 1) := by
        funext j
        rw [hτ, hτ]
        by_cases hj : j = i
        · subst hj; simp [h]
        · simp [Function.update_of_ne hj]
      have := congrFun (hσ.1 e) i
      simp at this
    refine ⟨Finset.univ.filter fun i => τ i 0 = 1, ?_⟩
    funext w i
    rw [hτ, fin2_inj_cases (τ i) (hne i)]
    simp [levelFlip]
  · rintro ⟨T, rfl⟩
    exact ⟨levelFlip_isProductMap T, (levelFlip_involutive T).bijective⟩

/-- `Statement:` a product of letterwise bijections is a level flip. -/
theorem prod_of_bijections_is_levelFlip {n : ℕ} (τ : Fin n → Fin 2 → Fin 2)
    (hτ : ∀ i, Function.Bijective (τ i)) :
    ∃ T : Finset (Fin n), (fun w i => τ i (w i)) = levelFlip T :=
  (isProductMap_bijective_iff _).1 ⟨⟨τ, fun _ _ => rfl⟩,
    (Equiv.piCongrRight fun i => Equiv.ofBijective _ (hτ i)).bijective⟩

/-- `Statement:` a product map acts factorwise. -/
theorem actsFactorwise_of_isProductMap {n : ℕ} {σ : (Fin n → Fin 2) → (Fin n → Fin 2)}
    (h : IsProductMap σ) : ActsFactorwise σ := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨fun i => LinearMap.funLeft ℝ ℝ (τ i), ?_⟩
  have H : (levelEquiv n).toLinearMap ∘ₗ
      PiTensorProduct.map (fun i => LinearMap.funLeft ℝ ℝ (τ i)) =
      LinearMap.funLeft ℝ ℝ σ ∘ₗ (levelEquiv n).toLinearMap := by
    apply PiTensorProduct.ext
    refine MultilinearMap.ext fun f => ?_
    funext w
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.map_tprod, levelEquiv_tprod, LinearMap.funLeft_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hτ]
  intro t
  exact LinearMap.congr_fun H t

/-- `Statement:` if `∏ i, A i (v i)` is the indicator of the word `c`, then `A i b ≠ 0 ↔ b = c i`. -/
theorem prod_eq_indicator_support {n : ℕ} (A : Fin n → Fin 2 → ℝ) (c : Fin n → Fin 2)
    (h : ∀ v, ∏ i, A i (v i) = if v = c then 1 else 0) : ∀ i b, A i b ≠ 0 ↔ b = c i := by
  have hc : ∏ i, A i (c i) = 1 := by rw [h]; simp
  have hnz : ∀ j, A j (c j) ≠ 0 := fun j hj => by
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj] at hc; exact zero_ne_one hc
  intro i b
  constructor
  · intro hb
    by_contra hbc
    have e := h (Function.update c i b)
    have hneq : Function.update c i b ≠ c := fun e' => hbc (by
      have := congrFun e' i; simpa using this)
    simp only [hneq, ↓reduceIte] at e
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 e
    by_cases hji : j = i
    · subst hji; rw [Function.update_self] at hj; exact hb hj
    · rw [Function.update_of_ne hji] at hj; exact hnz j hj
  · rintro rfl; exact hnz i

/-- `Statement:` a map acting factorwise is a product map. -/
theorem isProductMap_of_actsFactorwise {n : ℕ} {σ : (Fin n → Fin 2) → (Fin n → Fin 2)}
    (h : ActsFactorwise σ) : IsProductMap σ := by
  obtain ⟨g, hg⟩ := h
  have key : ∀ u : Fin n → Fin 2, ∀ i b, g i (Pi.single b 1) (u i) ≠ 0 ↔ b = σ u i := by
    intro u
    refine prod_eq_indicator_support (fun i b => g i (Pi.single b 1) (u i)) (σ u) fun v => ?_
    have e := congrFun (hg (⨂ₜ[ℝ] i, Pi.single (v i) (1 : ℝ))) u
    rw [PiTensorProduct.map_tprod, levelEquiv_tprod, levelEquiv_tprod_single] at e
    rw [e, Pi.single_apply]
    simp only [eq_comm]
  refine ⟨fun i b => σ (fun _ => b) i, fun u i => ?_⟩
  have h1 := (key u i (σ u i)).2 rfl
  have h2 := key (fun _ => u i) i (σ u i)
  exact h2.1 h1

/-- `Statement:` for any map `σ` of depth-`n` words, `ActsFactorwise σ ↔ IsProductMap σ`. -/
theorem actsFactorwise_iff_isProductMap {n : ℕ} (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) :
    ActsFactorwise σ ↔ IsProductMap σ :=
  ⟨isProductMap_of_actsFactorwise, actsFactorwise_of_isProductMap⟩

/-- `Statement:` a bijection of depth-`n` words acts factorwise iff it is a level flip.
`Reading:` level flips are the Pauli-X strings; vertex flips below the root are controlled flips. -/
theorem actsFactorwise_iff_levelFlip_of_bijective {n : ℕ} {σ : (Fin n → Fin 2) → (Fin n → Fin 2)}
    (hσ : Function.Bijective σ) : ActsFactorwise σ ↔ ∃ T : Finset (Fin n), σ = levelFlip T := by
  rw [actsFactorwise_iff_isProductMap, ← isProductMap_bijective_iff]
  exact ⟨fun h => ⟨h, hσ⟩, And.left⟩

/-- `Statement:` a tree automorphism acts factorwise iff it is a level flip. -/
theorem IsTreeAut.actsFactorwise_iff {n : ℕ} {σ : (Fin n → Fin 2) → (Fin n → Fin 2)}
    (hσ : IsTreeAut σ) : ActsFactorwise σ ↔ ∃ T : Finset (Fin n), σ = levelFlip T :=
  actsFactorwise_iff_levelFlip_of_bijective hσ.1

/-- `Statement:` a bijection acting factorwise is a tree automorphism. -/
theorem isTreeAut_of_actsFactorwise_bijective {n : ℕ} {σ : (Fin n → Fin 2) → (Fin n → Fin 2)}
    (h : ActsFactorwise σ) (hσ : Function.Bijective σ) : IsTreeAut σ := by
  obtain ⟨T, rfl⟩ := (actsFactorwise_iff_levelFlip_of_bijective hσ).1 h
  exact levelFlip_isTreeAut T

/-- `Statement:` CONTROL: at depth `n ≤ 1` every map of words is a product map. -/
theorem isProductMap_of_le_one {n : ℕ} (hn : n ≤ 1) (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) :
    IsProductMap σ := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  refine ⟨fun i b => σ (fun _ => b) i, fun w i => ?_⟩
  have : w = fun _ => w i := funext fun j => congrArg w (Subsingleton.elim j i)
  conv_lhs => rw [this]

/-- `Statement:` CONTROL: at depth `n ≤ 1` every bijection of words is a level flip. -/
theorem levelFlip_of_bijective_le_one {n : ℕ} (hn : n ≤ 1) {σ : (Fin n → Fin 2) → (Fin n → Fin 2)}
    (hσ : Function.Bijective σ) : ∃ T : Finset (Fin n), σ = levelFlip T :=
  (isProductMap_bijective_iff σ).1 ⟨isProductMap_of_le_one hn σ, hσ⟩

/-- `Statement:` CONTROL: `vertexFlipAt0` is a tree automorphism. -/
theorem vertexFlipAt0_isTreeAut : IsTreeAut vertexFlipAt0 := by
  unfold IsTreeAut vertexFlipAt0 vertexFlip
  decide

-- Statement: CONTROL: `vertexFlipAt0` does not act factorwise; this is `vertexFlipAt0_not_map`.
example : ¬ ActsFactorwise vertexFlipAt0 := vertexFlipAt0_not_map

/-- `Statement:` CONTROL: for `0 < n`, the constant map to the all-`0` word acts factorwise and is no
level flip. -/
theorem const_actsFactorwise_not_levelFlip {n : ℕ} (hn : 0 < n) :
    ActsFactorwise (fun _ : Fin n → Fin 2 => fun _ : Fin n => (0 : Fin 2)) ∧
      ∀ T : Finset (Fin n), (fun _ : Fin n → Fin 2 => fun _ : Fin n => (0 : Fin 2)) ≠ levelFlip T := by
  refine ⟨actsFactorwise_of_isProductMap ⟨fun _ _ => 0, fun _ _ => rfl⟩, fun T hT => ?_⟩
  have hinj := (levelFlip_involutive T).injective
  rw [← hT] at hinj
  have := congrFun (@hinj (fun _ => 0) (fun _ => 1) rfl) ⟨0, hn⟩
  simp at this

/-- `Statement:` CONTROL: exchanging the two letters at depth `2` is a bijection that does not act
factorwise. -/
theorem levelSwap_not_actsFactorwise :
    Function.Bijective (fun w : Fin 2 → Fin 2 => ![w 1, w 0]) ∧
      ¬ ActsFactorwise (fun w : Fin 2 → Fin 2 => ![w 1, w 0]) := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨τ, hτ⟩ := isProductMap_of_actsFactorwise h
  have h1 := hτ ![0, 0] 0
  have h2 := hτ ![0, 1] 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  exact absurd (h1.trans h2.symm) (by decide)

/-- `Statement:` `T ↦ levelFlip T` is injective. -/
theorem levelFlip_injective {n : ℕ} : Function.Injective (levelFlip (n := n)) := by
  intro T U h
  ext i
  have := congrFun (congrFun h (fun _ => 0)) i
  unfold levelFlip at this
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [hT, hU] at this ⊢

/-- `Statement:` there are `2 ^ n` level flips at depth `n`. -/
theorem card_levelFlips (n : ℕ) : Nat.card (Set.range (levelFlip (n := n))) = 2 ^ n := by
  rw [Nat.card_range_of_injective levelFlip_injective]
  simp

/-- `IsTreeAut` is decidable. -/
instance instDecidableIsTreeAut {n : ℕ} (σ : (Fin n → Fin 2) → (Fin n → Fin 2)) :
    Decidable (IsTreeAut σ) := by
  unfold IsTreeAut; infer_instance

set_option maxHeartbeats 4000000 in
-- the kernel `decide` below enumerates all `256` self-maps of the four depth-`2` words
/-- `Statement:` there are `8` tree automorphisms at depth `2`. -/
theorem card_treeAut_two :
    Fintype.card {σ : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) // IsTreeAut σ} = 8 := by
  decide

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
#print axioms fin2_add_one_add_one
#print axioms levelFlip
#print axioms levelFlip_involutive
#print axioms levelFlip_comm
#print axioms wordTape_levelFlip
#print axioms walsh_wordTape_levelFlip
#print axioms swapLin
#print axioms levelFlip_pullback_eq_map
#print axioms levelFlip_insert
#print axioms eq_smul_walsh_of_levelFlip_eigen
#print axioms haar2
#print axioms haar_not_levelFlip0_eigen
#print axioms vertexFlip
#print axioms vertexFlipAt0
#print axioms vertexFlipAt0_apply
#print axioms vertexFlipAt0_pullback_bell
#print axioms vertexFlipAt0_not_map
#print axioms vertexFlipAt0_ne_levelFlip
#print axioms haar2_vertexFlipAt0
#print axioms haar2_vertexFlip_one
#print axioms root_vertexFlipAt0_not_comm
#print axioms sum_two_pow_add_one
#print axioms wordResidue_flipAll
#print axioms IsTreeAut
#print axioms IsProductMap
#print axioms ActsFactorwise
#print axioms levelFlip_isProductMap
#print axioms levelFlip_apply_eq_iff
#print axioms levelFlip_isTreeAut
#print axioms fin2_inj_cases
#print axioms isProductMap_bijective_iff
#print axioms prod_of_bijections_is_levelFlip
#print axioms actsFactorwise_of_isProductMap
#print axioms prod_eq_indicator_support
#print axioms isProductMap_of_actsFactorwise
#print axioms actsFactorwise_iff_isProductMap
#print axioms actsFactorwise_iff_levelFlip_of_bijective
#print axioms IsTreeAut.actsFactorwise_iff
#print axioms isTreeAut_of_actsFactorwise_bijective
#print axioms isProductMap_of_le_one
#print axioms levelFlip_of_bijective_le_one
#print axioms vertexFlipAt0_isTreeAut
#print axioms const_actsFactorwise_not_levelFlip
#print axioms levelSwap_not_actsFactorwise
#print axioms levelFlip_injective
#print axioms card_levelFlips
#print axioms instDecidableIsTreeAut
#print axioms card_treeAut_two
end PurityCheck
