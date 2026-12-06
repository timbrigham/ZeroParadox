import ZeroParadox.State.QubitMerminSquare
import ZeroParadox.Multihomed.TwoAdicBend
import Mathlib.Tactic

/-!
# Twisted commutation from an eigenfunction of a pullback: a common shape of the Walsh, 2-adic and logarithmic-spiral twist identities

## Engineer's Take

A sub-file of the qubit work. See the Engineer's Take in `ZeroParadox/State/QubitCHSH.lean`.

---
## Formal Overview (AI-assisted)
§ I `weyl_eigen` (values in any semigroup) and its specializations. §§ II–V re-derive five corpus
identities in this common shape (`walsh_wordTape_levelFlip`, `phaseZ_shiftX`, `dTwist_conj_mul`,
`bendTwist_conj`, `bendFive_conj`); each instance's content is its eigen property. § VI: controls.
Sources: `ZeroParadox/Multihomed/WeylTwist.md`. `Reading:` shared mathematics; no physical claim.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ### § I. The eigenfunction lemma -/

/-- `Statement:` for `φ ∘ σ = λ · φ`, `(M_φ f) ∘ σ = λ · M_φ (f ∘ σ)`, `M_φ` multiplication by `φ`,
over any semigroup of values. -/
theorem weyl_eigen {X M : Type*} [Semigroup M] (σ : X → X) (φ : X → M) (l : M)
    (hφ : ∀ x, φ (σ x) = l * φ x) (f : X → M) :
    (fun x => φ x * f x) ∘ σ = fun x => l * (φ x * f (σ x)) := by
  funext x; simp only [Function.comp_apply, hφ, mul_assoc]

/-- `Statement:` `weyl_eigen` with noncommuting values, at `Matrix (Fin 2) (Fin 2) ℤ`. -/
example (A : Matrix (Fin 2) (Fin 2) ℤ) (f : ℕ → Matrix (Fin 2) (Fin 2) ℤ) :
    (fun n => A ^ n * f n) ∘ Nat.succ = fun n => A * (A ^ n * f (Nat.succ n)) :=
  weyl_eigen Nat.succ (A ^ ·) A (fun n => pow_succ' A n) f

/-- `Statement:` `weyl_eigen` at `σ = (g • ·)`, for `φ` a `χ`-eigenfunction of a monoid action. -/
theorem weyl_action {G X M : Type*} [Monoid G] [MulAction G X] [Semigroup M]
    (φ : X → M) (χ : G → M) (hφ : ∀ (g : G) x, φ (g • x) = χ g * φ x) (g : G) (f : X → M) :
    (fun x => φ x * f x) ∘ (g • ·) = fun x => χ g * (φ x * f (g • x)) :=
  weyl_eigen (g • ·) φ (χ g) (hφ g) f

/-- `Statement:` `weyl_eigen` at `σ = (g * ·)`, `φ = χ` a multiplicative character. -/
theorem weyl_char {G M : Type*} [MulOneClass G] [Monoid M] (χ : G →* M) (g : G)
    (f : G → M) :
    (fun x => χ x * f x) ∘ (g * ·) = fun x => χ g * (χ x * f (g * x)) :=
  weyl_eigen (g * ·) χ (χ g) (fun x => map_mul χ g x) f

/-- `Statement:` `weyl_eigen` at `σ = (g + ·)`, `φ = ψ` an additive character (`AddChar`). -/
theorem weyl_addChar {G M : Type*} [AddMonoid G] [Monoid M] (ψ : AddChar G M) (g : G)
    (f : G → M) :
    (fun x => ψ x * f x) ∘ (g + ·) = fun x => ψ g * (ψ x * f (g + x)) :=
  weyl_eigen (g + ·) ψ (ψ g) (fun x => ψ.map_add_eq_mul g x) f

/-! ### § II. Walsh characters and level flips -/

/-- `Statement:` `wordTape (a + b) = xor (wordTape a) (wordTape b)` pointwise. -/
theorem wordTape_add {n : ℕ} (a b : Fin n → Fin 2) (k : ℕ) :
    wordTape (a + b) k = xor (wordTape a k) (wordTape b k) := by
  unfold wordTape
  by_cases hk : k < n
  · simp only [hk, dite_true, Pi.add_apply]
    have key : ∀ x y : Fin 2, decide (x + y = 1) = xor (decide (x = 1)) (decide (y = 1)) := by
      decide
    exact key _ _
  · simp [hk]

/-- `Statement:` `w ↦ walsh S (wordTape w)` as an additive character of `(Fin n → Fin 2)`. -/
noncomputable def walshChar (n : ℕ) (S : Finset ℕ) : AddChar (Fin n → Fin 2) ℝ where
  toFun w := walsh S (wordTape w)
  map_zero_eq_one' := by
    unfold walsh
    refine Finset.prod_eq_one fun k _ => ?_
    unfold wordTape; split <;> simp [bitChar]
  map_add_eq_mul' a b := by
    rw [← walsh_xor]; congr 1; funext k; exact wordTape_add a b k

/-- `Statement:` the indicator word of `T`: `1` on `T`, `0` off it. -/
def levelInd {n : ℕ} (T : Finset (Fin n)) : Fin n → Fin 2 := fun i => if i ∈ T then 1 else 0

/-- `Statement:` `levelFlip T w = levelInd T + w`. -/
theorem levelFlip_eq_add {n : ℕ} (T : Finset (Fin n)) (w : Fin n → Fin 2) :
    levelFlip T w = levelInd T + w := by
  funext i; simp only [levelFlip, levelInd, Pi.add_apply]
  split <;> simp [add_comm]

/-- `Statement:` `walshChar n S (levelInd T) = (-1) ^ |S ∩ T|`. -/
theorem walshChar_levelInd {n : ℕ} (S : Finset ℕ) (T : Finset (Fin n)) :
    walshChar n S (levelInd T) = (-1) ^ (S ∩ T.map Fin.valEmbedding).card := by
  have h0 : levelInd T = levelFlip T 0 := by
    funext i; simp only [levelInd, levelFlip, Pi.zero_apply]; split <;> simp
  have ht : wordTape (levelInd T) = fun k => decide (k ∈ T.map Fin.valEmbedding) := by
    rw [h0, wordTape_levelFlip]; funext k
    have : wordTape (0 : Fin n → Fin 2) k = false := by unfold wordTape; split <;> simp
    simp [this]
  show walsh S (wordTape (levelInd T)) = _
  rw [ht]; unfold walsh
  simp only [bitChar, decide_eq_true_eq]
  rw [Finset.prod_ite_mem, Finset.prod_const]

/-- `Statement:` `weyl_addChar` at `f = 1` gives `walsh_wordTape_levelFlip`
(`ZeroParadox/Information/WalshTensor.lean`). -/
theorem walsh_levelFlip_via_weyl {n : ℕ} (S : Finset ℕ) (T : Finset (Fin n)) (w : Fin n → Fin 2) :
    walsh S (wordTape (levelFlip T w)) =
      (-1) ^ (S ∩ T.map Fin.valEmbedding).card * walsh S (wordTape w) := by
  have := congrFun (weyl_addChar (walshChar n S) (levelInd T) (fun _ => 1)) w
  simp only [Function.comp_apply, mul_one, walshChar_levelInd] at this
  rw [levelFlip_eq_add]; exact this

/-- `Statement:` `weyl_addChar` with `χ(g)² = 1` gives `phaseZ_shiftX`
(`ZeroParadox/State/QubitMerminSquare.lean`). -/
theorem phaseZ_shiftX_via_weyl {n : ℕ} (S : Finset ℕ) (T : Finset (Fin n))
    (f : (Fin n → Fin 2) → ℝ) :
    phaseZ S (shiftX T f) =
      ((-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card) • shiftX T (phaseZ S f) := by
  have hw := weyl_addChar (walshChar n S) (levelInd T) f
  have hT : levelFlip T = (levelInd T + ·) := funext (levelFlip_eq_add T)
  have hc : ((-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card) *
      ((-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  funext w
  have := congrFun hw w
  simp only [Function.comp_apply, walshChar_levelInd] at this
  simp only [phaseZ, shiftX, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hT]
  have e : walsh S (wordTape (levelInd T + w)) * f (levelInd T + w) =
      (-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card *
        (walsh S (wordTape w) * f (levelInd T + w)) :=
    this
  linear_combination (-((-1 : ℝ) ^ (S ∩ T.map Fin.valEmbedding).card)) * e -
    (walsh S (wordTape w) * f (levelInd T + w)) * hc

/-! ### § III. The 2-adic twist -/

/-- `Statement:` `c ↦ u ^ v(c)` as a character of `ℚ_[2]ˣ`, for `u ≠ 0`. -/
noncomputable def twoAdicChar (u : ℚ_[2]) (hu0 : u ≠ 0) : ℚ_[2]ˣ →* ℚ_[2] where
  toFun c := u ^ (c : ℚ_[2]).valuation
  map_one' := by simp
  map_mul' a b := by
    simp only [Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, zpow_add₀ hu0]

/-- `Statement:` `weyl_char` at `f = Units.val` gives `dTwist_conj_mul` on `ℚ_[2]ˣ`, for `u ≠ 0`. -/
theorem dTwist_conj_units {u : ℚ_[2]} (hu0 : u ≠ 0) (c z : ℚ_[2]ˣ) :
    dTwist u (c * z) = (u ^ (c : ℚ_[2]).valuation * c) * dTwist u z := by
  have := congrFun (weyl_char (twoAdicChar u hu0) c (fun x => (x : ℚ_[2]))) z
  simp only [Function.comp_apply, Units.val_mul] at this
  change u ^ ((c : ℚ_[2]) * z).valuation * ((c : ℚ_[2]) * z) =
    u ^ (c : ℚ_[2]).valuation * (u ^ (z : ℚ_[2]).valuation * ((c : ℚ_[2]) * z)) at this
  unfold dTwist; rw [this]; ring

/-- `Statement:` `dTwist_conj_mul` (`ZeroParadox/Multihomed/TwoAdicBend.lean`), from
`dTwist_conj_units` with `z = 0` of `ℚ_[2]` handled separately. -/
theorem dTwist_conj_mul_via_weyl {u c : ℚ_[2]} (hu : ‖u‖ = 1) (hc : c ≠ 0) (z : ℚ_[2]) :
    dTwist u (c * z) = (u ^ c.valuation * c) * dTwist u z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dTwist]
  · exact dTwist_conj_units (tb_ne_zero_of_norm_one hu) (Units.mk0 c hc) (Units.mk0 z hz)

/-- `Statement:` `dTwist_conj_mul` with `‖u‖ = 1` weakened to `u ≠ 0` and `c ≠ 0` dropped. -/
theorem dTwist_conj_mul_of_ne_zero {u : ℚ_[2]} (hu0 : u ≠ 0) (c z : ℚ_[2]) :
    dTwist u (c * z) = (u ^ c.valuation * c) * dTwist u z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [dTwist]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dTwist]
  · exact dTwist_conj_units hu0 (Units.mk0 c hc) (Units.mk0 z hz)

/-- `Statement:` CONTROL: at `u = 0`, `c = 2`, `z = 1/2` the identity of
`dTwist_conj_mul_of_ne_zero` fails (`1 ≠ 0`). -/
theorem dTwist_conj_mul_fails_zero :
    dTwist 0 ((2 : ℚ_[2]) * (1 / 2)) ≠
      ((0 : ℚ_[2]) ^ (2 : ℚ_[2]).valuation * 2) * dTwist 0 (1 / 2) := by
  have h1 : (2 : ℚ_[2]) * (1 / 2) = 1 := by norm_num
  rw [h1, tb_val_two]; simp [dTwist]

/-! ### § IV. The logarithmic-spiral twist over `ℂ` -/

/-- `Statement:` `c ↦ exp (i α log ‖c‖)` as a character of `ℂˣ`. -/
noncomputable def bendChar (α : ℝ) : ℂˣ →* ℂ where
  toFun c := Complex.exp (((α * Real.log ‖(c : ℂ)‖ : ℝ) : ℂ) * Complex.I)
  map_one' := by simp
  map_mul' a b := by
    simp only [Units.val_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 a.ne_zero) (norm_ne_zero_iff.2 b.ne_zero), ← Complex.exp_add]
    congr 1; push_cast; ring

/-- `Statement:` `weyl_char` at `f = Units.val` gives `bendTwist_conj` on `ℂˣ`. -/
theorem bendTwist_conj_units (α : ℝ) (c z : ℂˣ) :
    bendTwist α (c * z) =
      (c * Complex.exp (((α * Real.log ‖(c : ℂ)‖ : ℝ) : ℂ) * Complex.I)) * bendTwist α z := by
  have := congrFun (weyl_char (bendChar α) c (fun x => (x : ℂ))) z
  simp only [Function.comp_apply, Units.val_mul] at this
  change Complex.exp (((α * Real.log ‖(c : ℂ) * z‖ : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * z) =
    Complex.exp (((α * Real.log ‖(c : ℂ)‖ : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((α * Real.log ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * z)) at this
  unfold bendTwist; rw [mul_comm _ (Complex.exp _), this]; ring

/-- `Statement:` `bendTwist_conj` (`ZeroParadox/Multihomed/BendDie.lean`), from
`bendTwist_conj_units` with `z = 0` of `ℂ` handled separately. -/
theorem bendTwist_conj_via_weyl (α : ℝ) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    bendTwist α (c * z) =
      (c * Complex.exp (((α * Real.log ‖c‖ : ℝ) : ℂ) * Complex.I)) * bendTwist α z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [bendTwist]
  · exact bendTwist_conj_units α (Units.mk0 c hc) (Units.mk0 z hz)

/-- `Statement:` `bendTwist_conj` with `c ≠ 0` dropped. -/
theorem bendTwist_conj_all (α : ℝ) (c z : ℂ) :
    bendTwist α (c * z) =
      (c * Complex.exp (((α * Real.log ‖c‖ : ℝ) : ℂ) * Complex.I)) * bendTwist α z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [bendTwist]
  · exact bendTwist_conj_via_weyl α hc z

/-! ### § V. The five-sector map: an eigenfunction that is not a character -/

/-- `Statement:` for `z ≠ 0`, `ζ ^ sector (ζ z) = ζ · ζ ^ sector z`. -/
theorem bendSectorMult_eigen {z : ℂ} (hz : z ≠ 0) :
    bendZeta ^ bendSector (bendZeta * z) = bendZeta * bendZeta ^ bendSector z := by
  obtain ⟨m, hm⟩ := bend_sector_shift 1 hz
  rw [zpow_one] at hm
  rw [hm, bendZeta_zpow_add_five, zpow_add_one₀ bendZeta_ne_zero, mul_comm]

/-- `Statement:` `weyl_eigen` at `σ = (ζ * ·)`, `λ = ζ` gives `bendFive_conj`
(`ZeroParadox/Multihomed/BendDie.lean`) on `ℂˣ`. -/
theorem bendFive_conj_via_weyl (z : ℂˣ) :
    bendFiveFwd (bendZeta * z) = bendZeta ^ 2 * bendFiveFwd z := by
  let ζu : ℂˣ := Units.mk0 bendZeta bendZeta_ne_zero
  have := congrFun (weyl_eigen (ζu * ·) (fun x : ℂˣ => bendZeta ^ bendSector (x : ℂ)) bendZeta
    (fun x => by simpa [ζu] using bendSectorMult_eigen x.ne_zero) (fun x => (x : ℂ))) z
  simp only [Function.comp_apply, Units.val_mul, ζu, Units.val_mk0] at this
  unfold bendFiveFwd; rw [this]; ring

/-- `Statement:` `bendFive_conj` on all of `ℂ`: `weyl_char` at the identity character, `λ = ζ`,
with the sector multiplier as the free function `f` (`bendSectorMult_eigen` off `0` of `ℂ`). -/
theorem bendFive_conj_via_weylChar (z : ℂ) :
    bendFiveFwd (bendZeta * z) = bendZeta ^ 2 * bendFiveFwd z := by
  have h := congrFun (weyl_char (MonoidHom.id ℂ) bendZeta (fun x => bendZeta ^ bendSector x)) z
  simp only [Function.comp_apply, MonoidHom.id_apply] at h
  unfold bendFiveFwd
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [mul_comm (bendZeta ^ bendSector (bendZeta * z)), h, bendSectorMult_eigen hz]; ring

/-! ### § VI. Controls -/

/-- `Statement:` CONTROL: `z ↦ ζ ^ sector z` is not a character of `ℂˣ`: `φ(-1) φ(-1) ≠ φ(1)`. -/
theorem bendSectorMult_not_char :
    bendZeta ^ bendSector (-1) * bendZeta ^ bendSector (-1) ≠
      bendZeta ^ bendSector ((-1) * (-1)) := by
  have h1 : bendSector (-1) = 2 := by
    have : Real.pi * 5 / (2 * Real.pi) = 5 / 2 := by field_simp
    unfold bendSector; rw [Complex.arg_neg_one, this, Int.floor_eq_iff]
    constructor <;> norm_num
  have h0 : bendSector ((-1) * (-1)) = 0 := by
    unfold bendSector; norm_num
  rw [h1, h0, ← zpow_add₀ bendZeta_ne_zero, zpow_zero, bendZeta_zpow]
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have him := congrArg Complex.im hk
  simp only [Int.reduceAdd, Int.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_div, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_im,
    zero_mul, add_zero, zero_div, Complex.I_im, mul_one, Complex.I_re, Complex.intCast_re,
    Complex.intCast_im, sub_self] at him
  have hz : ((4 : ℝ) - 5 * k) * Real.pi = 0 := by linarith [him]
  rcases mul_eq_zero.1 hz with h4 | h4
  · have : (4 : ℤ) = 5 * k := by exact_mod_cast (by linarith : (4 : ℝ) = 5 * k)
    omega
  · exact Real.pi_ne_zero h4

/-- `Statement:` CONTROL: at `0` of `ℚ_[2]`, for `u = 3` along `z ↦ 2 z`, the multiplier
`z ↦ 3 ^ v(z)` fails the eigen-equation, since Mathlib's `Padic.valuation 0 = 0`; the twist
identity holds there (`dTwist_conj_mul_of_ne_zero`). -/
theorem dTwistMult_not_eigen_zero :
    (3 : ℚ_[2]) ^ ((2 : ℚ_[2]) * 0).valuation ≠
      (3 : ℚ_[2]) ^ (2 : ℚ_[2]).valuation * (3 : ℚ_[2]) ^ (0 : ℚ_[2]).valuation := by
  rw [tb_val_two]; norm_num

/-- `Statement:` CONTROL: at `0` of `ℂ`, for `α = π` along `z ↦ e z`, the multiplier
`z ↦ exp (i π log ‖z‖)` fails the eigen-equation, since Mathlib's `Real.log 0 = 0`; the twist
identity holds there (`bendTwist_conj_all`). -/
theorem bendTwistMult_not_eigen_zero :
    Complex.exp (((Real.pi * Real.log ‖((Real.exp 1 : ℝ) : ℂ) * 0‖ : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp (((Real.pi * Real.log ‖((Real.exp 1 : ℝ) : ℂ)‖ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * Real.log ‖(0 : ℂ)‖ : ℝ) : ℂ) * Complex.I) := by
  have he : ‖((Real.exp 1 : ℝ) : ℂ)‖ = Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
  rw [mul_zero, norm_zero, Real.log_zero, he, Real.log_exp, mul_zero, mul_one]
  push_cast
  rw [zero_mul, Complex.exp_zero, mul_one, Complex.exp_pi_mul_I]
  norm_num

/-- `Statement:` the indicator of `0` on `ZMod 3`. -/
def indZ3 (x : ZMod 3) : ℤ := if x = 0 then 1 else 0

/-- `Statement:` CONTROL: no `l : ℤ` makes `weyl_eigen`'s conclusion hold for `φ = indZ3`,
`σ = (1 + ·)`, `f = 1`; at `f = 1` that conclusion is the eigen-equation itself. -/
theorem control_indicator :
    ¬ ∃ l : ℤ, (fun x => indZ3 x * (1 : ℤ)) ∘ ((1 : ZMod 3) + ·) =
      fun x => l * (indZ3 x * (1 : ℤ)) := by
  rintro ⟨l, h⟩
  have := congrFun h 2
  have h3 : (1 + 2 : ZMod 3) = 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  simp [indZ3, h3, h2] at this

end ZeroParadox

section PurityCheck
open ZeroParadox
#print axioms weyl_eigen
#print axioms weyl_action
#print axioms weyl_char
#print axioms weyl_addChar
#print axioms wordTape_add
#print axioms walshChar
#print axioms levelInd
#print axioms levelFlip_eq_add
#print axioms walshChar_levelInd
#print axioms walsh_levelFlip_via_weyl
#print axioms phaseZ_shiftX_via_weyl
#print axioms twoAdicChar
#print axioms dTwist_conj_units
#print axioms dTwist_conj_mul_via_weyl
#print axioms bendChar
#print axioms bendTwist_conj_units
#print axioms bendTwist_conj_via_weyl
#print axioms bendSectorMult_eigen
#print axioms bendFive_conj_via_weyl
#print axioms dTwist_conj_mul_of_ne_zero
#print axioms dTwist_conj_mul_fails_zero
#print axioms bendTwist_conj_all
#print axioms bendFive_conj_via_weylChar
#print axioms bendSectorMult_not_char
#print axioms dTwistMult_not_eigen_zero
#print axioms bendTwistMult_not_eigen_zero
#print axioms indZ3
#print axioms control_indicator
end PurityCheck
