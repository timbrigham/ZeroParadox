-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): Walsh products `∏ i ∈ S, (-1) ^ (w i)` on the tape `ℕ → Bool` under the coin `trials p hp`: inner products `(1 - 2p) ^ |S ∆ T|`, orthonormal iff `p = 1/2`, a `p`-biased orthonormal family at every `0 < p < 1`, linearly independent with no measure. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.FairCoinLadder

/-!
# Walsh products of the coin's digits

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ A Walsh products, inner products under `trials p hp`; § B the XOR law, the 2-adic contrast;
§ C the `p`-biased orthonormal family; § D independence, Gram determinant; § E controls; § F the
depth-`n` Walsh basis on ℤ_[2]; § G its coefficients, the cell converse. Long form: `WalshCoin.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open MeasureTheory ProbabilityTheory

/-! ### § A. Walsh products and their inner products under `trials p hp` -/

/-- the character readout of one bit, `(-1) ^ b`: `-1` on `true`, `1` on `false`. -/
def bitChar (b : Bool) : ℝ := if b then -1 else 1

/-- the Walsh product (Walsh character) of a finite set `S` of stages: `∏ i ∈ S, (-1) ^ (w i)`. -/
def walsh (S : Finset ℕ) (w : ℕ → Bool) : ℝ := ∏ i ∈ S, bitChar (w i)

/-- `Statement:` `walsh S` is measurable. -/
theorem measurable_walsh (S : Finset ℕ) : Measurable (walsh S) :=
  Finset.measurable_prod _ fun i _ => (measurable_of_finite bitChar).comp (measurable_pi_apply i)

/-- `Statement:` `|walsh S w| = 1`. -/
theorem abs_walsh (S : Finset ℕ) (w : ℕ → Bool) : |walsh S w| = 1 := by
  rw [walsh, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by simp only [bitChar]; split_ifs <;> norm_num

-- Statement: `walsh ∅` is the constant 1.
example (w : ℕ → Bool) : walsh ∅ w = 1 := by simp [walsh]

-- Statement: `walsh S` is `(-1) ^ |S|` times the product of the corpus's `sgnCoord` (`+1` on `true`).
example (S : Finset ℕ) (w : ℕ → Bool) : walsh S w = (-1) ^ S.card * ∏ i ∈ S, sgnCoord i w := by
  rw [walsh, ← Finset.prod_neg]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (w i) with h | h <;> simp [bitChar, sgnCoord, h]

/-- `Statement:` for `p ≤ 1`, `∫ g (w i) ∂(trials p hp) = p * g true + (1 - p) * g false`. -/
theorem integral_coord (p : NNReal) (hp : p ≤ 1) (i : ℕ) (g : Bool → ℝ) :
    ∫ w, g (w i) ∂(trials p hp) = p * g true + (1 - p) * g false := by
  have hmi := fires_measurable i
  have Ii : Integrable ((fires i).indicator (1 : (ℕ → Bool) → ℝ)) (trials p hp) :=
    (integrable_const (1 : ℝ)).indicator hmi
  have h : ∀ w : ℕ → Bool,
      g (w i) = (g true - g false) * (fires i).indicator 1 w + g false := fun w => by
    simp only [Set.indicator, fires, Set.mem_ofPred_eq, Pi.one_apply]
    rcases Bool.eq_false_or_eq_true (w i) with h1 | h1 <;> simp [h1]
  simp_rw [h]
  rw [integral_add (Ii.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator_one hmi, integral_const]
  simp [measureReal_def, trials_fires]
  ring

/-- `Statement:` for `p ≤ 1` and a finite `U`, `∫ ∏ i ∈ U, g i (w i) ∂(trials p hp)` is
`∏ i ∈ U, ∫ g i (w i) ∂(trials p hp)`. -/
theorem integral_prod_coord (p : NNReal) (hp : p ≤ 1) (U : Finset ℕ) (g : ℕ → Bool → ℝ) :
    ∫ w, ∏ i ∈ U, g i (w i) ∂(trials p hp) = ∏ i ∈ U, ∫ w, g i (w i) ∂(trials p hp) := by
  have hX := (coords_iIndep p hp).precomp (g := ((↑) : U → ℕ)) Subtype.val_injective
  have key := hX.integral_fun_prod_comp (f := fun (i : U) (b : Bool) => g i b)
    (fun i => (measurable_pi_apply _).aemeasurable)
    (fun i => (measurable_of_finite _).aestronglyMeasurable)
  have e : ∀ w : ℕ → Bool, ∏ i ∈ U, g i (w i) = ∏ i : U, g i (w i) :=
    fun w => (Finset.prod_coe_sort U (fun i => g i (w i))).symm
  simp_rw [e]
  rw [key, Finset.prod_coe_sort U (fun i => ∫ w, g i (w i) ∂(trials p hp))]

/-- `Statement:` `(∏ i ∈ S, f i) * ∏ i ∈ T, f i` is the product over `S ∪ T` of the two masked factors. -/
theorem prod_mul_prod_split (S T : Finset ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ S, f i) * ∏ i ∈ T, f i =
      ∏ i ∈ S ∪ T, ((if i ∈ S then f i else 1) * (if i ∈ T then f i else 1)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
    Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- `Statement:` `∏ i ∈ S ∪ T, (if i ∈ S ∆ T then c else 1) = c ^ |S ∆ T|`. -/
theorem prod_union_symmDiff (S T : Finset ℕ) (c : ℝ) :
    ∏ i ∈ S ∪ T, (if i ∈ symmDiff S T then c else 1) = c ^ (symmDiff S T).card := by
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 symmDiff_le_sup, Finset.prod_const]

/-- `Statement:` if `S ≠ T` then `|S ∆ T| ≠ 0`. -/
theorem card_symmDiff_ne_zero {S T : Finset ℕ} (hST : S ≠ T) : (symmDiff S T).card ≠ 0 := by
  rw [Ne, Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot]; exact hST

/-- `Statement:` for `p ≤ 1`, `∫ walsh S * walsh T ∂(trials p hp) = (1 - 2p) ^ |S ∆ T|`. -/
theorem integral_walsh_mul (p : NNReal) (hp : p ≤ 1) (S T : Finset ℕ) :
    ∫ w, walsh S w * walsh T w ∂(trials p hp) = (1 - 2 * (p : ℝ)) ^ (symmDiff S T).card := by
  have e : ∀ w : ℕ → Bool, walsh S w * walsh T w =
      ∏ i ∈ S ∪ T, ((if i ∈ S then bitChar (w i) else 1) * (if i ∈ T then bitChar (w i) else 1)) :=
    fun w => prod_mul_prod_split S T (fun i => bitChar (w i))
  simp_rw [e]
  have key := integral_prod_coord p hp (S ∪ T)
    (fun i b => (if i ∈ S then bitChar b else 1) * (if i ∈ T then bitChar b else 1))
  beta_reduce at key
  rw [key, ← prod_union_symmDiff]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_coord p hp i
    (fun b => (if i ∈ S then bitChar b else 1) * (if i ∈ T then bitChar b else 1))]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, bitChar, Finset.mem_symmDiff] <;> ring

/-- `Statement:` for `p ≤ 1`, `∫ walsh S ∂(trials p hp) = (1 - 2p) ^ |S|`. -/
theorem integral_walsh (p : NNReal) (hp : p ≤ 1) (S : Finset ℕ) :
    ∫ w, walsh S w ∂(trials p hp) = (1 - 2 * (p : ℝ)) ^ S.card := by
  have := integral_walsh_mul p hp S ∅
  rw [← Finset.bot_eq_empty, symmDiff_bot] at this
  simpa [walsh] using this

/-- `Statement:` for `p ≤ 1` and `S ≠ T`, `∫ walsh S * walsh T ∂(trials p hp) = 0` iff `p = 1/2`;
both directions. -/
theorem walsh_orthogonal_iff (p : NNReal) (hp : p ≤ 1) {S T : Finset ℕ} (hST : S ≠ T) :
    ∫ w, walsh S w * walsh T w ∂(trials p hp) = 0 ↔ p = 1/2 := by
  rw [integral_walsh_mul, pow_eq_zero_iff (card_symmDiff_ne_zero hST), sub_eq_zero]
  constructor
  · intro h; apply NNReal.eq; push_cast; linarith
  · rintro rfl; push_cast; norm_num

/-- `Statement:` for `p ≤ 1`, every two distinct Walsh products are orthogonal under `trials p hp`
iff `p = 1/2`; both directions. -/
theorem walsh_pairwise_orthogonal_iff (p : NNReal) (hp : p ≤ 1) :
    (∀ S T : Finset ℕ, S ≠ T → ∫ w, walsh S w * walsh T w ∂(trials p hp) = 0) ↔ p = 1/2 :=
  ⟨fun h => (walsh_orthogonal_iff p hp (S := ∅) (T := {0}) (by simp)).1 (h _ _ (by simp)),
    fun h _ _ hST => (walsh_orthogonal_iff p hp hST).2 h⟩

/-- `Statement:` for every probability measure `μ` on the tape, `∫ walsh S * walsh S ∂μ = 1`. -/
theorem integral_walsh_mul_self (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (S : Finset ℕ) :
    ∫ w, walsh S w * walsh S w ∂μ = 1 := by
  have e : ∀ w, walsh S w * walsh S w = 1 := fun w => by
    rw [← abs_mul_abs_self, abs_walsh, one_mul]
  simp_rw [e]
  simp

/-- `Statement:` under `fairTape`, `∫ walsh S * walsh T` is 1 if `S = T` and 0 otherwise. -/
theorem integral_walsh_mul_fair (S T : Finset ℕ) :
    ∫ w, walsh S w * walsh T w ∂fairTape = if S = T then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [integral_walsh_mul, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, pow_zero]
  · exact (walsh_orthogonal_iff _ _ h).2 rfl

/-- `Statement:` under `haarZp` on ℤ_[2], `∫ walsh S (padicTape x) * walsh T (padicTape x)` is 1 if
`S = T` and 0 otherwise. -/
theorem padic_walsh_orthonormal (S T : Finset ℕ) :
    ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂(haarZp (p := 2)) =
      if S = T then 1 else 0 := by
  have hg : Measurable (fun w => walsh S w * walsh T w) :=
    (measurable_walsh S).mul (measurable_walsh T)
  rw [← integral_map (continuous_padicTape.measurable.aemeasurable) hg.aestronglyMeasurable,
    map_padicTape_haarZp]
  exact integral_walsh_mul_fair S T

/-! ### § B. The XOR character law, and the contrast with 2-adic addition -/

/-- `Statement:` `walsh S (w xor v) = walsh S w * walsh S v`. -/
theorem walsh_xor (S : Finset ℕ) (w v : ℕ → Bool) :
    walsh S (fun i => xor (w i) (v i)) = walsh S w * walsh S v := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (w i) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (v i) with h2 | h2 <;> simp [bitChar, h1, h2]

-- Statement: CONTROL, the product of `sgnCoord` over `S = {0}` breaks the XOR law at the all-`false`
-- tape: its value there is `-1`, the product of two copies is `1`.
example : ∏ i ∈ ({0} : Finset ℕ), sgnCoord i (fun j => xor ((fun _ => false) j) ((fun _ => false) j)) ≠
    (∏ i ∈ ({0} : Finset ℕ), sgnCoord i (fun _ => false)) *
      ∏ i ∈ ({0} : Finset ℕ), sgnCoord i (fun _ => false) := by
  simp [sgnCoord]; norm_num

-- Statement: digit 0's Walsh product is multiplicative under addition on ℤ_[2]; the digit-0 law is
-- the `example` on `padicTape x 0` at the end of § E of `ZeroParadox/Information/FairCoinLadder.lean`.
example (x y : ℤ_[2]) :
    walsh {0} (padicTape (x + y)) = walsh {0} (padicTape x) * walsh {0} (padicTape y) := by
  have key : ∀ z : ℤ_[2], padicTape z 0 = decide (PadicInt.toZModPow 1 z ≠ 0) := by
    intro z
    have h0 : z.appr 0 = 0 := by simpa using PadicInt.appr_lt z 0
    have h1 : z.appr 1 < 2 := by simpa using PadicInt.appr_lt z 1
    have hz : PadicInt.toZModPow 1 z = ((z.appr 1 : ℕ) : ZMod (2 ^ 1)) := rfl
    simp only [padicTape, h0, hz]
    interval_cases (z.appr 1) <;> decide
  have hx : padicTape (x + y) 0 = xor (padicTape x 0) (padicTape y 0) := by
    rw [key, key, key, map_add]
    generalize PadicInt.toZModPow 1 x = a
    generalize PadicInt.toZModPow 1 y = b
    revert a b; decide
  simp only [walsh, Finset.prod_singleton, hx]
  rcases Bool.eq_false_or_eq_true (padicTape x 0) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (padicTape y 0) with h2 | h2 <;> simp [bitChar, h1, h2]

-- Statement: CONTROL, digit 1's Walsh product is not multiplicative under addition on ℤ_[2], at
-- `1 + 1` (the carry; the `sgnCoord 1` form is the last `example` of FairCoinLadder § E).
example : walsh {1} (padicTape (1 + 1)) ≠ walsh {1} (padicTape 1) * walsh {1} (padicTape 1) := by
  have a11 : (1 : ℤ_[2]).appr 1 = 1 := appr_two_eq_of 1 1 1 (by norm_num) (by simp)
  have a12 : (1 : ℤ_[2]).appr 2 = 1 := appr_two_eq_of 1 2 1 (by norm_num) (by simp)
  have b1 : (1 + 1 : ℤ_[2]).appr 1 = 0 := appr_two_eq_of _ 1 0 (by norm_num) (by norm_num)
  have b2 : (1 + 1 : ℤ_[2]).appr 2 = 2 := appr_two_eq_of _ 2 2 (by norm_num) (by norm_num)
  simp only [walsh, Finset.prod_singleton, bitChar, padicTape, a11, a12, b1, b2]
  norm_num

/-! ### § C. The `p`-biased orthonormal family -/

/-- `√(1 - (2p - 1) ^ 2)`, the standard deviation of the `±1` coordinate under `trials p hp`. -/
noncomputable def bSig (p : NNReal) : ℝ := Real.sqrt (1 - (2 * (p : ℝ) - 1) ^ 2)

/-- the standardized `±1` readout of one bit: `(sign - (2p - 1)) / bSig p`, sign `+1` on `true`. -/
noncomputable def biasedBit (p : NNReal) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else -1) - (2 * (p : ℝ) - 1)) / bSig p

/-- the `p`-biased Walsh product `∏ i ∈ S, biasedBit p (w i)`. -/
noncomputable def biasedWalsh (p : NNReal) (S : Finset ℕ) (w : ℕ → Bool) : ℝ :=
  ∏ i ∈ S, biasedBit p (w i)

/-- `Statement:` for `0 < p < 1`, `∫ biasedWalsh p S * biasedWalsh p T ∂(trials p hp)` is 1 if
`S = T` and 0 otherwise. -/
theorem integral_biasedWalsh_mul (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (S T : Finset ℕ) :
    ∫ w, biasedWalsh p S w * biasedWalsh p T w ∂(trials p hp) = if S = T then 1 else 0 := by
  have a : (0 : ℝ) < p := by exact_mod_cast hp0
  have b : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hσ : bSig p ^ 2 = 4 * p * (1 - p) := by
    rw [bSig, Real.sq_sqrt (by nlinarith)]; ring
  have hne : bSig p ≠ 0 := by
    intro h; rw [h] at hσ; nlinarith
  have e : ∀ w : ℕ → Bool, biasedWalsh p S w * biasedWalsh p T w =
      ∏ i ∈ S ∪ T, ((if i ∈ S then biasedBit p (w i) else 1) *
        (if i ∈ T then biasedBit p (w i) else 1)) :=
    fun w => prod_mul_prod_split S T (fun i => biasedBit p (w i))
  simp_rw [e]
  have key := integral_prod_coord p hp (S ∪ T)
    (fun i b => (if i ∈ S then biasedBit p b else 1) * (if i ∈ T then biasedBit p b else 1))
  beta_reduce at key
  have target : (if S = T then (1 : ℝ) else 0) = (0 : ℝ) ^ (symmDiff S T).card := by
    split_ifs with h
    · subst h; simp
    · rw [zero_pow (card_symmDiff_ne_zero h)]
  rw [key, target, ← prod_union_symmDiff]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [integral_coord p hp i
    (fun b => (if i ∈ S then biasedBit p b else 1) * (if i ∈ T then biasedBit p b else 1))]
  simp only [biasedBit]
  rcases Finset.mem_union.1 hi with hS | hT
  · by_cases hT : i ∈ T
    · simp [hS, hT, Finset.mem_symmDiff]
      field_simp
      linear_combination (-1 : ℝ) * hσ
    · simp [hS, hT, Finset.mem_symmDiff]
      field_simp
      ring
  · by_cases hS : i ∈ S
    · simp [hS, hT, Finset.mem_symmDiff]
      field_simp
      linear_combination (-1 : ℝ) * hσ
    · simp [hS, hT, Finset.mem_symmDiff]
      field_simp
      ring

/-! ### § D. Linear independence, and the Gram determinant against the bias -/

/-- `Statement:` the functions `walsh S`, `S` ranging over finite sets of stages, are linearly
independent over ℝ. -/
theorem walsh_linearIndependent : LinearIndependent ℝ (fun S : Finset ℕ => walsh S) := by
  rw [linearIndependent_iff']
  intro s g hsum T hT
  have hpt : ∀ w, ∑ S ∈ s, g S * walsh S w = 0 := fun w => by
    have := congrFun hsum w
    simpa [Finset.sum_apply, smul_eq_mul] using this
  have hint : ∀ S, Integrable (fun w => walsh S w * walsh T w) fairTape := fun S =>
    Integrable.of_bound ((measurable_walsh S).mul (measurable_walsh T)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_walsh, abs_walsh]; norm_num)
  have h0 : ∫ w, (∑ S ∈ s, g S * walsh S w) * walsh T w ∂fairTape = 0 := by simp [hpt]
  simp_rw [Finset.sum_mul, mul_assoc] at h0
  rw [integral_finsetSum _ (fun S _ => (hint S).const_mul (g S))] at h0
  simp_rw [integral_const_mul, integral_walsh_mul_fair] at h0
  simpa [hT] using h0

/-- `Statement:` for `p ≤ 1`, `∫ (walsh S - (1 - 2p) ^ |S|) ^ 2 ∂(trials p hp)` (the variance) is
`1 - (1 - 2p) ^ (2|S|)`. -/
theorem integral_walsh_sub_const_sq (p : NNReal) (hp : p ≤ 1) (S : Finset ℕ) :
    ∫ w, (walsh S w - (1 - 2 * (p : ℝ)) ^ S.card) ^ 2 ∂(trials p hp) =
      1 - (1 - 2 * (p : ℝ)) ^ (2 * S.card) := by
  set c := (1 - 2 * (p : ℝ)) ^ S.card with hc
  have I1 : Integrable (walsh S) (trials p hp) :=
    Integrable.of_bound (measurable_walsh S).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_walsh])
  have I2 : Integrable (fun w => walsh S w * walsh S w) (trials p hp) :=
    Integrable.of_bound ((measurable_walsh S).mul (measurable_walsh S)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_walsh]; norm_num)
  have e : ∀ w, (walsh S w - c) ^ 2 = (walsh S w * walsh S w - 2 * c * walsh S w) + c ^ 2 :=
    fun w => by ring
  simp_rw [e]
  rw [integral_add (f := fun w => walsh S w * walsh S w - 2 * c * walsh S w)
      (g := fun _ => c ^ 2) (I2.sub (I1.const_mul _)) (integrable_const _),
    integral_sub (f := fun w => walsh S w * walsh S w) (g := fun w => 2 * c * walsh S w) I2
      (I1.const_mul _),
    integral_const_mul, integral_walsh_mul, integral_walsh, integral_const, symmDiff_self,
    Finset.bot_eq_empty, Finset.card_empty, pow_zero]
  simp only [smul_eq_mul, hc, measureReal_def, measure_univ, ENNReal.toReal_one]
  ring

/-- the four subsets of the stages `{0, 1}`: `∅`, `{0}`, `{1}`, `{0, 1}`. -/
def sets4 : Fin 4 → Finset ℕ := ![∅, {0}, {1}, {0, 1}]

/-- the table of `|sets4 a ∆ sets4 b|`. -/
def cardTab : Fin 4 → Fin 4 → ℕ :=
  ![![0, 1, 1, 2], ![1, 0, 2, 1], ![1, 2, 0, 1], ![2, 1, 1, 0]]

/-- `Statement:` `|sets4 a ∆ sets4 b| = cardTab a b`. -/
theorem card_sets4 : ∀ a b, (symmDiff (sets4 a) (sets4 b)).card = cardTab a b := by decide

/-- the Gram matrix of `walsh (sets4 a)` under `trials p hp`. -/
noncomputable def gram4 (p : NNReal) (hp : p ≤ 1) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => ∫ w, walsh (sets4 a) w * walsh (sets4 b) w ∂(trials p hp)

/-- `Statement:` for `p ≤ 1`, `det (gram4 p hp) = (1 - (1 - 2p) ^ 2) ^ 4`. -/
theorem det_gram4 (p : NNReal) (hp : p ≤ 1) :
    (gram4 p hp).det = (1 - (1 - 2 * (p : ℝ)) ^ 2) ^ 4 := by
  have hG : gram4 p hp = Matrix.of fun a b => (1 - 2 * (p : ℝ)) ^ cardTab a b := by
    ext a b; simp only [gram4, Matrix.of_apply, integral_walsh_mul, card_sets4]
  rw [hG, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, cardTab, Fin.succAbove, Matrix.submatrix]
  ring

/-- `Statement:` for `p ≤ 1`, `det (gram4 p hp) ≠ 0` iff `0 < p < 1`; both directions. -/
theorem det_gram4_ne_zero_iff (p : NNReal) (hp : p ≤ 1) :
    (gram4 p hp).det ≠ 0 ↔ 0 < p ∧ p < 1 := by
  rw [det_gram4, show (1 : ℝ) - (1 - 2 * (p : ℝ)) ^ 2 = 4 * p * (1 - p) by ring]
  constructor
  · intro h
    have h' : 4 * (p : ℝ) * (1 - p) ≠ 0 := fun h0 => h (by rw [h0]; ring)
    refine ⟨?_, ?_⟩
    · rcases (show (0:NNReal) ≤ p from zero_le).lt_or_eq with h1 | h1
      · exact h1
      · exfalso; apply h'; rw [← h1]; simp
    · rcases hp.lt_or_eq with h1 | h1
      · exact h1
      · exfalso; apply h'; rw [h1]; simp
  · rintro ⟨h0, h1⟩
    have a : (0 : ℝ) < p := by exact_mod_cast h0
    have b : (p : ℝ) < 1 := by exact_mod_cast h1
    exact pow_ne_zero _ (ne_of_gt (mul_pos (mul_pos (by norm_num) a) (sub_pos.2 b)))

/-! ### § E. Controls -/

-- Statement: CONTROL `p = 0` and `p = 1`: the Gram determinant is 0.
example : (gram4 0 zero_le_one).det = 0 := by rw [det_gram4]; norm_num
example : (gram4 1 le_rfl).det = 0 := by rw [det_gram4]; norm_num

-- Statement: CONTROL `p = 1/4`: `∫ walsh {0} * walsh {0, 1} = 1/2`.
example : ∫ w, walsh {0} w * walsh {0, 1} w
    ∂(trials (1/4) (div_le_one_of_le₀ (by norm_num) (by norm_num))) = 1/2 := by
  rw [integral_walsh_mul, show symmDiff ({0} : Finset ℕ) {0, 1} = {1} by decide]; norm_num

/-- half the mass on the all-`true` tape and half on the all-`false` tape. -/
noncomputable def twoAtoms : Measure (ℕ → Bool) :=
  (1/2 : ENNReal) • Measure.dirac (fun _ => true) + (1/2 : ENNReal) • Measure.dirac (fun _ => false)

/-- `Statement:` for measurable `f`, `∫ f ∂twoAtoms` is the average of `f` at the two constant tapes. -/
theorem integral_twoAtoms (f : (ℕ → Bool) → ℝ) (hf : Measurable f) :
    ∫ w, f w ∂twoAtoms = (f (fun _ => true) + f (fun _ => false)) / 2 := by
  have hs := hf.stronglyMeasurable
  have h2 : (1/2 : ENNReal) ≠ ⊤ := by simp
  rw [twoAtoms, integral_add_measure ((integrable_dirac' hs (by simp)).smul_measure h2)
      ((integrable_dirac' hs (by simp)).smul_measure h2),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hs, integral_dirac' _ _ hs]
  simp; ring

-- Statement: CONTROL `twoAtoms`: `walsh {0}` and `walsh {1}` have mean 0, and
-- `∫ walsh {0} * walsh {1} = 1`, not 0.
example : ∫ w, walsh {0} w ∂twoAtoms = 0 := by
  rw [integral_twoAtoms _ (measurable_walsh _)]; simp [walsh, bitChar]
example : ∫ w, walsh {1} w ∂twoAtoms = 0 := by
  rw [integral_twoAtoms _ (measurable_walsh _)]; simp [walsh, bitChar]
example : ∫ w, walsh {0} w * walsh {1} w ∂twoAtoms = 1 := by
  rw [integral_twoAtoms (fun w => walsh {0} w * walsh {1} w)
    ((measurable_walsh _).mul (measurable_walsh _))]
  simp [walsh, bitChar]

/-! ### § F. The depth-`n` Walsh basis on ℤ_[2]
`Reading:` the depth-`n` cell is agreement of `appr n`, the corpus's cell form
(`appr_eq_iff_padicTape_eq`, `padicTape_preimage_cylinder`, `ZeroParadox/Information/PoleWithinEnsemble.lean`
§ XI). -/

/-- `Statement:` `bitChar b * bitChar b = 1`. -/
theorem bitChar_mul_self (b : Bool) : bitChar b * bitChar b = 1 := by
  cases b <;> simp [bitChar]

/-- `Statement:` `walsh S w * walsh T w = walsh (S ∆ T) w`. -/
theorem walsh_mul_walsh (S T : Finset ℕ) (w : ℕ → Bool) :
    walsh S w * walsh T w = walsh (symmDiff S T) w := by
  rw [walsh, walsh, prod_mul_prod_split, walsh,
    show (∏ i ∈ symmDiff S T, bitChar (w i)) =
      ∏ i ∈ S ∪ T, (if i ∈ symmDiff S T then bitChar (w i) else 1) by
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 symmDiff_le_sup]]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [hS, hT, Finset.mem_symmDiff, bitChar_mul_self]

/-- `Statement:` for a prime `p` and `k ≤ n`, equal residues mod `p ^ n` give
`x.appr k = y.appr k` on ℤ_[p]. -/
theorem appr_eq_of_toZModPow_eq {p : ℕ} [Fact p.Prime] {n k : ℕ} (hk : k ≤ n) {x y : ℤ_[p]}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) : x.appr k = y.appr k := by
  have hx : PadicInt.toZModPow k x = PadicInt.toZModPow k y := by
    rw [← PadicInt.cast_toZModPow k n hk, h, PadicInt.cast_toZModPow k n hk]
  have e : ∀ z : ℤ_[p], (PadicInt.toZModPow k z).val = z.appr k := fun z => by
    show (((z.appr k : ℕ) : ZMod (p ^ k))).val = _
    exact ZMod.val_natCast_of_lt (PadicInt.appr_lt z k)
  rw [← e x, ← e y, hx]

/-- `Statement:` for a prime `p`, on ℤ_[p], `toZModPow n x = toZModPow n y` iff
`x.appr n = y.appr n`. -/
theorem toZModPow_eq_iff_appr_eq {p : ℕ} [Fact p.Prime] (n : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ x.appr n = y.appr n :=
  ⟨appr_eq_of_toZModPow_eq le_rfl, fun h => by
    show ((x.appr n : ℕ) : ZMod (p ^ n)) = ((y.appr n : ℕ) : ZMod (p ^ n)); rw [h]⟩

-- Statement: the residue lemmas at `p = 3`.
example (n : ℕ) (x y : ℤ_[3]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ x.appr n = y.appr n :=
  toZModPow_eq_iff_appr_eq n x y

/-- `Statement:` for `S ⊆ range n`, `x.appr n = y.appr n` gives
`walsh S (padicTape x) = walsh S (padicTape y)`. -/
theorem walsh_padicTape_eq_of_appr_eq {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    {x y : ℤ_[2]} (h : x.appr n = y.appr n) :
    walsh S (padicTape x) = walsh S (padicTape y) := by
  unfold walsh
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [(appr_eq_iff_padicTape_eq x y n).1 h i (Finset.mem_range.1 (hS hi))]

/-- the Walsh product `walsh S ∘ padicTape` read on the residues `ZMod (2 ^ n)`. -/
noncomputable def walshCell (n : ℕ) (S : Finset ℕ) (r : ZMod (2 ^ n)) : ℝ :=
  walsh S (padicTape ((r.val : ℕ) : ℤ_[2]))

/-- `Statement:` for `S ⊆ range n`, `walshCell n S (toZModPow n x) = walsh S (padicTape x)`. -/
theorem walshCell_toZModPow {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) (x : ℤ_[2]) :
    walshCell n S (PadicInt.toZModPow n x) = walsh S (padicTape x) := by
  unfold walshCell
  apply walsh_padicTape_eq_of_appr_eq hS
  rw [← toZModPow_eq_iff_appr_eq, map_natCast, ZMod.natCast_zmod_val]

/-- the subsets of the stages below `n`. -/
abbrev Cells (n : ℕ) := {S : Finset ℕ // S ∈ (Finset.range n).powerset}

/-- `Statement:` there are `2 ^ n` of them. -/
theorem card_cells (n : ℕ) : Fintype.card (Cells n) = 2 ^ n := by
  simp [Cells, Fintype.card_coe, Finset.card_powerset, Finset.card_range]

/-- `Statement:` the real functions on `ZMod (2 ^ n)` have dimension `2 ^ n`. -/
theorem finrank_cellFun (n : ℕ) : Module.finrank ℝ (ZMod (2 ^ n) → ℝ) = 2 ^ n := by
  rw [Module.finrank_fintype_fun_eq_card, ZMod.card]

/-- `Statement:` the `2 ^ n` functions `walshCell n S`, `S ⊆ range n`, are linearly independent. -/
theorem walshCell_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (fun S : Cells n => walshCell n S.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have hpt : ∀ x : ℤ_[2], ∑ S : Cells n, g S * walsh S.1 (padicTape x) = 0 := fun x => by
    have := congrFun hg (PadicInt.toZModPow n x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [walshCell_toZModPow (Finset.mem_powerset.1 S.2)]
  have hint : ∀ S : Cells n,
      Integrable (fun x => walsh S.1 (padicTape x) * walsh T.1 (padicTape x)) (haarZp (p := 2)) :=
    fun S => Integrable.of_bound
      (((measurable_walsh S.1).comp continuous_padicTape.measurable).mul
        ((measurable_walsh T.1).comp continuous_padicTape.measurable)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_walsh, abs_walsh]; norm_num)
  have h0 : ∫ x, (∑ S : Cells n, g S * walsh S.1 (padicTape x)) * walsh T.1 (padicTape x)
      ∂(haarZp (p := 2)) = 0 :=
    integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => by
      simp only [Pi.zero_apply]; rw [hpt x, zero_mul])
  simp_rw [Finset.sum_mul, mul_assoc] at h0
  rw [integral_finsetSum _ (fun S _ => (hint S).const_mul (g S))] at h0
  simp_rw [integral_const_mul, padic_walsh_orthonormal] at h0
  simpa [Subtype.val_inj] using h0

/-- `Statement:` they span every real function on `ZMod (2 ^ n)`. -/
theorem walshCell_span (n : ℕ) :
    Submodule.span ℝ (Set.range (fun S : Cells n => walshCell n S.1)) = ⊤ :=
  (walshCell_linearIndependent n).span_eq_top_of_card_eq_finrank'
    (by rw [card_cells, finrank_cellFun])

/-- the basis of `ZMod (2 ^ n) → ℝ` indexed by `Cells n`, built from `walshCell_linearIndependent`. -/
noncomputable def walshCellBasis (n : ℕ) : Module.Basis (Cells n) ℝ (ZMod (2 ^ n) → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (walshCell_linearIndependent n)
    (by rw [card_cells, finrank_cellFun])

/-- `Statement:` for every `f : ZMod (2 ^ n) → ℝ` there are coefficients `c` with
`f (toZModPow n x) = ∑ S, c S * walsh S (padicTape x)` for every `x : ℤ_[2]`. -/
theorem exists_walsh_expansion (n : ℕ) (f : ZMod (2 ^ n) → ℝ) :
    ∃ c : Cells n → ℝ, ∀ x : ℤ_[2],
      f (PadicInt.toZModPow n x) = ∑ S : Cells n, c S * walsh S.1 (padicTape x) := by
  have hf : f ∈ Submodule.span ℝ (Set.range (fun S : Cells n => walshCell n S.1)) := by
    rw [walshCell_span]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  refine ⟨c, fun x => ?_⟩
  rw [← hc]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [walshCell_toZModPow (Finset.mem_powerset.1 S.2)]

-- Statement: at `p = 1/2`, `biasedWalsh (1/2) S w = (-1) ^ |S| * walsh S w`.
example (S : Finset ℕ) (w : ℕ → Bool) :
    biasedWalsh (1/2) S w = (-1) ^ S.card * walsh S w := by
  have hσ : bSig 2⁻¹ = 1 := by unfold bSig; push_cast; norm_num
  rw [biasedWalsh, walsh, ← Finset.prod_neg]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (w i) with h | h <;>
    simp [biasedBit, hσ, bitChar, h]

-- Statement: `biasedBit p (w i)` is `sgnCoord i w` centred by its mean `2p - 1` and divided by `bSig p`.
example (p : NNReal) (i : ℕ) (w : ℕ → Bool) :
    biasedBit p (w i) = (sgnCoord i w - (2 * (p : ℝ) - 1)) / bSig p := rfl

-- Statement: for `0 < p < 1` and `i ≠ j`, `integral_biasedWalsh_mul` at `{i}`, `{j}` gives
-- `covariance (sgnCoord i) (sgnCoord j) (trials p hp) = 0`; one way.
example (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) {i j : ℕ} (hij : i ≠ j) :
    covariance (sgnCoord i) (sgnCoord j) (trials p hp) = 0 := by
  have a : (0 : ℝ) < p := by exact_mod_cast hp0
  have b : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hσ : bSig p ^ 2 = 4 * p * (1 - p) := by
    rw [bSig, Real.sq_sqrt (by nlinarith)]; ring
  have hne : bSig p ≠ 0 := by
    intro h; rw [h] at hσ; nlinarith
  have key := integral_biasedWalsh_mul p hp hp0 hp1 {i} {j}
  have hne' : ({i} : Finset ℕ) ≠ {j} := by simpa using hij
  simp only [hne', ↓reduceIte] at key
  simp only [biasedWalsh, Finset.prod_singleton] at key
  unfold covariance
  rw [integral_sgnCoord, integral_sgnCoord]
  have e : ∀ w : ℕ → Bool,
      (sgnCoord i w - (2 * (p : ℝ) - 1)) * (sgnCoord j w - (2 * (p : ℝ) - 1)) =
      bSig p ^ 2 * (biasedBit p (w i) * biasedBit p (w j)) := fun w => by
    simp only [biasedBit, sgnCoord]; field_simp
  simp_rw [e]
  rw [integral_const_mul, key, mul_zero]

-- Statement: CONTROL `p = 0`: `bSig 0 = 0`, and the covariance is still 0 (`sgnCoord_covariance_eq_zero`).
example : bSig 0 = 0 := by simp [bSig]
example : covariance (sgnCoord 0) (sgnCoord 1) (trials 0 zero_le_one) = 0 :=
  sgnCoord_covariance_eq_zero 0 zero_le_one (by norm_num)

-- Statement: CONTROL `S = {n}` is not below `n`: `0` and `2 ^ n` share their residue mod `2 ^ n`,
-- and `walsh {n} ∘ padicTape` separates them.
example (n : ℕ) : PadicInt.toZModPow n (0 : ℤ_[2]) = PadicInt.toZModPow n ((2 : ℤ_[2]) ^ n) ∧
    walsh {n} (padicTape 0) ≠ walsh {n} (padicTape ((2 : ℤ_[2]) ^ n)) := by
  have h0 : ∀ k, (0 : ℤ_[2]).appr k = 0 := fun k =>
    appr_two_eq_of _ _ _ (by positivity) (by simp)
  refine ⟨?_, ?_⟩
  · rw [map_zero, map_pow, map_ofNat]
    have : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self _
    exact_mod_cast this.symm
  · have h1 : ((2 : ℤ_[2]) ^ n).appr n = 0 :=
      appr_two_eq_of _ _ _ (by positivity) (by simp)
    have h2 : ((2 : ℤ_[2]) ^ n).appr (n + 1) = 2 ^ n :=
      appr_two_eq_of _ _ _ (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by push_cast; simp)
    simp only [walsh, bitChar, padicTape, h0, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, decide_not, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, ite_not, Finset.prod_singleton, h1, h2,
      left_eq_ite_iff, not_imp]
    norm_num
    exact (pow_pos (by norm_num : (0 : ℕ) < 2) n).ne

-- Statement: CONTROL, three functions never span the `4`-dimensional space at `n = 2`.
example (b : Fin 3 → (ZMod (2 ^ 2) → ℝ)) : Submodule.span ℝ (Set.range b) ≠ ⊤ := by
  intro h
  have h1 := finrank_range_le_card (R := ℝ) b
  rw [Set.finrank, h, finrank_top, finrank_cellFun] at h1
  simp at h1

-- Statement: CONTROL `dirac 0` on ℤ_[2]: `∫ walsh {0} * walsh {1}` is `1`, not `0`.
example : ∫ x, walsh {0} (padicTape x) * walsh {1} (padicTape x)
    ∂(Measure.dirac (0 : ℤ_[2])) = 1 := by
  have h0 : ∀ k, (0 : ℤ_[2]).appr k = 0 := fun k =>
    appr_two_eq_of _ _ _ (by positivity) (by simp)
  rw [integral_dirac' (fun x : ℤ_[2] => walsh {0} (padicTape x) * walsh {1} (padicTape x)) _
    (((measurable_walsh _).comp continuous_padicTape.measurable).mul
    ((measurable_walsh _).comp continuous_padicTape.measurable)).stronglyMeasurable]
  simp [walsh, padicTape, h0, bitChar]

/-! ### § G. The converse of the cell lemma, and the coefficient formula -/

/-- `Statement:` `(2 ^ m).appr k` on ℤ_[2] is `0` for `k ≤ m` and `2 ^ m` for `k > m`. -/
theorem appr_two_pow (m k : ℕ) :
    ((2 : ℤ_[2]) ^ m).appr k = if k ≤ m then 0 else 2 ^ m := by
  split_ifs with hk
  · apply appr_two_eq_of _ _ _ (by positivity)
    simpa using pow_dvd_pow (2 : ℤ_[2]) hk
  · apply appr_two_eq_of _ _ _ (Nat.pow_lt_pow_right (by norm_num) (by omega))
    push_cast; simp

/-- `Statement:` `padicTape (2 ^ m)` fires at stage `m` and nowhere else. -/
theorem padicTape_two_pow (m : ℕ) : padicTape ((2 : ℤ_[2]) ^ m) = fun k => decide (k = m) := by
  funext k
  simp only [padicTape, appr_two_pow]
  by_cases hkm : k = m
  · subst hkm
    have : (2 : ℕ) ^ k ≠ 0 := (pow_pos (by norm_num) k).ne'
    simp [this.symm]
  · by_cases hlt : k < m
    · have h1 : k ≤ m := hlt.le
      have h2 : k + 1 ≤ m := hlt
      simp [h1, h2, hkm]
    · have h1 : ¬ k ≤ m := by omega
      have h2 : ¬ k + 1 ≤ m := by omega
      simp [h1, h2, hkm]

/-- `Statement:` `walsh S (padicTape 0) = 1`. -/
theorem walsh_padicTape_zero (S : Finset ℕ) : walsh S (padicTape 0) = 1 := by
  rw [padicTape_zero]
  unfold walsh
  refine Finset.prod_eq_one fun i _ => ?_
  have : padicTape (0 : ℤ_[2]) i = false := by
    have h : ∀ j, (0 : ℤ_[2]).appr j = 0 := fun j =>
      appr_two_eq_of _ _ _ (by positivity) (by simp)
    simp [padicTape, h]
  rw [← padicTape_zero, this]; simp [bitChar]

/-- `Statement:` for `m ∈ S`, `walsh S (padicTape (2 ^ m)) = -1`. -/
theorem walsh_padicTape_two_pow {S : Finset ℕ} {m : ℕ} (hm : m ∈ S) :
    walsh S (padicTape ((2 : ℤ_[2]) ^ m)) = -1 := by
  rw [padicTape_two_pow, walsh, ← Finset.mul_prod_erase S _ hm]
  rw [Finset.prod_eq_one fun i hi => by
    have : i ≠ m := Finset.ne_of_mem_erase hi
    simp [bitChar, this]]
  simp [bitChar]

/-- `Statement:` `walsh S ∘ padicTape` is constant on every depth-`n` cell (agreement of `appr n`)
iff `S ⊆ range n`; both directions. -/
theorem walsh_padicTape_cell_iff (n : ℕ) (S : Finset ℕ) :
    (∀ x y : ℤ_[2], x.appr n = y.appr n → walsh S (padicTape x) = walsh S (padicTape y)) ↔
      S ⊆ Finset.range n := by
  refine ⟨fun h => ?_, fun hS x y hxy => walsh_padicTape_eq_of_appr_eq hS hxy⟩
  intro m hm
  rw [Finset.mem_range]
  by_contra hmn
  have hmn : n ≤ m := Nat.le_of_not_lt hmn
  have happ : (0 : ℤ_[2]).appr n = ((2 : ℤ_[2]) ^ m).appr n := by
    simp only [appr_two_pow, hmn, ↓reduceIte]
    exact appr_two_eq_of _ _ _ (by positivity) (by simp)
  have := h 0 _ happ
  rw [walsh_padicTape_zero, walsh_padicTape_two_pow hm] at this
  norm_num at this

/-- `Statement:` `walshCellBasis n S = walshCell n S`. -/
theorem walshCellBasis_apply (n : ℕ) (S : Cells n) : walshCellBasis n S = walshCell n S.1 := by
  unfold walshCellBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- `Statement:` `f (toZModPow n x) = ∑ S, (walshCellBasis n).repr f S * walsh S (padicTape x)`. -/
theorem walsh_expansion_repr (n : ℕ) (f : ZMod (2 ^ n) → ℝ) (x : ℤ_[2]) :
    f (PadicInt.toZModPow n x) =
      ∑ S : Cells n, (walshCellBasis n).repr f S * walsh S.1 (padicTape x) := by
  conv_lhs => rw [← (walshCellBasis n).sum_repr f]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, walshCellBasis_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [walshCell_toZModPow (Finset.mem_powerset.1 S.2)]

/-- `Statement:` `x ↦ walsh S (padicTape x) * walsh T (padicTape x)` is `haarZp`-integrable. -/
theorem integrable_walsh_mul (S T : Finset ℕ) :
    Integrable (fun x => walsh S (padicTape x) * walsh T (padicTape x)) (haarZp (p := 2)) :=
  Integrable.of_bound
    (((measurable_walsh S).comp continuous_padicTape.measurable).mul
      ((measurable_walsh T).comp continuous_padicTape.measurable)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_walsh, abs_walsh]; norm_num)

/-- `Statement:` for a finite measure `μ` on ℤ_[2] under which the products `walsh S ∘ padicTape`,
`S ⊆ range n`, are orthonormal, the `T`-coordinate of `f` in `walshCellBasis n` is
`∫ f (toZModPow n x) * walsh T (padicTape x) ∂μ`. -/
theorem walshCellBasis_repr_eq_integral_of_orthonormal (μ : Measure ℤ_[2]) [IsFiniteMeasure μ]
    (n : ℕ)
    (hμ : ∀ S T : Finset ℕ, S ⊆ Finset.range n → T ⊆ Finset.range n →
      ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂μ = if S = T then 1 else 0)
    (f : ZMod (2 ^ n) → ℝ) (T : Cells n) :
    (walshCellBasis n).repr f T = ∫ x, f (PadicInt.toZModPow n x) * walsh T.1 (padicTape x) ∂μ := by
  have hint : ∀ S T : Finset ℕ,
      Integrable (fun x : ℤ_[2] => walsh S (padicTape x) * walsh T (padicTape x)) μ := fun S T =>
    Integrable.of_bound
      (((measurable_walsh S).comp continuous_padicTape.measurable).mul
        ((measurable_walsh T).comp continuous_padicTape.measurable)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_walsh, abs_walsh]; norm_num)
  simp_rw [walsh_expansion_repr n f, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun S _ => (hint S.1 T.1).const_mul _)]
  simp_rw [integral_const_mul]
  have hST : ∀ S : Cells n, ∫ x, walsh S.1 (padicTape x) * walsh T.1 (padicTape x) ∂μ =
      if S = T then 1 else 0 := by
    intro S
    rw [hμ _ _ (Finset.mem_powerset.1 S.2) (Finset.mem_powerset.1 T.2)]
    by_cases h : S = T
    · subst h; simp
    · have h2 : S.1 ≠ T.1 := fun e => h (Subtype.ext e)
      simp [h, h2]
  simp_rw [hST]
  simp

/-- `Statement:` the `T`-coordinate of `f` in `walshCellBasis n` is
`∫ f (toZModPow n x) * walsh T (padicTape x) ∂haarZp`. -/
theorem walshCellBasis_repr_eq_integral (n : ℕ) (f : ZMod (2 ^ n) → ℝ) (T : Cells n) :
    (walshCellBasis n).repr f T =
      ∫ x, f (PadicInt.toZModPow n x) * walsh T.1 (padicTape x) ∂(haarZp (p := 2)) :=
  walshCellBasis_repr_eq_integral_of_orthonormal _ n
    (fun S T _ _ => padic_walsh_orthonormal S T) f T

-- Statement: `walshCellBasis_repr_eq_integral` at `f = walshCellBasis n S` gives, for `S T : Cells n`,
-- `∫ walsh S (padicTape x) * walsh T (padicTape x) ∂haarZp = (Finsupp.single S 1) T`.
example (n : ℕ) (S T : Cells n) :
    ∫ x, walsh S.1 (padicTape x) * walsh T.1 (padicTape x) ∂(haarZp (p := 2)) =
      (Finsupp.single S (1 : ℝ)) T := by
  have h := walshCellBasis_repr_eq_integral n (walshCellBasis n S) T
  rw [Module.Basis.repr_self] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [walshCellBasis_apply]
  rw [walshCell_toZModPow (Finset.mem_powerset.1 S.2)]

/-- `Statement:` coefficients `c` with `f (toZModPow n x) = ∑ S, c S * walsh S (padicTape x)` for
every `x : ℤ_[2]` are the coordinates of `f` in `walshCellBasis n`. -/
theorem walsh_expansion_unique (n : ℕ) (f : ZMod (2 ^ n) → ℝ) (c : Cells n → ℝ)
    (hc : ∀ x : ℤ_[2], f (PadicInt.toZModPow n x) = ∑ S : Cells n, c S * walsh S.1 (padicTape x)) :
    c = fun T => (walshCellBasis n).repr f T := by
  funext T
  rw [walshCellBasis_repr_eq_integral]
  simp_rw [hc, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun S _ => (integrable_walsh_mul S.1 T.1).const_mul _)]
  simp_rw [integral_const_mul, padic_walsh_orthonormal]
  simp

-- Statement: CONTROL `dirac 0` on ℤ_[2]: at `n = 1`, for `f = walshCellBasis 1 {0}` and `T = ∅`, the
-- coordinate differs from the `dirac 0` integral, so the orthonormality hypothesis of
-- `walshCellBasis_repr_eq_integral_of_orthonormal` is load-bearing.
example : ∃ (f : ZMod (2 ^ 1) → ℝ) (T : Cells 1), (walshCellBasis 1).repr f T ≠
    ∫ x, f (PadicInt.toZModPow 1 x) * walsh T.1 (padicTape x) ∂(Measure.dirac (0 : ℤ_[2])) := by
  classical
  let S0 : Cells 1 := ⟨{0}, by simp⟩
  let E : Cells 1 := ⟨∅, by simp⟩
  refine ⟨walshCellBasis 1 S0, E, ?_⟩
  have hne : S0 ≠ E := by intro h; have := congrArg Subtype.val h; simp [S0, E] at this
  rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h hne)]
  rw [integral_dirac]
  rw [walshCellBasis_apply, map_zero]
  have h0 : walshCell 1 {0} 0 = 1 := by
    unfold walshCell; simp only [ZMod.val_zero, Nat.cast_zero]; exact walsh_padicTape_zero _
  simp [S0, E, h0, walsh]

-- Statement: CONTROL `dirac 0` on ℤ_[2] fails the orthonormality hypothesis of
-- `walshCellBasis_repr_eq_integral_of_orthonormal` at `n = 1`.
example : ¬ ∀ S T : Finset ℕ, S ⊆ Finset.range 1 → T ⊆ Finset.range 1 →
      ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂(Measure.dirac (0 : ℤ_[2])) =
        if S = T then 1 else 0 := by
  intro h
  have := h {0} ∅ (by simp) (by simp)
  rw [integral_dirac] at this
  simp [walsh_padicTape_zero] at this

/-- `Statement:` for any measure `μ` on ℤ_[2] under which the products `walsh S ∘ padicTape`,
`S ⊆ range n`, are orthonormal, `μ` is a probability measure. -/
theorem isProbabilityMeasure_of_walsh_orthonormal (μ : Measure ℤ_[2]) (n : ℕ)
    (hμ : ∀ S T : Finset ℕ, S ⊆ Finset.range n → T ⊆ Finset.range n →
      ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂μ = if S = T then 1 else 0) :
    IsProbabilityMeasure μ := by
  have h := hμ ∅ ∅ (by simp) (by simp)
  have e : ∀ x : ℤ_[2], walsh ∅ (padicTape x) * walsh ∅ (padicTape x) = 1 := by
    intro x; simp [walsh]
  simp only [e, ite_true, integral_const, smul_eq_mul, mul_one] at h
  have hf : μ Set.univ ≠ ⊤ := by
    intro ht; simp [Measure.real, ht] at h
  have h1 : (μ Set.univ).toReal = 1 := by simpa [Measure.real] using h
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal hf, h1]; simp

/-- `Statement:` for any measure `μ` on ℤ_[2], if the `T`-coordinate of every `f` in
`walshCellBasis n` is `∫ f (toZModPow n x) * walsh T (padicTape x) ∂μ`, then the products
`walsh S ∘ padicTape`, `S ⊆ range n`, are orthonormal under `μ`. -/
theorem walsh_orthonormal_of_repr_eq_integral (μ : Measure ℤ_[2]) (n : ℕ)
    (h : ∀ (f : ZMod (2 ^ n) → ℝ) (T : Cells n),
      (walshCellBasis n).repr f T = ∫ x, f (PadicInt.toZModPow n x) * walsh T.1 (padicTape x) ∂μ) :
    ∀ S T : Finset ℕ, S ⊆ Finset.range n → T ⊆ Finset.range n →
      ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂μ = if S = T then 1 else 0 := by
  intro S T hS hT
  have hS' : S ∈ (Finset.range n).powerset := Finset.mem_powerset.2 hS
  have hT' : T ∈ (Finset.range n).powerset := Finset.mem_powerset.2 hT
  have h2 := h (walshCellBasis n ⟨S, hS'⟩) ⟨T, hT'⟩
  rw [Module.Basis.repr_self] at h2
  have hc : ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂μ =
      ∫ x, walshCellBasis n ⟨S, hS'⟩ (PadicInt.toZModPow n x) * walsh T (padicTape x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [walshCellBasis_apply]; rw [walshCell_toZModPow hS])
  rw [hc, ← h2, Finsupp.single_apply]
  by_cases hst : S = T
  · subst hst; simp
  · simp [hst]

/-- `Statement:` for any measure `μ` on ℤ_[2], the `T`-coordinate of every `f` in `walshCellBasis n`
is `∫ f (toZModPow n x) * walsh T (padicTape x) ∂μ` iff the products `walsh S ∘ padicTape`,
`S ⊆ range n`, are orthonormal under `μ`; both directions. -/
theorem walshCellBasis_repr_eq_integral_iff_orthonormal (μ : Measure ℤ_[2]) (n : ℕ) :
    (∀ (f : ZMod (2 ^ n) → ℝ) (T : Cells n),
      (walshCellBasis n).repr f T = ∫ x, f (PadicInt.toZModPow n x) * walsh T.1 (padicTape x) ∂μ) ↔
    ∀ S T : Finset ℕ, S ⊆ Finset.range n → T ⊆ Finset.range n →
      ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂μ = if S = T then 1 else 0 :=
  ⟨walsh_orthonormal_of_repr_eq_integral μ n, fun hμ f T =>
    haveI := isProbabilityMeasure_of_walsh_orthonormal μ n hμ
    walshCellBasis_repr_eq_integral_of_orthonormal μ n hμ f T⟩

-- Statement: CONTROL `(dirac 0 + dirac 1) / 2` on ℤ_[2]: the products over `Cells 1` are
-- orthonormal under it, and it is not `haarZp`.
example : (∀ S T : Finset ℕ, S ⊆ Finset.range 1 → T ⊆ Finset.range 1 →
      ∫ x, walsh S (padicTape x) * walsh T (padicTape x)
        ∂((1/2 : NNReal) • (Measure.dirac (0 : ℤ_[2]) + Measure.dirac 1)) = if S = T then 1 else 0) ∧
    (1/2 : NNReal) • (Measure.dirac (0 : ℤ_[2]) + Measure.dirac 1) ≠ haarZp (p := 2) := by
  set μ1 : Measure ℤ_[2] := (1/2 : NNReal) • (Measure.dirac 0 + Measure.dirac 1) with hμ1
  have hI : ∀ g : ℤ_[2] → ℝ, ∫ x, g x ∂μ1 = (g 0 + g 1) / 2 := by
    intro g
    rw [hμ1, integral_smul_nnreal_measure, integral_add_measure (integrable_dirac enorm_lt_top)
      (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
    simp only [NNReal.smul_def, smul_eq_mul]
    push_cast
    ring
  have h1 : padicTape (1 : ℤ_[2]) = padicTape (2 ^ 0) := by simp
  have b : walsh {0} (padicTape 1) = -1 := by rw [h1]; exact walsh_padicTape_two_pow (by simp)
  have c : walsh {1} (padicTape 1) = 1 := by rw [h1, padicTape_two_pow]; simp [walsh, bitChar]
  have e : ∀ w, walsh ∅ w = 1 := fun w => by simp [walsh]
  refine ⟨fun S T hS hT => ?_, fun heq => ?_⟩
  · simp only [Finset.range_one, Finset.subset_singleton_iff] at hS hT
    rw [hI]
    rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> simp [walsh_padicTape_zero, b, e]
  · have h := padic_walsh_orthonormal {1} ∅
    rw [← heq, hI] at h
    simp [walsh_padicTape_zero, c, e] at h

/-- `Statement:` for any measure `μ` on ℤ_[2], the products `walsh S ∘ padicTape`, `S ⊆ range n`,
are orthonormal under `μ` iff `∫ f (toZModPow n x) ∂μ = ∫ f (toZModPow n x) ∂haarZp` for every
`f : ZMod (2 ^ n) → ℝ`; both directions. -/
theorem walsh_orthonormal_iff_integral_comp_toZModPow_eq (μ : Measure ℤ_[2]) (n : ℕ) :
    (∀ S T : Finset ℕ, S ⊆ Finset.range n → T ⊆ Finset.range n →
      ∫ x, walsh S (padicTape x) * walsh T (padicTape x) ∂μ = if S = T then 1 else 0) ↔
    ∀ f : ZMod (2 ^ n) → ℝ,
      ∫ x, f (PadicInt.toZModPow n x) ∂μ = ∫ x, f (PadicInt.toZModPow n x) ∂(haarZp (p := 2)) := by
  refine ⟨fun hμ f => ?_, fun h S T hS hT => ?_⟩
  · have hT : (∅ : Finset ℕ) ∈ (Finset.range n).powerset := by simp
    have e : ∀ x : ℤ_[2], walsh ∅ (padicTape x) = 1 := fun x => by simp [walsh]
    have h1 := (walshCellBasis_repr_eq_integral_iff_orthonormal μ n).2 hμ f ⟨∅, hT⟩
    have h2 := walshCellBasis_repr_eq_integral n f ⟨∅, hT⟩
    simp only [e, mul_one] at h1 h2
    rw [← h1, ← h2]
  · have key := h (fun r => walshCell n S r * walshCell n T r)
    simp only [walshCell_toZModPow hS, walshCell_toZModPow hT] at key
    rw [key, padic_walsh_orthonormal]

/-- `Statement:` for any measure `μ` on ℤ_[2], the `T`-coordinate of every `f` in `walshCellBasis n`
is `∫ f (toZModPow n x) * walsh T (padicTape x) ∂μ` iff
`∫ f (toZModPow n x) ∂μ = ∫ f (toZModPow n x) ∂haarZp` for every `f : ZMod (2 ^ n) → ℝ`; both
directions. -/
theorem walshCellBasis_repr_eq_integral_iff_integral_comp_toZModPow_eq (μ : Measure ℤ_[2])
    (n : ℕ) :
    (∀ (f : ZMod (2 ^ n) → ℝ) (T : Cells n),
      (walshCellBasis n).repr f T = ∫ x, f (PadicInt.toZModPow n x) * walsh T.1 (padicTape x) ∂μ) ↔
    ∀ f : ZMod (2 ^ n) → ℝ,
      ∫ x, f (PadicInt.toZModPow n x) ∂μ = ∫ x, f (PadicInt.toZModPow n x) ∂(haarZp (p := 2)) :=
  (walshCellBasis_repr_eq_integral_iff_orthonormal μ n).trans
    (walsh_orthonormal_iff_integral_comp_toZModPow_eq μ n)

-- Statement: CONTROL `(dirac 0 + dirac 1) / 2` on ℤ_[2]: the coefficient formula of
-- `walshCellBasis_repr_eq_integral_iff_orthonormal` holds for it at `n = 1`.
example : ∀ (f : ZMod (2 ^ 1) → ℝ) (T : Cells 1), (walshCellBasis 1).repr f T =
    ∫ x, f (PadicInt.toZModPow 1 x) * walsh T.1 (padicTape x)
      ∂((1/2 : NNReal) • (Measure.dirac (0 : ℤ_[2]) + Measure.dirac 1)) := by
  set μ1 : Measure ℤ_[2] := (1/2 : NNReal) • (Measure.dirac 0 + Measure.dirac 1) with hμ1
  have hI : ∀ g : ℤ_[2] → ℝ, ∫ x, g x ∂μ1 = (g 0 + g 1) / 2 := by
    intro g
    rw [hμ1, integral_smul_nnreal_measure, integral_add_measure (integrable_dirac enorm_lt_top)
      (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
    simp only [NNReal.smul_def, smul_eq_mul]
    push_cast
    ring
  have h1 : padicTape (1 : ℤ_[2]) = padicTape (2 ^ 0) := by simp
  have b : walsh {0} (padicTape 1) = -1 := by rw [h1]; exact walsh_padicTape_two_pow (by simp)
  have e : ∀ w, walsh ∅ w = 1 := fun w => by simp [walsh]
  refine (walshCellBasis_repr_eq_integral_iff_orthonormal μ1 1).2 fun S T hS hT => ?_
  simp only [Finset.range_one, Finset.subset_singleton_iff] at hS hT
  rw [hI]
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> simp [walsh_padicTape_zero, b, e]

-- Statement: CONTROL `(dirac 0 + dirac 1) / 2` on ℤ_[2]: the coefficient formula fails for it at
-- `n = 2`.
example : ¬ ∀ (f : ZMod (2 ^ 2) → ℝ) (T : Cells 2), (walshCellBasis 2).repr f T =
    ∫ x, f (PadicInt.toZModPow 2 x) * walsh T.1 (padicTape x)
      ∂((1/2 : NNReal) • (Measure.dirac (0 : ℤ_[2]) + Measure.dirac 1)) := by
  set μ1 : Measure ℤ_[2] := (1/2 : NNReal) • (Measure.dirac 0 + Measure.dirac 1) with hμ1
  have hI : ∀ g : ℤ_[2] → ℝ, ∫ x, g x ∂μ1 = (g 0 + g 1) / 2 := by
    intro g
    rw [hμ1, integral_smul_nnreal_measure, integral_add_measure (integrable_dirac enorm_lt_top)
      (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
    simp only [NNReal.smul_def, smul_eq_mul]
    push_cast
    ring
  have h1 : padicTape (1 : ℤ_[2]) = padicTape (2 ^ 0) := by simp
  have c : walsh {1} (padicTape 1) = 1 := by rw [h1, padicTape_two_pow]; simp [walsh, bitChar]
  have e : ∀ w, walsh ∅ w = 1 := fun w => by simp [walsh]
  intro h
  have h2 := (walshCellBasis_repr_eq_integral_iff_orthonormal μ1 2).1 h {1} ∅ (by simp) (by simp)
  rw [hI] at h2
  simp [walsh_padicTape_zero, c, e] at h2

/-! ### § H. The Walsh products, one stage at a time -/

/-- `Statement:` for `n ∉ S`, `walsh (insert n S) w = walsh S w * walsh {n} w`. -/
theorem walsh_insert {n : ℕ} {S : Finset ℕ} (h : n ∉ S) (w : ℕ → Bool) :
    walsh (insert n S) w = walsh S w * walsh {n} w := by
  rw [walsh, walsh, walsh, Finset.prod_insert h, Finset.prod_singleton, mul_comm]

-- Statement: the product on two stages is the product of the one-stage readouts.
example (w : ℕ → Bool) : walsh {0, 1} w = walsh {0} w * walsh {1} w := by
  rw [walsh_insert (by simp), mul_comm]

/-- `Statement:` the Walsh products on the subsets of `range (n + 1)` are those on the subsets of
`range n` together with each of those times `walsh {n}`. -/
theorem walsh_image_powerset_range_succ (n : ℕ) :
    walsh '' ((Finset.range (n + 1)).powerset : Set (Finset ℕ)) =
      walsh '' ((Finset.range n).powerset : Set (Finset ℕ)) ∪
        (fun S w => walsh S w * walsh {n} w) '' ((Finset.range n).powerset : Set (Finset ℕ)) := by
  rw [Finset.range_add_one, Finset.powerset_insert, Finset.coe_union, Set.image_union,
    Finset.coe_image, Set.image_image]
  congr 1
  refine Set.image_congr fun S hS => ?_
  funext w
  exact walsh_insert (fun h => Finset.notMem_range_self
    (Finset.mem_powerset.1 (Finset.mem_coe.1 hS) h)) w

-- Reading: each added stage doubles the bank; the tensor-product (Kronecker) form is not stated here.
-- Reading: that form is in `ZeroParadox/Information/WalshTensor.lean` (`walsh_eq_levelEquiv_tprod`).

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms bitChar
#print axioms walsh
#print axioms measurable_walsh
#print axioms abs_walsh
#print axioms integral_coord
#print axioms integral_prod_coord
#print axioms prod_mul_prod_split
#print axioms prod_union_symmDiff
#print axioms card_symmDiff_ne_zero
#print axioms integral_walsh_mul
#print axioms integral_walsh
#print axioms walsh_orthogonal_iff
#print axioms walsh_pairwise_orthogonal_iff
#print axioms integral_walsh_mul_self
#print axioms integral_walsh_mul_fair
#print axioms padic_walsh_orthonormal
#print axioms walsh_xor
#print axioms bSig
#print axioms biasedBit
#print axioms biasedWalsh
#print axioms integral_biasedWalsh_mul
#print axioms walsh_linearIndependent
#print axioms integral_walsh_sub_const_sq
#print axioms sets4
#print axioms cardTab
#print axioms card_sets4
#print axioms gram4
#print axioms det_gram4
#print axioms det_gram4_ne_zero_iff
#print axioms twoAtoms
#print axioms integral_twoAtoms
#print axioms bitChar_mul_self
#print axioms walsh_mul_walsh
#print axioms appr_eq_of_toZModPow_eq
#print axioms toZModPow_eq_iff_appr_eq
#print axioms walsh_padicTape_eq_of_appr_eq
#print axioms walshCell
#print axioms walshCell_toZModPow
#print axioms Cells
#print axioms card_cells
#print axioms finrank_cellFun
#print axioms walshCell_linearIndependent
#print axioms walshCell_span
#print axioms walshCellBasis
#print axioms exists_walsh_expansion
#print axioms appr_two_pow
#print axioms padicTape_two_pow
#print axioms walsh_padicTape_zero
#print axioms walsh_padicTape_two_pow
#print axioms walsh_padicTape_cell_iff
#print axioms walshCellBasis_apply
#print axioms walsh_expansion_repr
#print axioms integrable_walsh_mul
#print axioms walshCellBasis_repr_eq_integral_of_orthonormal
#print axioms walshCellBasis_repr_eq_integral
#print axioms walsh_expansion_unique
#print axioms isProbabilityMeasure_of_walsh_orthonormal
#print axioms walsh_orthonormal_of_repr_eq_integral
#print axioms walshCellBasis_repr_eq_integral_iff_orthonormal
#print axioms walsh_orthonormal_iff_integral_comp_toZModPow_eq
#print axioms walshCellBasis_repr_eq_integral_iff_integral_comp_toZModPow_eq
#print axioms walsh_insert
#print axioms walsh_image_powerset_range_succ
end PurityCheck
