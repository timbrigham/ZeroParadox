import ZeroParadox.Valuation.PoleCorners
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# The area-preserving Hénon map over the 2-adic numbers

## Engineer's Take

That sounds a lot like our four point pole representation. There was a grain or directionality to that pole representation as well. I visualized it as turning and moving up.

---
## Formal Overview (AI-assisted)
`F a (x, y) = (a - y - x², x)` over `ℚ_[2]`, and `J a`, the points whose full orbit is bounded. § I squares; § II orbits;
§ III `compact_J`, `full_shift`, `nonempty_iff`; § IV by size `J_four`, `J_four_empty`, `J_two_empty`, `J_small`, `S_isometry`;
for every `a` `shift_iff`, `isometry_iff_not_shift`, `three_cases`; § V `full_turn`; § VI the four corners, `F_cornerPt`,
`flip_F`; § VII `horseshoe_coords`; § VIII `cycle_twelve`, `cycle_three_iff`. Credits and what is not proved: `HenonTwo.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.HenonTwo
open Polynomial

/-! ### § I. Sums and squares -/

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem norm_two' : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)

/-- `Statement:` two 2-adic numbers of equal norm have a sum of at most half that norm. -/
theorem add_half {u v : ℚ_[2]} (h : ‖u‖ = ‖v‖) : ‖u + v‖ ≤ ‖u‖ / 2 := by
  by_cases hu : u = 0
  · subst hu; have : v = 0 := by simpa using h.symm
    simp [this]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hw : ‖v / u‖ = 1 := by rw [norm_div, ← h, div_self hn]
  let w : ℤ_[2] := ⟨v / u, hw.le⟩
  have hw1 : ‖w‖ = 1 := hw
  have key : ‖w + 1‖ ≤ 2⁻¹ := by
    have hz : PadicInt.toZMod (p := 2) w ≠ 0 := by
      intro h0
      have : w ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h0
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, hw1] at this
      exact lt_irrefl _ this
    have h1 : PadicInt.toZMod (p := 2) (w + 1) = 0 := by
      rw [map_add, map_one]; revert hz; generalize PadicInt.toZMod (p := 2) w = z; revert z; decide
    have h2 : w + 1 ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h1
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
    obtain ⟨c, hc⟩ := h2
    rw [hc, norm_mul]
    have : ‖((2 : ℕ) : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    rw [this]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one c)
  have e : u + v = u * ((w + 1 : ℤ_[2]) : ℚ_[2]) := by
    push_cast; show u + v = u * (v / u + 1); field_simp; ring
  rw [e, norm_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by rw [← PadicInt.norm_def]; exact key) (norm_nonneg _)

/-- `Statement:` `1 + t` is a square once `|t| ≤ 1/8`. -/
theorem sq_one_add {t : ℤ_[2]} (ht : ‖t‖ ≤ 1 / 8) : ∃ z : ℤ_[2], z ^ 2 = 1 + t := by
  have h := hensels_lemma (p := 2) (F := (X ^ 2 - C (1 + t) : ℤ_[2][X])) (a := 1) (by
    simp only [Polynomial.aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, derivative_sub, derivative_X_pow, derivative_C]
    simp [norm_two']
    linarith)
  obtain ⟨z, hz, -⟩ := h
  refine ⟨z, ?_⟩
  simpa [Polynomial.aeval_def, sub_eq_zero] using hz

variable {a : ℚ_[2]} {x : ℤ → ℚ_[2]}

theorem two_le {u : ℚ_[2]} (h : 1 < ‖u‖) : 2 ≤ ‖u‖ := by
  by_contra hu
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one u 0).2 (by simpa using hu)
  simp only [zpow_zero] at this
  linarith

/-- `Statement:` a term of size above 1 with `‖a‖ < ‖x n‖ ^ 2` has a neighbour at least twice its size, with the same two
properties. -/
theorem grow (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) {n : ℤ} (h1 : 1 < ‖x n‖) (h : ‖a‖ < ‖x n‖ ^ 2) :
    ∃ m, (m = n + 1 ∨ m = n - 1) ∧ 1 < ‖x m‖ ∧ ‖a‖ < ‖x m‖ ^ 2 ∧ 2 * ‖x n‖ ≤ ‖x m‖ := by
  have hM := two_le h1
  have e : ‖x (n + 1) + x (n - 1)‖ = ‖x n‖ ^ 2 := by
    rw [hx, sub_eq_add_neg, Padic.add_eq_max_of_ne (by rw [norm_neg, norm_pow]; exact h.ne), norm_neg, norm_pow,
      max_eq_right h.le]
  have hm := Padic.nonarchimedean (x (n + 1)) (x (n - 1))
  rw [e] at hm
  have k : ∀ t : ℝ, ‖x n‖ ^ 2 ≤ t → 1 < t ∧ ‖a‖ < t ^ 2 ∧ 2 * ‖x n‖ ≤ t := fun t ht => by
    have h4 : 4 ≤ t := by nlinarith
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  rcases le_max_iff.1 hm with h' | h'
  · exact ⟨n + 1, Or.inl rfl, k _ h'⟩
  · exact ⟨n - 1, Or.inr rfl, k _ h'⟩

/-- `Statement:` for every `a`, each term of a bounded orbit satisfies `‖x n‖ ≤ 1` or `‖x n‖ ^ 2 ≤ ‖a‖`. -/
theorem bdd_or (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B) (n : ℤ) :
    ‖x n‖ ≤ 1 ∨ ‖x n‖ ^ 2 ≤ ‖a‖ := by
  by_contra hc
  push Not at hc
  have : ∀ k : ℕ, ∃ m, 1 < ‖x m‖ ∧ ‖a‖ < ‖x m‖ ^ 2 ∧ (2 : ℝ) ^ k ≤ ‖x m‖ := by
    intro k
    induction k with
    | zero => exact ⟨n, hc.1, hc.2, by simpa using hc.1.le⟩
    | succ k ih =>
      obtain ⟨m, h1, h2, h3⟩ := ih
      obtain ⟨m', -, h4, h5, h6⟩ := grow hx h1 h2
      exact ⟨m', h4, h5, by rw [pow_succ]; linarith⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨m, -, -, h2⟩ := this k
  linarith [hB m]

/-- `Statement:` for `1 ≤ ‖a‖`, every term of a bounded orbit satisfies `‖x n‖ ^ 2 ≤ ‖a‖`. -/
theorem le_of_bdd (ha : 1 ≤ ‖a‖) (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B) (n : ℤ) :
    ‖x n‖ ^ 2 ≤ ‖a‖ := by
  rcases bdd_or hx hB n with h | h
  · nlinarith [norm_nonneg (x n)]
  · exact h

/-- `Statement:` for `‖a‖ < 4`, every term of a bounded orbit is a 2-adic integer. -/
theorem le_one_of_bdd (ha : ‖a‖ < 4) (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B)
    (n : ℤ) : ‖x n‖ ≤ 1 := by
  rcases bdd_or hx hB n with h | h
  · exact h
  · by_contra hc
    have := two_le (not_le.1 hc)
    nlinarith

/-- `Statement:` for `4 < ‖a‖`, every term of a bounded orbit has `‖x n‖ ^ 2 = ‖a‖`. -/
theorem norm_eq (ha : 4 < ‖a‖) (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B) (n : ℤ) :
    ‖x n‖ ^ 2 = ‖a‖ := by
  have hs : ‖x (n + 1) + x (n - 1)‖ < ‖a‖ := by
    refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
    · have := le_of_bdd (by linarith) hx hB (n + 1); nlinarith [norm_nonneg (x (n + 1))]
    · have := le_of_bdd (by linarith) hx hB (n - 1); nlinarith [norm_nonneg (x (n - 1))]
  have e : x n ^ 2 = a + -(x (n + 1) + x (n - 1)) := by rw [hx]; ring
  rw [← norm_pow, e, Padic.add_eq_max_of_ne (by rw [norm_neg]; exact hs.ne'), norm_neg, max_eq_left hs.le]

/-- `Statement:` for `|a| > 4`, a bounded two-sided orbit forces `a` to be a square. -/
theorem isSquare_of_bdd (ha : 4 < ‖a‖) (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) {B : ℝ}
    (hB : ∀ n, ‖x n‖ ≤ B) : IsSquare a := by
  have hN := norm_eq ha hx hB
  have same : ∀ n, ‖x n‖ = ‖x 0‖ := fun n =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((hN n).trans (hN 0).symm)
  have h0 : 2 < ‖x 0‖ := by nlinarith [norm_nonneg (x 0), hN 0]
  have hne : x 0 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have h4 : 4 ≤ ‖x 0‖ := by
    obtain ⟨k, hk'⟩ : ∃ k : ℤ, ‖x 0‖ = (2 : ℝ) ^ (-k) :=
      ⟨_, by simpa using Padic.norm_eq_zpow_neg_valuation hne⟩
    rw [hk'] at h0 ⊢
    have : (1 : ℤ) < -k := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (by simpa using h0)
    calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
      _ ≤ 2 ^ (-k) := zpow_le_zpow_right₀ one_le_two (by omega)
  have hs : ‖x (0 + 1) + x (0 - 1)‖ ≤ ‖x 0‖ / 2 := by
    have := add_half ((same (0 + 1)).trans (same (0 - 1)).symm)
    rwa [same (0 + 1)] at this
  have ht : ‖(x (0 + 1) + x (0 - 1)) / x 0 ^ 2‖ ≤ 1 / 8 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨z, hz⟩ := sq_one_add (t := ⟨_, ht.trans (by norm_num)⟩) ht
  have hz' : (z : ℚ_[2]) ^ 2 = 1 + (x (0 + 1) + x (0 - 1)) / x 0 ^ 2 := by
    have := congrArg (Subtype.val) hz
    push_cast at this
    exact this
  refine ⟨x 0 * z, ?_⟩
  have : a = x 0 ^ 2 + (x (0 + 1) + x (0 - 1)) := by rw [hx]; ring
  rw [← sq, mul_pow, hz', mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hne), mul_one]
  exact this


/-! ### § II. The map and its orbits -/

noncomputable section

/-- The Hénon map `(x, y) ↦ (a - y - x², x)`, a permutation of the plane. -/
def F (a : ℚ_[2]) : Equiv.Perm (ℚ_[2] × ℚ_[2]) where
  toFun p := (a - p.2 - p.1 ^ 2, p.1)
  invFun p := (p.2, a - p.1 - p.2 ^ 2)
  left_inv p := by ext <;> simp; ring
  right_inv p := by ext <;> simp; ring

/-- The points whose full orbit, forwards and backwards, is bounded. -/
def J (a : ℚ_[2]) : Set (ℚ_[2] × ℚ_[2]) := {p | ∃ B : ℝ, ∀ n : ℤ, ‖(F a ^ n) p‖ ≤ B}

/-- First coordinate at time `n`. -/
def orb (a : ℚ_[2]) (p : ℚ_[2] × ℚ_[2]) (n : ℤ) : ℚ_[2] := ((F a ^ n) p).1

theorem F_succ (a : ℚ_[2]) (p) (n : ℤ) : (F a ^ (n + 1)) p = F a ((F a ^ n) p) := by
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

theorem orb_snd (a : ℚ_[2]) (p) (n : ℤ) : ((F a ^ n) p).2 = orb a p (n - 1) := by
  have := F_succ a p (n - 1)
  rw [sub_add_cancel] at this
  rw [this]; rfl

theorem orb_rec (a : ℚ_[2]) (p) (n : ℤ) : orb a p (n + 1) + orb a p (n - 1) = a - orb a p n ^ 2 := by
  rw [← orb_snd]
  show ((F a ^ (n + 1)) p).1 + _ = _
  rw [F_succ]
  show a - ((F a ^ n) p).2 - ((F a ^ n) p).1 ^ 2 + _ = a - ((F a ^ n) p).1 ^ 2
  ring

/-- `Statement:` a sequence satisfying the recurrence is the orbit of its starting pair. -/
theorem orb_of_rec {a : ℚ_[2]} {x : ℤ → ℚ_[2]} (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) (n : ℤ) :
    (F a ^ n) (x 0, x (-1)) = (x n, x (n - 1)) := by
  have step : ∀ n, F a (x n, x (n - 1)) = (x (n + 1), x (n + 1 - 1)) := fun n => by
    ext
    · show a - x (n - 1) - x n ^ 2 = _
      linear_combination -hx n
    · show x n = _
      rw [add_sub_cancel_right]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [F_succ, ih, step]
  | pred n ih =>
    apply (F a).injective
    rw [← F_succ, sub_add_cancel, ih, step, sub_add_cancel]

/-! ### § III. `4 < ‖a‖`: the two-sided shift, or nothing -/

/-- The sign of a symbol. -/
def sg (b : Bool) : ℤ_[2] := if b then 1 else -1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
theorem sg_norm (b : Bool) : ‖sg b‖ = 1 := by cases b <;> simp [sg]

/-- Half the sum of two signs. -/
def hf (b b' : Bool) : ℤ_[2] := if b = b' then sg b else 0

theorem two_hf (b b' : Bool) : 2 * hf b b' = sg b + sg b' := by
  cases b <;> cases b' <;> simp [hf, sg] <;> norm_num

/-- The contraction. -/
def Phi (g : ℤ_[2]) (b : ℤ → Bool) (m : ℤ → ℤ_[2]) (n : ℤ) : ℤ_[2] :=
  -g * (hf (b (n + 1)) (b (n - 1)) + 2 * (sg (b (n + 1)) * m (n + 1) + sg (b (n - 1)) * m (n - 1))) - 2 * m n ^ 2

/-- The orbit coordinate, divided by `c`. -/
def yy (b : ℤ → Bool) (m : ℤ → ℤ_[2]) (n : ℤ) : ℤ_[2] := sg (b n) * (1 + 4 * m n)

theorem rec_iff (g : ℤ_[2]) (b : ℤ → Bool) (m : ℤ → ℤ_[2]) (n : ℤ) :
    4 * g * (yy b m (n + 1) + yy b m (n - 1)) = 1 - yy b m n ^ 2 ↔ m n = Phi g b m n := by
  have h1 := two_hf (b (n + 1)) (b (n - 1))
  have h2 := sg_sq (b n)
  have h8 : (8 : ℤ_[2]) ≠ 0 := by norm_num
  constructor
  · intro h
    apply mul_left_cancel₀ h8
    simp only [yy, Phi] at h ⊢
    linear_combination h - (1 + 4 * m n) ^ 2 * h2 + 4 * g * h1
  · intro h
    simp only [yy, Phi] at h ⊢
    linear_combination 8 * h + (1 + 4 * m n) ^ 2 * h2 - 4 * g * h1

theorem Phi_dist (g : ℤ_[2]) (b : ℤ → Bool) {m m' : ℤ → ℤ_[2]} {C : ℝ} (h : ∀ n, ‖m n - m' n‖ ≤ C) (n : ℤ) :
    ‖Phi g b m n - Phi g b m' n‖ ≤ 2⁻¹ * C := by
  have e : Phi g b m n - Phi g b m' n = 2 * ((-g * sg (b (n + 1))) * (m (n + 1) - m' (n + 1)) +
      (-g * sg (b (n - 1))) * (m (n - 1) - m' (n - 1)) + (-(m n + m' n)) * (m n - m' n)) := by
    simp only [Phi]; ring
  have k : ∀ (u : ℤ_[2]) (j : ℤ), ‖u * (m j - m' j)‖ ≤ C := fun u j => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one u)).trans (h j)
  rw [e, norm_mul, norm_two']
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (PadicInt.nonarchimedean _ _).trans (max_le ((PadicInt.nonarchimedean _ _).trans (max_le (k _ _) (k _ _))) (k _ _))

open BoundedContinuousFunction in
/-- `Statement:` for every `g`, every sign sequence has exactly one solution. -/
theorem existsUnique_m (g : ℤ_[2]) (b : ℤ → Bool) : ∃! m : ℤ → ℤ_[2], ∀ n, m n = Phi g b m n := by
  let T : (ℤ →ᵇ ℤ_[2]) → (ℤ →ᵇ ℤ_[2]) := fun m =>
    ofNormedAddCommGroupDiscrete (Phi g b m) 1 fun _ => PadicInt.norm_le_one _
  have hT : ContractingWith 2⁻¹ T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun m m' => ?_⟩
    refine (dist_le (by positivity)).2 fun n => ?_
    rw [dist_eq_norm]
    have := Phi_dist g b (m := m) (m' := m') (C := dist m m')
      (fun n => by rw [← dist_eq_norm]; exact dist_coe_le_dist n) n
    have e : ((2⁻¹ : NNReal) : ℝ) = 2⁻¹ := by norm_num
    rw [e]; exact this
  refine ⟨(ContractingWith.fixedPoint T hT : ℤ →ᵇ ℤ_[2]), fun n => ?_, fun m hm => ?_⟩
  · exact (DFunLike.congr_fun hT.fixedPoint_isFixedPt n).symm
  · let M : ℤ →ᵇ ℤ_[2] := ofNormedAddCommGroupDiscrete m 1 fun _ => PadicInt.norm_le_one _
    have hM : Function.IsFixedPt T M := by ext n; exact congrArg _ (hm n).symm
    exact congrArg (fun f : ℤ →ᵇ ℤ_[2] => (f : ℤ → ℤ_[2])) (hT.fixedPoint_unique hM)

theorem even_or (k : ℤ_[2]) : (∃ j, k = 2 * j) ∨ ∃ j, k + 1 = 2 * j := by
  have key : ∀ w : ℤ_[2], PadicInt.toZMod (p := 2) w = 0 → ∃ j, w = 2 * j := fun w h => by
    have h2 : w ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
    obtain ⟨j, hj⟩ := h2
    exact ⟨j, by simpa using hj⟩
  have : ∀ z : ZMod 2, z = 0 ∨ z + 1 = 0 := by decide
  rcases this (PadicInt.toZMod (p := 2) k) with h | h
  · exact Or.inl (key k h)
  · exact Or.inr (key (k + 1) (by rw [map_add, map_one, h]))

/-- `Statement:` a 2-adic unit is plus or minus `1 + 4m`. -/
theorem unit_form {y : ℤ_[2]} (hy : ‖y‖ = 1) : ∃ (b : Bool) (m : ℤ_[2]), y = sg b * (1 + 4 * m) := by
  rcases even_or y with ⟨j, rfl⟩ | ⟨j, hj⟩
  · rw [norm_mul, norm_two'] at hy
    have := PadicInt.norm_le_one j
    linarith
  rcases even_or j with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ⟨false, -i, by simp only [sg, Bool.false_eq_true, ite_false]; linear_combination hj⟩
  · exact ⟨true, i - 1, by simp only [sg, ite_true]; linear_combination hj + 2 * hi⟩

theorem sg_near (b : Bool) (m : ℤ_[2]) : ‖sg b * (1 + 4 * m) - 1‖ < 2⁻¹ ↔ b = true := by
  have h4 : ‖(4 : ℤ_[2])‖ = 4⁻¹ := by
    rw [show (4 : ℤ_[2]) = 2 * 2 by norm_num, norm_mul, norm_two']; norm_num
  have hm : ‖4 * m‖ ≤ 4⁻¹ := by
    rw [norm_mul, h4]; exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one m)
  cases b
  · simp only [sg, Bool.false_eq_true, ite_false, iff_false, not_lt]
    have e : (-1 : ℤ_[2]) * (1 + 4 * m) - 1 = -(2 + 4 * m) := by ring
    rw [e, norm_neg, PadicInt.norm_add_eq_max_of_ne (by rw [norm_two']; intro h; rw [← h] at hm; norm_num at hm), norm_two']
    exact le_max_left _ _
  · simp only [sg, ite_true, iff_true]
    rw [show (1 : ℤ_[2]) * (1 + 4 * m) - 1 = 4 * m by ring]
    exact hm.trans_lt (by norm_num)

section
variable {c : ℚ_[2]}

theorem c_ne (hc : 4 ≤ ‖c‖) : c ≠ 0 := norm_ne_zero_iff.1 (by linarith)

theorem norm_g (hc : 4 ≤ ‖c‖) : ‖(4 * c)⁻¹‖ ≤ 1 := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  rw [norm_inv, norm_mul, show (4 : ℚ_[2]) = 2 * 2 by norm_num, norm_mul, h2]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- `1 / (4c)`, a 2-adic integer. -/
def gg (hc : 4 ≤ ‖c‖) : ℤ_[2] := ⟨(4 * c)⁻¹, norm_g hc⟩

theorem gg_mul (hc : 4 ≤ ‖c‖) : 4 * (gg hc : ℚ_[2]) * c = 1 := by
  have := c_ne hc
  show 4 * (4 * c)⁻¹ * c = 1
  field_simp

theorem coe_four : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := by norm_cast

/-- `Statement:` for `4 ≤ ‖c‖`, the recurrence for `c * y` over the field is the recurrence for `y` over the integers. -/
theorem rec_scale (hc : 4 ≤ ‖c‖) (y y' y'' : ℤ_[2]) :
    c * y' + c * y'' = c ^ 2 - (c * y) ^ 2 ↔ 4 * gg hc * (y' + y'') = 1 - y ^ 2 := by
  have h0 := c_ne hc
  have hg := gg_mul hc
  constructor <;> intro h
  · apply PadicInt.ext
    push_cast
    rw [coe_four]
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination h + c * ((y' : ℚ_[2]) + y'') * hg
  · have h := congrArg ((↑) : ℤ_[2] → ℚ_[2]) h
    push_cast at h
    rw [coe_four] at h
    linear_combination c ^ 2 * h - c * ((y' : ℚ_[2]) + y'') * hg

theorem sq_big (hc : 4 ≤ ‖c‖) : 4 < ‖c ^ 2‖ := by rw [norm_pow]; nlinarith

theorem orb_norm (hc : 4 ≤ ‖c‖) {p} (hp : p ∈ J (c ^ 2)) (n : ℤ) : ‖orb (c ^ 2) p n‖ = ‖c‖ := by
  obtain ⟨B, hB⟩ := hp
  have := norm_eq (sq_big hc) (orb_rec _ p) (fun n => (norm_fst_le _).trans (hB n)) n
  rw [norm_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- `Statement:` for `4 ≤ ‖c‖`, every bounded orbit has symbols and a solution of the contraction. -/
theorem exists_data (hc : 4 ≤ ‖c‖) {p} (hp : p ∈ J (c ^ 2)) :
    ∃ (b : ℤ → Bool) (m : ℤ → ℤ_[2]), (∀ n, orb (c ^ 2) p n = c * yy b m n) ∧ ∀ n, m n = Phi (gg hc) b m n := by
  have h0 := c_ne hc
  have hn : ∀ n, ‖orb (c ^ 2) p n / c‖ = 1 := fun n => by
    rw [norm_div, orb_norm hc hp, div_self (norm_ne_zero_iff.2 h0)]
  choose b m hbm using fun n => unit_form (y := ⟨orb (c ^ 2) p n / c, (hn n).le⟩) (hn n)
  have h1 : ∀ n, orb (c ^ 2) p n = c * yy b m n := fun n => by
    have := congrArg Subtype.val (hbm n)
    rw [show ((yy b m n : ℤ_[2]) : ℚ_[2]) = orb (c ^ 2) p n / c from this.symm]
    field_simp
  refine ⟨b, m, h1, fun n => (rec_iff _ b m n).1 ((rec_scale hc _ _ _).1 ?_)⟩
  rw [← h1, ← h1, ← h1]; exact orb_rec _ p n

/-- The symbol at time `n`: is the orbit near `c`, or near `-c`? -/
def sym (c : ℚ_[2]) (p : J (c ^ 2)) (n : ℤ) : Bool := decide (‖orb (c ^ 2) p n - c‖ < ‖c‖ / 2)

theorem sym_eq (hc : 4 ≤ ‖c‖) (p : J (c ^ 2)) {b : ℤ → Bool} {m : ℤ → ℤ_[2]}
    (h : ∀ n, orb (c ^ 2) p n = c * yy b m n) : sym c p = b := by
  funext n
  have hp : 0 < ‖c‖ := by linarith
  have e : ‖orb (c ^ 2) p n - c‖ = ‖c‖ * ‖sg (b n) * (1 + 4 * m n) - 1‖ := by
    rw [h, PadicInt.norm_def, ← norm_mul]; congr 1; simp only [yy]; push_cast; ring
  have : ‖orb (c ^ 2) p n - c‖ < ‖c‖ / 2 ↔ b n = true := by
    rw [e, ← sg_near (b n) (m n), div_eq_mul_inv]
    exact mul_lt_mul_iff_right₀ hp
  rw [sym, Bool.eq_iff_iff, decide_eq_true_iff]; exact this

theorem sym_inj (hc : 4 ≤ ‖c‖) : Function.Injective (sym c) := by
  intro p q h
  obtain ⟨b, m, h1, h2⟩ := exists_data hc p.2
  obtain ⟨b', m', h1', h2'⟩ := exists_data hc q.2
  have hb : b = b' := (sym_eq hc p h1).symm.trans (h.trans (sym_eq hc q h1'))
  subst hb
  have hm : m = m' := (existsUnique_m (gg hc) b).unique h2 h2'
  subst hm
  have ho : ∀ n, orb (c ^ 2) p n = orb (c ^ 2) q n := fun n => (h1 n).trans (h1' n).symm
  have a0 := ho 0
  have a1 := ho (0 - 1)
  rw [← orb_snd, ← orb_snd] at a1
  apply Subtype.ext
  exact Prod.ext (by simpa [orb] using a0) (by simpa using a1)

theorem sym_surj (hc : 4 ≤ ‖c‖) : Function.Surjective (sym c) := by
  intro b
  obtain ⟨m, hm, -⟩ := existsUnique_m (gg hc) b
  let x : ℤ → ℚ_[2] := fun n => c * yy b m n
  have hx : ∀ n, x (n + 1) + x (n - 1) = c ^ 2 - x n ^ 2 := fun n =>
    (rec_scale hc _ _ _).2 ((rec_iff _ b m n).2 (hm n))
  have hB : ∀ n, ‖x n‖ ≤ ‖c‖ := fun n => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one (yy b m n))
  refine ⟨⟨(x 0, x (-1)), ‖c‖, fun n => ?_⟩, sym_eq hc _ (m := m) fun n => ?_⟩
  · rw [orb_of_rec hx]; exact max_le (hB _) (hB _)
  · show ((F (c ^ 2) ^ n) (x 0, x (-1))).1 = _
    rw [orb_of_rec hx]

theorem cont_F (a : ℚ_[2]) : Continuous (F a) := by
  show Continuous fun p : ℚ_[2] × ℚ_[2] => (a - p.2 - p.1 ^ 2, p.1)
  fun_prop

theorem cont_Finv (a : ℚ_[2]) : Continuous ((F a)⁻¹ : Equiv.Perm _) := by
  show Continuous fun p : ℚ_[2] × ℚ_[2] => (p.2, a - p.1 - p.2 ^ 2)
  fun_prop

theorem cont_zpow (a : ℚ_[2]) (n : ℤ) : Continuous (F a ^ n : Equiv.Perm _) := by
  induction n using Int.induction_on with
  | zero => exact continuous_id
  | succ n ih => rw [zpow_add, zpow_one]; exact ih.comp (cont_F a)
  | pred n ih => rw [zpow_sub, zpow_one]; exact ih.comp (cont_Finv a)

theorem cont_orb (a : ℚ_[2]) (n : ℤ) : Continuous fun p => orb a p n := continuous_fst.comp (cont_zpow a n)

theorem orb_le {a : ℚ_[2]} {p} (hp : p ∈ J a) (n : ℤ) : ‖orb a p n‖ ≤ max 1 ‖a‖ := by
  obtain ⟨B, hB⟩ := hp
  rcases bdd_or (orb_rec a p) (fun n => (norm_fst_le _).trans (hB n)) n with h | h
  · exact h.trans (le_max_left _ _)
  · by_cases h1 : ‖orb a p n‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · exact le_trans (by nlinarith [not_le.1 h1]) (le_max_right _ _)

theorem J_eq (a : ℚ_[2]) : J a = ⋂ n : ℤ, {p | ‖orb a p n‖ ≤ max 1 ‖a‖} := by
  ext p
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun hp n => orb_le hp n, fun h => ⟨max 1 ‖a‖, fun n => max_le (h n) ?_⟩⟩
  rw [orb_snd]; exact h _

/-- `Statement:` for every `a`, the set of points with bounded full orbit is compact. -/
theorem compact_J (a : ℚ_[2]) : IsCompact (J a) := by
  refine (isCompact_closedBall (0 : ℚ_[2] × ℚ_[2]) (max 1 ‖a‖)).of_isClosed_subset ?_ fun p hp => ?_
  · rw [J_eq a]
    exact isClosed_iInter fun n => isClosed_le (cont_orb _ n).norm continuous_const
  · rw [mem_closedBall_zero_iff]
    have h1 := orb_le hp (0 - 1)
    rw [← orb_snd] at h1
    exact max_le (by simpa [orb] using orb_le hp 0) (by simpa using h1)

theorem cont_sym : Continuous (sym c) := by
  refine continuous_pi fun n => (continuous_bool_rng true).2 ?_
  have : (fun p : J (c ^ 2) => sym c p n) ⁻¹' {true} =
      (fun p : J (c ^ 2) => orb (c ^ 2) p n) ⁻¹' Metric.ball c (‖c‖ / 2) := by
    ext p; simp [sym, dist_eq_norm]
  rw [this]
  exact (IsUltrametricDist.isClopen_ball c _).preimage ((cont_orb _ n).comp continuous_subtype_val)

theorem F_mem {a : ℚ_[2]} {p} (hp : p ∈ J a) : F a p ∈ J a := by
  obtain ⟨B, hB⟩ := hp
  refine ⟨B, fun n => ?_⟩
  have := hB (n + 1)
  rwa [zpow_add, zpow_one, Equiv.Perm.mul_apply] at this

/-- `Statement:` for `4 ≤ ‖c‖`, the points with bounded full orbit under `(x, y) ↦ (c² - y - x², x)` are homeomorphic
to the two-sided sequences of two symbols, the map acting as the shift. -/
theorem full_shift (hc : 4 ≤ ‖c‖) :
    ∃ e : J (c ^ 2) ≃ₜ (ℤ → Bool), ∀ (p : J (c ^ 2)) (n : ℤ), e ⟨F (c ^ 2) p, F_mem p.2⟩ n = e p (n + 1) := by
  have : CompactSpace (J (c ^ 2)) := isCompact_iff_compactSpace.1 (compact_J _)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (sym c) ⟨sym_inj hc, sym_surj hc⟩) cont_sym,
    fun p n => ?_⟩
  show sym c _ n = sym c p (n + 1)
  have : orb (c ^ 2) (F (c ^ 2) p) n = orb (c ^ 2) p (n + 1) := by
    simp only [orb]; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
  simp only [sym, this]

end

/-- `Statement:` for `a = c²`, with any `c`, four steps return each point whose coordinates are `c` or `-c`. -/
theorem corner_fix {c : ℚ_[2]} {z : ℚ_[2] × ℚ_[2]} (h1 : z.1 = c ∨ z.1 = -c) (h2 : z.2 = c ∨ z.2 = -c) :
    (F (c ^ 2) ^ (4 : ℤ)) z = z := by
  have stp : ∀ s t : ℚ_[2], (s = c ∨ s = -c) → F (c ^ 2) (s, t) = (-t, s) := fun s t hs => by
    show (c ^ 2 - t - s ^ 2, s) = _
    have : s ^ 2 = c ^ 2 := by rcases hs with rfl | rfl <;> ring
    rw [this]; congr 1; ring
  have neg : ∀ t : ℚ_[2], (t = c ∨ t = -c) → (-t = c ∨ -t = -c) := by rintro t (rfl | rfl) <;> simp
  obtain ⟨u, v⟩ := z
  show F (c ^ 2) (F (c ^ 2) (F (c ^ 2) (F (c ^ 2) (u, v)))) = _
  rw [stp u v h1, stp _ _ (neg v h2), stp _ _ (neg u h1), stp _ _ (by simpa using h2)]
  simp

/-- `Statement:` a point returned by some nonzero number of steps has a bounded full orbit. -/
theorem mem_J_of_return {a : ℚ_[2]} {z : ℚ_[2] × ℚ_[2]} {k : ℕ} (hk : k ≠ 0) (h : (F a ^ k) z = z) : z ∈ J a := by
  have hz : ∀ q : ℤ, (F a ^ ((k : ℤ) * q)) z = z := fun q => by
    rw [zpow_mul, zpow_natCast]
    exact Function.IsFixedPt.perm_zpow (e := F a ^ k) h q
  refine ⟨∑ i ∈ Finset.range k, ‖(F a ^ i) z‖, fun n => ?_⟩
  have hk' : (0 : ℤ) < k := by omega
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hk'.ne')
  have hlt : i < k := by have := Int.emod_lt_of_pos n hk'; omega
  have hn : n = (i : ℤ) + k * (n / k) := by rw [← hi]; exact (Int.emod_add_mul_ediv n k).symm
  rw [hn, zpow_add, Equiv.Perm.mul_apply, hz, zpow_natCast]
  exact Finset.single_le_sum (f := fun i => ‖(F a ^ i) z‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hlt)

/-- `Statement:` for `|a| > 4`: some full orbit is bounded iff `a` is a square. -/
theorem nonempty_iff {a : ℚ_[2]} (ha : 4 < ‖a‖) : (J a).Nonempty ↔ IsSquare a := by
  constructor
  · rintro ⟨p, B, hB⟩
    exact isSquare_of_bdd ha (orb_rec a p) fun n => (norm_fst_le _).trans (hB n)
  · rintro ⟨c, rfl⟩
    rw [← sq]
    exact ⟨(c, c), mem_J_of_return four_ne_zero (corner_fix (Or.inl rfl) (Or.inl rfl))⟩

end

/-! ### § IV. The sizes `‖a‖ ≤ 4` -/

section Four
variable {a : ℚ_[2]} {x : ℤ → ℚ_[2]}

/-- `Statement:` for `‖a‖ = 4`, every term of a bounded orbit has size `2`. -/
theorem norm_eq4 (ha : ‖a‖ = 4) (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2) {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B) (n : ℤ) :
    ‖x n‖ = 2 := by
  have h2 : ∀ m, ‖x m‖ ≤ 2 := fun m => by
    have := le_of_bdd (by linarith) hx hB m
    nlinarith [norm_nonneg (x m)]
  have hs : ‖x (n + 1) + x (n - 1)‖ < ‖a‖ :=
    (Padic.nonarchimedean _ _).trans_lt (by rw [ha]; exact (max_le (h2 _) (h2 _)).trans_lt (by norm_num))
  have e : x n ^ 2 = a + -(x (n + 1) + x (n - 1)) := by rw [hx]; ring
  have h : ‖x n‖ ^ 2 = 4 := by
    rw [← norm_pow, e, Padic.add_eq_max_of_ne (by rw [norm_neg]; exact hs.ne'), norm_neg, max_eq_left hs.le, ha]
  nlinarith [norm_nonneg (x n)]

theorem coe_two' : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast

theorem n2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)

/-- `Statement:` size `2` means half an odd 2-adic integer. -/
theorem half_odd {y : ℚ_[2]} : ‖y‖ = 2 ↔ ∃ j : ℤ_[2], 2 * y = 1 + 2 * (j : ℚ_[2]) := by
  constructor
  · intro h
    have h1 : ‖2 * y‖ = 1 := by rw [norm_mul, n2, h]; norm_num
    rcases even_or (⟨2 * y, h1.le⟩ : ℤ_[2]) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exfalso
      have h3 : ‖(⟨2 * y, h1.le⟩ : ℤ_[2])‖ = 1 := h1
      have h4 : ‖2 * j‖ = 1 := (congrArg norm hj).symm.trans h3
      rw [norm_mul, norm_two'] at h4
      linarith [PadicInt.norm_le_one j]
    · refine ⟨j - 1, ?_⟩
      have h3 : 2 * y + 1 = ((2 : ℤ_[2]) : ℚ_[2]) * (j : ℚ_[2]) := congrArg (Subtype.val) hj
      rw [coe_two'] at h3
      push_cast
      linear_combination h3
  · rintro ⟨j, hj⟩
    have h1 : ‖2 * y‖ = 1 := by
      have hlt : ‖2 * (j : ℚ_[2])‖ < 1 := by
        rw [norm_mul, n2]
        have : ‖(j : ℚ_[2])‖ ≤ 1 := j.2
        linarith
      rw [hj, Padic.add_eq_max_of_ne (by rw [norm_one]; exact hlt.ne'), norm_one, max_eq_left hlt.le]
    rw [norm_mul, n2] at h1
    linarith

/-- `Statement:` if a property `P` implies size at most `M` and passes from `u`, `v` to `a - v - u²`, a point with both
coordinates in `P` has a bounded full orbit. -/
theorem mem_J_of_step {P : ℚ_[2] → Prop} {M : ℝ} (hM : ∀ u, P u → ‖u‖ ≤ M)
    (step : ∀ u v, P u → P v → P (a - v - u ^ 2)) {p : ℚ_[2] × ℚ_[2]} (h1 : P p.1) (h2 : P p.2) : p ∈ J a := by
  have fwd : ∀ q : ℚ_[2] × ℚ_[2], (P q.1 ∧ P q.2) → (P (F a q).1 ∧ P (F a q).2) :=
    fun q hq => ⟨step q.1 q.2 hq.1 hq.2, hq.1⟩
  have bwd : ∀ q : ℚ_[2] × ℚ_[2], (P q.1 ∧ P q.2) → (P ((F a)⁻¹ q).1 ∧ P ((F a)⁻¹ q).2) := by
    intro q hq
    refine ⟨hq.2, ?_⟩
    have := step q.2 q.1 hq.2 hq.1
    convert this using 1
    simp [F, Equiv.Perm.inv_def]
  have all : ∀ n : ℤ, P ((F a ^ n) p).1 ∧ P ((F a ^ n) p).2 := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨h1, h2⟩
    | succ n ih => rw [F_succ]; exact fwd _ ih
    | pred n ih =>
      rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact bwd _ ih
  exact ⟨M, fun n => max_le (hM _ (all n).1) (hM _ (all n).2)⟩

/-- `Statement:` if `4a` is a unit `u` modulo `4`, then `a` has size `4`. -/
theorem size_four {u : ℚ_[2]} (hu : ‖u‖ = 1) (k : ℤ_[2]) (hk : 4 * a = u + 4 * (k : ℚ_[2])) : ‖a‖ = 4 := by
  have h4 : ‖(4 : ℚ_[2])‖ = 1 / 4 := by
    rw [show (4 : ℚ_[2]) = 2 * 2 by norm_num, norm_mul, n2]; norm_num
  have hk1 : ‖(k : ℚ_[2])‖ ≤ 1 := k.2
  have hs : ‖4 * (k : ℚ_[2])‖ < 1 := by rw [norm_mul, h4]; linarith
  have h := congrArg norm hk
  rw [Padic.add_eq_max_of_ne (by rw [hu]; exact hs.ne'), hu, max_eq_left hs.le, norm_mul, h4] at h
  linarith

/-- `Statement:` for `4a` equal to `1` modulo `4`, the bounded set is the pairs with both coordinates of size `2`. -/
theorem J_four (k : ℤ_[2]) (hk : 4 * a = 1 + 4 * (k : ℚ_[2])) :
    J a = {p | ‖p.1‖ = 2 ∧ ‖p.2‖ = 2} := by
  have ha := size_four norm_one k hk
  ext p
  constructor
  · rintro ⟨B, hB⟩
    have hb : ∀ n, ‖orb a p n‖ ≤ B := fun n => (norm_fst_le _).trans (hB n)
    have h := norm_eq4 ha (orb_rec a p) hb
    refine ⟨by simpa [orb] using h 0, ?_⟩
    have := orb_snd a p 0
    rw [zpow_zero, Equiv.Perm.one_apply] at this
    rw [this]; exact h _
  · intro hp
    have step : ∀ u v : ℚ_[2], ‖u‖ = 2 → ‖v‖ = 2 → ‖a - v - u ^ 2‖ = 2 := by
      intro u v hu hv
      obtain ⟨j, hj⟩ := half_odd.1 hu
      obtain ⟨i, hi⟩ := half_odd.1 hv
      refine half_odd.2 ⟨k - j - j ^ 2 - 1 - i, ?_⟩
      push_cast
      have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
      apply mul_left_cancel₀ h2
      linear_combination hk - 2 * hi - (2 * u + 1 + 2 * (j : ℚ_[2])) * hj
    exact mem_J_of_step (P := fun u => ‖u‖ = 2) (fun _ h => h.le) step hp.1 hp.2

/-- `Statement:` for `4a` equal to `3` modulo `4`, no full orbit is bounded. -/
theorem J_four_empty (k : ℤ_[2]) (hk : 4 * a = 3 + 4 * (k : ℚ_[2])) : J a = ∅ := by
  have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
    rw [show (3 : ℚ_[2]) = 1 + 2 by norm_num,
      Padic.add_eq_max_of_ne (by rw [n2, norm_one]; norm_num), n2, norm_one]; norm_num
  have ha := size_four h3 k hk
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨B, hB⟩
  have hb : ∀ n, ‖orb a p n‖ ≤ B := fun n => (norm_fst_le _).trans (hB n)
  have h := norm_eq4 ha (orb_rec a p) hb
  obtain ⟨j, hj⟩ := half_odd.1 (h 0)
  obtain ⟨i, hi⟩ := half_odd.1 (h (0 - 1))
  obtain ⟨l, hl⟩ := half_odd.1 (h (0 + 1))
  have r := orb_rec a p 0
  have e : (2 : ℚ_[2]) * ((1 + l + i - k + j + j ^ 2 : ℤ_[2]) : ℚ_[2]) = 1 := by
    push_cast
    have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    linear_combination 4 * r + hk - 2 * hl - 2 * hi - (2 * orb a p 0 + 1 + 2 * (j : ℚ_[2])) * hj
  have := congrArg norm e
  rw [norm_mul, n2, norm_one] at this
  have h1 : ‖((1 + l + i - k + j + j ^ 2 : ℤ_[2]) : ℚ_[2])‖ ≤ 1 := (1 + l + i - k + j + j ^ 2 : ℤ_[2]).2
  linarith

/-- `Statement:` for `‖a‖ = 4`, one of the two cases always holds. -/
theorem four_cases (ha : ‖a‖ = 4) :
    (∃ k : ℤ_[2], 4 * a = 1 + 4 * (k : ℚ_[2])) ∨ ∃ k : ℤ_[2], 4 * a = 3 + 4 * (k : ℚ_[2]) := by
  have h : ‖2 * a‖ = 2 := by rw [norm_mul, n2, ha]; norm_num
  obtain ⟨m, hm⟩ := half_odd.1 h
  rcases even_or m with ⟨j, rfl⟩ | ⟨j, hj⟩
  · left; refine ⟨j, ?_⟩; push_cast at hm; rw [coe_two'] at hm; linear_combination hm
  · right; refine ⟨j - 1, ?_⟩
    have := congrArg (Subtype.val) hj
    push_cast at this ⊢
    rw [coe_two'] at this
    linear_combination hm + 2 * this

/-- `Statement:` for `‖a‖ = 2` no full orbit is bounded. -/
theorem J_two_empty (ha : ‖a‖ = 2) : J a = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨B, hB⟩
  have h := le_one_of_bdd (by rw [ha]; norm_num) (orb_rec a p) fun n => (norm_fst_le _).trans (hB n)
  have e : a = (orb a p (0 + 1) + orb a p (0 - 1)) + orb a p 0 ^ 2 := by rw [orb_rec]; ring
  have h1 : ‖(orb a p (0 + 1) + orb a p (0 - 1)) + orb a p 0 ^ 2‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le (h _) (h _)))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h _)))
  rw [← e, ha] at h1
  norm_num at h1

/-- `Statement:` for `‖a‖ ≤ 1` the bounded set is the pairs of 2-adic integers. -/
theorem J_small (ha : ‖a‖ ≤ 1) : J a = {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1} := by
  ext p
  constructor
  · rintro ⟨B, hB⟩
    have h := le_one_of_bdd (by linarith) (orb_rec a p) fun n => (norm_fst_le _).trans (hB n)
    refine ⟨by simpa [orb] using h 0, ?_⟩
    have := orb_snd a p 0
    rw [zpow_zero, Equiv.Perm.one_apply] at this
    rw [this]; exact h _
  · intro hp
    refine mem_J_of_step (P := fun u => ‖u‖ ≤ 1) (fun _ h => h) (fun u v hu hv => ?_) hp.1 hp.2
    have e : a - v - u ^ 2 = (a + -v) + -(u ^ 2) := by ring
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le ha ?_)) ?_)
    · rwa [norm_neg]
    · rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu

/-- `Statement:` `nonempty_iff` fails at `5/4`, which has size `4`: it is not a square, and has bounded full orbits. -/
theorem five_quarters : (J (5 / 4 : ℚ_[2])).Nonempty ∧ ¬ IsSquare (5 / 4 : ℚ_[2]) := by
  have h4 : ‖(4 : ℚ_[2])‖ = 1 / 4 := by
    rw [show (4 : ℚ_[2]) = 2 * 2 by norm_num, norm_mul, n2]; norm_num
  have hh : ‖(2⁻¹ : ℚ_[2])‖ = 2 := by rw [norm_inv, n2, inv_inv]
  have h5 : ‖(5 : ℚ_[2])‖ = 1 := by
    rw [show (5 : ℚ_[2]) = 1 + 4 by norm_num,
      Padic.add_eq_max_of_ne (by rw [h4, norm_one]; norm_num), h4, norm_one]; norm_num
  have ha : ‖(5 / 4 : ℚ_[2])‖ = 4 := by rw [norm_div, h4, h5]; norm_num
  refine ⟨⟨(2⁻¹, 2⁻¹), ?_⟩, ?_⟩
  · rw [J_four 1 (by push_cast; norm_num)]; exact ⟨hh, hh⟩
  · rintro ⟨r, hr⟩
    have hr2 : ‖r‖ = 2 := by
      have := congrArg norm hr
      rw [ha, norm_mul] at this
      nlinarith [norm_nonneg r]
    obtain ⟨j, hj⟩ := half_odd.1 hr2
    have hz : j * j + j = 1 := by
      apply PadicInt.ext
      push_cast
      have : (4 : ℚ_[2]) * ((j : ℚ_[2]) * j + j) = 4 * 1 := by
        linear_combination (-4 : ℚ_[2]) * hr - (2 * r + 1 + 2 * (j : ℚ_[2])) * hj
      exact mul_left_cancel₀ (by norm_num) this
    have := congrArg (PadicInt.toZMod (p := 2)) hz
    rw [map_add, map_mul, map_one] at this
    revert this; generalize PadicInt.toZMod (p := 2) j = t; revert t; decide

/-- The map on the bounded set. -/
noncomputable def S (a : ℚ_[2]) (p : J a) : J a := ⟨F a p, F_mem p.2⟩

theorem J_norm (ha : ‖a‖ = 4) (p : J a) : ‖p.1.1‖ = 2 ∧ ‖p.1.2‖ = 2 := by
  obtain ⟨B, hB⟩ := p.2
  have h := norm_eq4 ha (orb_rec a p.1) fun n => (norm_fst_le _).trans (hB n)
  refine ⟨by simpa [orb] using h 0, ?_⟩
  have := orb_snd a p.1 0
  rw [zpow_zero, Equiv.Perm.one_apply] at this
  rw [this]; exact h _

theorem sq_sub_le {u v : ℚ_[2]} (hu : ‖u‖ = 2) (hv : ‖v‖ = 2) : ‖u ^ 2 - v ^ 2‖ ≤ ‖u - v‖ := by
  have h := add_half (hu.trans hv.symm)
  rw [hu] at h
  rw [sq_sub_sq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- `Statement:` for `‖a‖ ≤ 4` the map keeps every distance between bounded points. -/
theorem S_isometry (ha : ‖a‖ ≤ 4) : Isometry (S a) := by
  refine Isometry.of_dist_eq fun p q => ?_
  have hs : ‖p.1.1 ^ 2 - q.1.1 ^ 2‖ ≤ ‖p.1.1 - q.1.1‖ := by
    rcases ha.lt_or_eq with ha | ha
    · have h1 : ∀ r : J a, ‖r.1.1‖ ≤ 1 := fun r => by
        obtain ⟨B, hB⟩ := r.2
        exact le_one_of_bdd ha (orb_rec a r.1) (fun n => (norm_fst_le _).trans (hB n)) 0
      rw [sq_sub_sq, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((Padic.nonarchimedean _ _).trans (max_le (h1 p) (h1 q)))
    · exact sq_sub_le (J_norm ha p).1 (J_norm ha q).1
  have tri : ∀ s t : ℚ_[2], ‖-s - t‖ ≤ max ‖s‖ ‖t‖ := fun s t => by
    rw [sub_eq_add_neg]; simpa only [norm_neg] using Padic.nonarchimedean (-s) (-t)
  rw [Subtype.dist_eq, Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [dist_eq_norm]
  show max ‖(a - p.1.2 - p.1.1 ^ 2) - (a - q.1.2 - q.1.1 ^ 2)‖ ‖p.1.1 - q.1.1‖ = max ‖p.1.1 - q.1.1‖ ‖p.1.2 - q.1.2‖
  have h1 := tri (p.1.2 - q.1.2) (p.1.1 ^ 2 - q.1.1 ^ 2)
  have h2 := tri ((a - p.1.2 - p.1.1 ^ 2) - (a - q.1.2 - q.1.1 ^ 2)) (p.1.1 ^ 2 - q.1.1 ^ 2)
  rw [show -(p.1.2 - q.1.2) - (p.1.1 ^ 2 - q.1.1 ^ 2) = (a - p.1.2 - p.1.1 ^ 2) - (a - q.1.2 - q.1.1 ^ 2) by ring] at h1
  rw [show -((a - p.1.2 - p.1.1 ^ 2) - (a - q.1.2 - q.1.1 ^ 2)) - (p.1.1 ^ 2 - q.1.1 ^ 2) = p.1.2 - q.1.2 by ring] at h2
  apply le_antisymm
  · exact max_le (h1.trans (max_le (le_max_right _ _) (hs.trans (le_max_left _ _)))) (le_max_left _ _)
  · exact max_le (le_max_right _ _) (h2.trans (max_le (le_max_left _ _) (hs.trans (le_max_right _ _))))

open Filter Topology in
/-- `Statement:` for a map that increases no distance, a backward orbit that converges to a fixed point has every term at
distance `0` from that point. -/
theorem backward_orbit {X : Type*} [PseudoMetricSpace X] {T : X → X} (hT : LipschitzWith 1 T) {q : X} (hq : T q = q)
    {x : ℕ → X} (hx : ∀ k, T (x (k + 1)) = x k) (lim : Tendsto x atTop (𝓝 q)) (k : ℕ) : dist (x k) q = 0 := by
  have hm : Monotone fun k => dist (x k) q := monotone_nat_of_le_succ fun k => by
    have h := hT.dist_le_mul (x (k + 1)) q
    rw [hx, hq] at h; simpa using h
  have h0 : Tendsto (fun k => dist (x k) q) atTop (𝓝 0) := by simpa using lim.dist (tendsto_const_nhds (x := q))
  exact le_antisymm (hm.ge_of_tendsto h0 k) dist_nonneg

open Filter Topology in
/-- `Statement:` let `q` be a point such that every neighbourhood `U` of `q` contains all forward iterates of every point
near enough to `q`. If points `x k` tend to `q` and `k` steps carry `x k` to one point `c`, the same for all `k`, then `c`
lies in every neighbourhood of `q`. -/
theorem stable_specializes {X : Type*} [TopologicalSpace X] {T : X → X} {q c : X}
    (hs : ∀ U ∈ 𝓝 q, ∀ᶠ p in 𝓝 q, ∀ n : ℕ, T^[n] p ∈ U) {x : ℕ → X} (hx : ∀ k, T^[k] (x k) = c)
    (lim : Tendsto x atTop (𝓝 q)) : c ⤳ q :=
  specializes_iff_pure.2 fun U hU => by
    obtain ⟨k, hk⟩ := (lim.eventually (hs U hU)).exists
    simpa [hx k] using hk k

open Topology in
/-- `Statement:` for a map that increases no distance, every fixed point is Lyapunov stable. -/
theorem stable_of_nonexpanding {X : Type*} [PseudoMetricSpace X] {T : X → X} (hT : LipschitzWith 1 T) {q : X}
    (hq : T q = q) : ∀ U ∈ 𝓝 q, ∀ᶠ p in 𝓝 q, ∀ n : ℕ, T^[n] p ∈ U := fun U hU => by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [Metric.ball_mem_nhds q hε] with p hp n
  have := (hT.iterate n).dist_le_mul p q
  rw [Function.iterate_fixed hq] at this
  exact h ((by simpa using this : dist (T^[n] p) q ≤ dist p q).trans_lt hp)

open Filter Topology in
/-- `Statement:` on an R0 space, a map with a Lyapunov-stable fixed point is not carried by a homeomorphism to the one-sided
shift, for any T0 alphabet with two or more symbols. -/
theorem stable_not_one_sided {X A : Type*} [TopologicalSpace X] [R0Space X] [TopologicalSpace A] [T0Space A] [Nontrivial A]
    {T : X → X} {q : X} (hq : T q = q) (hs : ∀ U ∈ 𝓝 q, ∀ᶠ p in 𝓝 q, ∀ n : ℕ, T^[n] p ∈ U) :
    ¬ ∃ e : X ≃ₜ (ℕ → A), ∀ (p : X) (n : ℕ), e (T p) n = e p (n + 1) := by
  classical
  rintro ⟨e, he⟩
  have it : ∀ (k : ℕ) p n, e (T^[k] p) n = e p (n + k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro p n; rw [Function.iterate_succ_apply', he, ih]; exact congrArg _ (by ring)
  have cst : ∀ n, e q n = e q 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← he, hq, ih]
  obtain ⟨v, hv⟩ := exists_ne (e q 0)
  let r : ℕ → ℕ → A := fun j n => if n = j then v else e q 0
  have lim : Tendsto r atTop (𝓝 (e q)) := by
    rw [tendsto_pi_nhds]; intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with k hk
    simp [r, hk.ne, cst n]
  have lim' := (e.symm.continuous.tendsto _).comp lim
  rw [e.symm_apply_apply] at lim'
  have h := stable_specializes hs (x := fun k => e.symm (r k)) (c := e.symm (r 0))
    (fun k => e.injective (by funext n; simp [it, r])) lim'
  exact hv (by simpa [r] using congrFun (h.inseparable.map e.continuous).eq 0)

open Filter Topology in
/-- `Statement:` on an R0 space, a map with a Lyapunov-stable fixed point is not carried by a homeomorphism to the two-sided
shift, for any T0 alphabet with two or more symbols. -/
theorem stable_not_shift {X A : Type*} [TopologicalSpace X] [R0Space X] [TopologicalSpace A] [T0Space A] [Nontrivial A]
    {T : X → X} {q : X} (hq : T q = q) (hs : ∀ U ∈ 𝓝 q, ∀ᶠ p in 𝓝 q, ∀ n : ℕ, T^[n] p ∈ U) :
    ¬ ∃ e : X ≃ₜ (ℤ → A), ∀ (p : X) (n : ℤ), e (T p) n = e p (n + 1) := by
  classical
  rintro ⟨e, he⟩
  have it : ∀ (k : ℕ) p n, e (T^[k] p) n = e p (n + k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro p n; rw [Function.iterate_succ_apply', he, ih]; exact congrArg _ (by push_cast; ring)
  have s : ∀ n, e q (n + 1) = e q n := fun n => by rw [← he, hq]
  have cst : ∀ n : ℤ, e q n = e q 0 := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [s, ih]
    | pred n ih => rw [← ih, ← s]; exact congrArg _ (by ring)
  obtain ⟨v, hv⟩ := exists_ne (e q 0)
  let r : ℕ → ℤ → A := fun j n => if n = j then v else e q 0
  have lim : Tendsto r atTop (𝓝 (e q)) := by
    rw [tendsto_pi_nhds]; intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n.toNat] with k hk
    have : n ≠ (k : ℤ) := by omega
    simp [r, this, cst n]
  have lim' := (e.symm.continuous.tendsto _).comp lim
  rw [e.symm_apply_apply] at lim'
  have h := stable_specializes hs (x := fun k => e.symm (r k)) (c := e.symm (r 0))
    (fun k => e.injective (by funext n; simp [it, r])) lim'
  exact hv (by simpa [r] using congrFun (h.inseparable.map e.continuous).eq 0)

open Topology in
/-- `Statement:` for the one-sided shift on sequences of truth values with the Sierpinski topology, a T0 alphabet, the
constant sequence `False`, a fixed point, is Lyapunov stable. So `stable_not_one_sided` fails without its R0 condition. -/
theorem stable_sierpinski : ∀ U ∈ 𝓝 (fun _ : ℕ => False), ∀ᶠ p in 𝓝 (fun _ : ℕ => False), ∀ n : ℕ,
    (fun s : ℕ → Prop => fun k => s (k + 1))^[n] p ∈ U := by
  have h : 𝓝 (fun _ : ℕ => False) = ⊤ := by rw [nhds_pi]; simp [nhds_false, Filter.pi]
  intro U hU
  rw [h, Filter.mem_top] at hU
  simp [hU]

open Topology in
/-- `Statement:` the same for the two-sided shift. So `stable_not_shift` fails without its R0 condition. -/
theorem stable_sierpinski_two_sided : ∀ U ∈ 𝓝 (fun _ : ℤ => False), ∀ᶠ p in 𝓝 (fun _ : ℤ => False), ∀ n : ℕ,
    (fun s : ℤ → Prop => fun k => s (k + 1))^[n] p ∈ U := by
  have h : 𝓝 (fun _ : ℤ => False) = ⊤ := by rw [nhds_pi]; simp [nhds_false, Filter.pi]
  intro U hU
  rw [h, Filter.mem_top] at hU
  simp [hU]

/-- `Statement:` no map of a pseudometric space that increases no distance is carried by a homeomorphism to the one-sided
shift, for any T0 alphabet with two or more symbols. -/
theorem nonexpanding_not_one_sided {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [T0Space A] [Nontrivial A]
    {T : X → X} (hT : LipschitzWith 1 T) : ¬ ∃ e : X ≃ₜ (ℕ → A), ∀ (p : X) (n : ℕ), e (T p) n = e p (n + 1) := by
  rintro ⟨e, he⟩
  obtain ⟨u⟩ : Nonempty A := inferInstance
  have hq : T (e.symm fun _ => u) = e.symm fun _ => u := e.injective (by funext n; simp [he])
  exact stable_not_one_sided hq (stable_of_nonexpanding hT hq) ⟨e, he⟩

/-- `Statement:` no map of a pseudometric space that increases no distance is carried by a homeomorphism to the two-sided
shift, for any T0 alphabet with two or more symbols. -/
theorem nonexpanding_not_shift {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [T0Space A] [Nontrivial A]
    {T : X → X} (hT : LipschitzWith 1 T) : ¬ ∃ e : X ≃ₜ (ℤ → A), ∀ (p : X) (n : ℤ), e (T p) n = e p (n + 1) := by
  rintro ⟨e, he⟩
  obtain ⟨u⟩ : Nonempty A := inferInstance
  have hq : T (e.symm fun _ => u) = e.symm fun _ => u := e.injective (by funext n; simp [he])
  exact stable_not_shift hq (stable_of_nonexpanding hT hq) ⟨e, he⟩

/-- `Statement:` no isometry of a pseudometric space is carried to the two-sided two-symbol shift by a homeomorphism. -/
theorem isometry_not_shift {X : Type*} [PseudoMetricSpace X] {T : X → X} (hT : Isometry T) :
    ¬ ∃ e : X ≃ₜ (ℤ → Bool), ∀ (p : X) (n : ℤ), e (T p) n = e p (n + 1) := nonexpanding_not_shift hT.lipschitzWith

/-- `Statement:` for `‖a‖ ≤ 4` no homeomorphism onto the two-symbol sequences carries the map to the shift. -/
theorem not_shift (ha : ‖a‖ ≤ 4) :
    ¬ ∃ e : J a ≃ₜ (ℤ → Bool), ∀ (p : J a) (n : ℤ), e ⟨F a p, F_mem p.2⟩ n = e p (n + 1) :=
  isometry_not_shift (S_isometry ha)

/-- `Statement:` for `4 < ‖a‖`, a nonempty bounded set makes `a` the square of some `c` with `4 ≤ ‖c‖`. -/
theorem square_of_nonempty (ha : 4 < ‖a‖) (h : (J a).Nonempty) : ∃ c : ℚ_[2], a = c ^ 2 ∧ 4 ≤ ‖c‖ := by
  obtain ⟨c, rfl⟩ := (nonempty_iff ha).1 h
  refine ⟨c, (sq c).symm, ?_⟩
  rw [← sq, norm_pow] at ha
  by_contra hc
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one c 1).2 (by norm_num; exact not_le.1 hc)
  norm_num at this
  nlinarith [norm_nonneg c]

/-- `Statement:` for every `a`: the map on its bounded points is conjugate to the two-sided two-symbol shift iff `a` is the
square of some `c` with `4 ≤ ‖c‖`. -/
theorem shift_iff : (∃ e : J a ≃ₜ (ℤ → Bool), ∀ (p : J a) (n : ℤ), e ⟨F a p, F_mem p.2⟩ n = e p (n + 1)) ↔
    ∃ c : ℚ_[2], a = c ^ 2 ∧ 4 ≤ ‖c‖ := by
  constructor
  · intro h
    have ha : 4 < ‖a‖ := not_le.1 fun hc => not_shift hc h
    obtain ⟨e, -⟩ := h
    exact square_of_nonempty ha ⟨_, (e.symm fun _ => true).2⟩
  · rintro ⟨c, rfl, hc⟩
    exact full_shift hc

/-- `Statement:` for every `a`: the map keeps every distance between its bounded points iff it is not conjugate there to the
two-sided two-symbol shift. Where no full orbit is bounded the left side holds with no pair to test. -/
theorem isometry_iff_not_shift : Isometry (S a) ↔
    ¬ ∃ e : J a ≃ₜ (ℤ → Bool), ∀ (p : J a) (n : ℤ), e ⟨F a p, F_mem p.2⟩ n = e p (n + 1) := by
  refine ⟨fun h => isometry_not_shift h, fun h => ?_⟩
  by_cases h4 : ‖a‖ ≤ 4
  · exact S_isometry h4
  · exact fun p => absurd (shift_iff.2 (square_of_nonempty (not_le.1 h4) ⟨_, p.2⟩)) h

/-- `Statement:` for every `a`: no full orbit is bounded; or some is, `‖a‖ ≤ 4`, and the map keeps every distance between
bounded points; or `a` is the square of some `c` with `4 ≤ ‖c‖`, the case of `full_shift`. -/
theorem three_cases (a : ℚ_[2]) : J a = ∅ ∨ ((J a).Nonempty ∧ ‖a‖ ≤ 4 ∧ Isometry (S a)) ∨
    ∃ c : ℚ_[2], a = c ^ 2 ∧ 4 ≤ ‖c‖ := by
  rcases (J a).eq_empty_or_nonempty with h | h
  · exact .inl h
  · by_cases h4 : ‖a‖ ≤ 4
    · exact .inr (.inl ⟨h, h4, S_isometry h4⟩)
    · exact .inr (.inr (square_of_nonempty (not_le.1 h4) h))

end Four


/-! ### § V. Four steps at `‖a‖ = 4` -/

section Turn
variable {c : ℚ_[2]}

theorem add_le' {u v : ℚ_[2]} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : ‖u + v‖ ≤ M :=
  (Padic.nonarchimedean u v).trans (max_le hu hv)

theorem sub_le' {u v : ℚ_[2]} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : ‖u - v‖ ≤ M := by
  rw [sub_eq_add_neg]; exact add_le' hu (by rwa [norm_neg])

/-- `Statement:` for two orbits within `1/2` at time `n`, one of them of size `2` there, three consecutive gaps add up
to at most half the middle one. -/
theorem gap_three {a : ℚ_[2]} {x w : ℤ → ℚ_[2]} (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2)
    (hw : ∀ n, w (n + 1) + w (n - 1) = a - w n ^ 2) {n : ℤ} (h2 : ‖w n‖ = 2) (hn : ‖x n - w n‖ ≤ 1 / 2) :
    ‖(x (n + 1) - w (n + 1)) + (x n - w n) + (x (n - 1) - w (n - 1))‖ ≤ ‖x n - w n‖ / 2 := by
  obtain ⟨j, hj⟩ := half_odd.1 h2
  have e : (x (n + 1) - w (n + 1)) + (x n - w n) + (x (n - 1) - w (n - 1)) =
      -((x n - w n) + 2 * (j : ℚ_[2])) * (x n - w n) := by
    linear_combination hx n - hw n - (x n - w n) * hj
  have hj1 : ‖(j : ℚ_[2])‖ ≤ 1 := j.2
  have m : ‖(x n - w n) + 2 * (j : ℚ_[2])‖ ≤ 1 / 2 :=
    add_le' hn (by rw [norm_mul, n2]; linarith)
  rw [e, norm_mul, norm_neg]
  nlinarith [norm_nonneg (x n - w n)]

/-- `Statement:` for two orbits, `w` with every term of size `2`, with `N ≤ 1/2` the size of their difference at times `0`
and `-1`: over four steps the difference moves by exactly `N`, over twelve by at most half of `N`. -/
theorem gap_turn {a : ℚ_[2]} {x w : ℤ → ℚ_[2]} (hx : ∀ n, x (n + 1) + x (n - 1) = a - x n ^ 2)
    (hw : ∀ n, w (n + 1) + w (n - 1) = a - w n ^ 2) (h2 : ∀ n, ‖w n‖ = 2) {N : ℝ} (hN : N ≤ 1 / 2)
    (hNe : N = max ‖x 0 - w 0‖ ‖x (-1) - w (-1)‖) :
    max ‖(x 4 - w 4) - (x 0 - w 0)‖ ‖(x 3 - w 3) - (x (-1) - w (-1))‖ = N ∧
      max ‖(x 12 - w 12) - (x 0 - w 0)‖ ‖(x 11 - w 11) - (x (-1) - w (-1))‖ ≤ N / 2 := by
  have h0 : ‖x 0 - w 0‖ ≤ N := hNe ▸ le_max_left _ _
  have h1 : ‖x (-1) - w (-1)‖ ≤ N := hNe ▸ le_max_right _ _
  have N0 : 0 ≤ N := (norm_nonneg _).trans h0
  set d : ℤ → ℚ_[2] := fun n => x n - w n with hd
  have key : ∀ n : ℕ, ‖d n‖ ≤ N ∧ ‖d (n - 1)‖ ≤ N ∧ ‖d (n + 1) + d n + d (n - 1)‖ ≤ N / 2 := by
    intro n
    induction n with
    | zero =>
      have := gap_three hx hw (h2 0) (h0.trans hN)
      refine ⟨by simpa using h0, by simpa using h1, ?_⟩
      simpa [hd] using this.trans (by linarith)
    | succ n ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      have hs : ‖d (n + 1)‖ ≤ N := by
        have e : d (n + 1) = (d (n + 1) + d n + d (n - 1)) - d n - d (n - 1) := by ring
        rw [e]; exact sub_le' (sub_le' (i2.trans (by linarith)) i0) i1
      have := gap_three hx hw (h2 (n + 1)) (hs.trans hN)
      push_cast
      refine ⟨hs, by simpa using i0, ?_⟩
      exact (this.trans (by change ‖d (n + 1)‖ / 2 ≤ N / 2; linarith))
  have s : ∀ n : ℕ, ‖d (n + 1) + d n + d (n - 1)‖ ≤ N / 2 := fun n => (key n).2.2
  have three : ∀ n : ℕ, ‖d (n + 2) - d (n - 1)‖ ≤ N / 2 := by
    intro n
    have a1 := s (n + 1); have a0 := s n
    push_cast at a1
    have e : d (n + 2) - d (n - 1) = (d (n + 1 + 1) + d (n + 1) + d (n + 1 - 1)) - (d (n + 1) + d n + d (n - 1)) := by
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, show (n : ℤ) + 1 - 1 = n by ring]; ring
    rw [e]; exact sub_le' a1 a0
  have dbl : ∀ z : ℚ_[2], ‖z‖ ≤ N → ‖2 * z‖ ≤ N / 2 := fun z hz => by rw [norm_mul, n2]; linarith
  have t0 := three 0; have t1 := three 1; have t2 := three 2
  have t3 := three 3; have t4 := three 4; have t6 := three 6; have t7 := three 7
  have t9 := three 9; have t10 := three 10
  have s0 := s 0
  norm_num at t0 t1 t2 t3 t4 t6 t7 t9 t10 s0
  -- `d 4 - d 0 = - d (-1) + small`, `d 3 - d (-1) = d 0 - d (-1) + small`
  have e4 : ‖(d 4 - d 0) + d (-1)‖ ≤ N / 2 := by
    have e : (d 4 - d 0) + d (-1) = (d 4 - d 1) + (d 1 + d 0 + d (-1)) - 2 * d 0 := by ring
    rw [e]; exact sub_le' (add_le' t2 s0) (dbl _ h0)
  have e3 : ‖(d 3 - d (-1)) - (d 0 - d (-1))‖ ≤ N / 2 := by
    have e : (d 3 - d (-1)) - (d 0 - d (-1)) = d 3 - d 0 := by ring
    rw [e]; exact t1
  refine ⟨le_antisymm (max_le ?_ ?_) ?_, max_le ?_ ?_⟩
  · change ‖d 4 - d 0‖ ≤ N
    have e : d 4 - d 0 = ((d 4 - d 0) + d (-1)) - d (-1) := by ring
    rw [e]; exact sub_le' (e4.trans (by linarith)) h1
  · change ‖d 3 - d (-1)‖ ≤ N
    have e : d 3 - d (-1) = ((d 3 - d (-1)) - (d 0 - d (-1))) + (d 0 - d (-1)) := by ring
    rw [e]; exact add_le' (e3.trans (by linarith)) (sub_le' h0 h1)
  · change N ≤ max ‖d 4 - d 0‖ ‖d 3 - d (-1)‖
    set A := max ‖d 4 - d 0‖ ‖d 3 - d (-1)‖ with hA
    have b1 : ‖d (-1)‖ ≤ max A (N / 2) := by
      have e : d (-1) = ((d 4 - d 0) + d (-1)) - (d 4 - d 0) := by ring
      rw [e]; exact sub_le' (e4.trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_left _ _))
    have b0 : ‖d 0‖ ≤ max A (N / 2) := by
      have e : d 0 = (d 3 - d (-1)) - ((d 3 - d (-1)) - (d 0 - d (-1))) + d (-1) := by ring
      rw [e]
      exact add_le' (sub_le' ((le_max_right _ _).trans (le_max_left _ _)) (e3.trans (le_max_right _ _))) b1
    have hh : N ≤ max A (N / 2) := by
      conv_lhs => rw [hNe]
      exact max_le b0 b1
    rcases le_max_iff.1 hh with h | h
    · exact h
    · have : N = 0 := by linarith
      rw [this]; exact (norm_nonneg _).trans (le_max_left _ _)
  · change ‖d 12 - d 0‖ ≤ N / 2
    have e : d 12 - d 0 = (d 12 - d 9) + (d 9 - d 6) + (d 6 - d 3) + (d 3 - d 0) := by ring
    rw [e]; exact add_le' (add_le' (add_le' t10 t7) t4) t1
  · change ‖d 11 - d (-1)‖ ≤ N / 2
    have e : d 11 - d (-1) = (d 11 - d 8) + (d 8 - d 5) + (d 5 - d 2) + (d 2 - d (-1)) := by ring
    rw [e]; exact add_le' (add_le' (add_le' t9 t6) t3) t0

/-- `Statement:` for `‖c‖ = 2`, a number of size 2 is within one half of `c` or of `-c`. -/
theorem near_c (hc : ‖c‖ = 2) {u : ℚ_[2]} (hu : ‖u‖ = 2) : ∃ v, (v = c ∨ v = -c) ∧ ‖u - v‖ ≤ 1 / 2 := by
  obtain ⟨i, hi⟩ := half_odd.1 hc
  obtain ⟨j, hj⟩ := half_odd.1 hu
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have small : ∀ k : ℤ_[2], ‖2 * (k : ℚ_[2])‖ ≤ 1 / 2 := fun k => by
    have : ‖(k : ℚ_[2])‖ ≤ 1 := k.2
    rw [norm_mul, n2]; linarith
  rcases even_or (j - i) with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨c, Or.inl rfl, ?_⟩
    have := congrArg (Subtype.val) hk
    push_cast at this
    rw [coe_two'] at this
    have e : u - c = 2 * (k : ℚ_[2]) := by
      apply mul_left_cancel₀ h2; linear_combination hj - hi + 2 * this
    rw [e]; exact small k
  · refine ⟨-c, Or.inr rfl, ?_⟩
    have := congrArg (Subtype.val) hk
    push_cast at this
    rw [coe_two'] at this
    have e : u - -c = 2 * ((k + i : ℤ_[2]) : ℚ_[2]) := by
      push_cast
      apply mul_left_cancel₀ h2; linear_combination hj + hi + 2 * this
    rw [e]; exact small _

/-- `Statement:` for `a = c²`, `‖c‖ = 2`: every bounded `z` has a point `w` with coordinates `c` or `-c` within `1/2` of
it, returned by four steps. Four steps move `z` by exactly its distance from `w`, twelve by at most half of it. -/
theorem full_turn (hc : ‖c‖ = 2) {z : ℚ_[2] × ℚ_[2]} (hz : z ∈ J (c ^ 2)) :
    ∃ w : ℚ_[2] × ℚ_[2], (w.1 = c ∨ w.1 = -c) ∧ (w.2 = c ∨ w.2 = -c) ∧ ‖z - w‖ ≤ 1 / 2 ∧
      (F (c ^ 2) ^ (4 : ℤ)) w = w ∧ ‖(F (c ^ 2) ^ (4 : ℤ)) z - z‖ = ‖z - w‖ ∧
      ‖(F (c ^ 2) ^ (12 : ℤ)) z - z‖ ≤ ‖z - w‖ / 2 := by
  have ha : ‖c ^ 2‖ = 4 := by rw [norm_pow, hc]; norm_num
  obtain ⟨z1, z2⟩ := J_norm ha ⟨z, hz⟩
  obtain ⟨u, hu, hu'⟩ := near_c hc z1
  obtain ⟨v, hv, hv'⟩ := near_c hc z2
  have w4 : (F (c ^ 2) ^ (4 : ℤ)) (u, v) = (u, v) := corner_fix hu hv
  have w12 : (F (c ^ 2) ^ (12 : ℤ)) (u, v) = (u, v) := by
    rw [show (12 : ℤ) = 4 + 4 + 4 by norm_num, zpow_add, zpow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, w4, w4, w4]
  have nu : ∀ t : ℚ_[2], (t = c ∨ t = -c) → ‖t‖ = 2 := by rintro t (rfl | rfl) <;> simp [hc]
  -- the corner is bounded too, so all its terms have size 2
  obtain ⟨i, hi⟩ := half_odd.1 hc
  have hwJ : (u, v) ∈ J (c ^ 2) := by
    rw [J_four (i + i ^ 2) (by push_cast; linear_combination (2 * c + 1 + 2 * (i : ℚ_[2])) * hi)]
    exact ⟨nu u hu, nu v hv⟩
  have hwn : ∀ n, ‖orb (c ^ 2) (u, v) n‖ = 2 := by
    obtain ⟨B, hB⟩ := hwJ
    exact norm_eq4 ha (orb_rec _ _) fun n => (norm_fst_le _).trans (hB n)
  have o0 : ∀ q, orb (c ^ 2) q 0 = q.1 := fun q => rfl
  have o1 : ∀ q, orb (c ^ 2) q (-1) = q.2 := fun q => by
    have := orb_snd (c ^ 2) q 0
    rw [zpow_zero, Equiv.Perm.one_apply, zero_sub] at this; exact this.symm
  have hN : ‖z - (u, v)‖ ≤ 1 / 2 := max_le hu' hv'
  have T := gap_turn (orb_rec (c ^ 2) z) (orb_rec (c ^ 2) (u, v)) hwn (N := ‖z - (u, v)‖) hN
    (by rw [o0, o0, o1, o1]; rfl)
  have back : ∀ n : ℤ, (F (c ^ 2) ^ n) (u, v) = (u, v) →
      ‖(F (c ^ 2) ^ n) z - z‖ = max ‖(orb (c ^ 2) z n - orb (c ^ 2) (u, v) n) - (orb (c ^ 2) z 0 - orb (c ^ 2) (u, v) 0)‖
        ‖(orb (c ^ 2) z (n - 1) - orb (c ^ 2) (u, v) (n - 1)) - (orb (c ^ 2) z (-1) - orb (c ^ 2) (u, v) (-1))‖ := by
    intro n hn
    have a1 : orb (c ^ 2) (u, v) n = u := by unfold orb; rw [hn]
    have a2 : orb (c ^ 2) (u, v) (n - 1) = v := by rw [← orb_snd, hn]
    rw [a1, a2, o0, o0, o1, o1, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, orb_snd]
    simp only [sub_sub_sub_cancel_right]
    rfl
  refine ⟨(u, v), hu, hv, hN, w4, ?_, ?_⟩
  · rw [back 4 w4]; exact T.1
  · rw [back 12 w12]; exact T.2

/-- `Statement:` for `a = c²`, `‖c‖ = 2`: four steps return a point of the plane exactly iff both its coordinates are `c` or
`-c`. -/
theorem closed_turn_iff (hc : ‖c‖ = 2) {z : ℚ_[2] × ℚ_[2]} :
    (F (c ^ 2) ^ (4 : ℤ)) z = z ↔ (z.1 = c ∨ z.1 = -c) ∧ (z.2 = c ∨ z.2 = -c) := by
  refine ⟨fun h => ?_, fun h => corner_fix h.1 h.2⟩
  obtain ⟨w, h1, h2, -, -, h4, -⟩ := full_turn hc (mem_J_of_return four_ne_zero h)
  rw [h, sub_self, norm_zero] at h4
  have : z = w := sub_eq_zero.1 (norm_eq_zero.1 h4.symm)
  exact this ▸ ⟨h1, h2⟩

end Turn

/-! ### § VI. The four corners -/

section Corners
open ZeroParadox.Pole

/-- A pair of symbols as a corner: `f zero` is the symbol before, `f infty` the symbol now. One step of the square case. -/
def quarter (f : Pole → Pole) : Pole → Pole
  | zero => f infty
  | infty => swap (f zero)

/-- `Statement:` `quarter` carries `cornerZero` to `cornerId`, to `cornerInfty`, to `swap`, and back. -/
theorem quarter_cycle : quarter cornerZero = cornerId ∧ quarter cornerId = cornerInfty ∧
    quarter cornerInfty = swap ∧ quarter swap = cornerZero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext x <;> cases x <;> rfl

/-- The two places exchanged: the symbol before and the symbol now. -/
def trade (f : Pole → Pole) : Pole → Pole
  | zero => f infty
  | infty => f zero

/-- `Statement:` `trade` fixes the two collapses and exchanges `cornerId` and `swap`. -/
theorem trade_cycle : trade cornerZero = cornerZero ∧ trade cornerInfty = cornerInfty ∧
    trade cornerId = swap ∧ trade swap = cornerId := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext x <;> cases x <;> rfl

/-- `Statement:` `trade * quarter * trade` is the inverse of `quarter`; compare `flip_reverses` in
`ZeroParadox/Multihomed/TwoSolenoids.lean`. -/
theorem trade_quarter_trade (f : Pole → Pole) : quarter (trade (quarter (trade f))) = f := by
  funext x; cases x <;> cases h : f zero <;> cases h' : f infty <;> simp [quarter, trade, swap, h, h']


/-- The number a symbol stands for. `Reading:` which pole is `c` and which is `-c` is a choice of labels. -/
noncomputable def val (c : ℚ_[2]) : Pole → ℚ_[2]
  | zero => c
  | infty => -c

/-- The point with symbols `f`: the first coordinate is the term now, the second the term before. -/
noncomputable def cornerPt (c : ℚ_[2]) (f : Pole → Pole) : ℚ_[2] × ℚ_[2] := (val c (f infty), val c (f zero))

/-- `Statement:` for `a = c²`, one step on the points with coordinates `c` or `-c` is `quarter` of their labels. `Reading:` INVARIANT, in
the labels chosen: the turn runs zero pole, both poles kept, infinity pole, the inversion, and back. -/
theorem F_cornerPt (c : ℚ_[2]) (f : Pole → Pole) : F (c ^ 2) (cornerPt c f) = cornerPt c (quarter f) := by
  show (c ^ 2 - val c (f zero) - val c (f infty) ^ 2, val c (f infty)) = (val c (swap (f zero)), val c (f infty))
  cases f zero <;> cases f infty <;> simp [val, swap]

/-- `Statement:` for every `a`, exchanging the two coordinates, the term now and the term before, turns the map into its
inverse. -/
theorem flip_F (a : ℚ_[2]) : Equiv.prodComm ℚ_[2] ℚ_[2] * F a * Equiv.prodComm ℚ_[2] ℚ_[2] = (F a)⁻¹ := by
  ext p <;> rfl

/-- `Statement:` exchanging the two names, `c` and `-c`, commutes with `quarter`. -/
theorem quarter_names (f : Pole → Pole) : quarter (swap ∘ f) = swap ∘ quarter f := by
  funext x; cases x <;> rfl

/-- `Statement:` in `ZMod 8`: from `2 (r + p) = 1 - q²`, `2r = -2p`. `Reading:` with `q = 2x` at one time, `p` and `r` before
and after it, and `4a = 1` modulo `8`, the next odd term is minus the one before, modulo `4`; the link to `orb` is not proved. -/
theorem turn_square : ∀ p q r : ZMod 8, 2 * (r + p) = 1 - q * q → 2 * r = 2 * (-p) := by
  decide

/-- `Statement:` in `ZMod 8`: from `2 (r + p) = 5 - q²`, with `p` and `q` odd, `2r = 2p`. `Reading:` for `4a = 5` modulo `8`
the next odd term equals the one before, modulo `4`; the link to `orb` is not proved. -/
theorem swap_nonsquare : ∀ p q r : ZMod 8, 2 * (r + p) = 5 - q * q → 4 * q = 4 → 4 * p = 4 → 2 * r = 2 * p := by
  decide

end Corners

/-! ### § VII. Two earlier horseshoes in these coordinates -/

/-- `Statement:` over a field where `2 ≠ 0`, for `β ≠ 0`, the affine change `x = 1/2 - u/β`, `y = 1/2 - v/β` carries
`(x, y) ↦ (α y + β (x² - x), x)` to `(u, v) ↦ (A + α v - u², u)` with `A = β²/4 + β (1 - α)/2`. -/
theorem horseshoe_coords {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (α β u v : K) (hβ : β ≠ 0) :
    α * (1 / 2 - v / β) + β * ((1 / 2 - u / β) ^ 2 - (1 / 2 - u / β)) =
      1 / 2 - (β ^ 2 / 4 + β * (1 - α) / 2 + α * v - u ^ 2) / β := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  field_simp; ring

/-- `Statement:` over `ℚ_[2]`, for `‖β‖ = 2` and `‖α‖ ≤ 2` that constant `A` has size `16`. -/
theorem horseshoe_size {α β : ℚ_[2]} (hα : ‖α‖ ≤ 2) (hβ : ‖β‖ = 2) : ‖β ^ 2 / 4 + β * (1 - α) / 2‖ = 16 := by
  have h4 : ‖(4 : ℚ_[2])‖ = 1 / 4 := by
    rw [show (4 : ℚ_[2]) = 2 * 2 by norm_num, norm_mul, n2]; norm_num
  have h1 : ‖β ^ 2 / 4‖ = 16 := by rw [norm_div, norm_pow, hβ, h4]; norm_num
  have h3 : ‖1 - α‖ ≤ 2 := sub_le' (by simp) hα
  have h5 : ‖β * (1 - α) / 2‖ ≤ 8 := by
    rw [norm_div, norm_mul, hβ, n2, div_inv_eq_mul]; linarith
  rw [Padic.add_eq_max_of_ne (by rw [h1]; linarith), h1, max_eq_left (by linarith)]

/-! ### § VIII. Cycles of length twelve, three and four -/

section Cycles

section Alg
variable {A B : Type*} [CommRing A] [CommRing B]

/-! With `a = t² + e` and `u = 2t`, the orbit of `(t, t)` under `F a` has, at times one to six, first coordinates `e - t`,
`-t + e s2`, `t + e s3`, `t + e s4`, `-t + e s5`, `-t + e s6` (computed inside `cycle_twelve`). `d2` to `d6` are the
derivatives of `s2` to `s6`, with `e'` and `u'` for those of `e` and `u`; `deriv_s` states this for `d5` and `d6`. -/
def s2 (e u : A) : A := u + 1 - e
def s3 (e u : A) : A := u * s2 e u - e * s2 e u ^ 2
def s4 (e u : A) : A := 1 - s2 e u - u * s3 e u - e * s3 e u ^ 2
def s5 (e u : A) : A := 1 - s3 e u - u * s4 e u - e * s4 e u ^ 2
def s6 (e u : A) : A := 1 - s4 e u + u * s5 e u - e * s5 e u ^ 2
def d2 (_e _u e' u' : A) : A := u' - e'
def d3 (e u e' u' : A) : A := u' * s2 e u + u * d2 e u e' u' - (e' * s2 e u ^ 2 + e * (2 * s2 e u * d2 e u e' u'))
def d4 (e u e' u' : A) : A := - d2 e u e' u' - (u' * s3 e u + u * d3 e u e' u') - (e' * s3 e u ^ 2 + e * (2 * s3 e u * d3 e u e' u'))
def d5 (e u e' u' : A) : A := - d3 e u e' u' - (u' * s4 e u + u * d4 e u e' u') - (e' * s4 e u ^ 2 + e * (2 * s4 e u * d4 e u e' u'))
def d6 (e u e' u' : A) : A := - d4 e u e' u' + (u' * s5 e u + u * d5 e u e' u') - (e' * s5 e u ^ 2 + e * (2 * s5 e u * d5 e u e' u'))

theorem map_s (f : A →+* B) (e u : A) : f (s2 e u) = s2 (f e) (f u) ∧ f (s3 e u) = s3 (f e) (f u) ∧
    f (s4 e u) = s4 (f e) (f u) ∧ f (s5 e u) = s5 (f e) (f u) ∧ f (s6 e u) = s6 (f e) (f u) := by
  have m2 : f (s2 e u) = s2 (f e) (f u) := by simp [s2]
  have m3 : f (s3 e u) = s3 (f e) (f u) := by simp [s3, m2]
  have m4 : f (s4 e u) = s4 (f e) (f u) := by simp [s4, m2, m3]
  have m5 : f (s5 e u) = s5 (f e) (f u) := by simp [s5, m3, m4]
  exact ⟨m2, m3, m4, m5, by simp [s6, m4, m5]⟩

theorem map_d (f : A →+* B) (e u e' u' : A) : f (d5 e u e' u') = d5 (f e) (f u) (f e') (f u') ∧
    f (d6 e u e' u') = d6 (f e) (f u) (f e') (f u') := by
  obtain ⟨m2, m3, m4, m5, -⟩ := map_s f e u
  have q2 : f (d2 e u e' u') = d2 (f e) (f u) (f e') (f u') := by simp [d2]
  have q3 : f (d3 e u e' u') = d3 (f e) (f u) (f e') (f u') := by simp [map_ofNat, d3, q2, m2]
  have q4 : f (d4 e u e' u') = d4 (f e) (f u) (f e') (f u') := by simp [map_ofNat, d4, q2, q3, m3]
  have q5 : f (d5 e u e' u') = d5 (f e) (f u) (f e') (f u') := by simp [map_ofNat, d5, q3, q4, m4]
  exact ⟨q5, by simp [map_ofNat, d6, q4, q5, m5]⟩

theorem deriv_s (E U : A[X]) : derivative (s5 E U) = d5 E U (derivative E) (derivative U) ∧
    derivative (s6 E U) = d6 E U (derivative E) (derivative U) := by
  have c2 : (C 2 : A[X]) = 2 := map_ofNat C 2
  have D2 : derivative (s2 E U) = d2 E U (derivative E) (derivative U) := by simp [s2, d2]
  have D3 : derivative (s3 E U) = d3 E U (derivative E) (derivative U) := by
    rw [s3, derivative_sub, derivative_mul, derivative_mul, derivative_pow, D2, d3]; simp [c2]
  have D4 : derivative (s4 E U) = d4 E U (derivative E) (derivative U) := by
    rw [s4, derivative_sub, derivative_sub, derivative_sub, derivative_mul, derivative_mul, derivative_pow, D3, D2, d4]
    simp [c2]
  have D5 : derivative (s5 E U) = d5 E U (derivative E) (derivative U) := by
    rw [s5, derivative_sub, derivative_sub, derivative_sub, derivative_mul, derivative_mul, derivative_pow, D4, D3, d5]
    simp [c2]
  refine ⟨D5, ?_⟩
  rw [s6, derivative_sub, derivative_add, derivative_sub, derivative_mul, derivative_mul, derivative_pow, D5, D4, d6]
  simp [c2]

end Alg

/-! In `ZMod 8`, with `e = m² + m - j² - j` and `u = 2j + 1`: for every `m` some `j` has `s5 = s6` and `2 (d5 - d6) = 4`, at
`e' = -2j - 1` and `u' = 2`, the derivatives in `j` (`root_mod8`); `s5 = s6` forces `e ≠ 0` (`four_mod8`); no multiple of `e` is `u` (`six_mod8`). -/

theorem root_mod8 : ∀ m : ZMod 8, ∃ j : ZMod 8, s5 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) = s6 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) ∧
    2 * (d5 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) (-(2 * j) - 1) 2 - d6 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) (-(2 * j) - 1) 2) = 4 := by
  decide

theorem four_mod8 : ∀ m j : ZMod 8, m ^ 2 + m - j ^ 2 - j = 0 → s5 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) ≠ s6 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) := by
  decide

theorem six_mod8 : ∀ m j s : ZMod 8, (m ^ 2 + m - j ^ 2 - j) * s ≠ 2 * j + 1 := by decide

/-- `Statement:` some ring homomorphism from the 2-adic integers onto `ZMod 8` has as kernel the elements of size at most
`1/8`. -/
theorem hom8 : ∃ r : ℤ_[2] →+* ZMod 8, Function.Surjective r ∧ ∀ x, r x = 0 ↔ ‖x‖ ≤ 1 / 8 :=
  ⟨PadicInt.toZModPow 3, ZMod.ringHom_surjective _, fun x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; norm_num⟩

attribute [local irreducible] s2 s3 s4 s5 s6 d2 d3 d4 d5 d6

/-- `Statement:` for every 2-adic integer `m`, some 2-adic integer `j` gives `s5 = s6` at `e = m² + m - j² - j`, `u = 2j + 1`.
`Reading:` with `a = (m + 1/2)²` and `t = j + 1/2`, terms five and six of the orbit of `(t, t)` are equal. -/
theorem twelve_root (m : ℤ_[2]) : ∃ j : ℤ_[2], s5 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) = s6 (m ^ 2 + m - j ^ 2 - j) (2 * j + 1) := by
  obtain ⟨r, rs, r0⟩ := hom8
  obtain ⟨j, h1, h2⟩ := root_mod8 (r m)
  obtain ⟨i, rfl⟩ : ∃ i, r i = j := rs j
  let E : ℤ_[2][X] := C m ^ 2 + C m - X ^ 2 - X
  let U : ℤ_[2][X] := 2 * X + 1
  have c2 : (C 2 : ℤ_[2][X]) = 2 := map_ofNat C 2
  have hE : derivative E = -(2 * X) - 1 := by
    simp only [E, ← C_pow, derivative_sub, derivative_add, derivative_C, derivative_X_pow, derivative_X]; simp [c2]
  have hU : derivative U = 2 := by simp [U, ← c2]
  have ev : ∀ z : ℤ_[2], aeval z (s5 E U - s6 E U) = s5 (m ^ 2 + m - z ^ 2 - z) (2 * z + 1) - s6 (m ^ 2 + m - z ^ 2 - z) (2 * z + 1) := fun z => by
    rw [coe_aeval_eq_eval, eval_sub, ← coe_evalRingHom, (map_s _ _ _).2.2.2.1, (map_s _ _ _).2.2.2.2]; simp [E, U]
  have dv : aeval i (derivative (s5 E U - s6 E U)) = d5 (m ^ 2 + m - i ^ 2 - i) (2 * i + 1) (-(2 * i) - 1) 2 - d6 (m ^ 2 + m - i ^ 2 - i) (2 * i + 1) (-(2 * i) - 1) 2 := by
    rw [derivative_sub, (deriv_s _ _).1, (deriv_s _ _).2, hE, hU, coe_aeval_eq_eval, eval_sub, ← coe_evalRingHom, (map_d _ _ _ _ _).1, (map_d _ _ _ _ _).2]; simp [E, U]
  have k1 : ‖aeval i (s5 E U - s6 E U)‖ ≤ 1 / 8 := by
    rw [ev, ← r0, map_sub, (map_s _ _ _).2.2.2.1, (map_s _ _ _).2.2.2.2, sub_eq_zero]; simpa [map_ofNat] using h1
  have k2 : ‖aeval i (derivative (s5 E U - s6 E U))‖ = 1 / 2 := by
    rw [dv]
    set D := d5 (m ^ 2 + m - i ^ 2 - i) (2 * i + 1) (-(2 * i) - 1) 2 - d6 (m ^ 2 + m - i ^ 2 - i) (2 * i + 1) (-(2 * i) - 1) 2 with hD
    have : ‖2 * D - 4‖ ≤ 1 / 8 := by
      rw [← r0, map_sub, map_mul, hD, map_sub, (map_d _ _ _ _ _).1, (map_d _ _ _ _ _).2, sub_eq_zero]
      simpa [map_ofNat] using h2
    have h4 : ‖(4 : ℤ_[2])‖ = 1 / 4 := by
      rw [show (4 : ℤ_[2]) = 2 * 2 by norm_num, norm_mul, norm_two']; norm_num
    have h5 : ‖2 * D‖ = 1 / 4 := by
      have := PadicInt.norm_add_eq_max_of_ne (q := 2 * D - 4) (r := 4) (by rw [h4]; intro h; linarith)
      rw [sub_add_cancel, h4, max_eq_right (by linarith)] at this
      exact this
    rw [norm_mul, norm_two'] at h5; linarith
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := s5 E U - s6 E U) (a := i) (by rw [k2]; linarith)
  exact ⟨z, by rw [ev, sub_eq_zero] at hz; exact hz⟩

theorem F_step {a x y w : ℚ_[2]} (h : w = a - y - x ^ 2) : F a (x, y) = (w, x) := by rw [h]; rfl

/-- `Statement:` for `a` a square with `‖a‖ = 4`, some point returns after twelve steps and not before. -/
theorem cycle_twelve {a : ℚ_[2]} (ha : ‖a‖ = 4) (hs : IsSquare a) : ∃ z, Function.minimalPeriod (F a) z = 12 := by
  obtain ⟨c, hc⟩ := hs
  have hc2 : ‖c‖ = 2 := by
    rw [hc, norm_mul] at ha; nlinarith [norm_nonneg c]
  obtain ⟨m, hm⟩ := half_odd.1 hc2
  obtain ⟨j, hj⟩ := twelve_root m
  let f : ℤ_[2] →+* ℚ_[2] := PadicInt.Coe.ringHom
  have inj : Function.Injective f := Subtype.val_injective
  set e : ℤ_[2] := m ^ 2 + m - j ^ 2 - j with he
  set E : ℚ_[2] := f e with hE
  set t : ℚ_[2] := f j + 1 / 2 with ht
  have hu : f (2 * j + 1) = 2 * t := by rw [map_add, map_mul, map_ofNat, map_one, ht]; ring
  have h56 : s5 E (2 * t) = s6 E (2 * t) := by rw [← hu, hE, ← (map_s f _ _).2.2.2.1, ← (map_s f _ _).2.2.2.2, hj]
  have hm' : 2 * c = 1 + 2 * f m := hm
  have hEe : E = f m ^ 2 + f m - f j ^ 2 - f j := by simp [hE, he]
  have hat : a = t ^ 2 + E := by
    rw [hEe, ht, hc]; linear_combination (1 / 4 * (2 * c + 1 + 2 * f m)) * hm'
  obtain ⟨r, rs, r0⟩ := hom8
  have E0 : E ≠ 0 := fun h => by
    have h0 : e = 0 := inj (by rw [map_zero]; exact h)
    refine four_mod8 (r m) (r j) ?_ ?_
    · have := congrArg r h0; simpa [he, map_ofNat] using this
    · have := congrArg r hj; rw [(map_s _ _ _).2.2.2.1, (map_s _ _ _).2.2.2.2] at this; simpa [he, map_ofNat] using this
  have g1 : F a (t, t) = (E - t, t) := F_step (by linear_combination -hat)
  have g2 : F a (E - t, t) = (-t + E * s2 E (2 * t), E - t) := F_step (by rw [s2]; linear_combination -hat)
  have g3 : F a (-t + E * s2 E (2 * t), E - t) = (t + E * s3 E (2 * t), -t + E * s2 E (2 * t)) :=
    F_step (by rw [s3]; linear_combination -hat)
  have g4 : F a (t + E * s3 E (2 * t), -t + E * s2 E (2 * t)) = (t + E * s4 E (2 * t), t + E * s3 E (2 * t)) :=
    F_step (by rw [s4]; linear_combination -hat)
  have g5 : F a (t + E * s4 E (2 * t), t + E * s3 E (2 * t)) = (-t + E * s5 E (2 * t), t + E * s4 E (2 * t)) :=
    F_step (by rw [s5]; linear_combination -hat)
  have g6 : F a (-t + E * s5 E (2 * t), t + E * s4 E (2 * t)) = (-t + E * s5 E (2 * t), -t + E * s5 E (2 * t)) := by
    refine F_step ?_
    conv_lhs => rw [h56]
    rw [s6]; linear_combination -hat
  have back : ∀ x y w : ℚ_[2], F a (x, y) = (w, x) → F a (x, w) = (y, x) := fun x y w h => by
    have h1 : a - y - x ^ 2 = w := congrArg Prod.fst h
    exact F_step (by linear_combination -h1)
  have b7 := back _ _ _ g6
  have b8 := back _ _ _ g5
  have b9 := back _ _ _ g4
  have b10 := back _ _ _ g3
  have b11 := back _ _ _ g2
  have b12 := back _ _ _ g1
  have it4 : (F a)^[4] (t, t) = (t + E * s4 E (2 * t), t + E * s3 E (2 * t)) := by
    show F a (F a (F a (F a (t, t)))) = _
    rw [g1, g2, g3, g4]
  have it6 : (F a)^[6] (t, t) = (-t + E * s5 E (2 * t), -t + E * s5 E (2 * t)) := by
    rw [show 6 = 2 + 4 from rfl, Function.iterate_add_apply, it4]
    show F a (F a _) = _
    rw [g5, g6]
  have it12 : (F a)^[12] (t, t) = (t, t) := by
    rw [show 12 = 6 + 6 from rfl, Function.iterate_add_apply, it6]
    show F a (F a (F a (F a (F a (F a _))))) = _
    rw [b7, b8, b9, b10, b11, b12]
  have no4 : (F a)^[4] (t, t) ≠ (t, t) := fun h => by
    rw [it4] at h
    have p4 : s4 E (2 * t) = 0 := by
      have := (Prod.ext_iff.1 h).1
      exact (mul_eq_zero.1 (add_eq_left.1 this)).resolve_left E0
    have p3 : s3 E (2 * t) = 0 := by
      have := (Prod.ext_iff.1 h).2
      exact (mul_eq_zero.1 (add_eq_left.1 this)).resolve_left E0
    rw [s4, p3, s2] at p4
    have q : e * 1 = 2 * j + 1 := inj (by rw [hu, mul_one]; linear_combination p4)
    have := congrArg r q
    exact six_mod8 (r m) (r j) 1 (by simpa [he, map_ofNat] using this)
  have no6 : (F a)^[6] (t, t) ≠ (t, t) := fun h => by
    rw [it6] at h
    have h1 : -t + E * s5 E (2 * t) = t := (Prod.ext_iff.1 h).1
    have q : e * s5 e (2 * j + 1) = 2 * j + 1 := inj (by rw [map_mul, (map_s f _ _).2.2.2.1, hu]; linear_combination h1)
    have := congrArg r q
    exact six_mod8 (r m) (r j) (r (s5 e (2 * j + 1))) (by simpa [he, map_ofNat] using this)
  refine ⟨(t, t), ?_⟩
  have hd : Function.minimalPeriod (F a) (t, t) ∣ 12 := Function.IsPeriodicPt.minimalPeriod_dvd it12
  have n4 : ¬ Function.minimalPeriod (F a) (t, t) ∣ 4 := fun h => no4 ((Function.isPeriodicPt_iff_minimalPeriod_dvd).2 h)
  have n6 : ¬ Function.minimalPeriod (F a) (t, t) ∣ 6 := fun h => no6 ((Function.isPeriodicPt_iff_minimalPeriod_dvd).2 h)
  generalize Function.minimalPeriod (F a) (t, t) = n at hd n4 n6
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> revert hd n4 n6 <;> decide

/-- `Statement:` over any field, `(x, y) ↦ (a - y - x², x)` has a point of least period three iff `a - 1` is a square. -/
theorem three_cycle_iff {K : Type*} [Field K] {a : K} :
    (∃ z, Function.minimalPeriod (fun p : K × K => (a - p.2 - p.1 ^ 2, p.1)) z = 3) ↔ IsSquare (a - 1) := by
  set G : K × K → K × K := fun p => (a - p.2 - p.1 ^ 2, p.1) with hG
  have st : ∀ {x y w : K}, w = a - y - x ^ 2 → G (x, y) = (w, x) := fun e => by rw [hG, e]
  refine ⟨fun ⟨⟨x, y⟩, hz⟩ => ?_, fun hs => ?_⟩
  · have h3 : G (G (G (x, y))) = (x, y) := by
      have : G^[3] (x, y) = (x, y) := by rw [← hz]; exact Function.iterate_minimalPeriod
      exact this
    have h1 : G (x, y) ≠ (x, y) := fun h => by
      have := Function.minimalPeriod_eq_one_iff_isFixedPt.2 h
      omega
    obtain ⟨w, hw⟩ : ∃ w, w = a - y - x ^ 2 := ⟨_, rfl⟩
    rw [st hw] at h3 h1
    obtain ⟨p, q⟩ := Prod.ext_iff.1 h3
    simp only [hG] at p q
    rw [q] at p
    have k1 : (w - x) * (w + x - 1) = 0 := by linear_combination -hw - q
    have k2 : (x - y) * (x + y - 1) = 0 := by linear_combination hw + p
    rcases mul_eq_zero.1 k1 with h | h
    · rcases mul_eq_zero.1 k2 with h' | h'
      · exact absurd (Prod.ext (sub_eq_zero.1 h) (sub_eq_zero.1 h')) h1
      · exact ⟨w, by linear_combination q + h'⟩
    · exact ⟨y, by linear_combination p + h⟩
  · obtain ⟨t, ht, h⟩ : ∃ t : K, a - 1 = t ^ 2 ∧ 1 - t ≠ t := by
      obtain ⟨t, ht⟩ := hs
      by_cases h : 1 - t = t
      · refine ⟨-t, by rw [ht]; ring, fun h' => one_ne_zero (α := K) ?_⟩
        have h2 : (2 : K) = 0 := by linear_combination h + h'
        linear_combination h + t * h2
      · exact ⟨t, by rw [ht]; ring, h⟩
    have e1 : G (t, t) = (1 - t, t) := st (by linear_combination -ht)
    have e2 : G (1 - t, t) = (t, 1 - t) := st (by linear_combination -ht)
    have e3 : G (t, 1 - t) = (t, t) := st (by linear_combination -ht)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ⟨(t, t), Function.minimalPeriod_eq_prime (p := 3) ?_ ?_⟩
    · show G (G (G (t, t))) = _
      rw [e1, e2, e3]
    · intro H
      have H : G (t, t) = (t, t) := H
      rw [e1] at H
      exact h (Prod.ext_iff.1 H).1

/-- `Statement:` for every `a` in `ℚ_[2]`, some point has least period three under `F a` iff `a - 1` is a square. -/
theorem cycle_three_iff {a : ℚ_[2]} : (∃ z, Function.minimalPeriod (F a) z = 3) ↔ IsSquare (a - 1) :=
  three_cycle_iff

/-- `Statement:` for every `a` with `a - 1` a square, some point returns after three steps and not before. -/
theorem cycle_three {a : ℚ_[2]} (hs : IsSquare (a - 1)) : ∃ z, Function.minimalPeriod (F a) z = 3 :=
  cycle_three_iff.2 hs

/-- `Statement:` for `‖a‖ = 4` with `J a` nonempty: if `a` is not a square, `a - 1` is, so `cycle_three` applies. -/
theorem sub_one_square {a : ℚ_[2]} (ha : ‖a‖ = 4) (hJ : (J a).Nonempty) (hs : ¬ IsSquare a) : IsSquare (a - 1) := by
  have key : ∀ (b : ℚ_[2]) (i : ℤ_[2]), 4 * b = 1 + 8 * (i : ℚ_[2]) → IsSquare b := fun b i hb => by
    have h8 : ‖8 * i‖ ≤ 1 / 8 := by
      rw [show (8 : ℤ_[2]) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, norm_mul, norm_two']
      linarith [PadicInt.norm_le_one i]
    obtain ⟨z, hz⟩ := sq_one_add h8
    have h : (z : ℚ_[2]) ^ 2 = 1 + 8 * (i : ℚ_[2]) := by exact_mod_cast congrArg (Subtype.val) hz
    exact ⟨z / 2, by linear_combination (1 / 4) * hb - (1 / 4) * h⟩
  rcases four_cases ha with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases even_or k with ⟨i, rfl⟩ | ⟨i, hi⟩
    · refine absurd (key a i ?_) hs
      push_cast at hk; rw [coe_two'] at hk; linear_combination hk
    · refine key _ (i - 1) ?_
      have h : (k : ℚ_[2]) + 1 = 2 * (i : ℚ_[2]) := by exact_mod_cast congrArg (Subtype.val) hi
      push_cast; linear_combination hk + 4 * h
  · rw [J_four_empty k hk] at hJ; exact absurd hJ Set.not_nonempty_empty

/-- `Statement:` for `‖a‖ = 4`, `a` and `a - 1` are not both squares. -/
theorem not_both_square {a : ℚ_[2]} (ha : ‖a‖ = 4) (h1 : IsSquare a) : ¬ IsSquare (a - 1) := by
  rintro ⟨d, hd⟩
  obtain ⟨c, hc⟩ := h1
  have sz : ∀ {u v : ℚ_[2]}, ‖u‖ = 4 → u = v * v → ‖v‖ = 2 := fun {u v} hu h => by
    rw [h, norm_mul] at hu; nlinarith [norm_nonneg v]
  have n1 : ‖a - 1‖ = 4 := by
    have h := Padic.add_eq_max_of_ne (p := 2) (q := a) (r := -1) (by rw [ha, norm_neg, norm_one]; norm_num)
    rw [ha, norm_neg, norm_one] at h
    rw [sub_eq_add_neg, h]; norm_num
  have nc := sz ha hc
  have nd := sz n1 hd
  have pn : ‖c - d‖ * ‖c + d‖ = 1 := by
    rw [← norm_mul, show (c - d) * (c + d) = 1 by linear_combination hd - hc, norm_one]
  have b1 : ‖c + d‖ ≤ 1 := by have := add_half (nc.trans nd.symm); rw [nc] at this; linarith
  have b2 : ‖c - d‖ ≤ 1 := by
    have := add_half (u := c) (v := -d) (by rw [norm_neg, nc, nd])
    rw [nc] at this; rw [sub_eq_add_neg]; linarith
  obtain ⟨v, hv, h⟩ := near_c nd nc
  rcases hv with rfl | rfl
  · nlinarith [norm_nonneg (c + v), norm_nonneg (c - v)]
  · rw [sub_neg_eq_add] at h
    nlinarith [norm_nonneg (c + d), norm_nonneg (c - d)]

/-- `Statement:` for `‖a‖ = 4` with `J a` nonempty, some point has least period three iff `a` is not a square. -/
theorem cycle_three_iff_not_square {a : ℚ_[2]} (ha : ‖a‖ = 4) (hJ : (J a).Nonempty) :
    (∃ z, Function.minimalPeriod (F a) z = 3) ↔ ¬ IsSquare a :=
  cycle_three_iff.trans ⟨fun h h' => not_both_square ha h' h, sub_one_square ha hJ⟩

/-- `Statement:` for `c ≠ 0`, the point `(c, c)` has least period four under `F (c ^ 2)`. -/
theorem corner_period {c : ℚ_[2]} (hc : c ≠ 0) : Function.minimalPeriod (F (c ^ 2)) (c, c) = 4 := by
  refine Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) (fun h => ?_) (corner_fix (Or.inl rfl) (Or.inl rfl))
  have h : (F (c ^ 2))^[2] (c, c) = (c, c) := h
  simp [Function.iterate_succ, F] at h
  exact hc (self_eq_neg.1 h.symm)

/-- `Statement:` for `a = c²` with `‖c‖ = 2`, a periodic point of `F a` has least period four and coordinates `c` or `-c`, or
its least period is a multiple of twelve. -/
theorem period_four_or_twelve {c : ℚ_[2]} (hc : ‖c‖ = 2) {z : ℚ_[2] × ℚ_[2]} (hz : z ∈ Function.periodicPts (F (c ^ 2))) :
    (Function.minimalPeriod (F (c ^ 2)) z = 4 ∧ (z.1 = c ∨ z.1 = -c) ∧ (z.2 = c ∨ z.2 = -c)) ∨
      12 ∣ Function.minimalPeriod (F (c ^ 2)) z := by
  have hk := Function.minimalPeriod_pos_of_mem_periodicPts hz
  have per : (F (c ^ 2))^[Function.minimalPeriod (F (c ^ 2)) z] z = z := Function.iterate_minimalPeriod
  have hJ : z ∈ J (c ^ 2) := mem_J_of_return hk.ne' per
  obtain ⟨w, h1, h2, hN, h4, t4, t12⟩ := full_turn hc hJ
  have hw : w ∈ J (c ^ 2) := mem_J_of_return four_ne_zero h4
  set f := F (c ^ 2) with hf
  set k := Function.minimalPeriod f z with hkd
  -- two steps turn `w` into `-w`, at distance `1`
  have w2 : (f^[2] w).1 = -w.1 := by
    show c ^ 2 - w.1 - (c ^ 2 - w.2 - w.1 ^ 2) ^ 2 = -w.1
    have e1 : w.1 ^ 2 = c ^ 2 := by rcases h1 with h | h <;> rw [h]; ring
    have e2 : w.2 ^ 2 = c ^ 2 := by rcases h2 with h | h <;> rw [h]; ring
    rw [e1]; linear_combination -e2
  have w1 : ‖w.1 - -w.1‖ = 1 := by
    rw [sub_neg_eq_add, ← two_mul, norm_mul, n2]
    rcases h1 with h | h <;> simp [h, hc]
  by_cases hzw : z = w
  · subst hzw
    refine Or.inl ⟨Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) (fun h => ?_) h4, h1, h2⟩
    have h : f^[2] z = z := h
    rw [← w2, h, sub_self, norm_zero] at w1
    exact zero_ne_one w1
  right
  have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have iso : ∀ (n : ℕ) {p q}, p ∈ J (c ^ 2) → q ∈ J (c ^ 2) → ‖f^[n] p - f^[n] q‖ = ‖p - q‖ := fun n p q hp hq => by
    have e : ∀ r : J (c ^ 2), ((S (c ^ 2))^[n] r : ℚ_[2] × ℚ_[2]) = f^[n] r :=
      Function.Semiconj.iterate_right (f := Subtype.val) (ga := S (c ^ 2)) (fun _ => rfl) n
    have i : Isometry (S (c ^ 2)) := S_isometry (by rw [norm_pow, hc]; norm_num)
    have := (n.rec isometry_id (fun _ h => h.comp i) : Isometry (S (c ^ 2))^[n]).dist_eq ⟨p, hp⟩ ⟨q, hq⟩
    rwa [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, e, e] at this
  have tri : ∀ p q : ℚ_[2] × ℚ_[2], ‖p + q‖ ≤ max ‖p‖ ‖q‖ := fun p q => max_le
    ((Padic.nonarchimedean p.1 q.1).trans (max_le_max (norm_fst_le p) (norm_fst_le q)))
    ((Padic.nonarchimedean p.2 q.2).trans (max_le_max (norm_snd_le p) (norm_snd_le q)))
  have mul : ∀ n i : ℕ, ‖f^[n] z - z‖ ≤ ‖z - w‖ / 2 → ‖f^[n * i] z - z‖ ≤ ‖z - w‖ / 2 := fun n i hn => by
    induction i with
    | zero => simpa using (half_pos hd).le
    | succ i ih =>
      have e : f^[n * (i + 1)] z = f^[n * i] (f^[n] z) := by rw [mul_add_one, Function.iterate_add_apply]
      have hm : f^[n] z ∈ J (c ^ 2) := by
        refine mem_J_of_return hk.ne' ?_
        show f^[k] (f^[n] z) = f^[n] z
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, per]
      have := tri (f^[n * i] (f^[n] z) - f^[n * i] z) (f^[n * i] z - z)
      rw [sub_add_sub_cancel, iso _ hm hJ] at this
      rw [e]; exact this.trans (max_le hn ih)
  -- the greatest common divisor of twelve and the period moves `z` by at most half its distance from `w`
  have hg : ‖f^[Nat.gcd 12 k] z - z‖ ≤ ‖z - w‖ / 2 := by
    rcases (Nat.gcd_le_right 12 hk).lt_or_eq with h | h
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd h
      rw [← hm, Function.iterate_mod_minimalPeriod_eq]
      exact mul 12 m t12
    · rw [h, per, sub_self, norm_zero]; positivity
  have n4 : ¬ Nat.gcd 12 k ∣ 4 := fun ⟨i, hi⟩ => by
    have := mul _ i hg
    rw [← hi, show ‖f^[4] z - z‖ = ‖z - w‖ from t4] at this
    linarith
  have n6 : ¬ Nat.gcd 12 k ∣ 6 := fun ⟨i, hi⟩ => by
    have h6 := mul _ i hg
    rw [← hi] at h6
    have e : f^[6] w = f^[2] w := congrArg f^[2] (show f^[4] w = w from h4)
    have a1 := tri (z - f^[6] z) (f^[6] z - f^[6] w)
    have a2 := tri (w - z) (z - f^[6] w)
    rw [sub_add_sub_cancel, iso 6 hJ hw, norm_sub_rev z (f^[6] z)] at a1
    rw [sub_add_sub_cancel, norm_sub_rev w z] at a2
    have a3 := norm_fst_le (w - f^[6] w)
    rw [Prod.fst_sub, e, w2, w1, ← e] at a3
    have := a3.trans (a2.trans (max_le hN (a1.trans (max_le (h6.trans (by linarith)) hN))))
    norm_num at this
  have hdv := Nat.gcd_dvd_left 12 k
  have h12 : Nat.gcd 12 k = 12 := by
    generalize Nat.gcd 12 k = g at hdv n4 n6
    have := Nat.le_of_dvd (by norm_num) hdv
    interval_cases g <;> revert hdv n4 n6 <;> decide
  exact h12 ▸ Nat.gcd_dvd_right 12 k

end Cycles

end ZeroParadox.HenonTwo

section PurityCheck
open ZeroParadox.HenonTwo

#print axioms norm_two'
#print axioms add_half
#print axioms sq_one_add
#print axioms two_le
#print axioms grow
#print axioms bdd_or
#print axioms le_of_bdd
#print axioms le_one_of_bdd
#print axioms norm_eq
#print axioms isSquare_of_bdd
#print axioms F
#print axioms J
#print axioms orb
#print axioms F_succ
#print axioms orb_snd
#print axioms orb_rec
#print axioms orb_of_rec
#print axioms sg
#print axioms sg_sq
#print axioms sg_norm
#print axioms hf
#print axioms two_hf
#print axioms Phi
#print axioms yy
#print axioms rec_iff
#print axioms Phi_dist
#print axioms existsUnique_m
#print axioms even_or
#print axioms unit_form
#print axioms sg_near
#print axioms c_ne
#print axioms norm_g
#print axioms gg
#print axioms gg_mul
#print axioms coe_four
#print axioms rec_scale
#print axioms sq_big
#print axioms orb_norm
#print axioms exists_data
#print axioms sym
#print axioms sym_eq
#print axioms sym_inj
#print axioms sym_surj
#print axioms cont_F
#print axioms cont_Finv
#print axioms cont_zpow
#print axioms cont_orb
#print axioms orb_le
#print axioms J_eq
#print axioms compact_J
#print axioms cont_sym
#print axioms F_mem
#print axioms full_shift
#print axioms corner_fix
#print axioms mem_J_of_return
#print axioms nonempty_iff
#print axioms norm_eq4
#print axioms coe_two'
#print axioms n2
#print axioms half_odd
#print axioms mem_J_of_step
#print axioms size_four
#print axioms J_four
#print axioms J_four_empty
#print axioms four_cases
#print axioms J_two_empty
#print axioms J_small
#print axioms five_quarters
#print axioms S
#print axioms J_norm
#print axioms sq_sub_le
#print axioms S_isometry
#print axioms backward_orbit
#print axioms stable_specializes
#print axioms stable_of_nonexpanding
#print axioms stable_not_one_sided
#print axioms stable_not_shift
#print axioms stable_sierpinski
#print axioms stable_sierpinski_two_sided
#print axioms nonexpanding_not_one_sided
#print axioms nonexpanding_not_shift
#print axioms isometry_not_shift
#print axioms not_shift
#print axioms square_of_nonempty
#print axioms shift_iff
#print axioms isometry_iff_not_shift
#print axioms three_cases
#print axioms add_le'
#print axioms sub_le'
#print axioms gap_three
#print axioms gap_turn
#print axioms near_c
#print axioms full_turn
#print axioms closed_turn_iff
#print axioms quarter
#print axioms quarter_cycle
#print axioms trade
#print axioms trade_cycle
#print axioms trade_quarter_trade
#print axioms val
#print axioms cornerPt
#print axioms F_cornerPt
#print axioms flip_F
#print axioms quarter_names
#print axioms turn_square
#print axioms swap_nonsquare
#print axioms horseshoe_coords
#print axioms horseshoe_size
#print axioms s2
#print axioms s3
#print axioms s4
#print axioms s5
#print axioms s6
#print axioms d2
#print axioms d3
#print axioms d4
#print axioms d5
#print axioms d6
#print axioms map_s
#print axioms map_d
#print axioms deriv_s
#print axioms root_mod8
#print axioms four_mod8
#print axioms six_mod8
#print axioms hom8
#print axioms twelve_root
#print axioms F_step
#print axioms cycle_twelve
#print axioms three_cycle_iff
#print axioms cycle_three_iff
#print axioms cycle_three
#print axioms sub_one_square
#print axioms not_both_square
#print axioms cycle_three_iff_not_square
#print axioms corner_period
#print axioms period_four_or_twelve

end PurityCheck
