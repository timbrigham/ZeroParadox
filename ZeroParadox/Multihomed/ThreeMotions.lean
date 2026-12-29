-- three motions of `OnePoint K` side by side: `x ↦ c x` with `‖c‖ ≠ 1`, `x ↦ c x` with `‖c‖ = 1` and `c ≠ 1`, and `x ↦ x + 1`; their fixed points, which ends attract, how fast adding one runs to `∞` where `‖n‖ → ∞` (over `ℝ`, for one), with a gap around Euler's number that closes at the rate of adding one; the classification is known (Wang and Yang, arXiv:1512.01305v1, Proposition 3.3, over `ℂ_p`; credits in `ThreeMotions.md`).
import ZeroParadox.Multihomed.ContractingMultiplierConj
import ZeroParadox.Multihomed.IterationCell
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Three motions of `OnePoint K`: two kinds of scaling, and adding one

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Known mathematics, collected: the three normal forms, not all of `PGL(2, K)`. Credits: `ThreeMotions.md`.
-/

set_option maxHeartbeats 400000

open Topology Filter Asymptotics Function ZeroParadox.IterationCell ZeroParadox.ContractingMultiplierConj

namespace ZeroParadox.ThreeMotions

/-! ## § I. The two kinds of scaling -/

section Scaling

/-- `Statement:` over any normed field, `×c` keeps the distance to `0` of `K` at every point and every
    step iff `‖c‖ = 1`. -/
theorem scale_norm_kept_iff {K : Type*} [NormedField K] {c : K} (hc : c ≠ 0) :
    (∀ (z : K) (n : ℕ), ∃ y, (lmScale c hc)^[n] (OnePoint.some z) = OnePoint.some y ∧ ‖y‖ = ‖z‖) ↔
      ‖c‖ = 1 := by
  refine ⟨fun h => ?_, fun h z n => ⟨c ^ n * z, lm_scale_iterate_some c hc z n, by simp [h]⟩⟩
  obtain ⟨y, hy, hn⟩ := h 1 1
  rw [lm_scale_iterate_some, pow_one, mul_one] at hy
  rw [OnePoint.coe_injective hy, hn, norm_one]

/-- `Statement:` `K` nontrivially normed with compact closed balls, `c ≠ 0`, `c ≠ 1`. `×c` fixes exactly
    `0` of `K` and `∞`. For `‖c‖ < 1` the first attracts and the second repels; for `1 < ‖c‖` the reverse;
    for `‖c‖ = 1` neither attracts and neither repels. -/
theorem scale_three_cases {K : Type*} [NontriviallyNormedField K] [ProperSpace K] {c : K}
    (hc : c ≠ 0) (hc1 : c ≠ 1) :
    (∀ x, IsFixedPt (lmScale c hc) x ↔ x = OnePoint.some 0 ∨ x = OnePoint.infty) ∧
    (‖c‖ < 1 → IsAttractingFixedPt (lmScale c hc) (OnePoint.some 0) ∧
      IsRepellingFixedPt (lmScale c hc) OnePoint.infty) ∧
    (1 < ‖c‖ → IsAttractingFixedPt (lmScale c hc) OnePoint.infty ∧
      IsRepellingFixedPt (lmScale c hc) (OnePoint.some 0)) ∧
    (‖c‖ = 1 → ∀ x, ¬ IsAttractingFixedPt (lmScale c hc) x ∧ ¬ IsRepellingFixedPt (lmScale c hc) x) := by
  refine ⟨scale_isFixedPt_iff hc hc1, fun h => ⟨tb_zero_attracting hc h, tb_infty_repelling hc h⟩,
    fun h => ⟨tb_infty_attracting hc h, tb_zero_repelling hc h⟩, fun h x => ?_⟩
  by_cases hx : IsFixedPt (lmScale c hc) x
  · rcases (scale_isFixedPt_iff hc hc1 x).1 hx with rfl | rfl
    · exact ⟨tb_zero_not_attracting_of_norm_one hc h, tb_zero_not_repelling_of_norm_one hc h⟩
    · exact scale_infty_neither_of_norm_one hc h
  · exact ⟨fun h1 => hx h1.1, fun h1 => hx h1.1⟩

/-- `Statement:` over any normed field, compact balls not assumed: for `‖c‖ < 1`, `0` of `K` attracts; for
    `1 < ‖c‖`, `∞` attracts and `0` of `K` repels. -/
theorem scale_ends_normed {K : Type*} [NormedField K] {c : K} (hc : c ≠ 0) :
    (‖c‖ < 1 → IsAttractingFixedPt (lmScale c hc) (OnePoint.some 0)) ∧
    (1 < ‖c‖ → IsAttractingFixedPt (lmScale c hc) OnePoint.infty ∧
      IsRepellingFixedPt (lmScale c hc) (OnePoint.some 0)) := by
  have h0 : IsFixedPt (lmScale c hc) (OnePoint.some 0) := by rw [IsFixedPt, lm_scale_some, mul_zero]
  have hi : IsFixedPt (lmScale c hc) OnePoint.infty := lm_scale_infty c hc
  refine ⟨fun h => ⟨h0, {OnePoint.infty}ᶜ, isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty _), ?_⟩,
    fun h => ⟨⟨hi, {OnePoint.some 0}ᶜ, isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe _), ?_⟩,
      h0, OnePoint.some '' Metric.ball 0 1, (OnePoint.isOpenEmbedding_coe.isOpenMap _
        Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self one_pos, rfl⟩, ?_⟩⟩
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z =>
      simp only [lm_scale_iterate_some]
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const z
  · intro x hx
    induction x using OnePoint.rec with
    | infty => simp only [iterate_fixed hi]; exact tendsto_const_nhds
    | coe z =>
      have hz : z ≠ 0 := fun h0 => hx (by rw [h0]; rfl)
      simp only [lm_scale_iterate_some]
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact]
      refine Tendsto.mono_right ?_ Metric.cobounded_le_cocompact
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_mul, norm_pow]
      exact (tendsto_pow_atTop_atTop_of_one_lt h).atTop_mul_const (norm_pos_iff.2 hz)
  · rintro _ ⟨z, -, rfl⟩ hz
    have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0])
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).atTop_mul_const
      (norm_pos_iff.2 hz0)).eventually_ge_atTop 1 |>.exists
    refine ⟨n, ?_⟩
    rw [lm_scale_iterate_some]
    rintro ⟨w, hw, hwe⟩
    rw [mem_ball_zero_iff, OnePoint.coe_injective hwe, norm_mul, norm_pow] at hw
    linarith

-- Statement: over any normed field, run backwards, `×c` is `×c⁻¹`; read from `∞`, in the coordinate `1/z`, it
-- is `×c⁻¹` too. So each of the two exchanges the cases `‖c‖ < 1` and `1 < ‖c‖` and keeps the case `‖c‖ = 1`.
example {K : Type*} [NormedField K] {c : K} (hc : c ≠ 0) (x : OnePoint K) :
    (lmScale c hc).symm x = lmScale c⁻¹ (inv_ne_zero hc) x ∧
      onePointInv (lmScale c hc x) = lmScale c⁻¹ (inv_ne_zero hc) (onePointInv x) ∧
      (‖c⁻¹‖ < 1 ↔ 1 < ‖c‖) ∧ (‖c⁻¹‖ = 1 ↔ ‖c‖ = 1) := by
  refine ⟨(lmScale c hc).symm_apply_eq.2 (scale_apply_inv_apply hc x).symm, ?_,
    by rw [norm_inv, inv_lt_one₀ (norm_pos_iff.2 hc)], by rw [norm_inv, inv_eq_one]⟩
  induction x using OnePoint.rec with
  | infty => rw [lm_scale_infty, onePointInv_infty, lm_scale_some, mul_zero]
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, lm_scale_some, mul_zero, onePointInv_zero, lm_scale_infty]
    · rw [lm_scale_some, onePointInv_coe_ne (mul_ne_zero hc hz), onePointInv_coe_ne hz, lm_scale_some,
        mul_inv]

-- Statement: CONTROL, `c = 1` has norm 1 and fixes every point.
example {K : Type*} [NormedField K] (x : OnePoint K) : lmScale (1 : K) one_ne_zero x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rw [lm_scale_some, one_mul]

-- Statement: CONTROL, the three normal forms are not every Möbius map: `z ↦ -1/z` fixes no point of
-- `OnePoint ℝ`, and each of the three fixes `∞` (`scale_isFixedPt_iff`, `addOne_isFixedPt_iff`).
example (x : OnePoint ℝ) : lmScale (-1 : ℝ) (by norm_num) (onePointInv x) ≠ x := by
  induction x using OnePoint.rec with
  | infty => rw [onePointInv_infty, lm_scale_some]; exact OnePoint.coe_ne_infty _
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, onePointInv_zero, lm_scale_infty]; exact (OnePoint.coe_ne_infty _).symm
    · rw [onePointInv_coe_ne hz, lm_scale_some]
      intro h
      have h1 : -1 * z⁻¹ = z := OnePoint.coe_injective h
      have h2 : z * z = -1 := by nth_rewrite 1 [← h1]; field_simp
      nlinarith [mul_self_nonneg z]

-- Statement: CONTROL, the steps `p ^ n` do not bring every multiplier of norm 1 over `ℚ_[p]` back: `×(-1)` over
-- `ℚ_[3]` has norm 1, and `3 ^ n` steps of it send `z` to `-z`, for every `n`.
example (n : ℕ) (z : ℚ_[3]) : ‖(-1 : ℚ_[3])‖ = 1 ∧
    (lmScale (-1 : ℚ_[3]) (neg_ne_zero.2 one_ne_zero))^[3 ^ n] (OnePoint.some z) = OnePoint.some (-z) := by
  refine ⟨by rw [norm_neg, norm_one], ?_⟩
  rw [lm_scale_iterate_some, Odd.neg_one_pow (Odd.pow (by decide)), neg_one_mul]

end Scaling

/-! ## § II. Adding one -/

section AddOne
variable {A : Type*} [TopologicalSpace A] [AddCommGroupWithOne A] [IsTopologicalAddGroup A]

/-- `Statement:` `n` steps of `x ↦ x + 1` from `x` reach `x + n`, and `n` steps of its inverse `x - n`. -/
theorem addOne_iterate_both (x : A) (n : ℕ) :
    (addOne : OnePoint A ≃ₜ OnePoint A)^[n] (OnePoint.some x) = OnePoint.some (x + n) ∧
      (addOne : OnePoint A ≃ₜ OnePoint A).symm^[n] (OnePoint.some x) = OnePoint.some (x - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, ih.2]
    constructor
    · show OnePoint.some (x + n + 1) = _
      rw [Nat.cast_succ, add_assoc]
    · show OnePoint.some (x - n + -1) = _
      rw [Nat.cast_succ, ← sub_eq_add_neg, sub_sub]

/-- `Statement:` where `1 ≠ 0`, `∞` is the only fixed point of `x ↦ x + 1` on `OnePoint A`. -/
theorem addOne_isFixedPt_iff [NeZero (1 : A)] (x : OnePoint A) :
    IsFixedPt (addOne : OnePoint A ≃ₜ OnePoint A) x ↔ x = OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe z =>
    refine iff_of_false (fun h => ?_) (OnePoint.coe_ne_infty z)
    have h1 : z + 1 = z := OnePoint.coe_injective h
    exact one_ne_zero (left_eq_add.1 h1.symm)

-- Statement: CONTROL, in characteristic `p > 0` the step `x ↦ x + 1` has finite order: `p` steps fix every point.
example (p : ℕ) [CharP A p] (x : OnePoint A) : (addOne : OnePoint A ≃ₜ OnePoint A)^[p] x = x := by
  induction x using OnePoint.rec with
  | infty => exact iterate_fixed rfl p
  | coe z => rw [(addOne_iterate_both z p).1, CharP.cast_eq_zero, add_zero]

/-- `Statement:` on `OnePoint ℝ`, from every start, the orbit of `x ↦ x + 1` tends to `∞`, and so does the
    orbit of its inverse. The first half is `real_addOne_not_settled`. -/
theorem real_addOne_both_ways (x : OnePoint ℝ) :
    Tendsto (fun n => (addOne : OnePoint ℝ ≃ₜ OnePoint ℝ)^[n] x) atTop (𝓝 OnePoint.infty) ∧
      Tendsto (fun n => (addOne : OnePoint ℝ ≃ₜ OnePoint ℝ).symm^[n] x) atTop (𝓝 OnePoint.infty) := by
  refine ⟨real_addOne_not_settled.1 x, ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    have h : IsFixedPt (addOne : OnePoint ℝ ≃ₜ OnePoint ℝ).symm OnePoint.infty := rfl
    simp only [iterate_fixed h]; exact tendsto_const_nhds
  | coe z =>
    simp only [(addOne_iterate_both z _).2]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, _root_.cocompact_eq_atBot_atTop]
    exact (tendsto_atBot_add_const_left _ z
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mono_right le_sup_left

/-- `Statement:` for every prime `p`, on `OnePoint ℚ_[p]`, from every `x` of `ℚ_[p]`: neither orbit tends to
    `∞`, and along the steps `p ^ k` each of the two tends to `x`. -/
theorem padic_addOne_both_ways {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    (¬ Tendsto (fun n => (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p])^[n] (OnePoint.some x)) atTop
        (𝓝 OnePoint.infty) ∧
      ¬ Tendsto (fun n => (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p]).symm^[n] (OnePoint.some x)) atTop
        (𝓝 OnePoint.infty)) ∧
    Tendsto (fun k : ℕ => (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p])^[p ^ k] (OnePoint.some x)) atTop
      (𝓝 (OnePoint.some x)) ∧
    Tendsto (fun k : ℕ => (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p]).symm^[p ^ k] (OnePoint.some x)) atTop
      (𝓝 (OnePoint.some x)) := by
  have h0 : Tendsto (fun k : ℕ => ((p ^ k : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
    simp only [Nat.cast_pow]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have hp : Tendsto (fun k : ℕ => p ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt
  have a : Tendsto (fun k : ℕ => (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p])^[p ^ k] (OnePoint.some x))
      atTop (𝓝 (OnePoint.some x)) := by
    simp only [(addOne_iterate_both _ _).1]
    exact (OnePoint.continuous_coe.tendsto _).comp (by simpa using h0.const_add x)
  have b : Tendsto (fun k : ℕ => (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p]).symm^[p ^ k] (OnePoint.some x))
      atTop (𝓝 (OnePoint.some x)) := by
    simp only [(addOne_iterate_both _ _).2]
    exact (OnePoint.continuous_coe.tendsto _).comp (by simpa using h0.const_sub x)
  exact ⟨⟨fun h => OnePoint.coe_ne_infty x (tendsto_nhds_unique a (h.comp hp)),
    fun h => OnePoint.coe_ne_infty x (tendsto_nhds_unique b (h.comp hp))⟩, a, b⟩

/-- `Statement:` the case `p = 2`; also the cases `d = 1` and `d = -1` of two theorems on `rShift d`
    (`ZeroParadox/Valuation/RiemannSphere.lean`). -/
theorem q2_addOne_both_ways (x : ℚ_[2]) :
    (¬ Tendsto (fun n => (addOne : Sphere ≃ₜ Sphere)^[n] (OnePoint.some x)) atTop (𝓝 OnePoint.infty) ∧
      ¬ Tendsto (fun n => (addOne : Sphere ≃ₜ Sphere).symm^[n] (OnePoint.some x)) atTop
        (𝓝 OnePoint.infty)) ∧
    Tendsto (fun k : ℕ => (addOne : Sphere ≃ₜ Sphere)^[2 ^ k] (OnePoint.some x)) atTop
      (𝓝 (OnePoint.some x)) ∧
    Tendsto (fun k : ℕ => (addOne : Sphere ≃ₜ Sphere).symm^[2 ^ k] (OnePoint.some x)) atTop
      (𝓝 (OnePoint.some x)) :=
  padic_addOne_both_ways x

end AddOne

/-! ## § III. How fast, where `‖n‖ → ∞`: adding one read from `∞` -/

section Rate

/-- `Statement:` over any normed field, in the coordinate `w = 1/z` the step `z ↦ z + 1` is
    `w ↦ w / (1 + w)`, with `-1` sent to `∞`. -/
theorem addOne_from_infty {K : Type*} [NormedField K] (w : K) :
    (1 + w ≠ 0 → onePointInv ((addOne : OnePoint K ≃ₜ OnePoint K) (onePointInv (OnePoint.some w))) =
      OnePoint.some (w / (1 + w))) ∧
    (1 + w = 0 → onePointInv ((addOne : OnePoint K ≃ₜ OnePoint K) (onePointInv (OnePoint.some w))) =
      OnePoint.infty) := by
  by_cases hw : w = 0
  · subst hw
    rw [onePointInv_zero, show (addOne : OnePoint K ≃ₜ OnePoint K) OnePoint.infty = OnePoint.infty from rfl]
    simp
  · rw [onePointInv_coe_ne hw,
      show (addOne : OnePoint K ≃ₜ OnePoint K) (OnePoint.some w⁻¹) = OnePoint.some (w⁻¹ + 1) from rfl]
    have h : w⁻¹ + 1 = (1 + w) / w := by field_simp
    exact ⟨fun h1 => by rw [h, onePointInv_coe_ne (div_ne_zero h1 hw), inv_div],
      fun h1 => by rw [h, h1, zero_div, onePointInv_zero]⟩

-- Statement: in that coordinate the orbit of `1` of `ℝ` is `1 / (n + 1)`.
example (n : ℕ) : onePointInv ((addOne : OnePoint ℝ ≃ₜ OnePoint ℝ)^[n] (OnePoint.some 1)) =
    OnePoint.some (1 / ((n : ℝ) + 1)) := by
  rw [(addOne_iterate_both (1 : ℝ) n).1, onePointInv_coe_ne (by positivity), one_div, add_comm]

/-- `Statement:` if the ratios `‖e (n + 1)‖ / ‖e n‖` tend to `L`, then `c ^ n = o(e n)` for every `c` with
    `‖c‖ < L`, in any seminormed ring with `‖1‖ = 1`, and `e` is not `O(c ^ n)`. -/
theorem isLittleO_pow_of_ratio_tendsto {E K : Type*} [NormedAddCommGroup E] [SeminormedRing K]
    [NormOneClass K] {e : ℕ → E} {L : ℝ}
    (h : Tendsto (fun n => ‖e (n + 1)‖ / ‖e n‖) atTop (𝓝 L)) {c : K} (hc : ‖c‖ < L) :
    (fun n => c ^ n) =o[atTop] e ∧ ¬ e =O[atTop] fun n => c ^ n := by
  obtain ⟨r, hcr, hr1⟩ := exists_between hc
  have hr0 : 0 < r := (norm_nonneg c).trans_lt hcr
  have h1 : ∀ᶠ n in atTop, 0 < ‖e n‖ ∧ r * ‖e n‖ ≤ ‖e (n + 1)‖ := by
    filter_upwards [h.eventually (lt_mem_nhds hr1)] with n hn
    have hp : 0 < ‖e n‖ := (norm_nonneg _).lt_of_ne fun h0 => by
      rw [← h0, div_zero] at hn; exact lt_asymm hr0 hn
    exact ⟨hp, ((lt_div_iff₀ hp).1 hn).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  have h2 : ∀ k, r ^ k * ‖e N‖ ≤ ‖e (N + k)‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc r ^ (k + 1) * ‖e N‖ = r * (r ^ k * ‖e N‖) := by ring
        _ ≤ r * ‖e (N + k)‖ := by gcongr
        _ ≤ ‖e (N + (k + 1))‖ := (hN (N + k) (Nat.le_add_right N k)).2
  have hp := (hN N le_rfl).1
  have h4 : (fun n : ℕ => r ^ n) =O[atTop] e := by
    refine IsBigO.of_bound (r ^ N / ‖e N‖) (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hp, pow_add, mul_assoc]
    gcongr
    exact h2 k
  have h5 : (fun n : ℕ => c ^ n) =o[atTop] fun n : ℕ => r ^ n :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]; exact norm_pow_le c n)).trans_isLittleO
      (isLittleO_pow_pow_of_lt_left (norm_nonneg c) hcr)
  have h6 := h5.trans_isBigO h4
  refine ⟨h6, fun hO => ?_⟩
  obtain ⟨n, hn, hn'⟩ := (((hO.trans_isLittleO h6).bound (half_pos one_pos)).and h1).exists
  linarith [hn'.1]

/-- `Statement:` the case `L = 1`. The ratios need not come from a sequence that tends to `0`. -/
theorem isLittleO_pow_of_ratio_one {E K : Type*} [NormedAddCommGroup E] [NormedField K] {e : ℕ → E}
    (h : Tendsto (fun n => ‖e (n + 1)‖ / ‖e n‖) atTop (𝓝 1)) {c : K} (hc : ‖c‖ < 1) :
    (fun n => c ^ n) =o[atTop] e ∧ ¬ e =O[atTop] fun n => c ^ n :=
  isLittleO_pow_of_ratio_tendsto h hc

/-- `Statement:` over any normed field `F` in which `‖n‖ → ∞` for natural `n`, from every `z` of `F`: read in
    the coordinate `w = 1/z`, `n` steps of adding one reach `1 / (z + n)`, and `n` steps of the inverse
    `1 / (z - n)`, for all late `n`. For `‖c‖ < 1` in any normed field `K` and any `x` of `K`, `c ^ n * x` is
    `o` of each, and neither is `O(c ^ n * x)`. -/
theorem addOne_slower {F : Type*} [NormedField F] (hF : Tendsto (fun n : ℕ => ‖(n : F)‖) atTop atTop)
    (z : F) {K : Type*} [NormedField K] {c : K} (hc : ‖c‖ < 1) (x : K) :
    (∀ᶠ n : ℕ in atTop,
      onePointInv ((addOne : OnePoint F ≃ₜ OnePoint F)^[n] (OnePoint.some z)) = OnePoint.some (z + n)⁻¹ ∧
      onePointInv ((addOne : OnePoint F ≃ₜ OnePoint F).symm^[n] (OnePoint.some z)) =
        OnePoint.some (z - n)⁻¹) ∧
    ((fun n : ℕ => c ^ n * x) =o[atTop] (fun n : ℕ => (z + n)⁻¹) ∧
      ¬ (fun n : ℕ => (z + n)⁻¹) =O[atTop] fun n : ℕ => c ^ n * x) ∧
    ((fun n : ℕ => c ^ n * x) =o[atTop] (fun n : ℕ => (z - n)⁻¹) ∧
      ¬ (fun n : ℕ => (z - n)⁻¹) =O[atTop] fun n : ℕ => c ^ n * x) := by
  have far : ∀ y : F, Tendsto (fun n : ℕ => ‖y + n‖) atTop atTop := fun y =>
    tendsto_atTop_mono (fun n => by
      have := norm_sub_norm_le (n : F) (-y); rwa [norm_neg, sub_neg_eq_add, add_comm (n : F)] at this)
      (tendsto_atTop_add_const_right _ (-‖y‖) hF)
  have key : ∀ y : F, Tendsto (fun n : ℕ => ‖(y + (n + 1 : ℕ))⁻¹‖ / ‖(y + n)⁻¹‖) atTop (𝓝 1) := fun y => by
    have h1 := (far y).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => ‖y + n‖ / ‖y + (n + 1 : ℕ)‖ - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp h1)
      filter_upwards [h1.eventually_gt_atTop 0] with n hn
      simp only [comp_apply] at hn ⊢
      rw [div_sub_one hn.ne', norm_div, norm_norm, div_eq_mul_inv]
      refine mul_le_of_le_one_left (inv_nonneg.2 hn.le) ((abs_norm_sub_norm_le _ _).trans ?_)
      rw [show y + (n : F) - (y + ((n + 1 : ℕ) : F)) = -1 by push_cast; ring, norm_neg, norm_one]
    have h3 := h2.add_const 1
    simp only [sub_add_cancel, zero_add] at h3
    exact h3.congr fun n => by rw [norm_inv, norm_inv, inv_div_inv]
  have hO : (fun n : ℕ => c ^ n * x) =O[atTop] fun n : ℕ => c ^ n := by
    simpa [mul_comm] using (isBigO_refl (fun n : ℕ => c ^ n) atTop).const_mul_left x
  have hneg : ∀ n : ℕ, (z - n)⁻¹ = -(-z + n)⁻¹ := fun n => by rw [← inv_neg]; congr 1; ring
  have h1 := isLittleO_pow_of_ratio_one (e := fun n : ℕ => (z + n)⁻¹) (key z) hc
  have h2 := isLittleO_pow_of_ratio_one (e := fun n : ℕ => (-z + n)⁻¹) (key (-z)) hc
  refine ⟨?_, ⟨hO.trans_isLittleO h1.1, fun h => h1.2 (h.trans hO)⟩, ?_⟩
  · filter_upwards [(far z).eventually_gt_atTop 0, (far (-z)).eventually_gt_atTop 0] with n h3 h4
    have h5 : z - n ≠ 0 := fun h => norm_pos_iff.1 h4 (by rw [neg_add_eq_sub, ← neg_sub, h, neg_zero])
    rw [(addOne_iterate_both z n).1, (addOne_iterate_both z n).2, onePointInv_coe_ne (norm_pos_iff.1 h3),
      onePointInv_coe_ne h5]
    exact ⟨rfl, rfl⟩
  · simp only [hneg, isLittleO_neg_right, isBigO_neg_left]
    exact ⟨hO.trans_isLittleO h2.1, fun h => h2.2 (h.trans hO)⟩

/-- `Statement:` the case `F = ℝ`. -/
theorem real_addOne_slower (z : ℝ) {K : Type*} [NormedField K] {c : K} (hc : ‖c‖ < 1) (x : K) :
    (∀ᶠ n : ℕ in atTop,
      onePointInv ((addOne : OnePoint ℝ ≃ₜ OnePoint ℝ)^[n] (OnePoint.some z)) = OnePoint.some (z + n)⁻¹ ∧
      onePointInv ((addOne : OnePoint ℝ ≃ₜ OnePoint ℝ).symm^[n] (OnePoint.some z)) =
        OnePoint.some (z - n)⁻¹) ∧
    ((fun n : ℕ => c ^ n * x) =o[atTop] (fun n : ℕ => (z + n)⁻¹) ∧
      ¬ (fun n : ℕ => (z + n)⁻¹) =O[atTop] fun n : ℕ => c ^ n * x) ∧
    ((fun n : ℕ => c ^ n * x) =o[atTop] (fun n : ℕ => (z - n)⁻¹) ∧
      ¬ (fun n : ℕ => (z - n)⁻¹) =O[atTop] fun n : ℕ => c ^ n * x) :=
  addOne_slower (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) z hc x

-- Statement: the hypothesis on `F` holds for `ℂ`; CONTROL, it fails for every `ℚ_[p]`.
example : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
  simpa using tendsto_natCast_atTop_atTop (R := ℝ)
example (p : ℕ) [Fact p.Prime] : ¬ Tendsto (fun n : ℕ => ‖(n : ℚ_[p])‖) atTop atTop := fun h => by
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop 1).exists
  exact absurd (by simpa using Padic.norm_int_le_one (p := p) (n : ℤ)) (not_le.2 hn)

-- Statement: the same reading for an expanding multiplier `×c`, `1 < ‖c‖`: in the coordinate `1/z` its orbit
-- from `z ≠ 0` is `(c⁻¹) ^ n * z⁻¹`, with `‖c⁻¹‖ < 1`.
example {K : Type*} [NormedField K] {c : K} (hc : 1 < ‖c‖) (hc0 : c ≠ 0) {z : K} (hz : z ≠ 0) (n : ℕ) :
    onePointInv ((lmScale c hc0)^[n] (OnePoint.some z)) = OnePoint.some (c⁻¹ ^ n * z⁻¹) ∧ ‖c⁻¹‖ < 1 := by
  rw [lm_scale_iterate_some, onePointInv_coe_ne (mul_ne_zero (pow_ne_zero n hc0) hz), mul_inv, inv_pow,
    norm_inv]
  exact ⟨rfl, inv_lt_one_of_one_lt₀ hc⟩

-- Statement: CONTROL, ratios tending to 1 do not make a sequence tend to `0`: the constant sequence 1.
example : Tendsto (fun n : ℕ => ‖(fun _ : ℕ => (1 : ℝ)) (n + 1)‖ / ‖(fun _ : ℕ => (1 : ℝ)) n‖) atTop (𝓝 1) ∧
    ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) :=
  ⟨by simp, fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)⟩

-- Statement: CONTROL, the ratio hypothesis is used: `(1/2) ^ n` has every ratio `1/2`, and is `O` of itself.
example : (∀ n : ℕ, ‖(1 / 2 : ℝ) ^ (n + 1)‖ / ‖(1 / 2 : ℝ) ^ n‖ = 1 / 2) ∧ ‖(1 / 2 : ℝ)‖ < 1 ∧
    (fun n : ℕ => (1 / 2 : ℝ) ^ n) =O[atTop] fun n : ℕ => (1 / 2 : ℝ) ^ n :=
  ⟨fun n => by
      rw [pow_succ, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 (pow_ne_zero n (by norm_num)))]
      norm_num, by norm_num,
    isBigO_refl _ _⟩

end Rate

/-! ## § IV. A readout that is 0 where the point is not -/

/-- `Statement:` for real `r ≠ 0` the point `r exp(it)` of `ℂ` is never `0`, and its real part is 0 exactly at
    the odd multiples of `π / 2`. -/
theorem circle_ne_zero_re_eq_zero_iff {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (r : ℂ) * Complex.exp (t * Complex.I) ≠ 0 ∧
      (((r : ℂ) * Complex.exp (t * Complex.I)).re = 0 ↔ ∃ k : ℤ, t = (2 * k + 1) * Real.pi / 2) := by
  refine ⟨mul_ne_zero (by exact_mod_cast hr) (Complex.exp_ne_zero _), ?_⟩
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_eq_zero, or_iff_right hr,
    Real.cos_eq_zero_iff]

-- Statement: the turn `×exp(is)` is the second motion: norm 1, so the distance to `0` of `ℂ` is kept.
example (s : ℝ) (z : ℂ) (n : ℕ) :
    ∃ y, (lmScale (Complex.exp (s * Complex.I)) (Complex.exp_ne_zero _))^[n] (OnePoint.some z) =
      OnePoint.some y ∧ ‖y‖ = ‖z‖ :=
  (scale_norm_kept_iff _).2 (Complex.norm_exp_ofReal_mul_I s) z n

-- Statement: CONTROL, `r ≠ 0` is used: at `r = 0` the point is `0` of `ℂ` for every `t`.
example (t : ℝ) : ((0 : ℝ) : ℂ) * Complex.exp (t * Complex.I) = 0 := by simp

/-! ## § V. A gap that closes at the rate of adding one -/

section Gap

/-- The gap `(1 + 1/n) ^ (n + 1) - (1 + 1/n) ^ n` of `ℝ`. At `n = 0` it is 0, since `1 / 0 = 0` in Lean. -/
noncomputable def expGap (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ (n + 1) - (1 + 1 / (n : ℝ)) ^ n

/-- `Statement:` the gap is `(1 + 1/n) ^ n / n`. -/
theorem expGap_eq (n : ℕ) : expGap n = (1 + 1 / (n : ℝ)) ^ n / n := by
  rw [expGap, pow_succ]; ring

/-- `Statement:` the gap divided by the orbit of 1 under adding one, read in the coordinate `1/z`, tends to
    `Real.exp 1`; so the gap tends to `0`, and the ratios of its successive terms tend to 1. -/
theorem expGap_rate :
    (∀ n : ℕ, onePointInv ((addOne : OnePoint ℝ ≃ₜ OnePoint ℝ)^[n] (OnePoint.some 1)) =
      OnePoint.some (1 / ((n : ℝ) + 1))) ∧
    Tendsto (fun n : ℕ => expGap (n + 1) / (1 / ((n : ℝ) + 1))) atTop (𝓝 (Real.exp 1)) ∧
    Tendsto expGap atTop (𝓝 0) ∧ Tendsto (fun n => expGap (n + 1) / expGap n) atTop (𝓝 1) := by
  have ha : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp 1
  refine ⟨fun n => ?_, ?_, ?_, ?_⟩
  · rw [(addOne_iterate_both (1 : ℝ) n).1, onePointInv_coe_ne (by positivity), one_div, add_comm]
  · refine (ha.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [expGap_eq, comp_apply]
    push_cast
    field_simp
  · have h := ha.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h
    exact h.congr fun n => ((expGap_eq n).trans (div_eq_mul_inv _ _)).symm
  · have h := ((ha.comp (tendsto_add_atTop_nat 1)).div ha (Real.exp_pos 1).ne').mul
      (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [div_self (Real.exp_pos 1).ne', one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (1 + 1 / (n : ℝ)) ^ n ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [expGap_eq, comp_apply, Pi.div_apply]
    push_cast
    field_simp

/-- `Statement:` for `‖c‖ < 1` in any normed field, `c ^ n` is `o` of the gap and the gap is not `O(c ^ n)`. -/
theorem expGap_slower {K : Type*} [NormedField K] {c : K} (hc : ‖c‖ < 1) :
    (fun n => c ^ n) =o[atTop] expGap ∧ ¬ expGap =O[atTop] fun n => c ^ n := by
  refine isLittleO_pow_of_ratio_one ?_ hc
  simpa only [norm_div, norm_one] using expGap_rate.2.2.2.norm

-- Statement: the gap is not itself an orbit of `w ↦ w / (1 + w)`: from the gap at 1, which is 2, one step
-- gives `2 / 3`, and the gap at 2 is `9 / 8`.
example : expGap 1 = 2 ∧ expGap 2 = 9 / 8 ∧
    onePointInv ((addOne : OnePoint ℝ ≃ₜ OnePoint ℝ) (onePointInv (OnePoint.some (expGap 1)))) =
      OnePoint.some (2 / 3) := by
  have h : expGap 1 = 2 := by norm_num [expGap]
  refine ⟨h, by norm_num [expGap], ?_⟩
  rw [h, (addOne_from_infty (2 : ℝ)).1 (by norm_num)]
  norm_num
end Gap

end ZeroParadox.ThreeMotions

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.ThreeMotions
#print axioms scale_norm_kept_iff
#print axioms scale_three_cases
#print axioms scale_ends_normed
#print axioms addOne_iterate_both
#print axioms addOne_isFixedPt_iff
#print axioms real_addOne_both_ways
#print axioms padic_addOne_both_ways
#print axioms q2_addOne_both_ways
#print axioms addOne_from_infty
#print axioms isLittleO_pow_of_ratio_tendsto
#print axioms isLittleO_pow_of_ratio_one
#print axioms addOne_slower
#print axioms real_addOne_slower
#print axioms circle_ne_zero_re_eq_zero_iff
#print axioms expGap
#print axioms expGap_eq
#print axioms expGap_rate
#print axioms expGap_slower
end PurityCheck
