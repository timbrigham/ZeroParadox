-- what a change of chart does to an attracting or repelling fixed point: a homeomorphism carrying one map to the other keeps it, and for two scalings off norm 1 it is kept or exchanged by one rule in the two norms; for a nonzero fraction of size other than 1 the real and some p-adic chart disagree at 0; the Beverton-Holt map as a scaling seen through `d ↦ 1 / (1 + d)`; credits in `ScaleTrades.md`.
import ZeroParadox.Multihomed.ThreeMotions
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Tactic

/-!
# Scalings under a change of chart: which end attracts, kept or exchanged

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Known mathematics, collected and sorted by one question. Credits: `ScaleTrades.md`.
-/

set_option maxHeartbeats 400000

open Topology Filter Function NumberField ZeroParadox.IterationCell ZeroParadox.ThreeMotions

namespace ZeroParadox.ScaleTrades

/-! ## § I. Kept and exchanged -/

section General
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `p` attracts for `f` iff `q` attracts for `g`, and `p` repels for `f` iff `q` repels for `g`. -/
def Kept (f : X → X) (g : Y → Y) (p : X) (q : Y) : Prop :=
  (IsAttractingFixedPt f p ↔ IsAttractingFixedPt g q) ∧
    (IsRepellingFixedPt f p ↔ IsRepellingFixedPt g q)

/-- One of the two attracts and the other repels. -/
def Exchanged (f : X → X) (g : Y → Y) (p : X) (q : Y) : Prop :=
  (IsAttractingFixedPt f p ∧ IsRepellingFixedPt g q) ∨
    (IsRepellingFixedPt f p ∧ IsAttractingFixedPt g q)

/-- `Statement:` INVARIANT: a homeomorphism `e` with `e ∘ f = g ∘ e` keeps attracting and repelling, from `p` to
    `e p`. -/
theorem conj_kept {f : X → X} {g : Y → Y} (e : X ≃ₜ Y) (h : ∀ x, e (f x) = g (e x)) (p : X) :
    Kept f g p (e p) :=
  ⟨(attracting_conj_iff e h p).symm, (repelling_conj_iff e h p).symm⟩

/-- `Statement:` for injective `f`, a fixed point that is not isolated is not both attracting and repelling. -/
theorem not_both {f : X → X} (hf : Injective f) {p : X} [hp : (𝓝[≠] p).NeBot] :
    ¬ (IsAttractingFixedPt f p ∧ IsRepellingFixedPt f p) := by
  refine not_attracting_and_repelling hf fun U hU => ?_
  obtain ⟨x, hx, hne⟩ := hp.nonempty_of_mem (inter_mem_nhdsWithin _ hU)
  exact ⟨x, hne, hx⟩

/-- `Statement:` for injective `g` and `q` not isolated, if attracting and repelling are exchanged from `p` to `q`,
    no homeomorphism carrying `f` to `g` sends `p` to `q`. -/
theorem exchanged_no_conj {f : X → X} {g : Y → Y} (hg : Injective g) {p : X} {q : Y}
    [(𝓝[≠] q).NeBot] (ht : Exchanged f g p q) :
    ¬ ∃ e : X ≃ₜ Y, (∀ x, e (f x) = g (e x)) ∧ e p = q := by
  rintro ⟨e, h, rfl⟩
  have k := conj_kept e h p
  rcases ht with ⟨a, b⟩ | ⟨a, b⟩
  · exact not_both hg ⟨k.1.1 a, b⟩
  · exact not_both hg ⟨b, k.2.1 a⟩

end General

/-! ## § II. Two scalings, any two fields -/

section Scale
variable {K L : Type*} [NontriviallyNormedField K] [ProperSpace K]
  [NontriviallyNormedField L] [ProperSpace L]

/-- `Statement:` for `a ≠ 0`: `0` of `K` attracts iff `‖a‖ < 1` and repels iff `1 < ‖a‖`; `∞` attracts
    iff `1 < ‖a‖` and repels iff `‖a‖ < 1`. -/
theorem scale_ends_iff {a : K} (ha : a ≠ 0) :
    (IsAttractingFixedPt (lmScale a ha) (OnePoint.some 0) ↔ ‖a‖ < 1) ∧
    (IsRepellingFixedPt (lmScale a ha) (OnePoint.some 0) ↔ 1 < ‖a‖) ∧
    (IsAttractingFixedPt (lmScale a ha) OnePoint.infty ↔ 1 < ‖a‖) ∧
    (IsRepellingFixedPt (lmScale a ha) OnePoint.infty ↔ ‖a‖ < 1) := by
  have lo (h : ‖a‖ < 1) := (scale_three_cases ha (by rintro rfl; simp at h)).2.1 h
  have hi (h : 1 < ‖a‖) := (scale_three_cases ha (by rintro rfl; simp at h)).2.2.1 h
  have n0 := not_both (lmScale a ha).injective (p := OnePoint.some 0)
  have ni := not_both (lmScale a ha).injective (p := OnePoint.infty)
  rcases lt_trichotomy ‖a‖ 1 with h | h | h
  · exact ⟨iff_of_true (lo h).1 h, iff_of_false (fun t => n0 ⟨(lo h).1, t⟩) h.not_gt,
      iff_of_false (fun t => ni ⟨t, (lo h).2⟩) h.not_gt, iff_of_true (lo h).2 h⟩
  · have i := scale_infty_neither_of_norm_one ha h
    exact ⟨iff_of_false (tb_zero_not_attracting_of_norm_one ha h) h.not_lt,
      iff_of_false (tb_zero_not_repelling_of_norm_one ha h) h.not_gt,
      iff_of_false i.1 h.not_gt, iff_of_false i.2 h.not_lt⟩
  · exact ⟨iff_of_false (fun t => n0 ⟨t, (hi h).2⟩) h.not_gt, iff_of_true (hi h).2 h,
      iff_of_true (hi h).1 h, iff_of_false (fun t => ni ⟨(hi h).1, t⟩) h.not_gt⟩

/-- `Statement:` for `a` of `K` and `b` of `L`, both nonzero and off norm 1. End to the same end: kept iff the norms
    are on the same side of 1, exchanged iff on opposite sides. `0` of `K` to `∞`: the other way round. -/
theorem scale_table {a : K} {b : L} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : ‖a‖ ≠ 1) (hb1 : ‖b‖ ≠ 1) :
    ((Kept (lmScale a ha) (lmScale b hb) (OnePoint.some 0) (OnePoint.some 0) ↔ (1 < ‖a‖ ↔ 1 < ‖b‖)) ∧
      (Exchanged (lmScale a ha) (lmScale b hb) (OnePoint.some 0) (OnePoint.some 0) ↔
        ¬ (1 < ‖a‖ ↔ 1 < ‖b‖))) ∧
    ((Kept (lmScale a ha) (lmScale b hb) OnePoint.infty OnePoint.infty ↔ (1 < ‖a‖ ↔ 1 < ‖b‖)) ∧
      (Exchanged (lmScale a ha) (lmScale b hb) OnePoint.infty OnePoint.infty ↔
        ¬ (1 < ‖a‖ ↔ 1 < ‖b‖))) ∧
    (Kept (lmScale a ha) (lmScale b hb) (OnePoint.some 0) OnePoint.infty ↔ ¬ (1 < ‖a‖ ↔ 1 < ‖b‖)) ∧
      (Exchanged (lmScale a ha) (lmScale b hb) (OnePoint.some 0) OnePoint.infty ↔
        (1 < ‖a‖ ↔ 1 < ‖b‖)) := by
  obtain ⟨p1, p2, p3, p4⟩ := scale_ends_iff ha
  obtain ⟨q1, q2, q3, q4⟩ := scale_ends_iff hb
  unfold Kept Exchanged
  rw [p1, p2, p3, p4, q1, q2, q3, q4]
  have ea : ‖a‖ < 1 ↔ ¬ 1 < ‖a‖ := ⟨fun h => h.not_gt, fun h => (not_lt.1 h).lt_of_ne ha1⟩
  have eb : ‖b‖ < 1 ↔ ¬ 1 < ‖b‖ := ⟨fun h => h.not_gt, fun h => (not_lt.1 h).lt_of_ne hb1⟩
  rw [ea, eb]
  generalize (1 < ‖a‖) = P
  generalize (1 < ‖b‖) = Q
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- `Statement:` INVERSION, off norm 1: from `×a` to its inverse `×a⁻¹`, attracting and repelling are exchanged at `0`
    of `K` and at `∞`, and kept from `0` of `K` to `∞`; from `0` of `K` to `∞` of `×a` itself they are exchanged. -/
theorem scale_inverse {a : K} (ha : a ≠ 0) (ha1 : ‖a‖ ≠ 1) :
    Exchanged (lmScale a ha) (lmScale a⁻¹ (inv_ne_zero ha)) (OnePoint.some 0) (OnePoint.some 0) ∧
    Exchanged (lmScale a ha) (lmScale a⁻¹ (inv_ne_zero ha)) OnePoint.infty OnePoint.infty ∧
    Kept (lmScale a ha) (lmScale a⁻¹ (inv_ne_zero ha)) (OnePoint.some 0) OnePoint.infty ∧
    Exchanged (lmScale a ha) (lmScale a ha) (OnePoint.some 0) OnePoint.infty := by
  have hb : ‖a⁻¹‖ ≠ 1 := by rwa [norm_inv, ne_eq, inv_eq_one]
  have n : ¬ (1 < ‖a‖ ↔ 1 < ‖a⁻¹‖) := by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 ha)]
    rcases lt_or_gt_of_ne ha1 with k | k
    · exact fun h => k.not_gt (h.2 k)
    · exact fun h => k.not_gt (h.1 k)
  obtain ⟨⟨-, t1⟩, ⟨-, t2⟩, t3, -⟩ := scale_table ha (inv_ne_zero ha) ha1 hb
  exact ⟨t1.2 n, t2.2 n, t3.2 n, (scale_table ha ha ha1 ha1).2.2.2.2 Iff.rfl⟩

-- Statement: the third line above also holds at norm 1, by `conj_kept` along `onePointInv`.
example {a : K} (ha : a ≠ 0) :
    Kept (lmScale a ha) (lmScale a⁻¹ (inv_ne_zero ha)) (OnePoint.some 0) OnePoint.infty := by
  have := conj_kept onePointInvHomeo
    (lm_onePointInv_conj_scale a a⁻¹ ha (inv_ne_zero ha) (mul_inv_cancel₀ ha)) (OnePoint.some 0)
  rwa [show onePointInvHomeo (OnePoint.some (0 : K)) = OnePoint.infty from onePointInv_zero] at this

end Scale

theorem norm_two_q2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)

/-- `Statement:` doubling, `ℝ` to `ℚ_[2]`: exchanged from `0` to `0` and from `∞` to `∞`, kept from `0` of `ℝ` to
    `∞`. -/
theorem double_real_q2 :
    Exchanged (lmScale (2 : ℝ) two_ne_zero) (lmScale (2 : ℚ_[2]) two_ne_zero)
      (OnePoint.some 0) (OnePoint.some 0) ∧
    Exchanged (lmScale (2 : ℝ) two_ne_zero) (lmScale (2 : ℚ_[2]) two_ne_zero)
      OnePoint.infty OnePoint.infty ∧
    Kept (lmScale (2 : ℝ) two_ne_zero) (lmScale (2 : ℚ_[2]) two_ne_zero)
      (OnePoint.some 0) OnePoint.infty := by
  obtain ⟨⟨-, t1⟩, ⟨-, t2⟩, t3, -⟩ := scale_table (two_ne_zero (α := ℝ)) (two_ne_zero (α := ℚ_[2]))
    (by norm_num) (by rw [norm_two_q2]; norm_num)
  have n : ¬ (1 < ‖(2 : ℝ)‖ ↔ 1 < ‖(2 : ℚ_[2])‖) := by rw [norm_two_q2]; norm_num
  exact ⟨t1.2 n, t2.2 n, t3.2 n⟩

/-- `Statement:` doubling, `ℝ` to `ℚ_[3]`: neither kept nor exchanged at `0`. Over `ℝ` it repels; over `ℚ_[3]`, where
    2 has norm 1, it neither attracts nor repels. -/
theorem double_real_q3 :
    ¬ Kept (lmScale (2 : ℝ) two_ne_zero) (lmScale (2 : ℚ_[3]) two_ne_zero)
      (OnePoint.some 0) (OnePoint.some 0) ∧
    ¬ Exchanged (lmScale (2 : ℝ) two_ne_zero) (lmScale (2 : ℚ_[3]) two_ne_zero)
      (OnePoint.some 0) (OnePoint.some 0) := by
  have h2 : ‖(2 : ℚ_[3])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by norm_num)
  obtain ⟨-, p2, -, -⟩ := scale_ends_iff (two_ne_zero (α := ℝ))
  obtain ⟨q1, q2, -, -⟩ := scale_ends_iff (two_ne_zero (α := ℚ_[3]))
  unfold Kept Exchanged
  rw [p2, q1, q2, h2]
  norm_num

/-! ## § III. Adding one -/

/-- `Statement:` adding one on `OnePoint ℝ`: `∞` attracts forwards and backwards. -/
theorem real_addOne_attracts_both :
    IsAttractingFixedPt (addOne : OnePoint ℝ ≃ₜ OnePoint ℝ) OnePoint.infty ∧
      IsAttractingFixedPt (addOne : OnePoint ℝ ≃ₜ OnePoint ℝ).symm OnePoint.infty :=
  ⟨⟨rfl, Set.univ, univ_mem, fun x _ => (real_addOne_both_ways x).1⟩,
    ⟨rfl, Set.univ, univ_mem, fun x _ => (real_addOne_both_ways x).2⟩⟩

/-- `Statement:` adding one on `OnePoint ℚ_[p]`, every prime `p`: `∞` attracts neither forwards nor backwards. -/
theorem padic_addOne_not_attracts {p : ℕ} [Fact p.Prime] :
    ¬ IsAttractingFixedPt (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p]) OnePoint.infty ∧
      ¬ IsAttractingFixedPt (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p]).symm OnePoint.infty := by
  have key : ∀ U ∈ 𝓝 (OnePoint.infty : OnePoint ℚ_[p]), ∃ x : ℚ_[p], OnePoint.some x ∈ U := by
    intro U hU
    obtain ⟨y, hy, hne⟩ := (inferInstance :
      (𝓝[≠] (OnePoint.infty : OnePoint ℚ_[p])).NeBot).nonempty_of_mem (inter_mem_nhdsWithin _ hU)
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe x => exact ⟨x, hne⟩
  constructor
  · rintro ⟨-, U, hU, h⟩
    obtain ⟨x, hx⟩ := key U hU
    exact (padic_addOne_both_ways x).1.1 (h _ hx)
  · rintro ⟨-, U, hU, h⟩
    obtain ⟨x, hx⟩ := key U hU
    exact (padic_addOne_both_ways x).1.2 (h _ hx)

/-- `Statement:` adding one on `OnePoint ℚ_[p]`, every prime `p`: `∞` repels neither forwards nor backwards. -/
theorem padic_addOne_not_repels {p : ℕ} [Fact p.Prime] :
    ¬ IsRepellingFixedPt (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p]) OnePoint.infty ∧
      ¬ IsRepellingFixedPt (addOne : OnePoint ℚ_[p] ≃ₜ OnePoint ℚ_[p]).symm OnePoint.infty := by
  have key : ∀ U ∈ 𝓝 (OnePoint.infty : OnePoint ℚ_[p]), ∃ x : ℚ_[p], ∀ n : ℕ,
      OnePoint.some (x + n) ∈ U ∧ OnePoint.some (x - n) ∈ U := by
    intro U hU
    have h := OnePoint.tendsto_coe_infty hU
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, mem_map,
      hasBasis_cobounded_norm.mem_iff] at h
    obtain ⟨R, -, hR⟩ := h
    obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℚ_[p] (max R 1)
    refine ⟨x, fun n => ?_⟩
    have hn : ‖(n : ℚ_[p])‖ < ‖x‖ :=
      (by simpa using Padic.norm_int_le_one (p := p) (n : ℤ) : ‖(n : ℚ_[p])‖ ≤ 1).trans_lt
        ((le_max_right _ _).trans_lt hx)
    have hx' : R ≤ ‖x‖ := (le_max_left _ _).trans hx.le
    constructor <;> apply hR <;> rw [Set.mem_ofPred_eq]
    · rwa [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn.ne', max_eq_left hn.le]
    · rwa [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hn.ne'),
        norm_neg, max_eq_left hn.le]
  constructor
  · rintro ⟨-, U, hU, h⟩
    obtain ⟨x, hx⟩ := key U hU
    obtain ⟨n, hn⟩ := h _ (by simpa using (hx 0).1) (OnePoint.coe_ne_infty x)
    exact hn ((addOne_iterate_both x n).1 ▸ (hx n).1)
  · rintro ⟨-, U, hU, h⟩
    obtain ⟨x, hx⟩ := key U hU
    obtain ⟨n, hn⟩ := h _ (by simpa using (hx 0).1) (OnePoint.coe_ne_infty x)
    exact hn ((addOne_iterate_both x n).2 ▸ (hx n).2)

/-! ## § IV. One fraction, all charts: the exchange is forced -/

section Forced

/-- `Statement:` over a number field, if the product over the infinite places is above 1, some finite place has
    `w x < 1`. From Mathlib's product formula. -/
theorem finite_place_lt_one {K : Type*} [Field K] [NumberField K] {x : K}
    (h : 1 < ∏ w : InfinitePlace K, w x ^ w.mult) : ∃ w : FinitePlace K, w x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [InfinitePlace.mult_ne_zero])] at h
    exact absurd h (by norm_num)
  by_contra! hc
  have hf : 1 ≤ ∏ᶠ w : FinitePlace K, w x :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) hc
  have := prod_abs_eq_one hx
  nlinarith

/-- `Statement:` a fraction of size above 1 has norm below 1 at some prime. -/
theorem exists_padic_norm_lt_one {r : ℚ} (h : 1 < |r|) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ‖(r : ℚ_[p])‖ < 1 := by
  have hn : r.num.natAbs ≠ 1 := by
    intro h1
    have hd : (1 : ℚ) ≤ r.den := by exact_mod_cast r.pos
    have : |r| = 1 / r.den := by
      conv_lhs => rw [← Rat.num_div_den r]
      rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, h1]; simp
    rw [this, lt_div_iff₀ (by linarith)] at h
    linarith
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ⟨hp⟩, ?_⟩
  have hden : ‖((r.den : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact Nat.Coprime.coprime_dvd_left hdvd r.reduced
  have hnum : ‖((r.num : ℤ) : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_intCast_lt_one_iff]
    exact Int.natCast_dvd.2 hdvd
  have e : (r : ℚ_[p]) = (r.num : ℚ_[p]) / (r.den : ℚ_[p]) := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℚ_[p])) (Rat.num_div_den r).symm
  rw [e, norm_div, hden, div_one]; exact hnum

/-- `Statement:` a nonzero fraction of size below 1 has norm above 1 at some prime. -/
theorem exists_one_lt_padic_norm {r : ℚ} (h0 : r ≠ 0) (h : |r| < 1) :
    ∃ (p : ℕ) (_ : Fact p.Prime), 1 < ‖(r : ℚ_[p])‖ := by
  have hi : 1 < |r⁻¹| := by rw [abs_inv]; exact (one_lt_inv₀ (abs_pos.2 h0)).2 h
  obtain ⟨p, hp, hlt⟩ := exists_padic_norm_lt_one hi
  refine ⟨p, hp, ?_⟩
  have hr : (r : ℚ_[p]) ≠ 0 := by exact_mod_cast h0
  rw [Rat.cast_inv, norm_inv] at hlt
  exact (inv_lt_one₀ (norm_pos_iff.2 hr)).1 hlt

/-- `Statement:` for a nonzero fraction `r` with `|r| ≠ 1`, some prime `p` has attracting and repelling exchanged
    between `×r` over `ℝ` and `×r` over `ℚ_[p]`, at `0` and at `∞`. -/
theorem forced_exchange {r : ℚ} (h0 : r ≠ 0) (h1 : |r| ≠ 1) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      Exchanged (lmScale (r : ℝ) (Rat.cast_ne_zero.2 h0)) (lmScale (r : ℚ_[p]) (Rat.cast_ne_zero.2 h0))
        (OnePoint.some 0) (OnePoint.some 0) ∧
      Exchanged (lmScale (r : ℝ) (Rat.cast_ne_zero.2 h0)) (lmScale (r : ℚ_[p]) (Rat.cast_ne_zero.2 h0))
        OnePoint.infty OnePoint.infty := by
  have cast : ‖(r : ℝ)‖ = ((|r| : ℚ) : ℝ) := by rw [Real.norm_eq_abs, Rat.cast_abs]
  have hr : ‖(r : ℝ)‖ ≠ 1 := by rw [cast]; exact_mod_cast h1
  rcases lt_or_gt_of_ne h1 with h | h
  · obtain ⟨p, hp, hlt⟩ := exists_one_lt_padic_norm h0 h
    have k : ‖(r : ℝ)‖ < 1 := by rw [cast]; exact_mod_cast h
    obtain ⟨⟨-, t1⟩, ⟨-, t2⟩, -⟩ := scale_table (Rat.cast_ne_zero.2 h0) (Rat.cast_ne_zero.2 h0) hr hlt.ne'
    exact ⟨p, hp, t1.2 fun e => k.not_gt (e.2 hlt), t2.2 fun e => k.not_gt (e.2 hlt)⟩
  · obtain ⟨p, hp, hlt⟩ := exists_padic_norm_lt_one h
    have k : 1 < ‖(r : ℝ)‖ := by rw [cast]; exact_mod_cast h
    obtain ⟨⟨-, t1⟩, ⟨-, t2⟩, -⟩ := scale_table (Rat.cast_ne_zero.2 h0) (Rat.cast_ne_zero.2 h0) hr hlt.ne
    exact ⟨p, hp, t1.2 fun e => hlt.not_gt (e.1 k), t2.2 fun e => hlt.not_gt (e.1 k)⟩

-- Statement: CONTROL, "some prime" is not "every prime": `2/3` is below 1 in size over `ℝ` and over `ℚ_[2]`, and
-- above 1 over `ℚ_[3]`.
example : |(2 / 3 : ℚ)| < 1 ∧ ‖((2 / 3 : ℚ) : ℚ_[2])‖ < 1 ∧ 1 < ‖((2 / 3 : ℚ) : ℚ_[3])‖ := by
  have b : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by simpa using Padic.norm_p (p := 3)
  have c : ‖(3 : ℚ_[2])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).2 (by norm_num)
  have d : ‖(2 : ℚ_[3])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by norm_num)
  refine ⟨by norm_num [abs_of_pos], ?_, ?_⟩ <;> push_cast <;> rw [norm_div]
  · rw [norm_two_q2, c]; norm_num
  · rw [b, d]; norm_num

-- Statement: CONTROL, `|r| ≠ 1` is used: `-1` has norm 1 over `ℝ` and over every `ℚ_[p]`.
example (p : ℕ) [Fact p.Prime] : ‖((-1 : ℚ) : ℝ)‖ = 1 ∧ ‖((-1 : ℚ) : ℚ_[p])‖ = 1 := by simp

end Forced

/-! ## § V. The logarithm: a scaling as a constant step -/

/-- `Statement:` over `ℝ`, for `m ≠ 0` and `x ≠ 0`, `n` steps of `×m` add `n * log |m|` to `log |x|`; so for `|m| < 1`
    the size tends to 0 and its logarithm to `-∞`, and for `1 < |m|` both tend to `+∞`. -/
theorem real_log_step {m x : ℝ} (hm : m ≠ 0) (hx : x ≠ 0) :
    (∀ n : ℕ, Real.log |m ^ n * x| = n * Real.log |m| + Real.log |x|) ∧
    (|m| < 1 → Tendsto (fun n : ℕ => |m ^ n * x|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Real.log |m ^ n * x|) atTop atBot) ∧
    (1 < |m| → Tendsto (fun n : ℕ => |m ^ n * x|) atTop atTop ∧
      Tendsto (fun n : ℕ => Real.log |m ^ n * x|) atTop atTop) := by
  have st : ∀ n : ℕ, Real.log |m ^ n * x| = n * Real.log |m| + Real.log |x| := fun n => by
    rw [abs_mul, abs_pow, Real.log_mul (pow_ne_zero _ (abs_ne_zero.2 hm)) (abs_ne_zero.2 hx),
      Real.log_pow]
  refine ⟨st, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · simpa [abs_mul, abs_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg m) h).mul_const |x|
  · simp_rw [st]
    exact tendsto_atBot_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (Real.log_neg (abs_pos.2 hm) h))
  · simpa [abs_mul, abs_pow] using
      (tendsto_pow_atTop_atTop_of_one_lt h).atTop_mul_const (abs_pos.2 hx)
  · simp_rw [st]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos h))

/-- `Statement:` INVERSION: on `[0, ∞]`, Mathlib's `ENNReal.log` sends `0`, `1`, `∞` to `-∞`, `0`, `+∞` and `x⁻¹` to
    `-log x`; `1` is the only `x` with `x⁻¹ = x`. -/
theorem log_ends :
    ENNReal.log 0 = ⊥ ∧ ENNReal.log 1 = 0 ∧ ENNReal.log ⊤ = ⊤ ∧
      (∀ x : ENNReal, ENNReal.log x⁻¹ = -ENNReal.log x) ∧ ∀ x : ENNReal, x⁻¹ = x ↔ x = 1 := by
  refine ⟨ENNReal.log_zero, ENNReal.log_one, ENNReal.log_top, fun _ => ENNReal.log_inv, fun x => ?_⟩
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd (h ▸ ENNReal.one_lt_inv.2 hx) hx.not_gt
  · exact hx
  · exact absurd (h ▸ ENNReal.inv_lt_one.2 hx) hx.not_gt

/-- `Statement:` CARRIER: the multipliers of norm 1 form an open set in `ℚ_[p]`, every prime `p`, and not in `ℝ`. -/
theorem norm_one_open_padic_not_real (p : ℕ) [Fact p.Prime] :
    IsOpen {m : ℚ_[p] | ‖m‖ = 1} ∧ ¬ IsOpen {m : ℝ | ‖m‖ = 1} := by
  constructor
  · have h := IsUltrametricDist.isOpen_sphere (0 : ℚ_[p]) one_ne_zero
    convert h using 1
    ext m; simp
  · intro h
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h 1 (by simp)
    have := hb (show 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
    rw [Set.mem_ofPred_eq, Real.norm_of_nonneg (by linarith)] at this
    linarith

/-! ## § VI. The Beverton-Holt map: a scaling through `d ↦ 1 / (1 + d)` -/

section Setting
variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- The coordinate `d ↦ 1 / (1 + d)` on `OnePoint K`: add one, then invert. -/
noncomputable def settingView : OnePoint K ≃ₜ OnePoint K :=
  (Homeomorph.onePointCongr (Homeomorph.addRight (1 : K))).trans onePointInvHomeo

theorem settingView_some (d : K) :
    settingView (OnePoint.some d) = onePointInv (OnePoint.some (d + 1)) := rfl

/-- `Statement:` `settingView` sends `0`, `∞`, `-1` to `1`, `0`, `∞`. -/
theorem settingView_ends : settingView (OnePoint.some (0 : K)) = OnePoint.some 1 ∧
    settingView (OnePoint.infty : OnePoint K) = OnePoint.some 0 ∧
    settingView (OnePoint.some (-1 : K)) = OnePoint.infty := by
  refine ⟨?_, rfl, ?_⟩
  · rw [settingView_some, zero_add, onePointInv_coe_ne one_ne_zero, inv_one]
  · rw [settingView_some, neg_add_cancel, onePointInv_zero]

/-- `×c` seen through `settingView`. -/
noncomputable def settingStep (c : K) (hc : c ≠ 0) : OnePoint K ≃ₜ OnePoint K :=
  (settingView.symm.trans (lmScale c hc)).trans settingView

theorem settingStep_conj (c : K) (hc : c ≠ 0) (x : OnePoint K) :
    settingView (lmScale c hc x) = settingStep c hc (settingView x) := by simp [settingStep]

/-- `Statement:` where `c + (1 - c) * s ≠ 0`, `settingStep c` sends `s` to `s / (c + (1 - c) * s)`, which is the
    Beverton-Holt map `ν * s / (1 + (ν - 1) * s)`, capacity 1, with growth rate `ν = c⁻¹`; it sends `∞` to
    `1 / (1 - c)` for `c ≠ 1`. -/
theorem settingStep_formula {c : K} (hc : c ≠ 0) :
    (∀ s : K, c + (1 - c) * s ≠ 0 →
      settingStep c hc (OnePoint.some s) = OnePoint.some (s / (c + (1 - c) * s)) ∧
      s / (c + (1 - c) * s) = c⁻¹ * s / (1 + (c⁻¹ - 1) * s)) ∧
    (c ≠ 1 → settingStep c hc OnePoint.infty = OnePoint.some (1 - c)⁻¹) := by
  refine ⟨fun s h => ⟨?_, ?_⟩, fun h1 => ?_⟩
  · by_cases hs : s = 0
    · subst hs
      rw [← settingView_ends.2.1, ← settingStep_conj, lm_scale_infty, settingView_ends.2.1, zero_div]
    · have hE : settingView (OnePoint.some (s⁻¹ - 1)) = OnePoint.some s := by
        rw [settingView_some, sub_add_cancel, onePointInv_coe_ne (inv_ne_zero hs), inv_inv]
      have hk : c * (s⁻¹ - 1) + 1 = (c + (1 - c) * s) / s := by field_simp; ring
      rw [← hE, ← settingStep_conj, lm_scale_some, settingView_some, hk,
        onePointInv_coe_ne (div_ne_zero h hs), inv_div]
  · have : 1 + (c⁻¹ - 1) * s = c⁻¹ * (c + (1 - c) * s) := by field_simp
    rw [this, mul_div_mul_left _ _ (inv_ne_zero hc)]
  · have e : c * (-1) + 1 = 1 - c := by ring
    rw [← (settingView_ends (K := K)).2.2, ← settingStep_conj, lm_scale_some, settingView_some, e,
      onePointInv_coe_ne (sub_ne_zero.2 (Ne.symm h1))]

/-- `Statement:` for `c ≠ 0`: if `c ≠ 1`, `settingStep c` fixes exactly `1` and `0` of `K`; for `c = 1` too, `1`
    attracts iff `‖c‖ < 1` and repels iff `1 < ‖c‖`, and `0` of `K` the reverse. So `1` has the role `0` has for `×c`, and `0` the role of `∞`. -/
theorem settingStep_ends_iff {c : K} (hc : c ≠ 0) :
    (c ≠ 1 → ∀ s, IsFixedPt (settingStep c hc) s ↔ s = OnePoint.some 1 ∨ s = OnePoint.some 0) ∧
    (IsAttractingFixedPt (settingStep c hc) (OnePoint.some 1) ↔ ‖c‖ < 1) ∧
    (IsRepellingFixedPt (settingStep c hc) (OnePoint.some 1) ↔ 1 < ‖c‖) ∧
    (IsAttractingFixedPt (settingStep c hc) (OnePoint.some 0) ↔ 1 < ‖c‖) ∧
    (IsRepellingFixedPt (settingStep c hc) (OnePoint.some 0) ↔ ‖c‖ < 1) := by
  obtain ⟨p1, p2, p3, p4⟩ := scale_ends_iff hc
  have hj := settingStep_conj c hc
  refine ⟨fun hc1 s => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := settingView.surjective s
    rw [IsFixedPt, ← hj, settingView.injective.eq_iff, ← settingView_ends.1,
      ← (settingView_ends (K := K)).2.1, settingView.injective.eq_iff, settingView.injective.eq_iff]
    exact (scale_three_cases hc hc1).1 x
  · rw [← settingView_ends.1, ← (settingView_ends (K := K)).2.1]
    exact ⟨(attracting_conj_iff _ hj _).trans p1, (repelling_conj_iff _ hj _).trans p2,
      (attracting_conj_iff _ hj _).trans p3, (repelling_conj_iff _ hj _).trans p4⟩

/-- `Statement:` if the distance of `K` is ultrametric and `‖c‖ < 1`, then from every start other than `0` of `K` the
    orbit of `settingStep c` is in `K` with norm exactly 1 from some step on. -/
theorem settingStep_norm_one [IsUltrametricDist K] {c : K} (hc : c ≠ 0) (h1 : ‖c‖ < 1) {s : OnePoint K}
    (hs : s ≠ OnePoint.some 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : K, (settingStep c hc)^[n] s = OnePoint.some y ∧ ‖y‖ = 1 := by
  obtain ⟨x, rfl⟩ := settingView.surjective s
  induction x using OnePoint.rec with
  | infty => exact absurd settingView_ends.2.1 hs
  | coe d =>
    have ht : Tendsto (fun n : ℕ => c ^ n * d) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).mul_const d
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht 1 one_pos
    refine ⟨N, fun n hn => ⟨(c ^ n * d + 1)⁻¹, ?_⟩⟩
    have h := hN n hn
    rw [dist_zero_right] at h
    have h2 : ‖c ^ n * d + 1‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne), norm_one,
        max_eq_right h.le]
    have hsem : Semiconj settingView (lmScale c hc) (settingStep c hc) := settingStep_conj c hc
    refine ⟨?_, by rw [norm_inv, h2, inv_one]⟩
    rw [← hsem.iterate_right n _, lm_scale_iterate_some, settingView_some,
      onePointInv_coe_ne (norm_pos_iff.1 (by rw [h2]; exact one_pos))]

end Setting

/-- `Statement:` CARRIER: for `c = 2`, `1` repels and `0` attracts over `ℝ`; `1` attracts and `0` repels over
    `ℚ_[2]`. -/
theorem settingStep_two_charts :
    (IsRepellingFixedPt (settingStep (2 : ℝ) two_ne_zero) (OnePoint.some 1) ∧
      IsAttractingFixedPt (settingStep (2 : ℝ) two_ne_zero) (OnePoint.some 0)) ∧
    IsAttractingFixedPt (settingStep (2 : ℚ_[2]) two_ne_zero) (OnePoint.some 1) ∧
      IsRepellingFixedPt (settingStep (2 : ℚ_[2]) two_ne_zero) (OnePoint.some 0) := by
  obtain ⟨-, -, r1, r0, -⟩ := settingStep_ends_iff (two_ne_zero (α := ℝ))
  obtain ⟨-, q1, -, -, q0⟩ := settingStep_ends_iff (two_ne_zero (α := ℚ_[2]))
  have h : ‖(2 : ℚ_[2])‖ < 1 := by rw [norm_two_q2]; norm_num
  exact ⟨⟨r1.2 (by norm_num), r0.2 (by norm_num)⟩, q1.2 h, q0.2 h⟩

/-- `Statement:` the case `c = 2` over `ℚ_[2]` of `settingStep_norm_one`. -/
theorem q2_settingStep_norm_one {s : OnePoint ℚ_[2]} (hs : s ≠ OnePoint.some 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : ℚ_[2],
      (settingStep (2 : ℚ_[2]) two_ne_zero)^[n] s = OnePoint.some y ∧ ‖y‖ = 1 :=
  settingStep_norm_one two_ne_zero (by rw [norm_two_q2]; norm_num) hs

end ZeroParadox.ScaleTrades

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.ScaleTrades
#print axioms Kept
#print axioms Exchanged
#print axioms conj_kept
#print axioms not_both
#print axioms exchanged_no_conj
#print axioms scale_ends_iff
#print axioms scale_table
#print axioms scale_inverse
#print axioms norm_two_q2
#print axioms double_real_q2
#print axioms double_real_q3
#print axioms real_addOne_attracts_both
#print axioms padic_addOne_not_attracts
#print axioms padic_addOne_not_repels
#print axioms finite_place_lt_one
#print axioms exists_padic_norm_lt_one
#print axioms exists_one_lt_padic_norm
#print axioms forced_exchange
#print axioms real_log_step
#print axioms log_ends
#print axioms norm_one_open_padic_not_real
#print axioms settingView
#print axioms settingView_some
#print axioms settingView_ends
#print axioms settingStep
#print axioms settingStep_conj
#print axioms settingStep_formula
#print axioms settingStep_ends_iff
#print axioms settingStep_norm_one
#print axioms settingStep_two_charts
#print axioms q2_settingStep_norm_one
end PurityCheck
