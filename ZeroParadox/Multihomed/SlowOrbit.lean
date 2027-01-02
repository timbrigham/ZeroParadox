-- how slowly an orbit in `ℚ_[p]` can tend to a fixed point: geometrically if the map has a derivative there; not with norm at least `c / (n + 1)` at every step, `c > 0`, if the norm of the image depends only on the norm; and an explicit homeomorphism of `ℚ_[p]`, for every prime `p`, whose orbit of 1 tends to `0` with norm between `1 / (n + 1)` and `p / (n + 1)`; the control over `ℝ`; credits in `SlowOrbit.md`.
import ZeroParadox.Multihomed.ContractingMultiplierConj
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic

/-!
# How slowly an orbit in `ℚ_[p]` tends to a fixed point

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Two conditions under which the orbit cannot be as slow as `c / (n + 1)`, and a homeomorphism with an
orbit that is. Scope, sources, search: `SlowOrbit.md`.
-/

set_option maxHeartbeats 400000

open Filter Topology ZeroParadox.UnitMultiplierConj ZeroParadox.ContractingMultiplierConj

namespace ZeroParadox.SlowOrbit

/-! ## § I. A derivative at the fixed point -/

section Derivative
variable {K : Type*} [NontriviallyNormedField K]


/-- `Statement:` if `f 0 = 0` and `f` has derivative `d` at `0`, then `‖f x - d * x‖ ≤ ε * ‖x‖` near `0`, for every `ε > 0`. -/
theorem near_fixed {f : K → K} {d : K} (hf0 : f 0 = 0) (hd : HasDerivAt f d 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : K), ‖f x - d * x‖ ≤ ε * ‖x‖ := by
  filter_upwards [(hasDerivAt_iff_isLittleO.1 hd).def hε] with x hx
  simpa [hf0, mul_comm] using hx

/-- `Statement:` in any nontrivially normed field: if `‖x‖ ≤ ‖f x‖` near `0`, an orbit of `f` that tends to `0` reaches `0`. -/
theorem reaches_zero_of_norm_le {f : K → K} (hf : ∀ᶠ x in 𝓝 (0 : K), ‖x‖ ≤ ‖f x‖) {z : K}
    (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) : ∃ N : ℕ, f^[N] z = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually hf)
  have hmono : ∀ k, ‖f^[N] z‖ ≤ ‖f^[N + k] z‖ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans (hN _ (Nat.le_add_right _ _))
  have hl : Tendsto (fun k => ‖f^[N + k] z‖) atTop (𝓝 0) := by
    have hn0 : Tendsto (fun n => ‖f^[n] z‖) atTop (𝓝 0) := by simpa using h0.norm
    exact hn0.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k N) tendsto_id)
  exact ⟨N, norm_le_zero_iff.1 (ge_of_tendsto' hl hmono)⟩

/-- `Statement:` in any nontrivially normed field: if `f` has a derivative of norm above 1 at `0`, an orbit that tends
    to `0` reaches `0`. That `f 0 = 0` follows, by continuity at `0`. -/
theorem reaches_zero_of_one_lt {f : K → K} {d : K} (hd : HasDerivAt f d 0) (h1 : 1 < ‖d‖) {z : K}
    (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) : ∃ N : ℕ, f^[N] z = 0 := by
  have hf0 : f 0 = 0 := isFixedPt_of_tendsto_iterate h0 hd.continuousAt
  refine reaches_zero_of_norm_le ?_ h0
  filter_upwards [near_fixed hf0 hd (ε := ‖d‖ - 1) (by linarith)] with x hx
  have := norm_sub_norm_le (d * x) (d * x - f x)
  rw [sub_sub_cancel, norm_sub_rev, norm_mul] at this
  linarith

/-- `Statement:` with ultrametric distance the same holds for a derivative of norm at least 1. -/
theorem reaches_zero_of_one_le [IsUltrametricDist K] {f : K → K} {d : K} (hd : HasDerivAt f d 0) (h1 : 1 ≤ ‖d‖)
    {z : K} (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) : ∃ N : ℕ, f^[N] z = 0 := by
  have hf0 : f 0 = 0 := isFixedPt_of_tendsto_iterate h0 hd.continuousAt
  refine reaches_zero_of_norm_le ?_ h0
  filter_upwards [near_fixed hf0 hd (ε := 1 / 2) (by norm_num)] with x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact norm_nonneg _
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h3 : ‖x‖ ≤ ‖d * x‖ := by rw [norm_mul]; exact le_mul_of_one_le_left hx0.le h1
  have h4 : ‖f x - d * x‖ < ‖d * x‖ := by linarith
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h4.ne
  rw [sub_add_cancel, max_eq_right h4.le] at this
  rw [this]; exact h3

/-- `Statement:` for `0 < r < 1` and terms at least `0`: a bound `r ^ k * u N` on the term `k` steps after `N` gives a bound `C * r ^ n` on every term. -/
theorem geometric_of_eventually {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {N : ℕ}
    (hN : ∀ k, u (N + k) ≤ r ^ k * u N) : ∃ C : ℝ, ∀ n : ℕ, u n ≤ C * r ^ n := by
  refine ⟨(∑ i ∈ Finset.range (N + 1), u i) * (r ^ N)⁻¹, fun n => ?_⟩
  have hs : ∀ i ≤ N, u i ≤ ∑ i ∈ Finset.range (N + 1), u i := fun i hi =>
    Finset.single_le_sum (f := u) (fun i _ => hu i) (Finset.mem_range.2 (by omega))
  have hS : 0 ≤ ∑ i ∈ Finset.range (N + 1), u i := (hu 0).trans (hs 0 (Nat.zero_le _))
  rcases le_total n N with hn | hn
  · refine (hs n hn).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hS ?_
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    exact pow_le_pow_of_le_one hr0.le hr1.le hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc u (N + k) ≤ r ^ k * u N := hN k
      _ ≤ r ^ k * ∑ i ∈ Finset.range (N + 1), u i := by gcongr; exact hs N le_rfl
      _ = _ := by rw [pow_add]; field_simp

/-- `Statement:` an orbit that reaches the fixed point `0` has norm at most `C * r ^ n` for some `C` and some `0 < r < 1`; the proof takes `r = 1 / 2`. -/
theorem geometric_of_reaches {f : K → K} (hf0 : f 0 = 0) {z : K} (h : ∃ N : ℕ, f^[N] z = 0) :
    ∃ r < (1 : ℝ), 0 < r ∧ ∃ C : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ C * r ^ n := by
  obtain ⟨N, hz⟩ := h
  refine ⟨1 / 2, by norm_num, by norm_num, geometric_of_eventually (N := N) (fun _ => norm_nonneg _) (by norm_num)
    (by norm_num) fun k => ?_⟩
  rw [add_comm, Function.iterate_add_apply, hz, Function.iterate_fixed hf0, norm_zero, mul_zero]

/-- `Statement:` in any nontrivially normed field: if `f` has a derivative of norm below 1 at `0`, an orbit that tends
    to `0` has norm at most `C * r ^ n` for some `C` and some `0 < r < 1`. -/
theorem geometric_of_norm_lt_one {f : K → K} {d : K} (hd : HasDerivAt f d 0) (h1 : ‖d‖ < 1) {z : K}
    (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) :
    ∃ r < (1 : ℝ), 0 < r ∧ ∃ C : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ C * r ^ n := by
  have hf0 : f 0 = 0 := isFixedPt_of_tendsto_iterate h0 hd.continuousAt
  have hd0 := norm_nonneg d
  have hr0 : 0 < (1 + ‖d‖) / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (near_fixed hf0 hd (ε := (1 - ‖d‖) / 2) (by linarith)))
  refine ⟨(1 + ‖d‖) / 2, by linarith, hr0, geometric_of_eventually (N := N) (fun _ => norm_nonneg _) hr0
    (by linarith) fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := hN (N + k) (Nat.le_add_right _ _)
    rw [← add_assoc, Function.iterate_succ_apply']
    set x := f^[N + k] z
    have h3 : ‖f x‖ ≤ ‖f x - d * x‖ + ‖d * x‖ := by simpa using norm_add_le (f x - d * x) (d * x)
    rw [norm_mul] at h3
    calc ‖f x‖ ≤ (1 + ‖d‖) / 2 * ‖x‖ := by linarith
      _ ≤ (1 + ‖d‖) / 2 * (((1 + ‖d‖) / 2) ^ k * ‖f^[N] z‖) := by gcongr
      _ = _ := by ring

/-- `Statement:` in any nontrivially normed field, `ℝ` included: the same bound if the norm of the derivative at `0`
    is not 1. -/
theorem geometric_of_norm_ne_one {f : K → K} {d : K} (hd : HasDerivAt f d 0) (h1 : ‖d‖ ≠ 1) {z : K}
    (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) :
    ∃ r < (1 : ℝ), 0 < r ∧ ∃ C : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ C * r ^ n := by
  rcases lt_or_gt_of_ne h1 with h | h
  · exact geometric_of_norm_lt_one hd h h0
  · exact geometric_of_reaches (isFixedPt_of_tendsto_iterate h0 hd.continuousAt) (reaches_zero_of_one_lt hd h h0)

/-- `Statement:` with ultrametric distance the bound holds for every derivative: if `f` has a derivative at `0` and the
    orbit of `z` tends to `0`, then `‖f^[n] z‖ ≤ C * r ^ n` for some `C` and some `0 < r < 1`. -/
theorem geometric_of_hasDerivAt [IsUltrametricDist K] {f : K → K} {d : K} (hd : HasDerivAt f d 0) {z : K}
    (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) :
    ∃ r < (1 : ℝ), 0 < r ∧ ∃ C : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ C * r ^ n := by
  rcases lt_or_ge ‖d‖ 1 with h | h
  · exact geometric_of_norm_lt_one hd h h0
  · exact geometric_of_reaches (isFixedPt_of_tendsto_iterate h0 hd.continuousAt) (reaches_zero_of_one_le hd h h0)

/-- `Statement:` a sequence below `C * r ^ n`, with `0 < r < 1`, is not above `c / (n + 1)` at every `n`, for any `c > 0`. -/
theorem not_slow_of_geometric {u : ℕ → ℝ} {r C c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : ∀ n : ℕ, u n ≤ C * r ^ n)
    (hc : 0 < c) : ¬ ∀ n : ℕ, c / ((n : ℝ) + 1) ≤ u n := by
  intro H
  have hb : ∀ n : ℕ, c ≤ C * ((n : ℝ) * r ^ n + r ^ n) := by
    intro n
    have := (H n).trans (hC n)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hl : Tendsto (fun n : ℕ => C * ((n : ℝ) * r ^ n + r ^ n)) atTop (𝓝 0) := by
    simpa using ((tendsto_self_mul_const_pow_of_lt_one hr0.le hr1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)).const_mul C
  exact absurd (ge_of_tendsto' hl hb) (not_le.2 hc)

/-- `Statement:` so with ultrametric distance a map differentiable at `0` has no orbit that tends to `0`
    with norm at least `c / (n + 1)` at every step, for any `c > 0`. -/
theorem not_slow_of_differentiableAt [IsUltrametricDist K] {f : K → K}
    (hd : DifferentiableAt K f 0) {z : K} (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ n : ℕ, c / ((n : ℝ) + 1) ≤ ‖f^[n] z‖ := by
  obtain ⟨r, hr1, hr0, C, hC⟩ := geometric_of_hasDerivAt hd.hasDerivAt h0
  exact not_slow_of_geometric hr0 hr1 hC hc

/-- `Statement:` CONTROL: over `ℝ`, `x ↦ x / (1 + x)` has derivative 1 at `0`, and its orbit of 1 is `1 / (n + 1)`. -/
theorem real_orbit : HasDerivAt (fun x : ℝ => x / (1 + x)) 1 0 ∧
    ∀ n : ℕ, (fun x : ℝ => x / (1 + x))^[n] 1 = 1 / ((n : ℝ) + 1) := by
  constructor
  · have : HasDerivAt (fun x : ℝ => x / (1 + x)) ((1 * (1 + 0) - 0 * 1) / (1 + 0) ^ 2) 0 :=
      (hasDerivAt_id' (0 : ℝ)).div ((hasDerivAt_id' (0 : ℝ)).const_add 1) (by norm_num)
    convert this using 1; norm_num
  · intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; field_simp

end Derivative

/-! ## § II. A norm that depends only on the norm -/

/-- `Statement:` if `‖f x‖` depends only on `‖x‖`, no orbit of `f` in `ℚ_[p]` tends to `0` with norm at least
    `c / (n + 1)` at every step, for any `c > 0`. -/
theorem not_slow_of_norm_rule {p : ℕ} [Fact p.Prime] {f : ℚ_[p] → ℚ_[p]} {s : ℝ → ℝ} (hf : ∀ x, ‖f x‖ = s ‖x‖) (z : ℚ_[p])
    (h0 : Tendsto (fun n => f^[n] z) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ n : ℕ, c / (n + 1) ≤ ‖f^[n] z‖ := by
  intro H
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpos : ∀ n : ℕ, 0 < ‖f^[n] z‖ := fun n => lt_of_lt_of_le (by positivity) (H n)
  have hn0 : Tendsto (fun n => ‖f^[n] z‖) atTop (𝓝 0) := by simpa using h0.norm
  have hshift : ∀ i j : ℕ, ‖f^[i] z‖ = ‖f^[j] z‖ → ∀ k, ‖f^[k + i] z‖ = ‖f^[k + j] z‖ := by
    intro i j h k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply', hf, hf, ih]
  have key : ∀ i d : ℕ, 0 < d → ‖f^[i] z‖ ≠ ‖f^[i + d] z‖ := by
    intro i d hd h
    have hper : ∀ k : ℕ, ‖f^[i + k * d] z‖ = ‖f^[i] z‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hshift i (i + d) h (k * d)
        rw [show i + (k + 1) * d = k * d + (i + d) by ring, ← this, add_comm, ih]
    have ht : Tendsto (fun k : ℕ => i + k * d) atTop atTop :=
      tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hd).trans (Nat.le_add_left _ _)) tendsto_id
    have h2 := hn0.comp ht
    have h3 : (fun k : ℕ => ‖f^[i + k * d] z‖) = fun _ => ‖f^[i] z‖ := funext hper
    have h4 : Tendsto (fun _ : ℕ => ‖f^[i] z‖) atTop (𝓝 0) := by rw [← h3]; exact h2
    exact (hpos i).ne (tendsto_nhds_unique h4 tendsto_const_nhds)
  let v : ℕ → ℤ := fun n => (f^[n] z).valuation
  have hv : ∀ n, ‖f^[n] z‖ = (p : ℝ) ^ (-v n) := fun n =>
    Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.1 (hpos n))
  have hinj : Function.Injective v := by
    intro i j h
    have h' : ‖f^[i] z‖ = ‖f^[j] z‖ := by rw [hv, hv, h]
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact absurd h' (by simpa [add_assoc] using key i (d + 1) (Nat.succ_pos d))
    · exact hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact absurd h'.symm (by simpa [add_assoc] using key j (d + 1) (Nat.succ_pos d))
  obtain ⟨B, hB⟩ := hn0.bddAbove_range
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ n, m ≤ v n := by
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt B hp1
    refine ⟨-(q : ℤ), fun n => ?_⟩
    have h1 : (p : ℝ) ^ (-v n) < (p : ℝ) ^ (q : ℤ) := by
      rw [← hv, zpow_natCast]; exact (hB ⟨n, rfl⟩).trans_lt hq
    have := (zpow_lt_zpow_iff_right₀ hp1).1 h1
    omega
  have big : ∀ N : ℕ, ∃ k ≤ N, m + N ≤ v k := by
    intro N
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.range (N + 1)).image v ⊆ Finset.Ico m (m + N) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Ico.2 ⟨hm k, hcon k (by simpa [Nat.lt_succ_iff] using hk)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Int.card_Ico] at this
    omega
  have bound : ∀ N : ℕ, c * (p : ℝ) ^ m ≤ ((N : ℝ) + 1) / (p : ℝ) ^ N := by
    intro N
    obtain ⟨k, hk, hkv⟩ := big N
    have h1 : c / ((N : ℝ) + 1) ≤ c / (k + 1) := by
      have : (k : ℝ) ≤ N := by exact_mod_cast hk
      gcongr
    have h2 : (p : ℝ) ^ (-v k) ≤ (p : ℝ) ^ (-(m + N : ℤ)) := zpow_le_zpow_right₀ hp1.le (by omega)
    have h3 := (h1.trans (H k)).trans ((hv k).le.trans h2)
    rw [zpow_neg, zpow_add₀ hp0.ne', zpow_natCast, div_le_iff₀ (by positivity)] at h3
    rw [le_div_iff₀ (by positivity)]
    have hq : 0 < (p : ℝ) ^ m * (p : ℝ) ^ N := by positivity
    have := mul_le_mul_of_nonneg_right h3 hq.le
    rw [show ((p : ℝ) ^ m * (p : ℝ) ^ N)⁻¹ * ((N : ℝ) + 1) * ((p : ℝ) ^ m * (p : ℝ) ^ N) = (N : ℝ) + 1 by
      field_simp] at this
    linarith
  have lim : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (p : ℝ) ^ N) atTop (𝓝 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 hp1
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 hp1
    simpa [add_div] using a.add b
  have := ge_of_tendsto' lim bound
  have : 0 < c * (p : ℝ) ^ m := by positivity
  linarith

/-! ## § III. A homeomorphism with a slow orbit -/

section Slow
variable (p : ℕ) [hF : Fact p.Prime]


/-- The integer `-(1 + p ^ 2)`. -/
def tI : ℤ := -(1 + (p : ℤ) ^ 2)

/-- `Statement:` `-(1 + p ^ 2)` has norm 1 in `ℤ_[p]`. -/
theorem norm_tI : ‖((tI p : ℤ) : ℤ_[p])‖ = 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hF.out.one_lt
  have h : ‖(p : ℤ_[p]) ^ 2‖ < 1 := by
    rw [norm_pow, PadicInt.norm_p]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) two_ne_zero
  have : ((tI p : ℤ) : ℤ_[p]) = -(1 + (p : ℤ_[p]) ^ 2) := by simp [tI]
  rw [this, norm_neg, PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact h.ne'), norm_one, max_eq_left h.le]

/-- `-(1 + p ^ 2)` as a unit of `ℤ_[p]`. -/
noncomputable def t : ℤ_[p]ˣ := (PadicInt.isUnit_iff.2 (norm_tI p)).unit

/-- `Statement:` the value of `t p`. -/
theorem t_val : ((t p : ℤ_[p]ˣ) : ℤ_[p]) = ((tI p : ℤ) : ℤ_[p]) := rfl

/-- The exact power of `p` in `t ^ 2 - 1`. -/
noncomputable def e : ℕ := multiplicity (p : ℤ) (tI p ^ 2 - 1)

omit hF in
/-- `Statement:` `t ^ 2 - 1 = p ^ 2 * (p ^ 2 + 2)`. -/
theorem sq_sub : tI p ^ 2 - 1 = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 + 2) := by simp only [tI]; ring

omit hF in
/-- `Statement:` `p` divides `t ^ 2 - 1`. -/
theorem p_dvd : (p : ℤ) ∣ tI p ^ 2 - 1 := by
  rw [sq_sub]; exact Dvd.intro _ (by ring : (p : ℤ) * (p * ((p : ℤ) ^ 2 + 2)) = _)

/-- `Statement:` `p` does not divide `t ^ 2`. -/
theorem not_dvd : ¬ (p : ℤ) ∣ tI p ^ 2 := by
  intro h
  have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub h (p_dvd p)
  exact hF.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)

/-- `Statement:` lifting the exponent: the power of `p` in `(t ^ 2) ^ m - 1` is `e p` plus the power of `p` in `m`. -/
theorem emultiplicity_tI (m : ℕ) : emultiplicity (p : ℤ) ((tI p ^ 2) ^ m - 1) =
    emultiplicity (p : ℤ) (tI p ^ 2 - 1) + emultiplicity p m := by
  have hP := hF.out
  rcases hP.eq_two_or_odd' with h2 | h2
  · subst h2
    have := Int.two_pow_sub_pow' (x := tI 2 ^ 2) (y := 1) m (by rw [sq_sub]; norm_num) (by exact_mod_cast not_dvd 2)
    rw [one_pow] at this
    have h3 := Int.natCast_emultiplicity 2 m
    push_cast at h3 this ⊢
    rw [this, h3]
  · have := Int.emultiplicity_pow_sub_pow (p := p) hP h2 (x := tI p ^ 2) (y := 1) (p_dvd p) (not_dvd p) m
    rwa [one_pow] at this

/-- `Statement:` the same as a divisibility. -/
theorem dvd_iff (N m : ℕ) : (p : ℤ) ^ (N + e p) ∣ (tI p ^ 2) ^ m - 1 ↔ p ^ N ∣ m := by
  have hP := hF.out
  have hne : tI p ^ 2 - 1 ≠ 0 := by
    rw [sq_sub]; have : (0 : ℤ) < p := by exact_mod_cast hP.pos
    positivity
  have hf : FiniteMultiplicity (p : ℤ) (tI p ^ 2 - 1) :=
    Int.finiteMultiplicity_iff.2 ⟨by simpa using hP.one_lt.ne', hne⟩
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, emultiplicity_tI, hf.emultiplicity_eq_multiplicity]
  show ((N + e p : ℕ) : ℕ∞) ≤ (e p : ℕ∞) + _ ↔ _
  rw [Nat.cast_add, add_comm]
  exact ENat.add_le_add_iff_left (ENat.natCast_ne_top _)

/-- `Statement:` `p ^ (N + e p)` divides `(t ^ 2) ^ a - (t ^ 2) ^ b` iff `p ^ N` divides `a - b`, for `b ≤ a`. -/
theorem dvd_sub_iff (N : ℕ) {a b : ℕ} (hab : b ≤ a) :
    (p : ℤ) ^ (N + e p) ∣ (tI p ^ 2) ^ a - (tI p ^ 2) ^ b ↔ p ^ N ∣ a - b := by
  have : (tI p ^ 2) ^ a - (tI p ^ 2) ^ b = (tI p ^ 2) ^ b * ((tI p ^ 2) ^ (a - b) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab, mul_one]
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hF.out
  have hc : IsCoprime ((p : ℤ) ^ (N + e p)) ((tI p ^ 2) ^ b) :=
    ((hP.coprime_iff_not_dvd).2 (not_dvd p)).pow
  rw [this, ← dvd_iff]
  exact ⟨hc.dvd_of_dvd_mul_left, fun h => h.mul_left _⟩

/-- For `k ≥ 0`: the square of `t * u` is within `p ^ (-(k + 2 + e p))` of `(t ^ 2) ^ (p ^ (k + 1))`. -/
def SwapAt (k : ℤ) (u : ℤ_[p]ˣ) : Prop :=
  0 ≤ k ∧ ‖(((t p * u : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 - (((tI p ^ 2) ^ p ^ (k.toNat + 1) : ℤ) : ℤ_[p]))‖
    ≤ (p : ℝ) ^ (-((k.toNat + 2 + e p : ℕ) : ℤ))

/-- `Statement:` `SwapAt` does not hold at `k` and at `k + 1` for one `u`. -/
theorem swap_disj (k : ℤ) (u : ℤ_[p]ˣ) (h : SwapAt p k u) : ¬ SwapAt p (k + 1) u := by
  rintro ⟨-, h2⟩
  obtain ⟨hk, h1⟩ := h
  have hP := hF.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hP.one_lt.le
  rw [show (k + 1).toNat = k.toNat + 1 by omega] at h2
  set j := k.toNat
  have h3 : ‖(((tI p ^ 2) ^ p ^ (j + 1 + 1) - (tI p ^ 2) ^ p ^ (j + 1) : ℤ) : ℤ_[p])‖
      ≤ (p : ℝ) ^ (-((j + 2 + e p : ℕ) : ℤ)) := by
    set v := (((t p * u : ℤ_[p]ˣ) : ℤ_[p]) ^ 2)
    have h2' := h2.trans (zpow_le_zpow_right₀ hp1 (show (-((j + 1 + 2 + e p : ℕ) : ℤ)) ≤ -((j + 2 + e p : ℕ) : ℤ) by push_cast; omega))
    have := PadicInt.nonarchimedean (v - (((tI p ^ 2) ^ p ^ (j + 1) : ℤ) : ℤ_[p])) (-(v - (((tI p ^ 2) ^ p ^ (j + 1 + 1) : ℤ) : ℤ_[p])))
    rw [norm_neg] at this
    refine le_trans (le_of_eq ?_) (this.trans (max_le h1 h2'))
    congr 1; rw [Int.cast_sub]; ring
  rw [PadicInt.norm_int_le_pow_iff_dvd] at h3
  have h4 := (dvd_sub_iff p (j + 2) (Nat.pow_le_pow_right hP.pos (Nat.le_succ (j + 1)))).1 (by exact_mod_cast h3)
  have h5 : p ^ (j + 2) ∣ p ^ (j + 1) := by
    have := (Nat.dvd_sub_iff_right (Nat.pow_le_pow_right hP.pos (Nat.le_succ (j + 1))) dvd_rfl).1 h4
    exact this
  exact absurd ((Nat.pow_dvd_pow_iff_le_right hP.one_lt).1 h5) (by omega)

open Classical in
/-- On `(k, u)`: to `k + 1` if `SwapAt` holds at `k`, to `k - 1` if it holds at `k - 1`, and fixed otherwise; `u` is kept. -/
noncomputable def swapLevels (x : ℤ × ℤ_[p]ˣ) : ℤ × ℤ_[p]ˣ :=
  (x.1 + if SwapAt p x.1 x.2 then 1 else if SwapAt p (x.1 - 1) x.2 then -1 else 0, x.2)

/-- `Statement:` `swapLevels` is its own inverse. -/
theorem swapLevels_invol : Function.Involutive (swapLevels p) := by
  rintro ⟨k, u⟩
  by_cases h1 : SwapAt p k u
  · have h2 := swap_disj p k u h1
    simp [swapLevels, h1, h2]
  · by_cases h2 : SwapAt p (k - 1) u
    · have h3 : SwapAt p (k + -1) u := h2
      simp [swapLevels, h1, h2, h3]
    · simp [swapLevels, h1, h2]

/-- `Statement:` at each level, the units where `SwapAt` holds are a clopen set. -/
theorem isClopen_swap (k : ℤ) : IsClopen {u : ℤ_[p]ˣ | SwapAt p k u} := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hF.out.pos
  by_cases hk : 0 ≤ k
  · have hg : Continuous fun u : ℤ_[p]ˣ => (((t p * u : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 -
        (((tI p ^ 2) ^ p ^ (k.toNat + 1) : ℤ) : ℤ_[p])) := by fun_prop
    have := (IsUltrametricDist.isClopen_closedBall (0 : ℤ_[p])
      (r := (p : ℝ) ^ (-((k.toNat + 2 + e p : ℕ) : ℤ))) (zpow_pos hp0 _).ne').preimage hg
    convert this using 1
    ext u; simp [SwapAt, hk]
  · convert isClopen_empty using 1
    ext u; simp [SwapAt, hk]

/-- `Statement:` `swapLevels` is continuous. -/
theorem swapLevels_continuous : Continuous (swapLevels p) := by
  classical
  refine continuous_prod_of_discrete_left.2 fun k => ?_
  refine Continuous.prodMk (continuous_const.add ?_) continuous_id
  refine Continuous.if (fun a ha => ?_) continuous_const (Continuous.if (fun a ha => ?_) continuous_const continuous_const)
  · rw [(isClopen_swap p k).frontier_eq] at ha; exact ha.elim
  · rw [(isClopen_swap p (k - 1)).frontier_eq] at ha; exact ha.elim

/-- `swapLevels`, then multiplication of the unit part by `t`. -/
noncomputable def Φ : (ℤ × ℤ_[p]ˣ) ≃ₜ (ℤ × ℤ_[p]ˣ) :=
  ({ (swapLevels_invol p).toPerm with
      continuous_toFun := swapLevels_continuous p
      continuous_invFun := swapLevels_continuous p } : (ℤ × ℤ_[p]ˣ) ≃ₜ (ℤ × ℤ_[p]ˣ)).trans
    ((Homeomorph.refl ℤ).prodCongr (Homeomorph.mulLeft (t p)))

/-- `Statement:` the map at a point. -/
theorem Φ_apply (x) : Φ p x = ((swapLevels p x).1, t p * x.2) := rfl

/-- `Statement:` the inverse at a point. -/
theorem Φ_symm_apply (x) : (Φ p).symm x = swapLevels p (x.1, (t p)⁻¹ * x.2) := rfl

/-- `Statement:` `swapLevels` lowers the exponent by at most 1. -/
theorem swapLevels_fst (x) : x.1 - 1 ≤ (swapLevels p x).1 := by
  classical
  simp only [swapLevels]; split_ifs <;> omega

/-- The homeomorphism of `ℚ_[p]` that fixes `0` and is `Φ p` on `p ^ k * u`. -/
noncomputable def slowHomeo : ℚ_[p] ≃ₜ ℚ_[p] where
  toFun := extendZero (Φ p)
  invFun := extendZero (Φ p).symm
  left_inv := extendZero_extendZero (Φ p).symm_apply_apply
  right_inv := extendZero_extendZero (Φ p).apply_symm_apply
  continuous_toFun := continuous_extendZero (Φ p).continuous fun M => ⟨M + 1, fun x hx => by
    have := swapLevels_fst p x; rw [Φ_apply]; show M ≤ (swapLevels p x).1; omega⟩
  continuous_invFun := continuous_extendZero (Φ p).symm.continuous fun M => ⟨M + 1, fun x hx => by
    have := swapLevels_fst p (x.1, (t p)⁻¹ * x.2); rw [Φ_symm_apply]; simp only at this; omega⟩

/-- `Statement:` `slowHomeo` fixes `0`. -/
theorem slowHomeo_zero : slowHomeo p 0 = 0 := extendZero_zero _

/-- `Statement:` `slowHomeo` off `0`. -/
theorem slowHomeo_polar (x) : slowHomeo p (polar x) = polar (Φ p x) := extendZero_polar _ _

/-- `Statement:` at each point `slowHomeo` is multiplication by `t`, by `p * t` or by `p⁻¹ * t`. -/
theorem slowHomeo_eq (x : ℚ_[p]) : slowHomeo p x = (tI p : ℚ_[p]) * x ∨ slowHomeo p x = p * ((tI p : ℚ_[p]) * x) ∨
    slowHomeo p x = (p : ℚ_[p])⁻¹ * ((tI p : ℚ_[p]) * x) := by
  classical
  by_cases hx : x = 0
  · left; rw [hx, slowHomeo_zero, mul_zero]
  · obtain ⟨⟨k, u⟩, rfl⟩ := exists_polar hx
    have hp := natCast_prime_ne_zero (p := p)
    have ht : (((t p * u : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (tI p : ℚ_[p]) * ((u : ℤ_[p]) : ℚ_[p]) := by
      rw [Units.val_mul, t_val]; push_cast; rfl
    rw [slowHomeo_polar, Φ_apply]
    simp only [swapLevels, polar, ht]
    split_ifs
    · right; left; rw [zpow_add₀ hp, zpow_one]; ring
    · right; right; rw [zpow_add₀ hp, zpow_neg_one]; ring
    · left; rw [add_zero]; ring

/-- `Statement:` `SwapAt` at the unit `t ^ n`, as a divisibility. -/
theorem swap_pow (k n : ℕ) : SwapAt p k (t p ^ n) ↔
    (p : ℤ) ^ (k + 2 + e p) ∣ (tI p ^ 2) ^ (n + 1) - (tI p ^ 2) ^ p ^ (k + 1) := by
  have h1 : (((t p * t p ^ n : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 - (((tI p ^ 2) ^ p ^ (k + 1) : ℤ) : ℤ_[p])) =
      (((tI p ^ 2) ^ (n + 1) - (tI p ^ 2) ^ p ^ (k + 1) : ℤ) : ℤ_[p]) := by
    rw [← pow_succ', Units.val_pow_eq_pow_val, t_val]; push_cast; ring
  rw [SwapAt, Int.toNat_natCast, h1, PadicInt.norm_int_le_pow_iff_dvd]
  exact ⟨fun h => by exact_mod_cast h.2, fun h => ⟨by positivity, by exact_mod_cast h⟩⟩

/-- `Statement:` the orbit of 1 under `slowHomeo` is `p ^ (Nat.log p n) * t ^ n`. -/
theorem slowHomeo_orbit (n : ℕ) : (slowHomeo p)^[n] 1 = polar ((Nat.log p n : ℤ), t p ^ n) := by
  have hP := hF.out
  induction n with
  | zero => simp [polar]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, slowHomeo_polar, Φ_apply]
    congr 1
    refine Prod.ext ?_ (pow_succ' _ _).symm
    have hlt : n + 1 ≤ p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hP.one_lt n
    have hpow : ∀ a, 0 < p ^ a := fun a => Nat.pow_pos hP.pos
    -- not at the level below
    have hlow : ¬ SwapAt p ((Nat.log p n : ℤ) - 1) (t p ^ n) := by
      rcases Nat.eq_zero_or_pos (Nat.log p n) with h0 | h0
      · rw [h0]; rintro ⟨h1, -⟩; norm_num at h1
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        have hn : n ≠ 0 := by rintro rfl; simp at h0
        have hle : p ^ (j + 1) ≤ n := by have := Nat.pow_log_le_self p hn; rwa [hj] at this
        rw [hj] at hlt ⊢
        rw [show ((j.succ : ℕ) : ℤ) - 1 = (j : ℕ) by push_cast; ring, swap_pow, dvd_sub_iff p _ (by omega)]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        have h2 := hpow (j + 1)
        have : p ^ (j.succ + 1) = p ^ (j + 2) := rfl
        omega
    have hup : SwapAt p (Nat.log p n : ℤ) (t p ^ n) ↔ n + 1 = p ^ (Nat.log p n + 1) := by
      rw [swap_pow, ← dvd_neg, neg_sub, dvd_sub_iff p _ hlt]
      refine ⟨fun hd => ?_, fun h => by rw [h, Nat.sub_self]; exact dvd_zero _⟩
      by_contra hne
      have h1 := Nat.le_of_dvd (by omega) hd
      have h2 : p ^ (Nat.log p n + 1) ≤ p ^ (Nat.log p n + 2) := Nat.pow_le_pow_right hP.pos (by omega)
      omega
    show (Nat.log p n : ℤ) + _ = _
    by_cases hd : n + 1 = p ^ (Nat.log p n + 1)
    · rw [ite_eq_left (hup.2 hd)]
      have : Nat.log p (n + 1) = Nat.log p n + 1 := by
        conv_lhs => rw [hd]
        exact Nat.log_pow hP.one_lt _
      rw [this]; push_cast; rfl
    · rw [ite_eq_right (mt hup.1 hd), ite_eq_right hlow, add_zero]
      have : Nat.log p (n + 1) = Nat.log p n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact Nat.log_eq_of_pow_le_of_lt_pow ((Nat.pow_log_le_self p hn.ne').trans (Nat.le_succ n))
            (lt_of_le_of_ne hlt hd)
      rw [this]

/-- `Statement:` the norm of the `n`-th point of the orbit of 1 is between `1 / (n + 1)` and `p / (n + 1)`. -/
theorem slowHomeo_rate (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ ‖(slowHomeo p)^[n] 1‖ ∧ ‖(slowHomeo p)^[n] 1‖ ≤ p / ((n : ℝ) + 1) := by
  have hP := hF.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hP.pos
  rw [slowHomeo_orbit, norm_polar, zpow_neg, zpow_natCast]
  constructor
  · rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have : p ^ Nat.log p n ≤ n + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (Nat.pow_log_le_self p hn.ne').trans (Nat.le_succ n)
    exact_mod_cast this
  · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : n + 1 ≤ p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hP.one_lt n
    have : ((n : ℝ) + 1) ≤ (p : ℝ) ^ Nat.log p n * p := by rw [← pow_succ]; exact_mod_cast this
    linarith

omit hF in
/-- `Statement:` `t ^ n` is `(-1) ^ n` mod `p ^ 2`. -/
theorem tI_pow_sign (n : ℕ) : (p : ℤ) ^ 2 ∣ tI p ^ n - (-1) ^ n :=
  (show (p : ℤ) ^ 2 ∣ tI p - -1 from ⟨-1, by simp only [tI]; ring⟩).trans (sub_dvd_pow_sub_pow _ _ n)

/-- `Statement:` the orbit of 1 tends to `0`. -/
theorem slowHomeo_tendsto : Tendsto (fun n => (slowHomeo p)^[n] 1) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => (slowHomeo_rate p n).2) ?_
  simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (p : ℝ)

/-- `Statement:` `slowHomeo` is not differentiable at `0`. -/
theorem slowHomeo_not_differentiableAt : ¬ DifferentiableAt ℚ_[p] (slowHomeo p) 0 := fun h =>
  not_slow_of_differentiableAt h (slowHomeo_tendsto p) one_pos fun n => (slowHomeo_rate p n).1

/-- `Statement:` the norm of `slowHomeo p x` is not a function of the norm of `x`. -/
theorem slowHomeo_no_norm_rule : ¬ ∃ s : ℝ → ℝ, ∀ x, ‖slowHomeo p x‖ = s ‖x‖ := fun ⟨_, hs⟩ =>
  not_slow_of_norm_rule hs 1 (slowHomeo_tendsto p) one_pos fun n => (slowHomeo_rate p n).1

/-- `Statement:` CONTROL: the orbit of 1 under multiplication by `-p` is `p ^ n * (-1) ^ n`. -/
theorem neg_p_orbit (n : ℕ) : (fun x : ℚ_[p] => -(p : ℚ_[p]) * x)^[n] 1 = polar ((n : ℤ), (-1) ^ n) := by
  rw [mul_left_iterate]
  show (-(p : ℚ_[p])) ^ n * 1 = _
  rw [mul_one, neg_pow, polar]
  push_cast
  rw [zpow_natCast, mul_comm]

end Slow

end ZeroParadox.SlowOrbit

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.SlowOrbit
#print axioms ZeroParadox.SlowOrbit.near_fixed
#print axioms ZeroParadox.SlowOrbit.reaches_zero_of_norm_le
#print axioms ZeroParadox.SlowOrbit.reaches_zero_of_one_lt
#print axioms ZeroParadox.SlowOrbit.reaches_zero_of_one_le
#print axioms ZeroParadox.SlowOrbit.geometric_of_eventually
#print axioms ZeroParadox.SlowOrbit.geometric_of_reaches
#print axioms ZeroParadox.SlowOrbit.geometric_of_norm_lt_one
#print axioms ZeroParadox.SlowOrbit.geometric_of_norm_ne_one
#print axioms ZeroParadox.SlowOrbit.geometric_of_hasDerivAt
#print axioms ZeroParadox.SlowOrbit.not_slow_of_geometric
#print axioms ZeroParadox.SlowOrbit.not_slow_of_differentiableAt
#print axioms ZeroParadox.SlowOrbit.real_orbit
#print axioms ZeroParadox.SlowOrbit.not_slow_of_norm_rule
#print axioms ZeroParadox.SlowOrbit.tI
#print axioms ZeroParadox.SlowOrbit.norm_tI
#print axioms ZeroParadox.SlowOrbit.t
#print axioms ZeroParadox.SlowOrbit.t_val
#print axioms ZeroParadox.SlowOrbit.e
#print axioms ZeroParadox.SlowOrbit.sq_sub
#print axioms ZeroParadox.SlowOrbit.p_dvd
#print axioms ZeroParadox.SlowOrbit.not_dvd
#print axioms ZeroParadox.SlowOrbit.emultiplicity_tI
#print axioms ZeroParadox.SlowOrbit.dvd_iff
#print axioms ZeroParadox.SlowOrbit.dvd_sub_iff
#print axioms ZeroParadox.SlowOrbit.SwapAt
#print axioms ZeroParadox.SlowOrbit.swap_disj
#print axioms ZeroParadox.SlowOrbit.swapLevels
#print axioms ZeroParadox.SlowOrbit.swapLevels_invol
#print axioms ZeroParadox.SlowOrbit.isClopen_swap
#print axioms ZeroParadox.SlowOrbit.swapLevels_continuous
#print axioms ZeroParadox.SlowOrbit.Φ
#print axioms ZeroParadox.SlowOrbit.Φ_apply
#print axioms ZeroParadox.SlowOrbit.Φ_symm_apply
#print axioms ZeroParadox.SlowOrbit.swapLevels_fst
#print axioms ZeroParadox.SlowOrbit.slowHomeo
#print axioms ZeroParadox.SlowOrbit.slowHomeo_zero
#print axioms ZeroParadox.SlowOrbit.slowHomeo_polar
#print axioms ZeroParadox.SlowOrbit.slowHomeo_eq
#print axioms ZeroParadox.SlowOrbit.swap_pow
#print axioms ZeroParadox.SlowOrbit.slowHomeo_orbit
#print axioms ZeroParadox.SlowOrbit.slowHomeo_rate
#print axioms ZeroParadox.SlowOrbit.tI_pow_sign
#print axioms ZeroParadox.SlowOrbit.slowHomeo_tendsto
#print axioms ZeroParadox.SlowOrbit.slowHomeo_not_differentiableAt
#print axioms ZeroParadox.SlowOrbit.slowHomeo_no_norm_rule
#print axioms ZeroParadox.SlowOrbit.neg_p_orbit
end PurityCheck
