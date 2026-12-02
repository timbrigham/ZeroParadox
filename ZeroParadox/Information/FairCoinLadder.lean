-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): for the coin `trials p hp` on `ℕ → Bool`, the first-step time read against a reference tape `t` has the same law for every `t` iff `p = 1/2`, firing against every `t` is almost sure iff `0 < p < 1`, and the coding bound on compressible tapes holds iff `p = 1/2`; the snap needs only `0 < p ≤ 1`. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.Dial
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic

/-!
# The fair coin's ladder: timing against a reference tape versus the coin's behaviour

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
Conditions on the bias `p` of `trials p hp`: § A the snap needs `0 < p ≤ 1`; § B firing against every
reference tape iff `0 < p < 1`; § C the first-step law against every reference tape, and § D Kraft's
coding bound, each iff `p = 1/2`. Long form: `FairCoinLadder.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open MeasureTheory Filter NInf ZPSemilattice

/-- `Statement:` for `p : NNReal`, binary entropy of `p` is `log 2` iff `p = 1/2`; both directions
(Mathlib's `Real.binEntropy_eq_log_two`, carried to `NNReal`). -/
theorem maxEnt_iff_half (p : NNReal) : Real.binEntropy (p : ℝ) = Real.log 2 ↔ p = 1/2 := by
  rw [Real.binEntropy_eq_log_two]
  constructor
  · intro h; apply NNReal.eq; rw [h]; norm_num
  · intro h; rw [h]; norm_num

/-! ### § A. The snap: zero entropy suffices -/

-- Statement: CONTROL `p = 1`: binary entropy 0, and the snap holds almost surely
-- (`snap_ae_of_firstStep`, hypotheses `BotHasFirstStep L` and `0 < p ≤ 1`).
example : Real.binEntropy ((1 : NNReal) : ℝ) = 0 := by simp
example {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L) :
    ∀ᵐ w ∂(trials 1 le_rfl), ∃ (φ : Bool → L) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1) :=
  snap_ae_of_firstStep hR1 1 le_rfl one_pos

-- Statement: the mean of `wait + 1` (`lintegral_wait_succ`) is 1 at `p = 1` and 2 at `p = 1/2`.
example : ∫⁻ w, (((waitENat (det w) : ℕ∞) : ENNReal) + 1) ∂(trials 1 le_rfl) = 1 := by
  rw [lintegral_wait_succ]; simp
example : ∫⁻ w, (((waitENat (det w) : ℕ∞) : ENNReal) + 1) ∂fairTape = 2 := by
  rw [lintegral_wait_succ]; norm_num

-- Reading: maximal complexity is not load-bearing for occurrence: the zero-entropy coin `p = 1`
-- gives the snap almost surely, with mean `wait + 1` equal to 1 (the CONTROLs above).

/-! ### § B. Firing against every reference tape: positive entropy -/

/-- `Statement:` the tape `w` fires read against the reference tape `t` (some stage of
`xorOffset t w` is `true`) iff `w ≠ t`; both directions. -/
theorem exists_xorOffset_true_iff (t w : ℕ → Bool) : (∃ k, xorOffset t w k = true) ↔ w ≠ t := by
  rw [Ne, funext_iff, not_forall]
  refine exists_congr fun k => ?_
  rw [xorOffset_apply]
  cases t k <;> cases w k <;> simp

/-- `Statement:` if every coordinate disagrees with `t` on a `μ`-null set, then "differs from `t`" is
not `μ`-almost sure, for a probability measure `μ`; one way. -/
theorem not_ae_ne_of_coord_null (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (t : ℕ → Bool)
    (h : ∀ k, μ {w | w k ≠ t k} = 0) : ¬ ∀ᵐ w ∂μ, w ≠ t := by
  intro hae
  have h1 : μ {w | w = t} = 0 := by
    rw [ae_iff] at hae; simpa using hae
  have h2 : μ {w | w ≠ t} = 0 := by
    have e : {w : ℕ → Bool | w ≠ t} = ⋃ k, {w | w k ≠ t k} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq]
      constructor
      · intro hw; by_contra hc; push Not at hc; exact hw (funext hc)
      · rintro ⟨k, hk⟩ rfl; exact hk rfl
    rw [e]; exact measure_iUnion_null h
  have : μ Set.univ ≤ 0 := by
    calc μ Set.univ ≤ μ ({w | w = t} ∪ {w | w ≠ t}) := measure_mono (fun w _ => by
            by_cases hw : w = t
            · exact Or.inl hw
            · exact Or.inr hw)
      _ ≤ μ {w | w = t} + μ {w | w ≠ t} := measure_union_le _ _
      _ = 0 := by rw [h1, h2, add_zero]
  simp at this

/-- `Statement:` for `p ≤ 1`, for EVERY reference tape `t`, `trials p hp`-almost every tape differs from
`t` (fires read against `t`, `exists_xorOffset_true_iff`) iff `0 < p < 1`; both directions. -/
theorem ae_ne_every_ref_iff (p : NNReal) (hp : p ≤ 1) :
    (∀ t : ℕ → Bool, ∀ᵐ w ∂(trials p hp), w ≠ t) ↔ 0 < p ∧ p < 1 := by
  constructor
  · intro h
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, lt_of_le_of_ne hp fun h1 => ?_⟩
    · refine not_ae_ne_of_coord_null (trials p hp) (fun _ => false) (fun k => ?_) (h _)
      have e : {w : ℕ → Bool | w k ≠ (fun _ => false) k} = fires k := by
        ext w; simp [fires]
      rw [e, trials_fires, h0]; simp
    · refine not_ae_ne_of_coord_null (trials p hp) (fun _ => true) (fun k => ?_) (h _)
      have e : {w : ℕ → Bool | w k ≠ (fun _ => true) k} = (fires k)ᶜ := by
        ext w; simp [fires]
      rw [e, prob_compl_eq_one_sub (fires_measurable k), trials_fires, h1]; simp
  · rintro ⟨hp0, hp1⟩ t
    rw [ae_iff]
    have e : {w : ℕ → Bool | ¬ w ≠ t} = {t} := by ext w; simp
    rw [e]; exact (trials_support_null p hp hp0 hp1 t).2

/-- `Statement:` the same, with the condition as positive binary entropy (`dial_entropy_pos_iff`);
both directions. -/
theorem ae_ne_every_ref_iff_entropy_pos (p : NNReal) (hp : p ≤ 1) :
    (∀ t : ℕ → Bool, ∀ᵐ w ∂(trials p hp), w ≠ t) ↔ 0 < Real.binEntropy (p : ℝ) := by
  rw [ae_ne_every_ref_iff, dial_entropy_pos_iff p hp]

-- Statement: CONTROL `p = 1`, admissible for § A: the every-reference condition fails.
example : ¬ ∀ t : ℕ → Bool, ∀ᵐ w ∂(trials 1 le_rfl), w ≠ t := by
  rw [ae_ne_every_ref_iff]; rintro ⟨_, h⟩; exact lt_irrefl _ h

-- Statement: CONTROL `p = 1/4`: the every-reference condition holds, so § B does not need MAXIMAL
-- entropy.
example : ∀ t : ℕ → Bool,
    ∀ᵐ w ∂(trials (1/4) (div_le_one_of_le₀ (by norm_num) (by norm_num))), w ≠ t := by
  rw [ae_ne_every_ref_iff]; constructor <;> norm_num

-- Statement: at `p = 1`, the mass of the tapes that differ from ⊥ of `ℕ → Bool` (the all-`false`
-- tape) is 1, and the mass of the tapes that differ from the all-`true` tape is 0.
example : trials 1 le_rfl {w | w ≠ (⊥ : ℕ → Bool)} = 1 ∧
    trials 1 le_rfl {w | w ≠ fun _ => true} = 0 := by
  constructor
  · have e : {w : ℕ → Bool | w ≠ ⊥} = {w | ∃ k, w k = true} := by
      ext w; simp only [Set.mem_ofPred_eq]
      rw [Ne, ← not_iff_not, not_not, tape_never_fires_iff]
      exact Iff.rfl
    rw [e, dial_fire_jump, ite_eq_right one_ne_zero]
  · have e : {w : ℕ → Bool | w ≠ fun _ => true} = ⋃ k, (fires k)ᶜ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff, fires, ne_eq,
        funext_iff, not_forall]
    rw [e]
    exact measure_iUnion_null fun k => by
      rw [prob_compl_eq_one_sub (fires_measurable k), trials_fires]; simp

/-! ### § C. The law of the first-step time against every reference tape: maximal entropy -/

/-- `Statement:` for `p ≤ 1`, the `trials p hp` law of the first disagreement with `t`
(`det (xorOffset t w)`, `det_xorOffset_eq_ofNat_iff`) equals the law of the first `true` (`det w`) at
every finite stage `n`, for EVERY reference tape `t`, iff `p = 1/2`; both directions. -/
theorem firstStep_law_ref_free_iff (p : NNReal) (hp : p ≤ 1) :
    (∀ (t : ℕ → Bool) (n : ℕ), trials p hp {w | det (xorOffset t w) = ofNat n} =
      trials p hp {w | det w = ofNat n}) ↔ p = 1/2 := by
  constructor
  · intro h
    have e := h (fun k => decide (k = 0)) 0
    have h1 : {w : ℕ → Bool | det (xorOffset (fun k => decide (k = 0)) w) = ofNat 0} =
        (fires 0)ᶜ := by
      ext w; rw [Set.mem_ofPred_eq, det_xorOffset_eq_ofNat_iff]; simp [fires]
    have h2 : {w : ℕ → Bool | det w = ofNat 0} = fires 0 := by
      ext w; rw [Set.mem_ofPred_eq, det_eq_ofNat_iff]; simp [fires]
    rw [h1, h2, prob_compl_eq_one_sub (fires_measurable 0), trials_fires] at e
    have e' : ((1 - p : NNReal) : ENNReal) = p := by
      rw [ENNReal.coe_sub, ENNReal.coe_one]; exact e
    have e'' : 1 - p = p := by exact_mod_cast e'
    have h3 : (1 : NNReal) = p + p := by
      calc (1 : NNReal) = 1 - p + p := (tsub_add_cancel_of_le hp).symm
        _ = p + p := by rw [e'']
    apply NNReal.eq
    have h4 := congrArg (fun x : NNReal => (x : ℝ)) h3
    push_cast at h4 ⊢
    linarith
  · rintro rfl t n
    exact (xorOffset_measurePreserving_fair t).measure_preimage_equiv {w | det w = ofNat n}

/-- `Statement:` the same, with the condition as maximal binary entropy, `binEntropy p = log 2`; both
directions. -/
theorem firstStep_law_ref_free_iff_maxEnt (p : NNReal) (hp : p ≤ 1) :
    (∀ (t : ℕ → Bool) (n : ℕ), trials p hp {w | det (xorOffset t w) = ofNat n} =
      trials p hp {w | det w = ofNat n}) ↔ Real.binEntropy (p : ℝ) = Real.log 2 := by
  rw [firstStep_law_ref_free_iff, maxEnt_iff_half]

/-- `Statement:` for `p ≤ 1`, the first-step law is the same against every reference tape iff every
translation `xorOffset t` preserves `trials p hp`; both directions. Within the coin family § C is
`xorOffset_measurePreserving_iff` restricted to the first-step event; `forall_xorOffset_measurePreserving_iff`
names the measure, `fairTape`, the normalized Haar measure of the Cantor group `ℕ → Bool`. -/
theorem firstStep_law_ref_free_iff_forall_measurePreserving (p : NNReal) (hp : p ≤ 1) :
    (∀ (t : ℕ → Bool) (n : ℕ), trials p hp {w | det (xorOffset t w) = ofNat n} =
      trials p hp {w | det w = ofNat n}) ↔
      ∀ t, MeasurePreserving (xorOffset t) (trials p hp) (trials p hp) := by
  rw [firstStep_law_ref_free_iff]
  constructor
  · intro h t; exact (xorOffset_measurePreserving_iff p hp t).2 (Or.inr h)
  · intro h
    refine ((xorOffset_measurePreserving_iff p hp _).1 (h fun k => decide (k = 0))).resolve_left ?_
    intro h0; have := congrFun h0 0; simp at this

-- Statement: CONTROL `p = 1/4`, positive entropy, § B holds: § C fails.
example : ¬ ∀ (t : ℕ → Bool) (n : ℕ),
    trials (1/4) (div_le_one_of_le₀ (by norm_num) (by norm_num))
        {w | det (xorOffset t w) = ofNat n} =
      trials (1/4) (div_le_one_of_le₀ (by norm_num) (by norm_num)) {w | det w = ofNat n} := by
  rw [firstStep_law_ref_free_iff]; norm_num

-- Statement: CONTROL `p = 1`, zero entropy, admissible for § A: § C fails.
example : ¬ ∀ (t : ℕ → Bool) (n : ℕ), trials 1 le_rfl {w | det (xorOffset t w) = ofNat n} =
      trials 1 le_rfl {w | det w = ofNat n} := by
  rw [firstStep_law_ref_free_iff]; norm_num

/-- `Statement:` if ⊥ of `L` has a first step and `binEntropy p = log 2`, `trials p hp`-almost every tape
gives the snap (`snap_ae_of_firstStep`), AND the first-step law is the same against every reference
tape (`firstStep_law_ref_free_iff`); one way. Only the second conjunct uses maximality. -/
theorem snap_ae_and_ref_free {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L)
    (p : NNReal) (hp : p ≤ 1) (hmax : Real.binEntropy (p : ℝ) = Real.log 2) :
    (∀ᵐ w ∂(trials p hp), ∃ (φ : Bool → L) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1)) ∧
    (∀ (t : ℕ → Bool) (n : ℕ), trials p hp {w | det (xorOffset t w) = ofNat n} =
      trials p hp {w | det w = ofNat n}) := by
  have hhalf := (maxEnt_iff_half p).1 hmax
  refine ⟨snap_ae_of_firstStep hR1 p hp (by rw [hhalf]; norm_num), ?_⟩
  exact (firstStep_law_ref_free_iff p hp).2 hhalf

-- Reading: the two poles. At the maximal-entropy coin the first-step law does not depend on the
-- reference tape (`firstStep_law_ref_free_iff`); at the zero-entropy coin `p = 1` the firing mass is 1
-- read against ⊥ of `ℕ → Bool` and 0 read against the all-`true` tape (the § B `example`). Occurrence
-- stays almost sure at both; what the entropy changes is whether it depends on the reference tape.

/-! ### § D. Kraft's coding bound on compressible tapes: maximal entropy -/

/-- `Statement:` if `1/2 < q`, then `(1/2)^c < q^(c+1)` for some `c`. -/
theorem exists_pow_gap (q : ℝ) (hq : 1 / 2 < q) : ∃ c : ℕ, (1 / 2 : ℝ) ^ c < q ^ (c + 1) := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (1/q) (by linarith : (1 : ℝ) < 2 * q)
  refine ⟨c, ?_⟩
  have hq0 : 0 < q := by linarith
  have hmul : (1/2 : ℝ) ^ c * (2 * q) ^ c = q ^ c := by rw [← mul_pow]; congr 1; ring
  have hhc : 0 < (1/2 : ℝ) ^ c := by positivity
  have : (1/2 : ℝ) ^ c * (1/q) < (1/2 : ℝ) ^ c * (2 * q) ^ c := mul_lt_mul_of_pos_left hc hhc
  rw [hmul] at this
  have h2 : (1/2 : ℝ) ^ c = q * ((1/2 : ℝ) ^ c * (1/q)) := by field_simp
  rw [h2, pow_succ, mul_comm (q ^ c) q]
  exact mul_lt_mul_of_pos_left this hq0

/-- `Statement:` if under `μ` every constant block of the symbol `b` of length `n` starting at stage 0
has mass `q ^ n`, with `1/2 < q`, then some prefix-free decoder `D` and some `c` violate
`μ (compressibleTapes D c) ≤ 2⁻ᶜ`; one way. The decoder's domain is the one word `[false]`. -/
theorem not_kraft_of_heavy (μ : Measure (ℕ → Bool)) (b : Bool) (q : NNReal)
    (hblock : ∀ n, μ (constBlock b 0 n) = (q : ENNReal) ^ n) (hq : (1 / 2 : ℝ) < q) :
    ¬ ∀ (D : List Bool → Option (List Bool)), PrefixFree {d | (D d).isSome} →
      ∀ c, μ (compressibleTapes D c) ≤ 2⁻¹ ^ c := by
  intro h
  obtain ⟨c, hc⟩ := exists_pow_gap q hq
  let D : List Bool → Option (List Bool) := fun d =>
    if d = [false] then some (List.replicate (c + 1) b) else none
  have hpf : PrefixFree {d | (D d).isSome} := by
    intro d hd e he _
    simp only [Set.mem_ofPred_eq, D] at hd he
    split_ifs at hd he with h1 h2
    · rw [h1, h2]
    all_goals simp at hd he
  have hsub : constBlock b 0 (c + 1) ⊆ compressibleTapes D c := by
    intro w hw
    refine ⟨[false], List.replicate (c + 1) b, by simp [D], by simp; omega, ?_⟩
    intro i hi
    simp only [List.length_replicate] at hi
    simp only [List.getElem_replicate]
    exact hw i (by simp; omega)
  have hle := (measure_mono hsub).trans (h D hpf c)
  rw [hblock] at hle
  have e : (2⁻¹ : ENNReal) = ((2⁻¹ : NNReal) : ENNReal) := by simp
  rw [e, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ENNReal.coe_le_coe] at hle
  have hr := NNReal.coe_le_coe.2 hle
  push_cast at hr
  have : (2⁻¹ : ℝ) = 1/2 := by norm_num
  rw [this] at hr
  exact absurd hr (not_le.2 hc)

/-- `Statement:` for `p ≤ 1`, the coding bound "for every prefix-free decoder `D` and every `c`, the
tapes with a prefix having a `D`-description `c` or more bits shorter have mass at most `2⁻ᶜ`" holds
under `trials p hp` iff `p = 1/2`; both directions. `D` ranges over every function on words, not an
optimal machine. -/
theorem kraft_bound_iff (p : NNReal) (hp : p ≤ 1) :
    (∀ (D : List Bool → Option (List Bool)), PrefixFree {d | (D d).isSome} →
      ∀ c, trials p hp (compressibleTapes D c) ≤ 2⁻¹ ^ c) ↔ p = 1/2 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine not_kraft_of_heavy (trials p hp) false (1 - p) (fun n => ?_) ?_ h
      · rw [trials_constBlock]; simp
      · rw [NNReal.coe_sub hp]; push_cast
        have : (p : ℝ) < 1/2 := by exact_mod_cast hlt
        linarith
    · refine not_kraft_of_heavy (trials p hp) true p (fun n => ?_) ?_ h
      · rw [trials_constBlock]; simp
      · exact_mod_cast hgt
  · rintro rfl D hD c
    exact fairTape_compressibleTapes_le D hD c

/-- `Statement:` the same, with the condition as maximal binary entropy; both directions. -/
theorem kraft_bound_iff_maxEnt (p : NNReal) (hp : p ≤ 1) :
    (∀ (D : List Bool → Option (List Bool)), PrefixFree {d | (D d).isSome} →
      ∀ c, trials p hp (compressibleTapes D c) ≤ 2⁻¹ ^ c) ↔
      Real.binEntropy (p : ℝ) = Real.log 2 := by
  rw [kraft_bound_iff, maxEnt_iff_half]

-- Statement: CONTROL `p = 1/4`: the coding bound fails.
example : ¬ ∀ (D : List Bool → Option (List Bool)), PrefixFree {d | (D d).isSome} →
    ∀ c, trials (1/4) (div_le_one_of_le₀ (by norm_num) (by norm_num)) (compressibleTapes D c) ≤
      2⁻¹ ^ c := by
  rw [kraft_bound_iff]; norm_num

-- Statement: CONTROL `p = 1`: the coding bound fails.
example : ¬ ∀ (D : List Bool → Option (List Bool)), PrefixFree {d | (D d).isSome} →
    ∀ c, trials 1 le_rfl (compressibleTapes D c) ≤ 2⁻¹ ^ c := by
  rw [kraft_bound_iff]; norm_num

/-! ### § E. The `±1` coordinates: orthogonal iff `p = 1/2`; centred, orthogonal at every `p` -/

/-- the `±1` coordinate at stage `i` (a Rademacher-type function): `1` where `w i`, `-1` elsewhere. -/
def sgnCoord (i : ℕ) (w : ℕ → Bool) : ℝ := if w i then 1 else -1

/-- `Statement:` `sgnCoord i` is measurable. -/
theorem measurable_sgnCoord (i : ℕ) : Measurable (sgnCoord i) :=
  (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else -1)).comp (measurable_pi_apply i)

/-- `Statement:` for `i ≠ j`, `trials p hp (fires i ∩ fires j) = p * p`. -/
theorem trials_fires_inter (p : NNReal) (hp : p ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    trials p hp (fires i ∩ fires j) = (p : ENNReal) * p := by
  have h := (fires_iIndepSet p hp).meas_biInter {i, j}
  simp only [Finset.set_biInter_insert, Finset.set_biInter_singleton] at h
  rw [h, Finset.prod_pair hij, trials_fires, trials_fires]

/-- `Statement:` `sgnCoord i * sgnCoord j = 4·1[fires i ∩ fires j] - 2·1[fires i] - 2·1[fires j] + 1`. -/
theorem sgnCoord_mul (i j : ℕ) (w : ℕ → Bool) :
    sgnCoord i w * sgnCoord j w =
      4 * (fires i ∩ fires j).indicator 1 w - 2 * (fires i).indicator 1 w
        - 2 * (fires j).indicator 1 w + 1 := by
  simp only [sgnCoord, Set.indicator, fires, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.one_apply]
  by_cases h1 : w i = true <;> by_cases h2 : w j = true <;> simp [h1, h2] <;> norm_num

/-- `Statement:` for `i ≠ j` and `p ≤ 1`, `∫ sgnCoord i * sgnCoord j ∂(trials p hp) = (2p - 1)²`. -/
theorem integral_sgnCoord_mul (p : NNReal) (hp : p ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    ∫ w, sgnCoord i w * sgnCoord j w ∂(trials p hp) = (2 * (p : ℝ) - 1) ^ 2 := by
  have hmi := fires_measurable i
  have hmj := fires_measurable j
  have hmij := hmi.inter hmj
  have Ii : Integrable ((fires i).indicator (1 : (ℕ → Bool) → ℝ)) (trials p hp) :=
    (integrable_const (1 : ℝ)).indicator hmi
  have Ij : Integrable ((fires j).indicator (1 : (ℕ → Bool) → ℝ)) (trials p hp) :=
    (integrable_const (1 : ℝ)).indicator hmj
  have Iij : Integrable ((fires i ∩ fires j).indicator (1 : (ℕ → Bool) → ℝ)) (trials p hp) :=
    (integrable_const (1 : ℝ)).indicator hmij
  simp_rw [sgnCoord_mul]
  set A := (fires i ∩ fires j).indicator (1 : (ℕ → Bool) → ℝ)
  set B := (fires i).indicator (1 : (ℕ → Bool) → ℝ)
  set C := (fires j).indicator (1 : (ℕ → Bool) → ℝ)
  have h1 : ∫ w, 4 * A w - 2 * B w - 2 * C w + 1 ∂(trials p hp) =
      ∫ w, 4 * A w - 2 * B w - 2 * C w ∂(trials p hp) + ∫ _w, (1 : ℝ) ∂(trials p hp) :=
    integral_add (((Iij.const_mul 4).sub (Ii.const_mul 2)).sub (Ij.const_mul 2)) (integrable_const 1)
  have h2 : ∫ w, 4 * A w - 2 * B w - 2 * C w ∂(trials p hp) =
      ∫ w, 4 * A w - 2 * B w ∂(trials p hp) - ∫ w, 2 * C w ∂(trials p hp) :=
    integral_sub ((Iij.const_mul 4).sub (Ii.const_mul 2)) (Ij.const_mul 2)
  have h3 : ∫ w, 4 * A w - 2 * B w ∂(trials p hp) =
      ∫ w, 4 * A w ∂(trials p hp) - ∫ w, 2 * B w ∂(trials p hp) :=
    integral_sub (Iij.const_mul 4) (Ii.const_mul 2)
  rw [h1, h2, h3, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator_one hmij, integral_indicator_one hmi,
    integral_indicator_one hmj, integral_const]
  simp only [measureReal_def, trials_fires_inter p hp hij, trials_fires, measure_univ,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one, smul_eq_mul, mul_one]
  ring

/-- `Statement:` `∫ sgnCoord i * sgnCoord i ∂(trials p hp) = 1` for every `p ≤ 1`. -/
theorem integral_sgnCoord_sq (p : NNReal) (hp : p ≤ 1) (i : ℕ) :
    ∫ w, sgnCoord i w * sgnCoord i w ∂(trials p hp) = 1 := by
  have : ∀ w, sgnCoord i w * sgnCoord i w = 1 := fun w => by
    simp only [sgnCoord]; split_ifs <;> norm_num
  simp [this]

/-- `Statement:` `∫ sgnCoord i ∂(trials p hp) = 2p - 1`. -/
theorem integral_sgnCoord (p : NNReal) (hp : p ≤ 1) (i : ℕ) :
    ∫ w, sgnCoord i w ∂(trials p hp) = 2 * (p : ℝ) - 1 := by
  have hmi := fires_measurable i
  have Ii : Integrable ((fires i).indicator (1 : (ℕ → Bool) → ℝ)) (trials p hp) :=
    (integrable_const (1 : ℝ)).indicator hmi
  have h : ∀ w, sgnCoord i w = 2 * (fires i).indicator 1 w - 1 := fun w => by
    simp only [sgnCoord, Set.indicator, fires, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h1 : w i = true
    · simp [h1]; norm_num
    · simp [h1]
  simp_rw [h]
  rw [integral_sub (Ii.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one hmi, integral_const]
  simp [measureReal_def, trials_fires]

/-- `Statement:` for `p ≤ 1` and `i ≠ j`, `∫ sgnCoord i * sgnCoord j ∂(trials p hp) = 0` iff
`p = 1/2`; both directions. -/
theorem sgnCoord_orthogonal_iff (p : NNReal) (hp : p ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    ∫ w, sgnCoord i w * sgnCoord j w ∂(trials p hp) = 0 ↔ p = 1/2 := by
  rw [integral_sgnCoord_mul p hp hij, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h; apply NNReal.eq; push_cast; linarith
  · rintro rfl; push_cast; norm_num

/-- `Statement:` for `p ≤ 1` and `i ≠ j`, `∫ sgnCoord i * sgnCoord j - ∫ sgnCoord i * ∫ sgnCoord j = 0`. -/
theorem sgnCoord_cov_zero (p : NNReal) (hp : p ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    ∫ w, sgnCoord i w * sgnCoord j w ∂(trials p hp)
      - (∫ w, sgnCoord i w ∂(trials p hp)) * (∫ w, sgnCoord j w ∂(trials p hp)) = 0 := by
  rw [integral_sgnCoord_mul p hp hij, integral_sgnCoord, integral_sgnCoord]; ring

/-- `Statement:` the same in Mathlib's `ProbabilityTheory.covariance`: for `p ≤ 1` and `i ≠ j`,
`covariance (sgnCoord i) (sgnCoord j) (trials p hp) = 0`. -/
theorem sgnCoord_covariance_eq_zero (p : NNReal) (hp : p ≤ 1) {i j : ℕ} (hij : i ≠ j) :
    ProbabilityTheory.covariance (sgnCoord i) (sgnCoord j) (trials p hp) = 0 := by
  have hL : ∀ k, MemLp (sgnCoord k) 2 (trials p hp) := fun k =>
    MemLp.of_bound (measurable_sgnCoord k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by simp only [sgnCoord]; split_ifs <;> norm_num)
  rw [ProbabilityTheory.covariance_eq_sub (hL i) (hL j)]
  exact sgnCoord_cov_zero p hp hij

-- Statement: CONTROL `p = 0` and `p = 1`: for `i ≠ j` the inner product is 1, not 0.
example {i j : ℕ} (hij : i ≠ j) :
    ∫ w, sgnCoord i w * sgnCoord j w ∂(trials 0 zero_le_one) = 1 := by
  rw [integral_sgnCoord_mul _ _ hij]; norm_num
example {i j : ℕ} (hij : i ≠ j) :
    ∫ w, sgnCoord i w * sgnCoord j w ∂(trials 1 le_rfl) = 1 := by
  rw [integral_sgnCoord_mul _ _ hij]; norm_num

-- Statement: CONTROL `p = 1/4`: for `i ≠ j` the inner product is `1/4`, and the covariance is 0.
example {i j : ℕ} (hij : i ≠ j) :
    ∫ w, sgnCoord i w * sgnCoord j w
      ∂(trials (1/4) (div_le_one_of_le₀ (by norm_num) (by norm_num))) = 1/4 := by
  rw [integral_sgnCoord_mul _ _ hij]; norm_num
example {i j : ℕ} (hij : i ≠ j) :
    ProbabilityTheory.covariance (sgnCoord i) (sgnCoord j)
      (trials (1/4) (div_le_one_of_le₀ (by norm_num) (by norm_num))) = 0 :=
  sgnCoord_covariance_eq_zero _ _ hij

-- Statement: CONTROL `i = j`: under `fairTape` the inner product of a coordinate with itself is 1.
example (i : ℕ) : ∫ w, sgnCoord i w * sgnCoord i w ∂fairTape = 1 :=
  integral_sgnCoord_sq _ _ i

-- Statement: the diagonal: for `p ≤ 1`, `∫ sgnCoord i ^ 2 - (∫ sgnCoord i) ^ 2` under `trials p hp`
-- (the variance) is `1 - (2p - 1)²`.
example (p : NNReal) (hp : p ≤ 1) (i : ℕ) :
    ∫ w, sgnCoord i w * sgnCoord i w ∂(trials p hp)
      - (∫ w, sgnCoord i w ∂(trials p hp)) * (∫ w, sgnCoord i w ∂(trials p hp))
      = 1 - (2 * (p : ℝ) - 1) ^ 2 := by
  rw [integral_sgnCoord_sq, integral_sgnCoord]; ring

/-- `Statement:` under `haarZp` on ℤ_[2], `∫ sgnCoord i (padicTape x) * sgnCoord j (padicTape x)` is
`1` if `i = j` and `0` otherwise. -/
theorem padic_sgnDigit_orthonormal {i j : ℕ} :
    ∫ x, sgnCoord i (padicTape x) * sgnCoord j (padicTape x) ∂(haarZp (p := 2)) =
      if i = j then 1 else 0 := by
  have hg : Measurable (fun w => sgnCoord i w * sgnCoord j w) :=
    (measurable_sgnCoord i).mul (measurable_sgnCoord j)
  rw [← integral_map (continuous_padicTape.measurable.aemeasurable) hg.aestronglyMeasurable,
    map_padicTape_haarZp]
  split_ifs with hij
  · subst hij; exact integral_sgnCoord_sq _ _ i
  · exact (sgnCoord_orthogonal_iff _ _ hij).2 rfl

/-- `Statement:` digit 0 of `x : ℤ_[2]` is `true` iff the residue `PadicInt.toZModPow 1 x` is
nonzero. -/
example (x : ℤ_[2]) : padicTape x 0 = decide (PadicInt.toZModPow 1 x ≠ 0) := by
  have h0 : x.appr 0 = 0 := by simpa using PadicInt.appr_lt x 0
  have h1 : x.appr 1 < 2 := by simpa using PadicInt.appr_lt x 1
  have hz : PadicInt.toZModPow 1 x = ((x.appr 1 : ℕ) : ZMod (2 ^ 1)) := rfl
  simp only [padicTape, h0, hz]
  interval_cases (x.appr 1) <;> decide

/-- `Statement:` the `±1` function of digit 0, `x ↦ -sgnCoord 0 (padicTape x)` (`(-1) ^ digit 0`), is a
character of `(ℤ_[2], +)`: its value at `x + y` is the product of its values at `x` and at `y`. -/
example (x y : ℤ_[2]) :
    -sgnCoord 0 (padicTape (x + y)) = (-sgnCoord 0 (padicTape x)) * (-sgnCoord 0 (padicTape y)) := by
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
  simp only [sgnCoord, hx]
  cases padicTape x 0 <;> cases padicTape y 0 <;> norm_num

/-- `Statement:` CONTROL, the `±1` function of digit 1 is not a character of `(ℤ_[2], +)`: digit 1 of
`1` is `false` and digit 1 of `1 + 1` is `true` (the carry), so its value at `1 + 1` is `-1` and the
product of its values at `1` and `1` is `1`. -/
example : -sgnCoord 1 (padicTape (1 + 1)) ≠
    (-sgnCoord 1 (padicTape 1)) * (-sgnCoord 1 (padicTape 1)) := by
  have a11 : (1 : ℤ_[2]).appr 1 = 1 := appr_two_eq_of 1 1 1 (by norm_num) (by simp)
  have a12 : (1 : ℤ_[2]).appr 2 = 1 := appr_two_eq_of 1 2 1 (by norm_num) (by simp)
  have b1 : (1 + 1 : ℤ_[2]).appr 1 = 0 := appr_two_eq_of _ 1 0 (by norm_num) (by norm_num)
  have b2 : (1 + 1 : ℤ_[2]).appr 2 = 2 := appr_two_eq_of _ 2 2 (by norm_num) (by norm_num)
  simp only [sgnCoord, padicTape, a11, a12, b1, b2]
  norm_num

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms maxEnt_iff_half
#print axioms exists_xorOffset_true_iff
#print axioms not_ae_ne_of_coord_null
#print axioms ae_ne_every_ref_iff
#print axioms ae_ne_every_ref_iff_entropy_pos
#print axioms firstStep_law_ref_free_iff
#print axioms firstStep_law_ref_free_iff_maxEnt
#print axioms firstStep_law_ref_free_iff_forall_measurePreserving
#print axioms snap_ae_and_ref_free
#print axioms exists_pow_gap
#print axioms not_kraft_of_heavy
#print axioms kraft_bound_iff
#print axioms kraft_bound_iff_maxEnt
#print axioms sgnCoord
#print axioms measurable_sgnCoord
#print axioms trials_fires_inter
#print axioms sgnCoord_mul
#print axioms integral_sgnCoord_mul
#print axioms integral_sgnCoord_sq
#print axioms integral_sgnCoord
#print axioms sgnCoord_orthogonal_iff
#print axioms sgnCoord_cov_zero
#print axioms sgnCoord_covariance_eq_zero
#print axioms padic_sgnDigit_orthonormal
end PurityCheck
