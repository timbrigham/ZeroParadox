-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): for the coin `trials p hp` on `ℕ → Bool`, the first-step time read against a reference tape `t` has the same law for every `t` iff `p = 1/2`, firing against every `t` is almost sure iff `0 < p < 1`, and the coding bound on compressible tapes holds iff `p = 1/2`; the snap needs only `0 < p ≤ 1`. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.Dial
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
end PurityCheck
