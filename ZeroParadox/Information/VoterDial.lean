-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the lazy two-site voter model with coupling `κ`: agreement absorbing, reached from either disagreeing start with probability 1 iff `κ ≠ 0`, with stay sum `κ⁻¹` (`voter_tsum_stay`), and one step read through the agreement bit is the dial's `slotKernel κ`. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.Dial
import Mathlib.Tactic

/-!
# The lazy two-site voter model against the dial

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

§ I the lazy two-site voter kernel; § II agreement absorbing, reached from a disagreeing start with
probability 1 iff `κ ≠ 0`, the stay sum `voter_tsum_stay`; § III through the agreement bit it is `slotKernel κ`; § IV CONTROL.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open MeasureTheory ProbabilityTheory Filter

/-! ### § I. The kernel -/

/-- `Statement:` one step of the lazy two-site voter model: an agreeing pair stays; a disagreeing pair
stays with weight `1 - κ` and moves to `(x.2, x.2)` or `(x.1, x.1)` with weight `κ / 2` each. -/
noncomputable def voterMeasure (κ : NNReal) (x : Bool × Bool) : Measure (Bool × Bool) :=
  if x.1 = x.2 then Measure.dirac x else
    (((1 - κ : NNReal) : ENNReal) • Measure.dirac x
      + ((κ : ENNReal) / 2) • Measure.dirac (x.2, x.2))
      + ((κ : ENNReal) / 2) • Measure.dirac (x.1, x.1)

/-- `Statement:` `voterMeasure κ` as a kernel on `Bool × Bool`. -/
noncomputable def voterKernel (κ : NNReal) (_hκ : κ ≤ 1) : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.ofFunOfCountable (voterMeasure κ)

/-- `Statement:` `voterKernel κ hκ x = voterMeasure κ x`. -/
theorem voterKernel_apply (κ : NNReal) (hκ : κ ≤ 1) (x : Bool × Bool) :
    voterKernel κ hκ x = voterMeasure κ x := rfl

/-- `Statement:` `voterKernel κ hκ` is a Markov kernel. -/
instance isMarkovKernel_voterKernel (κ : NNReal) (hκ : κ ≤ 1) :
    IsMarkovKernel (voterKernel κ hκ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [voterKernel_apply κ hκ, voterMeasure]
  split_ifs
  · simp
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [add_assoc, ENNReal.add_halves, ENNReal.coe_sub, ENNReal.coe_one]
    exact tsub_add_cancel_of_le (by exact_mod_cast hκ)

/-- `Statement:` the agreement bit, `true` iff the two sites agree. -/
def agreeBit : Bool × Bool → Bool
  | (a, b) => a == b

/-- `Statement:` the disagreement bit, `a xor b`. -/
def xorBit : Bool × Bool → Bool
  | (a, b) => a ^^ b

/-! ### § II. Agreement is absorbing; from either disagreeing start it is reached iff `κ ≠ 0` -/

/-- `Statement:` from an agreeing pair the leave-weight is 0. -/
theorem voter_diag_leave (κ : NNReal) (hκ : κ ≤ 1) (a : Bool) :
    voterKernel κ hκ (a, a) {(a, a)}ᶜ = 0 := by
  rw [voterKernel_apply κ hκ, voterMeasure, ite_eq_left_of_eq_true _ _ (eq_self _),
    Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp

/-- `Statement:` from an agreeing pair, almost no run ever leaves it. -/
theorem voter_diag_never_leaves (κ : NNReal) (hκ : κ ≤ 1) (a : Bool) :
    runLaw (voterKernel κ hκ) (a, a) {x | ∃ i, x i ≠ (a, a)} = 0 := by
  rw [runLaw_leaves, voter_diag_leave κ hκ]; simp

/-- `Statement:` from `(false, true)` the leave-weight is `κ`. -/
theorem voter_leave_weight (κ : NNReal) (hκ : κ ≤ 1) :
    voterKernel κ hκ (false, true) {(false, true)}ᶜ = κ := by
  rw [voterKernel_apply κ hκ, voterMeasure, ite_eq_right (by decide)]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp [ENNReal.add_halves]

/-- `Statement:` from `(false, true)` the stay-weight is `1 - κ`. -/
theorem voter_stay_weight (κ : NNReal) (hκ : κ ≤ 1) :
    voterKernel κ hκ (false, true) {(false, true)} = ((1 - κ : NNReal) : ENNReal) := by
  rw [voterKernel_apply κ hκ, voterMeasure, ite_eq_right (by decide)]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

/-- `Statement:` from `(false, true)`, the run stays there through `k` transitions with probability
`(1 - κ) ^ k`. -/
theorem voter_stay_pow (κ : NNReal) (hκ : κ ≤ 1) (k : ℕ) :
    runLaw (voterKernel κ hκ) (false, true) {x | ∀ i ≤ k, x i = (false, true)} =
      ((1 - κ : NNReal) : ENNReal) ^ k := by
  rw [runLaw_stay, voter_stay_weight κ hκ]

/-- `Statement:` that stay probability is the `trials κ hκ` mass of the length-`k` cylinder of ⊥ of
`ℕ → Bool`. -/
theorem voter_stay_eq_trials (κ : NNReal) (hκ : κ ≤ 1) (k : ℕ) :
    runLaw (voterKernel κ hκ) (false, true) {x | ∀ i ≤ k, x i = (false, true)} =
      trials κ hκ (PiNat.cylinder (⊥ : ℕ → Bool) k) := by
  have key : ∀ (q : NNReal) (hq : q ≤ 1), q = κ → trials q hq = trials κ hκ := by
    rintro q hq rfl; rfl
  rw [runLaw_stay_eq_trials, key _ _ (by rw [voter_leave_weight κ hκ]; simp)]

/-- `Statement:` from `(true, false)` the leave-weight is `κ`. -/
theorem voter_leave_weight' (κ : NNReal) (hκ : κ ≤ 1) :
    voterKernel κ hκ (true, false) {(true, false)}ᶜ = κ := by
  rw [voterKernel_apply κ hκ, voterMeasure, ite_eq_right (by decide)]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp [ENNReal.add_halves]

/-- `Statement:` from `(true, false)` the stay-weight is `1 - κ`. -/
theorem voter_stay_weight' (κ : NNReal) (hκ : κ ≤ 1) :
    voterKernel κ hκ (true, false) {(true, false)} = ((1 - κ : NNReal) : ENNReal) := by
  rw [voterKernel_apply κ hκ, voterMeasure, ite_eq_right (by decide)]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

/-- `Statement:` from `(true, false)`, the run stays there through `k` transitions with probability
`(1 - κ) ^ k`. -/
theorem voter_stay_pow' (κ : NNReal) (hκ : κ ≤ 1) (k : ℕ) :
    runLaw (voterKernel κ hκ) (true, false) {x | ∀ i ≤ k, x i = (true, false)} =
      ((1 - κ : NNReal) : ENNReal) ^ k := by
  rw [runLaw_stay, voter_stay_weight' κ hκ]

/-- `Statement:` that stay probability is the `trials κ hκ` mass of the length-`k` cylinder of ⊥ of
`ℕ → Bool`. -/
theorem voter_stay_eq_trials' (κ : NNReal) (hκ : κ ≤ 1) (k : ℕ) :
    runLaw (voterKernel κ hκ) (true, false) {x | ∀ i ≤ k, x i = (true, false)} =
      trials κ hκ (PiNat.cylinder (⊥ : ℕ → Bool) k) := by
  have key : ∀ (q : NNReal) (hq : q ≤ 1), q = κ → trials q hq = trials κ hκ := by
    rintro q hq rfl; rfl
  rw [runLaw_stay_eq_trials, key _ _ (by rw [voter_leave_weight' κ hκ]; simp)]

/-- `Statement:` for every Markov kernel `K` on a carrier with measurable singletons and every start
`x₀`, the sum over `k` of the probability of staying at `x₀` through `k` transitions is
`(K x₀ {x₀}ᶜ)⁻¹` in `ℝ≥0∞` (`runLaw_stay`, `ZeroParadox/Information/Dial.lean` § XI, and the geometric
series). -/
theorem runLaw_tsum_stay {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (K : Kernel α α) [IsMarkovKernel K] (x₀ : α) :
    ∑' k, runLaw K x₀ {x | ∀ i ≤ k, x i = x₀} = (K x₀ {x₀}ᶜ)⁻¹ := by
  simp_rw [runLaw_stay]
  rw [ENNReal.tsum_geometric, prob_compl_eq_one_sub (measurableSet_singleton x₀)]

/-- `Statement:` CONTROL for `runLaw_tsum_stay`, from an agreeing start (`voter_diag_leave`) the sum
is ⊤ of `ℝ≥0∞` for every `κ`. -/
example (κ : NNReal) (hκ : κ ≤ 1) (a : Bool) :
    ∑' k, runLaw (voterKernel κ hκ) (a, a) {x | ∀ i ≤ k, x i = (a, a)} = ⊤ := by
  rw [runLaw_tsum_stay, voter_diag_leave]; simp

/-- `Statement:` from `(false, true)`, the sum over `k` of the probability of staying there through `k`
transitions is `κ⁻¹` in `ℝ≥0∞`: `runLaw_tsum_stay` at leave-weight `κ`. Its identity with an
expectation over voter runs is not stated. -/
theorem voter_tsum_stay (κ : NNReal) (hκ : κ ≤ 1) :
    ∑' k, runLaw (voterKernel κ hκ) (false, true) {x | ∀ i ≤ k, x i = (false, true)} =
      (κ : ENNReal)⁻¹ := by
  rw [runLaw_tsum_stay, voter_leave_weight]

/-- `Statement:` the same from `(true, false)`. -/
theorem voter_tsum_stay' (κ : NNReal) (hκ : κ ≤ 1) :
    ∑' k, runLaw (voterKernel κ hκ) (true, false) {x | ∀ i ≤ k, x i = (true, false)} =
      (κ : ENNReal)⁻¹ := by
  rw [runLaw_tsum_stay, voter_leave_weight']

/-- `Statement:` the sum equals `κ⁻¹`, the mean of `wait + 1` under `trials κ hκ`
(`lintegral_wait_succ`, `ZeroParadox/Information/Dial.lean` § VII), read through
`voter_stay_eq_trials`: one more than the dial's mean wait (`lintegral_wait`, `κ⁻¹ - 1`). -/
example (κ : NNReal) (hκ : κ ≤ 1) :
    ∑' k, runLaw (voterKernel κ hκ) (false, true) {x | ∀ i ≤ k, x i = (false, true)} =
      ∫⁻ w, (((waitENat (NInf.det w) : ℕ∞) : ENNReal) + 1) ∂(trials κ hκ) := by
  simp_rw [voter_stay_eq_trials]
  rw [lintegral_wait_succ, ← voter_tsum_stay κ hκ]
  simp_rw [voter_stay_eq_trials]

/-- `Statement:` at `κ = 0` the sum is ⊤ of `ℝ≥0∞` (there agreement has probability 0,
`voter_reaches_agreement`). -/
example (h : (0 : NNReal) ≤ 1) :
    ∑' k, runLaw (voterKernel 0 h) (false, true) {x | ∀ i ≤ k, x i = (false, true)} = ⊤ := by
  rw [voter_tsum_stay]; simp

/-- `Statement:` at `κ = 1` the sum is 1. -/
example :
    ∑' k, runLaw (voterKernel 1 le_rfl) (false, true) {x | ∀ i ≤ k, x i = (false, true)} = 1 := by
  rw [voter_tsum_stay]; simp

/-- `Statement:` from `(false, true)`, the run leaves it with probability 0 if `κ = 0` and 1 otherwise. -/
theorem voter_leaves (κ : NNReal) (hκ : κ ≤ 1) :
    runLaw (voterKernel κ hκ) (false, true) {x | ∃ i, x i ≠ (false, true)} =
      if κ = 0 then 0 else 1 := by
  rw [runLaw_leaves, voter_leave_weight κ hκ]
  simp only [ENNReal.toNNReal_coe]
  split_ifs <;> simp_all

/-- `Statement:` the motion: a disagreeing pair steps to itself or to an agreeing pair; an agreeing
pair steps to itself. -/
def voterMotion : Motion (Bool × Bool) :=
  Motion.ofTotal id (fun _ => rfl) (fun x y => y = x ∨ (x.1 ≠ x.2 ∧ y.1 = y.2))

/-- `Statement:` `voterKernel κ hκ` is subordinate to `voterMotion`. -/
theorem voter_subordinate (κ : NNReal) (hκ : κ ≤ 1) :
    Subordinate voterMotion (voterKernel κ hκ) := by
  intro x
  rw [ae_iff, voterKernel_apply κ hκ, voterMeasure]
  have hm : ∀ s : Set (Bool × Bool), MeasurableSet s := fun s => s.to_countable.measurableSet
  split_ifs with h
  · rw [Measure.dirac_apply' _ (hm _)]; simp [voterMotion, Motion.ofTotal]
  · simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (hm _), Measure.dirac_apply' _ (hm _), Measure.dirac_apply' _ (hm _)]
    simp [voterMotion, Motion.ofTotal, h]

/-- `Statement:` from `(false, true)`, the probability that the two sites ever agree is 0 if `κ = 0`
and 1 otherwise. -/
theorem voter_reaches_agreement (κ : NNReal) (hκ : κ ≤ 1) :
    runLaw (voterKernel κ hκ) (false, true) {x | ∃ i, (x i).1 = (x i).2} =
      if κ = 0 then 0 else 1 := by
  rw [← voter_leaves κ hκ]
  apply measure_congr
  have hrun := ae_isRun (voterKernel κ hκ) voterMotion (voter_subordinate κ hκ)
    (Set.to_countable _).measurableSet (false, true)
  have hstart : ∀ᵐ x ∂(runLaw (voterKernel κ hκ) (false, true)), x 0 = (false, true) := by
    have h0 := runLaw_stay (voterKernel κ hκ) (false, true) 0
    rw [pow_zero] at h0
    have hae : ∀ᵐ x ∂(runLaw (voterKernel κ hκ) (false, true)), ∀ i ≤ 0, x i = (false, true) :=
      (ae_iff_measure_eq (measurableSet_stayRun (false, true) 0).nullMeasurableSet).2
        (by rw [h0, measure_univ])
    exact hae.mono fun x hx => hx 0 le_rfl
  filter_upwards [hrun, hstart] with x hx hx0
  apply propext
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, fun h => by rw [h] at hi; exact absurd hi (by decide)⟩
  · intro hex
    classical
    let i := Nat.find hex
    have hi : x i ≠ (false, true) := Nat.find_spec hex
    have hipos : i ≠ 0 := fun h => hi (by rw [h]; exact hx0)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hipos
    have hxj : x j = (false, true) := by
      by_contra hne
      exact Nat.find_min hex (show j < i by omega) hne
    have hs := hx j
    simp only [voterMotion, Motion.ofTotal] at hs
    rw [hxj] at hs
    rcases hs with h | ⟨-, h⟩
    · exact absurd (by rw [hj]; exact h) hi
    · exact ⟨j + 1, h⟩

/-! ### § III. One step, read through one bit -/

-- `PMF.bernoulli` (deprecated for `ProbabilityTheory.bernoulliMeasure`, a different type) is how
-- `slotKernel` is defined in `ZeroParadox/Information/Dial.lean`, so its name appears in this proof.
set_option linter.deprecated false in
/-- `Statement:` one voter step read through the agreement bit is `slotKernel κ hκ` at the agreement
bit of the start: disagreement in `false`, agreement in the absorbing `true`. -/
theorem voter_map_agreeBit (κ : NNReal) (hκ : κ ≤ 1) (x : Bool × Bool) :
    (voterKernel κ hκ x).map agreeBit = slotKernel κ hκ (agreeBit x) := by
  have hmeas : Measurable agreeBit := measurable_of_countable _
  have hm : ∀ s : Set (Bool × Bool), MeasurableSet s := fun s => s.to_countable.measurableSet
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton _), voterKernel_apply]
  have hs0 : slotKernel κ hκ false {false} = ((1 - κ : NNReal) : ENNReal) := by
    show (PMF.bernoulli κ hκ).toMeasure {false} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp [PMF.bernoulli]
  have hs1 : slotKernel κ hκ false {true} = κ := by
    show (PMF.bernoulli κ hκ).toMeasure {true} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp [PMF.bernoulli]
  have ht : ∀ c, slotKernel κ hκ true {c} = if c = true then 1 else 0 := fun c => by
    show (Measure.dirac true) {c} = _
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; cases c <;> simp
  rcases x with ⟨_ | _, _ | _⟩ <;> cases b <;>
    simp only [agreeBit, Bool.false_eq_true, Bool.true_eq_false, voterMeasure, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hm _), ite_true, ite_false] <;>
    simp [agreeBit, ENNReal.add_halves, ENNReal.coe_sub, hs0, hs1, ht]

/-- `Statement:` read through XOR it is `slotKernel κ hκ` with both states swapped by `not`. -/
theorem voter_map_xorBit (κ : NNReal) (hκ : κ ≤ 1) (x : Bool × Bool) :
    (voterKernel κ hκ x).map xorBit = (slotKernel κ hκ (!xorBit x)).map not := by
  have hx : xorBit = not ∘ agreeBit := by
    funext y; rcases y with ⟨_ | _, _ | _⟩ <;> rfl
  have hx' : (!xorBit x) = agreeBit x := by rcases x with ⟨_ | _, _ | _⟩ <;> rfl
  rw [hx', ← voter_map_agreeBit κ hκ x, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _), hx]

/-- `Statement:` the whole run, read through the agreement bit, has the law of the `slotKernel κ hκ`
run from the start's agreement bit: `voter_map_agreeBit` is `Lumps`, and `lumps_iff_runLaw_map`
(`ZeroParadox/Information/Dial.lean` § XII) carries it to runs. -/
example (κ : NNReal) (hκ : κ ≤ 1) (x₀ : Bool × Bool) :
    (runLaw (voterKernel κ hκ) x₀).map (fun x n => agreeBit (x n)) =
      runLaw (slotKernel κ hκ) (agreeBit x₀) :=
  (lumps_iff_runLaw_map _ _ (measurable_of_countable agreeBit)).1 (voter_map_agreeBit κ hκ) x₀

/-- `Statement:` the XOR bit is `not` of the agreement bit (the Reading: `VoterDial.md`). -/
example (y : Bool × Bool) : xorBit y = !agreeBit y := by rcases y with ⟨_ | _, _ | _⟩ <;> rfl

/-- `Statement:` from `(true, false)`, the probability that the two sites ever agree is 0 if `κ = 0`
and 1 otherwise: the agreement-bit run laws from `(true, false)` and `(false, true)` are both the
`slotKernel κ hκ` run from `false` (the run-level `example` above), so `voter_reaches_agreement`
transfers. -/
theorem voter_reaches_agreement' (κ : NNReal) (hκ : κ ≤ 1) :
    runLaw (voterKernel κ hκ) (true, false) {x | ∃ i, (x i).1 = (x i).2} =
      if κ = 0 then 0 else 1 := by
  have hS : MeasurableSet {y : ℕ → Bool | ∃ i, y i = true} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hm : Measurable (fun (x : ℕ → Bool × Bool) n => agreeBit (x n)) :=
    measurable_pi_iff.2 fun n => (measurable_of_countable agreeBit).comp (measurable_pi_apply n)
  have hset : {x : ℕ → Bool × Bool | ∃ i, (x i).1 = (x i).2} =
      (fun (x : ℕ → Bool × Bool) n => agreeBit (x n)) ⁻¹' {y | ∃ i, y i = true} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩; rcases h : x i with ⟨_ | _, _ | _⟩ <;> simp_all [agreeBit]
    · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩; rcases h : x i with ⟨_ | _, _ | _⟩ <;> simp_all [agreeBit]
  have key : ∀ s : Bool × Bool, runLaw (voterKernel κ hκ) s {x | ∃ i, (x i).1 = (x i).2} =
      ((runLaw (voterKernel κ hκ) s).map (fun x n => agreeBit (x n))) {y | ∃ i, y i = true} := by
    intro s; rw [Measure.map_apply hm hS, hset]
  rw [key, show ((runLaw (voterKernel κ hκ) (true, false)).map (fun x n => agreeBit (x n))) =
      (runLaw (voterKernel κ hκ) (false, true)).map (fun x n => agreeBit (x n)) from by
    rw [(lumps_iff_runLaw_map _ _ (measurable_of_countable agreeBit)).1 (voter_map_agreeBit κ hκ),
      (lumps_iff_runLaw_map _ _ (measurable_of_countable agreeBit)).1 (voter_map_agreeBit κ hκ)]
    rfl, ← key]
  exact voter_reaches_agreement κ hκ

/-! ### § IV. CONTROL: the synchronous update -/

/-- `Statement:` CONTROL, the synchronous two-site update: from disagreement each site copies the other
independently with probability `κ`. -/
noncomputable def syncVoterMeasure (κ : NNReal) (x : Bool × Bool) : Measure (Bool × Bool) :=
  if x.1 = x.2 then Measure.dirac x else
    ((((1 - κ : NNReal) : ENNReal) ^ 2) • Measure.dirac x
      + ((κ : ENNReal) ^ 2) • Measure.dirac (x.2, x.1))
      + ((κ : ENNReal) * ((1 - κ : NNReal) : ENNReal)) • Measure.dirac (x.2, x.2)
      + ((κ : ENNReal) * ((1 - κ : NNReal) : ENNReal)) • Measure.dirac (x.1, x.1)

/-- `Statement:` CONTROL, at `κ = 1` the synchronous update sends `(false, true)` to `(true, false)`
with certainty: the pair swaps and never agrees in one step. -/
example : syncVoterMeasure 1 (false, true) = Measure.dirac (true, false) := by
  simp [syncVoterMeasure]

/-- `Statement:` CONTROL, at `κ = 1` the synchronous update sends `(true, false)` to `(false, true)`
with certainty: from either disagreeing start the pair swaps in one step. -/
example : syncVoterMeasure 1 (true, false) = Measure.dirac (false, true) := by
  simp [syncVoterMeasure]

/-- `Statement:` CONTROL, from `(false, true)` the synchronous one-step agreement mass is `2κ(1 - κ)`,
0 at `κ = 1`. -/
example (κ : NNReal) :
    syncVoterMeasure κ (false, true) {y | y.1 = y.2} =
      2 * ((κ : ENNReal) * ((1 - κ : NNReal) : ENNReal)) := by
  have hm : ∀ s : Set (Bool × Bool), MeasurableSet s := fun s => s.to_countable.measurableSet
  simp only [syncVoterMeasure, ite_eq_right (show ¬ (false = true) by decide), Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hm _)]
  simp [two_mul]

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms voterMeasure
#print axioms voterKernel
#print axioms voterKernel_apply
#print axioms isMarkovKernel_voterKernel
#print axioms agreeBit
#print axioms xorBit
#print axioms voter_diag_leave
#print axioms voter_diag_never_leaves
#print axioms voter_leave_weight
#print axioms voter_stay_weight
#print axioms voter_stay_pow
#print axioms voter_stay_eq_trials
#print axioms voter_leave_weight'
#print axioms voter_stay_weight'
#print axioms voter_stay_pow'
#print axioms voter_stay_eq_trials'
#print axioms runLaw_tsum_stay
#print axioms voter_tsum_stay
#print axioms voter_tsum_stay'
#print axioms voter_leaves
#print axioms voterMotion
#print axioms voter_subordinate
#print axioms voter_reaches_agreement
#print axioms voter_map_agreeBit
#print axioms voter_map_xorBit
#print axioms voter_reaches_agreement'
#print axioms syncVoterMeasure
end PurityCheck
