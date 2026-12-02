-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): ⊥ of `ℕ → Bool`, the never-firing tape, inside the support of `trials p hp` and in the closure of its Martin-Löf random firing tapes, with the waiting time read as a limit and as a value. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.TapeHalting
import ZeroParadox.Valuation.PadicVladimirov
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.ENat
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# The never-firing tape inside the firing ensemble

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
For `0 < p < 1`, ⊥ of `ℕ → Bool` is `trials p hp`-null, in its support, and a limit of random firing tapes whose waits diverge (`pole_within_ensemble` in `ℕ∞`; `pole_within_ensemble_limit` in `NInf`).
At `p = 0` the mass of `{⊥}` jumps while every cylinder's mass is continuous (§ VI); explicit non-random tapes give the limit with no measure in the statement (§ VII). A heat-bath rate `glauberExciteNN ΔE T`, positive at every `ΔE` and `T`, feeds `trials` (§ VIII).
Modulo `trials p hp`-null sets, firing somewhere is ⊤ of `Germ (ae (trials p hp)) Prop` for `0 < p` and ⊥ of `Germ (ae (trials 0 hp)) Prop` at `p = 0`; tape by tape it fails at ⊥ of `ℕ → Bool` and at no other tape (§ II), for `0 < p` a null tape that the quotient forgets along with every other null set (§ IX). Nothing here identifies ⊥ of a `ZPSemilattice` with a tape or with `trials p hp`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open MeasureTheory Filter Topology NInf

/-! ### § I. Cylinders and support -/

/-- `Statement:` a cylinder of `ℕ → Bool` is a finite product of singletons. -/
theorem cyl_eq_pi (w : ℕ → Bool) (n : ℕ) :
    PiNat.cylinder w n = (↑(Finset.range n) : Set ℕ).pi (fun i => ({w i} : Set Bool)) := by
  ext y; simp [PiNat.cylinder]

/-- `Statement:` the `trials p hp` mass of a cylinder is the product of `p` and `1 - p` factors. -/
theorem trials_cyl (p : NNReal) (hp : p ≤ 1) (w : ℕ → Bool) (n : ℕ) :
    trials p hp (PiNat.cylinder w n) =
      ∏ i ∈ Finset.range n, (if w i then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) := by
  rw [cyl_eq_pi, trials, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases w i <;> simp [PMF.bernoulli]

/-- `Statement:` if `0 < p < 1`, every cylinder has positive `trials p hp` mass. -/
theorem trials_cyl_pos (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) (w : ℕ → Bool)
    (n : ℕ) : 0 < trials p hp (PiNat.cylinder w n) := by
  rw [trials_cyl, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  split_ifs
  · exact_mod_cast hp0.ne'
  · exact_mod_cast (tsub_pos_of_lt hp1).ne'

/-- `Statement:` if `0 < p < 1`, `trials p hp` gives every nonempty open set positive mass. -/
theorem trials_isOpenPos (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (trials p hp).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨_, ⟨x, n, rfl⟩, hwc, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hw hU
  exact fun h => (trials_cyl_pos p hp hp0 hp1 x n).ne' (measure_mono_null hsub h)

/-- `Statement:` if `0 < p < 1`, the support of `trials p hp` is all of `ℕ → Bool`. -/
theorem trials_support_univ (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (trials p hp).support = Set.univ := by
  have := trials_isOpenPos p hp hp0 hp1
  exact Measure.support_eq_univ

/-- `Statement:` ⊥ of `ℕ → Bool` is in the support of `trials p hp` iff `p < 1`; both directions,
no lower bound on `p`. -/
theorem bot_mem_support_iff (p : NNReal) (hp : p ≤ 1) :
    (⊥ : ℕ → Bool) ∈ (trials p hp).support ↔ p < 1 := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h
    by_contra hp1
    have hp1 : p = 1 := le_antisymm hp (not_lt.1 hp1)
    have := h (PiNat.cylinder ⊥ 1)
      ((PiNat.isOpen_cylinder (fun _ : ℕ => Bool) ⊥ 1).mem_nhds (PiNat.self_mem_cylinder _ _))
    rw [trials_cyl] at this
    simp [hp1] at this
  · intro hp1 U hU
    obtain ⟨_, ⟨x, n, rfl⟩, hb, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).mem_nhds_iff.1 hU
    rw [← PiNat.mem_cylinder_iff_eq.1 hb] at hsub
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [trials_cyl]
    have hb : ∀ i, (⊥ : ℕ → Bool) i = false := fun _ => rfl
    simp only [hb, Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_range]
    exact ENNReal.pow_pos (ENNReal.coe_pos.2 (tsub_pos_of_lt hp1)) n

-- Statement: CONTROL, `p < 1` is needed: under `trials 1`, ⊥ of `ℕ → Bool` is not in the support.
example : (⊥ : ℕ → Bool) ∉ (trials 1 le_rfl).support := by
  rw [bot_mem_support_iff]; exact lt_irrefl 1

-- Statement: CONTROL, `0 < p` is needed: under `trials 0`, ⊥ of `ℕ → Bool` is in the support and
-- the firing tapes are null.
example : (⊥ : ℕ → Bool) ∈ (trials 0 zero_le_one).support ∧
    trials 0 zero_le_one {w | ∃ k, w k = true} = 0 := by
  refine ⟨(bot_mem_support_iff 0 _).2 zero_lt_one, ?_⟩
  have e : {w : ℕ → Bool | ∃ k, w k = true} = ⋃ k, fires k := by ext w; simp [fires]
  rw [e]
  exact measure_iUnion_null fun k => by rw [trials_fires]; simp

/-! ### § II. Null and not random -/

/-- `Statement:` if `0 < p`, `trials p hp`-almost every tape fires somewhere. -/
theorem ae_firesOnce (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ∀ᵐ w ∂(trials p hp), ∃ k, w k = true :=
  (ae_iff_measure_eq isOpen_fires_once.measurableSet.nullMeasurableSet).2
    (by rw [trials_fires_once p hp hp0, measure_univ])

/-- `Statement:` if `0 < p`, `{⊥}` of `ℕ → Bool` is `trials p hp`-null. -/
theorem trials_bot_null (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    trials p hp {(⊥ : ℕ → Bool)} = 0 := by
  have h := ae_firesOnce p hp hp0
  rw [ae_iff] at h
  refine measure_mono_null (fun w hw => ?_) h
  rw [Set.mem_singleton_iff] at hw
  subst hw
  rintro ⟨k, hk⟩
  simp at hk

-- Statement: CONTROL, the only tape that never fires is ⊥ of `ℕ → Bool`; both directions.
example (w : ℕ → Bool) : (¬ ∃ k, w k = true) ↔ w = ⊥ := by
  constructor
  · intro h; funext k
    cases hk : w k
    · rfl
    · exact absurd ⟨k, hk⟩ h
  · rintro rfl ⟨k, hk⟩
    simp at hk

/-- `Statement:` if `0 < p`, ⊥ of `ℕ → Bool` is not Martin-Löf random for `trials p hp`. -/
theorem bot_not_MLRandom (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ¬ MLRandom (trials p hp) (⊥ : ℕ → Bool) := fun h => by
  have h1 := fires_io_of_avoids p hp hp0 _ (fun _ hU => hU) ⊥
    (zeroBlockTypical_of_MLRandom p hp ⊥ h)
  exact (not_mem_limsup_fires_iff ⊥).2 ⟨0, fun k _ => rfl⟩ h1

/-- `Statement:` the tapes Martin-Löf random for `trials p hp` that fire somewhere. -/
def randFiring (p : NNReal) (hp : p ≤ 1) : Set (ℕ → Bool) :=
  {w | MLRandom (trials p hp) w ∧ ∃ k, w k = true}

/-- `Statement:` if `0 < p < 1`, ⊥ of `ℕ → Bool` is in the closure of `randFiring p hp`. -/
theorem bot_mem_closure_randFiring (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (⊥ : ℕ → Bool) ∈ closure (randFiring p hp) := by
  rw [mem_closure_iff_nhds]
  intro t ht
  have hpos := (Measure.mem_support_iff_forall _).1 ((bot_mem_support_iff p hp).2 hp1) t ht
  have hae : ∀ᵐ w ∂(trials p hp), w ∈ randFiring p hp :=
    (mlRandom_ae (trials p hp)).and (ae_firesOnce p hp hp0)
  rw [ae_iff] at hae
  by_contra hne
  exact hpos.ne' (measure_mono_null (fun w hw hs => hne ⟨w, hw, hs⟩) hae)

/-- `Statement:` if `0 < p < 1`, the Martin-Löf random tapes for `trials p hp` are dense. -/
theorem dense_MLRandom (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Dense {w | MLRandom (trials p hp) w} := by
  have := trials_isOpenPos p hp hp0 hp1
  rw [dense_iff_inter_open]
  intro U hU hne
  have hpos := hU.measure_pos (trials p hp) hne
  have hae := mlRandom_ae (trials p hp)
  rw [ae_iff] at hae
  by_contra hn
  exact hpos.ne' (measure_mono_null (fun w hw hs => hn ⟨w, hw, hs⟩) hae)

/-! ### § III. The wait, as a value in `ℕ∞` -/

/-- `Statement:` `waitENat ∘ det` tends to ⊤ of `ℕ∞` at ⊥ of `ℕ → Bool`. -/
theorem wait_tendsto_top_at_bot :
    Tendsto (fun w : ℕ → Bool => waitENat (det w)) (𝓝 ⊥) (𝓝 ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N
  filter_upwards [(PiNat.isOpen_cylinder (fun _ : ℕ => Bool) ⊥ (N + 1)).mem_nhds
    (PiNat.self_mem_cylinder _ _)] with w hw
  have h1 : ofNat (N + 1) ≤ det w := (ofNat_le_det_iff w (N + 1)).2 fun k hk => by
    simpa using hw k hk
  have h2 := (natCast_le_waitENat_iff (N + 1) (det w)).2 h1
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self N) h2

/-- `Statement:` a tape that fires somewhere has `waitENat (det w) ≠ ⊤`. -/
theorem wait_ne_top_of_fires (w : ℕ → Bool) (h : ∃ k, w k = true) : waitENat (det w) ≠ ⊤ := by
  obtain ⟨k, hk⟩ := h
  intro htop
  have := (natCast_le_waitENat_iff (k + 1) (det w)).1 (htop ▸ le_top)
  have := (ofNat_le_det_iff w (k + 1)).1 this k (Nat.lt_succ_self k)
  rw [hk] at this; cases this

/-- `Statement:` `waitENat (det ⊥) = ⊤`, at ⊥ of `ℕ → Bool`. -/
theorem wait_bot : waitENat (det (⊥ : ℕ → Bool)) = ⊤ := by
  rw [det_poles.1]; exact waitENat.map_top

/-- `Statement:` if `0 < p < 1`, a sequence in `randFiring p hp`, each of finite wait, tends to ⊥ of
`ℕ → Bool` with waits tending to ⊤ of `ℕ∞`; ⊥ is null, not random, in the support, of wait ⊤. -/
theorem pole_within_ensemble (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ u : ℕ → (ℕ → Bool), (∀ n, u n ∈ randFiring p hp) ∧ (∀ n, waitENat (det (u n)) ≠ ⊤) ∧
      Tendsto u atTop (𝓝 ⊥) ∧ Tendsto (fun n => waitENat (det (u n))) atTop (𝓝 ⊤)) ∧
    trials p hp {(⊥ : ℕ → Bool)} = 0 ∧ ¬ MLRandom (trials p hp) ⊥ ∧
    (⊥ : ℕ → Bool) ∈ (trials p hp).support ∧ waitENat (det (⊥ : ℕ → Bool)) = ⊤ := by
  have hcl := bot_mem_closure_randFiring p hp hp0 hp1
  rw [mem_closure_iff_nhds] at hcl
  have hex : ∀ n, ∃ w, w ∈ PiNat.cylinder (⊥ : ℕ → Bool) n ∧ w ∈ randFiring p hp := fun n =>
    hcl _ ((PiNat.isOpen_cylinder (fun _ : ℕ => Bool) ⊥ n).mem_nhds (PiNat.self_mem_cylinder _ _))
  choose u hu1 hu2 using hex
  have hlim : Tendsto u atTop (𝓝 ⊥) := by
    rw [tendsto_pi_nhds]
    intro m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    exact (hu1 n m hn).symm
  refine ⟨⟨u, hu2, fun n => wait_ne_top_of_fires _ (hu2 n).2, hlim,
    wait_tendsto_top_at_bot.comp hlim⟩, trials_bot_null p hp hp0, bot_not_MLRandom p hp hp0,
    (bot_mem_support_iff p hp).2 hp1, wait_bot⟩

/-! ### § IV. The wait, as a limit in `NInf` and `Computation` -/

/-- `Statement:` along any pointwise approach to ⊥ of `ℕ → Bool`, `det` eventually passes `ofNat N`,
for every `N`. -/
theorem det_ge_of_approach (u : ℕ → ℕ → Bool) (hu : ∀ m, ∃ n0, ∀ n ≥ n0, u n m = false) (N : ℕ) :
    ∃ n0, ∀ n ≥ n0, ofNat N ≤ det (u n) := by
  induction N with
  | zero => exact ⟨0, fun n _ => (ofNat_le_det_iff _ 0).2 fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hu N
    refine ⟨max a b, fun n hn => (ofNat_le_det_iff _ _).2 fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact (ofNat_le_det_iff _ _).1 (ha n (le_of_max_le_left hn)) k hk
    · exact hb n (le_of_max_le_right hn)

/-- `Statement:` `det`, read in `ℕ → Bool` (the carrier of `NInf`), tends to ⊤ of `NInf` at ⊥. -/
theorem det_tendsto_top_at_bot_limit :
    Tendsto (fun w : ℕ → Bool => (det w).1) (𝓝 ⊥) (𝓝 (⊤ : NInf).1) := by
  rw [tendsto_pi_nhds]; intro m
  apply tendsto_const_nhds.congr'
  filter_upwards [(PiNat.isOpen_cylinder (fun _ : ℕ => Bool) ⊥ (m + 1)).mem_nhds
    (PiNat.self_mem_cylinder _ _)] with w hw
  have h1 : ofNat (m + 1) ≤ det w := (ofNat_le_det_iff w (m + 1)).2 fun k hk => by
    simpa using hw k hk
  rw [NInf.le_def] at h1
  exact (h1 m (by simp [ofNat])).symm

/-- `Statement:` `toComp (det ⊥)` does not terminate, and `toComp (det w)` does for a firing `w`. -/
theorem comp_bot_and_firing (w : ℕ → Bool) (hw : ∃ k, w k = true) :
    ¬ (toComp (det (⊥ : ℕ → Bool))).Terminates ∧ (toComp (det w)).Terminates :=
  ⟨fun h => (by obtain ⟨k, hk⟩ := (toComp_det_terminates_iff _).1 h; cases hk),
    (toComp_det_terminates_iff w).2 hw⟩

/-- `Statement:` if `0 < p < 1`, a sequence in `randFiring p hp`, each of terminating computation,
approaches ⊥ of `ℕ → Bool` pointwise, its `det` passing every `ofNat N`; `toComp (det ⊥)` does not
terminate. -/
theorem pole_within_ensemble_limit (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ u : ℕ → (ℕ → Bool), (∀ n, u n ∈ randFiring p hp) ∧
      (∀ n, (toComp (det (u n))).Terminates) ∧ (∀ m, ∃ n0, ∀ n ≥ n0, u n m = false) ∧
      (∀ N, ∃ n0, ∀ n ≥ n0, ofNat N ≤ det (u n)) ∧ ¬ (toComp (det (⊥ : ℕ → Bool))).Terminates := by
  have hcl := bot_mem_closure_randFiring p hp hp0 hp1
  rw [mem_closure_iff_nhds] at hcl
  have hex : ∀ n, ∃ w, w ∈ PiNat.cylinder (⊥ : ℕ → Bool) n ∧ w ∈ randFiring p hp := fun n =>
    hcl _ ((PiNat.isOpen_cylinder (fun _ : ℕ => Bool) ⊥ n).mem_nhds (PiNat.self_mem_cylinder _ _))
  choose u hu1 hu2 using hex
  have hu : ∀ m, ∃ n0, ∀ n ≥ n0, u n m = false := fun m => ⟨m + 1, fun n hn => hu1 n m (by omega)⟩
  exact ⟨u, hu2, fun n => (comp_bot_and_firing _ (hu2 n).2).2, hu, det_ge_of_approach u hu,
    (comp_bot_and_firing ⊤ ⟨0, rfl⟩).1⟩

/-! ### § V. Shift invariance -/

/-- `Statement:` the subtape of `w` after `k`. -/
def shiftTape (k : ℕ) (w : ℕ → Bool) : ℕ → Bool := fun n => w (k + n)

/-- `Statement:` `shiftTape k` is measurable. -/
theorem measurable_shiftTape (k : ℕ) : Measurable (shiftTape k) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (k + n)

/-- `Statement:` `trials p hp` pushed forward along `shiftTape k` is `trials p hp`. -/
theorem trials_map_shift (p : NNReal) (hp : p ≤ 1) (k : ℕ) :
    (trials p hp).map (shiftTape k) = trials p hp := by
  apply Measure.eq_infinitePi
  intro s t ht
  have hpre : shiftTape k ⁻¹' (↑s : Set ℕ).pi t =
      (↑(s.image (k + ·)) : Set ℕ).pi (fun j => t (j - k)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      have e : k + i - k = i := by omega
      rw [e]; exact h i hi
    · intro h i hi
      have := h (k + i) ⟨i, hi, rfl⟩
      have e : k + i - k = i := by omega
      rw [e] at this; exact this
  rw [Measure.map_apply (measurable_shiftTape k)
      (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    trials, Measure.infinitePi_pi _ (fun j _ => ht _),
    Finset.prod_image (fun a _ b _ h => by simpa using h)]
  refine Finset.prod_congr rfl fun x _ => ?_
  show (PMF.bernoulli p hp).toMeasure (t (k + x - k)) = (PMF.bernoulli p hp).toMeasure (t x)
  rw [Nat.add_sub_cancel_left]

/-- `Statement:` if `0 < p`, the tapes silent from `k` on are `trials p hp`-null. -/
theorem trials_localFloor_null (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (k : ℕ) :
    trials p hp (shiftTape k ⁻¹' {(⊥ : ℕ → Bool)}) = 0 := by
  rw [← Measure.map_apply (measurable_shiftTape k) (measurableSet_singleton _),
    trials_map_shift, trials_bot_null p hp hp0]

/-! ### § VI. The `p = 0` end: the mass of `{⊥}` jumps, every cylinder's mass does not -/

/-- `Statement:` `trials 0 hp` is the point mass at ⊥ of `ℕ → Bool`. -/
theorem trials_zero_eq_dirac (hp : (0 : NNReal) ≤ 1) :
    trials 0 hp = Measure.dirac (⊥ : ℕ → Bool) := by
  have hb : PMF.bernoulli (0 : NNReal) hp = PMF.pure false := by
    ext b; cases b <;> simp [PMF.bernoulli_apply, PMF.pure_apply]
  rw [trials, hb, PMF.toMeasure_pure, Measure.infinitePi_dirac]; rfl

/-- `Statement:` `trials 1 hp` is the point mass at ⊤ of `ℕ → Bool`; the named form of the
`example` after `interior_of_MLRandom` in `ZeroParadox/Information/TwoRequirements.lean`. -/
theorem trials_one_eq_dirac (hp : (1 : NNReal) ≤ 1) :
    trials 1 hp = Measure.dirac (⊤ : ℕ → Bool) := by
  have hb : PMF.bernoulli (1 : NNReal) hp = PMF.pure true := by
    ext b; cases b <;> simp [PMF.bernoulli_apply, PMF.pure_apply]
  rw [trials, hb, PMF.toMeasure_pure, Measure.infinitePi_dirac]; rfl

/-- `Statement:` `{⊥}` of `ℕ → Bool` has `trials 0 hp` mass one. -/
theorem trials_zero_bot (hp : (0 : NNReal) ≤ 1) : trials 0 hp {(⊥ : ℕ → Bool)} = 1 := by
  rw [trials_zero_eq_dirac]; simp

/-- `Statement:` the support of the point mass at a tape `x` is `{x}`. -/
theorem support_dirac_tape (x : ℕ → Bool) : (Measure.dirac x).support = {x} := by
  ext y
  rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hU : ({x}ᶜ : Set (ℕ → Bool)) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hne
    have := h _ hU
    simp at this
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact zero_lt_one

/-- `Statement:` the support of `trials 0 hp` is `{⊥}` of `ℕ → Bool`. -/
theorem trials_zero_support (hp : (0 : NNReal) ≤ 1) :
    (trials 0 hp).support = {(⊥ : ℕ → Bool)} := by
  rw [trials_zero_eq_dirac, support_dirac_tape]

/-- `Statement:` the support of `trials 1 hp` is `{⊤}` of `ℕ → Bool`. -/
theorem trials_one_support (hp : (1 : NNReal) ≤ 1) :
    (trials 1 hp).support = {(⊤ : ℕ → Bool)} := by
  rw [trials_one_eq_dirac, support_dirac_tape]

/-- `Statement:` `{⊥}` of `ℕ → Bool` has mass one at `p = 0` and mass zero at every `p > 0`. -/
theorem trials_bot_mass_jump :
    (∀ hp : (0 : NNReal) ≤ 1, trials 0 hp {(⊥ : ℕ → Bool)} = 1) ∧
    (∀ (p : NNReal) (hp : p ≤ 1), 0 < p → trials p hp {(⊥ : ℕ → Bool)} = 0) :=
  ⟨trials_zero_bot, fun p hp hp0 => trials_bot_null p hp hp0⟩

/-- `Statement:` the mass of `{⊥}` of `ℕ → Bool`, total on `NNReal` by clamping `p` to `[0, 1]`. -/
noncomputable def botMass (p : NNReal) : ENNReal :=
  trials (min p 1) (min_le_right _ _) {(⊥ : ℕ → Bool)}

/-- `Statement:` `botMass 0 = 1`. -/
theorem botMass_zero : botMass 0 = 1 := by
  unfold botMass
  have e : min (0 : NNReal) 1 = 0 := min_eq_left zero_le_one
  simp only [e]
  exact trials_zero_bot _

/-- `Statement:` `botMass p = 0` for `0 < p`. -/
theorem botMass_pos {p : NNReal} (hp0 : 0 < p) : botMass p = 0 :=
  trials_bot_null _ _ (lt_min hp0 zero_lt_one)

/-- `Statement:` `botMass` tends to 0 from the right of `p = 0`, and `botMass 0 = 1`. -/
theorem botMass_tendsto_right :
    Tendsto botMass (𝓝[>] 0) (𝓝 0) ∧ botMass 0 = 1 := by
  refine ⟨tendsto_const_nhds.congr' ?_, botMass_zero⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (botMass_pos hp).symm

/-- `Statement:` `botMass` is not continuous at `p = 0`. -/
theorem botMass_not_continuousAt_zero : ¬ ContinuousAt botMass 0 := by
  intro hc
  have hcl : (0 : NNReal) ∈ closure (Set.Ioi 0) := by
    rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact Set.mem_Ici.2 le_rfl
  have h := mem_closure_image hc hcl
  have himg : botMass '' Set.Ioi 0 ⊆ {0} := by
    rintro _ ⟨p, hp, rfl⟩; exact botMass_pos hp
  have := closure_mono himg h
  rw [closure_singleton, botMass_zero] at this
  simp at this

/-- `Statement:` the support of `trials p hp` is `{⊥}` at `p = 0`, all of `ℕ → Bool` for
`0 < p < 1`, and `{⊤}` at `p = 1`. -/
theorem bot_support_three :
    (∀ hp : (0 : NNReal) ≤ 1, (trials 0 hp).support = {(⊥ : ℕ → Bool)}) ∧
    (∀ (p : NNReal) (hp : p ≤ 1), 0 < p → p < 1 → (trials p hp).support = Set.univ) ∧
    (∀ hp : (1 : NNReal) ≤ 1, (trials 1 hp).support = {(⊤ : ℕ → Bool)}) :=
  ⟨trials_zero_support, fun p hp h0 h1 => trials_support_univ p hp h0 h1, trials_one_support⟩

/-- `Statement:` CONTROL, at `p = 1` `{⊥}` of `ℕ → Bool` is null and ⊥ is outside the support. -/
theorem p_one_control (hp : (1 : NNReal) ≤ 1) :
    trials 1 hp {(⊥ : ℕ → Bool)} = 0 ∧ (⊥ : ℕ → Bool) ∉ (trials 1 hp).support :=
  ⟨trials_bot_null 1 hp zero_lt_one, by rw [bot_mem_support_iff]; exact lt_irrefl 1⟩

/-- `Statement:` ⊥ of `ℕ → Bool` is in the support of the clamped `trials` iff `p < 1`; both
directions. -/
theorem bot_mem_support_clamped (p : NNReal) :
    (⊥ : ℕ → Bool) ∈ (trials (min p 1) (min_le_right _ _)).support ↔ p < 1 := by
  rw [bot_mem_support_iff]
  constructor
  · intro h; by_contra h'; push Not at h'; rw [min_eq_right h'] at h; exact lt_irrefl _ h
  · intro h; rwa [min_eq_left h.le]

/-- `Statement:` the clamped `trials` mass of the length-`n` cylinder at ⊥ of `ℕ → Bool`. -/
noncomputable def cylMass (n : ℕ) (p : NNReal) : ENNReal :=
  trials (min p 1) (min_le_right _ _) (PiNat.cylinder (⊥ : ℕ → Bool) n)

/-- `Statement:` `cylMass n p = (1 - min p 1) ^ n`. -/
theorem cylMass_eq (n : ℕ) (p : NNReal) :
    cylMass n p = (((1 - min p 1 : NNReal)) : ENNReal) ^ n := by
  unfold cylMass
  rw [trials_cyl]
  have hb : ∀ i, (⊥ : ℕ → Bool) i = false := fun _ => rfl
  simp only [hb, Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_range]

/-- `Statement:` `cylMass n` is continuous in `p`. -/
theorem cylMass_continuous (n : ℕ) : Continuous (cylMass n) := by
  have : cylMass n = fun p => (((1 - min p 1 : NNReal)) : ENNReal) ^ n := funext (cylMass_eq n)
  rw [this]
  exact (ENNReal.continuous_pow n).comp
    (ENNReal.continuous_coe.comp (continuous_const.sub (continuous_id.min continuous_const)))

/-- `Statement:` `botMass p` is the infimum over `n` of `cylMass n p`. `Reading:` each term is
continuous in `p` (`cylMass_continuous`) and the infimum is not (`botMass_not_continuousAt_zero`). -/
theorem botMass_eq_iInf (p : NNReal) : botMass p = ⨅ n, cylMass n p := by
  unfold botMass cylMass
  have e : {(⊥ : ℕ → Bool)} = ⋂ n, PiNat.cylinder (⊥ : ℕ → Bool) n := by
    ext y; simp only [Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · rintro rfl n; exact PiNat.self_mem_cylinder _ _
    · intro h; funext k; exact h (k + 1) k (Nat.lt_succ_self k)
  rw [e]
  refine Antitone.measure_iInter (fun a b hab y hy i hi => hy i (lt_of_lt_of_le hi hab))
    (fun n => (PiNat.isOpen_cylinder (fun _ : ℕ => Bool) ⊥ n).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩

-- `Statement:` `botMass` is upper semicontinuous: an infimum of continuous functions is upper
-- semicontinuous and need not be continuous (Mathlib `upperSemicontinuous_iInf`).
example : UpperSemicontinuous botMass := by
  rw [show botMass = fun p => ⨅ n, cylMass n p from funext botMass_eq_iInf]
  exact upperSemicontinuous_iInf fun n => (cylMass_continuous n).upperSemicontinuous

/-! ### § VII. The limit with explicit witnesses: no measure in the statement -/

/-- `Statement:` the tape firing exactly at stage `n`. -/
def fireAt (n : ℕ) : ℕ → Bool := fun k => decide (k = n)

/-- `Statement:` `det (fireAt n) = ofNat n`, each `fireAt n` fires and its run halts, the family
approaches ⊥ of `ℕ → Bool` pointwise with `det` passing every `ofNat N`, and ⊥'s run does not halt. -/
theorem pole_limit_explicit :
    (∀ n, det (fireAt n) = ofNat n) ∧ (∀ n, ∃ k, fireAt n k = true) ∧
      (∀ n, (toComp (det (fireAt n))).Terminates) ∧
      (∀ m, ∃ n0, ∀ n ≥ n0, fireAt n m = false) ∧
      (∀ N, ∃ n0, ∀ n ≥ n0, ofNat N ≤ det (fireAt n)) ∧
      ¬ (toComp (det (⊥ : ℕ → Bool))).Terminates := by
  have hf : ∀ n, ∃ k, fireAt n k = true := fun n => ⟨n, decide_eq_true rfl⟩
  have hu : ∀ m, ∃ n0, ∀ n ≥ n0, fireAt n m = false :=
    fun m => ⟨m + 1, fun n hn => decide_eq_false (Nat.ne_of_lt hn)⟩
  exact ⟨det_fire, hf, fun n => (toComp_det_terminates_iff _).2 (hf n), hu,
    det_ge_of_approach fireAt hu, (comp_bot_and_firing ⊤ ⟨0, rfl⟩).1⟩

/-- `Statement:` `pole_within_ensemble_limit`'s conclusion with `u n ∈ randFiring p hp` weakened to
"`u n` fires somewhere": no `trials`, no `MLRandom` in the statement. -/
theorem stmtLimitNoRand_holds :
    ∃ u : ℕ → (ℕ → Bool), (∀ n, ∃ k, u n k = true) ∧
      (∀ n, (toComp (det (u n))).Terminates) ∧ (∀ m, ∃ n0, ∀ n ≥ n0, u n m = false) ∧
      (∀ N, ∃ n0, ∀ n ≥ n0, ofNat N ≤ det (u n)) ∧ ¬ (toComp (det (⊥ : ℕ → Bool))).Terminates :=
  let h := pole_limit_explicit
  ⟨fireAt, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `Statement:` CONTROL, for `0 < p`, no `fireAt n` is Martin-Löf random for `trials p hp`: each
is silent from `n + 1` on. -/
theorem fireAt_not_MLRandom (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (n : ℕ) :
    ¬ MLRandom (trials p hp) (fireAt n) := fun h => by
  have h1 := fires_io_of_avoids p hp hp0 _ (fun _ hU => hU) (fireAt n)
    (zeroBlockTypical_of_MLRandom p hp _ h)
  refine (not_mem_limsup_fires_iff _).2 ⟨n + 1, fun k hk => ?_⟩ h1
  exact decide_eq_false (by omega)

/-! ### § VIII. A heat-bath rate supplies `0 < p`
`Reading:` this RELOCATES the residual hypothesis `0 < p` of `trials_fires_once` into the choice of
the rate's form; it does not remove it. `glauberExciteNN_pos` is `Real.sigmoid_pos`: positivity comes
from the sigmoid's codomain `(0, 1)` at every `ΔE` and `T`, and no theorem here consumes `T > 0`. At
`T = 0` Lean's `x / 0 = 0` gives the junk rate `1 / 2` (the CONTROL below); `T > 0` enters only as
the filter `𝓝[>] 0` of `glauberExcite_tendsto_zero`. Any rate with values in `(0, 1]` does the same
job, so the sigmoid has no special role. The form is the heat-bath (Glauber-type) occupation of one
site: `glauberExcite ΔE T` is `1 − p(σ, w)` of Levin, Peres and Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., § 3.3.5, eq. (3.11), p. 45, with `ΔE = 2S` and `β = 1 / T`; after R. J. Glauber,
J. Math. Phys. 4, 294 (1963). -/

/-- `Statement:` `Real.sigmoid (-(ΔE / T))`. `Reading:` excitation across a gap `ΔE` at temperature `T`. -/
noncomputable def glauberExcite (ΔE T : ℝ) : ℝ := Real.sigmoid (-(ΔE / T))

/-- `Statement:` `glauberExcite ΔE T` as an `NNReal`. -/
noncomputable def glauberExciteNN (ΔE T : ℝ) : NNReal :=
  ⟨glauberExcite ΔE T, (Real.sigmoid_pos _).le⟩

/-- `Statement:` `glauberExciteNN ΔE T ≤ 1`. -/
theorem glauberExciteNN_le_one (ΔE T : ℝ) : glauberExciteNN ΔE T ≤ 1 :=
  show glauberExcite ΔE T ≤ 1 from (Real.sigmoid_lt_one _).le

/-- `Statement:` `0 < glauberExciteNN ΔE T`. -/
theorem glauberExciteNN_pos (ΔE T : ℝ) : 0 < glauberExciteNN ΔE T :=
  show 0 < glauberExcite ΔE T from Real.sigmoid_pos _

/-- `Statement:` at every `ΔE` and `T`, the tapes that fire somewhere have
    `trials (glauberExciteNN ΔE T)` measure one. -/
theorem glauber_fires_once (ΔE T : ℝ) :
    trials (glauberExciteNN ΔE T) (glauberExciteNN_le_one ΔE T) {w | ∃ k, w k = true} = 1 :=
  trials_fires_once _ _ (glauberExciteNN_pos ΔE T)

/-- `Statement:` at every `ΔE` and `T`, `trials (glauberExciteNN ΔE T)`-almost every tape fires. -/
theorem glauber_ae_fires (ΔE T : ℝ) :
    ∀ᵐ w ∂(trials (glauberExciteNN ΔE T) (glauberExciteNN_le_one ΔE T)), ∃ k, w k = true :=
  ae_firesOnce _ _ (glauberExciteNN_pos ΔE T)

/-- `Statement:` at every `ΔE` and `T`, `botMass (glauberExciteNN ΔE T) = 0`. -/
theorem glauber_botMass (ΔE T : ℝ) : botMass (glauberExciteNN ΔE T) = 0 :=
  botMass_pos (glauberExciteNN_pos ΔE T)

/-- `Statement:` if `0 < ΔE`, `glauberExcite ΔE T → 0` as `T → 0⁺`. -/
theorem glauberExcite_tendsto_zero {ΔE : ℝ} (hΔ : 0 < ΔE) :
    Tendsto (glauberExcite ΔE) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => ΔE / T) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hΔ tendsto_inv_nhdsGT_zero |>.congr (fun T => by ring)
  exact Real.tendsto_sigmoid_atBot.comp (tendsto_neg_atTop_atBot.comp h1)

/-- `Statement:` if `0 < ΔE`: `botMass (glauberExciteNN ΔE T) = 0` at every `T`,
    `glauberExcite ΔE T → 0` as `T → 0⁺`, and `botMass 0 = 1`. -/
theorem glauber_jump {ΔE : ℝ} (hΔ : 0 < ΔE) :
    (∀ T, botMass (glauberExciteNN ΔE T) = 0) ∧ Tendsto (glauberExcite ΔE) (𝓝[>] 0) (𝓝 0)
      ∧ botMass 0 = 1 :=
  ⟨glauber_botMass ΔE, glauberExcite_tendsto_zero hΔ, botMass_zero⟩

-- Statement: CONTROL, `glauberExcite ΔE 0 = 1 / 2`: Lean's `x / 0 = 0`, so `T = 0` is reached
-- only as the limit `T → 0⁺` of `glauberExcite_tendsto_zero`, never by substitution.
example (ΔE : ℝ) : glauberExcite ΔE 0 = 1 / 2 := by
  simp [glauberExcite, Real.sigmoid]
  norm_num

/-! ### § IX. Two charts of firing: modulo null sets, and tape by tape
`Reading:` CARRIER. Quotient chart: predicates on tapes read in `Germ (ae (trials p hp)) Prop`, equal
when they agree off a `trials p hp`-null set. Pointwise chart: predicates read at each tape. Firing
somewhere fails at ⊥ of `ℕ → Bool` and at no other tape (the § II CONTROL `example`); for `0 < p`
that tape is null, and the quotient forgets it along with every other null set, the tapes silent
from `k` on among them (`trials_localFloor_null`). The two charts are the almost-surely versus surely
distinction. Prior art: on measurable predicates the quotient chart is the Boolean algebra Σ modulo
its null ideal, which underlies the measure algebra of `trials p hp` (Fremlin, *Measure Theory* Vol. 3, §321H, named in §321I). -/

/-- `Statement:` if `0 < p ≤ 1` and `φ : Bool → L` sends `false` to ⊥ of `L` and `true` to a point
other than ⊥ of `L`, then `trials p hp`-almost every tape `w` fires and gives `t_snap_of_fires_once`'s
conclusion. One way. Against `snap_ae_of_firstStep` it has no `BotHasFirstStep L` hypothesis AND no
cover `bot ⋖ S 1` in its conclusion, and `φ` is given rather than produced. -/
theorem snap_ae_fixed_phi {L : Type*} [ZPSemilattice L] (φ : Bool → L)
    (hφ0 : φ false = ZPSemilattice.bot) (hφ1 : φ true ≠ ZPSemilattice.bot)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ∀ᵐ w ∂(trials p hp), ∃ hw : ∃ k, w k = true,
      let S := φ ∘ firedRun w hw
      S 0 = ZPSemilattice.bot ∧ S 1 ≠ S 0 ∧ ZPSemilattice.IsStateSequence S ∧
        (S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ ZPSemilattice.join (S 0) (S 1) = S 1) := by
  filter_upwards [ae_firesOnce p hp hp0] with w hw
  exact ⟨hw, t_snap_of_fires_once φ hφ0 hφ1 w hw⟩

/-- `Statement:` if `0 < p ≤ 1`, the set of tapes that fire somewhere is `trials p hp`-almost
everywhere equal to `Set.univ`. -/
theorem fires_ae_eq_univ (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    {w : ℕ → Bool | ∃ k, w k = true} =ᵐ[trials p hp] (Set.univ : Set (ℕ → Bool)) :=
  (ae_eq_univ_iff_measure_eq isOpen_fires_once.measurableSet.nullMeasurableSet).2
    (by rw [trials_fires_once p hp hp0, measure_univ])

/-- `Statement:` if `0 < p ≤ 1`, the predicate "fires somewhere" is ⊤ of
`Germ (ae (trials p hp)) Prop`. -/
theorem fires_germ_eq_top (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ((fun w : ℕ → Bool => ∃ k, w k = true : (ℕ → Bool) → Prop) :
      Germ (ae (trials p hp)) Prop) = ⊤ := by
  show ((fun w : ℕ → Bool => ∃ k, w k = true : (ℕ → Bool) → Prop) : Germ (ae (trials p hp)) Prop)
    = ((fun _ => True : (ℕ → Bool) → Prop) : Germ (ae (trials p hp)) Prop)
  refine Germ.coe_eq.2 ?_
  filter_upwards [ae_firesOnce p hp hp0] with w hw
  exact propext ⟨fun _ => trivial, fun _ => hw⟩

/-- `Statement:` under `snap_ae_fixed_phi`'s hypotheses, the predicate "`w` fires and gives
`t_snap_of_fires_once`'s conclusion" is ⊤ of `Germ (ae (trials p hp)) Prop`. -/
theorem snap_germ_eq_top {L : Type*} [ZPSemilattice L] (φ : Bool → L)
    (hφ0 : φ false = ZPSemilattice.bot) (hφ1 : φ true ≠ ZPSemilattice.bot)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ((fun w : ℕ → Bool => ∃ hw : ∃ k, w k = true,
        let S := φ ∘ firedRun w hw
        S 0 = ZPSemilattice.bot ∧ S 1 ≠ S 0 ∧ ZPSemilattice.IsStateSequence S ∧
          (S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ ZPSemilattice.join (S 0) (S 1) = S 1) : (ℕ → Bool) → Prop)
      : Germ (ae (trials p hp)) Prop) = ⊤ := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [snap_ae_fixed_phi φ hφ0 hφ1 p hp hp0] with w hw
  exact propext ⟨fun _ => trivial, fun _ => hw⟩

/-- `Statement:` CONTROL, for every `φ : Bool → L`, at ⊥ of `ℕ → Bool` (the all-`false` tape) no
proof that it fires exists, so no `φ ∘ firedRun` from it steps at index 1. -/
theorem snap_fails_at_allFalse {L : Type*} [ZPSemilattice L] (φ : Bool → L) :
    ¬ ∃ hw : ∃ k, (fun _ => false : ℕ → Bool) k = true,
      (φ ∘ firedRun (fun _ => false) hw) 1 ≠ (φ ∘ firedRun (fun _ => false) hw) 0 :=
  fun ⟨⟨_, h⟩, _⟩ => Bool.false_ne_true h

/-- `Statement:` CONTROL, if `0 < p ≤ 1`, `trials p hp`-almost every tape fires somewhere, and not
every tape does. -/
theorem ae_but_not_every (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    (∀ᵐ w ∂(trials p hp), ∃ k, w k = true) ∧ ¬ ∀ w : ℕ → Bool, ∃ k, w k = true :=
  ⟨ae_firesOnce p hp hp0, fun h => by obtain ⟨k, hk⟩ := h (fun _ => false); simp at hk⟩

/-- `Statement:` CONTROL, along `pure` at the all-`false` tape (⊥ of `ℕ → Bool`), the predicate
"fires somewhere" is ⊥ of that filter's `Germ _ Prop`. -/
theorem fires_germ_pure_bot :
    ((fun w : ℕ → Bool => ∃ k, w k = true : (ℕ → Bool) → Prop)
      : Germ (pure (fun _ => false : ℕ → Bool)) Prop) = ⊥ := by
  show _ = ((fun _ => False : (ℕ → Bool) → Prop) : Germ (pure (fun _ => false : ℕ → Bool)) Prop)
  refine Germ.coe_eq.2 ?_
  rw [EventuallyEq, eventually_pure]
  simp

/-- `Statement:` CONTROL, `trials 0 hp`-almost every tape fires nowhere. -/
theorem never_fires_ae_zero (hp : (0 : NNReal) ≤ 1) :
    ∀ᵐ w ∂(trials 0 hp), ¬ ∃ k, w k = true := by
  rw [ae_iff]
  simp only [not_not]
  have e : {w : ℕ → Bool | ∃ k, w k = true} = ⋃ k, fires k := by ext w; simp [fires]
  rw [e]
  exact measure_iUnion_null fun k => by rw [trials_fires]; simp

/-- `Statement:` CONTROL, the predicate "fires somewhere" is ⊥ of `Germ (ae (trials 0 hp)) Prop`. -/
theorem fires_germ_eq_bot_zero (hp : (0 : NNReal) ≤ 1) :
    ((fun w : ℕ → Bool => ∃ k, w k = true : (ℕ → Bool) → Prop) :
      Germ (ae (trials 0 hp)) Prop) = ⊥ := by
  show _ = ((fun _ => False : (ℕ → Bool) → Prop) : Germ (ae (trials 0 hp)) Prop)
  refine Germ.coe_eq.2 ?_
  filter_upwards [never_fires_ae_zero hp] with w hw
  exact propext ⟨fun h => hw h, False.elim⟩

/-- `Statement:` CONTROL, for every `p ≤ 1`, ⊤ ≠ ⊥ in `Germ (ae (trials p hp)) Prop`. -/
theorem germ_top_ne_bot (p : NNReal) (hp : p ≤ 1) :
    (⊤ : Germ (ae (trials p hp)) Prop) ≠ ⊥ := by
  intro h
  have := Germ.coe_eq.1 h
  have hne : (ae (trials p hp)).NeBot := inferInstance
  obtain ⟨w, hw⟩ := this.exists
  simp at hw

/-! ### § X. The depth law: Haar measure on ℤ_[2] and `trials` through the digit tape
`Reading:` textbook mathematics, no novelty: the waiting time of a Bernoulli tape is geometric, and
on ℤ_[2] the 2-adic valuation under Haar measure is geometric with ratio `1 / 2`. Haar measure on ℤ_p
is the law of the i.i.d. uniform digit series (Kabluchko–Marynych, arXiv:2311.05369, eq. (2.1)); § X
proves only its depth marginal, through `padicTape`; that
`padicTape` carries Haar measure to `trials 2⁻¹` is not stated here and is deferred. -/

section DepthLaw

/-- `Statement:` `(n : ℕ∞) ≤ q2Val x ↔ 2 ^ n ∣ x`. -/
theorem natCast_le_q2Val_iff (x : ℤ_[2]) (n : ℕ) :
    (n : ℕ∞) ≤ q2Val x ↔ (2 : ℤ_[2]) ^ n ∣ x := by
  rw [q2Val_eq_wait_padicTape, natCast_le_waitENat_iff, ofNat_le_det_padicTape]

/-- `Statement:` `‖x‖ ≤ 2 ^ (-n) ↔ 2 ^ n ∣ x` on ℤ_[2]. -/
theorem norm_le_two_pow_iff_dvd (x : ℤ_[2]) (n : ℕ) :
    ‖x‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) ↔ (2 : ℤ_[2]) ^ n ∣ x := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; simp

/-- `Statement:` `{x | q2Val x = k}` is the shell `measure_ball_diff` measures. -/
theorem q2Val_preimage_eq_shell (k : ℕ) :
    {x : ℤ_[2] | q2Val x = k} =
      {x : ℤ_[2] | ‖x‖ ≤ ((2 : ℕ) : ℝ) ^ (-(k : ℤ))} \
        {x : ℤ_[2] | ‖x‖ ≤ ((2 : ℕ) : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, norm_le_two_pow_iff_dvd, ← natCast_le_q2Val_iff]
  induction q2Val x using ENat.recTopCoe with
  | top => simp
  | coe v => norm_cast; omega

/-- `Statement:` `haarZp {x | q2Val x = k} = (2 ^ k)⁻¹ - (2 ^ (k + 1))⁻¹`, from `measure_ball_diff`. -/
theorem haarZp_q2Val_eq (k : ℕ) :
    haarZp (p := 2) {x : ℤ_[2] | q2Val x = k} =
      ((2 : ENNReal) ^ k)⁻¹ - ((2 : ENNReal) ^ (k + 1))⁻¹ := by
  rw [q2Val_preimage_eq_shell]
  exact_mod_cast measure_ball_diff (p := 2) k

/-- `Statement:` `{w | det w = ofNat n}` is the cylinder of `0ⁿ1`. -/
theorem det_eq_ofNat_set_eq_cylinder (n : ℕ) :
    {w : ℕ → Bool | det w = ofNat n} = PiNat.cylinder (fun i => decide (i = n)) (n + 1) := by
  ext w
  simp only [Set.mem_ofPred_eq, det_eq_ofNat_iff, PiNat.cylinder]
  constructor
  · rintro ⟨hn, hlt⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simp [hlt i h, h.ne]
    · simp [hn]
  · intro h
    refine ⟨by simpa using h n (by omega), fun k hk => by simpa [hk.ne] using h k (by omega)⟩

/-- `Statement:` `trials p hp {w | det w = ofNat n} = (1 - p) ^ n * p`, every `p ≤ 1`. -/
theorem trials_det_eq_ofNat (p : NNReal) (hp : p ≤ 1) (n : ℕ) :
    trials p hp {w | det w = ofNat n} = ((1 - p : NNReal) : ENNReal) ^ n * p := by
  rw [det_eq_ofNat_set_eq_cylinder, trials_cyl, Finset.prod_range_succ]
  simp only [decide_true, ite_true]
  congr 1
  trans ∏ _i ∈ Finset.range n, ((1 - p : NNReal) : ENNReal)
  · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_range.1 hi).ne]
  · rw [Finset.prod_const, Finset.card_range]

/-- `Statement:` for `0 < p ≤ 1`, the first-hit law of `trials p hp` is Mathlib's
    `geometricMeasure`: `trials p hp {w | det w = ofNat n} = geometricMeasure p {n}`. -/
theorem trials_det_eq_geometric (p : NNReal) (hp : p ≤ 1) (hp0 : p ≠ 0) (n : ℕ) :
    trials p hp {w | det w = ofNat n} = ProbabilityTheory.geometricMeasure ⟨p, p.2, hp⟩ {n} := by
  rw [trials_det_eq_ofNat,
    ProbabilityTheory.geometricMeasure_singleton (by simpa [Subtype.ext_iff] using hp0)]
  simp only
  rw [ENNReal.ofReal_mul (pow_nonneg (by simpa using hp) n), ENNReal.ofReal_pow (by simpa using hp),
    ENNReal.ofReal_coe_nnreal, ← NNReal.coe_one, ← NNReal.coe_sub hp, ENNReal.ofReal_coe_nnreal]

/-- `Statement:` the Haar mass of the ℤ_[2] points whose digit tape first fires at `n` equals the
    `trials 2⁻¹` mass of the tapes that first fire at `n`. -/
theorem haarZp_padicTape_det_eq_trials (n : ℕ) :
    haarZp (p := 2) (padicTape ⁻¹' {w | det w = ofNat n}) =
      trials 2⁻¹ (by norm_num) {w | det w = ofNat n} := by
  have hset : padicTape ⁻¹' {w | det w = ofNat n} = {x : ℤ_[2] | q2Val x = n} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, q2Val_eq_wait_padicTape]
    constructor
    · intro h; rw [h, waitENat_ofNat]
    · intro h; rw [← waitENat_ofNat] at h; exact waitENat.injective h
  rw [hset, haarZp_q2Val_eq, trials_det_eq_ofNat]
  have h12 : ((1 - 2⁻¹ : NNReal) : ENNReal) = 2⁻¹ := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
      ENNReal.one_sub_inv_two]
  rw [h12, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ENNReal.inv_pow]
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  rw [pow_succ, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← ENNReal.inv_pow, ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]

-- Statement: CONTROL, at `p = 0` the first-hit law is not `geometricMeasure`'s: Mathlib puts mass
-- `1` at `0` there, and `trials 0` gives `{w | det w = ofNat 0}` mass `0`.
example : trials 0 zero_le_one {w | det w = ofNat 0} = 0 := by
  rw [trials_det_eq_ofNat]; simp

/-- `Statement:` `haarZp {x | q2Val x = k} = 2⁻¹ ^ (k + 1)`. -/
theorem haarZp_q2Val_eq_inv_two_pow (k : ℕ) :
    haarZp (p := 2) {x : ℤ_[2] | q2Val x = k} = (2⁻¹ : ENNReal) ^ (k + 1) := by
  rw [haarZp_q2Val_eq, ENNReal.inv_pow, ENNReal.inv_pow]
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- `Statement:` the real mass of `{x | q2Val x = k}` under `haarZp` is `(1 / 2) ^ (k + 1)`. -/
theorem haarZp_q2Val_toReal (k : ℕ) :
    (haarZp (p := 2) {x : ℤ_[2] | q2Val x = k}).toReal = ((1 : ℝ) / 2) ^ (k + 1) := by
  rw [haarZp_q2Val_eq_inv_two_pow, ENNReal.toReal_pow, ENNReal.toReal_inv]; norm_num

/-- `Statement:` the surprisal `-log₂` of `{x | q2Val x = n}` under `haarZp` is `n + 1` bits. -/
theorem haarZp_q2Val_surprisal (n : ℕ) :
    -Real.logb 2 (haarZp (p := 2) {x : ℤ_[2] | q2Val x = n}).toReal = n + 1 := by
  rw [haarZp_q2Val_toReal, Real.logb_pow, one_div, Real.logb_inv,
    Real.logb_self_eq_one one_lt_two]
  push_cast; ring

/-- `Statement:` the Shannon entropy `∑ₙ pₙ · (-log₂ pₙ)` of the depth law `pₙ = haarZp {q2Val = n}`
    is `2` bits. The form `H = -K ∑ pᵢ log pᵢ` is Shannon, "A Mathematical Theory of Communication",
    Bell System Technical Journal 27 (1948), § 6, Theorem 2, here with `K = 1 / log 2`. -/
theorem haarZp_q2Val_entropy :
    HasSum (fun n : ℕ => (haarZp (p := 2) {x : ℤ_[2] | q2Val x = n}).toReal *
      -Real.logb 2 (haarZp (p := 2) {x : ℤ_[2] | q2Val x = n}).toReal) 2 := by
  simp only [haarZp_q2Val_surprisal]
  simp only [haarZp_q2Val_toReal]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have := (h1.add hasSum_geometric_two).mul_left (1 / 2)
  convert this using 1
  · funext n; ring
  · norm_num

/-- `Statement:` doubling `x ↦ 2 * x` on ℤ_[2] is a measurable embedding. -/
theorem measurableEmbedding_two_mul :
    MeasurableEmbedding (fun x : ℤ_[2] => 2 * x) :=
  ((continuous_const.mul continuous_id).isClosedEmbedding
    (fun _ _ h => mul_left_cancel₀ two_ne_zero h)).measurableEmbedding

/-- `Statement:` the halving, every `S`: `haarZp (2 * S) = 2⁻¹ * haarZp S`. The pulled-back measure
    `S ↦ haarZp (2 * S)` is translation invariant with total mass `haarZp (2ℤ_[2]) = 2⁻¹`, so Haar
    uniqueness (`Measure.isAddLeftInvariant_eq_smul`) makes it `2⁻¹ • haarZp`. -/
theorem haarZp_image_two_mul (S : Set ℤ_[2]) :
    haarZp (p := 2) ((fun x : ℤ_[2] => 2 * x) '' S) = 2⁻¹ * haarZp (p := 2) S := by
  set ν := Measure.comap (fun x : ℤ_[2] => 2 * x) (haarZp (p := 2)) with hνdef
  have hinv : ν.IsAddLeftInvariant := by
    refine ⟨fun a => ?_⟩
    ext T hT
    rw [Measure.map_apply (measurable_const_add a) hT, hνdef,
      measurableEmbedding_two_mul.comap_apply, measurableEmbedding_two_mul.comap_apply]
    have hset : (fun x : ℤ_[2] => 2 * x) '' ((fun x => a + x) ⁻¹' T) =
        (fun y => 2 * a + y) ⁻¹' ((fun x : ℤ_[2] => 2 * x) '' T) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨a + x, hx, by ring⟩
      · rintro ⟨s, hs, h⟩
        exact ⟨s - a, by simpa using hs, by linear_combination h⟩
    rw [hset]; exact measure_preimage_add _ _ _
  have huniv : ν Set.univ = 2⁻¹ := by
    rw [hνdef, measurableEmbedding_two_mul.comap_apply, Set.image_univ]
    have hr : Set.range (fun x : ℤ_[2] => 2 * x) =
        {x : ℤ_[2] | ‖x‖ ≤ ((2 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℤ))} := by
      ext x; rw [Set.mem_ofPred_eq, norm_le_two_pow_iff_dvd, pow_one, Set.mem_range]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    rw [hr, haarZp_ball]; simp
  have := hinv
  have : IsFiniteMeasure ν := ⟨by rw [huniv]; simp⟩
  have hν := Measure.isAddLeftInvariant_eq_smul ν (haarZp (p := 2))
  have hc : ((ν.addHaarScalarFactor (haarZp (p := 2)) : NNReal) : ENNReal) = 2⁻¹ := by
    have h := congrArg (fun m : Measure ℤ_[2] => m Set.univ) hν
    simp only [Measure.smul_apply, measure_univ, huniv] at h
    rw [h]; simp
  rw [← measurableEmbedding_two_mul.comap_apply, ← hνdef, hν, Measure.smul_apply,
    ENNReal.smul_def, hc, smul_eq_mul]

/-- `Statement:` `haarZp {0} = 2⁻¹ * haarZp {0}` on ℤ_[2]: the halving at `S = {0}`, which
    doubling fixes. -/
theorem haarZp_zero_eq_half :
    haarZp (p := 2) {(0 : ℤ_[2])} = 2⁻¹ * haarZp (p := 2) {(0 : ℤ_[2])} := by
  rw [← haarZp_image_two_mul, Set.image_singleton, mul_zero]

/-- `Statement:` `haarZp {0} = 0` on ℤ_[2], from `haarZp_zero_eq_half` and finiteness.
    `Reading:` T. Williamson, "How probable is an infinite sequence of heads?", *Analysis* 67(3)
    (2007) 173–180, eqs (4)–(7), pp. 175–176, has the same shape: an event equal in probability to its
    own half (6) has probability 0 (7), "the probability of an infinite sequence of heads is 0", and
    "Regularity fails". On `ℕ → Bool` the event is `{⊥}`, the never-firing tape (`botMass_pos`); on
    ℤ_[2] it is `{0}`. -/
theorem haarZp_singleton_zero : haarZp (p := 2) {(0 : ℤ_[2])} = 0 := by
  have h := congrArg ENNReal.toReal haarZp_zero_eq_half
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
  have h0 : (haarZp (p := 2) {(0 : ℤ_[2])}).toReal = 0 := by linarith
  rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

-- Statement: CONTROL, a probability measure without translation invariance: `dirac 0` gives `{0}`
-- mass `1`, so `haarZp_singleton_zero` consumes the halving, not probability alone.
example : (Measure.dirac (0 : ℤ_[2])) {0} = 1 := by simp

end DepthLaw

-- Statement: axioms, fifteen of § X's sixteen declarations carry `Classical.choice` (`#print axioms`);
--   `det_eq_ofNat_set_eq_cylinder` measures `[propext, Quot.sound]`.

/-! ### § XI. The digit map carries Haar measure on ℤ_[2] to the fair coin
`Reading:` the full law whose depth marginal is § X's `haarZp_padicTape_det_eq_trials`; prior
formalizations and the fences are in `ZeroParadox/Information/FairCoinLadder.md` § E. -/

section DigitLaw

/-- `Statement:` `x.appr n = y.appr n` iff `padicTape x` and `padicTape y` agree below `n`. -/
theorem appr_eq_iff_padicTape_eq (x y : ℤ_[2]) (n : ℕ) :
    x.appr n = y.appr n ↔ ∀ k < n, padicTape x k = padicTape y k := by
  constructor
  · intro h k hk
    have hx := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
    have hy := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n y)
    have hd : (2 : ℤ_[2]) ^ n ∣ x - y := by
      have := dvd_sub hx hy
      rw [h] at this
      convert this using 1; ring
    have h1 := appr_two_eq_of_dvd ((pow_dvd_pow 2 (Nat.le_of_lt hk)).trans hd)
    have h2 := appr_two_eq_of_dvd ((pow_dvd_pow 2 (Nat.succ_le_of_lt hk)).trans hd)
    simp only [padicTape, h1, h2]
  · intro h
    induction n with
    | zero => simp [PadicInt.appr]
    | succ n ih =>
      rw [appr_two_succ, appr_two_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

/-- `Statement:` the `padicTape` preimage of the cylinder of `padicTape y` of length `n` is the closed
ball `‖x - y‖ ≤ 2 ^ (-n)`. -/
theorem padicTape_preimage_cylinder (y : ℤ_[2]) (n : ℕ) :
    padicTape ⁻¹' PiNat.cylinder (padicTape y) n =
      {x : ℤ_[2] | ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ))} := by
  ext x
  simp only [Set.mem_preimage, PiNat.cylinder, Set.mem_ofPred_eq, norm_le_two_pow_iff_dvd]
  rw [← appr_eq_iff_padicTape_eq]
  constructor
  · intro h
    have hx := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
    have hy := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n y)
    have := dvd_sub hx hy
    rw [h] at this
    convert this using 1; ring
  · exact appr_two_eq_of_dvd

/-- `Statement:` that preimage has `haarZp` mass `(2 ^ n)⁻¹`. -/
theorem haarZp_two_cylinder (y : ℤ_[2]) (n : ℕ) :
    haarZp (p := 2) (padicTape ⁻¹' PiNat.cylinder (padicTape y) n) = ((2 : ENNReal) ^ n)⁻¹ := by
  rw [padicTape_preimage_cylinder]
  have e : {x : ℤ_[2] | ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ))} =
      (fun x => -y + x) ⁻¹' {z : ℤ_[2] | ‖z‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ))} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [neg_add_eq_sub]
  rw [e, measure_preimage_add, haarZp_ball]
  norm_num

/-- `Statement:` every cylinder of length `n` has `fairTape` mass `(2 ^ n)⁻¹`. -/
theorem fairTape_cylinder (w : ℕ → Bool) (n : ℕ) :
    fairTape (PiNat.cylinder w n) = ((2 : ENNReal) ^ n)⁻¹ := by
  rw [fairTape, trials_cyl]
  have hf : ∀ i, (if w i then (((1/2 : NNReal)) : ENNReal) else ((1 - 1/2 : NNReal) : ENNReal))
      = 2⁻¹ := by
    intro i
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun i _ => hf i), Finset.prod_const, Finset.card_range, ENNReal.inv_pow]

/-- `Statement:` the cylinders of `ℕ → Bool` form a π-system. -/
theorem isPiSystem_cylinders :
    IsPiSystem {s : Set (ℕ → Bool) | ∃ (x : ℕ → Bool) (n : ℕ), s = PiNat.cylinder x n} := by
  rintro s ⟨x, n, rfl⟩ t ⟨y, m, rfl⟩ ⟨z, hzx, hzy⟩
  have ex := PiNat.mem_cylinder_iff_eq.1 hzx
  have ey := PiNat.mem_cylinder_iff_eq.1 hzy
  rcases le_total n m with h | h
  · refine ⟨z, m, ?_⟩
    rw [← ex, ← ey]
    exact Set.inter_eq_right.2 (PiNat.cylinder_anti z h)
  · refine ⟨z, n, ?_⟩
    rw [← ex, ← ey]
    exact Set.inter_eq_left.2 (PiNat.cylinder_anti z h)

/-- `Statement:` `padicTape` is measure preserving from `haarZp` on ℤ_[2] to `fairTape`. -/
theorem padicTape_measurePreserving :
    MeasurePreserving padicTape (haarZp (p := 2)) fairTape := by
  have hm : Measurable padicTape := continuous_padicTape.measurable
  refine ⟨hm, ?_⟩
  refine ext_of_generate_finite
    {s : Set (ℕ → Bool) | ∃ (x : ℕ → Bool) (n : ℕ), s = PiNat.cylinder x n} ?_
    isPiSystem_cylinders ?_ ?_
  · rw [BorelSpace.measurable_eq (α := ℕ → Bool)]
    exact (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).borel_eq_generateFrom
  · rintro s ⟨w, n, rfl⟩
    obtain ⟨y, rfl⟩ := padicTape_surjective w
    rw [Measure.map_apply hm (PiNat.isOpen_cylinder _ _ _).measurableSet, haarZp_two_cylinder,
      fairTape_cylinder]
  · rw [Measure.map_apply hm MeasurableSet.univ]; simp

/-- `Statement:` `(haarZp (p := 2)).map padicTape = fairTape`. -/
theorem map_padicTape_haarZp : (haarZp (p := 2)).map padicTape = fairTape :=
  padicTape_measurePreserving.map_eq

-- Statement: § X's marginal at stage `n`, read off `padicTape_measurePreserving`, with `fairTape`
-- in place of `trials 2⁻¹`.
example (n : ℕ) : haarZp (p := 2) (padicTape ⁻¹' {w | det w = ofNat n}) =
    fairTape {w | det w = ofNat n} := by
  have hm : MeasurableSet {w : ℕ → Bool | det w = ofNat n} := by
    rw [det_eq_ofNat_set_eq_cylinder]; exact (PiNat.isOpen_cylinder _ _ _).measurableSet
  exact padicTape_measurePreserving.measure_preimage hm.nullMeasurableSet

-- Statement: CONTROL, `dirac 0` on ℤ_[2] is a probability measure that `padicTape` does not carry
-- to `fairTape`: it gives the preimage of the length-1 cylinder of `padicTape 0` mass 1, where
-- `fairTape` gives that cylinder `(2 ^ 1)⁻¹` (`fairTape_cylinder`).
example : (Measure.dirac (0 : ℤ_[2])) (padicTape ⁻¹' PiNat.cylinder (padicTape 0) 1) = 1 :=
  Measure.dirac_apply_of_mem fun _ _ => rfl

end DigitLaw

-- Statement: axioms, every § XI declaration carries `Classical.choice` (`#print axioms`) except
--   `isPiSystem_cylinders`, `[propext, Quot.sound]`.

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms cyl_eq_pi
#print axioms trials_cyl
#print axioms trials_cyl_pos
#print axioms trials_isOpenPos
#print axioms trials_support_univ
#print axioms bot_mem_support_iff
#print axioms ae_firesOnce
#print axioms trials_bot_null
#print axioms bot_not_MLRandom
#print axioms randFiring
#print axioms bot_mem_closure_randFiring
#print axioms dense_MLRandom
#print axioms wait_tendsto_top_at_bot
#print axioms wait_ne_top_of_fires
#print axioms wait_bot
#print axioms pole_within_ensemble
#print axioms det_ge_of_approach
#print axioms det_tendsto_top_at_bot_limit
#print axioms comp_bot_and_firing
#print axioms pole_within_ensemble_limit
#print axioms shiftTape
#print axioms measurable_shiftTape
#print axioms trials_map_shift
#print axioms trials_localFloor_null
#print axioms trials_zero_eq_dirac
#print axioms trials_one_eq_dirac
#print axioms trials_zero_bot
#print axioms support_dirac_tape
#print axioms trials_zero_support
#print axioms trials_one_support
#print axioms trials_bot_mass_jump
#print axioms botMass
#print axioms botMass_zero
#print axioms botMass_pos
#print axioms botMass_tendsto_right
#print axioms botMass_not_continuousAt_zero
#print axioms bot_support_three
#print axioms p_one_control
#print axioms bot_mem_support_clamped
#print axioms cylMass
#print axioms cylMass_eq
#print axioms cylMass_continuous
#print axioms botMass_eq_iInf
#print axioms fireAt
#print axioms pole_limit_explicit
#print axioms stmtLimitNoRand_holds
#print axioms fireAt_not_MLRandom
#print axioms glauberExcite
#print axioms glauberExciteNN
#print axioms glauberExciteNN_le_one
#print axioms glauberExciteNN_pos
#print axioms glauber_fires_once
#print axioms glauber_ae_fires
#print axioms glauber_botMass
#print axioms glauberExcite_tendsto_zero
#print axioms glauber_jump
#print axioms snap_ae_fixed_phi
#print axioms fires_ae_eq_univ
#print axioms fires_germ_eq_top
#print axioms snap_germ_eq_top
#print axioms snap_fails_at_allFalse
#print axioms ae_but_not_every
#print axioms fires_germ_pure_bot
#print axioms never_fires_ae_zero
#print axioms fires_germ_eq_bot_zero
#print axioms germ_top_ne_bot
#print axioms natCast_le_q2Val_iff
#print axioms norm_le_two_pow_iff_dvd
#print axioms q2Val_preimage_eq_shell
#print axioms haarZp_q2Val_eq
#print axioms det_eq_ofNat_set_eq_cylinder
#print axioms trials_det_eq_ofNat
#print axioms trials_det_eq_geometric
#print axioms haarZp_padicTape_det_eq_trials
#print axioms haarZp_q2Val_eq_inv_two_pow
#print axioms haarZp_q2Val_toReal
#print axioms haarZp_q2Val_surprisal
#print axioms haarZp_q2Val_entropy
#print axioms measurableEmbedding_two_mul
#print axioms haarZp_image_two_mul
#print axioms haarZp_zero_eq_half
#print axioms haarZp_singleton_zero
#print axioms appr_eq_iff_padicTape_eq
#print axioms padicTape_preimage_cylinder
#print axioms haarZp_two_cylinder
#print axioms fairTape_cylinder
#print axioms isPiSystem_cylinders
#print axioms padicTape_measurePreserving
#print axioms map_padicTape_haarZp
end PurityCheck
