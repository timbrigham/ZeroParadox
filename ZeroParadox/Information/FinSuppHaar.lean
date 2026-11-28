-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): a probability measure on `ℕ → Bool` preserved by every finitely supported `xor` translation, or by every one-coordinate flip, is `fairTape`. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.Dial
import Mathlib.Tactic

/-!
# Finitely supported translations force the fair coin

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I: invariance under every finitely supported translation `xorOffset t` forces `fairTape`. § II: so
does invariance under each one-coordinate flip. § III: CONTROLS, one nonzero translation, or every
translation fixing coordinate 0, is not enough.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open MeasureTheory

/-! ### § I. Finitely supported translations -/

/-- `Statement:` a probability measure on `ℕ → Bool` preserved by every translation `xorOffset t`
with `t` finitely supported (`{n | t n = true}` finite) is preserved by every translation; one way.
On a cylinder over a finite index set `I`, `xorOffset t` and `xorOffset` of `t` restricted to `I`
have the same preimage, and the cylinders generate the σ-algebra as a π-system. -/
theorem xorOffset_measurePreserving_of_finite_support (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ]
    (h : ∀ t : ℕ → Bool, {n | t n = true}.Finite → MeasurePreserving (xorOffset t) μ μ)
    (t : ℕ → Bool) : MeasurePreserving (xorOffset t) μ μ := by
  refine ⟨(xorOffset t).measurable, ?_⟩
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ => Bool)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro C hC
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  classical
  set t' : ℕ → Bool := fun n => if n ∈ I then t n else false with ht'
  have hfin : {n | t' n = true}.Finite :=
    I.finite_toSet.subset fun n hn => by
      by_contra hI
      have hI' : n ∉ I := fun h => hI (Finset.mem_coe.2 h)
      simp [ht', hI'] at hn
  have hpre : xorOffset t ⁻¹' cylinder I S = xorOffset t' ⁻¹' cylinder I S := by
    ext w
    simp only [Set.mem_preimage, mem_cylinder]
    have e : I.restrict (xorOffset t w) = I.restrict (xorOffset t' w) := by
      funext i; simp [Finset.restrict, xorOffset_apply, ht', i.2]
    rw [e]
  have hmC : MeasurableSet (cylinder I S) :=
    MeasurableSet.cylinder (α := fun _ : ℕ => Bool) I hS
  rw [Measure.map_apply (xorOffset t).measurable hmC, hpre,
    ← Measure.map_apply (xorOffset t').measurable hmC, (h t' hfin).map_eq]

/-- `Statement:` a probability measure on `ℕ → Bool` preserved by every finitely supported
translation `xorOffset t` is `fairTape`; one way. -/
theorem eq_fairTape_of_finite_support (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (h : ∀ t : ℕ → Bool, {n | t n = true}.Finite → MeasurePreserving (xorOffset t) μ μ) :
    μ = fairTape :=
  eq_fairTape_of_forall_xorOffset μ (xorOffset_measurePreserving_of_finite_support μ h)

-- Reading: uniqueness of the Haar probability measure on the Cantor group `ℕ → Bool`, with invariance
-- asked only on the dense subgroup of finitely supported elements (the two `example`s closing § III).
-- Prior art: Bencs and Tóth, "Invariant random subgroups of groups acting on rooted trees",
-- arXiv:1801.05801, § 2.5, Remark after Lemma 2.4: a measure invariant under a dense subgroup of a
-- metrizable compact group acting continuously on a compact metric space is invariant under the whole
-- group. This theorem is that remark's Cantor-group instance (the group acting on itself) plus Haar
-- uniqueness, by a different route: the cylinder π-system (`xorOffset_measurePreserving_of_finite_support`)
-- in place of continuity of the action on measures. Not the Hewitt-Savage 0-1 law (permutations of
-- coordinates), not Kakutani's theorem (equivalence or singularity of product measures).

/-- `Statement:` a probability measure on `ℕ → Bool` is preserved by every finitely supported
translation `xorOffset t` iff it is `fairTape`; both directions (`eq_fairTape_of_finite_support`,
`xorOffset_measurePreserving_fair`). -/
theorem forall_finite_support_xorOffset_iff (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    (∀ t : ℕ → Bool, {n | t n = true}.Finite → MeasurePreserving (xorOffset t) μ μ) ↔
      μ = fairTape :=
  ⟨eq_fairTape_of_finite_support μ, fun h t _ => h ▸ xorOffset_measurePreserving_fair t⟩

/-! ### § II. One coordinate at a time -/

/-- `Statement:` a measure on `ℕ → Bool` preserved by the flip of each single coordinate
(`xorOffset (fun n => decide (n = k))`) is preserved by `xorOffset` of the indicator of every finite
set `s` of coordinates; by induction on `s`. -/
theorem xorOffset_finset_measurePreserving (μ : Measure (ℕ → Bool))
    (h : ∀ k : ℕ, MeasurePreserving (xorOffset (fun n => decide (n = k))) μ μ) (s : Finset ℕ) :
    MeasurePreserving (xorOffset (fun n => decide (n ∈ s))) μ μ := by
  refine Finset.induction_on s ?_ ?_
  · have e : ⇑(xorOffset (fun n => decide (n ∈ (∅ : Finset ℕ)))) = id := by
      funext w n; simp [xorOffset_apply]
    rw [e]; exact MeasurePreserving.id μ
  · intro a s ha ih
    have e : ⇑(xorOffset (fun n => decide (n ∈ insert a s))) =
        ⇑(xorOffset (fun n => decide (n = a))) ∘ ⇑(xorOffset (fun n => decide (n ∈ s))) := by
      funext w n
      simp only [Function.comp_apply, xorOffset_apply, Finset.mem_insert]
      by_cases hn : n = a
      · subst hn; simp [ha]
      · simp [hn]
    rw [e]; exact (h a).comp ih

/-- `Statement:` a probability measure on `ℕ → Bool` preserved by the flip of each single coordinate
is `fairTape`; one way. -/
theorem eq_fairTape_of_coordFlip (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (h : ∀ k : ℕ, MeasurePreserving (xorOffset (fun n => decide (n = k))) μ μ) :
    μ = fairTape := by
  refine eq_fairTape_of_finite_support μ fun t ht => ?_
  have e : (fun n => decide (n ∈ ht.toFinset)) = t := by
    funext n
    by_cases hn : t n = true <;> simp [hn]
  rw [← e]; exact xorOffset_finset_measurePreserving μ h ht.toFinset

/-- `Statement:` a probability measure on `ℕ → Bool` is preserved by the flip of each single
coordinate iff it is `fairTape`; both directions. -/
theorem forall_coordFlip_iff (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    (∀ k : ℕ, MeasurePreserving (xorOffset (fun n => decide (n = k))) μ μ) ↔ μ = fairTape :=
  ⟨eq_fairTape_of_coordFlip μ, fun h _ => h ▸ xorOffset_measurePreserving_fair _⟩

/-! ### § III. Controls -/

-- Statement: CONTROL, one nonzero translation is not enough: the measure
-- `ν = 2⁻¹ • (δ ⊥ + δ t)`, with `t` the flip of coordinate 0 and ⊥ of `ℕ → Bool` the all-false
-- tape, is a probability measure, is preserved by `xorOffset t`, and is not `fairTape`.
example (ν : Measure (ℕ → Bool))
    (hν : ν = (2⁻¹ : ENNReal) • (Measure.dirac ⊥ + Measure.dirac (fun n => decide (n = 0)))) :
    IsProbabilityMeasure ν ∧ MeasurePreserving (xorOffset (fun n => decide (n = 0))) ν ν ∧
      ν ≠ fairTape := by
  subst hν
  set t : ℕ → Bool := fun n => decide (n = 0)
  refine ⟨⟨?_⟩, ⟨(xorOffset t).measurable, ?_⟩, fun h => ?_⟩
  · rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, one_add_one_eq_two,
      smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [Measure.map_smul, Measure.map_add _ _ (xorOffset t).measurable,
      Measure.map_dirac' (xorOffset t).measurable, Measure.map_dirac' (xorOffset t).measurable,
      (xorOffset_bot t).1, (xorOffset_bot t).2.1, add_comm]
    all_goals exact (xorOffset t).measurable.aemeasurable
  · have h1 := congrArg (fun m : Measure (ℕ → Bool) => m {⊥}) h
    rw [fairTape_singleton_null, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul] at h1
    exact mul_ne_zero (by simp) (by simp) h1

-- Statement: CONTROL, every coordinate is needed: the image `ν` of `fairTape` under setting
-- coordinate 0 to `false` is a probability measure preserved by every translation `xorOffset t`
-- with `t 0 = false` (every flip of a coordinate `k ≥ 1` among them), and is not `fairTape`.
example (ν : Measure (ℕ → Bool))
    (hν : ν = fairTape.map (fun w : ℕ → Bool => fun n => w n && decide (n ≠ 0))) :
    IsProbabilityMeasure ν ∧
      (∀ t : ℕ → Bool, t 0 = false → MeasurePreserving (xorOffset t) ν ν) ∧ ν ≠ fairTape := by
  set g : (ℕ → Bool) → (ℕ → Bool) := fun w n => w n && decide (n ≠ 0) with hg_def
  have hg : Measurable g :=
    measurable_pi_iff.2 fun n => by
      exact (measurable_of_finite (fun b : Bool => b && decide (n ≠ 0))).comp (measurable_pi_apply n)
  subst hν
  refine ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance, fun t ht0 => ?_, fun h => ?_⟩
  · have hX := (xorOffset t).measurable
    have comm : ⇑(xorOffset t) ∘ g = g ∘ ⇑(xorOffset t) := by
      funext w n
      simp only [Function.comp_apply, hg_def, xorOffset_apply]
      by_cases hn : n = 0
      · subst hn; simp [ht0]
      · simp [hn]
    refine ⟨hX, ?_⟩
    rw [Measure.map_map hX hg, comm, ← Measure.map_map hg hX,
      (xorOffset_measurePreserving_fair t).map_eq]
  · have h1 := congrArg (fun m : Measure (ℕ → Bool) => m (fires 0)) h
    rw [Measure.map_apply hg (fires_measurable 0), trials_fires] at h1
    have e : g ⁻¹' fires 0 = ∅ := by
      ext w; simp [hg_def, fires]
    rw [e, measure_empty] at h1
    exact ENNReal.coe_ne_zero.2 (by norm_num) h1.symm

-- Statement: the finitely supported tapes are closed under `xorOffset` (a subgroup of the Cantor
-- group `ℕ → Bool`) and dense in it: each tape is the limit of its truncations.
example (s t : ℕ → Bool) (hs : {n | s n = true}.Finite) (ht : {n | t n = true}.Finite) :
    {n | xorOffset s t n = true}.Finite :=
  (hs.union ht).subset fun n hn => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, xorOffset_apply] at hn ⊢
    cases h1 : s n <;> cases h2 : t n <;> simp_all
example : Dense {t : ℕ → Bool | {n | t n = true}.Finite} := by
  intro w
  refine mem_closure_of_tendsto (f := fun N : ℕ => fun n => w n && decide (n < N))
    (b := Filter.atTop) ?_ ?_
  · rw [tendsto_pi_nhds]; intro n
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [Filter.eventually_gt_atTop n] with N hN
    simp [hN]
  · refine Filter.Eventually.of_forall fun N => ?_
    exact (Set.finite_lt_nat N).subset fun n hn => by
      simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.2

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms xorOffset_measurePreserving_of_finite_support
#print axioms eq_fairTape_of_finite_support
#print axioms forall_finite_support_xorOffset_iff
#print axioms xorOffset_finset_measurePreserving
#print axioms eq_fairTape_of_coordFlip
#print axioms forall_coordFlip_iff
end PurityCheck
