import ZeroParadox.Givens
import ZeroParadox.Multihomed.TwoAdicBend
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Where repeated steps settle: joint limits, Lyapunov stability, and the two ends of a scaling

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`q` is *settled* for `f` if `f^[n] x` has one limit as `x → q`, `x ≠ q`, `n → ∞` together; in a Hausdorff space, at a
fixed point where `f` is continuous, this is Lyapunov stability (`settled_iff_stable`). For `x ↦ a * x` on
`OnePoint K` the norm of `a` decides each end. Credits: `ZeroParadox/Multihomed/IterationCell.md`.
-/

set_option maxHeartbeats 400000

open Filter Topology Function

namespace ZeroParadox.IterationCell

/-! ## § I. The settled position and Lyapunov stability -/

section General

variable {X : Type*} [TopologicalSpace X]

/-- `Statement:` `f^[n] x` has the joint limit `L` as `x` runs along `l` and `n → ∞`, the two together. -/
def IterLim (f : X → X) (l : Filter X) (L : X) : Prop :=
  Tendsto (fun z : X × ℕ => f^[z.2] z.1) (l ×ˢ atTop) (𝓝 L)

/-- `Statement:` the joint limit exists at `q`: `x → q` with `x ≠ q`, `n → ∞`. -/
-- [ZP-CUSTOM] a Mathlib `Filter.Tendsto` on a product filter | reason: in a Hausdorff space, at a fixed point
-- where `f` is continuous, it is Lyapunov stability (`settled_iff_stable`); the predicate is defined at every point,
-- fixed or not, and at an isolated point it holds for every `f` (the `example` below).
def Settled (f : X → X) (q : X) : Prop := ∃ L, IterLim f (𝓝[≠] q) L

-- Statement: at an isolated point every map is settled.
example (f : X → X) (q : X) (h : ¬ NeBot (𝓝[≠] q)) : Settled f q := by
  rw [not_neBot] at h
  refine ⟨q, ?_⟩
  rw [IterLim, h, bot_prod]
  exact tendsto_bot

/-- `Statement:` `q` is Lyapunov stable under iteration of `f`, in the form used in
`ZeroParadox/Valuation/HenonTwo.lean` § IV. Textbook form: Teschl, *Ordinary Differential Equations and Dynamical
Systems* (author's version), p. 284. -/
-- [ZP-CUSTOM] at a fixed point of a uniform space it is Mathlib's `EquicontinuousAt` of the iterates
-- (`stable_iff_equicontinuousAt`) | reason: `OnePoint K` and an order topology carry no chosen uniformity here.
def Stable (f : X → X) (q : X) : Prop := ∀ U ∈ 𝓝 q, ∀ᶠ x in 𝓝 q, ∀ n : ℕ, f^[n] x ∈ U

/-- `Statement:` in a Hausdorff space, at a non-isolated fixed point `q` where every iterate is continuous, the only
possible joint limit is `q`. -/
theorem iterLim_eq [T2Space X] {f : X → X} {q L : X} [NeBot (𝓝[≠] q)]
    (hc : ∀ n, ContinuousAt (f^[n]) q) (hq : f q = q)
    (h : IterLim f (𝓝[≠] q) L) : L = q := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hne
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h.eventually hU)
  obtain ⟨n, hn⟩ := hb.exists
  have hcn : ∀ᶠ x in 𝓝[≠] q, f^[n] x ∈ V := by
    have h1 : Tendsto (f^[n]) (𝓝 q) (𝓝 q) := by
      have := hc n
      rwa [ContinuousAt, iterate_fixed hq n] at this
    exact (h1.mono_left nhdsWithin_le_nhds).eventually hV
  obtain ⟨x, hx1, hx2⟩ := (ha.and hcn).exists
  exact Set.disjoint_left.1 hUV (hab hx1 hn) hx2

/-- `Statement:` a stable point has itself as joint limit, along the full neighbourhood filter. No continuity or
separation is used. -/
theorem Stable.iterLim {f : X → X} {q : X} (h : Stable f q) : IterLim f (𝓝 q) q := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := (h U hU).exists_mem
  rw [mem_map]
  exact mem_of_superset (prod_mem_prod hV univ_mem) fun z hz => hVU z.1 hz.1 z.2

/-- `Statement:` the converse at a fixed point where every iterate is continuous, from the punctured filter. -/
theorem stable_of_iterLim {f : X → X} {q : X} (hc : ∀ n, ContinuousAt (f^[n]) q)
    (hq : f q = q) (h : IterLim f (𝓝[≠] q) q) : Stable f q := by
  intro U hU
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h.eventually hU)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have h1 : ∀ᶠ x in 𝓝 q, x ≠ q → pa x := eventually_nhdsWithin_iff.1 ha
  have h2 : ∀ᶠ x in 𝓝 q, ∀ n ∈ Set.Iio N, f^[n] x ∈ U := by
    refine (Set.finite_Iio N).eventually_all.2 fun n _ => ?_
    have := hc n
    rw [ContinuousAt, iterate_fixed hq n] at this
    exact this.eventually hU
  filter_upwards [h1.and h2]
  rintro x ⟨hx1, hx2⟩ n
  by_cases hxq : x = q
  · rw [hxq, iterate_fixed hq n]; exact mem_of_mem_nhds hU
  · rcases lt_or_ge n N with hn | hn
    · exact hx2 n hn
    · exact hab (hx1 hxq) (hN n hn)

/-- `Statement:` in a Hausdorff space, at a fixed point where `f` is continuous, settled and Lyapunov stable are the
same, both directions. At an isolated fixed point both hold. -/
theorem settled_iff_stable [T2Space X] {f : X → X} {q : X} (hc : ContinuousAt f q) (hq : f q = q) :
    Settled f q ↔ Stable f q := by
  have hn : ∀ n, ContinuousAt (f^[n]) q := fun n => hc.iterate hq n
  refine ⟨?_, fun h => ⟨q, h.iterLim.mono_left (prod_mono_left _ nhdsWithin_le_nhds)⟩⟩
  rintro ⟨L, hL⟩
  by_cases hb : NeBot (𝓝[≠] q)
  · obtain rfl := iterLim_eq hn hq hL
    exact stable_of_iterLim hn hq hL
  · refine stable_of_iterLim hn hq ?_
    rw [not_neBot] at hb
    rw [IterLim, hb, bot_prod]
    exact tendsto_bot

/-- `Statement:` in a uniform space, a fixed point is stable iff the iterates are equicontinuous there (Mathlib's
`EquicontinuousAt`). -/
theorem stable_iff_equicontinuousAt {Y : Type*} [UniformSpace Y] {f : Y → Y} {q : Y}
    (hq : f q = q) : Stable f q ↔ EquicontinuousAt (fun n : ℕ => f^[n]) q := by
  constructor
  · intro h W hW
    filter_upwards [h _ (UniformSpace.ball_mem_nhds q hW)] with x hx n
    have := hx n
    simpa [iterate_fixed hq n, UniformSpace.ball] using this
  · intro h U hU
    obtain ⟨W, hW, hWU⟩ := UniformSpace.mem_nhds_iff.1 hU
    filter_upwards [h W hW] with x hx n
    refine hWU ?_
    have := hx n
    simpa [iterate_fixed hq n, UniformSpace.ball] using this

/-- `Statement:` in a Hausdorff space, at a fixed point `q` where every iterate is continuous: if points running to
some `p ≠ q` accumulate at `q`, then `q` is not settled. One way: the converse is not claimed. -/
theorem not_settled_of_frequently [T2Space X] {f : X → X} {p q : X} (hc : ∀ n, ContinuousAt (f^[n]) q)
    (hq : f q = q) (hpq : p ≠ q)
    (h : ∃ᶠ x in 𝓝[≠] q, Tendsto (fun n => f^[n] x) atTop (𝓝 p)) : ¬ Settled f q := by
  have : NeBot (𝓝[≠] q) := ⟨fun e => by simp [e] at h⟩
  rw [settled_iff_stable (f := f) (hc 1) hq]
  intro hs
  obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hpq
  obtain ⟨W, hW, hWV⟩ := (hs V hV).exists_mem
  obtain ⟨x, hx, hxW⟩ := (h.and_eventually (nhdsWithin_le_nhds hW)).exists
  obtain ⟨n, hn⟩ := (hx.eventually hU).exists
  exact Set.disjoint_left.1 hUV hn (hWV x hxW n)

/-- `Statement:` a homeomorphism carrying `f` to `g` carries stable points to stable points. -/
theorem Stable.conj {Y : Type*} [TopologicalSpace Y] {f : X → X} {g : Y → Y} (h : X ≃ₜ Y)
    (hs : Semiconj h f g) {q : X} (H : Stable f q) : Stable g (h q) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := (H (h ⁻¹' U) (h.continuous.continuousAt hU)).exists_mem
  refine eventually_iff_exists_mem.2 ⟨h '' V, h.isOpenMap.image_mem_nhds hV, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ n
  rw [← (hs.iterate_right n) x]
  exact hVU x hx n

/-- `Statement:` INVARIANT: stability is kept by a homeomorphism carrying `f` to `g`, both directions. -/
theorem stable_conj_iff {Y : Type*} [TopologicalSpace Y] {f : X → X} {g : Y → Y} (h : X ≃ₜ Y)
    (hs : Semiconj h f g) {q : X} : Stable f q ↔ Stable g (h q) := by
  refine ⟨fun H => H.conj h hs, fun H => ?_⟩
  have hs' : Semiconj h.symm g f := fun y => by
    apply h.injective; rw [h.apply_symm_apply, hs, h.apply_symm_apply]
  simpa using H.conj h.symm hs'

/-- `Statement:` a homeomorphism carrying `f` to `g` carries settled points to settled points; the point need not be
fixed. -/
theorem Settled.conj {Y : Type*} [TopologicalSpace Y] {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hs : Semiconj e f g) {q : X} : Settled f q → Settled g (e q) := by
  rintro ⟨L, hL⟩
  refine ⟨e L, ?_⟩
  have h1 : Tendsto e.symm (𝓝[≠] (e q)) (𝓝[≠] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := e.symm.continuous.tendsto (e q)
      rw [e.symm_apply_apply] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy hy'
      exact hy (by rw [← hy', e.apply_symm_apply]; rfl)
  refine ((e.continuous.tendsto L).comp (hL.comp (h1.prodMap tendsto_id))).congr fun z => ?_
  show e (f^[z.2] (e.symm z.1)) = g^[z.2] z.1
  rw [(hs.iterate_right z.2) _, e.apply_symm_apply]

/-- `Statement:` INVARIANT: a homeomorphism carrying `f` to `g` keeps settled and not settled, both directions. A
`StrictIso` does not (`strictIso_not_settled`). -/
theorem settled_conj_iff {Y : Type*} [TopologicalSpace Y] {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hs : Semiconj e f g) (q : X) : Settled f q ↔ Settled g (e q) := by
  refine ⟨Settled.conj e hs, fun H => ?_⟩
  have hs' : Semiconj e.symm g f := fun y => by
    apply e.injective; rw [e.apply_symm_apply, hs, e.apply_symm_apply]
  simpa using Settled.conj e.symm hs' H

end General

/-! ## § II. The ceiling of a climbing map, and the floor of a descending one -/

section Climb

/-- `Statement:` in an order topology with greatest element ⊤, a map with `x ≤ f x` everywhere has joint limit ⊤ at
⊤. No continuity, linearity or fixed point is assumed. -/
theorem climb_top_iterLim {X : Type*} [TopologicalSpace X] [PartialOrder X] [OrderTop X] [OrderTopology X]
    {f : X → X} (hf : ∀ x, x ≤ f x) : IterLim f (𝓝 ⊤) ⊤ :=
  tendsto_nhds_top_mono' (f := fun z : X × ℕ => z.1) tendsto_fst fun z =>
    Function.id_le_iterate_of_id_le (f := f) hf z.2 z.1

/-- `Statement:` such a map is settled at ⊤ of `X`. -/
theorem climb_top_settled {X : Type*} [TopologicalSpace X] [PartialOrder X] [OrderTop X]
    [OrderTopology X] {f : X → X} (hf : ∀ x, x ≤ f x) : Settled f ⊤ :=
  ⟨⊤, (climb_top_iterLim hf).mono_left (prod_mono_left _ nhdsWithin_le_nhds)⟩

/-- `Statement:` the other end: in an order topology with least element ⊥, a map with `f x ≤ x` everywhere is
settled at ⊥ of `X`. Same proof in `Xᵒᵈ`. -/
theorem descend_bot_settled {X : Type*} [TopologicalSpace X] [PartialOrder X] [OrderBot X]
    [OrderTopology X] {f : X → X} (hf : ∀ x, f x ≤ x) : Settled f ⊥ :=
  climb_top_settled (X := Xᵒᵈ) (f := f) hf

end Climb

/-! ## § III. Attracted from everywhere, and not settled: `x ↦ x + 1` -/

section Translation

variable {A : Type*} [TopologicalSpace A] [AddCommGroupWithOne A] [IsTopologicalAddGroup A]
  [T2Space A] [LocallyCompactSpace A]

/-- `Statement:` `x ↦ x + 1` on the one-point completion of `A`, `∞` fixed. -/
def addOne : OnePoint A ≃ₜ OnePoint A := (Homeomorph.addRight (1 : A)).onePointCongr

omit [T2Space A] [LocallyCompactSpace A] in
private theorem addOne_infty : (addOne : OnePoint A ≃ₜ OnePoint A) OnePoint.infty = OnePoint.infty := rfl

omit [T2Space A] [LocallyCompactSpace A] in
private theorem addOne_iterate (x : A) (n : ℕ) :
    (addOne : OnePoint A ≃ₜ OnePoint A)^[n] (OnePoint.some x) = OnePoint.some (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show OnePoint.some (x + n + 1) = _
    rw [Nat.cast_succ, add_assoc]

/-- `Statement:` if the natural numbers run to `∞` in `A`, every orbit of `x ↦ x + 1` runs to `∞`, and `∞` is not
settled. -/
private theorem addOne_attracts [NoncompactSpace A]
    (h : Tendsto (fun n : ℕ => (n : A)) atTop (cocompact A)) :
    (∀ z, Tendsto (fun n => (addOne : OnePoint A ≃ₜ OnePoint A)^[n] z) atTop (𝓝 OnePoint.infty)) ∧
      ¬ Settled (addOne : OnePoint A ≃ₜ OnePoint A) OnePoint.infty := by
  have hinf : Tendsto (fun y : A => (y : OnePoint A)) (cocompact A) (𝓝 OnePoint.infty) := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
  constructor
  · intro z
    induction z using OnePoint.rec with
    | infty =>
      simp only [iterate_fixed addOne_infty]; exact tendsto_const_nhds
    | coe x =>
      simp only [addOne_iterate]
      exact hinf.comp ((Homeomorph.addLeft x).isClosedEmbedding.tendsto_cocompact.comp h)
  · rw [settled_iff_stable addOne.continuous.continuousAt addOne_infty]
    intro hst
    obtain ⟨V, hV, hVU⟩ := (hst {OnePoint.some (0 : A)}ᶜ
      (isOpen_compl_singleton.mem_nhds (by simp))).exists_mem
    have hneg : Tendsto (fun n : ℕ => (OnePoint.some (-(n : A)) : OnePoint A)) atTop
        (𝓝 OnePoint.infty) :=
      hinf.comp ((Homeomorph.neg A).isClosedEmbedding.tendsto_cocompact.comp h)
    obtain ⟨n, hn⟩ := (hneg.eventually hV).exists
    have := hVU _ hn n
    rw [addOne_iterate] at this
    simp at this

end Translation

/-- `Statement:` on `OnePoint ℤ` every orbit of `x ↦ x + 1` tends to `∞`, and `∞` is not settled. So attraction from
everywhere does not give stability. -/
theorem int_addOne_not_settled :
    (∀ z, Tendsto (fun n => (addOne : OnePoint ℤ ≃ₜ OnePoint ℤ)^[n] z) atTop (𝓝 OnePoint.infty)) ∧
      ¬ Settled (addOne : OnePoint ℤ ≃ₜ OnePoint ℤ) OnePoint.infty := by
  refine addOne_attracts ?_
  rw [_root_.cocompact_eq_atBot_atTop]
  exact tendsto_natCast_atTop_atTop.mono_right le_sup_right

/-- `Statement:` the same on `OnePoint ℝ`. -/
theorem real_addOne_not_settled :
    (∀ z, Tendsto (fun n => (addOne : OnePoint ℝ ≃ₜ OnePoint ℝ)^[n] z) atTop (𝓝 OnePoint.infty)) ∧
      ¬ Settled (addOne : OnePoint ℝ ≃ₜ OnePoint ℝ) OnePoint.infty := by
  refine addOne_attracts ?_
  rw [_root_.cocompact_eq_atBot_atTop]
  exact tendsto_natCast_atTop_atTop.mono_right le_sup_right

/-- `Statement:` CONTROL for `climb_top_settled`: `z ≤ z + 1` on `WithTop ℤ`, whose greatest element is ⊤; the same
step is not settled at the added point in the one-point topology of `OnePoint ℤ`, and is settled there in the order
topology of `WithTop ℤ`. The link between order and topology is used. -/
theorem ceiling_control :
    (∀ z : WithTop ℤ, z ≤ z + 1) ∧ (∀ z : WithTop ℤ, z ≤ ⊤) ∧
      ¬ Settled (addOne : OnePoint ℤ ≃ₜ OnePoint ℤ) OnePoint.infty ∧
      Settled (fun z : WithTop ℤ => z + 1) ⊤ := by
  have h : ∀ z : WithTop ℤ, z ≤ z + 1 := fun z => by
    induction z using WithTop.recTopCoe with
    | top => simp
    | coe z => exact_mod_cast (Int.le_add_one le_rfl)
  exact ⟨h, fun z => le_top, int_addOne_not_settled.2, climb_top_settled h⟩

/-! ## § IV. Scalings: the two ends, by the norm of the multiplier -/

section Scale

variable {K : Type*} [NontriviallyNormedField K]

private theorem scale_fix_zero (a : K) (ha : a ≠ 0) :
    lmScale a ha (OnePoint.some 0) = OnePoint.some 0 := by rw [lm_scale_some, mul_zero]

/-- `Statement:` if 0 of `K` is settled under `lmScale a`, then `‖a‖ ≤ 1`: otherwise the points `a⁻ⁿ y` tend to 0 and
each reaches `y`, for every `y ≠ 0`. -/
private theorem norm_le_of_settled_zero (a : K) (ha : a ≠ 0) (h : Settled (lmScale a ha) (OnePoint.some 0)) :
    ‖a‖ ≤ 1 := by
  obtain ⟨L, hL⟩ := h
  by_contra hlt
  rw [not_le] at hlt
  have ha1 : a ≠ 1 := by rintro rfl; simp at hlt
  obtain ⟨y, hy0, hyL⟩ : ∃ y : K, y ≠ 0 ∧ L ≠ (y : OnePoint K) := by
    by_cases h : L = ((1 : K) : OnePoint K)
    · exact ⟨a, ha, by rw [h]; exact_mod_cast ha1.symm⟩
    · exact ⟨1, one_ne_zero, h⟩
  have ht : Tendsto (fun n : ℕ => ((OnePoint.some (a⁻¹ ^ n * y) : OnePoint K), n)) atTop
      (𝓝[≠] (OnePoint.some 0) ×ˢ atTop) := by
    refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n h => ?_⟩) tendsto_id
    · have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := a⁻¹)
        (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlt)).mul_const y
      rw [zero_mul] at this
      exact (OnePoint.continuous_coe.tendsto 0).comp this
    · exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) hy0 (OnePoint.coe_injective (Set.mem_singleton_iff.1 h))
  obtain ⟨n, hn⟩ := (ht.eventually (hL (isOpen_compl_singleton.mem_nhds hyL))).exists
  apply hn
  show (lmScale a ha)^[n] (OnePoint.some (a⁻¹ ^ n * y)) = _
  rw [lm_scale_iterate_some, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, one_mul]

/-- `Statement:` 0 of `K` is stable under `lmScale a` iff `‖a‖ ≤ 1`. `K` need not be proper. -/
theorem stable_zero_iff (a : K) (ha : a ≠ 0) :
    Stable (lmScale a ha) (OnePoint.some 0) ↔ ‖a‖ ≤ 1 := by
  constructor
  · intro h
    exact norm_le_of_settled_zero a ha ⟨_, h.iterLim.mono_left (prod_mono_left _ nhdsWithin_le_nhds)⟩
  · intro h U hU
    rw [OnePoint.nhds_coe_eq, mem_map] at hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine eventually_iff_exists_mem.2 ⟨(↑) '' Metric.ball (0 : K) ε, ?_, ?_⟩
    · rw [OnePoint.nhds_coe_eq]; exact image_mem_map (Metric.ball_mem_nhds 0 hε)
    · rintro _ ⟨x, hx, rfl⟩ n
      rw [show ((x : OnePoint K)) = OnePoint.some x from rfl, lm_scale_iterate_some]
      apply hεU
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x)
        (pow_le_one₀ (norm_nonneg a) h)) hx

/-- `Statement:` 0 of `K` is settled under `lmScale a` iff `‖a‖ ≤ 1`. `K` need not be proper. -/
theorem settled_zero_iff (a : K) (ha : a ≠ 0) :
    Settled (lmScale a ha) (OnePoint.some 0) ↔ ‖a‖ ≤ 1 :=
  ⟨norm_le_of_settled_zero a ha, fun h =>
    ⟨_, ((stable_zero_iff a ha).2 h).iterLim.mono_left (prod_mono_left _ nhdsWithin_le_nhds)⟩⟩

variable [ProperSpace K]

/-- `Statement:` the other chart, through `z ↦ 1/z`: `∞` of `OnePoint K` is stable under `lmScale a` iff `1 ≤ ‖a‖`.
-/
theorem stable_infty_iff (a : K) (ha : a ≠ 0) :
    Stable (lmScale a ha) OnePoint.infty ↔ 1 ≤ ‖a‖ := by
  have hs : Semiconj (onePointInvHomeo : OnePoint K ≃ₜ OnePoint K) (lmScale a ha)
      (lmScale a⁻¹ (inv_ne_zero ha)) :=
    lm_onePointInv_conj_scale a a⁻¹ ha (inv_ne_zero ha) (mul_inv_cancel₀ ha)
  rw [stable_conj_iff onePointInvHomeo hs]
  have : (onePointInvHomeo : OnePoint K ≃ₜ OnePoint K) OnePoint.infty = OnePoint.some 0 :=
    onePointInv_infty
  rw [this, stable_zero_iff, norm_inv]
  exact inv_le_one₀ (norm_pos_iff.2 ha)

private instance : NoncompactSpace K := NormedSpace.noncompactSpace K K

section NotProper

attribute [local instance] tbFactPrimeFive

-- Statement: CONTROL: `stable_infty_iff` needs a proper `K`, `stable_zero_iff` does not. In the rationals with the
-- 5-adic norm, 2 has norm 1 and `∞` is not stable under `lmScale 2`: the powers of `2⁻¹` lie in no compact set.
example : ∃ (K : Type) (_ : NontriviallyNormedField K) (a : K) (ha : a ≠ 0),
    1 ≤ ‖a‖ ∧ Stable (lmScale a ha) (OnePoint.some 0) ∧ ¬ Stable (lmScale a ha) OnePoint.infty := by
  let F := (algebraMap ℚ ℚ_[5]).fieldRange
  let i : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨(5 : F)⁻¹, by
        have h5 : ‖(5 : ℚ_[5])‖ = 5⁻¹ := by simpa using Padic.norm_p (p := 5)
        show 1 < ‖((5 : F)⁻¹ : ℚ_[5])‖
        rw [norm_inv]
        show 1 < ‖(5 : ℚ_[5])‖⁻¹
        rw [h5]; norm_num⟩ }
  have h2 : ‖(2 : F)‖ = 1 := q5_two_four_indifferent.1.1
  have h20 : (2 : F) ≠ 0 := by rw [← norm_ne_zero_iff, h2]; exact one_ne_zero
  refine ⟨F, i, 2, h20, h2.ge, (stable_zero_iff _ _).2 h2.le, fun h => ?_⟩
  have h1 := h {OnePoint.some (1 : F)}ᶜ (isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe _))
  obtain ⟨D, ⟨-, hD⟩, hDs⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 h1
  have hy : ∀ n : ℕ, (2⁻¹ : F) ^ 5 ^ n ∈ D := fun n => by
    by_contra hn
    refine hDs (Or.inl ⟨_, hn, rfl⟩) (5 ^ n) ?_
    rw [lm_scale_iterate_some, ← mul_pow, mul_inv_cancel₀ h20, one_pow]; rfl
  obtain ⟨z, -, φ, hφ, hz⟩ := hD.tendsto_subseq hy
  have hz' := (((continuous_subtype_val.tendsto z).comp hz).pow 2).mul
    (q5_two_pow_tendsto.comp hφ.tendsto_atTop)
  have hc : ∀ n : ℕ, ((2 : ℚ_[5])⁻¹ ^ 5 ^ n) ^ 2 * 2 ^ (2 * 5 ^ n) = 1 := fun n => by
    rw [← pow_mul, mul_comm (5 ^ n) 2, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have h3 := tendsto_nhds_unique hz' (tendsto_const_nhds.congr fun n => (hc (φ n)).symm)
  obtain ⟨r, hr⟩ := z.2
  rw [← hr] at h3
  have h4 : (r : ℚ_[5]) ^ 2 * -1 = 1 := h3
  have h5 : r ^ 2 * -1 = 1 := by exact_mod_cast h4
  nlinarith [sq_nonneg r]

end NotProper

/-- `Statement:` `∞` of `OnePoint K` is settled under `lmScale a` iff `1 ≤ ‖a‖`. -/
theorem settled_infty_iff (a : K) (ha : a ≠ 0) :
    Settled (lmScale a ha) OnePoint.infty ↔ 1 ≤ ‖a‖ :=
  (settled_iff_stable (lmScale a ha).continuous.continuousAt (lm_scale_infty a ha)).trans (stable_infty_iff a ha)

-- Statement: at least one end is settled, and both are iff `‖a‖ = 1`.
example (a : K) (ha : a ≠ 0) :
    (Settled (lmScale a ha) (OnePoint.some 0) ∨ Settled (lmScale a ha) OnePoint.infty) ∧
      ((Settled (lmScale a ha) (OnePoint.some 0) ∧ Settled (lmScale a ha) OnePoint.infty) ↔ ‖a‖ = 1) := by
  rw [settled_zero_iff, settled_infty_iff]
  exact ⟨le_total _ _, fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end Scale

/-! ## § V. Doubling over ℝ and over `ℚ_[2]` -/

/-- `Statement:` doubling on `OnePoint ℝ` is not settled at 0 of ℝ and is settled at `∞`. -/
theorem real_dbl_cells : ¬ Settled (lmScale (2 : ℝ) two_ne_zero) (OnePoint.some 0) ∧
    Settled (lmScale (2 : ℝ) two_ne_zero) OnePoint.infty := by
  rw [settled_zero_iff, settled_infty_iff]; norm_num

private theorem norm_two_q2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  have := @Padic.norm_p 2 _; simpa using this

/-- `Statement:` the other chart: doubling on `OnePoint ℚ_[2]` is settled at 0 of `ℚ_[2]` and not at `∞`. -/
theorem q2_dbl_cells : Settled (lmScale (2 : ℚ_[2]) two_ne_zero) (OnePoint.some 0) ∧
    ¬ Settled (lmScale (2 : ℚ_[2]) two_ne_zero) OnePoint.infty := by
  rw [settled_zero_iff, settled_infty_iff, norm_two_q2]; norm_num

/-! ## § VI. A `StrictIso` does not keep the settled ends in general -/

section Levels

universe u

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

/-- `Statement:` a `StrictIso` of two limit motions is a bijection that commutes with the steps and carries the
limits of orbits to the limits of orbits, both ways; `P` is any further condition on the map. -/
theorem strictIso_limitMotion_iff {g : X → X} {h : Y → Y} (hg : Continuous g) (hh : Continuous h) (P : (X → Y) → Prop) :
    (∃ φ : Motion.StrictIso (limitMotion g hg) (limitMotion h hh), P φ.hom.toFun) ↔
      ∃ e : X ≃ Y, (∀ x, e (g x) = h (e x)) ∧ (∀ x q, Tendsto (fun n => g^[n] x) atTop (𝓝 q) ↔
        Tendsto (fun n => h^[n] (e x)) atTop (𝓝 (e q))) ∧ P e := by
  constructor
  · rintro ⟨φ, hP⟩
    refine ⟨φ.toEquiv, fun x => φ.hom.map_step rfl, fun x q => ?_, hP⟩
    have h1 := φ.hom.map_up x
    rw [← lm_mem_limitRetraction_iff, ← lm_mem_limitRetraction_iff]
    change _ ↔ φ.hom.toFun q ∈ (limitMotion h hh).up (φ.hom.toFun x)
    rw [h1, Part.mem_map_iff]
    constructor
    · intro hq; exact ⟨q, hq, rfl⟩
    · rintro ⟨a, ha, haq⟩
      have : a = q := by rw [← φ.left_inv a, haq, φ.left_inv]
      exact this ▸ ha
  · rintro ⟨e, hc, hl, hP⟩
    refine ⟨{ hom := ⟨e, ?_, ?_⟩, inv := ⟨e.symm, ?_, ?_⟩, left_inv := e.symm_apply_apply,
              right_inv := e.apply_symm_apply }, hP⟩
    · rintro a b (rfl : b = g a); exact hc a
    · intro x
      apply Part.ext
      intro q
      show q ∈ limitRetraction h (e x) ↔ q ∈ (limitRetraction g x).map e
      rw [Part.mem_map_iff, lm_mem_limitRetraction_iff]
      constructor
      · intro hq
        exact ⟨e.symm q, lm_mem_limitRetraction_iff.2 ((hl _ _).2 (by simpa using hq)), by simp⟩
      · rintro ⟨a, ha, rfl⟩; exact (hl _ _).1 (lm_mem_limitRetraction_iff.1 ha)
    · rintro a b (rfl : b = h a)
      show e.symm (h a) = g (e.symm a)
      apply e.injective; rw [hc, e.apply_symm_apply, e.apply_symm_apply]
    · intro y
      apply Part.ext
      intro q
      show q ∈ limitRetraction g (e.symm y) ↔ q ∈ (limitRetraction h y).map e.symm
      rw [Part.mem_map_iff, lm_mem_limitRetraction_iff]
      constructor
      · intro hq
        exact ⟨e q, lm_mem_limitRetraction_iff.2 (by simpa using (hl _ _).1 hq), by simp⟩
      · rintro ⟨a, ha, rfl⟩
        exact (hl _ _).2 (by simpa using lm_mem_limitRetraction_iff.1 ha)

/-- `Statement:` `x ↦ x + 1` on `WithTop ℤ`, in its order topology. -/
private def climbTop : WithTop ℤ ≃o WithTop ℤ := (OrderIso.addRight (1 : ℤ)).withTopCongr

private theorem climbTop_iter (x : ℤ) (n : ℕ) : climbTop^[n] (x : WithTop ℤ) = ((x + n : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show ((x + n + 1 : ℤ) : WithTop ℤ) = _
    push_cast; rw [add_assoc]

private theorem climbTop_top (n : ℕ) : climbTop^[n] (⊤ : WithTop ℤ) = ⊤ := iterate_fixed rfl n

private theorem climbTop_runs (z : WithTop ℤ) : Tendsto (fun n => climbTop^[n] z) atTop (𝓝 ⊤) := by
  induction z using WithTop.recTopCoe with
  | top => simp only [climbTop_top]; exact tendsto_const_nhds
  | coe x =>
    simp only [climbTop_iter]
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => absurd hb not_top_lt⟩
    lift b to ℤ using hb.ne
    filter_upwards [eventually_gt_atTop (b - x).toNat] with n hn
    rw [WithTop.coe_lt_coe]; omega

private theorem climbTop_neBot : NeBot (𝓝[≠] (⊤ : WithTop ℤ)) := by
  have h : Tendsto (fun n => climbTop^[n] ((0 : ℤ) : WithTop ℤ)) atTop (𝓝[≠] ⊤) :=
    tendsto_nhdsWithin_iff.2 ⟨climbTop_runs _, Eventually.of_forall fun n => by
      rw [climbTop_iter]; exact WithTop.coe_ne_top⟩
  exact h.neBot

/-- `Statement:` some `StrictIso` from `x ↦ x + 1` on `OnePoint ℤ` to the same step on `WithTop ℤ`, in its order
topology, sends `∞` to ⊤. The added point is non-isolated in both, not settled in the first, settled in the second.
The points `-n` tend to `∞` in the first, and their images do not tend to ⊤ in the second. -/
theorem strictIso_not_settled :
    ∃ φ : Motion.StrictIso (limitMotion (addOne : OnePoint ℤ ≃ₜ OnePoint ℤ) addOne.continuous)
        (limitMotion climbTop climbTop.continuous),
      φ.hom.toFun OnePoint.infty = ⊤ ∧ NeBot (𝓝[≠] (OnePoint.infty : OnePoint ℤ)) ∧
      NeBot (𝓝[≠] (⊤ : WithTop ℤ)) ∧ ¬ Settled (addOne : OnePoint ℤ ≃ₜ OnePoint ℤ) OnePoint.infty ∧
      Settled climbTop (φ.hom.toFun OnePoint.infty) ∧
      Tendsto (fun n : ℕ => (OnePoint.some (-(n : ℤ)) : OnePoint ℤ)) atTop (𝓝 OnePoint.infty) ∧
      ¬ Tendsto (fun n : ℕ => φ.hom.toFun (OnePoint.some (-(n : ℤ)))) atTop (𝓝 ⊤) := by
  have hrun := int_addOne_not_settled
  obtain ⟨φ, hφ⟩ := (strictIso_limitMotion_iff (addOne : OnePoint ℤ ≃ₜ OnePoint ℤ).continuous climbTop.continuous
    (fun f => f OnePoint.infty = ⊤ ∧ ∀ x : ℤ, f (OnePoint.some x) = (x : WithTop ℤ))).2
    ⟨(Equiv.refl (Option ℤ) : OnePoint ℤ ≃ WithTop ℤ), fun x => by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x => rfl, fun x q => by
        constructor
        · intro h
          rw [tendsto_nhds_unique h (hrun.1 x)]
          exact climbTop_runs _
        · intro h
          have h2 := tendsto_nhds_unique h (climbTop_runs _)
          have h3 : q = OnePoint.infty := h2
          rw [h3]; exact hrun.1 x, rfl, fun _ => rfl⟩
  refine ⟨φ, hφ.1, inferInstance, climbTop_neBot, hrun.2, ?_, ?_, ?_⟩
  · rw [hφ.1]
    exact climb_top_settled fun z => by
      induction z using WithTop.recTopCoe with
      | top => exact le_top
      | coe z => exact WithTop.coe_le_coe.2 (Int.le_add_one le_rfl)
  · have hinf : Tendsto (fun y : ℤ => (y : OnePoint ℤ)) (cocompact ℤ) (𝓝 OnePoint.infty) := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    refine hinf.comp ?_
    rw [_root_.cocompact_eq_atBot_atTop]
    exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_right le_sup_left
  · intro h
    simp only [hφ.2] at h
    obtain ⟨n, hn⟩ := (h.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (0 : ℤ)))).exists
    have : (0 : ℤ) < -(n : ℤ) := WithTop.coe_lt_coe.1 hn
    omega

end Levels

/-! ## § VII. Scalings up to `StrictIso` -/

section Bare

/-- `Statement:` in a commutative group, translations by `A` and `B` are conjugate by a bijection if the orders
agree and the two quotients have the same size. -/
private theorem group_conj {G : Type*} [CommGroup G] {A B : G} (ho : orderOf A = orderOf B)
    (σ : (G ⧸ Subgroup.zpowers A) ≃ (G ⧸ Subgroup.zpowers B)) :
    ∃ e : G ≃ G, ∀ x, e (A * x) = B * e x := by
  classical
  let ψ : Subgroup.zpowers A ≃* Subgroup.zpowers B := mulEquivOfOrderOfEq
    (g := ⟨A, Subgroup.mem_zpowers A⟩) (g' := ⟨B, Subgroup.mem_zpowers B⟩)
    (by rintro ⟨_, k, rfl⟩; exact ⟨k, by ext; simp⟩) (by rintro ⟨_, k, rfl⟩; exact ⟨k, by ext; simp⟩)
    (by rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, ho])
  have hψ : ψ ⟨A, Subgroup.mem_zpowers A⟩ = ⟨B, Subgroup.mem_zpowers B⟩ := mulEquivOfOrderOfEq_apply_gen _ _ _
  have mA : ∀ x : G, (x : G ⧸ Subgroup.zpowers A).out⁻¹ * x ∈ Subgroup.zpowers A := fun x =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have mB : ∀ x : G, (x : G ⧸ Subgroup.zpowers B).out⁻¹ * x ∈ Subgroup.zpowers B := fun x =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  let F : G → G := fun x => (σ x).out * (ψ ⟨_, mA x⟩ : G)
  let F' : G → G := fun y => (σ.symm y).out * (ψ.symm ⟨_, mB y⟩ : G)
  have qF : ∀ x, ((F x : G) : G ⧸ Subgroup.zpowers B) = σ x := fun x => by
    show (((σ x).out * (ψ ⟨_, mA x⟩ : G) : G) : G ⧸ Subgroup.zpowers B) = σ x
    rw [QuotientGroup.mk_mul_of_mem _ (ψ ⟨_, mA x⟩).2]; exact QuotientGroup.out_eq' _
  have qF' : ∀ y, ((F' y : G) : G ⧸ Subgroup.zpowers A) = σ.symm y := fun y => by
    show (((σ.symm y).out * (ψ.symm ⟨_, mB y⟩ : G) : G) : G ⧸ Subgroup.zpowers A) = σ.symm y
    rw [QuotientGroup.mk_mul_of_mem _ (ψ.symm ⟨_, mB y⟩).2]; exact QuotientGroup.out_eq' _
  refine ⟨⟨F, F', fun x => ?_, fun y => ?_⟩, fun x => ?_⟩
  · have h1 : (⟨_, mB (F x)⟩ : Subgroup.zpowers B) = ψ ⟨_, mA x⟩ := by
      ext
      show ((F x : G) : G ⧸ Subgroup.zpowers B).out⁻¹ * F x = _
      rw [qF]; simp [F]
    show (σ.symm (F x : G)).out * (ψ.symm ⟨_, mB (F x)⟩ : G) = x
    rw [h1, qF, σ.symm_apply_apply, ψ.symm_apply_apply]; simp
  · have h1 : (⟨_, mA (F' y)⟩ : Subgroup.zpowers A) = ψ.symm ⟨_, mB y⟩ := by
      ext
      show ((F' y : G) : G ⧸ Subgroup.zpowers A).out⁻¹ * F' y = _
      rw [qF']; simp [F']
    show (σ (F' y : G)).out * (ψ ⟨_, mA (F' y)⟩ : G) = y
    rw [h1, qF', σ.apply_symm_apply, ψ.apply_symm_apply]; simp
  · have h0 : ((A * x : G) : G ⧸ Subgroup.zpowers A) = x := by
      rw [mul_comm, QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_zpowers A)]
    have h1 : (⟨_, mA (A * x)⟩ : Subgroup.zpowers A) =
        ⟨A, Subgroup.mem_zpowers A⟩ * ⟨_, mA x⟩ := by
      ext
      show ((A * x : G) : G ⧸ Subgroup.zpowers A).out⁻¹ * (A * x) = A * ((x : G ⧸ Subgroup.zpowers A).out⁻¹ * x)
      rw [h0, mul_left_comm]
    show (σ (A * x : G)).out * (ψ ⟨_, mA (A * x)⟩ : G) = B * ((σ x).out * (ψ ⟨_, mA x⟩ : G))
    rw [h1, h0, map_mul, hψ]
    show _ * (B * _) = _
    rw [mul_left_comm]

/-- `Statement:` in an uncountable commutative group, the quotient by a cyclic subgroup has the size of the group.
-/
private theorem mk_quot_zpowers {G : Type*} [CommGroup G] (hG : Cardinal.aleph0 < Cardinal.mk G) (A : G) :
    Cardinal.mk (G ⧸ Subgroup.zpowers A) = Cardinal.mk G := by
  have hH : Cardinal.mk (Subgroup.zpowers A) ≤ Cardinal.aleph0 := by
    have : Countable (Subgroup.zpowers A) := by
      refine Function.Surjective.countable (f := fun k : ℤ => (⟨A ^ k, k, rfl⟩ : Subgroup.zpowers A)) ?_
      rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩
    exact Cardinal.mk_le_aleph0
  have h := Cardinal.mk_congr (Subgroup.groupEquivQuotientProdSubgroup (s := Subgroup.zpowers A))
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at h
  have hQ : Cardinal.aleph0 ≤ Cardinal.mk (G ⧸ Subgroup.zpowers A) := by
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (h.trans_le ((mul_le_mul' hlt.le hH).trans_eq Cardinal.aleph0_mul_aleph0)) (not_le.2 hG)
  rw [h, Cardinal.mul_eq_left hQ (hH.trans hQ) (Cardinal.mk_ne_zero _)]

end Bare

universe u

section Classify

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

private theorem units_uncountable : Cardinal.aleph0 < Cardinal.mk Kˣ := by
  rw [← not_le, Cardinal.mk_le_aleph0_iff]
  intro hc
  have hK : Cardinal.continuum ≤ Cardinal.mk K := continuum_le_cardinal_of_nontriviallyNormedField K
  have : Countable K := by
    refine Function.Surjective.countable (f := fun o : Option Kˣ => o.elim (0 : K) (fun u => (u : K))) ?_
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨none, rfl⟩
    · exact ⟨some (Units.mk0 x hx), rfl⟩
  exact absurd (hK.trans Cardinal.mk_le_aleph0) (not_le.2 Cardinal.aleph0_lt_continuum)

private theorem bare_of_order {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (ho : orderOf a = orderOf b) :
    ∃ e : OnePoint K ≃ OnePoint K, (∀ x, e (lmScale a ha x) = lmScale b hb (e x)) ∧
      e (OnePoint.some 0) = OnePoint.some 0 ∧ e OnePoint.infty = OnePoint.infty := by
  classical
  have ho' : orderOf (Units.mk0 a ha) = orderOf (Units.mk0 b hb) := by
    rw [← orderOf_units, ← orderOf_units]; exact ho
  obtain ⟨σ⟩ := Cardinal.eq.1 ((mk_quot_zpowers units_uncountable (Units.mk0 a ha)).trans
    (mk_quot_zpowers units_uncountable (Units.mk0 b hb)).symm)
  obtain ⟨e0, he0⟩ := group_conj ho' σ
  let f : (Kˣ ≃ Kˣ) → K → K := fun e x => if h : x = 0 then 0 else (e (Units.mk0 x h) : K)
  have f0 : ∀ e, f e 0 = 0 := fun e => by simp [f]
  have f1 : ∀ e (u : Kˣ), f e u = e u := fun e u => by simp [f]
  have inv : ∀ e x, f e.symm (f e x) = x := fun e x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [f0, f0]
    · obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = x := ⟨Units.mk0 x hx, rfl⟩
      rw [f1, f1, e.symm_apply_apply]
  let eK : K ≃ K := ⟨f e0, f e0.symm, inv e0, fun y => by simpa using inv e0.symm y⟩
  have hK : ∀ x, eK (a * x) = b * eK x := fun x => by
    show f e0 (a * x) = b * f e0 x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [mul_zero, f0, mul_zero]
    · obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = x := ⟨Units.mk0 x hx, rfl⟩
      have := congrArg (Units.val) (he0 u)
      rw [show a * (u : K) = ((Units.mk0 a ha * u : Kˣ) : K) from rfl, f1, f1, this]; rfl
  refine ⟨(Equiv.optionCongr eK : OnePoint K ≃ OnePoint K), fun x => ?_, ?_, rfl⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (eK (a * z)) = OnePoint.some (b * eK z)
      rw [hK]
  · show OnePoint.some (eK 0) = _
    exact congrArg _ (f0 e0)

omit [ProperSpace K] in
private theorem order_of_bare {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (e : OnePoint K ≃ OnePoint K)
    (he : ∀ x, e (lmScale a ha x) = lmScale b hb (e x)) : orderOf a = orderOf b := by
  refine orderOf_eq_orderOf_iff.2 fun l => ⟨fun hl => ?_, fun hl => ?_⟩
  · exact bend_pow_eq_one_of_semiconj ha hb e he (e.symm (OnePoint.some 1)) (e.apply_symm_apply _) hl
  · refine bend_pow_eq_one_of_semiconj hb ha e.symm (fun y => ?_) (e (OnePoint.some 1))
      (e.symm_apply_apply _) hl
    apply e.injective; rw [he, e.apply_symm_apply, e.apply_symm_apply]

/-- `Statement:` on `OnePoint K` two scalings are conjugate by a bijection, nothing kept but the steps, iff the
multipliers have the same multiplicative order. Credit, a count of cycles: `ZeroParadox/Multihomed/IterationCell.md`. -/
theorem bare_conj_iff {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ e : OnePoint K ≃ OnePoint K, ∀ x, e (lmScale a ha x) = lmScale b hb (e x)) ↔ orderOf a = orderOf b :=
  ⟨fun ⟨e, he⟩ => order_of_bare ha hb e he, fun h => by
    obtain ⟨e, he, -⟩ := bare_of_order ha hb h; exact ⟨e, he⟩⟩

private theorem lim_of_sink {f : OnePoint K → OnePoint K} (hf : Continuous f) {p q' : OnePoint K}
    (hs : lmSinkOf (limitMotion f hf) p q') (hq : f q' = q') (z q : OnePoint K) :
    Tendsto (fun n => f^[n] z) atTop (𝓝 q) ↔ (z = q' ∧ q = q') ∨ (z ≠ q' ∧ q = p) := by
  have h0 : Tendsto (fun n => f^[n] q') atTop (𝓝 q') := by
    simp only [iterate_fixed hq]; exact tendsto_const_nhds
  have h1 : z ≠ q' → Tendsto (fun n => f^[n] z) atTop (𝓝 p) := fun hz =>
    lm_mem_limitRetraction_iff.1 (hs z hz)
  by_cases hz : z = q'
  · subst hz
    exact ⟨fun H => Or.inl ⟨rfl, tendsto_nhds_unique H h0⟩, by
      rintro (⟨-, rfl⟩ | ⟨h, -⟩); exacts [h0, absurd rfl h]⟩
  · exact ⟨fun H => Or.inr ⟨hz, tendsto_nhds_unique H (h1 hz)⟩, by
      rintro (⟨h, -⟩ | ⟨-, rfl⟩); exacts [absurd h hz, h1 hz]⟩

private theorem lim_gt {a : K} (ha : a ≠ 0) (h : 1 < ‖a‖) (z q : OnePoint K) :
    Tendsto (fun n => (lmScale a ha)^[n] z) atTop (𝓝 q) ↔
      (z = OnePoint.some 0 ∧ q = OnePoint.some 0) ∨ (z ≠ OnePoint.some 0 ∧ q = OnePoint.infty) :=
  lim_of_sink (lmScale a ha).continuous (scale_sinkOf_infty ha h) (scale_fix_zero a ha) z q

private theorem lim_lt {a : K} (ha : a ≠ 0) (h : ‖a‖ < 1) (z q : OnePoint K) :
    Tendsto (fun n => (lmScale a ha)^[n] z) atTop (𝓝 q) ↔
      (z = OnePoint.infty ∧ q = OnePoint.infty) ∨ (z ≠ OnePoint.infty ∧ q = OnePoint.some 0) :=
  lim_of_sink (lmScale a ha).continuous (scale_sinkOf_zero ha h) (lm_scale_infty a ha) z q

/-- `Statement:` for `‖a‖ = 1` an orbit has a limit only if it stands still. -/
private theorem lim_norm_one {a : K} (ha : a ≠ 0) (h : ‖a‖ = 1) (z q : OnePoint K) :
    Tendsto (fun n => (lmScale a ha)^[n] z) atTop (𝓝 q) ↔ lmScale a ha z = z ∧ q = z := by
  constructor
  swap
  · rintro ⟨hz, rfl⟩; simp only [iterate_fixed hz]; exact tendsto_const_nhds
  intro H
  have hq : lmScale a ha q = q := isFixedPt_of_tendsto_iterate H (lmScale a ha).continuous.continuousAt
  suffices hzq : q = z by exact ⟨hzq ▸ hq, hzq⟩
  induction z using OnePoint.rec with
  | infty =>
    simp only [iterate_fixed (lm_scale_infty a ha)] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  | coe x =>
    change Tendsto (fun n => (lmScale a ha)^[n] (OnePoint.some x)) atTop (𝓝 q) at H
    simp only [lm_scale_iterate_some] at H
    induction q using OnePoint.rec with
    | infty =>
      exfalso
      have hU : IsOpen ((OnePoint.some '' Metric.closedBall (0 : K) ‖x‖)ᶜ) :=
        OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 _⟩
      obtain ⟨n, hn⟩ := (H.eventually (hU.mem_nhds OnePoint.infty_notMem_image_coe)).exists
      exact hn ⟨a ^ n * x, by simp [norm_pow, h], rfl⟩
    | coe y =>
      have H' : Tendsto (fun n : ℕ => a ^ n * x) atTop (𝓝 y) :=
        (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 H
      have hn : ‖x‖ = ‖y‖ := by
        have := H'.norm
        simp only [norm_mul, norm_pow, h, one_pow, one_mul] at this
        exact tendsto_nhds_unique tendsto_const_nhds this
      have hy : a * y = y := OnePoint.coe_injective hq
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [norm_zero, norm_eq_zero] at hn; rw [hn]
      · have ha1 : a = 1 := mul_right_cancel₀ hy0 (hy.trans (one_mul y).symm)
        subst ha1
        simp only [one_pow, one_mul] at H'
        rw [tendsto_nhds_unique H' tendsto_const_nhds]

/-- `Statement:` `e` commutes with the two scalings and carries limits of orbits to limits of orbits. -/
private def ScaleStrict (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (e : OnePoint K ≃ OnePoint K) : Prop :=
  (∀ x, e (lmScale a ha x) = lmScale b hb (e x)) ∧
    ∀ x q, Tendsto (fun n => (lmScale a ha)^[n] x) atTop (𝓝 q) ↔
      Tendsto (fun n => (lmScale b hb)^[n] (e x)) atTop (𝓝 (e q))

omit [ProperSpace K] in
private theorem ScaleStrict.symm {a b : K} {ha : a ≠ 0} {hb : b ≠ 0} {e : OnePoint K ≃ OnePoint K} (h : ScaleStrict a b ha hb e) :
    ScaleStrict b a hb ha e.symm :=
  ⟨fun y => by apply e.injective; rw [h.1, e.apply_symm_apply, e.apply_symm_apply],
   fun x q => by simpa using (h.2 (e.symm x) (e.symm q)).symm⟩

omit [ProperSpace K] in
private theorem ScaleStrict.trans {a b c : K} {ha : a ≠ 0} {hb : b ≠ 0} {hc : c ≠ 0} {e e' : OnePoint K ≃ OnePoint K}
    (h : ScaleStrict a b ha hb e) (h' : ScaleStrict b c hb hc e') : ScaleStrict a c ha hc (e.trans e') :=
  ⟨fun x => by simp only [Equiv.trans_apply]; rw [h.1, h'.1], fun x q => (h.2 x q).trans (h'.2 _ _)⟩

omit [ProperSpace K] in
private theorem scaleStrict_of_homeo {a b : K} {ha : a ≠ 0} {hb : b ≠ 0} (e : OnePoint K ≃ₜ OnePoint K)
    (h : ∀ x, e (lmScale a ha x) = lmScale b hb (e x)) : ScaleStrict a b ha hb e.toEquiv := by
  refine ⟨h, fun x q => ?_⟩
  have hs : ∀ n, (lmScale b hb)^[n] (e x) = e ((lmScale a ha)^[n] x) := fun n =>
    ((show Semiconj e (lmScale a ha) (lmScale b hb) from h).iterate_right n x).symm
  show _ ↔ Tendsto (fun n => (lmScale b hb)^[n] (e x)) atTop (𝓝 (e q))
  simp only [hs]
  exact e.isInducing.tendsto_nhds_iff

private theorem ScaleStrict.norm_one {a b : K} {ha : a ≠ 0} {hb : b ≠ 0} {e : OnePoint K ≃ OnePoint K}
    (h : ScaleStrict a b ha hb e) (h1 : ‖a‖ = 1) : ‖b‖ = 1 := by
  by_contra hne
  have hb1 : b ≠ 1 := by rintro rfl; exact hne (by simp)
  obtain ⟨q, hq⟩ : ∃ q, Tendsto (fun n => (lmScale b hb)^[n] (OnePoint.some 1)) atTop (𝓝 q) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, (lim_lt hb hlt _ _).2 (Or.inr ⟨by simp, rfl⟩)⟩
    · exact ⟨_, (lim_gt hb hgt _ _).2 (Or.inr ⟨by simp, rfl⟩)⟩
  have h2 := (h.2 (e.symm (OnePoint.some 1)) (e.symm q)).2 (by simpa using hq)
  have h3 := congrArg e ((lim_norm_one ha h1 _ _).1 h2).1
  rw [h.1, e.apply_symm_apply, lm_scale_some, mul_one] at h3
  exact hb1 (OnePoint.coe_injective h3)

private theorem scaleStrict_exists {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (ho : orderOf a = orderOf b)
    (hs : (1 < ‖a‖ ∧ 1 < ‖b‖) ∨ (‖a‖ < 1 ∧ ‖b‖ < 1) ∨ (‖a‖ = 1 ∧ ‖b‖ = 1)) :
    ∃ e, ScaleStrict a b ha hb e ∧ e (OnePoint.some 0) = OnePoint.some 0 ∧ e OnePoint.infty = OnePoint.infty := by
  obtain ⟨e, he, h0, hi⟩ := bare_of_order ha hb ho
  have z0 : ∀ z, e z = OnePoint.some 0 ↔ z = OnePoint.some 0 := fun z => by
    conv_lhs => rw [← h0]
    exact e.injective.eq_iff
  have zi : ∀ z, e z = OnePoint.infty ↔ z = OnePoint.infty := fun z => by
    conv_lhs => rw [← hi]
    exact e.injective.eq_iff
  refine ⟨e, ⟨he, fun x q => ?_⟩, h0, hi⟩
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lim_gt ha h1, lim_gt hb h2]; simp only [ne_eq, z0, zi]
  · rw [lim_lt ha h1, lim_lt hb h2]; simp only [ne_eq, z0, zi]
  · rw [lim_norm_one ha h1, lim_norm_one hb h2, ← he, e.injective.eq_iff, e.injective.eq_iff]

/-- `Statement:` on one proper field, the limit motions of `lmScale a` and `lmScale b` are strictly isomorphic iff
`a` and `b` have the same multiplicative order and `‖a‖ = 1 ↔ ‖b‖ = 1`. The two ends may be exchanged. The order
clause is conjugacy by a bijection alone (`bare_conj_iff`); the norm clause is what matching the limits of orbits adds
(`norm_needed`). For both norms off 1, in universe 0, some such map is Borel (`exists_borel_strictIso_scale`). -/
theorem strict_iff {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (Motion.StrictIso (limitMotion (lmScale a ha) (lmScale a ha).continuous)
      (limitMotion (lmScale b hb) (lmScale b hb).continuous)) ↔
      orderOf a = orderOf b ∧ (‖a‖ = 1 ↔ ‖b‖ = 1) := by
  have h0 := strictIso_limitMotion_iff (lmScale a ha).continuous (lmScale b hb).continuous (fun _ => True)
  simp only [and_true, exists_true_iff_nonempty] at h0
  rw [h0]
  constructor
  · rintro ⟨e, he⟩
    have he' : ScaleStrict a b ha hb e := he
    exact ⟨order_of_bare ha hb e he'.1, he'.norm_one, he'.symm.norm_one⟩
  · rintro ⟨ho, hn⟩
    have invI : ∀ (c : K) (hc : c ≠ 0), ScaleStrict c⁻¹ c (inv_ne_zero hc) hc
        (onePointInvHomeo : OnePoint K ≃ₜ OnePoint K).toEquiv := fun c hc =>
      scaleStrict_of_homeo _ (lm_onePointInv_conj_scale c⁻¹ c (inv_ne_zero hc) hc (inv_mul_cancel₀ hc))
    have lt_inv : ∀ c : K, c ≠ 0 → ‖c‖ < 1 → 1 < ‖c⁻¹‖ := fun c hc h => by
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hc)).2 h
    have ord_inv : ∀ c : K, orderOf c⁻¹ = orderOf c := fun c =>
      orderOf_eq_orderOf_iff.2 fun n => by rw [inv_pow, inv_eq_one]
    by_cases h1 : ‖a‖ = 1
    · obtain ⟨e, he, -⟩ := scaleStrict_exists ha hb ho (Or.inr (Or.inr ⟨h1, hn.1 h1⟩)); exact ⟨e, he⟩
    · have h2 : ‖b‖ ≠ 1 := fun h => h1 (hn.2 h)
      rcases lt_or_gt_of_ne h1 with ha1 | ha1 <;> rcases lt_or_gt_of_ne h2 with hb1 | hb1
      · obtain ⟨e, he, -⟩ := scaleStrict_exists ha hb ho (Or.inr (Or.inl ⟨ha1, hb1⟩)); exact ⟨e, he⟩
      · obtain ⟨e, he, -⟩ := scaleStrict_exists (inv_ne_zero ha) hb ((ord_inv a).trans ho)
          (Or.inl ⟨lt_inv a ha ha1, hb1⟩)
        exact ⟨_, (invI a ha).symm.trans he⟩
      · obtain ⟨e, he, -⟩ := scaleStrict_exists ha (inv_ne_zero hb) (ho.trans (ord_inv b).symm)
          (Or.inl ⟨ha1, lt_inv b hb hb1⟩)
        exact ⟨_, he.trans (invI b hb)⟩
      · obtain ⟨e, he, -⟩ := scaleStrict_exists ha hb ho (Or.inl ⟨ha1, hb1⟩); exact ⟨e, he⟩

/-- `Statement:` CONTROL: over `ℚ_[2]`, multiplication by 2 and by 3 are conjugate by a bijection of `OnePoint ℚ_[2]`
and have no `StrictIso`. The norm clause of `strict_iff` cannot be dropped. -/
theorem norm_needed :
    (∃ e : OnePoint ℚ_[2] ≃ OnePoint ℚ_[2], ∀ x, e (lmScale (2 : ℚ_[2]) two_ne_zero x) =
      lmScale (3 : ℚ_[2]) three_ne_zero (e x)) ∧
    ¬ Nonempty (Motion.StrictIso
      (limitMotion (lmScale (2 : ℚ_[2]) two_ne_zero) (lmScale (2 : ℚ_[2]) two_ne_zero).continuous)
      (limitMotion (lmScale (3 : ℚ_[2]) three_ne_zero) (lmScale (3 : ℚ_[2]) three_ne_zero).continuous)) := by
  have key : ∀ n : ℕ, 1 < n → orderOf (n : ℚ_[2]) = 0 := fun n hn => orderOf_eq_zero_iff'.2 fun m hm h =>
    (Nat.one_lt_pow hm.ne' hn).ne' (by exact_mod_cast h)
  have o2 : orderOf (2 : ℚ_[2]) = 0 := by exact_mod_cast key 2 (by norm_num)
  have o3 : orderOf (3 : ℚ_[2]) = 0 := by exact_mod_cast key 3 (by norm_num)
  refine ⟨(bare_conj_iff _ _).2 (o2.trans o3.symm), ?_⟩
  rw [strict_iff]
  rintro ⟨-, h⟩
  have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
    exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).2 (by norm_num)
  have h2 := h.2 h3
  rw [norm_two_q2] at h2; norm_num at h2

/-- `Statement:` the same with 0 of `K` and `∞` each sent to itself: iff the orders agree and the two scalings are
settled at the same ends. -/
theorem strict_kept_iff {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ φ : Motion.StrictIso (limitMotion (lmScale a ha) (lmScale a ha).continuous)
        (limitMotion (lmScale b hb) (lmScale b hb).continuous),
      φ.hom.toFun (OnePoint.some 0) = OnePoint.some 0 ∧ φ.hom.toFun OnePoint.infty = OnePoint.infty) ↔
      orderOf a = orderOf b ∧
      (Settled (lmScale a ha) (OnePoint.some 0) ↔ Settled (lmScale b hb) (OnePoint.some 0)) ∧
      (Settled (lmScale a ha) OnePoint.infty ↔ Settled (lmScale b hb) OnePoint.infty) := by
  rw [strictIso_limitMotion_iff (lmScale a ha).continuous (lmScale b hb).continuous
    (fun f => f (OnePoint.some 0) = OnePoint.some 0 ∧ f OnePoint.infty = OnePoint.infty)]
  rw [settled_zero_iff, settled_zero_iff, settled_infty_iff, settled_infty_iff]
  constructor
  · rintro ⟨e, h1, h2, h0, hi⟩
    have he : ScaleStrict a b ha hb e := ⟨h1, h2⟩
    have key : ∀ {c d : K} {hc : c ≠ 0} {hd : d ≠ 0} {e : OnePoint K ≃ OnePoint K}, ScaleStrict c d hc hd e →
        e OnePoint.infty = OnePoint.infty → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 := by
      intro c d hc hd e he hi hle
      by_contra hd1
      rw [not_le] at hd1
      have h3 : Tendsto (fun n => (lmScale d hd)^[n] (OnePoint.some 1)) atTop (𝓝 OnePoint.infty) :=
        (lim_gt hd hd1 _ _).2 (Or.inr ⟨by simp, rfl⟩)
      have h4 := (he.2 (e.symm (OnePoint.some 1)) OnePoint.infty).2 (by simpa [hi] using h3)
      have h5 : e.symm (OnePoint.some 1) = OnePoint.infty := by
        rcases hle.lt_or_eq with h | h
        · rcases (lim_lt hc h _ _).1 h4 with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd h (by simp)
        · exact ((lim_norm_one hc h _ _).1 h4).2.symm
      have := congrArg e h5
      rw [e.apply_symm_apply, hi] at this
      exact absurd this (by simp)
    have hi' : e.symm OnePoint.infty = OnePoint.infty := by rw [e.symm_apply_eq, hi]
    have k1 : ‖a‖ ≤ 1 ↔ ‖b‖ ≤ 1 := ⟨key he hi, key he.symm hi'⟩
    have k2 : ‖a‖ = 1 ↔ ‖b‖ = 1 := ⟨he.norm_one, he.symm.norm_one⟩
    refine ⟨order_of_bare ha hb e h1, k1, ?_⟩
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ← not_le, ← not_le, k1, eq_comm, k2, eq_comm]
  · rintro ⟨ho, h1, h2⟩
    obtain ⟨e, he, h0, hi⟩ := scaleStrict_exists ha hb ho (by
      rcases lt_trichotomy ‖a‖ 1 with h | h | h
      · exact Or.inr (Or.inl ⟨h, not_le.1 fun h' => absurd (h2.2 h') (not_le.2 h)⟩)
      · exact Or.inr (Or.inr ⟨h, le_antisymm (h1.1 h.le) (h2.1 h.ge)⟩)
      · exact Or.inl ⟨h, not_le.1 fun h' => absurd (h1.2 h') (not_le.2 h)⟩)
    exact ⟨e, he.1, he.2, h0, hi⟩

/-- `Statement:` a joint limit at `q`, in a regular space and with continuous iterates, is the limit of the orbit of `q`.
-/
private theorem iterLim_orbit {X : Type*} [TopologicalSpace X] [RegularSpace X] {f : X → X} {q L : X}
    [NeBot (𝓝[≠] q)] (hc : ∀ n, ContinuousAt (f^[n]) q) (h : IterLim f (𝓝[≠] q) L) :
    Tendsto (fun n => f^[n] q) atTop (𝓝 L) := by
  rw [(closed_nhds_basis L).tendsto_right_iff]
  rintro V ⟨hV, hVc⟩
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (h hV)
  filter_upwards [ht] with n hn
  exact hVc.mem_of_tendsto ((hc n).tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [hs] with x hx using hst (Set.mk_mem_prod hx hn))

private theorem settled_iff_of_lt {a : K} (ha : a ≠ 0) (h : ‖a‖ < 1) (q : OnePoint K) :
    Settled (lmScale a ha) q ↔ q ≠ OnePoint.infty := by
  constructor
  · rintro hs rfl; exact absurd ((settled_infty_iff a ha).1 hs) (not_le.2 h)
  · intro hq
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe x =>
      refine ⟨OnePoint.some 0, Tendsto.mono_left ?_ (prod_mono_left _ nhdsWithin_le_nhds)⟩
      rw [OnePoint.nhds_coe_eq, ← map_id (f := (atTop : Filter ℕ)), prod_map_map_eq, tendsto_map'_iff]
      have : Tendsto (fun z : K × ℕ => a ^ z.2 * z.1) (𝓝 x ×ˢ atTop) (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).comp tendsto_snd).mul
          (tendsto_fst : Tendsto (fun z : K × ℕ => z.1) (𝓝 x ×ˢ atTop) (𝓝 x))
      exact ((OnePoint.continuous_coe.tendsto 0).comp this).congr fun z =>
        (lm_scale_iterate_some _ _ _ _).symm

private theorem settled_iff_of_gt {a : K} (ha : a ≠ 0) (h : 1 < ‖a‖) (q : OnePoint K) :
    Settled (lmScale a ha) q ↔ q ≠ OnePoint.some 0 := by
  have hs : Semiconj (onePointInvHomeo : OnePoint K ≃ₜ OnePoint K) (lmScale a ha) (lmScale a⁻¹ (inv_ne_zero ha)) :=
    lm_onePointInv_conj_scale a a⁻¹ ha (inv_ne_zero ha) (mul_inv_cancel₀ ha)
  rw [settled_conj_iff _ hs, settled_iff_of_lt _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)]
  exact (onePointInvHomeo : OnePoint K ≃ₜ OnePoint K).injective.ne_iff' onePointInv_zero

private theorem settled_iff_of_eq {a : K} (ha : a ≠ 0) (h : ‖a‖ = 1) (q : OnePoint K) :
    Settled (lmScale a ha) q ↔ lmScale a ha q = q := by
  constructor
  · rintro ⟨L, hL⟩
    have : NeBot (𝓝[≠] q) := by
      induction q using OnePoint.rec with
      | infty => infer_instance
      | coe x => infer_instance
    exact ((lim_norm_one ha h q L).1
      (iterLim_orbit (fun n => ((lmScale a ha).continuous.iterate n).continuousAt) hL)).1
  · intro hq
    refine (settled_iff_stable (lmScale a ha).continuous.continuousAt hq).2 ?_
    induction q using OnePoint.rec with
    | infty => exact (stable_infty_iff a ha).2 h.ge
    | coe x =>
      rcases eq_or_ne x 0 with rfl | hx
      · exact (stable_zero_iff a ha).2 h.le
      · obtain rfl : a = 1 := mul_right_cancel₀ hx ((OnePoint.coe_injective hq).trans (one_mul x).symm)
        have hid : ∀ z : OnePoint K, lmScale (1 : K) ha z = z := fun z => by
          induction z using OnePoint.rec with
          | infty => rfl
          | coe y => rw [lm_scale_some, one_mul]
        intro U hU
        filter_upwards [hU] with z hz n
        rwa [iterate_fixed (hid z)]

/-- `T z L`: every point but `r` has limit `p`, and `r` has limit `r`. Then `r` is singled out by `T`. -/
private theorem sink_char {X : Type*} {T : X → X → Prop} {p r w : X} (hpr : p ≠ r) (hwp : w ≠ p) (hwr : w ≠ r)
    (h : ∀ z L, T z L ↔ (z = r ∧ L = r) ∨ (z ≠ r ∧ L = p)) (q : X) :
    ((∃ L, T q L) ∧ (¬ T q q ∨ (∃ z, z ≠ q ∧ T z q) ∨ ∀ z L, T z L → L = z)) ↔ q ≠ r := by
  constructor
  · rintro ⟨-, h1 | ⟨z, hz, h1⟩ | h1⟩ rfl
    · exact h1 ((h _ _).2 (Or.inl ⟨rfl, rfl⟩))
    · rcases (h _ _).1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
      exacts [hz h2, hpr h2.symm]
    · exact hwp (h1 w p ((h _ _).2 (Or.inr ⟨hwr, rfl⟩))).symm
  · intro hq
    refine ⟨⟨p, (h _ _).2 (Or.inr ⟨hq, rfl⟩)⟩, ?_⟩
    by_cases hqp : q = p
    · exact Or.inr (Or.inl ⟨w, hqp ▸ hwp, (h _ _).2 (Or.inr ⟨hwr, hqp⟩)⟩)
    · refine Or.inl fun h1 => ?_
      rcases (h _ _).1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
      exacts [hq h2, hqp h2]

/-- `Statement:` for a scaling, settled at `q` is read off the limits of single orbits: the orbit of `q` has a limit,
and `q` is not fixed, or is the limit of another point's orbit, or no orbit that moves has a limit. -/
private theorem settled_iff_lim {a : K} (ha : a ≠ 0) (q : OnePoint K) :
    Settled (lmScale a ha) q ↔ (∃ L, Tendsto (fun n => (lmScale a ha)^[n] q) atTop (𝓝 L)) ∧
      (¬ Tendsto (fun n => (lmScale a ha)^[n] q) atTop (𝓝 q) ∨
        (∃ z, z ≠ q ∧ Tendsto (fun n => (lmScale a ha)^[n] z) atTop (𝓝 q)) ∨
        ∀ z L, Tendsto (fun n => (lmScale a ha)^[n] z) atTop (𝓝 L) → L = z) := by
  have w0 : (OnePoint.some 1 : OnePoint K) ≠ OnePoint.some 0 := fun e => one_ne_zero (OnePoint.coe_injective e)
  have wi : (OnePoint.some 1 : OnePoint K) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  have h0 : (OnePoint.some 0 : OnePoint K) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  rcases lt_trichotomy ‖a‖ 1 with h | h | h
  · rw [settled_iff_of_lt ha h]; exact (sink_char h0 w0 wi (lim_lt ha h) q).symm
  · rw [settled_iff_of_eq ha h]
    refine ⟨fun hq => ⟨⟨q, (lim_norm_one ha h _ _).2 ⟨hq, rfl⟩⟩, Or.inr (Or.inr fun z L hz =>
      ((lim_norm_one ha h _ _).1 hz).2)⟩, fun ⟨⟨L, hL⟩, _⟩ => ((lim_norm_one ha h _ _).1 hL).1⟩
  · rw [settled_iff_of_gt ha h]; exact (sink_char h0.symm wi w0 (lim_gt ha h) q).symm

end Classify

/-- `Statement:` INVARIANT: a `StrictIso` between scalings of two proper fields keeps settled and not settled, at every
point. Among limit motions in general it does not (`strictIso_not_settled`). -/
theorem strictIso_scale_settled_iff {K L : Type u} [NontriviallyNormedField K] [ProperSpace K]
    [NontriviallyNormedField L] [ProperSpace L] {a : K} {b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (φ : Motion.StrictIso (limitMotion (lmScale a ha) (lmScale a ha).continuous)
      (limitMotion (lmScale b hb) (lmScale b hb).continuous)) (q : OnePoint K) :
    Settled (lmScale a ha) q ↔ Settled (lmScale b hb) (φ.hom.toFun q) := by
  obtain ⟨e, -, hl, he⟩ := (strictIso_limitMotion_iff (lmScale a ha).continuous (lmScale b hb).continuous
    (fun f => f = φ.hom.toFun)).1 ⟨φ, rfl⟩
  rw [← he, settled_iff_lim, settled_iff_lim]
  simp only [e.surjective.exists, e.surjective.forall, ← hl, ne_eq, e.injective.eq_iff]

/-- `Statement:` the doublings: every `StrictIso` from 2-adic to real doubling keeps settled and not settled, at every
point. The ends are exchanged (`injHom_dblQ2_dblReal_exchange`): 0 of `ℚ_[2]` (`q2_dbl_cells`) goes to `∞` of
`OnePoint ℝ` (`real_dbl_cells`). None of these maps is a homeomorphism (`no_homeoIso_dblQ2_dblReal`). -/
theorem strictIso_dbl_settled_iff (φ : Motion.StrictIso dblQ2 dblReal) (q : Sphere) :
    Settled (lmScale (2 : ℚ_[2]) two_ne_zero) q ↔ Settled (lmScale (2 : ℝ) two_ne_zero) (φ.hom.toFun q) :=
  strictIso_scale_settled_iff two_ne_zero two_ne_zero φ q

/-! ## § VIII. Scalings of the real line up to homeomorphism -/

section RealLine

/-- `Statement:` `x ↦ |x| ^ (p - 1) * x`, the real case of `bendRadial`. -/
private noncomputable def realRadial (p x : ℝ) : ℝ := |x| ^ (p - 1) * x

private theorem realRadial_coe (p x : ℝ) : bendRadial p (x : ℂ) = ((realRadial p x : ℝ) : ℂ) := by
  simp [bendRadial, realRadial, Complex.norm_real]

private noncomputable def realRadialHomeo (p : ℝ) (hp : 0 < p) : ℝ ≃ₜ ℝ where
  toFun := realRadial p
  invFun := realRadial p⁻¹
  left_inv x := by
    have := bendRadial_inv hp (x : ℂ)
    rw [realRadial_coe, realRadial_coe] at this; exact_mod_cast this
  right_inv x := by
    have := bendRadial_inv (inv_pos.2 hp) (x : ℂ)
    rw [inv_inv, realRadial_coe, realRadial_coe] at this; exact_mod_cast this
  continuous_toFun := by
    have : realRadial p = fun x : ℝ => (bendRadial p (x : ℂ)).re := by funext x; rw [realRadial_coe, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp ((bendRadial_continuous hp).comp Complex.continuous_ofReal)
  continuous_invFun := by
    have : realRadial p⁻¹ = fun x : ℝ => (bendRadial p⁻¹ (x : ℂ)).re := by funext x; rw [realRadial_coe, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp ((bendRadial_continuous (inv_pos.2 hp)).comp Complex.continuous_ofReal)

/-- `Statement:` same sign and same side of 1 give a homeomorphism of ℝ, fixing 0, that conjugates the two scalings.
-/
private theorem real_conj_line {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : 0 < a ↔ 0 < b)
    (h : (|a| < 1 ∧ |b| < 1) ∨ (1 < |a| ∧ 1 < |b|)) :
    ∃ e : ℝ ≃ₜ ℝ, (∀ x, e (a * x) = b * e x) ∧ e 0 = 0 := by
  have pa := abs_pos.2 ha
  have pb := abs_pos.2 hb
  have hla : Real.log |a| ≠ 0 := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact (Real.log_neg pa h).ne
    · exact (Real.log_pos h).ne'
  have hp : 0 < Real.log |b| / Real.log |a| := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos_of_neg_of_neg (Real.log_neg pb h2) (Real.log_neg pa h1)
    · exact div_pos (Real.log_pos h2) (Real.log_pos h1)
  set p := Real.log |b| / Real.log |a| with hpdef
  have hpow : |a| ^ p = |b| := by
    rw [Real.rpow_def_of_pos pa, hpdef, mul_div_cancel₀ _ hla, Real.exp_log pb]
  have hm : |a| ^ (p - 1) * a = b := by
    have h1 : |a| ^ (p - 1) * |a| = |b| := by
      rw [Real.rpow_sub_one pa.ne', div_mul_cancel₀ _ pa.ne', hpow]
    rcases lt_or_gt_of_ne ha with hn | hpos
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (hs.2 h) (not_lt.2 hn.le)) hb
      rw [abs_of_neg hbn] at h1
      nth_rewrite 2 [abs_of_neg hn] at h1
      linarith
    · rw [abs_of_pos (hs.1 hpos)] at h1
      nth_rewrite 2 [abs_of_pos hpos] at h1
      exact h1
  refine ⟨realRadialHomeo p hp, fun x => ?_, by simp [realRadialHomeo, realRadial]⟩
  show |a * x| ^ (p - 1) * (a * x) = b * (|x| ^ (p - 1) * x)
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  calc _ = (|a| ^ (p - 1) * a) * (|x| ^ (p - 1) * x) := by ring
    _ = _ := by rw [hm]

private theorem real_one_of {b : ℝ} {hb : b ≠ 0} (h : ScaleConj 1 b one_ne_zero hb) : b = 1 := by
  obtain ⟨e, he⟩ := h
  have := order_of_bare one_ne_zero hb e.toEquiv he
  rw [orderOf_one] at this
  exact orderOf_eq_one_iff.1 this.symm

/-- `Statement:` a homeomorphism conjugating two real scalings keeps the sign of the multiplier. -/
private theorem real_sign {a b : ℝ} {ha : a ≠ 0} {hb : b ≠ 0} (h : ScaleConj a b ha hb) (hpos : 0 < a) : 0 < b := by
  rcases eq_or_ne a 1 with rfl | ha1
  · rw [real_one_of h]; exact one_pos
  obtain ⟨e, he⟩ := h
  by_contra hb0
  have hbn : b < 0 := lt_of_le_of_ne (not_lt.1 hb0) hb
  have notfix : ∀ x : ℝ, 0 < x → ∃ y : ℝ, y ≠ 0 ∧ e (OnePoint.some x) = OnePoint.some y := by
    intro x hx
    have hnf : lmScale b hb (e (OnePoint.some x)) ≠ e (OnePoint.some x) := by
      rw [← he, e.injective.ne_iff, lm_scale_some, OnePoint.coe_injective.ne_iff]
      intro h
      exact ha1 (mul_right_cancel₀ hx.ne' (h.trans (one_mul x).symm))
    generalize e (OnePoint.some x) = w at hnf
    induction w using OnePoint.rec with
    | infty => exact absurd rfl hnf
    | coe y => exact ⟨y, by rintro rfl; exact hnf (scale_fix_zero b hb), rfl⟩
  have hP : IsPreconnected (e '' (OnePoint.some '' Set.Ioi (0 : ℝ))) :=
    (isPreconnected_Ioi.image _ OnePoint.continuous_coe.continuousOn).image _ e.continuous.continuousOn
  have oP : IsOpen (OnePoint.some '' Set.Ioi (0 : ℝ)) := OnePoint.isOpenMap_coe _ isOpen_Ioi
  have oN : IsOpen (OnePoint.some '' Set.Iio (0 : ℝ)) := OnePoint.isOpenMap_coe _ isOpen_Iio
  have hd : Disjoint (OnePoint.some '' Set.Ioi (0 : ℝ)) (OnePoint.some '' Set.Iio (0 : ℝ)) := by
    rw [Set.disjoint_image_iff OnePoint.coe_injective]
    exact Set.disjoint_left.2 fun x (h1 : 0 < x) (h2 : x < 0) => lt_asymm h1 h2
  have hsub : e '' (OnePoint.some '' Set.Ioi (0 : ℝ)) ⊆
      OnePoint.some '' Set.Ioi (0 : ℝ) ∪ OnePoint.some '' Set.Iio (0 : ℝ) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, hxy⟩ := notfix x hx
    rw [show e (x : OnePoint ℝ) = OnePoint.some y from hxy]
    rcases lt_or_gt_of_ne hy with h | h
    · exact Or.inr ⟨y, h, rfl⟩
    · exact Or.inl ⟨y, h, rfl⟩
  obtain ⟨y, hy, h1⟩ := notfix 1 one_pos
  have h2 : e (OnePoint.some a) = OnePoint.some (b * y) := by
    have := he (OnePoint.some 1)
    rwa [lm_scale_some, mul_one, h1, lm_scale_some] at this
  have m1 : OnePoint.some y ∈ e '' (OnePoint.some '' Set.Ioi (0 : ℝ)) := ⟨_, ⟨1, Set.mem_Ioi.2 one_pos, rfl⟩, h1⟩
  have m2 : OnePoint.some (b * y) ∈ e '' (OnePoint.some '' Set.Ioi (0 : ℝ)) := ⟨_, ⟨a, hpos, rfl⟩, h2⟩
  rcases hP.subset_or_subset oP oN hd hsub with h | h
  · have k1 := OnePoint.coe_injective.mem_set_image.1 (h m1)
    have k2 := OnePoint.coe_injective.mem_set_image.1 (h m2)
    simp only [Set.mem_Ioi] at k1 k2
    exact absurd k2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hbn.le k1.le))
  · have k1 := OnePoint.coe_injective.mem_set_image.1 (h m1)
    have k2 := OnePoint.coe_injective.mem_set_image.1 (h m2)
    simp only [Set.mem_Iio] at k1 k2
    exact absurd k2 (not_lt.2 (mul_pos_of_neg_of_neg hbn k1).le)

private theorem eq_of_abs_one {a b : ℝ} (hs : 0 < a ↔ 0 < b) (ha : |a| = 1) (hb : |b| = 1) : a = b := by
  rcases (abs_eq one_pos.le).1 ha with rfl | rfl <;> rcases (abs_eq one_pos.le).1 hb with rfl | rfl <;>
    first | rfl | (norm_num at hs)

/-- `Statement:` two nonzero real multipliers are conjugate on `OnePoint ℝ` by a homeomorphism iff they have the
same sign and either both have absolute value different from 1 or they are equal. The ends may be exchanged. -/
theorem real_conj_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ScaleConj a b ha hb ↔ (0 < a ↔ 0 < b) ∧ ((|a| ≠ 1 ∧ |b| ≠ 1) ∨ a = b) := by
  constructor
  · intro h
    have hs : 0 < a ↔ 0 < b := ⟨real_sign h, real_sign (scaleConj_symm h)⟩
    refine ⟨hs, ?_⟩
    obtain ⟨e, he⟩ := h
    have hsi := scaleStrict_of_homeo e he
    by_cases h1 : |a| = 1
    · exact Or.inr (eq_of_abs_one hs h1 (hsi.norm_one h1))
    · exact Or.inl ⟨h1, fun h2 => h1 (hsi.symm.norm_one h2)⟩
  · rintro ⟨hs, ⟨h1, h2⟩ | rfl⟩
    · have go : ∀ {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0), (0 < a ↔ 0 < b) →
          ((|a| < 1 ∧ |b| < 1) ∨ (1 < |a| ∧ 1 < |b|)) → ScaleConj a b ha hb := by
        intro a b ha hb hs h
        obtain ⟨e, he, -⟩ := real_conj_line ha hb hs h
        exact scaleConj_of_homeo ha hb e he
      have hs' : 0 < a ↔ 0 < b⁻¹ := by rw [inv_pos]; exact hs
      have back : ScaleConj a b⁻¹ ha (inv_ne_zero hb) → ScaleConj a b ha hb := fun h =>
        scaleConj_trans h (scaleConj_symm (scaleConj_inv b hb))
      have pb := abs_pos.2 hb
      rcases lt_or_gt_of_ne h1 with k1 | k1 <;> rcases lt_or_gt_of_ne h2 with k2 | k2
      · exact go ha hb hs (Or.inl ⟨k1, k2⟩)
      · exact back (go ha _ hs' (Or.inl ⟨k1, by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ k2⟩))
      · exact back (go ha _ hs' (Or.inr ⟨k1, by rw [abs_inv]; exact (one_lt_inv₀ pb).2 k2⟩))
      · exact go ha hb hs (Or.inr ⟨k1, k2⟩)
    · exact scaleConj_refl a ha

/-- `Statement:` with 0 of ℝ and `∞` each sent to itself: iff the multipliers have the same sign and are settled at
the same ends. Known on ℝ: for `a ≠ 0` the classes are `1`, `-1`, `(-∞, -1)`, `(-1, 0)`, `(0, 1)` and `(1, ∞)`
(Budnytska, arXiv:0812.4921, Prop. 3.1, p. 5, which credits Kuiper and Robbin, Invent. Math. 19 (1973)); credits in
`ZeroParadox/Multihomed/IterationCell.md`. -/
theorem real_conj_kept_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ e : OnePoint ℝ ≃ₜ OnePoint ℝ, (∀ x, e (lmScale a ha x) = lmScale b hb (e x)) ∧
        e (OnePoint.some 0) = OnePoint.some 0 ∧ e OnePoint.infty = OnePoint.infty) ↔
      (0 < a ↔ 0 < b) ∧
      (Settled (lmScale a ha) (OnePoint.some 0) ↔ Settled (lmScale b hb) (OnePoint.some 0)) ∧
      (Settled (lmScale a ha) OnePoint.infty ↔ Settled (lmScale b hb) OnePoint.infty) := by
  constructor
  · rintro ⟨e, he, h0, hi⟩
    have h : ScaleConj a b ha hb := ⟨e, he⟩
    refine ⟨⟨real_sign h, real_sign (scaleConj_symm h)⟩, ?_, ?_⟩
    · have := settled_conj_iff e he (OnePoint.some 0); rwa [h0] at this
    · have := settled_conj_iff e he OnePoint.infty; rwa [hi] at this
  · rw [settled_zero_iff, settled_zero_iff, settled_infty_iff, settled_infty_iff]
    simp only [Real.norm_eq_abs]
    rintro ⟨hs, h1, h2⟩
    have fin : (∃ e : ℝ ≃ₜ ℝ, (∀ x, e (a * x) = b * e x) ∧ e 0 = 0) → _ := fun ⟨e, he, h0⟩ =>
      (⟨Homeomorph.onePointCongr e, fun x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe z =>
            show OnePoint.some (e (a * z)) = OnePoint.some (b * e z)
            rw [he], congrArg OnePoint.some h0, rfl⟩ :
        ∃ e : OnePoint ℝ ≃ₜ OnePoint ℝ, (∀ x, e (lmScale a ha x) = lmScale b hb (e x)) ∧
          e (OnePoint.some 0) = OnePoint.some 0 ∧ e OnePoint.infty = OnePoint.infty)
    rcases lt_trichotomy |a| 1 with h | h | h
    · exact fin (real_conj_line ha hb hs (Or.inl ⟨h, not_le.1 fun h' => absurd (h2.2 h') (not_le.2 h)⟩))
    · obtain rfl := eq_of_abs_one hs h (le_antisymm (h1.1 h.le) (h2.1 h.ge))
      exact ⟨Homeomorph.refl _, fun _ => rfl, rfl, rfl⟩
    · exact fin (real_conj_line ha hb hs (Or.inr ⟨h, not_le.1 fun h' => absurd (h1.2 h') (not_le.2 h)⟩))

/-- `Statement:` CONTROL: multiplication by 2 and by -2 on `OnePoint ℝ` have a `StrictIso` keeping both ends and no
conjugating homeomorphism. The sign cannot be dropped. -/
theorem sign_needed :
    (∃ φ : Motion.StrictIso (limitMotion (lmScale (2 : ℝ) two_ne_zero) (lmScale _ _).continuous)
        (limitMotion (lmScale (-2 : ℝ) (neg_ne_zero.2 two_ne_zero)) (lmScale _ _).continuous),
      φ.hom.toFun (OnePoint.some 0) = OnePoint.some 0 ∧ φ.hom.toFun OnePoint.infty = OnePoint.infty) ∧
    ¬ ScaleConj (2 : ℝ) (-2) two_ne_zero (neg_ne_zero.2 two_ne_zero) := by
  constructor
  · rw [strict_kept_iff]
    refine ⟨?_, ?_, ?_⟩
    · have key : ∀ c : ℝ, |c| = 2 → orderOf c = 0 := fun c hc => orderOf_eq_zero fun h => by
        have := h.norm_eq_one; rw [Real.norm_eq_abs, hc] at this; norm_num at this
      rw [key 2 (by norm_num), key (-2) (by norm_num)]
    · rw [settled_zero_iff, settled_zero_iff, norm_neg]
    · rw [settled_infty_iff, settled_infty_iff, norm_neg]
  · rw [real_conj_iff]; norm_num

/-- `Statement:` CONTROL: 2 and 1/2 are conjugate on `OnePoint ℝ`, and not with the ends kept. -/
theorem side_needed :
    ScaleConj (2 : ℝ) 2⁻¹ two_ne_zero (inv_ne_zero two_ne_zero) ∧
    ¬ ∃ e : OnePoint ℝ ≃ₜ OnePoint ℝ, (∀ x, e (lmScale (2 : ℝ) two_ne_zero x) =
        lmScale (2⁻¹ : ℝ) (inv_ne_zero two_ne_zero) (e x)) ∧
      e (OnePoint.some 0) = OnePoint.some 0 ∧ e OnePoint.infty = OnePoint.infty := by
  refine ⟨scaleConj_inv 2 two_ne_zero, ?_⟩
  rw [real_conj_kept_iff, settled_zero_iff, settled_zero_iff]
  rintro ⟨-, h, -⟩
  norm_num at h

end RealLine

end ZeroParadox.IterationCell

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox.IterationCell

#print axioms IterLim
#print axioms Settled
#print axioms Stable
#print axioms iterLim_eq
#print axioms Stable.iterLim
#print axioms stable_of_iterLim
#print axioms settled_iff_stable
#print axioms stable_iff_equicontinuousAt
#print axioms not_settled_of_frequently
#print axioms Stable.conj
#print axioms stable_conj_iff
#print axioms Settled.conj
#print axioms settled_conj_iff
#print axioms climb_top_iterLim
#print axioms climb_top_settled
#print axioms descend_bot_settled
#print axioms addOne
#print axioms addOne_infty
#print axioms addOne_iterate
#print axioms addOne_attracts
#print axioms int_addOne_not_settled
#print axioms real_addOne_not_settled
#print axioms ceiling_control
#print axioms scale_fix_zero
#print axioms norm_le_of_settled_zero
#print axioms stable_zero_iff
#print axioms stable_infty_iff
#print axioms settled_zero_iff
#print axioms settled_infty_iff
#print axioms real_dbl_cells
#print axioms norm_two_q2
#print axioms q2_dbl_cells
#print axioms strictIso_dbl_settled_iff
#print axioms strictIso_limitMotion_iff
#print axioms climbTop
#print axioms climbTop_iter
#print axioms climbTop_top
#print axioms climbTop_runs
#print axioms climbTop_neBot
#print axioms strictIso_not_settled
#print axioms group_conj
#print axioms mk_quot_zpowers
#print axioms units_uncountable
#print axioms bare_of_order
#print axioms order_of_bare
#print axioms lim_of_sink
#print axioms lim_gt
#print axioms lim_lt
#print axioms lim_norm_one
#print axioms ScaleStrict
#print axioms ScaleStrict.symm
#print axioms ScaleStrict.trans
#print axioms scaleStrict_of_homeo
#print axioms ScaleStrict.norm_one
#print axioms scaleStrict_exists
#print axioms bare_conj_iff
#print axioms strict_iff
#print axioms norm_needed
#print axioms iterLim_orbit
#print axioms settled_iff_of_lt
#print axioms settled_iff_of_gt
#print axioms settled_iff_of_eq
#print axioms sink_char
#print axioms settled_iff_lim
#print axioms strictIso_scale_settled_iff
#print axioms strict_kept_iff
#print axioms realRadial
#print axioms realRadial_coe
#print axioms realRadialHomeo
#print axioms real_conj_line
#print axioms real_one_of
#print axioms real_sign
#print axioms eq_of_abs_one
#print axioms real_conj_iff
#print axioms real_conj_kept_iff
#print axioms sign_needed
#print axioms side_needed

end PurityCheck
