import ZeroParadox.Multihomed.LimitMotion
import ZeroParadox.Multihomed.TH3Die
import ZeroParadox.Order.UpAndOver
import ZeroParadox.Order.Snap
import ZeroParadox.Valuation.PolePassage
import ZeroParadox.Valuation.PlaceMetric
import ZeroParadox.Information.CrossingTrials
import ZeroParadox.Information.PoleWithinEnsemble
import ZeroParadox.Information.TwoRequirements
import ZeroParadox.Information.MaxEntropy
import ZeroParadox.Information.BottomTotality
import ZeroParadox.Information.Surprisal
import ZeroParadox.Information.Dial
import ZeroParadox.Order.DieJoints
import ZeroParadox.Computability.Kleene
import ZeroParadox.Valuation.TowerHeightFloor
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The givens at the die level: each a `Prop` (all but `GConnected`, `GJoined` on a die `Motion`), proved or refuted per chart; and a table of the limit roles in fourteen charts

## Engineer's Take

I think these are all the assumptions that we make... That the bottom is infinitely complex and
minimally complex at the same time.. and that it's concurrently both discrete and continuous? And
that when discrete, aka "outside the magnet/weaker state" that breaking away and returning to zero
the long way around through Infinity moving up... Happens

... we represented the continuous motion as going through the core of the magnet as opposed to
traversing the field lines on the outside where the outside lines have longer physical distance to
go but that longer distance is still a fixed amount.. hence the shattering into fixed discrete
steps..

... Ax-b1 seems opposing because that's the chart we're evaluating in..

... it's a new route to zero, although the actual ends of the poll itself zero and infinity are
still "what they are".. each one of those field lines that I'm visualizing is unique in nature

... It feels like these givens should be representable at the die level of abstraction.

---

Every given is a `Prop`, never a class field. All but `GConnected` and `GJoined` take a die `Motion`
(`ZeroParadox/Die.lean`); those two take two points of a topological space. § 0 the charts; § I the
givens; § II per chart, with controls; § III the field lines; § IV given these, then; § V the limits;
§ VI what stays a hypothesis; § VII the role table. Long form: `ZeroParadox/Givens.md`.
-/

set_option maxHeartbeats 400000

open Filter Topology OnePoint

namespace ZeroParadox

open ZPSemilattice

/-! ## § 0. The charts: four limit motions (`ZeroParadox/Multihomed/LimitMotion.lean`) -/

/-- `Statement:` doubling on the 2-adic sphere `OnePoint ℚ_[2]`, as a limit motion. -/
noncomputable abbrev dblQ2 : Motion Sphere :=
  limitMotion (lmScale (2 : ℚ_[2]) two_ne_zero) (lmScale (2 : ℚ_[2]) two_ne_zero).continuous
/-- `Statement:` halving on `OnePoint ℚ_[2]`, as a limit motion. -/
noncomputable abbrev hlvQ2 : Motion Sphere :=
  limitMotion (lmScale (2⁻¹ : ℚ_[2]) (inv_ne_zero two_ne_zero))
    (lmScale (2⁻¹ : ℚ_[2]) (inv_ne_zero two_ne_zero)).continuous
/-- `Statement:` doubling on the real projective line `OnePoint ℝ`, as a limit motion. -/
noncomputable abbrev dblReal : Motion (OnePoint ℝ) :=
  limitMotion (lmScale (2 : ℝ) two_ne_zero) (lmScale (2 : ℝ) two_ne_zero).continuous
/-- `Statement:` halving on `OnePoint ℝ`, as a limit motion. -/
noncomputable abbrev hlvReal : Motion (OnePoint ℝ) :=
  limitMotion (lmScale (2⁻¹ : ℝ) (inv_ne_zero two_ne_zero))
    (lmScale (2⁻¹ : ℝ) (inv_ne_zero two_ne_zero)).continuous

/-- `Statement:` the extended absolute value on `OnePoint ℝ`, `⊤` at `∞`; the real analogue of `sNorm`. -/
noncomputable def realSphNorm : OnePoint ℝ → ENNReal
  | (∞ : OnePoint ℝ) => ⊤
  | OnePoint.some x => (‖x‖₊ : ENNReal)

/-- `Statement:` the preorder on `OnePoint ℝ` lifted along `realSphNorm` (analogue of `lmSphN`). -/
noncomputable abbrev lmRealN : Preorder (OnePoint ℝ) := Preorder.lift realSphNorm

/-! ## § I. The givens, as predicates (never class fields)

Tim's three: (a) minimally and maximally complex at once: `GMinMax`, `GCoincidence`; (b) the
0-to-infinity run discrete and continuous: `GDiscrete`, `GCoverAtLanding`, `GConnected`, `GJoined`,
`GTwoCharts`; (c) breaking away and returning to zero the long way round: `GLeavesByRun`,
`GClimbNotLoop`, `GReturnToStart`. -/

section Givens
variable {α β : Type*}

/-- `Statement:` given (b), discrete face (AX-B1 along the run): some step moves, and every moving
step is a cover, one way or the other, in the view order `P`. A property of the pair `(M, P)`: real
doubling fails it in `lmRealN` and meets it in the order lifted from `realExpView` (§ II-1). -/
def GDiscrete (M : Motion α) (P : Preorder α) : Prop :=
  (∃ a b, M.step a b ∧ a ≠ b) ∧
    ∀ a b, M.step a b → a ≠ b → (@CovBy α P.toLT a b ∨ @CovBy α P.toLT b a)

/-- `Statement:` given (b), discrete face at a landing: some landing steps to a cover of it. -/
def GCoverAtLanding (M : Motion α) (P : Preorder α) : Prop :=
  ∃ y b, M.IsLanding y ∧ M.step y b ∧ @CovBy α P.toLT y b

/-- `Statement:` given (b), continuous face, component form: `q` is in `p`'s connected component. -/
def GConnected [TopologicalSpace α] (p q : α) : Prop := q ∈ connectedComponent p

/-- `Statement:` given (b), continuous face, path form: `th3PathMotion` steps from `p` to `q`. -/
def GJoined [TopologicalSpace α] (p q : α) : Prop := (th3PathMotion α).step p q

/-- `Statement:` given (a): `p` steps only to itself and is the limit sink off `q`. -/
def GMinMax (M : Motion α) (p q : α) : Prop := M.SelfOnlyAt p ∧ lmSinkOf M p q

/-- `Statement:` given (c), the climb: the corner fires as a climb, never as a loop. -/
def GClimbNotLoop (M : Motion α) : Prop := M.Climb ∧ ¬ M.Loop

/-- `Statement:` given (c), the return to a fixed destination: the tail of `s` is a run whose stage
closure contains `s 0`. The first step `s 0 → s 1` is NOT asked to be a step of `M`. -/
def GReturnToStart (M : Motion α) (s : ℕ → α) : Prop :=
  ∃ c, M.RunClosure (fun n => s (n + 1)) c ∧ s 0 ∈ c

/-- `Statement:` given (c), breaking away: some run of `M` starts at `y` and leaves it at once. -/
def GLeavesByRun (M : Motion α) (y : α) : Prop := ∃ s : ℕ → α, M.IsRun s ∧ s 0 = y ∧ s 1 ≠ y

/-- `Statement:` given (a), coincidence face (ruling 74): a strict map of motions sends `y`, least
in the source view and stepping only to itself, to a point greatest in the target view and stepping
only to itself, and sends no other point there. -/
def GCoincidence (M : Motion α) (N : Motion β) (P : Preorder α) (Q : Preorder β) (y : α) : Prop :=
  ∃ φ : Motion.Hom M N, M.SelfOnlyAt y ∧ (∀ x, @LE.le α P.toLE y x) ∧ N.SelfOnlyAt (φ.toFun y) ∧
    (∀ z, @LE.le β Q.toLE z (φ.toFun y)) ∧ ∀ x, x ≠ y → φ.toFun x ≠ φ.toFun y

/-- `Statement:` given (b), two charts: two dipoles, the poles disconnected in the first carrier
and connected in the second. No map between the motions is asked for. -/
def GTwoCharts [TopologicalSpace α] [TopologicalSpace β] (M N : Motion α) (p q : α)
    (M' N' : Motion β) (p' q' : β) : Prop :=
  lmDipole M N p q ∧ lmDipole M' N' p' q' ∧ q ∉ connectedComponent p ∧ q' ∈ connectedComponent p'

/-- `Statement:` INVARIANT under reversal: `GDiscrete M P` gives `GDiscrete M.reverse P`. -/
theorem GDiscrete.reverse {M : Motion α} {P : Preorder α} (h : GDiscrete M P) :
    GDiscrete M.reverse P := by
  obtain ⟨⟨a, b, hs, hne⟩, hall⟩ := h
  exact ⟨⟨b, a, hs, hne.symm⟩, fun x y hs hne => (hall y x hs hne.symm).symm⟩

end Givens

/-! ## § II. Per chart, with controls -/

/-! ### § II-0. General facts about limit motions and identity-UP motions -/

/-- `Statement:` a limit motion on a Hausdorff space has no corner. -/
theorem lm_not_corner {X : Type*} [TopologicalSpace X] [T2Space X] {g : X → X}
    (hg : Continuous g) : ¬ (limitMotion g hg).Corner := by
  rintro ⟨y, b, z, hy, hs, hz, hzb⟩
  have hfix : g y = y := (lm_isLanding_iff (hg := hg) y).1 hy
  have hb : b = y := (show b = g y from hs).trans hfix
  subst hb
  exact hzb (Part.mem_unique hz hy)

/-- `Statement:` so it neither climbs nor loops. -/
theorem lm_not_climb_not_loop {X : Type*} [TopologicalSpace X] [T2Space X] {g : X → X}
    (hg : Continuous g) : ¬ (limitMotion g hg).Climb ∧ ¬ (limitMotion g hg).Loop :=
  ⟨fun h => lm_not_corner hg (Motion.climb_corner _ h),
   fun h => lm_not_corner hg (Motion.loop_corner _ h)⟩

/-- `Statement:` and no landing of it steps to a cover, in any view. -/
theorem lm_not_coverAtLanding {X : Type*} [TopologicalSpace X] [T2Space X] {g : X → X}
    (hg : Continuous g) (P : Preorder X) : ¬ GCoverAtLanding (limitMotion g hg) P := by
  rintro ⟨y, b, hy, hs, hc⟩
  have hfix : g y = y := (lm_isLanding_iff (hg := hg) y).1 hy
  have hb : b = y := (show b = g y from hs).trans hfix
  subst hb
  exact @lt_irrefl X P b hc.1

/-- `Statement:` an orbit with no fixed stage is a run closing at UP of its start. -/
theorem lm_orbit_runClosure {X : Type*} [TopologicalSpace X] [T2Space X] {g : X → X}
    (hg : Continuous g) (x : X) (hnf : ∀ n, g (g^[n] x) ≠ g^[n] x) :
    (limitMotion g hg).RunClosure (fun n => g^[n] x) ((limitMotion g hg).up x) :=
  ⟨lm_isRun (hg := hg) x, Motion.stageClosure_of_run (lm_upStepInvariant (hg := hg))
    (lm_isRun (hg := hg) x) (fun n h => hnf n ((lm_isLanding_iff (hg := hg) _).1 h))⟩

/-- `Statement:` a motion with identity UP has no corner. -/
theorem idUp_not_corner {α : Type*} (s : α → α → Prop) :
    ¬ (Motion.ofTotal (id : α → α) (fun _ => rfl) s).Corner := by
  rintro ⟨y, b, z, -, -, hz, hzb⟩
  exact hzb (Part.mem_some_iff.1 hz)

/-! ### § II-1. Given (b), discrete face -/

/-- `Statement:` in `lmSphN`, `2x ⋖ x` for nonzero `x` of `ℚ_[2]` (norms are powers of 2). -/
theorem q2_double_covBy (x : ℚ_[2]) (hx : x ≠ 0) :
    @CovBy Sphere lmSphN.toLT (OnePoint.some (2 * x)) (OnePoint.some x) := by
  have h2n : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have key : ∀ a b : ℚ_[2], @LT.lt Sphere lmSphN.toLT (OnePoint.some a) (OnePoint.some b) ↔
      ‖a‖ < ‖b‖ := fun a b => by
    show sNorm (OnePoint.some a) < sNorm (OnePoint.some b) ↔ _
    simp only [sNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm]
  refine ⟨(key _ _).2 ?_, fun c h1 h2 => ?_⟩
  · rw [norm_mul, h2n]; linarith
  · induction c using OnePoint.rec with
    | infty =>
      change sNorm OnePoint.infty < sNorm (OnePoint.some x) at h2
      simp [sNorm] at h2
    | coe w =>
      rw [key] at h1 h2
      rw [norm_mul, h2n] at h1
      have hw : w ≠ 0 := by
        rintro rfl; rw [norm_zero] at h1; linarith
      obtain ⟨m, hm⟩ := Padic.padicNormE.image (p := 2) hx
      obtain ⟨n, hn⟩ := Padic.padicNormE.image (p := 2) hw
      rw [hm, hn] at h1
      rw [hm, hn] at h2
      push_cast at h1 h2
      have e : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-m) = (2 : ℝ) ^ (-m - 1) := by
        rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      rw [e] at h1
      have a1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
      have a2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
      omega

/-- `Statement:` 2-adic doubling chart: `GDiscrete` holds in `lmSphN`. -/
theorem q2_GDiscrete : GDiscrete dblQ2 lmSphN := by
  refine ⟨⟨OnePoint.some 1, OnePoint.some 2, ?_, ?_⟩, ?_⟩
  · show OnePoint.some (2 : ℚ_[2]) = lmScale (2 : ℚ_[2]) two_ne_zero (OnePoint.some 1)
    rw [lm_scale_some, mul_one]
  · intro e; have := OnePoint.coe_injective e; norm_num at this
  · intro a b hs hne
    have hb : b = lmScale (2 : ℚ_[2]) two_ne_zero a := hs
    induction a using OnePoint.rec with
    | infty => exact absurd (hb.trans (lm_scale_infty _ _)).symm hne
    | coe x =>
      rw [lm_scale_some] at hb
      subst hb
      have hx : x ≠ 0 := by rintro rfl; exact hne (by rw [mul_zero])
      exact Or.inr (q2_double_covBy x hx)

/-- `Statement:` 2-adic halving chart (OVER reversed): `GDiscrete` holds too. -/
theorem q2_hlv_GDiscrete : GDiscrete hlvQ2 lmSphN := by
  obtain ⟨⟨a, b, hs, hne⟩, hall⟩ := q2_GDiscrete
  exact ⟨⟨b, a, (lm_hlv_step_reverse b a).2 hs, hne.symm⟩,
    fun x y h hne => (hall y x ((lm_hlv_step_reverse x y).1 h) hne.symm).symm⟩

/-- `Statement:` no landing of 2-adic doubling steps to a cover, in any view of `Sphere`. -/
theorem q2_not_GCoverAtLanding (P : Preorder Sphere) : ¬ GCoverAtLanding dblQ2 P :=
  lm_not_coverAtLanding _ P

/-- `Statement:` real doubling chart: `GDiscrete` FAILS in `lmRealN` (`1 → 2`, with `3/2` between). -/
theorem real_not_GDiscrete : ¬ GDiscrete dblReal lmRealN := by
  rintro ⟨-, h⟩
  have hs : dblReal.step (OnePoint.some 1) (OnePoint.some 2) := by
    show OnePoint.some (2 : ℝ) = lmScale (2 : ℝ) two_ne_zero (OnePoint.some 1)
    rw [lm_scale_some, mul_one]
  have hne : (OnePoint.some (1 : ℝ) : OnePoint ℝ) ≠ OnePoint.some 2 := fun e => by
    have := OnePoint.coe_injective e; norm_num at this
  have key : ∀ a b : ℝ, @LT.lt (OnePoint ℝ) lmRealN.toLT (OnePoint.some a) (OnePoint.some b) ↔
      |a| < |b| := fun a b => by
    show realSphNorm (OnePoint.some a) < realSphNorm (OnePoint.some b) ↔ _
    simp only [realSphNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs]
  rcases h _ _ hs hne with hc | hc
  · exact hc.2 ((key 1 (3 / 2)).2 (by norm_num)) ((key (3 / 2) 2).2 (by norm_num))
  · exact absurd ((key 2 1).1 hc.1) (by norm_num)

/-- `Statement:` real halving chart: `GDiscrete` FAILS in `lmRealN` (`1 → 1/2`, with `3/4` between). -/
theorem real_hlv_not_GDiscrete : ¬ GDiscrete hlvReal lmRealN := by
  rintro ⟨-, h⟩
  have hs : hlvReal.step (OnePoint.some 1) (OnePoint.some 2⁻¹) := by
    show OnePoint.some (2⁻¹ : ℝ) = lmScale (2⁻¹ : ℝ) (inv_ne_zero two_ne_zero) (OnePoint.some 1)
    rw [lm_scale_some, mul_one]
  have hne : (OnePoint.some (1 : ℝ) : OnePoint ℝ) ≠ OnePoint.some 2⁻¹ := fun e => by
    have := OnePoint.coe_injective e; norm_num at this
  have key : ∀ a b : ℝ, @LT.lt (OnePoint ℝ) lmRealN.toLT (OnePoint.some a) (OnePoint.some b) ↔
      |a| < |b| := fun a b => by
    show realSphNorm (OnePoint.some a) < realSphNorm (OnePoint.some b) ↔ _
    simp only [realSphNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs]
  rcases h _ _ hs hne with hc | hc
  · exact absurd ((key 1 2⁻¹).1 hc.1) (by norm_num)
  · exact hc.2 ((key 2⁻¹ (3 / 4)).2 (by norm_num)) ((key (3 / 4) 1).2 (by norm_num))

/-- `Statement:` `Int.log 2 (2 * r) = Int.log 2 r + 1` for `0 < r` in ℝ. -/
theorem givens_log2_two_mul {r : ℝ} (hr : 0 < r) : Int.log 2 (2 * r) = Int.log 2 r + 1 := by
  apply _root_.le_antisymm
  · have h := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) r
    have : 2 * r < (2 : ℝ) ^ (Int.log 2 r + 1 + 1) := by
      push_cast at h; rw [zpow_add_one₀ (by norm_num)]; linarith
    have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by positivity)).1 this
    omega
  · apply (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by positivity)).1
    rw [zpow_add_one₀ (by norm_num)]
    have := Int.zpow_log_le_self (b := 2) (by norm_num) hr
    push_cast at this ⊢
    linarith

/-- `Statement:` the binary-exponent view of `OnePoint ℝ`: `Int.log 2 |x|` at `x`, `0` at `∞`. -/
noncomputable def realExpView : OnePoint ℝ → ℤ
  | (∞ : OnePoint ℝ) => 0
  | OnePoint.some x => Int.log 2 |x|

/-- `Statement:` CONTROL (order-relativity): real doubling MEETS `GDiscrete` in the order lifted
from `realExpView`, though it fails it in `lmRealN` (`real_not_GDiscrete`). -/
theorem real_dbl_GDiscrete_expView : GDiscrete dblReal (Preorder.lift realExpView) := by
  refine ⟨⟨OnePoint.some 1, OnePoint.some 2, ?_, ?_⟩, ?_⟩
  · show OnePoint.some (2 : ℝ) = lmScale (2 : ℝ) two_ne_zero (OnePoint.some 1)
    rw [lm_scale_some, mul_one]
  · intro e; have := OnePoint.coe_injective e; norm_num at this
  · intro a b hs hne
    have hb : b = lmScale (2 : ℝ) two_ne_zero a := hs
    induction a using OnePoint.rec with
    | infty => exact absurd (hb.trans (lm_scale_infty _ _)).symm hne
    | coe x =>
      rw [lm_scale_some] at hb
      subst hb
      have hx : x ≠ 0 := by rintro rfl; exact hne (by rw [mul_zero])
      have hv : realExpView (OnePoint.some (2 * x)) = realExpView (OnePoint.some x) + 1 := by
        show Int.log 2 |2 * x| = Int.log 2 |x| + 1
        rw [abs_mul, abs_two]; exact givens_log2_two_mul (abs_pos.2 hx)
      refine Or.inl ⟨?_, fun c h1 h2 => ?_⟩
      · show realExpView _ < realExpView _; omega
      · have h1' : realExpView (OnePoint.some x) < realExpView c := h1
        have h2' : realExpView c < realExpView (OnePoint.some (2 * x)) := h2
        omega

/-- `Statement:` at the native absolute value of `ℚ_[2]`, the nonzero norms are exactly the integer
powers of 2 (`Padic.padicNormE.image` for one inclusion, `Padic.norm_p_zpow` for the other). -/
theorem q2_norm_image :
    (fun x : ℚ_[2] => ‖x‖) '' {x | x ≠ 0} = Set.range (fun k : ℤ => (2 : ℝ) ^ k) := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := Padic.padicNormE.image (p := 2) hx
    exact ⟨-n, by simp only at hn ⊢; rw [hn]; push_cast; rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(2 : ℚ_[2]) ^ (-k), zpow_ne_zero _ two_ne_zero, ?_⟩
    simpa using Padic.norm_p_zpow (p := 2) (-k)

/-- `Statement:` so above a nonzero norm the next norm is at least its double: no norm of `ℚ_[2]`
lies strictly between `‖x‖` and `2 * ‖x‖`. -/
theorem q2_norm_gap {x y : ℚ_[2]} (hx : x ≠ 0) (h : ‖x‖ < ‖y‖) : 2 * ‖x‖ ≤ ‖y‖ := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg _))
  obtain ⟨m, hm⟩ := Padic.padicNormE.image (p := 2) hx
  obtain ⟨n, hn⟩ := Padic.padicNormE.image (p := 2) hy
  rw [hm, hn] at h ⊢
  push_cast at h ⊢
  have a := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have e : (2 : ℝ) * (2 : ℝ) ^ (-m) = (2 : ℝ) ^ (-m + 1) := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  rw [e]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `Statement:` at the native absolute value of ℝ, the nonzero values are every positive real. -/
theorem real_norm_image : (fun x : ℝ => |x|) '' {x | x ≠ 0} = Set.Ioi 0 := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩; exact abs_pos.2 hx
  · intro hr
    exact ⟨r, ne_of_gt hr, abs_of_pos hr⟩

/-- `Statement:` so between any two positive values another absolute value lies. -/
theorem real_norm_dense {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ x : ℝ, a < |x| ∧ |x| < b :=
  ⟨(a + b) / 2, by rw [abs_of_pos (by linarith)]; constructor <;> linarith⟩

/-- `Statement:` at nonzero `x : ℝ`, `|x|` lies in the band `log2Band (realExpView x)`
(`ZeroParadox/Information/Dial.lean` § XV). -/
theorem realExpView_mem_log2Band {x : ℝ} (hx : x ≠ 0) :
    |x| ∈ log2Band (realExpView (OnePoint.some x)) :=
  (mem_log2Band_iff (abs_pos.2 hx) _).2 rfl

/-- `Statement:` for every `k : ℤ`, the nonzero absolute values of ℝ fill `log2Band k` and meet its
interior, while the nonzero norms of `ℚ_[2]` meet `log2Band k` exactly at its left end `2 ^ k`.
`Reading:` CARRIER, the keyway: the slots are the band indices, a key is a positive real, its
tolerance the band `Int.log 2` sends to one slot, one doubling wide (constant ratio of the ends,
length halving one band down, `log2Band_length`). The real chart fills each band; the 2-adic chart
sits on the rungs `2 ^ k` with zero tolerance (`q2_log2_norm`). Rounding makes the run discrete
(`real_dbl_GDiscrete_expView`) and creates no first step off ⊥ of `WithBot ℤ`
(`log2Chart_stepOff_mass_zero`). -/
theorem log2Band_two_charts (k : ℤ) :
    log2Band k ⊆ (fun x : ℝ => |x|) '' {x | x ≠ 0} ∧
      (∃ x : ℝ, |x| ∈ Set.Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) ∧
      (fun x : ℚ_[2] => ‖x‖) '' {x | x ≠ 0} ∩ log2Band k = {(2 : ℝ) ^ k} := by
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) k
  have hlt : (2 : ℝ) ^ k < 2 ^ (k + 1) := by
    have := (log2Band_length k).1; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [real_norm_image]; intro y hy; exact lt_of_lt_of_le hk hy.1
  · obtain ⟨x, h1, h2⟩ := real_norm_dense hk hlt; exact ⟨x, h1, h2⟩
  · ext r
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hb⟩
      by_contra hne
      exact q2_norm_not_mem_Ioo x k ⟨lt_of_le_of_ne hb.1 (Ne.symm hne), hb.2⟩
    · rintro rfl
      refine ⟨?_, le_refl _, hlt⟩
      rw [q2_norm_image]; exact ⟨k, rfl⟩

/-- `Statement:` in ℝ, `2 ∈ closedBall 1 1` and `closedBall 1 1 ≠ closedBall 2 1`: not every point
of a closed ball is a centre, as it is in an ultrametric space
(Mathlib `IsUltrametricDist.closedBall_eq_of_mem`). -/
theorem real_not_every_point_centre :
    (2 : ℝ) ∈ Metric.closedBall (1 : ℝ) 1 ∧
      Metric.closedBall (1 : ℝ) 1 ≠ Metric.closedBall (2 : ℝ) 1 := by
  refine ⟨by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num, fun h => ?_⟩
  have h3 : (3 : ℝ) ∈ Metric.closedBall (2 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq]; norm_num
  rw [← h, Metric.mem_closedBall, Real.dist_eq] at h3; norm_num at h3

/-- `Statement:` in ℝ, `3/2` is the one point equidistant from 1 and 2, the ends of `log2Band 0`; in an
ultrametric space `dist a b ≤ max (dist a m) (dist m b)` for every `m` (Mathlib `dist_triangle_max`). -/
theorem real_log2Band_has_middle (m : ℝ) : dist m 1 = dist m 2 ↔ m = 3 / 2 := by
  rw [Real.dist_eq, Real.dist_eq]
  constructor
  · intro h
    rcases le_or_gt 1 m with h1 | h1 <;> rcases le_or_gt 2 m with h2 | h2
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)] at h; linarith
    · linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h; linarith
  · rintro rfl; norm_num [abs_of_pos, abs_of_neg]

/-- `Statement:` `MachinePhase` chart: `GDiscrete` holds in ZP-A's induced order. -/
theorem machine_GDiscrete :
    GDiscrete machineJoinMotion (zpSemilatticeSup MachinePhase).toPreorder := by
  refine ⟨⟨c₀, c₁, ⟨c₁, t_snap_machine.symm⟩, by decide⟩, ?_⟩
  rintro a b ⟨z, rfl⟩ hne
  cases a <;> cases z
  · exact absurd rfl hne
  · exact Or.inl t_snap_derived_cover.2
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- `Statement:` `MachinePhase` chart: some landing of `machineJoinMotion` steps to a cover of it in
ZP-A's induced order. The proof's witness is `c₀`, ⊥ of `MachinePhase`, stepping to `c₁`. -/
theorem machine_GCoverAtLanding :
    GCoverAtLanding machineJoinMotion (zpSemilatticeSup MachinePhase).toPreorder :=
  ⟨c₀, c₁, Part.mem_some _, ⟨c₁, t_snap_machine.symm⟩, t_snap_derived_cover.2⟩

/-- `Statement:` ordinal chart (universe 0): `GDiscrete` holds for `ordinalSuccMotion` (OVER = `Order.succ`). -/
theorem ordinal_GDiscrete : GDiscrete ordinalSuccMotion.{0} inferInstance := by
  refine ⟨⟨0, Order.succ 0, rfl, (Order.lt_succ 0).ne⟩, ?_⟩
  rintro a b (rfl : b = Order.succ a) -
  exact Or.inl (Order.covBy_succ a)

/-- `Statement:` ordinal chart (universe 0): some landing of `ordinalSuccMotion` steps to its
successor, a cover of it. The proof's witness is ε₀. -/
theorem ordinal_GCoverAtLanding : GCoverAtLanding ordinalSuccMotion.{0} inferInstance :=
  ⟨Ordinal.epsilon 0, Order.succ (Ordinal.epsilon 0),
    Part.mem_some_iff.2 (Ordinal.nfp_eq_self (Ordinal.omega0_opow_epsilon 0)).symm, rfl,
    Order.covBy_succ _⟩

/-- `Statement:` CONTROL, ordinal tower chart (universe 0): `ordinalTowerMotion` (OVER `α ↦ ω^α`)
fails `GDiscrete` (1 steps to ω, and 2 lies between) and fails `GCoverAtLanding`, in `Ordinal`'s
own order. -/
theorem ordinal_tower_not_discrete :
    ¬ GDiscrete ordinalTowerMotion.{0} inferInstance ∧
      ¬ GCoverAtLanding ordinalTowerMotion.{0} inferInstance := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, h⟩
    have hs : ordinalTowerMotion.{0}.step 1 (Ordinal.omega0 ^ (1 : Ordinal.{0})) := rfl
    have h1w : (1 : Ordinal.{0}) < Ordinal.omega0 ^ (1 : Ordinal.{0}) := by
      rw [Ordinal.opow_one]; exact Ordinal.one_lt_omega0
    rcases h _ _ hs h1w.ne with hc | hc
    · refine hc.2 (c := 2) ?_ ?_
      · exact one_lt_two
      · rw [Ordinal.opow_one]; exact_mod_cast Ordinal.natCast_lt_omega0 2
    · exact absurd hc.1 (not_lt.2 h1w.le)
  · rintro ⟨y, b, hy, hs, hc⟩
    have hfix : Ordinal.omega0 ^ y = y := (ordinalTowerMotion_isLanding_iff y).1 hy
    have hb : b = y := (show b = Ordinal.omega0 ^ y from hs).trans hfix
    subst hb
    exact lt_irrefl _ hc.1

/-- `Statement:` every `UpAndOver` meets `GDiscrete`, from its corner. -/
theorem upAndOver_GDiscrete {α : Type*} [PartialOrder α] (U : UpAndOver α) :
    GDiscrete U.toMotion inferInstance := by
  obtain ⟨y, b, -, hb, -⟩ := U.corner
  exact ⟨⟨y, b, hb, hb.lt.ne⟩, fun _ _ h _ => Or.inl h⟩

/-- `Statement:` and `GCoverAtLanding`. -/
theorem upAndOver_GCoverAtLanding {α : Type*} [PartialOrder α] (U : UpAndOver α) :
    GCoverAtLanding U.toMotion inferInstance := by
  obtain ⟨y, b, hy, hb, -⟩ := U.corner
  exact ⟨y, b, Part.mem_some_iff.2 hy.closure_eq.symm, hb, hb⟩

/-- `Statement:` CONTROL (`Unit`): no motion on `Unit` meets `GDiscrete`. -/
theorem unit_not_GDiscrete (M : Motion Unit) (P : Preorder Unit) : ¬ GDiscrete M P :=
  fun ⟨⟨_, _, _, h⟩, _⟩ => h rfl

-- Statement: CONTROL (ℝ): there is no `UpAndOver` on ℝ at all.
example : IsEmpty (UpAndOver ℝ) := UpAndOver.isEmpty_of_denselyOrdered

/-- `Statement:` in `lmSphN`, `a < b` for points of `ℚ_[2]` iff `‖a‖ < ‖b‖`. -/
theorem sph_lt_iff (a b : ℚ_[2]) :
    @LT.lt Sphere lmSphN.toLT (OnePoint.some a) (OnePoint.some b) ↔ ‖a‖ < ‖b‖ := by
  show sNorm (OnePoint.some a) < sNorm (OnePoint.some b) ↔ _
  simp only [sNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm]

/-- `Statement:` in `lmSphN`, 0 of `ℚ_[2]` has no first step (no cover), although
`GDiscrete dblQ2 lmSphN` holds (`q2_GDiscrete`): covers along the run do not give a first step at
0 of `ℚ_[2]`. -/
theorem q2_zero_not_firstStep : ¬ @HasFirstStep Sphere lmSphN.toLT (OnePoint.some 0) := by
  rintro ⟨c, h0c, hc⟩
  have h2n : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using (Padic.norm_p (p := 2))
  induction c using OnePoint.rec with
  | infty =>
    refine hc (c := OnePoint.some 1) ((sph_lt_iff _ _).2 (by simp)) ?_
    show sNorm (OnePoint.some 1) < sNorm OnePoint.infty
    simp [sNorm]
  | coe x =>
    have hx : 0 < ‖x‖ := by simpa using (sph_lt_iff _ _).1 h0c
    refine hc (c := OnePoint.some (2 * x)) ((sph_lt_iff _ _).2 ?_) ((sph_lt_iff _ _).2 ?_)
    · rw [norm_zero, norm_mul, h2n]; positivity
    · rw [norm_mul, h2n]; linarith

/-! ### § II-2. Given (b), continuous face -/

/-- `Statement:` on `OnePoint ℝ`, ∞ is in the connected component of 0 of ℝ. -/
theorem real_GConnected : GConnected (OnePoint.some (0 : ℝ)) (∞ : OnePoint ℝ) :=
  real_zero_infty_connected

/-- `Statement:` on `Sphere`, ∞ is not in the connected component of 0 of `ℚ_[2]`. -/
theorem q2_not_GConnected : ¬ GConnected (OnePoint.some (0 : ℚ_[2]) : Sphere) ∞ :=
  arc_never_meets_infty.2.2.2.1

/-- `Statement:` and no path joins them. -/
theorem q2_not_GJoined : ¬ GJoined (OnePoint.some (0 : ℚ_[2]) : Sphere) ∞ :=
  fun h => no_path_zero_infty.false h.somePath

-- Statement: the order half: in ℝ, 0 has no first step.
example : ¬ HasFirstStep (0 : ℝ) := axb1_fails_in_ordered_field

/-! ### § II-3. Given (b), two charts at once -/

/-- `Statement:` the two dipoles (`ℚ_[2]` disconnected, ℝ connected), and one rational orbit
`2ⁿ · 1` tending to 0 in `ℚ_[2]` and to infinity in ℝ (`doubling_place_dichotomy`). -/
theorem givens_two_charts :
    GTwoCharts dblQ2 hlvQ2 (OnePoint.some 0) ∞ dblReal hlvReal ∞ (OnePoint.some 0) ∧
      Tendsto (fun n : ℕ => (2 : ℚ_[2]) ^ n * ((1 : ℚ) : ℚ_[2])) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => |(2 : ℝ) ^ n * ((1 : ℚ) : ℝ)|) atTop atTop :=
  ⟨⟨lm_q2_dipole, lm_real_dipole, arc_never_meets_infty.2.2.2.1,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩,
   doubling_place_dichotomy 1 one_ne_zero⟩

/-- `Statement:` 2-adic doubling meets `GDiscrete` in `lmSphN` and real doubling fails it in
`lmRealN`; the `trials p hp` mass of `stepOff` is the switch on `Bool` (join `||`) and 0 on `NNReal`
(join `max`) at every `p`; and 0 of ℝ has no first step in ℝ's standard order (not `lmRealN`). The
probability conjuncts are on `Bool` and `NNReal`, not on the 2-adic or real charts; at 0 of `ℚ_[2]` in
`lmSphN` there is no first step (`q2_zero_not_firstStep`). -/
theorem two_charts_snap :
    (GDiscrete dblQ2 lmSphN ∧ ¬ GDiscrete dblReal lmRealN) ∧
    (∀ p (hp : p ≤ 1), trials p hp (@stepOff Bool boolOrZPS) = if p = 0 then 0 else 1) ∧
    (∀ p (hp : p ≤ 1), trials p hp (@stepOff NNReal nnrealMaxZPS) = 0) ∧
    ¬ HasFirstStep (0 : ℝ) := by
  refine ⟨⟨q2_GDiscrete, real_not_GDiscrete⟩, fun p hp => ?_, fun p hp => ?_,
    axb1_fails_in_ordered_field⟩
  · rw [@stepOff_of_firstStep Bool boolOrZPS bool_botHasFirstStep, dial_fire_jump]
  · rw [@stepOff_of_not_firstStep NNReal nnrealMaxZPS nnreal_not_botHasFirstStep]; simp

/-- `Statement:` no homeomorphism `Sphere ≃ₜ OnePoint ℝ`. -/
theorem no_homeo_sphere_real : IsEmpty (Sphere ≃ₜ OnePoint ℝ) := by
  refine ⟨fun e => ?_⟩
  have hpre : IsPreconnected (Set.univ : Set Sphere) := by
    have := (isPreconnected_univ (α := OnePoint ℝ)).image e.symm e.symm.continuous.continuousOn
    rwa [Set.image_univ, e.symm.surjective.range_eq] at this
  have : PreconnectedSpace Sphere := ⟨hpre⟩
  exact arc_never_meets_infty.2.2.2.1
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-- `Statement:` so the two doubling charts are never `HomeoIso`. -/
theorem no_homeoIso_dblQ2_dblReal : IsEmpty (Motion.HomeoIso dblQ2 dblReal) := by
  refine ⟨fun e => ?_⟩
  exact no_homeo_sphere_real.false
    ⟨e.toStrictIso.toEquiv, e.continuous_hom, e.continuous_inv⟩

/-- `Statement:` any `StrictIso` from 2-adic to real doubling sends 0 of `ℚ_[2]` to ∞ of `OnePoint ℝ`.
`Reading:` INVERSION, forced at the strict level. -/
theorem strictIso_zero_to_infty (φ : Motion.StrictIso dblQ2 dblReal) :
    φ.hom.toFun (OnePoint.some 0) = ∞ := by
  have h := lmSinkOf.map φ lm_dbl_sinkOf
  have ne12 : (OnePoint.some (1 : ℝ) : OnePoint ℝ) ≠ OnePoint.some 2 := fun e => by
    have := OnePoint.coe_injective e; norm_num at this
  have ne10 : (OnePoint.some (1 : ℝ) : OnePoint ℝ) ≠ OnePoint.some 0 := fun e => by
    have := OnePoint.coe_injective e; norm_num at this
  have ne20 : (OnePoint.some (2 : ℝ) : OnePoint ℝ) ≠ OnePoint.some 0 := fun e => by
    have := OnePoint.coe_injective e; norm_num at this
  by_cases hq : φ.hom.toFun ∞ = OnePoint.some 1
  · have hx : (OnePoint.some (2 : ℝ) : OnePoint ℝ) ≠ φ.hom.toFun ∞ := by
      rw [hq]; exact ne12.symm
    exact Part.mem_unique (h _ hx) (lm_real_dipole.2.1 _ ne20)
  · have hx : (OnePoint.some (1 : ℝ) : OnePoint ℝ) ≠ φ.hom.toFun ∞ := fun e => hq e.symm
    exact Part.mem_unique (h _ hx) (lm_real_dipole.2.1 _ ne10)

/-- `Statement:` CONTROL: a strict `Hom` from 2-adic to real doubling exists (constant at ∞), so a
`Hom`-level pairing carries no content. -/
theorem const_infty_hom : ∃ φ : Motion.Hom dblQ2 dblReal, ∀ x, φ.toFun x = ∞ := by
  have hfixR : lmScale (2 : ℝ) two_ne_zero ∞ = ∞ := lm_scale_infty _ _
  have hlandR : (∞ : OnePoint ℝ) ∈ dblReal.up ∞ := (lm_isLanding_iff _).2 hfixR
  have hdom : ∀ x : Sphere, ∃ y, y ∈ dblQ2.up x := by
    intro x
    by_cases hx : x = ∞
    · subst hx; exact ⟨_, (lm_isLanding_iff _).2 (lm_scale_infty _ _)⟩
    · exact ⟨_, lm_dbl_sinkOf x hx⟩
  refine ⟨⟨fun _ => ∞, fun {_ _} _ => hfixR.symm, fun x => ?_⟩, fun _ => rfl⟩
  apply Part.ext
  intro q
  obtain ⟨y, hy⟩ := hdom x
  constructor
  · intro hq
    rw [Part.mem_unique hq hlandR]
    exact (Part.mem_map_iff _).2 ⟨y, hy, rfl⟩
  · intro hq
    obtain ⟨_, _, rfl⟩ := (Part.mem_map_iff _).1 hq
    exact hlandR

/-! ### § II-3b. Where the two ends of a scaling go -/

section Ends

variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L] [ProperSpace K]
  [ProperSpace L]

/-- `Statement:` for `1 < ‖a‖`, `∞` of `OnePoint K` is the limit sink of `lmScale a` off 0 of `K`. -/
theorem scale_sinkOf_infty {a : K} (ha : a ≠ 0) (h : 1 < ‖a‖) :
    lmSinkOf (limitMotion (lmScale a ha) (lmScale a ha).continuous) ∞ (OnePoint.some 0) := by
  refine fun x hx => lm_mem_limitRetraction_iff.2 ?_
  induction x using OnePoint.rec with
  | infty =>
    simp only [Function.iterate_fixed (lm_scale_infty a ha)]
    exact tendsto_const_nhds
  | coe z =>
    have hz : z ≠ 0 := fun e => hx (by rw [e])
    simp only [lm_scale_iterate_some]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, norm_pow]
    exact (tendsto_pow_atTop_atTop_of_one_lt h).atTop_mul_const (norm_pos_iff.2 hz)

/-- `Statement:` the other chart: for `‖a‖ < 1`, 0 of `K` is the limit sink of `lmScale a` off `∞`. -/
theorem scale_sinkOf_zero {a : K} (ha : a ≠ 0) (h : ‖a‖ < 1) :
    lmSinkOf (limitMotion (lmScale a ha) (lmScale a ha).continuous) (OnePoint.some 0) ∞ := by
  refine fun x hx => lm_mem_limitRetraction_iff.2 ?_
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z =>
    exact lm_tendsto_zero_of_field ha
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const z)

/-- `Statement:` let `p` be the limit sink of `M` off `q`, `p'` the limit sink of `N` off `q'`, `p ≠ q`, a third
point in `M`, and `q` its own UP value. An injective strict map (`Motion.Hom`) sends `p` to `p'` and `q`
to `q'`. One way: it is assumed that the map exists. -/
theorem injHom_sinkOf {α β : Type*} {M : Motion α} {N : Motion β} (φ : Motion.Hom M N)
    (hi : Function.Injective φ.toFun) {p q x : α} {p' q' : β} (hpq : p ≠ q) (hxp : x ≠ p) (hxq : x ≠ q)
    (hM : lmSinkOf M p q) (hq : q ∈ M.up q) (hN : lmSinkOf N p' q') : φ.toFun p = p' ∧ φ.toFun q = q' := by
  have push : ∀ {y z}, z ∈ M.up y → φ.toFun z ∈ N.up (φ.toFun y) := fun {y z} h => by
    rw [φ.map_up y]; exact Part.mem_map _ h
  have hp : φ.toFun p = p' := by
    by_contra hne
    have key : ∀ y, y ≠ q → φ.toFun y = q' := fun y hy => by
      by_contra h
      exact hne (Part.mem_unique (push (hM y hy)) (hN _ h))
    exact hxp (hi ((key x hxq).trans (key p hpq).symm))
  refine ⟨hp, ?_⟩
  by_contra hc
  exact hpq (hi (hp.trans (Part.mem_unique (hN _ hc) (push hq))))

/-- `Statement:` let `φ` be an injective strict map from the limit motion of `lmScale a` to that of `lmScale b`,
`‖a‖ ≠ 1`, `‖b‖ ≠ 1`, on two proper fields. `φ` keeps the two ends (0 to 0, `∞` to `∞`) iff the two norms are on the
same side of 1, and exchanges them iff they are on opposite sides. `const_infty_hom` shows injectivity is needed. -/
theorem scale_injHom_ends {a : K} {b : L} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : ‖a‖ ≠ 1) (hb1 : ‖b‖ ≠ 1)
    (φ : Motion.Hom (limitMotion (lmScale a ha) (lmScale a ha).continuous)
      (limitMotion (lmScale b hb) (lmScale b hb).continuous)) (hi : Function.Injective φ.toFun) :
    ((φ.toFun (OnePoint.some 0) = OnePoint.some 0 ∧ φ.toFun ∞ = ∞) ↔ (1 < ‖a‖ ↔ 1 < ‖b‖)) ∧
    ((φ.toFun (OnePoint.some 0) = ∞ ∧ φ.toFun ∞ = OnePoint.some 0) ↔ ¬ (1 < ‖a‖ ↔ 1 < ‖b‖)) := by
  have n0 : (OnePoint.some 0 : OnePoint L) ≠ ∞ := OnePoint.coe_ne_infty 0
  have m0 : (OnePoint.some 0 : OnePoint K) ≠ ∞ := OnePoint.coe_ne_infty 0
  have x0 : (OnePoint.some 1 : OnePoint K) ≠ OnePoint.some 0 := fun e =>
    one_ne_zero (OnePoint.coe_injective e)
  have xi : (OnePoint.some 1 : OnePoint K) ≠ ∞ := OnePoint.coe_ne_infty 1
  have fa0 := (lm_isLanding_iff (hg := (lmScale a ha).continuous) (OnePoint.some 0)).2
    (by rw [lm_scale_some, mul_zero])
  have fai := (lm_isLanding_iff (hg := (lmScale a ha).continuous) ∞).2 (lm_scale_infty a ha)
  rcases lt_or_gt_of_ne ha1 with h | h <;> rcases lt_or_gt_of_ne hb1 with k | k
  · obtain ⟨h1, h2⟩ := injHom_sinkOf φ hi m0 x0 xi (scale_sinkOf_zero ha h) fai (scale_sinkOf_zero hb k)
    simp [h1, h2, not_lt.2 h.le, not_lt.2 k.le]
  · obtain ⟨h1, h2⟩ := injHom_sinkOf φ hi m0 x0 xi (scale_sinkOf_zero ha h) fai (scale_sinkOf_infty hb k)
    simp [h1, h2, not_lt.2 h.le, k]
  · obtain ⟨h1, h2⟩ := injHom_sinkOf φ hi m0.symm xi x0 (scale_sinkOf_infty ha h) fa0 (scale_sinkOf_zero hb k)
    simp [h1, h2, h, not_lt.2 k.le]
  · obtain ⟨h1, h2⟩ := injHom_sinkOf φ hi m0.symm xi x0 (scale_sinkOf_infty ha h) fa0 (scale_sinkOf_infty hb k)
    simp [h1, h2, h, k]

end Ends

/-- `Statement:` every injective strict map from 2-adic to real doubling sends 0 of `ℚ_[2]` to `∞` of `OnePoint ℝ`
and `∞` of `OnePoint ℚ_[2]` to 0 of ℝ; the case of `scale_injHom_ends` that contains `strictIso_zero_to_infty`. -/
theorem injHom_dblQ2_dblReal_exchange (φ : Motion.Hom dblQ2 dblReal) (hi : Function.Injective φ.toFun) :
    φ.toFun (OnePoint.some 0) = ∞ ∧ φ.toFun ∞ = OnePoint.some 0 := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  exact (scale_injHom_ends two_ne_zero two_ne_zero (by rw [h2]; norm_num) (by norm_num) φ hi).2.2
    (by rw [h2]; norm_num)

-- Statement: the forward map of a `StrictIso` is such a map.
example (φ : Motion.StrictIso dblQ2 dblReal) :
    φ.hom.toFun (OnePoint.some 0) = ∞ ∧ φ.hom.toFun ∞ = OnePoint.some 0 :=
  injHom_dblQ2_dblReal_exchange φ.hom φ.toEquiv.injective

/-! ### § II-3c. Any two scalings off norm 1 match by a Borel map -/

section BorelMatch

variable {K : Type} [NontriviallyNormedField K]

/-- `1 ≤ ‖u‖ < r`: a fundamental domain for `lmScale a` off 0 when `‖a‖` is `r` or `r⁻¹`, `1 < r`. -/
private abbrev ScaleAnnulus (K : Type) [NontriviallyNormedField K] (r : ℝ) : Type :=
  {u : K // 1 ≤ ‖u‖ ∧ ‖u‖ < r}

/-- `(n, u) ↦ aⁿu`, with the two remaining points of `OnePoint K` indexed by `Bool`. -/
private def scaleChart (a : K) (r : ℝ) : (ℤ × ScaleAnnulus K r) ⊕ Bool → OnePoint K
  | .inl p => OnePoint.some (a ^ p.1 * p.2.1)
  | .inr true => ∞
  | .inr false => OnePoint.some 0

private theorem scale_radius {a : K} (h0 : a ≠ 0) (h : ‖a‖ ≠ 1) :
    ∃ r : ℝ, 1 < r ∧ (‖a‖ = r ∨ ‖a‖ = r⁻¹) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨‖a‖⁻¹, (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h, .inr (inv_inv _).symm⟩
  · exact ⟨‖a‖, h, .inl rfl⟩

private theorem zpow_shell_le_of {r : ℝ} (hr : 1 < r) {a b : ℤ} {x y : ℝ} (hx : x < r) (hy : 1 ≤ y)
    (e : r ^ a * x = r ^ b * y) : b ≤ a := by
  have r0 : 0 < r := by linarith
  have hb : r ^ b ≤ r ^ b * y := le_mul_of_one_le_right (by positivity) hy
  have ha : r ^ a * x < r ^ (a + 1) := by
    rw [zpow_add_one₀ r0.ne']; exact mul_lt_mul_of_pos_left hx (by positivity)
  exact Int.lt_add_one_iff.1 ((zpow_lt_zpow_iff_right₀ hr).1 (hb.trans_lt (e ▸ ha)))

private theorem scaleChart_bijective {a : K} {r : ℝ} (hr : 1 < r) (ha : a ≠ 0)
    (h2 : ‖a‖ = r ∨ ‖a‖ = r⁻¹) : Function.Bijective (scaleChart a r) := by
  have r0 : 0 < r := by linarith
  have hne : ∀ p : ℤ × ScaleAnnulus K r, a ^ p.1 * p.2.1 ≠ 0 := fun p =>
    mul_ne_zero (zpow_ne_zero _ ha) (norm_pos_iff.1 (by linarith [p.2.2.1]))
  constructor
  · rintro (⟨n, u⟩ | _ | _) (⟨m, v⟩ | _ | _) h <;> try first
      | rfl
      | exact absurd h (OnePoint.coe_ne_infty _)
      | exact absurd h (OnePoint.infty_ne_coe _)
      | exact absurd (OnePoint.coe_injective h) (hne _)
      | exact absurd (OnePoint.coe_injective h).symm (hne _)
    have h' : a ^ n * u.1 = a ^ m * v.1 := OnePoint.coe_injective h
    have hn := congrArg norm h'
    simp only [norm_mul, norm_zpow] at hn
    obtain rfl : n = m := by
      rcases h2 with e | e <;> rw [e] at hn
      · exact le_antisymm (zpow_shell_le_of hr v.2.2 u.2.1 hn.symm) (zpow_shell_le_of hr u.2.2 v.2.1 hn)
      · rw [inv_zpow', inv_zpow'] at hn
        have := zpow_shell_le_of hr v.2.2 u.2.1 hn.symm
        have := zpow_shell_le_of hr u.2.2 v.2.1 hn
        omega
    rw [Subtype.ext (mul_left_cancel₀ (zpow_ne_zero _ ha) h')]
  · intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨.inr true, rfl⟩
    | coe x =>
      by_cases hx : x = 0
      · exact ⟨.inr false, by rw [hx]; rfl⟩
      obtain ⟨n, h1, h3⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hx) hr
      obtain ⟨m, hm⟩ : ∃ m : ℤ, ‖a ^ m‖ = r ^ n := by
        rcases h2 with e | e
        · exact ⟨n, by rw [norm_zpow, e]⟩
        · exact ⟨-n, by rw [norm_zpow, e, inv_zpow', neg_neg]⟩
      have hp : (0 : ℝ) < r ^ n := by positivity
      refine ⟨.inl (m, ⟨x / a ^ m, ?_, ?_⟩),
        congrArg OnePoint.some (mul_div_cancel₀ x (zpow_ne_zero m ha))⟩
      · rwa [norm_div, hm, le_div_iff₀ hp, one_mul]
      · rwa [norm_div, hm, div_lt_iff₀ hp, mul_comm, ← zpow_add_one₀ r0.ne']

private theorem lmScale_scaleChart {a : K} (r : ℝ) (ha : a ≠ 0) (s : (ℤ × ScaleAnnulus K r) ⊕ Bool) :
    lmScale a ha (scaleChart a r s) = scaleChart a r (s.map (fun p => (p.1 + 1, p.2)) id) := by
  rcases s with p | _ | _
  · show lmScale a ha (OnePoint.some _) = OnePoint.some _
    rw [lm_scale_some, zpow_add_one₀ ha]; ring_nf
  · exact (lm_scale_some _ ha 0).trans (by rw [mul_zero]; rfl)
  · exact lm_scale_infty _ ha

/-- The chart is a Borel isomorphism, by Lusin–Souslin (`Measurable.measurableEmbedding`). -/
private theorem scaleChart_measurableEmbedding [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (OnePoint K)] [BorelSpace (OnePoint K)]
    {a : K} {r : ℝ} (hr : 1 < r) (ha : a ≠ 0) (h2 : ‖a‖ = r ∨ ‖a‖ = r⁻¹) :
    StandardBorelSpace (ScaleAnnulus K r) ∧ ¬ Countable (ScaleAnnulus K r) ∧
      MeasurableEmbedding (scaleChart a r) := by
  have : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  have hs : MeasurableSet {u : K | 1 ≤ ‖u‖ ∧ ‖u‖ < r} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have : StandardBorelSpace (ScaleAnnulus K r) := hs.standardBorel
  have hb := scaleChart_bijective hr ha h2
  have hm : Measurable fun p : ℤ × ScaleAnnulus K r => a ^ p.1 * p.2.1 :=
    measurable_from_prod_countable_right fun n =>
      show Measurable fun u : ScaleAnnulus K r => a ^ n * u.1 from measurable_subtype_coe.const_mul _
  have he : MeasurableEmbedding fun p => scaleChart a r (.inl p) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.comp (hm.measurableEmbedding fun p q h =>
      Sum.inl_injective (hb.1 (congrArg OnePoint.some h)))
  refine ⟨this, fun _ => ?_, hb.1, measurable_fun_sum he.measurable (measurable_of_countable _),
    fun s hs => ?_⟩
  · have := hb.2.countable
    exact absurd (Cardinal.mk_le_aleph0_iff.2 (OnePoint.coe_injective (X := K)).countable)
      (not_le.2 (Cardinal.aleph0_lt_continuum.trans_le
        (continuum_le_cardinal_of_nontriviallyNormedField K)))
  · have e : scaleChart a r '' s = (fun p => scaleChart a r (.inl p)) '' (Sum.inl ⁻¹' s) ∪
        (fun b => scaleChart a r (.inr b)) '' (Sum.inr ⁻¹' s) := by
      ext x; simp only [Set.mem_image, Set.mem_union, Set.mem_preimage, Sum.exists]
    rw [e]
    exact (he.measurableSet_image.2 (measurable_inl hs)).union (Set.toFinite _).measurableSet

/-- One of the two fixed points is the limit sink of `lmScale a`, off the other. -/
private theorem scaleChart_sinkOf [ProperSpace K] {a : K} {r : ℝ} (hr : 1 < r) (ha : a ≠ 0)
    (h2 : ‖a‖ = r ∨ ‖a‖ = r⁻¹) :
    ∃ b, lmSinkOf (limitMotion (lmScale a ha) (lmScale a ha).continuous)
      (scaleChart a r (.inr b)) (scaleChart a r (.inr !b)) := by
  rcases h2 with h | h
  · exact ⟨true, scale_sinkOf_infty ha (h ▸ hr)⟩
  · exact ⟨false, scale_sinkOf_zero ha (h ▸ inv_lt_one_of_one_lt₀ hr)⟩

end BorelMatch

private theorem upStrict_of_sinks {α β : Type} {M : Motion α} {N : Motion β} {p q : α} {p' q' : β}
    (f : α → β) (hM : lmSinkOf M p q) (hMq : q ∈ M.up q) (hN : lmSinkOf N p' q') (hNq : q' ∈ N.up q')
    (hp : f p = p') (hq : f q = q') (hf : Function.Injective f) : Motion.UpStrict M N f := by
  intro x
  by_cases hx : x = q
  · subst hx
    rw [hq, Part.eq_some_iff.2 hNq, Part.eq_some_iff.2 hMq, Part.map_some, hq]
  · rw [Part.eq_some_iff.2 (hN (f x) fun h => hx (hf (h.trans hq.symm))),
      Part.eq_some_iff.2 (hM x hx), Part.map_some, hp]

/-- `Statement:` let `K` and `L` be proper (closed balls compact) nontrivially normed fields in universe 0, and `a` of
`K`, `b'` of `L` nonzero with norm different from 1. The limit motions of `lmScale a` on `OnePoint K` and of
`lmScale b'` on `OnePoint L` have a `StrictIso` with both maps Borel measurable: `aⁿu ↦ b'ⁿh₀(u)`, `h₀` a Borel
isomorphism of the annuli `1 ≤ ‖u‖ < r`, where `r` is, in each field, the larger of the multiplier's norm and its
inverse. The annulus is the wandering set: its images under the powers of the multiplier are disjoint and cover all
but two points. Which end goes where is `scale_injHom_ends`. Credit: Bezuglyi and Medynets,
arXiv:math/0410504v1, proof of Corollary 2.10 (p. 10), state that any two aperiodic smooth Borel automorphisms
are conjugate, smooth meaning that some Borel set meets every orbit exactly once, as the annulus does here off 0 and
`∞`, the two fixed points. Jenkins and Spallone, arXiv:1011.2451v1, Proposition 7.1 (p. 26), use this construction for
contracting dilations of two p-adic fields, with `h₀` a homeomorphism. The Borel conjugacy of the two maps, without the limit operator, also follows from
Boyle, Buzzi and Gómez, arXiv:1405.7155v1, Remark 2.1 (p. 3): two Borel systems, each containing an uncountable
wandering Borel set, are Borel isomorphic iff they are so modulo wandering sets. -/
theorem exists_borel_strictIso_scale {K L : Type} [NontriviallyNormedField K]
    [NontriviallyNormedField L] [ProperSpace K] [ProperSpace L] {a : K} {b' : L} (kK : a ≠ 0) (kL : b' ≠ 0)
    (hK1 : ‖a‖ ≠ 1) (hL1 : ‖b'‖ ≠ 1) :
    ∃ φ : Motion.StrictIso (limitMotion (lmScale a kK) (lmScale a kK).continuous)
        (limitMotion (lmScale b' kL) (lmScale b' kL).continuous),
      @Measurable _ _ (borel _) (borel _) φ.hom.toFun ∧
      @Measurable _ _ (borel _) (borel _) φ.inv.toFun := by
  obtain ⟨r, hr, hK⟩ := scale_radius kK hK1
  obtain ⟨t, ht, hL⟩ := scale_radius kL hL1
  borelize K L (OnePoint K) (OnePoint L)
  obtain ⟨_, uK, mK⟩ := scaleChart_measurableEmbedding hr kK hK
  obtain ⟨_, uL, mL⟩ := scaleChart_measurableEmbedding ht kL hL
  obtain ⟨b, sK⟩ := scaleChart_sinkOf hr kK hK
  obtain ⟨c, sL⟩ := scaleChart_sinkOf ht kL hL
  let cK := Equiv.ofBijective _ (scaleChart_bijective hr kK hK)
  let cL := Equiv.ofBijective _ (scaleChart_bijective ht kL hL)
  let e : (ℤ × ScaleAnnulus K r) ⊕ Bool ≃ᵐ (ℤ × ScaleAnnulus L t) ⊕ Bool :=
    ((MeasurableEquiv.refl ℤ).prodCongr (PolishSpace.measurableEquivOfNotCountable uK uL)).sumCongr
      ⟨Equiv.swap b c, measurable_of_countable _, measurable_of_countable _⟩
  let φ : OnePoint K ≃ OnePoint L := cK.symm.trans (e.toEquiv.trans cL)
  have hφ : ∀ s, φ (scaleChart a r s) = scaleChart b' t (e s) := fun s =>
    congrArg (fun x => cL (e x)) (cK.symm_apply_apply s)
  have step : ∀ z, φ (lmScale a kK z) = lmScale b' kL (φ z) := fun z => by
    obtain ⟨s, rfl⟩ := (scaleChart_bijective hr kK hK).2 z
    rw [lmScale_scaleChart, hφ, hφ, lmScale_scaleChart]
    rcases s with _ | _ <;> rfl
  have hp : φ (scaleChart a r (.inr b)) = scaleChart b' t (.inr c) :=
    (hφ _).trans (congrArg (fun d => scaleChart b' t (.inr d)) (Equiv.swap_apply_left b c))
  have hq : φ (scaleChart a r (.inr !b)) = scaleChart b' t (.inr !c) :=
    (hφ _).trans (congrArg (fun d => scaleChart b' t (.inr d))
      ((by decide : ∀ b c : Bool, Equiv.swap b c (!b) = !c) b c))
  have fK := (lm_isLanding_iff (hg := (lmScale a kK).continuous) _).2 (lmScale_scaleChart r kK (.inr !b))
  have fL := (lm_isLanding_iff (hg := (lmScale b' kL).continuous) _).2 (lmScale_scaleChart t kL (.inr !c))
  refine ⟨⟨⟨φ, ?_, upStrict_of_sinks _ sK fK sL fL hp hq φ.injective⟩,
    ⟨φ.symm, ?_, upStrict_of_sinks _ sL fL sK fK (φ.symm_apply_eq.2 hp.symm)
      (φ.symm_apply_eq.2 hq.symm) φ.symm.injective⟩,
    φ.symm_apply_apply, φ.apply_symm_apply⟩, ?_, ?_⟩
  · rintro a b (rfl : b = _); exact step a
  · rintro a b (rfl : b = _)
    exact φ.symm_apply_eq.2 ((congrArg _ (φ.apply_symm_apply a)).symm.trans (step _).symm)
  · exact fun s hs => by
      have := mK.measurableSet_image.2 (e.measurable (mL.measurable hs))
      rwa [show scaleChart _ _ '' _ = _ from cK.image_eq_preimage_symm _] at this
  · exact fun s hs => by
      have := mL.measurableSet_image.2 (e.symm.measurable (mK.measurable hs))
      rwa [show scaleChart _ _ '' _ = _ from cL.image_eq_preimage_symm _] at this

-- Statement: tripling on `OnePoint ℚ_[3]` and doubling on `OnePoint ℝ`, a pair `exists_borel_strictIso_dbl` does not
-- reach.
example : ∃ φ : Motion.StrictIso
    (limitMotion (lmScale (3 : ℚ_[3]) three_ne_zero) (lmScale (3 : ℚ_[3]) three_ne_zero).continuous) dblReal,
    @Measurable _ _ (borel _) (borel _) φ.hom.toFun ∧ @Measurable _ _ (borel _) (borel _) φ.inv.toFun :=
  exists_borel_strictIso_scale three_ne_zero two_ne_zero
    (by have h : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by simpa using Padic.norm_p (p := 3)
        rw [h]; norm_num) (by norm_num)

/-- `Statement:` doubling on `OnePoint K` and on `OnePoint L`, as limit motions, have a `StrictIso` with both maps
Borel measurable, for proper nontrivially normed fields `K` and `L` in universe 0, in each of which 2 has norm 2 or
1/2: the case `a = 2`, `b' = 2` of `exists_borel_strictIso_scale`, where the credit is. For `K = L` the identity
already is one. -/
theorem exists_borel_strictIso_dbl {K L : Type} [NontriviallyNormedField K]
    [NontriviallyNormedField L] [ProperSpace K] [ProperSpace L] (hK : ‖(2 : K)‖ = 2 ∨ ‖(2 : K)‖ = 2⁻¹)
    (hL : ‖(2 : L)‖ = 2 ∨ ‖(2 : L)‖ = 2⁻¹) (kK : (2 : K) ≠ 0) (kL : (2 : L) ≠ 0) :
    ∃ φ : Motion.StrictIso (limitMotion (lmScale 2 kK) (lmScale 2 kK).continuous)
        (limitMotion (lmScale 2 kL) (lmScale 2 kL).continuous),
      @Measurable _ _ (borel _) (borel _) φ.hom.toFun ∧
      @Measurable _ _ (borel _) (borel _) φ.inv.toFun := by
  have h1 : ∀ {F : Type} [NontriviallyNormedField F], ‖(2 : F)‖ = 2 ∨ ‖(2 : F)‖ = 2⁻¹ → ‖(2 : F)‖ ≠ 1 :=
    fun h => by rcases h with h | h <;> rw [h] <;> norm_num
  exact exists_borel_strictIso_scale kK kL (h1 hK) (h1 hL)

/-- `Statement:` some `StrictIso` from 2-adic to real doubling has both maps Borel measurable (Borel
σ-algebras of `OnePoint ℚ_[2]` and `OnePoint ℝ`), the case `K = ℚ_[2]`, `L = ℝ` of
`exists_borel_strictIso_dbl`, and none is a `HomeoIso` (`no_homeoIso_dblQ2_dblReal`). Every one of them sends
0 of `ℚ_[2]` to ∞ of `OnePoint ℝ` (`strictIso_zero_to_infty`). -/
theorem dblQ2_dblReal_borel_not_homeo :
    (∃ φ : Motion.StrictIso dblQ2 dblReal, @Measurable _ _ (borel _) (borel _) φ.hom.toFun ∧
      @Measurable _ _ (borel _) (borel _) φ.inv.toFun) ∧
    IsEmpty (Motion.HomeoIso dblQ2 dblReal) :=
  ⟨exists_borel_strictIso_dbl (.inr (by simpa using Padic.norm_p (p := 2))) (.inl (by norm_num))
    two_ne_zero two_ne_zero, no_homeoIso_dblQ2_dblReal⟩

/-! ### § II-4. Given (a), minimal and maximal at one point -/

/-- `Statement:` 0 of `ℚ_[2]` meets `GMinMax` under doubling, off ∞. -/
theorem q2_GMinMax : GMinMax dblQ2 (OnePoint.some 0) ∞ := ⟨lm_dbl_step_level.1, lm_dbl_sinkOf⟩

/-- `Statement:` ∞ of `Sphere` meets it under halving, off 0 of `ℚ_[2]`. -/
theorem q2_hlv_GMinMax : GMinMax hlvQ2 ∞ (OnePoint.some 0) :=
  ⟨⟨(lm_scale_infty _ _).symm, fun _ hb => hb.trans (lm_scale_infty _ _)⟩, lm_q2_dipole.2.2.1⟩

/-- `Statement:` real chart: ∞ of `OnePoint ℝ` meets it under doubling, off 0 of ℝ. -/
theorem real_GMinMax_infty : GMinMax dblReal ∞ (OnePoint.some 0) :=
  ⟨⟨(lm_scale_infty _ _).symm, fun _ hb => hb.trans (lm_scale_infty _ _)⟩, lm_real_dipole.2.1⟩

/-- `Statement:` and 0 of ℝ does not, under doubling, off ∞. -/
theorem real_not_GMinMax_zero : ¬ GMinMax dblReal (OnePoint.some 0) ∞ :=
  fun h => lm_real_dbl_zero_not_sink h.2

/-- `Statement:` 0 of ℝ meets it under halving, off ∞. -/
theorem real_hlv_GMinMax_zero : GMinMax hlvReal (OnePoint.some 0) ∞ := by
  refine ⟨⟨?_, fun _ hb => hb.trans ?_⟩, lm_real_dipole.2.2.1⟩
  · show OnePoint.some (0 : ℝ) = lmScale (2⁻¹ : ℝ) _ (OnePoint.some 0)
    rw [lm_scale_some, mul_zero]
  · rw [lm_scale_some, mul_zero]

-- Statement: `MachinePhase` chart: `c₀`, ⊥ of `MachinePhase`, does not step only to itself.
example : ¬ machineJoinMotion.SelfOnlyAt c₀ := fun h =>
  absurd ((machineJoinMotion_selfOnlyAt_iff c₀).1 h) (by decide)

/-- `Statement:` ordinal chart (universe 0): no ordinal steps only to itself under `Order.succ`. -/
theorem ordinal_no_selfOnly (y : Ordinal.{0}) : ¬ ordinalSuccMotion.SelfOnlyAt y :=
  fun h => (Order.lt_succ y).ne (show y = Order.succ y from h.1)

-- Statement: CONTROL (`Unit`): the identity limit motion on `Unit` meets `GMinMax` vacuously.
example : GMinMax (limitMotion (id : Unit → Unit) continuous_id) () () :=
  ⟨⟨rfl, fun _ _ => rfl⟩, fun _ hx => absurd rfl hx⟩

/-- `Statement:` CONTROL (constant map): the constant map at 0 of `ℚ_[2]` meets `GMinMax` there,
off every `q`. -/
theorem const_GMinMax (q : Sphere) :
    GMinMax (limitMotion (fun _ : Sphere => OnePoint.some 0) continuous_const) (OnePoint.some 0) q := by
  refine ⟨⟨rfl, fun _ hb => hb⟩, fun x _ => ?_⟩
  show OnePoint.some 0 ∈ limitRetraction _ x
  rw [lm_mem_limitRetraction_iff]
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  show OnePoint.some 0 = (fun _ : Sphere => OnePoint.some (0 : ℚ_[2]))^[1 + k] x
  rw [add_comm, Function.iterate_succ_apply']

/-- `Statement:` and no limit motion is its dipole partner (OVER reversed). -/
theorem const_no_limit_partner : ¬ ∃ (h : Sphere → Sphere) (hh : Continuous h), ∀ a b,
    (limitMotion h hh).step a b ↔
      (limitMotion (fun _ : Sphere => OnePoint.some 0) continuous_const).step b a := by
  rintro ⟨h, hh, hiff⟩
  have e1 : OnePoint.some 0 = h (OnePoint.some 0) := (hiff (OnePoint.some 0) (OnePoint.some 0)).2 rfl
  have e2 : ∞ = h (OnePoint.some 0) := (hiff (OnePoint.some 0) ∞).2 rfl
  exact OnePoint.coe_ne_infty 0 (e1.trans e2.symm)

-- Statement: CONTROL (`Unit`): no dipole on `Unit`.
example (M N : Motion Unit) : ¬ lmDipole M N () () := fun h => h.1 rfl

/-! ### § II-5. Given (c), the climb, never a loop -/

/-- `Statement:` 2-adic doubling neither climbs nor loops. -/
theorem q2_not_climb : ¬ dblQ2.Climb ∧ ¬ dblQ2.Loop := lm_not_climb_not_loop _
/-- `Statement:` nor does real doubling. -/
theorem real_not_climb : ¬ dblReal.Climb ∧ ¬ dblReal.Loop := lm_not_climb_not_loop _
/-- `Statement:` `machineJoinMotion` has no corner. -/
theorem machine_not_corner : ¬ machineJoinMotion.Corner := idUp_not_corner _
/-- `Statement:` ordinal chart: `ordinalSuccMotion` climbs and never loops. -/
theorem ordinal_GClimbNotLoop : GClimbNotLoop ordinalSuccMotion.{0} :=
  ⟨ordinalSuccMotion_climb, ordinalSuccMotion_not_loop⟩
/-- `Statement:` every `UpAndOver` climbs and never loops. -/
theorem upAndOver_GClimbNotLoop {α : Type*} [PartialOrder α] (U : UpAndOver α) :
    GClimbNotLoop U.toMotion := ⟨U.toMotion_climb, U.toMotion_not_loop⟩

-- Statement: CONTROL (`Fin 3`, always-true OVER): this motion loops, so fails `GClimbNotLoop`.
example : ¬ GClimbNotLoop (Motion.ofTotal (fun x : Fin 3 => if x = 1 then 2 else x) (by decide)
    (fun _ _ => True)) :=
  fun h => h.2 ⟨2, 1, Part.mem_some_iff.2 (by decide), trivial, by decide, Part.mem_some_iff.2 (by decide)⟩

/-! ### § II-6. Given (c), the return to a fixed destination (ruling 75) -/

/-- `Statement:` the snap arc on `Sphere` starts at 0 of `ℚ_[2]`. -/
theorem arcS_zero : arcS 0 = OnePoint.some 0 := by
  show OnePoint.some ((cnfToZp2 (towerNONote 0) : ℤ_[2]) : ℚ_[2]) = _
  rw [snap_arc_z2_loop.1]; simp

/-- `Statement:` its stage `n + 1` is `2 ^ (n + 1)`. -/
theorem arcS_succ (n : ℕ) : arcS (n + 1) = OnePoint.some ((2 : ℚ_[2]) ^ (n + 1)) := by
  have hstage : cnfToZp2 (towerNONote (n + 1)) = (2 : ℤ_[2]) ^ (n + 1) := by
    rw [towerNONote_succ_eq, cnfToZp2_omegaPowNote, towerImageStep, cnfToZp2_tower_valuation]
  have hc : (((2 : ℤ_[2]) ^ (n + 1) : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ (n + 1) := by
    rw [PadicInt.coe_pow]; norm_cast
  show OnePoint.some ((cnfToZp2 (towerNONote (n + 1)) : ℤ_[2]) : ℚ_[2]) = _
  rw [hstage, hc]

/-- `Statement:` the arc's tail is a run of 2-adic doubling whose stage closure contains the arc's
start, 0 of `ℚ_[2]`. `Reading:` FIXED DESTINATION, never a finite step count (ruling 75). -/
theorem q2_arc_returnToStart : GReturnToStart dblQ2 arcS := by
  have hrun : (fun n => arcS (n + 1)) =
      fun n => (lmScale (2 : ℚ_[2]) two_ne_zero)^[n] (OnePoint.some 2) := by
    funext n; rw [arcS_succ, lm_scale_iterate_some, pow_succ]
  have hnf : ∀ n, lmScale (2 : ℚ_[2]) two_ne_zero ((lmScale (2 : ℚ_[2]) two_ne_zero)^[n]
      (OnePoint.some 2)) ≠ (lmScale (2 : ℚ_[2]) two_ne_zero)^[n] (OnePoint.some 2) := by
    intro n h
    rw [lm_scale_iterate_some, lm_scale_some] at h
    have h' := OnePoint.coe_injective h
    have hz : (2 : ℚ_[2]) ^ n * 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero
    exact hz (by linear_combination h')
  have hrc := lm_orbit_runClosure (lmScale (2 : ℚ_[2]) two_ne_zero).continuous (OnePoint.some 2) hnf
  rw [← hrun] at hrc
  refine ⟨_, hrc, ?_⟩
  rw [arcS_zero]
  exact lm_dbl_sinkOf _ (OnePoint.coe_ne_infty 2)

/-- `Statement:` real doubling chart: no sequence starting at 0 of ℝ meets `GReturnToStart`. -/
theorem real_dbl_no_return_zero (s : ℕ → OnePoint ℝ) (h0 : s 0 = OnePoint.some 0) :
    ¬ GReturnToStart dblReal s := by
  rintro ⟨c, ⟨-, hc⟩, hmem⟩
  have h1 := hc (s 1) ⟨0, rfl⟩
  rw [h0] at hmem
  have hne0 : s 1 ≠ OnePoint.some 0 := fun e => h1.1 (by
    rw [e]; exact (lm_isLanding_iff _).2 (by rw [lm_scale_some, mul_zero]))
  have hinf : (∞ : OnePoint ℝ) ∈ dblReal.up (s 1) := lm_real_dipole.2.1 _ hne0
  rw [h1.2] at hinf
  exact OnePoint.coe_ne_infty 0 (Part.mem_unique hmem hinf)

/-- `Statement:` real halving chart: a sequence from 0 of ℝ meets `GReturnToStart` (`0, 1, 1/2,
1/4, …`, the tail closing at 0 of ℝ). So `GReturnToStart` alone does not separate a return the
long way round from a plain contraction. -/
theorem real_hlv_returnToStart :
    ∃ s : ℕ → OnePoint ℝ, s 0 = OnePoint.some 0 ∧ GReturnToStart hlvReal s := by
  let g := lmScale (2⁻¹ : ℝ) (inv_ne_zero two_ne_zero)
  have hnf : ∀ n, g (g^[n] (OnePoint.some 1)) ≠ g^[n] (OnePoint.some 1) := by
    intro n h
    rw [lm_scale_iterate_some, lm_scale_some] at h
    have h' := OnePoint.coe_injective h
    have hz : (2⁻¹ : ℝ) ^ n * 1 ≠ 0 := by positivity
    exact hz (by linear_combination (-2) * h')
  have hrc := lm_orbit_runClosure g.continuous (OnePoint.some 1) hnf
  refine ⟨fun n => Nat.casesOn n (OnePoint.some 0) (fun m => g^[m] (OnePoint.some 1)), rfl,
    _, hrc, ?_⟩
  exact lm_real_dipole.2.2.1 _ (OnePoint.coe_ne_infty 1)

/-- `Statement:` ordinal chart (universe 0): the tower from 0 of `Ordinal` does not meet
`GReturnToStart`: no `RunClosure` of its tail contains 0 of `Ordinal`. The proof: that closure is
ε₀ (`ordinalTowerMotion_stageClosure`), and ε₀ ≠ 0 of `Ordinal` (`epsilon0_ne_zero`). -/
theorem ordinal_tower_no_return :
    ¬ GReturnToStart ordinalTowerMotion.{0}
      (fun n => (fun a : Ordinal.{0} => Ordinal.omega0 ^ a)^[n] 0) := by
  rintro ⟨c, ⟨-, hc⟩, hmem⟩
  have h1 := hc ((fun a : Ordinal.{0} => Ordinal.omega0 ^ a)^[1] 0) ⟨0, rfl⟩
  have h2 := (ordinalTowerMotion_stageClosure.{0}
    ((fun a : Ordinal.{0} => Ordinal.omega0 ^ a)^[1] 0) ⟨1, rfl⟩).2
  have hc' : c = Part.some (Ordinal.epsilon 0) := h1.2.symm.trans h2
  rw [hc'] at hmem
  exact epsilon0_ne_zero (Part.mem_some_iff.1 hmem).symm

/-! ### § II-7. Given (c), breaking away -/

/-- `Statement:` `MachinePhase` chart: a run of `machineJoinMotion` leaves `c₀`, ⊥ of `MachinePhase`. -/
theorem machine_leavesByRun : GLeavesByRun machineJoinMotion c₀ :=
  ⟨fun n => match n with | 0 => c₀ | _ + 1 => c₁, fun n => ⟨c₁, by cases n <;> rfl⟩, rfl,
    by decide⟩

/-- `Statement:` ordinal chart: a run of `ordinalSuccMotion` leaves 0 of `Ordinal`. -/
theorem ordinal_leavesByRun : GLeavesByRun ordinalSuccMotion.{0} 0 := by
  refine ⟨fun n => (n : Ordinal.{0}), fun n => ?_, by simp, by simp⟩
  show ((n + 1 : ℕ) : Ordinal.{0}) = Order.succ (n : Ordinal.{0})
  rw [Order.succ_eq_add_one]; push_cast; rfl

/-- `Statement:` slot chart: a run of `slotMotion` leaves `false`. -/
theorem slot_leavesByRun : GLeavesByRun slotMotion false :=
  ⟨slotRun (fun _ => true), slotRun_isRun _, (slotRun_crosses_iff _).1, by decide⟩

/-! ### § II-8. Given (a), coincidence face as a map (ruling 74) -/

/-- `Statement:` on ℤ_[2], ℤ_[2]'s 0 included, doubling raises `q2Val` by one. -/
theorem q2Val_double (x : ℤ_[2]) : q2Val (2 * x) = q2Val x + 1 := by
  by_cases hx : x = 0
  · subst hx; rw [mul_zero, q2Val_bot, top_add]
  · exact q2Val_scale x hx

/-- `Statement:` `q2Val` as a strict map from doubling on ℤ_[2] to `+1` on `ℕ∞`. -/
noncomputable def q2ValHom :
    Motion.Hom (Motion.ofFun (fun x : ℤ_[2] => 2 * x)) (Motion.ofFun (fun n : ℕ∞ => n + 1)) where
  toFun := q2Val
  map_step := fun {a b} h => by
    show q2Val b = q2Val a + 1
    rw [show b = 2 * a from h]; exact q2Val_double a
  map_up := fun x => by simp [Motion.ofFun, Motion.ofTotal]

/-- `Statement:` ℤ_[2]'s 0 meets `GCoincidence`: some strict map of motions sends it, least in norm,
to ⊤ of `ℕ∞`, and sends no other point there. The proof's witness is `q2ValHom`. `Reading:` COINCIDENCE. -/
theorem z2_GCoincidence :
    GCoincidence (Motion.ofFun (fun x : ℤ_[2] => 2 * x)) (Motion.ofFun (fun n : ℕ∞ => n + 1))
      (Preorder.lift (fun x : ℤ_[2] => ‖x‖)) inferInstance 0 := by
  refine ⟨q2ValHom, (z2_double_selfOnlyAt_iff 0).2 rfl, fun x => ?_, ?_, fun z => ?_,
    fun x hx h => hx ?_⟩
  · show ‖(0 : ℤ_[2])‖ ≤ ‖x‖; simp
  · show (Motion.ofFun (fun n : ℕ∞ => n + 1)).SelfOnlyAt (q2Val 0)
    rw [Motion.selfOnlyAt_ofFun_iff, q2Val_bot]; exact top_add 1
  · show z ≤ q2Val 0; rw [q2Val_bot]; exact le_top
  · exact q2Val_unique x (h.trans q2Val_bot)

/-- `Statement:` on a commutative ring, `f (2x) = f x + 1` iterates to `f (2 ^ k * y) = f y + k`. -/
theorem doubling_counter_pow {R : Type*} [CommRing R] (f : R → ℕ∞)
    (hf : ∀ x, f (2 * x) = f x + 1) (k : ℕ) (y : R) : f ((2 : R) ^ k * y) = f y + k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm ((2 : R) ^ k) 2, mul_assoc, hf, ih]; push_cast; ring

/-- `Statement:` on a commutative ring, `f (2x) = f x + 1` forces `f 0 = ⊤`, ⊤ of `ℕ∞`. -/
theorem doubling_counter_zero {R : Type*} [CommRing R] (f : R → ℕ∞)
    (hf : ∀ x, f (2 * x) = f x + 1) : f 0 = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have h1 := hf 0
  rw [mul_zero, ← hn] at h1
  have h2 : ((n : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by rw [h1]; push_cast; rfl
  exact absurd (Nat.cast_injective h2) (by omega)

/-- `Statement:` on a commutative ring `R`, some `f : R → ℕ∞` has `f (2x) = f x + 1` and finite
values off R's 0 iff (a) 2 is a non-zero-divisor (`2x = 0` forces `x = 0`) and (b) R is 2-adically
separated (no nonzero `x` is divisible by every `2 ^ k`: ⋂ₖ 2ᵏR = 0, Mathlib's
`IsHausdorff (Ideal.span {2}) R`, `doubling_counter_iff_isHausdorff`). The backward witness is the
2-adic order (`emultiplicity 2`). Krull's intersection theorem (`IsHausdorff.of_isDomain`) gives (b)
on a Noetherian domain whose ideal `(2)` is proper. -/
theorem doubling_counter_iff {R : Type*} [CommRing R] :
    (∃ f : R → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤) ↔
      (∀ x : R, 2 * x = 0 → x = 0) ∧ ∀ x : R, x ≠ 0 → ∃ k : ℕ, ¬ (2 : R) ^ k ∣ x := by
  constructor
  · rintro ⟨f, hf, hfin⟩
    have h0 := doubling_counter_zero f hf
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_contra hne
      have h1 := hf x
      rw [hx, h0] at h1
      refine hfin x hne ?_
      by_contra ht
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
      rw [← hn] at h1
      exact absurd h1.symm (by exact_mod_cast (ENat.natCast_ne_top (n + 1)))
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin x hx)
      refine ⟨n + 1, fun ⟨y, hy⟩ => ?_⟩
      have h1 := doubling_counter_pow f hf (n + 1) y
      rw [← hy, ← hn] at h1
      have hle : (((n + 1 : ℕ)) : ℕ∞) ≤ n := by rw [h1]; exact le_add_self
      exact absurd (Nat.cast_le.1 hle) (by omega)
  · rintro ⟨hreg, hint⟩
    have hcan : ∀ (k : ℕ) (x : R), (2 : R) ^ (k + 1) ∣ 2 * x ↔ (2 : R) ^ k ∣ x := by
      intro k x
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y, sub_eq_zero.1 (hreg _ ?_)⟩
        rw [mul_sub, hy, pow_succ]; ring
      · rintro ⟨y, rfl⟩; exact ⟨y, by rw [pow_succ]; ring⟩
    refine ⟨emultiplicity (2 : R), fun x => _root_.le_antisymm ?_ ?_, fun x hx htop => ?_⟩
    · rw [← ENat.forall_natCast_le_iff_le]
      intro a ha
      rcases a with _ | a
      · simp
      · have h1 := le_emultiplicity_of_pow_dvd ((hcan a x).1 (pow_dvd_of_le_emultiplicity ha))
        push_cast; exact add_le_add h1 le_rfl
    · rw [← ENat.forall_natCast_le_iff_le]
      intro a ha
      rcases a with _ | a
      · simp
      · have ha' : (a : ℕ∞) ≤ emultiplicity 2 x := by
          push_cast at ha; exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 ha
        exact le_emultiplicity_of_pow_dvd ((hcan a x).2 (pow_dvd_of_le_emultiplicity ha'))
    · obtain ⟨k, hk⟩ := hint x hx
      exact hk (pow_dvd_of_le_emultiplicity (htop ▸ le_top))

/-- `Statement:` `doubling_counter_iff` with (b) as Mathlib's `IsHausdorff (Ideal.span {2}) R`. -/
theorem doubling_counter_iff_isHausdorff {R : Type*} [CommRing R] :
    (∃ f : R → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤) ↔
      (∀ x : R, 2 * x = 0 → x = 0) ∧ IsHausdorff (Ideal.span {(2 : R)}) R := by
  have hmem : ∀ (n : ℕ) (x : R),
      x ≡ 0 [SMOD (Ideal.span {(2 : R)} ^ n • ⊤ : Submodule R R)] ↔ (2 : R) ^ n ∣ x := by
    intro n x
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  have hsep : (∀ x : R, x ≠ 0 → ∃ k : ℕ, ¬ (2 : R) ^ k ∣ x) ↔
      IsHausdorff (Ideal.span {(2 : R)}) R := by
    rw [isHausdorff_iff]
    simp only [hmem]
    constructor
    · intro h x hx
      by_contra hne
      obtain ⟨k, hk⟩ := h x hne
      exact hk (hx k)
    · intro h x hx
      by_contra hne
      exact hx (h x (fun k => not_not.1 (fun hk => hne ⟨k, hk⟩)))
  rw [doubling_counter_iff, hsep]

/-- `Statement:` one way: on a nontrivial commutative ring, a doubling counter forces `2 ≠ 0` and
2 not a unit. The converse fails (CONTROLS below, `ZMod 4` and `ℤ × ℚ`). -/
theorem doubling_counter_two_ne_zero_not_isUnit {R : Type*} [CommRing R] [Nontrivial R]
    (f : R → ℕ∞) (hf : ∀ x, f (2 * x) = f x + 1) (hfin : ∀ x, x ≠ 0 → f x ≠ ⊤) :
    (2 : R) ≠ 0 ∧ ¬ IsUnit (2 : R) := by
  obtain ⟨hreg, hint⟩ := doubling_counter_iff.1 ⟨f, hf, hfin⟩
  refine ⟨fun h2 => one_ne_zero (hreg 1 (by rw [mul_one, h2])), fun hu => ?_⟩
  obtain ⟨k, hk⟩ := hint 1 one_ne_zero
  exact hk (hu.pow k).dvd

/-- `Statement:` on every field no `f : K → ℕ∞` has `f (2x) = f x + 1` and finite values off 0:
in a field 2 is 0 or a unit. -/
theorem no_doubling_valuation_field_any {K : Type*} [Field K] (f : K → ℕ∞)
    (hf : ∀ x, f (2 * x) = f x + 1) (hfin : ∀ x, x ≠ 0 → f x ≠ ⊤) : False := by
  obtain ⟨h2, hu⟩ := doubling_counter_two_ne_zero_not_isUnit f hf hfin
  exact hu (Ne.isUnit h2)

/-- `Statement:` on every field, `GCoincidence` of doubling into `+1` on `ℕ∞` fails at the
field's 0. With `z2_GCoincidence` (occupied at ℤ_[2]'s 0): the occupancy pair. -/
theorem field_no_GCoincidence_any {K : Type*} [Field K] (P : Preorder K) :
    ¬ GCoincidence (Motion.ofFun (fun x : K => 2 * x)) (Motion.ofFun (fun n : ℕ∞ => n + 1)) P
      inferInstance 0 := by
  rintro ⟨φ, -, -, -, htop, hoff⟩
  have hf : ∀ x, φ.toFun (2 * x) = φ.toFun x + 1 := fun x => φ.map_step (a := x) (b := 2 * x) rfl
  have h0 : φ.toFun 0 = ⊤ := top_le_iff.1 (htop ⊤)
  exact no_doubling_valuation_field_any φ.toFun hf (fun x hx => by rw [← h0]; exact hoff x hx)

-- Statement: the doubling counter exists at ℤ_[2] (`q2Val`) and at ℤ.
example : ∃ f : ℤ_[2] → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤ :=
  ⟨q2Val, q2Val_double, fun x hx h => hx (q2Val_unique x h)⟩
example : ∃ f : ℤ → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤ := by
  refine doubling_counter_iff.2 ⟨fun x hx => by omega, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := FiniteMultiplicity.def.1
    (Int.finiteMultiplicity_iff.2 ⟨by norm_num, hx⟩ : FiniteMultiplicity (2 : ℤ) x)
  exact ⟨n + 1, hn⟩
-- Statement: CONTROL: on the zero ring `Unit` the constant ⊤ is a counter, and 2 is a unit there.
example : ∃ f : Unit → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤ :=
  ⟨fun _ => ⊤, fun _ => (top_add 1).symm, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
-- Statement: CONTROL: no counter on `ZMod 2`, where 2 = 0.
example : ¬ ∃ f : ZMod 2 → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤ :=
  fun ⟨f, hf, hfin⟩ => (doubling_counter_two_ne_zero_not_isUnit f hf hfin).1 (by decide)
-- Statement: CONTROL: in `ZMod 4`, 2 is nonzero and not a unit, and no counter exists.
example : (2 : ZMod 4) ≠ 0 ∧ ¬ IsUnit (2 : ZMod 4) ∧
    ¬ ∃ f : ZMod 4 → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤ :=
  ⟨by decide, by decide, fun h => absurd ((doubling_counter_iff.1 h).1 2 (by decide)) (by decide)⟩
-- Statement: CONTROL: in `ℤ × ℚ`, `2x = 0` forces `x = 0` and 2 is not a unit, and no counter
-- exists: `(0, 1)` is divisible by every `2 ^ k`.
example : (∀ x : ℤ × ℚ, 2 * x = 0 → x = 0) ∧ ¬ IsUnit (2 : ℤ × ℚ) ∧
    ¬ ∃ f : ℤ × ℚ → ℕ∞, (∀ x, f (2 * x) = f x + 1) ∧ ∀ x, x ≠ 0 → f x ≠ ⊤ := by
  refine ⟨fun x hx => ?_, fun hu => ?_, fun h => ?_⟩
  · ext
    · simpa using congrArg Prod.fst hx
    · simpa using congrArg Prod.snd hx
  · have h2 : IsUnit (2 : ℤ) := by simpa using (Prod.isUnit_iff.1 hu).1
    exact absurd (Int.isUnit_iff.1 h2) (by omega)
  · obtain ⟨k, hk⟩ := (doubling_counter_iff.1 h).2 (0, 1) (by simp)
    exact hk ⟨(0, ((2 : ℚ) ^ k)⁻¹), by ext <;> simp⟩

/-- `Statement:` on a characteristic-0 field no `f : K → ℕ∞` has `f (2x) = f x + 1` and finite
values off 0: halving would push a finite value past every natural number. Every field:
`no_doubling_valuation_field_any`. -/
theorem no_doubling_valuation_field {K : Type} [Field K] [CharZero K] (f : K → ℕ∞)
    (hf : ∀ x, f (2 * x) = f x + 1) (hfin : ∀ x, x ≠ 0 → f x ≠ ⊤) : False := by
  have key : ∀ (k : ℕ) (y : K), f ((2 : K) ^ k * y) = f y + k := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, mul_comm ((2 : K) ^ k) 2, mul_assoc, hf, ih]; push_cast; ring
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin 1 one_ne_zero)
  have h2 : ((2 : K) ^ (n + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have := key (n + 1) ((2 : K) ^ (n + 1))⁻¹
  rw [mul_inv_cancel₀ h2, ← hn] at this
  have hle : (((n + 1 : ℕ)) : ℕ∞) ≤ n := by rw [this]; exact le_add_self
  exact absurd (Nat.cast_le.1 hle) (by omega)

/-- `Statement:` CONTROL: on any characteristic-0 field (ℝ and `ℚ_[2]` both), `GCoincidence` of
doubling into `+1` on `ℕ∞` fails at 0. Every field: `field_no_GCoincidence_any`. -/
theorem field_no_GCoincidence {K : Type} [Field K] [CharZero K] (P : Preorder K) :
    ¬ GCoincidence (Motion.ofFun (fun x : K => 2 * x)) (Motion.ofFun (fun n : ℕ∞ => n + 1)) P
      inferInstance 0 := by
  rintro ⟨φ, -, -, -, htop, hoff⟩
  have hf : ∀ x, φ.toFun (2 * x) = φ.toFun x + 1 := fun x => φ.map_step (a := x) (b := 2 * x) rfl
  have h0 : φ.toFun 0 = ⊤ := top_le_iff.1 (htop ⊤)
  exact no_doubling_valuation_field φ.toFun hf (fun x hx => by rw [← h0]; exact hoff x hx)

-- Statement: the control at ℝ.
example (P : Preorder ℝ) : ¬ GCoincidence (Motion.ofFun (fun x : ℝ => 2 * x))
    (Motion.ofFun (fun n : ℕ∞ => n + 1)) P inferInstance 0 := field_no_GCoincidence P
-- Statement: the control at `ℚ_[2]`.
example (P : Preorder ℚ_[2]) : ¬ GCoincidence (Motion.ofFun (fun x : ℚ_[2] => 2 * x))
    (Motion.ofFun (fun n : ℕ∞ => n + 1)) P inferInstance 0 := field_no_GCoincidence P

-- Statement: CONTROL: the constant map at ⊤ is a `Hom` between these two motions too.
example : ∃ φ : Motion.Hom (Motion.ofFun (fun x : ℤ_[2] => 2 * x))
    (Motion.ofFun (fun n : ℕ∞ => n + 1)), ∀ x, φ.toFun x = ⊤ :=
  ⟨⟨fun _ => ⊤, fun {_ _} _ => (top_add 1).symm, fun x => by simp [Motion.ofFun, Motion.ofTotal]⟩,
    fun _ => rfl⟩

/-! ## § III. The field lines of 2-adic doubling (ruling 84)

The line through a nonzero `x` of `ℚ_[2]` is `{2 ^ k * x | k : ℤ}`; its label is `x` with its power
of 2 removed. This is the standard decomposition `ℚ_p^× ≅ ⟨p⟩ × ℤ_p^×` at `p = 2` (A. Jenkins and
S. Spallone, arXiv:1011.2451v1, § 3.2, p. 7: "the basic decomposition Q_p^× ≅ <p> × Z_p^×"; cited in
`ZeroParadox/Multihomed/TwoAdicBend.md`); on ℤ_[2] the label is Mathlib's `PadicInt.unitCoeff` (the
`example` after `fieldLineLabel_of_norm_one`). The additions here are the `ℚ_[2]` form and the
reading of each line as a run between the shared ends 0 and ∞. -/

section FieldLines

/-- `Statement:` `‖2 ^ k‖ = 2 ^ (-k)` in `ℚ_[2]`. -/
theorem givens_norm_two_zpow (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  simpa using Padic.norm_p_zpow (p := 2) k

/-- `Statement:` `v(2) = 1` in `ℚ_[2]`. -/
theorem givens_valuation_two : (2 : ℚ_[2]).valuation = 1 := by
  simp

/-- `Statement:` the label of `x`: `x * 2 ^ (-v(x))`, `v` the 2-adic valuation. -/
noncomputable def fieldLineLabel (x : ℚ_[2]) : ℚ_[2] := x * (2 : ℚ_[2]) ^ (-x.valuation)

/-- `Statement:` `v(2 ^ k * x) = k + v(x)` for nonzero `x`. -/
theorem valuation_two_zpow_mul (k : ℤ) {x : ℚ_[2]} (hx : x ≠ 0) :
    ((2 : ℚ_[2]) ^ k * x).valuation = k + x.valuation := by
  rw [Padic.valuation_mul (zpow_ne_zero _ two_ne_zero) hx, Padic.valuation_zpow, givens_valuation_two]
  ring

/-- `Statement:` every point is a power of 2 times its label. -/
theorem fieldLine_decomp (x : ℚ_[2]) : x = (2 : ℚ_[2]) ^ x.valuation * fieldLineLabel x := by
  unfold fieldLineLabel
  rw [mul_comm x, ← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]

/-- `Statement:` the label is constant along a line. -/
theorem fieldLineLabel_zpow_mul (k : ℤ) {x : ℚ_[2]} (hx : x ≠ 0) :
    fieldLineLabel ((2 : ℚ_[2]) ^ k * x) = fieldLineLabel x := by
  unfold fieldLineLabel
  have e : (2 : ℚ_[2]) ^ k * (2 : ℚ_[2]) ^ (-k) = 1 := by
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  rw [valuation_two_zpow_mul k hx, neg_add, zpow_add₀ two_ne_zero]
  linear_combination (x * (2 : ℚ_[2]) ^ (-x.valuation)) * e

/-- `Statement:` two nonzero points lie on one line iff their labels agree; so two lines are equal
or disjoint. -/
theorem fieldLine_same_iff {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ k : ℤ, y = (2 : ℚ_[2]) ^ k * x) ↔ fieldLineLabel x = fieldLineLabel y := by
  constructor
  · rintro ⟨k, rfl⟩; exact (fieldLineLabel_zpow_mul k hx).symm
  · intro h
    refine ⟨y.valuation - x.valuation, ?_⟩
    have e : (2 : ℚ_[2]) ^ (y.valuation - x.valuation) * (2 : ℚ_[2]) ^ x.valuation =
        (2 : ℚ_[2]) ^ y.valuation := by
      rw [← zpow_add₀ two_ne_zero, sub_add_cancel]
    calc y = (2 : ℚ_[2]) ^ y.valuation * fieldLineLabel y := fieldLine_decomp y
      _ = (2 : ℚ_[2]) ^ (y.valuation - x.valuation) *
            ((2 : ℚ_[2]) ^ x.valuation * fieldLineLabel x) := by
          rw [← h, ← mul_assoc, e]
      _ = (2 : ℚ_[2]) ^ (y.valuation - x.valuation) * x := by rw [← fieldLine_decomp x]

/-- `Statement:` the label of a nonzero point has norm 1. -/
theorem norm_fieldLineLabel {x : ℚ_[2]} (hx : x ≠ 0) : ‖fieldLineLabel x‖ = 1 := by
  unfold fieldLineLabel
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, givens_norm_two_zpow]
  push_cast
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

/-- `Statement:` a point of norm 1 is its own label, so distinct units label distinct lines. -/
theorem fieldLineLabel_of_norm_one {u : ℚ_[2]} (hu : ‖u‖ = 1) : fieldLineLabel u = u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv : u.valuation = 0 := by
    have h := Padic.norm_eq_zpow_neg_valuation hu0
    rw [hu] at h
    have : (2 : ℝ) ^ (-u.valuation) = (2 : ℝ) ^ (0 : ℤ) := by push_cast at h; rw [← h]; simp
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) this
    omega
  simp [fieldLineLabel, hv]

-- Statement: on nonzero `x` of ℤ_[2], the label is Mathlib's unit part `PadicInt.unitCoeff`.
example {x : ℤ_[2]} (hx : x ≠ 0) :
    fieldLineLabel (x : ℚ_[2]) = (PadicInt.unitCoeff hx : ℚ_[2]) := by
  have hs : (x : ℚ_[2]) = ((PadicInt.unitCoeff hx : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ x.valuation := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hx]
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    norm_num
  have hn : ‖((PadicInt.unitCoeff hx : ℤ_[2]) : ℚ_[2])‖ = 1 := PadicInt.norm_units _
  have hu0 : ((PadicInt.unitCoeff hx : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    rintro h; rw [h, norm_zero] at hn; norm_num at hn
  rw [hs, mul_comm, ← zpow_natCast, fieldLineLabel_zpow_mul _ hu0, fieldLineLabel_of_norm_one hn]

/-- `Statement:` CONTROL: the lines through 1 and through 3 never meet. -/
theorem fieldLines_one_three_disjoint : ¬ ∃ k : ℤ, (3 : ℚ_[2]) = (2 : ℚ_[2]) ^ k * 1 := by
  rw [fieldLine_same_iff one_ne_zero (by norm_num), fieldLineLabel_of_norm_one (by simp),
    fieldLineLabel_of_norm_one]
  · norm_num
  · rw [show (3 : ℚ_[2]) = ((3 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_natCast_eq_one_iff]
    norm_num

/-- `Statement:` every line has the same two ends: forward it tends to 0 of `ℚ_[2]`, backward its
norm tends to infinity. -/
theorem fieldLine_two_ends {x : ℚ_[2]} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => (2 : ℚ_[2]) ^ n * x) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ‖(2 : ℚ_[2]) ^ (-(n : ℤ)) * x‖) atTop atTop := by
  refine ⟨node3_contracts_2adic x, ?_⟩
  have e : (fun n : ℕ => ‖(2 : ℚ_[2]) ^ (-(n : ℤ)) * x‖) = fun n : ℕ => (2 : ℝ) ^ n * ‖x‖ := by
    funext n; rw [norm_mul, givens_norm_two_zpow, neg_neg, zpow_natCast]
  rw [e]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
    (norm_pos_iff.2 hx)

end FieldLines

/-! ## § IV. Given these, then -/

/-- `Statement:` given `GMinMax`'s max half (`p` the limit sink off `q`), UP unchanged along steps,
and a run from off `q` with no landing among its stages: the run closes at UP of its start, `p` is in
that closure, and the start `s 0` does not arrive at `p` (`¬ M.Arrives p (s 0)`, `Motion.Arrives`).
One way. -/
theorem given_then_fixed_destination {α : Type*} {M : Motion α} (hinv : M.UpStepInvariant)
    {p q : α} (hmax : lmSinkOf M p q) {s : ℕ → α} (hrun : M.IsRun s) (h0 : s 0 ≠ q)
    (hnl : ∀ n, ¬ M.IsLanding (s n)) :
    M.RunClosure s (M.up (s 0)) ∧ p ∈ M.up (s 0) ∧ ¬ M.Arrives p (s 0) :=
  ⟨⟨hrun, Motion.stageClosure_of_run hinv hrun hnl⟩, hmax _ h0,
   Motion.not_arrives_of_stageClosure hrun (Motion.stageClosure_of_run hinv hrun hnl) (hmax _ h0)⟩

/-- `Statement:` in both charts: the 2-adic field line from 2 closes at 0 of `ℚ_[2]`, the real one
at ∞ of `OnePoint ℝ`, and neither start (2) arrives at its closure point (`Arrives`). `Reading:` INVERSION of the destination across charts. -/
theorem fixed_destination_two_charts :
    (dblQ2.RunClosure (fun n => (lmScale (2 : ℚ_[2]) two_ne_zero)^[n] (OnePoint.some 2))
        (dblQ2.up (OnePoint.some 2)) ∧
      OnePoint.some 0 ∈ dblQ2.up (OnePoint.some 2) ∧ ¬ dblQ2.Arrives (OnePoint.some 0) (OnePoint.some 2)) ∧
    (dblReal.RunClosure (fun n => (lmScale (2 : ℝ) two_ne_zero)^[n] (OnePoint.some 2))
        (dblReal.up (OnePoint.some 2)) ∧
      ∞ ∈ dblReal.up (OnePoint.some 2) ∧ ¬ dblReal.Arrives ∞ (OnePoint.some 2)) := by
  refine ⟨given_then_fixed_destination lm_upStepInvariant lm_dbl_sinkOf (lm_isRun _)
      (OnePoint.coe_ne_infty 2) (fun n h => ?_),
    given_then_fixed_destination lm_upStepInvariant lm_real_dipole.2.1 (lm_isRun _)
      (fun e => two_ne_zero (OnePoint.coe_injective e)) (fun n h => ?_)⟩
  · have hf := (lm_isLanding_iff _).1 h
    rw [lm_scale_iterate_some, lm_scale_some] at hf
    have h' := OnePoint.coe_injective hf
    have hz : (2 : ℚ_[2]) ^ n * 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero
    exact hz (by linear_combination h')
  · have hf := (lm_isLanding_iff _).1 h
    rw [lm_scale_iterate_some, lm_scale_some] at hf
    have h' := OnePoint.coe_injective hf
    have hz : (2 : ℝ) ^ n * 2 ≠ 0 := by positivity
    exact hz (by linear_combination h')

open MeasureTheory in
/-- `Statement:` for `0 < p ≤ 1`, `trials p hp`-almost every tape gives a run of `slotMotion` from
`false` that eventually departs `false` (`∃ n, slotRun w n ≠ false`). Every tape gives a run; only the
eventual departure needs the measure. The first-step witness is `slot_leavesByRun`. -/
theorem slot_occurrence_ae (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ∀ᵐ w ∂(trials p hp), slotMotion.IsRun (slotRun w) ∧ slotRun w 0 = false ∧
      ∃ n, slotRun w n ≠ false := by
  filter_upwards [(ae_but_not_every p hp hp0).1] with w hw
  obtain ⟨n, hn⟩ := (slotRun_crosses_iff w).2.2 hw
  exact ⟨slotRun_isRun w, (slotRun_crosses_iff w).1, n, by rw [hn]; decide⟩

end ZeroParadox

section GivensIndex

/-! ### § IV (pointers). The results the givens feed, in their home files -/
#check @ZeroParadox.snap_ae_of_firstStep       -- Statement: `BotHasFirstStep L` and `0 < p ≤ 1` give, for almost every tape, a run from ⊥ of `L` whose first step covers ⊥ of `L`. One way.
#check @ZeroParadox.doubling_place_dichotomy   -- Statement: for rational `x ≠ 0`, `2ⁿx → 0` in `ℚ_[2]` and `|2ⁿx| → ∞` in ℝ.
#check @ZeroParadox.q2_zero_min_eq_max         -- Statement: 0 of `ℚ_[2]` steps only to itself under doubling and has least norm; its `cxQ2` is the supremum and greatest value along the field line `2 ^ (n + 1)`.
#check @ZeroParadox.tape_totality_two_faces    -- Statement: one maximum-entropy coin; for each prefix-free decoder, `fairTape`-almost every tape incompressible for it; ⊥ of `ℕ → Bool` not random, and in the closure of the random firing tapes.
#check @ZeroParadox.snap_arc_z2_loop           -- Statement: the tower's image starts at 0 of ℤ_[2], is nonzero from stage 1, and tends to that same 0.
#check @ZeroParadox.arc_q2Val                  -- Statement: `q2Val` of the arc is ⊤ of `ℕ∞` at stage 0, `n` at stage `n ≥ 1`, and tends to ⊤.

/-! ### § V. The limits (ruling 85) -/

/-- `Statement:` no run of doubling from 0 of `ℚ_[2]` leaves it at the first step
(`¬ GLeavesByRun dblQ2 (OnePoint.some 0)`). `Reading:` CARRIER, limit (a): 0 of `ℚ_[2]` meets
`GMinMax` under doubling (`q2_GMinMax`; a constant map meets it too, `const_GMinMax`), and departure
comes from another chart: at the first step (`machine_leavesByRun`, `slot_leavesByRun`), or eventually
on almost every tape (`slot_occurrence_ae`). -/
theorem ZeroParadox.q2_not_leavesByRun_zero :
    ¬ ZeroParadox.GLeavesByRun ZeroParadox.dblQ2 (OnePoint.some 0) := by
  rintro ⟨s, hs, h0, h1⟩
  have hstep : ZeroParadox.dblQ2.step (OnePoint.some 0) (s 1) := by rw [← h0]; exact hs 0
  exact h1 (ZeroParadox.lm_dbl_step_level.1.2 (s 1) hstep)

#check @ZeroParadox.machine_leavesByRun        -- Statement: LIMIT (a), departure from another chart: a run leaves `c₀`, ⊥ of `MachinePhase`.
#check @ZeroParadox.slot_occurrence_ae         -- Statement: LIMIT (a), departure from the tape chart: for `0 < p ≤ 1`, almost every tape's run eventually departs `false`; the first-step witness is `slot_leavesByRun`.
#check @ZeroParadox.snap_ae_of_firstStep       -- Statement: LIMIT (b): any `0 < p ≤ 1` with `BotHasFirstStep L` gives almost-every-run firing; complexity is not a hypothesis.
#check @ZeroParadox.never_fires_ae_zero        -- Statement: LIMIT (b), control: at `p = 0`, almost every tape fires nowhere.
#check @ZeroParadox.q2_arc_returnToStart       -- Statement: LIMIT (c): the run closure of the arc's tail contains the arc's start, the SAME 0 of `ℚ_[2]` (`GReturnToStart`).
#check @ZeroParadox.fieldLine_same_iff         -- Statement: LIMIT (c): along a route unique to its line: two lines are equal or disjoint.
#check @ZeroParadox.q2_double_covBy            -- Statement: LIMIT (c): each 2-adic doubling step from a nonzero point is a cover in the norm order; the value group is discrete (`q2_norm_image`).
#check @ZeroParadox.real_hlv_returnToStart     -- Statement: LIMIT (c), control: under real halving some sequence from 0 of ℝ also meets `GReturnToStart` (its tail's closure contains 0 of ℝ), through a dense value group (`real_norm_image`).

/-! ### § VI. What stays a hypothesis: AX-B1, CC-1, occurrence, the coin -/
#check @ZeroParadox.BotHasFirstStep            -- Statement: AX-B1's first-step form, a `Prop` on `L`, used as the hypothesis `hR1`.
#check @ZeroParadox.t_snap_given               -- Statement: CC-1 is the hypothesis `hcc1 : S 0 = bot`; occurrence at index 1 is `hocc`.
-- Statement: the coin `0 < p ≤ 1` is two hypotheses, `hp` and `hp0`, beside `hR1`.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (hR1 : ZeroParadox.BotHasFirstStep L)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :=
  ZeroParadox.snap_ae_of_firstStep hR1 p hp hp0
-- Statement: an ordered field is Archimedean iff every crossing probability strictly between 0 and 1
-- drives survival below every positive bound. Reading: CARRIER, so the coin is a real (Archimedean)
-- nonzero chance; repetition does its work in exactly those carriers.
#check @ZeroParadox.archimedean_iff_survival_eventually_lt
-- Statement: CONTROL: if no standard multiple `k • p` reaches 1, then at every standard `n` no
-- standard multiple of the accumulated crossing probability reaches 1. Standard `n` only.
#check @ZeroParadox.crossing_stays_infinitesimal

end GivensIndex

/-! ## § VII. The role table: fourteen charts
A chart here is a carrier, an order on it and a self-map. The table, its sources and its fences:
`ZeroParadox/Givens.md`, "The role table". -/

namespace ZeroParadox

section RoleTable

variable {α : Type*} [P : Preorder α]

/-- `Statement:` from a point that is not least (`IsBot`), `g` does not step to a least point: `g` maps
    the complement of the least points into itself (Mathlib's `Set.MapsTo`; the `example` below). -/
-- [ZP-CUSTOM] the condition is Mathlib's `Set.MapsTo`; a predicate for this set of points was not located as
-- of 2026-12-25 (searches: LEAN_CUSTOM_REGISTRY.md) | reason: a column of the role table.
def NeverLandsOnFloor (g : α → α) : Prop := ∀ x, ¬ IsBot x → ¬ IsBot (g x)
/-- `Statement:` along a run of `g` from a point that is not least, no least point is the greatest lower
    bound of every tail. -/
-- [ZP-CUSTOM] in a complete lattice the condition is on Mathlib's `Filter.liminf` (the `example` below); a
-- named predicate was not located as of 2026-12-25 (searches: LEAN_CUSTOM_REGISTRY.md) | reason: a column of
-- the role table.
def NeverClosesInOnFloor (g : α → α) : Prop :=
  ∀ s, (Motion.ofFun g).IsRun s → ¬ IsBot (s 0) → ∀ b, IsBot b → ¬ ∀ m, IsGLB (s '' Set.Ici m) b
-- `Statement:` in a complete lattice, ⊥ is the greatest lower bound of every tail iff the `liminf` is ⊥, so
-- the column says that no run from off ⊥ has `liminf` ⊥.
example {β : Type*} [CompleteLattice β] :
    (∀ s : ℕ → β, (∀ m, IsGLB (s '' Set.Ici m) ⊥) ↔ liminf s atTop = ⊥) ∧
      ∀ g : β → β, NeverClosesInOnFloor g ↔
        ∀ s, (Motion.ofFun g).IsRun s → s 0 ≠ ⊥ → liminf s atTop ≠ ⊥ := by
  have t (s : ℕ → β) : (∀ m, IsGLB (s '' Set.Ici m) ⊥) ↔ liminf s atTop = ⊥ := by
    rw [liminf_eq_iSup_iInf_of_nat, iSup_eq_bot]
    refine forall_congr' fun m => ?_
    have e : (⨅ i, ⨅ (_ : i ≥ m), s i) = sInf (s '' Set.Ici m) := by rw [sInf_image]; rfl
    exact e ▸ ⟨fun h => h.sInf_eq, fun h => h ▸ isGLB_sInf _⟩
  exact ⟨t, fun g => by simp only [NeverClosesInOnFloor, isBot_iff_eq_bot, forall_eq, t, ne_eq]⟩
/-- `Statement:` `NeverLandsOnFloor` with greatest points (`IsTop`) in place of least points. -/
-- [ZP-CUSTOM] extends: NeverLandsOnFloor (ZeroParadox/Givens.lean) | reason: the other end.
def NeverLandsOnCeiling (g : α → α) : Prop := ∀ x, ¬ IsTop x → ¬ IsTop (g x)
/-- `Statement:` `NeverClosesInOnFloor` with greatest points and least upper bounds. -/
-- [ZP-CUSTOM] extends: NeverClosesInOnFloor (ZeroParadox/Givens.lean) | reason: the other end.
def NeverClosesInOnCeiling (g : α → α) : Prop :=
  ∀ s, (Motion.ofFun g).IsRun s → ¬ IsTop (s 0) → ∀ t, IsTop t → ¬ ∀ m, IsLUB (s '' Set.Ici m) t

/-- `Statement:` one row of the role table, eleven yes/no columns: a least point, a greatest point, a
    point that steps only to itself, the relative and strict roles from below, the same from above
    (`ZeroParadox/Order/DieJoints.lean` § VII), then the four one-way columns. Each of the first seven
    says that some point of the chart fills the role, not which. -/
-- [ZP-CUSTOM] extends: ReachedFromBelow (ZeroParadox/Order/DieJoints.lean) | reason: the truth values of
-- one chart, so that each chart is one theorem.
def ChartRow (g : α → α) (floor ceiling selfLoop below belowStrict above aboveStrict
    noLandFloor noCloseFloor noLandCeiling noCloseCeiling : Bool) : Prop :=
  ((∃ b : α, IsBot b) ↔ floor) ∧ ((∃ t : α, IsTop t) ↔ ceiling) ∧
    ((∃ y, (Motion.ofFun g).SelfOnlyAt y) ↔ selfLoop) ∧
    (ReachedFromBelow g ↔ below) ∧ (StrictlyReachedFromBelow g ↔ belowStrict) ∧
    (ReachedFromAbove g ↔ above) ∧ (StrictlyReachedFromAbove g ↔ aboveStrict) ∧
    (NeverLandsOnFloor g ↔ noLandFloor) ∧ (NeverClosesInOnFloor g ↔ noCloseFloor) ∧
    (NeverLandsOnCeiling g ↔ noLandCeiling) ∧ (NeverClosesInOnCeiling g ↔ noCloseCeiling)

-- `Statement:` the first one-way column in Mathlib's words.
example (g : α → α) : NeverLandsOnFloor g ↔ Set.MapsTo g {x | IsBot x}ᶜ {x | IsBot x}ᶜ := Iff.rfl
-- `Statement:` where there is no least point both floor columns hold with nothing to test; where there is
-- no greatest point, both ceiling columns do. The columns `floor` and `ceiling` of a row show these two cases;
-- they do not show a carrier where every point is least and greatest (`Unit`), with nothing to test either.
example (g : α → α) (h : ¬ ∃ b : α, IsBot b) : NeverLandsOnFloor g ∧ NeverClosesInOnFloor g :=
  ⟨fun _ _ hb => h ⟨_, hb⟩, fun _ _ _ b hb => (h ⟨b, hb⟩).elim⟩

/-- `Statement:` in any preorder, the row of `g` read in the dual order is the row of `g` with its two ends
    exchanged; both directions. -/
theorem ChartRow.dual {g : α → α} {floor ceiling selfLoop below belowStrict above aboveStrict
    noLandFloor noCloseFloor noLandCeiling noCloseCeiling : Bool} :
    ChartRow (α := αᵒᵈ) (OrderDual.toDual ∘ g ∘ OrderDual.ofDual) ceiling floor selfLoop above aboveStrict
        below belowStrict noLandCeiling noCloseCeiling noLandFloor noCloseFloor ↔
      ChartRow g floor ceiling selfLoop below belowStrict above aboveStrict
        noLandFloor noCloseFloor noLandCeiling noCloseCeiling :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h2, h1, h3, h6, h7, h4, h5, h10, h11, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h2, h1, h3, h6, h7, h4, h5, h10, h11, h8, h9⟩⟩

private theorem never_ceiling_of_no_top {g : α → α} (h : ¬ ∃ t : α, IsTop t) :
    NeverLandsOnCeiling g ∧ NeverClosesInOnCeiling g :=
  ⟨fun _ _ ht => h ⟨_, ht⟩, fun _ _ _ t ht => (h ⟨t, ht⟩).elim⟩

/-- `Statement:` in any preorder, a map with `x ≤ g x` for every `x` never lands on a least point from
    off one, and no run of it closes in on one; one way. In a partial order the second half also follows
    from `monotone_off_isMin` (`ZeroParadox/Order/Snap.lean`). -/
theorem never_floor_of_le_map {g : α → α} (h : ∀ x, x ≤ g x) :
    NeverLandsOnFloor g ∧ NeverClosesInOnFloor g := by
  refine ⟨fun x hx hb => hx fun y => (h x).trans (hb y), fun s hs h0 b hb k => ?_⟩
  have hm : Monotone s := monotone_nat_of_le_succ fun n => (h (s n)).trans_eq (hs n).symm
  exact h0 fun y => ((k 0).2 (by rintro _ ⟨n, -, rfl⟩; exact hm (Nat.zero_le n))).trans (hb y)

/-- `Statement:` the other end: a map with `g x ≤ x` for every `x` never lands on a greatest point from
    off one, and no run of it closes in on one; one way. -/
theorem never_ceiling_of_map_le {g : α → α} (h : ∀ x, g x ≤ x) :
    NeverLandsOnCeiling g ∧ NeverClosesInOnCeiling g :=
  never_floor_of_le_map (α := αᵒᵈ) (g := OrderDual.toDual ∘ g ∘ OrderDual.ofDual) h

omit P in
private theorem selfOnly_iff {g : α → α} : (∃ y, (Motion.ofFun g).SelfOnlyAt y) ↔ ∃ y, g y = y :=
  exists_congr fun y => Motion.selfOnlyAt_ofFun_iff g y

/- A run that never climbs strictly is constant, so nothing is approached. In a preorder the second
hypothesis stands in for antisymmetry at the fixed points. -/
private theorem not_reachedFromBelow_of_climb_fixed {g : α → α} (h1 : ∀ x, x ≤ g x → g x = x)
    (h2 : ∀ x, g x = x → ∀ z, z ≤ x → x ≤ z → z = x) : ¬ ReachedFromBelow g := by
  rintro ⟨s, c, hs, hl, hn, -, hm⟩
  have hs' : ∀ n, s (n + 1) = g (s n) := hs
  have h0 : g (s 0) = s 0 := h1 _ (by rw [← hs' 0]; exact hm (Nat.zero_le 1))
  have hc : ∀ n, s n = s 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [hs' n, ih, h0]
  exact hn ⟨0, (h2 _ h0 c (hl.2 (by rintro _ ⟨n, rfl⟩; rw [hc n])) (hl.1 ⟨0, rfl⟩)).symm⟩

private theorem not_above_of_descend_fixed {g : α → α} (h1 : ∀ x, g x ≤ x → g x = x)
    (h2 : ∀ x, g x = x → ∀ z, x ≤ z → z ≤ x → z = x) :
    ¬ ReachedFromAbove g ∧ ¬ StrictlyReachedFromAbove g :=
  have a : ¬ ReachedFromAbove g := not_reachedFromBelow_of_climb_fixed (α := αᵒᵈ) h1 h2
  ⟨a, fun h => a h.reachedFromBelow⟩

/- A filled relative role at a greatest point is a run that closes in on it. -/
private theorem closesInOnCeiling_of_reached {g : α → α} (hr : ReachedFromBelow g)
    (hf : ∀ y, g y = y → IsTop y ∨ ∀ z, z ≤ y → z = y) (hu : ∀ x y : α, IsTop x → IsTop y → x = y) :
    ¬ NeverClosesInOnCeiling g := by
  obtain ⟨s, c, hs, hl, hn, hq, hm⟩ := hr
  have ht : IsTop c := (hf c hq.1.1).resolve_right fun h => hn ⟨0, h _ (hl.1 ⟨0, rfl⟩)⟩
  refine fun k => k s hs (fun h => hn ⟨0, hu _ _ h ht⟩) c ht fun m => ⟨fun _ _ => ht _, fun b hb => hl.2 ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hm (le_max_left n m)).trans (hb ⟨max n m, le_max_right n m, rfl⟩)

/- The rows of a map with `x ≤ g x` that has no fixed point; so it has no greatest point. -/
private theorem row_of_no_fixed {α : Type*} [PartialOrder α] {g : α → α}
    (h : ∀ x, x ≤ g x) (hne : ∀ x, g x ≠ x) {f : Bool} (hf : (∃ b : α, IsBot b) ↔ f) :
    ChartRow g f false false false false false false true true true true := by
  have hq : ¬ ∃ y, (Motion.ofFun g).SelfOnlyAt y := fun q => (selfOnly_iff.1 q).elim hne
  have hb : ¬ ReachedFromBelow g := fun ⟨_, c, _, p⟩ => hne c p.2.2.1.1.1
  have ha := not_above_of_descend_fixed (g := g) (fun x hx => le_antisymm hx (h x))
    fun _ _ _ a b => le_antisymm b a
  have ht : ¬ ∃ t : α, IsTop t := fun ⟨t, ht⟩ => hne t (le_antisymm (ht _) (h t))
  have hc := never_ceiling_of_no_top (g := g) ht
  have hl := never_floor_of_le_map h
  exact ⟨hf, by simpa using ht, by simpa using hq, by simpa using hb,
    by simpa using fun k : StrictlyReachedFromBelow g => hb k.reachedFromBelow, by simpa using ha.1, by simpa using ha.2,
    by simpa using hl.1, by simpa using hl.2, by simpa using hc.1, by simpa using hc.2⟩

/- The rows of a map with `x ≤ g x` whose strict or relative role is filled at the greatest point. -/
private theorem row_of_ceiling_reached {g : α → α} (h : ∀ x, x ≤ g x) (h1 : ∀ x, g x ≤ x → g x = x)
    (h2 : ∀ x, g x = x → ∀ z, x ≤ z → z ≤ x → z = x) (hr : ReachedFromBelow g)
    (hl : NeverLandsOnCeiling g) (hf : ∀ y, g y = y → IsTop y ∨ ∀ z, z ≤ y → z = y)
    (hu : ∀ x y : α, IsTop x → IsTop y → x = y) {f e : Bool} (hb : (∃ b : α, IsBot b) ↔ f)
    (he : StrictlyReachedFromBelow g ↔ e) :
    ChartRow g f true true true e false false true true true false := by
  have ha := not_above_of_descend_fixed h1 h2
  have hn := never_floor_of_le_map h
  have hc := closesInOnCeiling_of_reached hr hf hu
  obtain ⟨s, c, hs, hl', hn', hq, hm⟩ := id hr
  have ht : IsTop c := (hf c hq.1.1).resolve_right fun k => hn' ⟨0, k _ (hl'.1 ⟨0, rfl⟩)⟩
  exact ⟨hb, by simpa using ⟨c, ht⟩, by simpa using selfOnly_iff.2 ⟨c, hq.1.1⟩, by simpa using hr, he,
    by simpa using ha.1, by simpa using ha.2, by simpa using hn.1, by simpa using hn.2,
    by simpa using hl, by simpa using hc⟩

/-! ### Charts on ℤ, ℕ, `Ordinal`, `Bool` and `NInf` -/

/-- `Statement:` ℤ, its usual order, `n ↦ n + 1`: no role filled; all four one-way columns hold with
    nothing to test; 0 of ℤ is at neither end. -/
theorem int_succ_row :
    ChartRow (fun n : ℤ => n + 1) (floor := false) (ceiling := false) (selfLoop := false)
      (below := false) (belowStrict := false) (above := false) (aboveStrict := false)
      (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := true) ∧
    ¬ IsBot (0 : ℤ) ∧ ¬ IsTop (0 : ℤ) :=
  ⟨row_of_no_fixed (fun x => by simp) (fun x => by simp)
    (by simp),
    fun h => absurd (h (-1)) (by decide), fun h => absurd (h 1) (by decide)⟩

/-- `Statement:` ℕ, its usual order, `n ↦ n + 1`: a floor, 0 of ℕ, and no other role filled; the
    ceiling columns hold with nothing to test. -/
theorem nat_succ_row :
    ChartRow (fun n : ℕ => n + 1) (floor := true) (ceiling := false) (selfLoop := false)
      (below := false) (belowStrict := false) (above := false) (aboveStrict := false)
      (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := true) ∧
    IsBot (0 : ℕ) ∧ ¬ IsTop (0 : ℕ) :=
  ⟨row_of_no_fixed (fun x => by simp) (fun x => by simp) (by simp),
    Nat.zero_le, fun h => absurd (h 1) (by decide)⟩

/-- `Statement:` `Ordinal` (universe 0), its order, `Order.succ`: the row of `nat_succ_row`, with 0 of
    `Ordinal` the floor. -/
theorem ordinal_succ_row :
    ChartRow (fun a : Ordinal.{0} => Order.succ a) (floor := true) (ceiling := false) (selfLoop := false)
      (below := false) (belowStrict := false) (above := false) (aboveStrict := false)
      (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := true) ∧
    IsBot (0 : Ordinal.{0}) ∧ ¬ IsTop (0 : Ordinal.{0}) :=
  ⟨row_of_no_fixed Order.le_succ (fun x => (Order.lt_succ x).ne') (by simp),
    fun _ => zero_le, fun h => (h 1).not_gt zero_lt_one⟩

/-- `Statement:` `Ordinal` (universe 0), its order, `ω ^ ·`: a floor, 0 of `Ordinal`, no ceiling, and
    both roles from below filled (by ε₀, `epsilon0_pinnedLimit`; `epsilon0_ne_zero`). -/
theorem ordinal_opow_row :
    ChartRow (fun a : Ordinal.{0} => Ordinal.omega0 ^ a) (floor := true) (ceiling := false)
      (selfLoop := true) (below := true) (belowStrict := true) (above := false) (aboveStrict := false)
      (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := true) ∧
    IsBot (0 : Ordinal.{0}) ∧ ¬ IsTop (0 : Ordinal.{0}) := by
  have h : ∀ x : Ordinal.{0}, x ≤ Ordinal.omega0 ^ x := fun x =>
    Ordinal.right_le_opow x Ordinal.one_lt_omega0
  have e : StrictlyReachedFromBelow fun a : Ordinal.{0} => Ordinal.omega0 ^ a :=
    ⟨_, _, epsilon0_pinnedLimit.{0,0}.1, epsilon0_pinnedLimit.{0,0}.2⟩
  have t : ¬ ∃ t : Ordinal.{0}, IsTop t := fun ⟨t, ht⟩ => (ht (Order.succ t)).not_gt (Order.lt_succ t)
  have ha := not_above_of_descend_fixed (g := fun a : Ordinal.{0} => Ordinal.omega0 ^ a)
    (fun x hx => le_antisymm hx (h x)) fun _ _ _ a b => le_antisymm b a
  have hc := never_ceiling_of_no_top (g := fun a : Ordinal.{0} => Ordinal.omega0 ^ a) t
  have hn := never_floor_of_le_map h
  exact ⟨⟨by simp, by simp,
    by simpa using selfOnly_iff.2 ⟨_, epsilon0_pinnedLimit.{0,0}.2.2.2.1.1⟩,
    by simpa using e.reachedFromBelow, by simpa using e, by simpa using ha.1, by simpa using ha.2,
    by simpa using hn.1, by simpa using hn.2, by simpa using hc.1, by simpa using hc.2⟩,
    fun _ => zero_le, fun k => (k 1).not_gt zero_lt_one⟩

private theorem ninf_top_of_fixed {x : NInf} (h : NInf.succ x = x) : x = ⊤ :=
  ((NInf.succ_fixed_iff x).1 h).trans
    ((NInf.succ_fixed_iff ⊤).1 (le_antisymm le_top (NInf.le_succ ⊤))).symm
private theorem ninf_top_of_succ {x : NInf} (h : NInf.succ x = ⊤) : x = ⊤ :=
  NInf.ext fun i => show x.1 i = true from congrArg (fun y : NInf => y.1 (i + 1)) h

/-- `Statement:` `NInf`, its order, `NInf.succ`: floor, ceiling, self-loop and both roles from below
    filled; it never lands on the ceiling from off it, and a run closes in on it. -/
theorem ninf_succ_row :
    ChartRow NInf.succ (floor := true) (ceiling := true) (selfLoop := true) (below := true)
      (belowStrict := true) (above := false) (aboveStrict := false) (noLandFloor := true)
      (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := false) := by
  have e : StrictlyReachedFromBelow NInf.succ :=
    ⟨_, _, NInf.pinnedLimitUnique_succ.1, NInf.pinnedLimitUnique_succ.2.1⟩
  exact row_of_ceiling_reached NInf.le_succ (fun x h => le_antisymm h (NInf.le_succ x))
    (fun _ _ _ a b => le_antisymm b a) e.reachedFromBelow
    (fun x hx h => hx (by rw [ninf_top_of_succ (top_le_iff.1 (h ⊤))]; exact fun _ => le_top))
    (fun y h => Or.inl (by rw [ninf_top_of_fixed h]; exact fun _ => le_top))
    (fun x y a b => le_antisymm (b x) (a y)) (by simp) (by simpa using e)

/-- `Statement:` `Bool`, `false ≤ true`, the constant map at `true`: floor, ceiling and self-loop, no
    limit role from either side; it lands on the ceiling from off it and stays there, so it closes in on it. -/
theorem bool_const_true_row :
    ChartRow (fun _ : Bool => true) (floor := true) (ceiling := true) (selfLoop := true) (below := false)
      (belowStrict := false) (above := false) (aboveStrict := false) (noLandFloor := true)
      (noCloseFloor := true) (noLandCeiling := false) (noCloseCeiling := false) := by
  have h : ∀ x : Bool, x ≤ true := by decide
  have hb := not_reachedFromBelow_of_decreasing (g := fun _ : Bool => true) fun _ => le_rfl
  have ha := not_above_of_descend_fixed (g := fun _ : Bool => true) (by decide)
    fun _ _ _ a b => le_antisymm b a
  have hn := never_floor_of_le_map h
  refine ⟨by simp, by simp,
    by simpa using selfOnly_iff.2 ⟨true, rfl⟩, by simpa using hb,
    by simpa using fun k : StrictlyReachedFromBelow (fun _ : Bool => true) => hb k.reachedFromBelow,
    by simpa using ha.1, by simpa using ha.2, by simpa using hn.1, by simpa using hn.2, ?_, ?_⟩
  · simpa using fun k : NeverLandsOnCeiling (fun _ : Bool => true) =>
      k false (fun t => absurd (t true) (by decide)) h
  · suffices ¬ NeverClosesInOnCeiling (fun _ : Bool => true) by simpa using this
    refine fun k => k (fun n => decide (n ≠ 0)) (fun n => by show decide (n + 1 ≠ 0) = true; simp)
      (fun t => absurd (t true) (by decide)) true h fun m => ⟨fun _ _ => h _, fun b hb => ?_⟩
    exact hb ⟨m + 1, Nat.le_succ m, by simp⟩

-- `Statement:` the same map: `true` steps to itself only, and no point is reached from itself only.
example : (∃ y, (Motion.ofFun fun _ : Bool => true).SelfOnlyAt y) ∧
    ¬ ∃ y, (Motion.ofFun fun _ : Bool => true).reverse.SelfOnlyAt y := by
  refine ⟨selfOnly_iff.2 ⟨true, rfl⟩, ?_⟩
  rintro ⟨y, h, k⟩
  exact Bool.noConfusion ((k true h).trans (k false h).symm)

/-! ### Charts of computation -/

/-- `Statement:` `Computation Unit` in the order pulled back from `NInf`, `Computation.think`: the row of
    `ninf_succ_row`. -/
theorem computation_think_row :
    ChartRow (P := Preorder.lift NInf.ninfEquivComp.symm) (Computation.think (α := Unit)) (floor := true)
      (ceiling := true) (selfLoop := true) (below := true) (belowStrict := true) (above := false)
      (aboveStrict := false) (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true)
      (noCloseCeiling := false) := by
  let _ : Preorder (Computation Unit) := Preorder.lift NInf.ninfEquivComp.symm
  have key (x : Computation Unit) :
      NInf.ninfEquivComp.symm (Computation.think x) = NInf.succ (NInf.ninfEquivComp.symm x) := by
    rw [Equiv.symm_apply_eq]
    show _ = NInf.toComp _
    rw [NInf.toComp_succ]
    exact congrArg Computation.think (NInf.ninfEquivComp.apply_symm_apply x).symm
  have inj := NInf.ninfEquivComp.symm.injective
  have tp {x : Computation Unit} (h : IsTop x) : NInf.ninfEquivComp.symm x = ⊤ := by
    have k : NInf.ninfEquivComp.symm (NInf.ninfEquivComp ⊤) ≤ NInf.ninfEquivComp.symm x :=
      h (NInf.ninfEquivComp ⊤)
    rw [Equiv.symm_apply_apply] at k; exact top_le_iff.1 k
  have pt {x : Computation Unit} (h : NInf.ninfEquivComp.symm x = ⊤) : IsTop x := fun y => by
    show NInf.ninfEquivComp.symm y ≤ NInf.ninfEquivComp.symm x; rw [h]; exact le_top
  have e : StrictlyReachedFromBelow (Computation.think (α := Unit)) :=
    ⟨_, _, comp_think_pinnedLimitUnique.2.2.1, comp_think_pinnedLimitUnique.2.2.2.1⟩
  refine row_of_ceiling_reached (fun x => ?_) (fun x h => inj ?_)
    (fun x _ z a b => inj (le_antisymm b a)) e.reachedFromBelow
    (fun x hx h => hx (pt (ninf_top_of_succ (by rw [← key]; exact tp h))))
    (fun y h => Or.inl (pt (ninf_top_of_fixed (by rw [← key, h]))))
    (fun x y a b => inj ((tp a).trans (tp b).symm))
    (by simpa using ⟨_, comp_think_pinnedLimitUnique.2.1⟩) (by simpa using e)
  · show NInf.ninfEquivComp.symm x ≤ NInf.ninfEquivComp.symm (Computation.think x)
    rw [key]; exact NInf.le_succ _
  · have h' : NInf.ninfEquivComp.symm (Computation.think x) ≤ NInf.ninfEquivComp.symm x := h
    rw [key] at h' ⊢
    exact le_antisymm h' (NInf.le_succ _)

/-- `Statement:` `ℕ → Part ℕ`, the pointwise order of definedness, `firstRecPhi` (which sends `f` to
    `[0 ↦ 0, k + 1 ↦ f k]`): a floor, the nowhere defined function, no ceiling, and both roles from below
    filled. The map does not satisfy `f ≤ firstRecPhi f`, so its floor columns are proved directly. -/
theorem firstRecPhi_row :
    ChartRow firstRecPhi (floor := true) (ceiling := false) (selfLoop := true) (below := true)
      (belowStrict := true) (above := false) (aboveStrict := false) (noLandFloor := true)
      (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := true) := by
  have e : StrictlyReachedFromBelow firstRecPhi := ⟨fun n => firstRecPhi^[n] ⊥, fun _ => Part.some 0,
    fun n => Function.iterate_succ_apply' firstRecPhi n ⊥, kleene_first_pinnedLimitUnique.2.2.1.1⟩
  have t : ¬ ∃ t : ℕ → Part ℕ, IsTop t := by
    rintro ⟨t, ht⟩
    have a := ht (fun _ => Part.some 0) 0 0 (Part.mem_some 0)
    have b := ht (fun _ => Part.some 1) 0 1 (Part.mem_some 1)
    exact absurd (Part.mem_unique a b) (by decide)
  have z {b : ℕ → Part ℕ} (hb : IsBot b) {n : ℕ} (h : n ∈ b 0) : False := by
    simpa using hb (fun _ => Part.none) 0 n h
  have ha := not_above_of_descend_fixed (g := firstRecPhi) (fun f h => by
    have e : ∀ k, f k = Part.some 0 := fun k => by
      induction k with
      | zero => exact Part.eq_some_iff.2 (h 0 0 (Part.mem_some 0))
      | succ k ih =>
        exact Part.eq_some_iff.2 (h (k + 1) 0 (by show 0 ∈ f k; rw [ih]; exact Part.mem_some 0))
    funext k; cases k with
    | zero => exact (e 0).symm
    | succ k => exact (e k).trans (e (k + 1)).symm) fun _ _ _ a b => le_antisymm b a
  have hc := never_ceiling_of_no_top (g := firstRecPhi) t
  have hn : NeverClosesInOnFloor firstRecPhi := fun s hs _ b hb k => by
    have lb : (fun i => if i = 0 then Part.some 0 else Part.none : ℕ → Part ℕ) ∈
        lowerBounds (s '' Set.Ici 1) := by
      rintro _ ⟨n, hn, rfl⟩ i j hj
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
      rw [show s (n + 1) = firstRecPhi (s n) from hs n]
      by_cases hi : i = 0
      · subst hi; show j ∈ Part.some 0; simpa using hj
      · simp [hi] at hj
    exact z hb ((k 1).2 lb 0 0 (by simp))
  have hl : NeverLandsOnFloor firstRecPhi := fun x _ hb => z hb (Part.mem_some 0)
  exact ⟨by simp, by simpa using t,
    by simpa using selfOnly_iff.2 ⟨_, e.choose_spec.choose_spec.2.2.2.1.1⟩,
    by simpa using e.reachedFromBelow, by simpa using e, by simpa using ha.1, by simpa using ha.2,
    by simpa using hl, by simpa using hn, by simpa using hc.1, by simpa using hc.2⟩

/-! ### Doubling on ℤ_[2] and ℚ_[2], each in two orders -/

section Doubling

variable {R : Type*} [NormedRing R] [NormOneClass R]

private theorem dbl_norm_pow (h2 : ∀ x : R, ‖2 * x‖ = ‖x‖ / 2) (n : ℕ) :
    ‖(2 : R) ^ n‖ = (2⁻¹ : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', h2, ih, pow_succ]; ring

private theorem le_zero_of_tail {b : ℝ} (m : ℕ) (h : ∀ n, m ≤ n → b ≤ (2⁻¹ : ℝ) ^ n) : b ≤ 0 :=
  ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    (Filter.eventually_atTop.2 ⟨m, h⟩)

/- Both rows of doubling, from `‖2 * x‖ = ‖x‖ / 2` and `‖1‖ = 1`; the first order puts the smaller norm above. -/
private theorem dbl_rows (h2 : ∀ x : R, ‖2 * x‖ = ‖x‖ / 2) {b : Bool}
    (hb : (∃ x : R, ∀ y : R, ‖y‖ ≤ ‖x‖) ↔ b) :
    ChartRow (P := Preorder.lift fun x : R => OrderDual.toDual ‖x‖) (fun x : R => 2 * x)
      b true true true true false false true true true false ∧
    ChartRow (P := Preorder.lift (‖·‖ : R → ℝ)) (fun x : R => 2 * x)
      true b true false false true true true false true true := by
  have z {x : R} (h : ‖x‖ ≤ ‖(0 : R)‖) : x = 0 := norm_le_zero_iff.1 (by simpa using h)
  have up {x : R} (h : ‖x‖ ≤ ‖2 * x‖) : x = 0 :=
    norm_le_zero_iff.1 (by rw [h2] at h; linarith [norm_nonneg x])
  have half (x : R) : ‖2 * x‖ ≤ ‖x‖ := by rw [h2]; linarith [norm_nonneg x]
  have back {x : R} (h : 2 * x = 0) : x = 0 :=
    norm_le_zero_iff.1 (by have := h2 x; rw [h, norm_zero] at this; linarith)
  have fix {x : R} (h : 2 * x = x) : x = 0 := up (by rw [h])
  have low (x : R) : ‖(0 : R)‖ ≤ ‖x‖ := by simp
  have ne (n : ℕ) : (2 : R) ^ n ≠ 0 := fun h => by
    have := dbl_norm_pow h2 n; rw [h, norm_zero] at this; exact (by positivity : (2⁻¹ : ℝ) ^ n ≠ 0) this.symm
  have tail (m : ℕ) {c : R} (h : ∀ n, m ≤ n → ‖c‖ ≤ ‖(2 : R) ^ n‖) : ‖c‖ ≤ ‖(0 : R)‖ := by
    rw [norm_zero]; exact le_zero_of_tail m fun n hn => by rw [← dbl_norm_pow h2]; exact h n hn
  have e : @StrictlyReachedFromBelow R (Preorder.lift fun x : R => OrderDual.toDual ‖x‖)
      (fun x : R => 2 * x) := by
    let _ : Preorder R := Preorder.lift fun x : R => OrderDual.toDual ‖x‖
    refine ⟨fun n => (2 : R) ^ n, 0, fun n => pow_succ' _ _, ⟨?_, fun c hc => ?_⟩, fun ⟨n, h⟩ => ne n h,
      ⟨mul_zero 2, fun x hx => ?_⟩, fun m n h => ?_⟩
    · rintro _ ⟨n, rfl⟩; exact low _
    · exact tail 0 fun n _ => hc ⟨n, rfl⟩
    · rw [fix hx]
    · show ‖(2 : R) ^ n‖ ≤ ‖(2 : R) ^ m‖
      rw [dbl_norm_pow h2, dbl_norm_pow h2]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  constructor
  · let _ : Preorder R := Preorder.lift fun x : R => OrderDual.toDual ‖x‖
    have t1 {x : R} (h : IsTop x) : x = 0 := z (h 0)
    refine row_of_ceiling_reached (g := fun x : R => 2 * x) half (fun x h => ?_) (fun x hx c a _ => ?_)
      e.reachedFromBelow (fun x hx h => hx (by rw [back (t1 h)]; exact low))
      (fun y h => Or.inl (by rw [fix h]; exact low)) (fun x y a b => (t1 a).trans (t1 b).symm) hb
      (by simpa using e)
    · rw [up (show ‖x‖ ≤ ‖2 * x‖ from h), mul_zero]
    · obtain rfl := fix hx; exact z a
  · let _ : Preorder R := Preorder.lift (‖·‖ : R → ℝ)
    have b1 {x : R} (h : IsBot x) : x = 0 := z (h 0)
    have e' : StrictlyReachedFromAbove (fun x : R => 2 * x) := e
    have a' : ReachedFromAbove (fun x : R => 2 * x) := e'.reachedFromBelow
    have nb : ¬ ReachedFromBelow (fun x : R => 2 * x) := not_reachedFromBelow_of_climb_fixed
      (fun x h => by rw [up (show ‖x‖ ≤ ‖2 * x‖ from h), mul_zero])
      (fun x hx c a _ => by obtain rfl := fix hx; exact z a)
    have hc := never_ceiling_of_map_le (g := fun x : R => 2 * x) half
    have hl : NeverLandsOnFloor (fun x : R => 2 * x) := fun x hx h => hx (by rw [back (b1 h)]; exact low)
    have hn : ¬ NeverClosesInOnFloor (fun x : R => 2 * x) := fun k =>
      k (fun n => 2 ^ n) (fun n => pow_succ' _ _) (fun h => ne 0 (b1 h)) 0 low
        fun m => ⟨fun _ _ => low _, fun c hc => tail m fun n h => hc ⟨n, h, rfl⟩⟩
    exact ⟨by simpa using ⟨0, low⟩, hb, by simpa using selfOnly_iff.2 ⟨0, mul_zero 2⟩, by simpa using nb,
      by simpa using fun k : StrictlyReachedFromBelow (fun x : R => 2 * x) => nb k.reachedFromBelow,
      by simpa using a', by simpa using e', by simpa using hl,
      by simpa using hn, by simpa using hc.1, by simpa using hc.2⟩

end Doubling

private theorem q2_dbl_norm (x : ℚ_[2]) : ‖2 * x‖ = ‖x‖ / 2 := by
  rw [norm_mul, show ‖(2 : ℚ_[2])‖ = 2⁻¹ by simpa using (Padic.norm_p (p := 2))]; ring
private theorem z2_dbl_norm (x : ℤ_[2]) : ‖2 * x‖ = ‖x‖ / 2 := by
  rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_mul]; exact q2_dbl_norm x
private theorem z2_has_max : (∃ x : ℤ_[2], ∀ y : ℤ_[2], ‖y‖ ≤ ‖x‖) ↔ true := by
  simpa using ⟨(1 : ℤ_[2]), fun y => by rw [norm_one]; exact PadicInt.norm_le_one y⟩
private theorem q2_no_max : (∃ x : ℚ_[2], ∀ y : ℚ_[2], ‖y‖ ≤ ‖x‖) ↔ false := by
  suffices ¬ ∃ x : ℚ_[2], ∀ y : ℚ_[2], ‖y‖ ≤ ‖x‖ by simpa using this
  rintro ⟨x, h⟩
  obtain ⟨y, hy⟩ := NormedField.exists_lt_norm ℚ_[2] ‖x‖
  exact (h y).not_gt hy
private theorem z2_val_order : (Preorder.lift q2Val : Preorder ℤ_[2]) =
    Preorder.lift fun x : ℤ_[2] => OrderDual.toDual ‖x‖ :=
  Preorder.ext fun x y => z2_two_views.2.2.1 x y

/-- `Statement:` ℤ_[2] by valuation (`q2Val`; larger valuation above), `z ↦ 2 * z`: both roles from below
    filled, and a run closes in on the ceiling, 0 of ℤ_[2]. -/
theorem z2_double_valuation_row :
    ChartRow (P := Preorder.lift q2Val) (fun z : ℤ_[2] => 2 * z) (floor := true) (ceiling := true)
      (selfLoop := true) (below := true) (belowStrict := true) (above := false) (aboveStrict := false)
      (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := false) ∧
    ¬ @IsBot ℤ_[2] (Preorder.lift q2Val).toLE 0 ∧ @IsTop ℤ_[2] (Preorder.lift q2Val).toLE 0 := by
  refine ⟨?_, fun h => ?_, z2_two_views.2.1⟩
  · rw [z2_val_order]; exact (dbl_rows z2_dbl_norm z2_has_max).1
  · exact absurd ((z2_two_views.2.2.1 _ _).1 (h 1)) (by simp)

/-- `Statement:` ℤ_[2] by norm, the same map: both roles from above filled, and a run closes in on the
    floor, the same 0 of ℤ_[2], without landing on it. -/
theorem z2_double_norm_row :
    ChartRow (P := Preorder.lift (‖·‖ : ℤ_[2] → ℝ)) (fun z : ℤ_[2] => 2 * z) (floor := true)
      (ceiling := true) (selfLoop := true) (below := false) (belowStrict := false) (above := true)
      (aboveStrict := true) (noLandFloor := true) (noCloseFloor := false) (noLandCeiling := true)
      (noCloseCeiling := true) ∧
    @IsBot ℤ_[2] (Preorder.lift (‖·‖ : ℤ_[2] → ℝ)).toLE 0 ∧
    ¬ @IsTop ℤ_[2] (Preorder.lift (‖·‖ : ℤ_[2] → ℝ)).toLE 0 :=
  ⟨(dbl_rows z2_dbl_norm z2_has_max).2, fun x => show ‖(0 : ℤ_[2])‖ ≤ ‖x‖ by simp,
    fun h => absurd (show ‖(1 : ℤ_[2])‖ ≤ ‖(0 : ℤ_[2])‖ from h 1) (by simp)⟩

/-- `Statement:` ℚ_[2] with the smaller norm above (larger valuation above), `z ↦ 2 * z`: no floor, so the
    floor columns hold with nothing to test; a run closes in on the ceiling, 0 of ℚ_[2]. -/
theorem q2_double_valuation_row :
    ChartRow (P := Preorder.lift fun x : ℚ_[2] => OrderDual.toDual ‖x‖) (fun z : ℚ_[2] => 2 * z)
      (floor := false) (ceiling := true) (selfLoop := true) (below := true) (belowStrict := true)
      (above := false) (aboveStrict := false) (noLandFloor := true) (noCloseFloor := true)
      (noLandCeiling := true) (noCloseCeiling := false) ∧
    ¬ @IsBot ℚ_[2] (Preorder.lift fun x : ℚ_[2] => OrderDual.toDual ‖x‖).toLE 0 ∧
    @IsTop ℚ_[2] (Preorder.lift fun x : ℚ_[2] => OrderDual.toDual ‖x‖).toLE 0 :=
  ⟨(dbl_rows q2_dbl_norm q2_no_max).1,
    fun h => absurd (show ‖(1 : ℚ_[2])‖ ≤ ‖(0 : ℚ_[2])‖ from h 1) (by simp),
    fun x => show ‖(0 : ℚ_[2])‖ ≤ ‖x‖ by simp⟩

/-- `Statement:` ℚ_[2] by norm, the same map: no ceiling, so the ceiling columns hold with nothing to
    test; a run closes in on the floor, the same 0 of ℚ_[2], without landing on it. -/
theorem q2_double_norm_row :
    ChartRow (P := Preorder.lift (‖·‖ : ℚ_[2] → ℝ)) (fun z : ℚ_[2] => 2 * z) (floor := true)
      (ceiling := false) (selfLoop := true) (below := false) (belowStrict := false) (above := true)
      (aboveStrict := true) (noLandFloor := true) (noCloseFloor := false) (noLandCeiling := true)
      (noCloseCeiling := true) ∧
    @IsBot ℚ_[2] (Preorder.lift (‖·‖ : ℚ_[2] → ℝ)).toLE 0 ∧
    ¬ @IsTop ℚ_[2] (Preorder.lift (‖·‖ : ℚ_[2] → ℝ)).toLE 0 :=
  ⟨(dbl_rows q2_dbl_norm q2_no_max).2, fun x => show ‖(0 : ℚ_[2])‖ ≤ ‖x‖ by simp,
    fun h => absurd (show ‖(1 : ℚ_[2])‖ ≤ ‖(0 : ℚ_[2])‖ from h 1) (by simp)⟩

/-- `Statement:` one run and one point in two orders: along `2 ^ n` in ℤ_[2], 0 of ℤ_[2] is no stage; by
    norm it is least and the greatest lower bound of every tail; by valuation (`q2Val`) it is greatest and
    the least upper bound of every tail. -/
theorem z2_double_run_zero_two_orders :
    (∀ n : ℕ, (2 : ℤ_[2]) ^ n ≠ 0) ∧
    (@IsBot ℤ_[2] (Preorder.lift (‖·‖ : ℤ_[2] → ℝ)).toLE 0 ∧
      ∀ m : ℕ, @IsGLB ℤ_[2] (Preorder.lift (‖·‖ : ℤ_[2] → ℝ)).toLE ((fun n => 2 ^ n) '' Set.Ici m) 0) ∧
    (@IsTop ℤ_[2] (Preorder.lift q2Val).toLE 0 ∧
      ∀ m : ℕ, @IsLUB ℤ_[2] (Preorder.lift q2Val).toLE ((fun n => 2 ^ n) '' Set.Ici m) 0) := by
  have tail (m : ℕ) {c : ℤ_[2]} (h : ∀ n, m ≤ n → ‖c‖ ≤ ‖(2 : ℤ_[2]) ^ n‖) : ‖c‖ ≤ ‖(0 : ℤ_[2])‖ := by
    rw [norm_zero]
    exact le_zero_of_tail m fun n hn => by rw [← dbl_norm_pow z2_dbl_norm]; exact h n hn
  refine ⟨fun n => pow_ne_zero n two_ne_zero, ⟨z2_double_norm_row.2.1, fun m =>
      ⟨fun _ _ => z2_double_norm_row.2.1 _, fun c hc => tail m fun n h => hc ⟨n, h, rfl⟩⟩⟩,
    z2_two_views.2.1, fun m => ⟨fun _ _ => z2_two_views.2.1 _, fun c hc => ?_⟩⟩
  exact (z2_two_views.2.2.1 _ _).2 (tail m fun n h => (z2_two_views.2.2.1 _ _).1 (hc ⟨n, h, rfl⟩))

-- `Statement:` in the norm order on ℚ_[2], 0 is the greatest lower bound of every tail of a sequence
-- exactly when its norms come below every positive bound at arbitrarily late stages.
-- `Reading:` so in that order `NeverClosesInOnFloor` is a strong (`liminf`), non-uniform form of persistence
-- (sources: `ZeroParadox/Givens.md`, "The words elsewhere").
example (s : ℕ → ℚ_[2]) :
    (∀ m, @IsGLB ℚ_[2] (Preorder.lift (‖·‖ : ℚ_[2] → ℝ)).toLE (s '' Set.Ici m) 0) ↔
      ∀ ε > 0, ∀ m, ∃ n ≥ m, ‖s n‖ < ε := by
  constructor
  · intro h ε hε m
    by_contra! hn
    obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt ℚ_[2] hε
    have : ‖c‖ ≤ ‖(0 : ℚ_[2])‖ := (h m).2 (by rintro _ ⟨n, hm, rfl⟩; exact hc.le.trans (hn n hm))
    rw [norm_zero] at this; exact hc0.not_ge this
  · refine fun h m => ⟨fun x _ => show ‖(0 : ℚ_[2])‖ ≤ ‖x‖ by simp, fun c hc => ?_⟩
    show ‖c‖ ≤ ‖(0 : ℚ_[2])‖
    rw [norm_zero]; by_contra! hp
    obtain ⟨n, hm, hn⟩ := h _ hp m
    exact hn.not_ge (hc ⟨n, hm, rfl⟩)

/-! ### The 2-adic sphere, in two orders -/

private theorem sphere_double_le (z : Sphere) : sNorm (lmScale (2 : ℚ_[2]) two_ne_zero z) ≤ sNorm z := by
  induction z using OnePoint.rec with
  | infty => exact le_rfl
  | coe x =>
    rw [lm_scale_some]
    simp only [sNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
    rw [q2_dbl_norm]; linarith [norm_nonneg x]
private theorem sphere_double_fixed (z : Sphere)
    (h : sNorm z ≤ sNorm (lmScale (2 : ℚ_[2]) two_ne_zero z)) :
    lmScale (2 : ℚ_[2]) two_ne_zero z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    rw [lm_scale_some] at h ⊢
    simp only [sNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm] at h
    rw [q2_dbl_norm] at h
    rw [norm_le_zero_iff.1 (show ‖x‖ ≤ 0 by linarith [norm_nonneg x]), mul_zero]
private theorem sphere_end_unique {x z : Sphere} (h : x = ((0 : ℚ_[2]) : Sphere) ∨ x = OnePoint.infty)
    (a : sNorm x ≤ sNorm z) (b : sNorm z ≤ sNorm x) : z = x := by
  rcases h with rfl | rfl
  · exact lm_sphN_zero_min.2 z b
  · exact lm_sphV_infty_min.2 z a

/-- `Statement:` the 2-adic sphere `OnePoint ℚ_[2]` in the order `lmSphV` (∞ of the sphere least, 0 of
    ℚ_[2] greatest), doubling: the relative role from below filled and the strict one not; a run closes in
    on the ceiling. -/
theorem sphere_double_row :
    ChartRow (P := lmSphV) (lmScale (2 : ℚ_[2]) two_ne_zero) (floor := true) (ceiling := true)
      (selfLoop := true) (below := true) (belowStrict := false) (above := false) (aboveStrict := false)
      (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true) (noCloseCeiling := false) ∧
    ¬ @IsBot Sphere lmSphV.toLE ((0 : ℚ_[2]) : Sphere) ∧
    @IsTop Sphere lmSphV.toLE ((0 : ℚ_[2]) : Sphere) := by
  let _ : Preorder Sphere := lmSphV
  have t0 : IsTop ((0 : ℚ_[2]) : Sphere) := fun x => lm_sphN_zero_min.1 x
  have t1 {x : Sphere} (h : IsTop x) : x = ((0 : ℚ_[2]) : Sphere) :=
    lm_sphN_zero_min.2 x (show sNorm x ≤ sNorm ((0 : ℚ_[2]) : Sphere) from h ((0 : ℚ_[2]) : Sphere))
  have fixed {x : Sphere} (h : lmScale (2 : ℚ_[2]) two_ne_zero x = x) :=
    (lm_scale_fixed_iff _ _ (by norm_num) x).1 h
  have ns : ¬ StrictlyReachedFromBelow (lmScale (2 : ℚ_[2]) two_ne_zero) :=
    fun ⟨s, c, _, p⟩ => (lm_sphere_pinnedLimit_empty _ _ s c).1 p
  refine ⟨row_of_ceiling_reached sphere_double_le sphere_double_fixed
    (fun x hx z a b => sphere_end_unique (fixed hx) b a)
    ⟨_, _, (lm_sphere_dbl_pinnedLimitAbove 1 one_ne_zero).1, (lm_sphere_dbl_pinnedLimitAbove 1 one_ne_zero).2.1⟩
    (fun x hx h => hx ?_) (fun y h => ?_) (fun x y a b => (t1 a).trans (t1 b).symm)
    (by simpa using ⟨_, lm_sphV_infty_min.1⟩) (by simpa using ns),
    fun h => OnePoint.coe_ne_infty _ (lm_sphV_infty_min.2 _ (h _)), t0⟩
  · have k := lm_scale_cancel (2⁻¹ : ℚ_[2]) 2 (inv_ne_zero two_ne_zero) two_ne_zero
      (inv_mul_cancel₀ two_ne_zero) x
    rw [t1 h, lm_scale_some, mul_zero] at k; rw [← k]; exact t0
  · rcases fixed h with rfl | rfl
    · exact Or.inl t0
    · exact Or.inr lm_sphV_infty_min.2

/-- `Statement:` the 2-adic sphere in the order `lmSphN` (0 of ℚ_[2] least, ∞ of the sphere greatest),
    halving: the row of `sphere_double_row`, with 0 of ℚ_[2] now the floor. -/
theorem sphere_halve_row :
    ChartRow (P := lmSphN) (lmScale (2⁻¹ : ℚ_[2]) (inv_ne_zero two_ne_zero)) (floor := true)
      (ceiling := true) (selfLoop := true) (below := true) (belowStrict := false) (above := false)
      (aboveStrict := false) (noLandFloor := true) (noCloseFloor := true) (noLandCeiling := true)
      (noCloseCeiling := false) ∧
    @IsBot Sphere lmSphN.toLE ((0 : ℚ_[2]) : Sphere) ∧
    ¬ @IsTop Sphere lmSphN.toLE ((0 : ℚ_[2]) : Sphere) := by
  let _ : Preorder Sphere := lmSphN
  have t0 : IsTop (OnePoint.infty : Sphere) := fun x => lm_sphV_infty_min.1 x
  have t1 {x : Sphere} (h : IsTop x) : x = OnePoint.infty :=
    lm_sphV_infty_min.2 x (show sNorm OnePoint.infty ≤ sNorm x from h OnePoint.infty)
  have k (x : Sphere) := lm_scale_cancel (2 : ℚ_[2]) 2⁻¹ two_ne_zero (inv_ne_zero two_ne_zero)
    (mul_inv_cancel₀ two_ne_zero) x
  have fixed {x : Sphere} (h : lmScale (2⁻¹ : ℚ_[2]) (inv_ne_zero two_ne_zero) x = x) :=
    (lm_scale_fixed_iff _ _ (by norm_num) x).1 h
  have ns : ¬ StrictlyReachedFromBelow (lmScale (2⁻¹ : ℚ_[2]) (inv_ne_zero two_ne_zero)) :=
    fun ⟨s, c, _, p⟩ => (lm_sphere_pinnedLimit_empty _ _ s c).2 p
  refine ⟨row_of_ceiling_reached (fun x => ?_) (fun x h => ?_)
    (fun x hx z a b => sphere_end_unique (fixed hx) a b)
    ⟨_, _, (lm_sphere_hlv_pinnedLimitAbove 1 one_ne_zero).1, (lm_sphere_hlv_pinnedLimitAbove 1 one_ne_zero).2.1⟩
    (fun x hx h => hx ?_) (fun y h => ?_) (fun x y a b => (t1 a).trans (t1 b).symm)
    (by simpa using ⟨_, lm_sphN_zero_min.1⟩) (by simpa using ns),
    lm_sphN_zero_min.1, fun h => OnePoint.infty_ne_coe _ (lm_sphN_zero_min.2 _ (h _))⟩
  · have := sphere_double_le (lmScale (2⁻¹ : ℚ_[2]) (inv_ne_zero two_ne_zero) x)
    rw [k] at this; exact this
  · have := sphere_double_fixed (lmScale (2⁻¹ : ℚ_[2]) (inv_ne_zero two_ne_zero) x) (by rw [k]; exact h)
    rw [k] at this; exact this.symm
  · have := k x; rw [t1 h] at this; rw [← this]; exact t0
  · rcases fixed h with rfl | rfl
    · exact Or.inr lm_sphN_zero_min.2
    · exact Or.inl t0

/-! ### Controls -/

/-- `Statement:` CONTROL: truncated `n ↦ n - 1` on ℕ steps from 1 to the least point 0 of ℕ, so
    `NeverLandsOnFloor` can fail. -/
theorem control_lands_on_floor : ¬ NeverLandsOnFloor (fun n : ℕ => n - 1) := fun h =>
  h 1 (fun k => absurd (k 0) (by decide)) fun n => Nat.zero_le n

/-- `Statement:` CONTROL: landing does not give closing in: on `Fin 3` the map 0 ↦ 1, 1 ↦ 1, 2 ↦ 0 lands
    on the least point 0 of `Fin 3` from 2, and no run from off it closes in on it. -/
theorem control_lands_without_closing_in :
    ¬ NeverLandsOnFloor (![1, 1, 0] : Fin 3 → Fin 3) ∧
      NeverClosesInOnFloor (![1, 1, 0] : Fin 3 → Fin 3) := by
  refine ⟨fun h => h 2 (fun k => absurd (k 0) (by decide)) fun n => Fin.zero_le n,
    fun s hs _ b hb k => ?_⟩
  have two : ∀ x : Fin 3, (![1, 1, 0] : Fin 3 → Fin 3) ((![1, 1, 0] : Fin 3 → Fin 3) x) = 1 := by decide
  have h1 : (1 : Fin 3) ≤ b := (k 2).2 (by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by have : 2 ≤ n := hn; omega⟩
    rw [show s (n + 1 + 1) = _ from hs (n + 1), show s (n + 1) = _ from hs n]
    exact (two (s n)).ge)
  exact absurd (h1.trans (hb 0)) (by decide)

end RoleTable

/-! ### Reached only from itself: the self-loop column, read in the reversed motion
Already proved elsewhere: for a one-to-one map the two readings agree at every point
(`Motion.reverse_ofFun_of_injective`), and the reversed motion is again a map iff the map is one-to-one
and onto (`Motion.reverse_ofFun_isFun_iff_bijective`), both in `ZeroParadox/Die.lean`. -/

section ReachedOnlyFromItself

/-- `Statement:` for a map, a point reached only from itself steps to itself only. One way: the constant
    map after `bool_const_true_row` is the control. -/
theorem selfOnlyAt_of_reverse_ofFun {α : Type*} {g : α → α} {y : α}
    (h : (Motion.ofFun g).reverse.SelfOnlyAt y) : (Motion.ofFun g).SelfOnlyAt y :=
  (Motion.selfOnlyAt_ofFun_iff g y).2 h.1.symm

/-- `Statement:` CONTROL: for a relation that is not a map this fails. In the reverse of the constant map
    at `true` on `Bool`, `true` is reached only from itself, and no point steps to itself only. -/
theorem reverse_const_true_control :
    let M := (Motion.ofFun fun _ : Bool => true).reverse
    (∃ y, M.reverse.SelfOnlyAt y) ∧ ¬ ∃ y, M.SelfOnlyAt y := by
  refine ⟨⟨true, (Motion.selfOnlyAt_ofFun_iff (fun _ : Bool => true) true).2 rfl⟩, ?_⟩
  rintro ⟨y, h, k⟩
  exact Bool.noConfusion ((k true h).trans (k false h).symm)

/-- `Statement:` in a partial order, a least point is reached only from itself iff it is fixed and `g`
    never lands on a least point from off one; both directions. -/
theorem floor_reachedOnlyFromItself_iff {α : Type*} [PartialOrder α] {g : α → α} :
    (∃ b, IsBot b ∧ (Motion.ofFun g).reverse.SelfOnlyAt b) ↔
      (∃ b, IsBot b ∧ g b = b) ∧ NeverLandsOnFloor g := by
  constructor
  · rintro ⟨b, hb, h, k⟩
    refine ⟨⟨b, hb, h.symm⟩, fun x hx hg => hx ?_⟩
    rw [k x (le_antisymm (hb _) (hg b))]; exact hb
  · rintro ⟨⟨b, hb, e⟩, h⟩
    refine ⟨b, hb, e.symm, fun x (hx : b = g x) => ?_⟩
    by_contra hne
    exact h x (fun k => hne (le_antisymm (k b) (hb x))) (hx ▸ hb)

/-- `Statement:` the other end, for a greatest point: `floor_reachedOnlyFromItself_iff` in the dual order. -/
theorem ceiling_reachedOnlyFromItself_iff {α : Type*} [PartialOrder α] {g : α → α} :
    (∃ t, IsTop t ∧ (Motion.ofFun g).reverse.SelfOnlyAt t) ↔
      (∃ t, IsTop t ∧ g t = t) ∧ NeverLandsOnCeiling g :=
  floor_reachedOnlyFromItself_iff (α := αᵒᵈ) (g := OrderDual.toDual ∘ g ∘ OrderDual.ofDual)

/-- `Statement:` CONTROL: a preorder is not enough. With each point of `Bool` below the other, the
    constant map at `false` fixes a least point and never lands on one from off one, and no point is reached
    only from itself. -/
theorem floor_reachedOnlyFromItself_preorder_control : ∃ P : Preorder Bool,
    (∃ b, @IsBot Bool P.toLE b ∧ (fun _ => false) b = b) ∧
      NeverLandsOnFloor (P := P) (fun _ => false) ∧
      ¬ ∃ b, (Motion.ofFun fun _ : Bool => false).reverse.SelfOnlyAt b := by
  refine ⟨Preorder.lift fun _ => (), ⟨false, fun _ => le_refl (), rfl⟩,
    fun x hx => (hx fun _ => le_refl ()).elim, ?_⟩
  rintro ⟨y, h, k⟩
  exact Bool.noConfusion ((k true h).trans (k false h).symm)

open NNReal in
/-- `Statement:` reversing the motion is not exchanging the two ends of the order (`ChartRow.dual`). On
    `ℝ≥0` the reverse of halving is doubling; halving fills the strict role from above, and doubling fills
    no role from below and none from above. -/
theorem halving_reverse_no_limit_role :
    (∀ x y : ℝ≥0, (Motion.ofFun fun x : ℝ≥0 => x / 2).reverse.step x y ↔ y = 2 * x) ∧
      StrictlyReachedFromAbove (fun x : ℝ≥0 => x / 2) ∧
      ¬ ReachedFromBelow (fun x : ℝ≥0 => 2 * x) ∧ ¬ ReachedFromAbove (fun x : ℝ≥0 => 2 * x) := by
  have fix {x : ℝ≥0} (h : 2 * x = x) : x = 0 := by
    have h' := congrArg NNReal.toReal h; push_cast at h'; exact NNReal.eq (by push_cast; linarith)
  have fix' {x : ℝ≥0} (h : x / 2 = x) : x = 0 := by
    have h' := congrArg NNReal.toReal h; push_cast at h'; exact NNReal.eq (by push_cast; linarith)
  refine ⟨fun x y => ?_, ⟨fun n => OrderDual.toDual ((1 / 2 : ℝ≥0) ^ n), OrderDual.toDual 0,
    fun n => ?_, ⟨?_, fun b hb => ?_⟩, ?_, ⟨?_, fun x hx => ?_⟩, fun m n h => ?_⟩, ?_, ?_⟩
  · show x = y / 2 ↔ y = 2 * x
    rw [eq_div_iff two_ne_zero, mul_comm, eq_comm]
  · show (1 / 2 : ℝ≥0) ^ (n + 1) = (1 / 2) ^ n / 2
    rw [pow_succ]; ring
  · rintro _ ⟨n, rfl⟩; exact zero_le (a := (1 / 2 : ℝ≥0) ^ n)
  · show OrderDual.ofDual b ≤ (0 : ℝ≥0)
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have : ((OrderDual.ofDual b : ℝ≥0) : ℝ) ≤ 0 := ge_of_tendsto' t fun n => by
      have k : OrderDual.ofDual b ≤ (1 / 2 : ℝ≥0) ^ n := hb ⟨n, rfl⟩
      exact_mod_cast k
    exact_mod_cast this
  · rintro ⟨n, h⟩; exact pow_ne_zero n (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) h
  · show (0 : ℝ≥0) / 2 = 0; simp
  · have : OrderDual.ofDual x = 0 := fix' hx
    show OrderDual.ofDual x ≤ (0 : ℝ≥0); rw [this]
  · show (1 / 2 : ℝ≥0) ^ n ≤ (1 / 2) ^ m
    have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    exact_mod_cast this
  · rintro ⟨s, c, _, l, n, q, _⟩
    have hc : c = 0 := fix q.1.1
    subst hc; exact n ⟨0, le_antisymm (l.1 ⟨0, rfl⟩) zero_le⟩
  · rintro ⟨s, c, hs, l, n, q, m⟩
    have hc : OrderDual.ofDual c = 0 := fix q.1.1
    have h1 : 2 * OrderDual.ofDual (s 0) ≤ OrderDual.ofDual (s 0) := by
      have a : OrderDual.ofDual (s 1) = 2 * OrderDual.ofDual (s 0) := hs 0
      have b : OrderDual.ofDual (s 1) ≤ OrderDual.ofDual (s 0) := m (Nat.zero_le 1)
      exact a ▸ b
    have h2 : OrderDual.ofDual (s 0) = 0 := by
      have k : 2 * ((OrderDual.ofDual (s 0) : ℝ≥0) : ℝ) ≤ (OrderDual.ofDual (s 0) : ℝ≥0) := by
        exact_mod_cast h1
      exact NNReal.eq (le_antisymm (by push_cast; linarith) (by simp))
    exact n ⟨0, (h2.trans hc.symm : OrderDual.ofDual (s 0) = OrderDual.ofDual c)⟩

end ReachedOnlyFromItself

end ZeroParadox

section PurityCheck
open ZeroParadox
#print axioms GDiscrete.reverse
#print axioms ChartRow.dual
#print axioms lm_not_corner
#print axioms lm_not_climb_not_loop
#print axioms lm_not_coverAtLanding
#print axioms lm_orbit_runClosure
#print axioms idUp_not_corner
#print axioms q2_double_covBy
#print axioms q2_GDiscrete
#print axioms q2_hlv_GDiscrete
#print axioms q2_not_GCoverAtLanding
#print axioms real_not_GDiscrete
#print axioms real_hlv_not_GDiscrete
#print axioms givens_log2_two_mul
#print axioms realExpView
#print axioms real_dbl_GDiscrete_expView
#print axioms q2_norm_image
#print axioms q2_norm_gap
#print axioms real_norm_image
#print axioms real_norm_dense
#print axioms realExpView_mem_log2Band
#print axioms log2Band_two_charts
#print axioms real_not_every_point_centre
#print axioms real_log2Band_has_middle
#print axioms real_hlv_returnToStart
#print axioms machine_GDiscrete
#print axioms machine_GCoverAtLanding
#print axioms ordinal_GDiscrete
#print axioms ordinal_GCoverAtLanding
#print axioms ordinal_tower_not_discrete
#print axioms upAndOver_GDiscrete
#print axioms upAndOver_GCoverAtLanding
#print axioms unit_not_GDiscrete
#print axioms sph_lt_iff
#print axioms q2_zero_not_firstStep
#print axioms real_GConnected
#print axioms q2_not_GConnected
#print axioms q2_not_GJoined
#print axioms givens_two_charts
#print axioms two_charts_snap
#print axioms no_homeo_sphere_real
#print axioms no_homeoIso_dblQ2_dblReal
#print axioms strictIso_zero_to_infty
#print axioms const_infty_hom
#print axioms scale_sinkOf_infty
#print axioms scale_sinkOf_zero
#print axioms injHom_sinkOf
#print axioms scale_injHom_ends
#print axioms injHom_dblQ2_dblReal_exchange
#print axioms ScaleAnnulus
#print axioms scaleChart
#print axioms scale_radius
#print axioms zpow_shell_le_of
#print axioms scaleChart_bijective
#print axioms lmScale_scaleChart
#print axioms scaleChart_measurableEmbedding
#print axioms scaleChart_sinkOf
#print axioms upStrict_of_sinks
#print axioms exists_borel_strictIso_scale
#print axioms exists_borel_strictIso_dbl
#print axioms dblQ2_dblReal_borel_not_homeo
#print axioms q2_GMinMax
#print axioms q2_hlv_GMinMax
#print axioms real_GMinMax_infty
#print axioms real_not_GMinMax_zero
#print axioms real_hlv_GMinMax_zero
#print axioms ordinal_no_selfOnly
#print axioms const_GMinMax
#print axioms const_no_limit_partner
#print axioms q2_not_climb
#print axioms real_not_climb
#print axioms machine_not_corner
#print axioms ordinal_GClimbNotLoop
#print axioms upAndOver_GClimbNotLoop
#print axioms arcS_zero
#print axioms arcS_succ
#print axioms q2_arc_returnToStart
#print axioms real_dbl_no_return_zero
#print axioms ordinal_tower_no_return
#print axioms machine_leavesByRun
#print axioms ordinal_leavesByRun
#print axioms slot_leavesByRun
#print axioms q2Val_double
#print axioms z2_GCoincidence
#print axioms no_doubling_valuation_field
#print axioms field_no_GCoincidence
#print axioms doubling_counter_pow
#print axioms doubling_counter_zero
#print axioms doubling_counter_iff
#print axioms doubling_counter_iff_isHausdorff
#print axioms doubling_counter_two_ne_zero_not_isUnit
#print axioms no_doubling_valuation_field_any
#print axioms field_no_GCoincidence_any
#print axioms valuation_two_zpow_mul
#print axioms fieldLine_decomp
#print axioms fieldLineLabel_zpow_mul
#print axioms fieldLine_same_iff
#print axioms norm_fieldLineLabel
#print axioms fieldLineLabel_of_norm_one
#print axioms fieldLines_one_three_disjoint
#print axioms fieldLine_two_ends
#print axioms given_then_fixed_destination
#print axioms fixed_destination_two_charts
#print axioms slot_occurrence_ae
#print axioms q2_not_leavesByRun_zero
#print axioms givens_norm_two_zpow
#print axioms givens_valuation_two
#print axioms dblQ2
#print axioms hlvQ2
#print axioms dblReal
#print axioms hlvReal
#print axioms realSphNorm
#print axioms lmRealN
#print axioms GDiscrete
#print axioms GCoverAtLanding
#print axioms GConnected
#print axioms GJoined
#print axioms GMinMax
#print axioms GClimbNotLoop
#print axioms GReturnToStart
#print axioms GLeavesByRun
#print axioms GCoincidence
#print axioms GTwoCharts
#print axioms q2ValHom
#print axioms fieldLineLabel
#print axioms NeverLandsOnFloor
#print axioms NeverClosesInOnFloor
#print axioms NeverLandsOnCeiling
#print axioms NeverClosesInOnCeiling
#print axioms ChartRow
#print axioms never_ceiling_of_no_top
#print axioms never_floor_of_le_map
#print axioms never_ceiling_of_map_le
#print axioms selfOnly_iff
#print axioms not_reachedFromBelow_of_climb_fixed
#print axioms not_above_of_descend_fixed
#print axioms closesInOnCeiling_of_reached
#print axioms row_of_no_fixed
#print axioms row_of_ceiling_reached
#print axioms int_succ_row
#print axioms nat_succ_row
#print axioms ordinal_succ_row
#print axioms ordinal_opow_row
#print axioms ninf_top_of_fixed
#print axioms ninf_top_of_succ
#print axioms ninf_succ_row
#print axioms bool_const_true_row
#print axioms computation_think_row
#print axioms firstRecPhi_row
#print axioms dbl_norm_pow
#print axioms le_zero_of_tail
#print axioms dbl_rows
#print axioms q2_dbl_norm
#print axioms z2_dbl_norm
#print axioms z2_has_max
#print axioms q2_no_max
#print axioms z2_val_order
#print axioms z2_double_valuation_row
#print axioms z2_double_norm_row
#print axioms q2_double_valuation_row
#print axioms q2_double_norm_row
#print axioms z2_double_run_zero_two_orders
#print axioms sphere_double_le
#print axioms sphere_double_fixed
#print axioms sphere_end_unique
#print axioms sphere_double_row
#print axioms sphere_halve_row
#print axioms control_lands_on_floor
#print axioms control_lands_without_closing_in
#print axioms selfOnlyAt_of_reverse_ofFun
#print axioms reverse_const_true_control
#print axioms floor_reachedOnlyFromItself_iff
#print axioms ceiling_reachedOnlyFromItself_iff
#print axioms floor_reachedOnlyFromItself_preorder_control
#print axioms halving_reverse_no_limit_role
end PurityCheck
