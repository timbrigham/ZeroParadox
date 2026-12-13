-- the line of closed balls about 0 of `ℚ_[2]`, indexed by `ℤ`, its covers, its two ends, the radius chart, scaling and translation.
import ZeroParadox.Valuation.PoleCornersBridge
import ZeroParadox.Valuation.TopFunctor
import ZeroParadox.Valuation.InversionValuation
import ZeroParadox.Reals.OrderedField
import Mathlib.Data.Int.Log
import Mathlib.Data.ENNReal.Inv
import Mathlib.Topology.Path
import Mathlib.Topology.DerivedSet
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# The line of closed balls about 0 of `ℚ_[2]`: a cover at every vertex, none at either end

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`ballLine n`, the closed ball of radius `2^(-n)` about 0 of `ℚ_[2]`, `n : ℤ`. § I: membership is the valuation. § II: shells,
the arc, inversion. § III: covers at vertices, none at the ends. § IV: radii in `ℝ≥0∞`, a path with no cover, read back onto
vertices. § V: radii isolated, accumulating at 0, ⊤. § VI: scaling shifts the index; translation fixes a vertex iff the step lies in it.
-/

namespace ZeroParadox

/-! ### § I. The line: one closed ball per integer, membership read off the valuation

Standard object, not built here: the vertices correspond to those of the apartment between the ends
0 and ∞ of the Bruhat–Tits tree of ℚ₂ (Serre, *Trees*, II.1; Casselman, *The Bruhat–Tits tree of
SL(2)*, §7; the rooted tree of balls of ℤ₂ is `ZeroParadox/Valuation/PadicTree.lean`). -/

/-- `Statement:` vertex `n`: the closed ball of radius `2 ^ (-n)` about 0 of `ℚ_[2]`. -/
noncomputable def ballLine (n : ℤ) : Set ℚ_[2] := Metric.closedBall (0 : ℚ_[2]) ((2 : ℝ) ^ (-n))

-- Statement: at `n : ℕ` it is the ball tower `q2Ball n` (`ZeroParadox/Valuation/TopFunctor.lean`).
example (n : ℕ) : ballLine n = q2Ball n := rfl

/-- `Statement:` a nonzero `x` lies in `ballLine n` iff `n ≤ x.valuation`. The `ℕ`-indexed sibling on
    `ℤ_[2]` is Mathlib's `PadicInt.norm_le_pow_iff_le_valuation`. -/
theorem mem_ballLine_iff_le_valuation {x : ℚ_[2]} (hx : x ≠ 0) (n : ℤ) :
    x ∈ ballLine n ↔ n ≤ x.valuation := by
  rw [ballLine, Metric.mem_closedBall, dist_zero_right, Padic.norm_eq_zpow_neg_valuation hx]
  push_cast
  rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  omega

/-- `Statement:` `ballLine` is strictly antitone: a larger index gives a strictly smaller ball. -/
theorem ballLine_strictAnti : StrictAnti ballLine := by
  intro a b hab
  have h2 : ∀ k : ℤ, (2 : ℚ_[2]) ^ k ≠ 0 := fun k => zpow_ne_zero _ two_ne_zero
  have hv : ∀ k : ℤ, ((2 : ℚ_[2]) ^ k).valuation = k := fun k => by
    rw [Padic.valuation_zpow, (by simp : (2 : ℚ_[2]).valuation = 1), mul_one]
  refine ⟨Metric.closedBall_subset_closedBall
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)), fun h => ?_⟩
  have := (mem_ballLine_iff_le_valuation (h2 a) b).1
    (h ((mem_ballLine_iff_le_valuation (h2 a) a).2 (hv a).ge))
  rw [hv] at this
  omega

-- Statement: the balls meet in `{0}`, by `fB_bottom_is_limit` on the `ℕ` half.
example : (⋂ n : ℤ, ballLine n) = {0} := by
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · rw [← fB_bottom_is_limit]
    exact Set.mem_iInter.2 fun n : ℕ => Set.mem_iInter.1 hx (n : ℤ)
  · rintro x rfl
    exact Set.mem_iInter.2 fun n => Metric.mem_closedBall_self (by positivity)

/-- `Statement:` the balls cover `ℚ_[2]`. -/
theorem iUnion_ballLine : (⋃ n : ℤ, ballLine n) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  by_cases hx : x = 0
  · exact ⟨0, hx ▸ Metric.mem_closedBall_self (by positivity)⟩
  · exact ⟨x.valuation, (mem_ballLine_iff_le_valuation hx _).2 le_rfl⟩

/-! ### § II. Shells, the arc's stages, and inversion -/

/-- `Statement:` the shell `ballLine n \ ballLine (n + 1)` is the set of nonzero points of valuation
    `n`. -/
theorem mem_ballLine_shell_iff (x : ℚ_[2]) (n : ℤ) :
    x ∈ ballLine n \ ballLine (n + 1) ↔ x ≠ 0 ∧ x.valuation = n := by
  by_cases hx : x = 0
  · subst hx
    simp only [Set.mem_diff, ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_not]
    exact fun _ => Metric.mem_closedBall_self (by positivity)
  · rw [Set.mem_diff, mem_ballLine_iff_le_valuation hx, mem_ballLine_iff_le_valuation hx]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hx, by omega⟩
    · rintro ⟨-, h⟩; omega

/-- `Statement:` the `cnfToZp2` image of `towerNONote (n + 1)`, read in `ℚ_[2]`, lies in the shell at
    vertex `n + 1`. -/
theorem arc_walks_ballLine (n : ℕ) :
    ((cnfToZp2 (towerNONote (n + 1)) : ℤ_[2]) : ℚ_[2]) ∈
      ballLine ((n : ℤ) + 1) \ ballLine ((n : ℤ) + 1 + 1) := by
  have hstage : cnfToZp2 (towerNONote (n + 1)) = (2 : ℤ_[2]) ^ (n + 1) := by
    rw [towerNONote_succ_eq, cnfToZp2_omegaPowNote, towerImageStep, cnfToZp2_tower_valuation]
  have hc : (((2 : ℤ_[2]) ^ (n + 1) : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ ((n : ℤ) + 1) := by
    rw [PadicInt.coe_pow]; norm_cast
  rw [hstage, hc, mem_ballLine_shell_iff]
  exact ⟨zpow_ne_zero _ two_ne_zero,
    by rw [Padic.valuation_zpow, (by simp : (2 : ℚ_[2]).valuation = 1), mul_one]⟩

-- Statement: stage 0 is 0 of `ℚ_[2]` (`snap_arc_z2_loop`), which lies in every vertex.
example (n : ℤ) : ((cnfToZp2 (towerNONote 0) : ℤ_[2]) : ℚ_[2]) ∈ ballLine n := by
  rw [snap_arc_z2_loop.1, PadicInt.coe_zero]
  exact Metric.mem_closedBall_self (by positivity)

/-- `Statement:` `x ↦ x⁻¹` maps the shell at `n` onto the shell at `-n`. The sublevel form is
    `inversion_reverses_filtration`. -/
theorem ballLine_inv_shell (n : ℤ) :
    (fun x : ℚ_[2] => x⁻¹) '' (ballLine n \ ballLine (n + 1)) =
      ballLine (-n) \ ballLine (-n + 1) := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ballLine_shell_iff] at hx ⊢
    exact ⟨inv_ne_zero hx.1, by rw [Padic.valuation_inv, hx.2]⟩
  · intro hy
    rw [mem_ballLine_shell_iff] at hy
    refine ⟨y⁻¹, ?_, inv_inv y⟩
    rw [mem_ballLine_shell_iff]
    exact ⟨inv_ne_zero hy.1, by rw [Padic.valuation_inv, hy.2, neg_neg]⟩

-- Statement: in `ℚ_[2]` inversion fixes 0 (`inv_zero`).
example : (0 : ℚ_[2])⁻¹ = 0 := inv_zero

-- Statement: `n ↦ -n` reverses inclusion of vertices.
example (a b : ℤ) : ballLine a ⊆ ballLine b ↔ ballLine (-b) ⊆ ballLine (-a) := by
  change ballLine a ≤ ballLine b ↔ ballLine (-b) ≤ ballLine (-a)
  rw [ballLine_strictAnti.le_iff_ge, ballLine_strictAnti.le_iff_ge]; omega

/-! ### § III. Covers at every vertex; none leaving either end -/

/-- `Statement:` in the vertex set `Set.range ballLine` under inclusion, `ballLine (n + 1)` is covered
    by `ballLine n`. -/
theorem ballLine_covBy (n : ℤ) :
    (⟨ballLine (n + 1), n + 1, rfl⟩ : Set.range ballLine) ⋖ ⟨ballLine n, n, rfl⟩ := by
  refine ⟨Subtype.mk_lt_mk.2 (ballLine_strictAnti (by omega)), ?_⟩
  rintro ⟨_, m, rfl⟩ h1 h2
  have h1' : ballLine (n + 1) < ballLine m := h1
  have h2' : ballLine m < ballLine n := h2
  rw [ballLine_strictAnti.lt_iff_gt] at h1' h2'
  omega

-- Statement: so every vertex has a first step (`HasFirstStep`).
example (n : ℤ) : HasFirstStep (⟨ballLine n, n, rfl⟩ : Set.range ballLine) :=
  ⟨_, by simpa using ballLine_covBy (n - 1)⟩

-- Statement: the vertex set is order-isomorphic to `ℤᵒᵈ` (Mathlib's `StrictMono.orderIso`).
noncomputable example : ℤᵒᵈ ≃o Set.range (ballLine ∘ OrderDual.ofDual) :=
  StrictMono.orderIso _ ballLine_strictAnti.dual_left

/-- `Statement:` in `WithBot (WithTop ℤ)`, the line with both ends adjoined, ⊥ has no first step. -/
theorem end_bot_no_first_step : ¬ HasFirstStep (⊥ : WithBot (WithTop ℤ)) := by
  rintro ⟨a, ha⟩
  induction a using WithBot.recBotCoe with
  | bot => exact lt_irrefl _ ha.1
  | coe b => exact not_isMin b (WithBot.bot_covBy_coe.1 ha)

/-- `Statement:` in `WithBot (WithTop ℤ)`, nothing is covered by ⊤. -/
theorem end_top_covers_nothing : ¬ ∃ b : WithBot (WithTop ℤ), b ⋖ ⊤ := by
  rintro ⟨b, hb⟩
  induction b using WithBot.recBotCoe with
  | bot => exact end_bot_no_first_step ⟨_, hb⟩
  | coe b =>
    induction b using WithTop.recTopCoe with
    | top => exact lt_irrefl _ hb.1
    | coe k => exact not_isMax k (WithTop.coe_covBy_top.1 (WithBot.coe_covBy_coe.1 hb))

/-! ### § IV. The radius chart: a path between the ends, no cover, collapse onto the vertices

Standard object, not built here: the radius order is the union of Baker–Rumely's lines of discs
about 0 (arXiv:math/0407433, §1 p. 8 for [r, 1], §2 p. 21 for general radii), with the end ∞ the
point ∞ of the Berkovich projective line. -/

/-- `Statement:` for `r > 0`, `closedBall 0 r = ballLine (-(Int.log 2 r))` in `ℚ_[2]`. -/
theorem closedBall_eq_ballLine {r : ℝ} (hr : 0 < r) :
    Metric.closedBall (0 : ℚ_[2]) r = ballLine (-(Int.log 2 r)) := by
  ext x
  rw [ballLine, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, neg_neg]
  have hlo : (2 : ℝ) ^ (Int.log 2 r) ≤ r := by
    have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hr; exact_mod_cast this
  have hhi : r < (2 : ℝ) ^ (Int.log 2 r + 1) := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) r; exact_mod_cast this
  by_cases hx : x = 0
  · subst hx; simp only [norm_zero]; exact ⟨fun _ => by positivity, fun _ => hr.le⟩
  · rw [Padic.norm_eq_zpow_neg_valuation hx]; push_cast
    constructor
    · intro h
      have hv : -x.valuation ≤ Int.log 2 r := by
        by_contra hc
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : Int.log 2 r + 1 ≤ -x.valuation)
        linarith
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hv
    · exact fun h => le_trans h hlo

-- Statement: radius 0 gives `{0}`.
example : Metric.closedBall (0 : ℚ_[2]) 0 = {0} := Metric.closedBall_zero

/-- `Statement:` a path in `ℝ≥0∞` from 0 to ⊤, through `ENNReal.orderIsoUnitIntervalBirational`. -/
noncomputable def radiusPath : Path (0 : ENNReal) ⊤ where
  toFun t := ENNReal.orderIsoUnitIntervalBirational.symm t
  continuous_toFun := ENNReal.orderIsoUnitIntervalBirational.symm.toHomeomorph.continuous
  source' := ENNReal.orderIsoUnitIntervalBirational.symm.map_bot
  target' := ENNReal.orderIsoUnitIntervalBirational.symm.map_top

-- Statement: control, `ℝ≥0∞` is densely ordered, so 0 has no first step there
-- (`axb1_fails_everywhere_iff_dense`).
example : ¬ HasFirstStep (0 : ENNReal) := axb1_fails_everywhere_iff_dense.1 inferInstance 0

-- Statement: the two orders side by side. In `WithBot (WithTop ℤ)` every `n : ℤ` has a first step, ⊥
-- has none, ⊤ covers nothing and ⊥ ≠ ⊤; in `ℝ≥0∞` a path runs from 0 to ⊤ and 0 has no first step.
example : (∀ n : ℤ, HasFirstStep ((n : WithTop ℤ) : WithBot (WithTop ℤ))) ∧
    ¬ HasFirstStep (⊥ : WithBot (WithTop ℤ)) ∧ (¬ ∃ b : WithBot (WithTop ℤ), b ⋖ ⊤) ∧
    (⊥ : WithBot (WithTop ℤ)) ≠ ⊤ ∧
    Nonempty (Path (0 : ENNReal) ⊤) ∧ ¬ HasFirstStep (0 : ENNReal) :=
  ⟨fun n => ⟨_, WithBot.coe_covBy_coe.2 (WithTop.coe_covBy_coe.2 (Order.covBy_succ n))⟩,
    end_bot_no_first_step, end_top_covers_nothing, bot_ne_top, ⟨radiusPath⟩,
    axb1_fails_everywhere_iff_dense.1 inferInstance 0⟩
-- Reading: CARRIER. Indexed as `ballLine`'s `n`, ⊤ of `WithBot (WithTop ℤ)` stands at the `{0}` end and
-- ⊥ at the `ℚ_[2]` end; the two ends are distinct and neither is reached from a vertex by a cover. Of
-- the two orders here, the first has a cover at every vertex and none at either end, the second joins
-- its ends by a path and has no cover at 0; read back as balls, a positive radius lands on a vertex
-- (`closedBall_eq_ballLine`). Neither of the two has both a passage between its ends and a first step.

/-! ### § V. The radii in `ℝ≥0∞`: isolated points, accumulating only at 0 and ⊤ -/

section RungRadii
open Filter Topology

/-- `Statement:` in a linear order with its order topology, a strictly monotone `g : ℤ → X` has no
    accumulation point at any `x` with `g k ≤ x < g (k + 1)`. -/
theorem not_accPt_range_of_strictMono {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {g : ℤ → X} (hg : StrictMono g) {x : X} {k : ℤ}
    (hlo : g k ≤ x) (hhi : x < g (k + 1)) : ¬ AccPt x (𝓟 (Set.range g)) := by
  rw [accPt_iff_frequently, not_frequently]
  have hU : ∀ᶠ z in 𝓝 x, z ∈ Set.Ioo (g (k - 1)) (g (k + 1)) :=
    isOpen_Ioo.mem_nhds ⟨lt_of_lt_of_le (hg (by omega)) hlo, hhi⟩
  have hR : ∀ z ∈ Set.Ioo (g (k - 1)) (g (k + 1)), z ∈ Set.range g → z = g k := by
    rintro _ ⟨h1, h2⟩ ⟨m, rfl⟩
    rw [hg.lt_iff_lt] at h1 h2
    rw [show m = k by omega]
  by_cases hx : x = g k
  · filter_upwards [hU] with z hz h
    exact h.1 (hx ▸ hR z hz h.2)
  · filter_upwards [hU, eventually_ne_nhds hx] with z hz hzk h
    exact hzk (hR z hz h.2)

/-- `Statement:` the radii of the vertices, `{2 ^ (-n) | n : ℤ}` in `ℝ≥0∞`. -/
def ballRadii : Set ENNReal := Set.range fun n : ℤ => (2 : ENNReal) ^ (-n)

/-- `Statement:` the accumulation points of `ballRadii` in `ℝ≥0∞` are exactly 0 and ⊤ of `ℝ≥0∞`. -/
theorem accPt_ballRadii_iff (x : ENNReal) : AccPt x (𝓟 ballRadii) ↔ x = 0 ∨ x = ⊤ := by
  have hc : ∀ k : ℤ, (((2 : NNReal) ^ k : NNReal) : ENNReal) = (2 : ENNReal) ^ k := fun k => by
    rw [ENNReal.coe_zpow two_ne_zero]; rfl
  have hmono : StrictMono fun k : ℤ => (((2 : NNReal) ^ k : NNReal) : ENNReal) := fun a b h =>
    ENNReal.coe_lt_coe.2 (zpow_lt_zpow_right₀ (by norm_num : (1 : NNReal) < 2) h)
  have hR : ballRadii = Set.range fun k : ℤ => (((2 : NNReal) ^ k : NNReal) : ENNReal) := by
    ext y; constructor
    · rintro ⟨n, rfl⟩; exact ⟨-n, hc _⟩
    · rintro ⟨k, rfl⟩
      exact ⟨-k, show (2 : ENNReal) ^ (-(-k)) = _ by rw [neg_neg]; exact (hc k).symm⟩
  have hne0 : ∀ k : ℤ, (2 : ENNReal) ^ k ≠ 0 := fun k => by
    rw [← hc]; exact ENNReal.coe_ne_zero.2 (zpow_ne_zero _ two_ne_zero)
  have hneT : ∀ k : ℤ, (2 : ENNReal) ^ k ≠ ⊤ := fun k => by rw [← hc]; exact ENNReal.coe_ne_top
  have ht0 : Tendsto (fun n : ℕ => (2 : ENNReal) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ENNReal)⁻¹)
      (by norm_num)).congr fun n => ?_
    rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hx
    push Not at hx
    rw [hR] at h
    have hy : ((x.toNNReal : NNReal) : ENNReal) = x := ENNReal.coe_toNNReal hx.2
    have hy0 : 0 < x.toNNReal := ENNReal.toNNReal_pos hx.1 hx.2
    refine not_accPt_range_of_strictMono hmono (k := Int.log 2 x.toNNReal) ?_ ?_ h
    · rw [← hy]; exact ENNReal.coe_le_coe.2 (Int.zpow_log_le_self (by norm_num) hy0)
    · rw [← hy]; exact ENNReal.coe_lt_coe.2 (Int.lt_zpow_succ_log_self (by norm_num) _)
  · rw [accPt_iff_frequently]
    rintro (rfl | rfl)
    · exact ht0.frequently (Frequently.of_forall fun n => ⟨hne0 _, n, rfl⟩)
    · have ht : Tendsto (fun n : ℕ => ((2 : ENNReal) ^ (-(n : ℤ)))⁻¹) atTop (𝓝 ⊤) := by
        rw [← ENNReal.inv_zero]; exact tendsto_inv_iff.2 ht0
      refine ht.frequently (Frequently.of_forall fun n => ⟨?_, -n, ?_⟩)
      · rw [← ENNReal.zpow_neg]; exact hneT _
      · simp only [neg_neg]; rw [ENNReal.zpow_neg, inv_inv]

/-- `Statement:` every point of `ballRadii` is isolated in it: `ballRadii` is a discrete subspace. -/
theorem ballRadii_discrete : DiscreteTopology ballRadii := by
  rw [discreteTopology_subtype_iff]
  rintro x ⟨n, rfl⟩
  have h : ¬ AccPt ((2 : ENNReal) ^ (-n)) (𝓟 ballRadii) := by
    rw [accPt_ballRadii_iff]
    rintro (h | h)
    · exact absurd h (ENNReal.zpow_pos two_ne_zero ENNReal.ofNat_ne_top _).ne'
    · exact absurd h (ENNReal.zpow_lt_top two_ne_zero ENNReal.ofNat_ne_top _).ne
  rwa [AccPt, not_neBot] at h

-- Statement: so the derived set of `ballRadii` is `{0, ⊤}`, and its closure adds exactly those two.
example : derivedSet ballRadii = {0, ⊤} := by
  ext x; simp [derivedSet, accPt_ballRadii_iff]
example : closure ballRadii = ballRadii ∪ {0, ⊤} := by
  rw [closure_eq_self_union_derivedSet]
  congr 1; ext x; simp [derivedSet, accPt_ballRadii_iff]

-- Statement: inversion of `ℝ≥0∞` maps `ballRadii` into itself (`n ↦ -n`) and exchanges 0 and ⊤.
example : (∀ r ∈ ballRadii, r⁻¹ ∈ ballRadii) ∧ (0 : ENNReal)⁻¹ = ⊤ ∧ (⊤ : ENNReal)⁻¹ = 0 :=
  ⟨by rintro _ ⟨n, rfl⟩; exact ⟨-n, ENNReal.zpow_neg 2 (-n)⟩, ENNReal.inv_zero, ENNReal.inv_top⟩

-- Statement: the radius `2 ^ (-n)` of `ballRadii`, read in `ℝ`, is the radius of `ballLine n`.
example (n : ℤ) : Metric.closedBall (0 : ℚ_[2]) ((2 : ENNReal) ^ (-n)).toReal = ballLine n := by
  have h : (2 : ENNReal) ^ (-n) = (((2 : NNReal) ^ (-n) : NNReal) : ENNReal) := by
    rw [ENNReal.coe_zpow two_ne_zero]; rfl
  rw [ballLine, h, ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_ofNat]

-- Statement: control, `ℤ` in `ℝ` has no accumulation point at all.
example (x : ℝ) : ¬ AccPt x (𝓟 (Set.range ((↑) : ℤ → ℝ))) :=
  not_accPt_range_of_strictMono Int.cast_strictMono (k := ⌊x⌋) (Int.floor_le x)
    (by push_cast; exact Int.lt_floor_add_one x)
-- Statement: control, every point of `ℝ≥0∞` is an accumulation point of `ℝ≥0∞`.
example (x : ENNReal) : AccPt x (𝓟 Set.univ) := by
  rw [AccPt, principal_univ, inf_top_eq]; infer_instance

-- Statement: side by side: `ballRadii` accumulates exactly at 0 and ⊤ of `ℝ≥0∞`; in
-- `WithBot (WithTop ℤ)` ⊥ has no first step and ⊤ covers nothing; every positive real radius is a
-- vertex.
example : (∀ x : ENNReal, AccPt x (𝓟 ballRadii) ↔ x = 0 ∨ x = ⊤) ∧
    ¬ HasFirstStep (⊥ : WithBot (WithTop ℤ)) ∧ (¬ ∃ b : WithBot (WithTop ℤ), b ⋖ ⊤) ∧
    ∀ r : ℝ, 0 < r → Metric.closedBall (0 : ℚ_[2]) r = ballLine (-(Int.log 2 r)) :=
  ⟨accPt_ballRadii_iff, end_bot_no_first_step, end_top_covers_nothing,
    fun _ hr => closedBall_eq_ballLine hr⟩
-- Reading: CARRIER. The radius `2 ^ (-n)` sends the `ℚ_[2]` end, ⊥ of `WithBot (WithTop ℤ)`, toward ⊤
-- of `ℝ≥0∞`, and the `{0}` end, ⊤ there, toward 0 of `ℝ≥0∞`. The rungs are discrete away from the two
-- ends and accumulate only at them, and those two ends are where the index order has no cover; `ℤ` in
-- `ℝ` accumulates nowhere because `ℝ` has no ends; `ENNReal.logHomeomorph` carries `ballRadii` to a
-- copy of `ℤ` in `EReal`, so the two accumulation points are the two adjoined ends. 0 and ⊤ of `ℝ≥0∞` are distinct (`zero_ne_top`); inversion exchanges them. No first step is
-- supplied.

end RungRadii

/-! ### § VI. Scaling and translation on the line

Translating a closed ball is Mathlib's `vadd_closedBall_zero`; the ultrametric step is Mathlib's
`IsUltrametricDist.closedBall_eq_of_mem`. The tree form is `shift_fixes_axis_iff`
(`ZeroParadox/Valuation/BallTree.lean` § XVI); the `ℝ` control is in
`ZeroParadox/Valuation/RiemannSphere.lean` § XI. -/

section LineMoves
open Pointwise

/-- `Statement:` for `c ≠ 0`, `(fun x => c * x) '' ballLine n = ballLine (n + c.valuation)`.
    `two_mul_image_ballLine` (`ZeroParadox/Valuation/BallTree.lean`) is the case `c = 2`. -/
theorem mul_image_ballLine {c : ℚ_[2]} (hc : c ≠ 0) (n : ℤ) :
    (fun x : ℚ_[2] => c * x) '' ballLine n = ballLine (n + c.valuation) := by
  have h1 : (fun x : ℚ_[2] => c * x) '' ballLine n = c • ballLine n := by
    simp only [← smul_eq_mul]; exact Set.image_smul
  rw [h1, ballLine, ballLine, smul_closedBall' hc, smul_zero,
    Padic.norm_eq_zpow_neg_valuation hc]
  push_cast
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; ring

/-- `Statement:` `(fun x => x + d) '' ballLine n = ballLine n ↔ d ∈ ballLine n`. -/
theorem add_image_ballLine_iff (d : ℚ_[2]) (n : ℤ) :
    (fun x : ℚ_[2] => x + d) '' ballLine n = ballLine n ↔ d ∈ ballLine n := by
  have h : (fun x : ℚ_[2] => x + d) '' ballLine n = Metric.closedBall d ((2 : ℝ) ^ (-n)) := by
    rw [← vadd_closedBall_zero, ballLine, ← Set.image_vadd]
    congr 1; funext x; rw [vadd_eq_add, add_comm]
  rw [h, ballLine]
  constructor
  · intro he
    have hd : d ∈ Metric.closedBall d ((2 : ℝ) ^ (-n)) := Metric.mem_closedBall_self (by positivity)
    rwa [he] at hd
  · intro hd
    exact (IsUltrametricDist.closedBall_eq_of_mem hd).symm

-- Statement: for `d ≠ 0`, `x ↦ x + d` maps `ballLine n` onto itself iff `n ≤ d.valuation`.
example (d : ℚ_[2]) (hd : d ≠ 0) (n : ℤ) :
    (fun x : ℚ_[2] => x + d) '' ballLine n = ballLine n ↔ n ≤ d.valuation :=
  (add_image_ballLine_iff d n).trans (mem_ballLine_iff_le_valuation hd n)

-- Statement: about any centre `a` of `ℚ_[2]` and any radius `r ≥ 0`, `x ↦ x + d` maps
-- `closedBall a r` onto itself iff `‖d‖ ≤ r`.
-- Reading: the centre-zero form (`a := 0`) with the centre slid to `a` (Mathlib `vadd_closedBall_zero`).
example (a d : ℚ_[2]) {r : ℝ} (hr : 0 ≤ r) :
    (fun x : ℚ_[2] => x + d) '' Metric.closedBall a r = Metric.closedBall a r ↔ ‖d‖ ≤ r := by
  have h : (fun x : ℚ_[2] => x + d) '' Metric.closedBall a r = Metric.closedBall (d + a) r := by
    rw [← vadd_eq_add d a, ← Metric.vadd_closedBall, ← Set.image_vadd]
    congr 1; funext x; rw [vadd_eq_add, add_comm]
  have hda : dist (d + a) a = ‖d‖ := by rw [dist_eq_norm, add_sub_cancel_right]
  rw [h]
  constructor
  · intro he
    have hm : d + a ∈ Metric.closedBall (d + a) r := Metric.mem_closedBall_self hr
    rw [he, Metric.mem_closedBall, hda] at hm
    exact hm
  · intro hd
    have hm : d + a ∈ Metric.closedBall a r := by rwa [Metric.mem_closedBall, hda]
    exact (IsUltrametricDist.closedBall_eq_of_mem hm).symm

end LineMoves

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms ballLine
#print axioms mem_ballLine_iff_le_valuation
#print axioms ballLine_strictAnti
#print axioms iUnion_ballLine
#print axioms mem_ballLine_shell_iff
#print axioms arc_walks_ballLine
#print axioms ballLine_inv_shell
#print axioms ballLine_covBy
#print axioms end_bot_no_first_step
#print axioms end_top_covers_nothing
#print axioms closedBall_eq_ballLine
#print axioms radiusPath
#print axioms not_accPt_range_of_strictMono
#print axioms ballRadii
#print axioms accPt_ballRadii_iff
#print axioms ballRadii_discrete
#print axioms mul_image_ballLine
#print axioms add_image_ballLine_iff
end PurityCheck
