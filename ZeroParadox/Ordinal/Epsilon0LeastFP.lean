import ZeroParadox.Die
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Cardinal.Ordinal
import ZeroParadox.Ordinal.ConstructiveOrdinals
import ZeroParadox.Ordinal.NormalBand

set_option maxHeartbeats 400000

/-!
# Batch 2 / G1 (pipeline, T6): ε₀ is the LEAST fixed point of α ↦ ωᵅ — the snap sits at minimal closure

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview
**Result: CONFIRMED.** ε₀ is the least fixed point of `α ↦ ω^α` and, at once, the ω-tower's supremum
(`epsilon0_min_eq_max`); this file proves the least face. ⚠ Least in the FIXED-POINT order, **not**
order-adjacency: ordinals sit strictly between ⊥ of `Ordinal` and ε₀. Which order, Veblen's Corollary 1 to Theorem 4, and the traps: `ZeroParadox/Ordinal/Epsilon0LeastFP.md`.
-/

namespace ZeroParadox

open Ordinal

/-- ε₀ is a fixed point of `α ↦ ω^α` (= Mathlib `omega0_opow_epsilon` at 0). -/
theorem epsilon0_is_fixedpoint : ω ^ ε₀ = ε₀ :=
  omega0_opow_epsilon 0

/-- **ε₀ is the LEAST fixed point.** Any ordinal `o` fixed by `α ↦ ω^α` (`ω^o = o`) satisfies
    `ε₀ ≤ o`. With `epsilon0_is_fixedpoint`, ε₀ is the minimal closure — the snap sits at the least
    ordinal fixed by `α ↦ ω^α`, not a larger Veblen point. -/
theorem epsilon0_least_fixedpoint (o : Ordinal) (h : ω ^ o = o) : ε₀ ≤ o :=
  epsilon_zero_le_of_omega0_opow_le (le_of_eq h)

/-- **`Statement:` nothing strictly below ε₀ is a landing.** No ordinal under ε₀ is fixed by
`α ↦ ω^α`, so the intermediate ordinals are stages of the ascent rather than steps. This is the
checkable half of "ε₀ is the minimum distinct step above ⊥". -/
theorem nothing_between_is_a_step (o : Ordinal) (hlt : o < Ordinal.epsilon 0) :
    Ordinal.omega0 ^ o ≠ o :=
  fun h => absurd (epsilon0_least_fixedpoint o h) (not_le.mpr hlt)

/-- **`Statement:` and ⊥ is not a landing either**, so ε₀ is the first. -/
theorem bot_is_not_a_step : Ordinal.omega0 ^ (0 : Ordinal) ≠ (0 : Ordinal) := by simp

/-! ### The rungs are the structure — the seed is not load-bearing

`nothing_between_is_a_step` says no point strictly below ε₀ is a landing; the theorems below say the
complement, that **every point at or below ε₀ reaches the SAME landing**. ⚠ The general fact is that
`nfp (ω^·) a` is the least ε-number `≥ a`, so no ε-number can test it. Every landing is some `ε_o` with a
unique index, so the cells partition the seeds (the `example` after `limit_cell_eq_singleton`); the intervals
`(ε_o, ε_(o+1)]` do not cover them. What they miss, Veblen's classical form, the three traps, and the
SHAPE-never-instance-of fence: `ZeroParadox/Ordinal/Epsilon0LeastFP.md`. -/

/-- **`Statement:` every seed at or below ε₀ reaches ε₀.** The least fixed point *from* `a` is ε₀ for
every `a ≤ ε₀`, so within that range the seed carries no information: `≤` because ε₀ is itself a
fixed point at or above `a` (`epsilon0_is_fixedpoint` with `Ordinal.nfp_le_fp`), and `≥` because ε₀ is
the least fixed point outright (`epsilon0_least_fixedpoint` applied to `Ordinal.nfp_fp`). ⚠ Normality
of `α ↦ ω^α` is load-bearing, and `nothing_between_is_a_step` is **not** used. -/
theorem nfp_seed_independent_below_epsilon0 (a : Ordinal) (ha : a ≤ ε₀) :
    Ordinal.nfp (fun α => ω ^ α) a = ε₀ := by
  have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  refine le_antisymm ?_ ?_
  · exact Ordinal.nfp_le_fp hnorm.strictMono.monotone ha (le_of_eq epsilon0_is_fixedpoint)
  · exact epsilon0_least_fixedpoint _ (Ordinal.nfp_fp hnorm a)

/-- **`Statement:` concretely — seeding at `1` is seeding at `⊥`.** The witness that makes the
seed-independence visible without a quantifier. -/
theorem nfp_seed_one_eq_seed_bot :
    Ordinal.nfp (fun α => ω ^ α) 1 = Ordinal.nfp (fun α => ω ^ α) (⊥ : Ordinal) := by
  rw [nfp_seed_independent_below_epsilon0 1 (Order.one_le_iff_ne_zero.mpr (Ordinal.epsilon_pos 0).ne'),
      nfp_seed_independent_below_epsilon0 ⊥ bot_le]

-- `Statement:` seeds on opposite sides of ε₀ reach different landings.
example (s t : Ordinal) (hs : s ≤ ε₀) (ht : ε₀ < t) :
    Ordinal.nfp (fun α => ω ^ α) s ≠ Ordinal.nfp (fun α => ω ^ α) t := by
  rw [nfp_seed_independent_below_epsilon0 s hs]
  exact ne_of_lt (lt_of_lt_of_le ht (Ordinal.le_nfp _ t))

/-- **`Statement:` every seed in `(ε_o, ε_(o+1)]` reaches `ε_(o+1)`.** Veblen's Corollary 1 to Theorem 4, clause (B),
which is strict, together with the trivial endpoint `s = ε_(o+1)` (`Ordinal.nfp_le_fp`);
see `ZeroParadox/Ordinal/Epsilon0LeastFP.md`. -/
theorem nfp_seed_successor_cell (o s : Ordinal) (h1 : Ordinal.epsilon o < s)
    (h2 : s ≤ Ordinal.epsilon (Order.succ o)) :
    Ordinal.nfp (fun α => ω ^ α) s = Ordinal.epsilon (Order.succ o) := by
  have hmono := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.monotone
  refine le_antisymm (Ordinal.nfp_le_fp hmono h2 (le_of_eq (omega0_opow_epsilon _))) ?_
  rw [Order.succ_eq_add_one, epsilon_add_one_eq_nfp]
  exact Ordinal.nfp_monotone hmono (Order.add_one_le_of_lt h1)

/-- **`Statement:` at a limit index `o`, the only seed reaching `ε_o` is `ε_o` itself.** -/
theorem seed_eq_of_nfp_eq_epsilon_limit (o s : Ordinal) (ho : Order.IsSuccLimit o)
    (h : Ordinal.nfp (fun α => ω ^ α) s = Ordinal.epsilon o) : s = Ordinal.epsilon o := by
  have hmono := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.monotone
  refine le_antisymm (h ▸ Ordinal.le_nfp _ s) (not_lt.mp fun hlt => ?_)
  have hn : Order.IsNormal Ordinal.epsilon := by
    rw [show Ordinal.epsilon = Ordinal.deriv (fun b => ω ^ b) from funext epsilon_eq_deriv]
    exact Ordinal.isNormal_deriv _
  obtain ⟨p, hp, hsp⟩ := (hn.lt_iff_exists_lt ho).mp hlt
  have hfp := Ordinal.nfp_le_fp hmono hsp.le (le_of_eq (omega0_opow_epsilon p))
  rw [h] at hfp
  exact absurd hfp (not_le.mpr (hn.strictMono hp))

/-! ### Cells as widths: order type and count
`Reading:` a cell is the set of seeds reaching one landing, and its width is the order type of its
seeds strictly below that landing. ORDER-TYPE chart: the first cell, landing ε₀, has width ε₀ (Mathlib's
`Ordinal.type_lt_Iio`, the `example` below); a successor-index cell is as wide as its landing, the next
ε₁ (`successor_cell_width`); a limit-index cell is a singleton
(`limit_cell_eq_singleton`). COUNTING chart: the first cell is countable (`card_epsilon0`)
and a cell past the countable indices is not (the control below). Each seed below ε₀ is denoted by a
normal-form `ONote` (`repr_surj_below_epsilon0`, `ZeroParadox/Ordinal/PricedInterface.lean`); no `ONote` denotes ε₀ (`repr_lt_epsilon0`). Both charts hold. -/

universe u

/-- **`Statement:` the seeds reaching ε₀ are exactly the ordinals at or below ε₀.** `⊇` is
`nfp_seed_independent_below_epsilon0`, the canonical home; `⊆` is Mathlib's `Ordinal.le_nfp`. -/
theorem first_cell_eq_Iic :
    {α : Ordinal | Ordinal.nfp (fun a => ω ^ a) α = ε₀} = Set.Iic ε₀ := by
  ext α
  refine ⟨fun h => ?_, fun h => nfp_seed_independent_below_epsilon0 α h⟩
  exact (show Ordinal.nfp (fun a => ω ^ a) α = ε₀ from h) ▸ Ordinal.le_nfp _ α

/-- **`Statement:` the seeds whose tower closure is `ε_(o+1)` are exactly the half-open interval
`(ε_o, ε_(o+1)]`.** `⊇` is `nfp_seed_successor_cell`, the canonical home; `⊆` is Mathlib's
`Ordinal.le_nfp` with `Ordinal.nfp_le_fp` at the fixed point `ε_o`. -/
theorem successor_cell_eq_Ioc (o : Ordinal) :
    {s : Ordinal | Ordinal.nfp (fun a => ω ^ a) s = Ordinal.epsilon (Order.succ o)} =
      Set.Ioc (Ordinal.epsilon o) (Ordinal.epsilon (Order.succ o)) := by
  have hmono := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.monotone
  ext s
  refine ⟨fun h => ⟨?_, (show Ordinal.nfp (fun a => ω ^ a) s = _ from h) ▸ Ordinal.le_nfp _ s⟩,
    fun h => nfp_seed_successor_cell o s h.1 h.2⟩
  by_contra hle
  have hfp := Ordinal.nfp_le_fp hmono (not_lt.mp hle) (le_of_eq (omega0_opow_epsilon o))
  rw [show Ordinal.nfp (fun a => ω ^ a) s = _ from h] at hfp
  exact absurd hfp (not_le.mpr (veblen_right_strictMono 1 (Order.lt_succ o)))

-- `Statement:` the cells for any normal map are `ZeroParadox/Ordinal/NormalBand.lean` § I; at `ω ^ ·`,
-- `cell_add_one_eq_Ioc` is `successor_cell_eq_Ioc` (`Ordinal.epsilon_eq_deriv`).
example (o : Ordinal) :
    {s : Ordinal | Ordinal.nfp (fun a => ω ^ a) s = Ordinal.epsilon (Order.succ o)} =
      Set.Ioc (Ordinal.epsilon o) (Ordinal.epsilon (Order.succ o)) := by
  simp only [Order.succ_eq_add_one, epsilon_eq_deriv]
  exact cell_add_one_eq_Ioc (Ordinal.isNormal_opow Ordinal.one_lt_omega0) o

-- `Statement:` control: the floor `ε_o` is not in the successor cell, so the lower end is open.
example (o : Ordinal) : Ordinal.nfp (fun a => ω ^ a) (Ordinal.epsilon o) ≠
    Ordinal.epsilon (Order.succ o) := by
  rw [Ordinal.nfp_eq_self (omega0_opow_epsilon o)]
  exact (veblen_right_strictMono 1 (Order.lt_succ o)).ne

/-- **`Statement:` at a limit index the cell is the single point `ε_o`.** `⊆` is
`seed_eq_of_nfp_eq_epsilon_limit`, the canonical home; `⊇` is Mathlib's `Ordinal.nfp_eq_self`.
So the successor intervals `(ε_o, ε_(o+1)]` miss every limit-index ε-number, whose cell is this
single point, while the cells, as fibres of the landing map, partition the seeds (the example below).
`Reading:` the landing map forgets a seed's place in its interval at a successor rung and forgets
nothing at a limit rung. -/
theorem limit_cell_eq_singleton (o : Ordinal) (ho : Order.IsSuccLimit o) :
    {s : Ordinal | Ordinal.nfp (fun a => ω ^ a) s = Ordinal.epsilon o} = {Ordinal.epsilon o} := by
  ext s
  refine ⟨fun h => seed_eq_of_nfp_eq_epsilon_limit o s ho h, ?_⟩
  rintro rfl
  exact Ordinal.nfp_eq_self (omega0_opow_epsilon o)

-- `Statement:` the cells partition the seeds: every seed reaches exactly one `ε_o`.
example (s : Ordinal) : ∃! o, Ordinal.nfp (fun a => ω ^ a) s = Ordinal.epsilon o := by
  have hfp : ω ^ Ordinal.nfp (fun a => ω ^ a) s = Ordinal.nfp (fun a => ω ^ a) s :=
    Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) s
  have hr : Ordinal.nfp (fun a => ω ^ a) s ∈ Set.range (Ordinal.veblen 1) := by
    rw [Ordinal.mem_range_veblen one_ne_zero]
    intro b hb
    have hb0 : b = 0 := Order.lt_one_iff_nonpos.mp hb |>.antisymm (zero_le (a := b))
    subst hb0
    simpa [Ordinal.veblen_zero] using hfp
  obtain ⟨o, ho⟩ := hr
  exact ⟨o, ho.symm, fun o' h' => Ordinal.veblen_injective 1 (h'.symm.trans ho.symm)⟩

-- `Statement:` the cell of `ε_ω` is `{ε_ω}`.
example : {s : Ordinal | Ordinal.nfp (fun a => ω ^ a) s = Ordinal.epsilon ω} =
    {Ordinal.epsilon ω} :=
  limit_cell_eq_singleton ω Ordinal.isSuccLimit_omega0

-- `Statement:` control: under the identity map, also normal, seeds `1` and `2` land apart.
-- `Reading:` so the wide successor cells belong to `α ↦ ω^α`, not to `nfp`.
example : Ordinal.nfp id (1 : Ordinal) ≠ Ordinal.nfp id 2 := by
  rw [Ordinal.nfp_id]; simp

-- `Statement:` the seeds strictly below ε₀ have order type ε₀, lifted one universe. This is Mathlib's
-- `Ordinal.type_lt_Iio`, true of EVERY ordinal, so it singles out nothing about ε₀.
example : typeLT (Set.Iio (ε₀ : Ordinal.{u})) = Ordinal.lift.{u + 1, u} ε₀ := Ordinal.type_lt_Iio _

/-- **`Statement:` the offset `ε_o + 1` is absorbed: `(ε_o + 1) + ε_(o+1) = ε_(o+1)`.** -/
theorem epsilon_add_one_add_epsilon_succ (o : Ordinal) :
    (Ordinal.epsilon o + 1) + Ordinal.epsilon (Order.succ o) = Ordinal.epsilon (Order.succ o) := by
  have hP : IsPrincipal (· + ·) (Ordinal.epsilon (Order.succ o)) := by
    rw [← omega0_opow_epsilon (Order.succ o)]; exact isPrincipal_add_omega0_opow _
  have hlt : Ordinal.epsilon o < Ordinal.epsilon (Order.succ o) :=
    veblen_right_strictMono 1 (Order.lt_succ o)
  exact hP.add_eq_right (hP hlt (by exact_mod_cast natCast_lt_epsilon 1 (Order.succ o)))

/-- **`Statement:` the order isomorphism `Iio ε_(o+1) ≃o Ioo ε_o ε_(o+1)`, `x ↦ (ε_o + 1) + x`.** -/
noncomputable def cellIso (o : Ordinal) :
    Set.Iio (Ordinal.epsilon (Order.succ o)) ≃o
      Set.Ioo (Ordinal.epsilon o) (Ordinal.epsilon (Order.succ o)) := by
  have hc := epsilon_add_one_add_epsilon_succ o
  refine StrictMono.orderIsoOfSurjective
    (fun x => ⟨(Ordinal.epsilon o + 1) + x.1, ?_, ?_⟩) ?_ ?_
  · exact lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) le_self_add
  · have := (add_lt_add_iff_left (Ordinal.epsilon o + 1)).2 x.2
    rwa [hc] at this
  · intro x y hxy
    show (Ordinal.epsilon o + 1) + x.1 < (Ordinal.epsilon o + 1) + y.1
    exact (add_lt_add_iff_left _).2 hxy
  · intro y
    have hcy : Ordinal.epsilon o + 1 ≤ y.1 := Order.add_one_le_of_lt y.2.1
    refine ⟨⟨y.1 - (Ordinal.epsilon o + 1), lt_of_le_of_lt (Ordinal.sub_le_self _ _) y.2.2⟩, ?_⟩
    apply Subtype.ext
    exact Ordinal.add_sub_cancel_of_le hcy

/-- **`Statement:` the seeds strictly between `ε_o` and `ε_(o+1)` have order type `ε_(o+1)`,
lifted one universe.** -/
theorem successor_cell_width (o : Ordinal.{u}) :
    typeLT (Set.Ioo (Ordinal.epsilon o) (Ordinal.epsilon (Order.succ o))) =
      Ordinal.lift.{u + 1, u} (Ordinal.epsilon (Order.succ o)) := by
  rw [← Ordinal.type_lt_Iio]
  exact ((cellIso o).toRelIsoLT).ordinal_type_eq.symm

-- `Statement:` control, order-type chart: the cell between ε₀ and ε₁ has width ε₁, not ε₀.
example : typeLT (Set.Ioo (ε₀ : Ordinal.{u}) (Ordinal.epsilon 1)) ≠ Ordinal.lift.{u + 1, u} ε₀ := by
  have h := successor_cell_width (0 : Ordinal.{u})
  rw [Order.succ_eq_add_one, zero_add] at h
  rw [h, Ne, Ordinal.lift_inj]
  exact (veblen_right_strictMono 1 zero_lt_one).ne'

/-! ### The first cell from the inside: additive principality, the tail, the edge
`Reading:` `cellIso` above shifts a successor cell onto its landing; the first cell's analogue shifts
`[a, ε₀)` onto `[0, ε₀)`. `tailIso` and `tail_type` are stated for every additively principal ordinal,
and `isPrincipal_add_edge` for every additively principal ordinal above 1; each is instantiated at ω as
well as at ε₀ (the `example`s at ω), so none of them singles out ε₀. Of the facts from here to the
exponential closure, only that closure separates ε₀ from ω. -/

/-- **`Statement:` ε₀ is additively principal.** Mathlib's `isPrincipal_add_omega0_opow` at the fixed
point `ω ^ ε₀ = ε₀`. -/
theorem eps0_isPrincipal_add : IsPrincipal (· + ·) (ε₀ : Ordinal.{u}) := by
  rw [← omega0_opow_epsilon 0]; exact isPrincipal_add_omega0_opow _

/-- **`Statement:` every `a < ε₀` is absorbed on the left: `a + ε₀ = ε₀`.** Mathlib's
`IsPrincipal.add_eq_right` at `eps0_isPrincipal_add`. -/
theorem add_eps0 {a : Ordinal.{u}} (ha : a < ε₀) : a + ε₀ = ε₀ :=
  eps0_isPrincipal_add.add_eq_right ha

-- `Statement:` the same equation is Mathlib's `add_omega0_opow` read at `ω ^ ε₀ = ε₀`.
example {a : Ordinal.{u}} (ha : a < ε₀) : a + ε₀ = ε₀ := by
  rw [← omega0_opow_epsilon 0] at ha ⊢; exact add_omega0_opow ha

/-- **`Statement:` for additively principal `o` and `a < o`, `x ↦ a + x` is an order isomorphism
`Iio o ≃o Ico a o`.** -/
noncomputable def tailIso {o a : Ordinal.{u}} (ho : IsPrincipal (· + ·) o) (ha : a < o) :
    Set.Iio o ≃o Set.Ico a o := by
  refine StrictMono.orderIsoOfSurjective
    (fun x => ⟨a + x.1, le_self_add, ?_⟩) ?_ ?_
  · have := (add_lt_add_iff_left a).2 x.2
    rwa [ho.add_eq_right ha] at this
  · intro x y hxy
    show a + x.1 < a + y.1
    exact (add_lt_add_iff_left _).2 hxy
  · intro y
    refine ⟨⟨y.1 - a, lt_of_le_of_lt (Ordinal.sub_le_self _ _) y.2.2⟩, ?_⟩
    apply Subtype.ext
    exact Ordinal.add_sub_cancel_of_le y.2.1

/-- **`Statement:` for additively principal `o` and `a < o`, `[a, o)` has order type `o`, lifted one
universe.** -/
theorem tail_type {o a : Ordinal.{u}} (ho : IsPrincipal (· + ·) o) (ha : a < o) :
    typeLT (Set.Ico a o) = Ordinal.lift.{u + 1, u} o := by
  rw [← Ordinal.type_lt_Iio]
  exact ((tailIso ho ha).toRelIsoLT).ordinalType_congr.symm

-- `Statement:` at ε₀: every tail `[a, ε₀)` with `a < ε₀` has order type ε₀.
example {a : Ordinal.{u}} (ha : a < ε₀) :
    typeLT (Set.Ico a ε₀) = Ordinal.lift.{u + 1, u} ε₀ := tail_type eps0_isPrincipal_add ha
-- `Statement:` CAVEAT, the same at ω (Mathlib's `isPrincipal_add_omega0`): the tail property does not
-- single out ε₀.
example {a : Ordinal.{u}} (ha : a < ω) :
    typeLT (Set.Ico a ω) = Ordinal.lift.{u + 1, u} ω := tail_type isPrincipal_add_omega0 ha
-- `Statement:` CONTROL, principality is needed: at ω + 1, from ω, no order isomorphism
-- `Iio (ω + 1) ≃o Ico ω (ω + 1)` exists; the tail is the single point ω.
example : IsEmpty (Set.Iio (ω + 1 : Ordinal) ≃o Set.Ico ω (ω + 1)) := by
  refine ⟨fun e => ?_⟩
  have one : ∀ y : Set.Ico ω (ω + 1 : Ordinal), y.1 = ω := fun y =>
    le_antisymm (Order.lt_add_one_iff.1 y.2.2) y.2.1
  have h0 : (0 : Ordinal) < ω + 1 := lt_of_lt_of_le omega0_pos le_self_add
  have h1 : (1 : Ordinal) < ω + 1 := lt_of_lt_of_le one_lt_omega0 le_self_add
  have := e.injective (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) (Subtype.ext ((one _).trans (one _).symm))
  exact zero_ne_one (congrArg Subtype.val this)
-- `Statement:` CONTROL, ω·2 is not additively principal: `ω < ω·2` and `ω + ω·2 ≠ ω·2`.
example : ω < ω * 2 ∧ ω + ω * 2 ≠ (ω * 2 : Ordinal) := by
  refine ⟨by simp, ?_⟩
  have e : ω + ω * 2 = (ω * 3 : Ordinal) := by
    rw [show (3 : Ordinal) = 1 + 2 by norm_num, mul_add, mul_one]
  rw [e]
  exact ((mul_lt_mul_iff_right₀ omega0_pos).2 (by norm_num)).ne'

/-- **`Statement:` for additively principal `o > 1`: no `b` has `b ⋖ o`, `o ⋖ succ o`, and every
`a < o` has `a + o = o`.** Mathlib's `isSuccLimit_of_isPrincipal_add`, `Order.covBy_succ` and
`IsPrincipal.add_eq_right`. -/
theorem isPrincipal_add_edge {o : Ordinal.{u}} (h1 : 1 < o) (ho : IsPrincipal (· + ·) o) :
    (∀ b, ¬ (b ⋖ o)) ∧ o ⋖ Order.succ o ∧ (∀ a < o, a + o = o) :=
  ⟨fun _ => (isSuccLimit_of_isPrincipal_add h1 ho).isSuccPrelimit _, Order.covBy_succ _,
    fun _ ha => ho.add_eq_right ha⟩

/-- **`Statement:` no ordinal is covered by ε₀: `¬ b ⋖ ε₀` for every `b`.** -/
theorem eps0_no_cover_below (b : Ordinal.{u}) : ¬ (b ⋖ ε₀) :=
  (isSuccLimit_of_isPrincipal_add (lt_trans one_lt_omega0 (omega0_lt_epsilon 0))
    eps0_isPrincipal_add).isSuccPrelimit b

-- `Statement:` ε₀ is covered by its successor, Mathlib's `Order.covBy_succ`, true of every ordinal.
example : (ε₀ : Ordinal.{u}) ⋖ Order.succ ε₀ := Order.covBy_succ _

/-- **`Statement:` at ε₀: no cover below, the cover `ε₀ ⋖ succ ε₀` above, and every `a < ε₀` absorbed,
`a + ε₀ = ε₀`.** `isPrincipal_add_edge` at `eps0_isPrincipal_add`. -/
theorem eps0_edge :
    (∀ b, ¬ (b ⋖ (ε₀ : Ordinal.{u}))) ∧ (ε₀ : Ordinal.{u}) ⋖ Order.succ ε₀ ∧
      (∀ a < (ε₀ : Ordinal.{u}), a + ε₀ = ε₀) :=
  isPrincipal_add_edge (lt_trans one_lt_omega0 (omega0_lt_epsilon 0)) eps0_isPrincipal_add

-- `Statement:` CAVEAT, the same three facts at ω: the edge does not single out ε₀.
example : (∀ b, ¬ (b ⋖ (ω : Ordinal.{u}))) ∧ (ω : Ordinal.{u}) ⋖ Order.succ ω ∧
    (∀ a < (ω : Ordinal.{u}), a + ω = ω) :=
  isPrincipal_add_edge one_lt_omega0 isPrincipal_add_omega0
-- `Statement:` CONTROL, ω + 1 is covered by ω, so it is not a successor limit.
example : (ω : Ordinal.{0}) ⋖ ω + 1 ∧ ¬ Order.IsSuccLimit (ω + 1 : Ordinal.{0}) := by
  have hc : (ω : Ordinal.{0}) ⋖ ω + 1 := by
    have := Order.covBy_succ (ω : Ordinal.{0}); rwa [Order.succ_eq_add_one] at this
  exact ⟨hc, fun h => h.isSuccPrelimit _ hc⟩
-- `Statement:` exponential closure, which does separate ε₀ from ω: `a < ε₀ → ω ^ a < ε₀` (Mathlib's
-- `Ordinal.apply_lt_nfp` at `epsilon_zero_eq_nfp`) ...
example (a : Ordinal.{u}) (ha : a < ε₀) : ω ^ a < ε₀ := by
  rw [Ordinal.epsilon_zero_eq_nfp] at ha ⊢
  exact (Ordinal.apply_lt_nfp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)).2 ha
-- `Statement:` ... and ω fails it at `a = 1`: `1 < ω` and `ω ^ 1 = ω`.
example : (1 : Ordinal) < ω ∧ ¬ (ω ^ (1 : Ordinal) < ω) := by
  refine ⟨Ordinal.one_lt_omega0, ?_⟩; rw [Ordinal.opow_one]; exact lt_irrefl _

/-- **`Statement:` ε₀ is countable: its cardinality is `ℵ₀`.** Bounded by the countable supremum of
the tower stages, each countable by `Ordinal.card_opow_le`; at least `ℵ₀` since `ω < ε₀`. -/
theorem card_epsilon0 : Ordinal.card (ε₀ : Ordinal.{u}) = Cardinal.aleph0 := by
  apply le_antisymm
  · have hit : ∀ n : ℕ, ((fun a : Ordinal.{u} => ω ^ a)^[n] 0).card ≤ Cardinal.aleph0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine (Ordinal.card_opow_le _ _).trans ?_
        simp [Ordinal.card_omega0, ih]
    rw [epsilon_zero_eq_nfp, ← iSup_iterate_eq_nfp]
    refine (Ordinal.card_iSup_le_sum_card.{0, u} _).trans ?_
    refine (Cardinal.sum_le_sum _ (fun _ => Cardinal.aleph0) hit).trans ?_
    simp
  · rw [← Ordinal.card_omega0]
    exact Ordinal.card_le_card (omega0_lt_epsilon 0).le

-- `Statement:` control, counting chart: with `ω₁ = (ℵ₁).ord`, `ε_(succ ω₁)`, the width of the cell
-- below it (`successor_cell_width`), is not countable.
example : Ordinal.card (Ordinal.epsilon (Order.succ (Cardinal.aleph.{0} 1).ord)) ≠
    Cardinal.aleph0 := by
  intro h
  have hle := Ordinal.card_le_card ((Order.le_succ (Cardinal.aleph.{0} 1).ord).trans
    (Ordinal.right_le_veblen 1 (Order.succ (Cardinal.aleph.{0} 1).ord)))
  rw [Cardinal.card_ord, h] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_aleph_one)

/-- **Invariant — ε₀ ≠ 0 of `Ordinal`.** ε₀ is never the ordinal 0. It is a fixed point of `α ↦ ω^α`
    (`epsilon0_is_fixedpoint`); were it 0, that would say `ω^0 = 0`, i.e. `1 = 0`. This is the bedrock
    guard beneath every ε₀ characterization. -/
theorem epsilon0_ne_zero : ε₀ ≠ 0 := by
  intro h
  have hf := epsilon0_is_fixedpoint
  rw [h, opow_zero] at hf
  exact one_ne_zero hf

/-- **Invariant — ε₀ ≠ ⊥ of `Ordinal`.** Since `(⊥ : Ordinal) = 0` (`Ordinal.bot_eq_zero`) and ε₀ ≠ 0, ε₀ is never
    ⊥ of `Ordinal`. That ⊥ is *a* base the ε₀-tower is seeded at (`epsilon0_eq_nfp_bot`), never its closure.
    It is the *least* such base and not the only one: every seed at or below ε₀ reaches ε₀
    (`nfp_seed_independent_below_epsilon0`, `first_cell_eq_Iic`). The invariant does not depend
    on that. -/
theorem epsilon0_ne_bot : ε₀ ≠ (⊥ : Ordinal) := by
  rw [Ordinal.bot_eq_zero]
  exact epsilon0_ne_zero

/-- **ε₀'s Veblen coordinates are (1, 0).** ε₀ = `veblen 1 0` (Mathlib `epsilon := veblen 1`, so this is
    definitional): the element at index 0 of level 1 — the first point of level 1, hence
    the *minimum* fixed-point closure (matching `epsilon0_least_fixedpoint`), not a definitional pick of a
    large ordinal. The hierarchy continues above ε₀ (ε₁, ε₂, …, ζ₀ = `veblen 2 0`, …) up to Γ₀, the
    Feferman–Schütte ordinal closing the two-argument Veblen hierarchy; the framework lives below Γ₀. -/
theorem epsilon0_eq_veblen_one_zero : ε₀ = Ordinal.veblen 1 0 := rfl

/-! ### The step axis: the seed mostly fixed at 0, ⊥ of `Ordinal`, the iterated map varies
`Statement:` the table below varies the step `f` of `nfp f a` at the seed 0, ⊥ of `Ordinal`, except the
`ω * ·` row, which also uses the seed 1 (`Ordinal.nfp_mul_one`); `nfp_natOpow_eq_omega0` covers every
seed `a ≤ ω`. Contrast the seed axis, `first_cell_eq_Iic`: there the step `ω^·` is fixed and every seed
at or below ε₀ lands on ε₀. For exponential steps from 0: a natural base `b > 1` lands at ω
(`nfp_natOpow_eq_omega0`), a base `b ≥ ω` at ε₀ or above (`epsilon0_le_nfp_opow_of_omega0_le`), exactly
at ε₀ for `ω ≤ b < ε₀` (`nfp_opow_eq_epsilon0`) and strictly above it for `b ≥ ε₀`
(`epsilon0_lt_nfp_opow_of_epsilon0_le`). Together, every base `b > 1` lands at ω or at ε₀ or above
(`nfp_opow_eq_omega0_or_epsilon0_le`), at ω iff `b < ω` (`nfp_opow_eq_omega0_iff`). Sharper:
`lt_nfp_opow_of_one_lt`, `nfp_opow_eq_epsilon0_of_seed_le`, `nfp_epsilon_opow_eq_epsilon_succ`. -/

/-- `Statement:` for monotone `f` with `f x ≤ g x` at every `x`, `nfp f a ≤ nfp g a` at every seed `a`;
one way. -/
theorem nfp_le_nfp_of_le (f g : Ordinal.{u} → Ordinal.{u}) (hf : Monotone f)
    (hfg : ∀ x, f x ≤ g x) (a : Ordinal.{u}) : Ordinal.nfp f a ≤ Ordinal.nfp g a :=
  Ordinal.nfp_le fun n => (hf.iterate_le_of_le (fun x => hfg x) n a).trans (Ordinal.iterate_le_nfp g a n)

/-- `Statement:` for a natural number `b > 1`, every seed `a ≤ ω` has `nfp (b ^ ·) a = ω`. -/
theorem nfp_natOpow_eq_omega0 (b : ℕ) (hb : 1 < b) (a : Ordinal.{u}) (ha : a ≤ ω) :
    Ordinal.nfp (fun x => (b : Ordinal.{u}) ^ x) a = ω := by
  have hb' : (1 : Ordinal.{u}) < b := by exact_mod_cast hb
  have hn := Ordinal.isNormal_opow hb'
  refine le_antisymm (Ordinal.nfp_le_fp hn.strictMono.monotone ha
    (Ordinal.opow_omega0 hb' (Ordinal.natCast_lt_omega0 b)).le) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn'⟩ := Ordinal.lt_omega0.1 hlt
  have hfp := Ordinal.nfp_fp hn a
  rw [hn'] at hfp
  rw [Ordinal.opow_natCast] at hfp
  norm_cast at hfp
  exact absurd hfp (Nat.lt_pow_self hb).ne'

/-- `Statement:` for every ordinal `b ≥ ω`, the step `b ^ ·` from 0, ⊥ of `Ordinal`, reaches ε₀ or
above: `ε₀ ≤ nfp (b ^ ·) 0`, from `nfp_le_nfp_of_le` against `ω ^ ·` and
`nfp_seed_independent_below_epsilon0`. A lower bound only; equality is not stated. -/
theorem epsilon0_le_nfp_opow_of_omega0_le (b : Ordinal.{u}) (hb : ω ≤ b) :
    ε₀ ≤ Ordinal.nfp (fun x => b ^ x) 0 := by
  have h := nfp_le_nfp_of_le (fun x : Ordinal.{u} => ω ^ x) (fun x => b ^ x)
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.monotone
    (fun x => Ordinal.opow_le_opow_left x hb) 0
  rwa [nfp_seed_independent_below_epsilon0 0 (by simp)] at h

/-- `Statement:` for every ordinal base `b > 1`, the step `b ^ ·` from 0, ⊥ of `Ordinal`, lands at ω
or at ε₀ or above: a base below ω is a natural number `n > 1` (`nfp_natOpow_eq_omega0`), a base at or
above ω gives `epsilon0_le_nfp_opow_of_omega0_le`. No exponential base `b > 1` lands strictly between
ω and ε₀; which disjunct holds is `nfp_opow_eq_omega0_iff`. -/
theorem nfp_opow_eq_omega0_or_epsilon0_le (b : Ordinal.{u}) (hb : 1 < b) :
    Ordinal.nfp (fun x => b ^ x) 0 = ω ∨ ε₀ ≤ Ordinal.nfp (fun x => b ^ x) 0 := by
  rcases lt_or_ge b ω with h | h
  · left
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 h
    exact nfp_natOpow_eq_omega0 n (by exact_mod_cast hb) 0 (by simp)
  · exact Or.inr (epsilon0_le_nfp_opow_of_omega0_le b h)

/-- `Statement:` for every ordinal base `b > 1`, the step `b ^ ·` from 0, ⊥ of `Ordinal`, lands at ω
iff `b < ω`: the disjuncts of `nfp_opow_eq_omega0_or_epsilon0_le` are exclusive, decided by `b < ω`. -/
theorem nfp_opow_eq_omega0_iff (b : Ordinal.{u}) (hb : 1 < b) :
    Ordinal.nfp (fun x => b ^ x) 0 = ω ↔ b < ω := by
  refine ⟨fun h => lt_of_not_ge fun hω => ?_, fun h => ?_⟩
  · have h2 := epsilon0_le_nfp_opow_of_omega0_le b hω
    rw [h] at h2
    exact absurd h2 (not_le.2 (Ordinal.omega0_lt_epsilon 0))
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 h
    exact nfp_natOpow_eq_omega0 n (by exact_mod_cast hb) 0 (by simp)

/-- `Statement:` for every ordinal base `b` with `ω ≤ b < ε₀`, the step `b ^ ·` from 0, ⊥ of `Ordinal`,
lands exactly at ε₀: `b ^ ε₀ ≤ (ω ^ b) ^ ε₀ = ω ^ (b * ε₀) = ε₀`, through Mathlib's
`Ordinal.mul_omega0_opow_opow`, and `epsilon0_le_nfp_opow_of_omega0_le` gives the other side. -/
theorem nfp_opow_eq_epsilon0 (b : Ordinal.{u}) (hb : ω ≤ b) (hb' : b < ε₀) :
    Ordinal.nfp (fun x => b ^ x) 0 = ε₀ := by
  refine le_antisymm (Ordinal.nfp_le_fp (fun x y hxy => Ordinal.opow_le_opow_right
    (Ordinal.omega0_pos.trans_le hb) hxy) zero_le ?_)
    (epsilon0_le_nfp_opow_of_omega0_le b hb)
  have hmul : b * ε₀ = ε₀ := by
    conv_lhs => rw [← Ordinal.omega0_opow_epsilon 0, ← Ordinal.omega0_opow_epsilon 0]
    rw [Ordinal.mul_omega0_opow_opow (Ordinal.omega0_pos.trans_le hb)
      (by rwa [Ordinal.omega0_opow_epsilon, Ordinal.omega0_opow_epsilon]),
      Ordinal.omega0_opow_epsilon, Ordinal.omega0_opow_epsilon]
  calc b ^ ε₀ ≤ (ω ^ b) ^ ε₀ := Ordinal.opow_le_opow_left _ (Ordinal.right_le_opow b Ordinal.one_lt_omega0)
    _ = ω ^ (b * ε₀) := (Ordinal.opow_mul _ _ _).symm
    _ = ε₀ := by rw [hmul, Ordinal.omega0_opow_epsilon]

/-- `Statement:` for every ordinal base `b ≥ ε₀`, the step `b ^ ·` from 0, ⊥ of `Ordinal`, lands
strictly above ε₀: its third iterate is `b ^ b > b`. So the bound of
`epsilon0_le_nfp_opow_of_omega0_le` is an equality exactly below ε₀ (`nfp_opow_eq_epsilon0`). -/
theorem epsilon0_lt_nfp_opow_of_epsilon0_le (b : Ordinal.{u}) (hb : ε₀ ≤ b) :
    ε₀ < Ordinal.nfp (fun x => b ^ x) 0 := by
  have h1 : 1 < b :=
    (Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 0)).trans_le hb
  have hit : (fun x => b ^ x)^[3] 0 = b ^ b := by simp [Function.iterate_succ_apply']
  calc ε₀ ≤ b := hb
    _ = b ^ (1 : Ordinal.{u}) := (Ordinal.opow_one b).symm
    _ < b ^ b := (Ordinal.opow_lt_opow_iff_right h1).2 h1
    _ = _ := hit.symm
    _ ≤ _ := Ordinal.iterate_le_nfp _ _ 3

/-- `Statement:` for every ordinal base `b > 1` and every seed `a`, the step `b ^ ·` lands strictly
above the base itself: `b < nfp (b ^ ·) a`. At `b ≥ ε₀` this is sharper than
`epsilon0_lt_nfp_opow_of_epsilon0_le`. -/
theorem lt_nfp_opow_of_one_lt (b a : Ordinal.{u}) (h1 : 1 < b) :
    b < Ordinal.nfp (fun x => b ^ x) a := by
  have hmono : Monotone (fun x : Ordinal.{u} => b ^ x) :=
    fun x y hxy => Ordinal.opow_le_opow_right (zero_lt_one.trans h1) hxy
  have hit : (fun x => b ^ x)^[3] 0 = b ^ b := by simp [Function.iterate_succ_apply']
  calc b = b ^ (1 : Ordinal.{u}) := (Ordinal.opow_one b).symm
    _ < b ^ b := (Ordinal.opow_lt_opow_iff_right h1).2 h1
    _ = _ := hit.symm
    _ ≤ Ordinal.nfp (fun x => b ^ x) 0 := Ordinal.iterate_le_nfp _ _ 3
    _ ≤ _ := Ordinal.nfp_monotone hmono (zero_le (a := a))

-- Statement: CONTROL for `lt_nfp_opow_of_one_lt`, the base `b = 1`, outside `1 < b`: from 0 the step
-- `1 ^ ·` lands at 1, not above it.
example : ¬ (1 : Ordinal.{u}) < Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 := by
  have h1 : Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 = 1 := by
    simp only [Ordinal.one_opow]
    refine le_antisymm (Ordinal.nfp_le fun n => ?_) ?_
    · cases n with
      | zero => exact zero_le_one
      | succ k => simp [Function.iterate_succ_apply']
    · exact Ordinal.iterate_le_nfp (fun _ => (1 : Ordinal.{u})) 0 1
  rw [h1]; exact lt_irrefl _

-- Statement: at the base `succ ε₀`, `ε₀ < succ ε₀ < nfp (succ ε₀ ^ ·) 0`, so
-- `epsilon0_lt_nfp_opow_of_epsilon0_le` records a strictly weaker bound there.
example : ε₀ < Order.succ ε₀ ∧
    Order.succ (ε₀ : Ordinal.{u}) < Ordinal.nfp (fun x => (Order.succ ε₀ : Ordinal.{u}) ^ x) 0 :=
  ⟨Order.lt_succ _, lt_nfp_opow_of_one_lt _ _
    ((Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 0)).trans (Order.lt_succ _))⟩

/-- `Statement:` for every ordinal base `b` with `ω ≤ b < ε₀` and every seed `a ≤ ε₀`, the step `b ^ ·`
lands exactly at ε₀: `nfp_opow_eq_epsilon0` at the seed 0, ⊥ of `Ordinal`, carried to every seed in
`[0, ε₀]`, the base-`b` form of `first_cell_eq_Iic`'s `⊇`. -/
theorem nfp_opow_eq_epsilon0_of_seed_le (b a : Ordinal.{u}) (hb : ω ≤ b) (hb' : b < ε₀)
    (ha : a ≤ ε₀) : Ordinal.nfp (fun x => b ^ x) a = ε₀ := by
  have hn := Ordinal.isNormal_opow (Ordinal.one_lt_omega0.trans_le hb)
  have h0 := nfp_opow_eq_epsilon0 b hb hb'
  have hfix : b ^ ε₀ = ε₀ := by
    have := Ordinal.nfp_fp hn 0
    rwa [h0] at this
  refine le_antisymm (Ordinal.nfp_le_fp hn.strictMono.monotone ha (le_of_eq hfix)) ?_
  calc ε₀ = Ordinal.nfp (fun x => b ^ x) 0 := h0.symm
    _ ≤ _ := Ordinal.nfp_monotone hn.strictMono.monotone (zero_le (a := a))

-- Statement: CONTROL for `nfp_opow_eq_epsilon0_of_seed_le`, the seed `succ ε₀`, outside `a ≤ ε₀`, under
-- the base ω does not land at ε₀.
example : Ordinal.nfp (fun x => ω ^ x) (Order.succ (ε₀ : Ordinal.{u})) ≠ ε₀ := fun h => by
  have := Ordinal.le_nfp (fun x => ω ^ x) (Order.succ (ε₀ : Ordinal.{u}))
  rw [h] at this
  exact (Order.lt_succ (ε₀ : Ordinal.{u})).not_ge this

/-- `Statement:` for every index `o` and every seed `a ≤ ε_(o+1)`, the step `ε_o ^ ·` lands exactly at
`ε_(o+1)`. At the seed 0, ⊥ of `Ordinal`, the left side is the tetration `ε_o↑↑ω`, which Bancerek 2009
(Mizar `ORDINAL5`) states is the next epsilon number (`ZeroParadox/Ordinal/Epsilon0LeastFP.md`). `≤` because `ε_o ^ ε_(o+1) = ε_(o+1)`, through
Mathlib's `Ordinal.mul_omega0_opow_opow`; `≥` from `Ordinal.epsilon_add_one_eq_nfp`, `nfp_le_nfp_of_le`
and `lt_nfp_opow_of_one_lt`. -/
theorem nfp_epsilon_opow_eq_epsilon_succ (o a : Ordinal.{u})
    (ha : a ≤ Ordinal.epsilon (Order.succ o)) :
    Ordinal.nfp (fun x => Ordinal.epsilon o ^ x) a = Ordinal.epsilon (Order.succ o) := by
  have h1 : 1 < Ordinal.epsilon o := Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon o)
  have hn := Ordinal.isNormal_opow h1
  have hmul : Ordinal.epsilon o * Ordinal.epsilon (Order.succ o) =
      Ordinal.epsilon (Order.succ o) := by
    conv_lhs => rw [← Ordinal.omega0_opow_epsilon (Order.succ o),
      ← Ordinal.omega0_opow_epsilon (Order.succ o)]
    rw [Ordinal.mul_omega0_opow_opow (Ordinal.epsilon_pos o)
      (by rw [Ordinal.omega0_opow_epsilon, Ordinal.omega0_opow_epsilon]
          exact veblen_right_strictMono 1 (Order.lt_succ o)),
      Ordinal.omega0_opow_epsilon, Ordinal.omega0_opow_epsilon]
  have hfix : Ordinal.epsilon o ^ Ordinal.epsilon (Order.succ o) =
      Ordinal.epsilon (Order.succ o) := by
    conv_lhs => rw [← Ordinal.omega0_opow_epsilon o]
    rw [← Ordinal.opow_mul, hmul, Ordinal.omega0_opow_epsilon]
  refine le_antisymm (Ordinal.nfp_le_fp hn.strictMono.monotone ha (le_of_eq hfix)) ?_
  have hs : Ordinal.epsilon o + 1 ≤ Ordinal.nfp (fun x => Ordinal.epsilon o ^ x) a :=
    Order.add_one_le_of_lt (lt_nfp_opow_of_one_lt _ a h1)
  calc Ordinal.epsilon (Order.succ o)
      = Ordinal.nfp (fun x => ω ^ x) (Ordinal.epsilon o + 1) := by
        rw [Order.succ_eq_add_one, Ordinal.epsilon_add_one_eq_nfp]
    _ ≤ Ordinal.nfp (fun x => Ordinal.epsilon o ^ x) (Ordinal.epsilon o + 1) :=
        nfp_le_nfp_of_le _ _ (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.monotone
          (fun x => Ordinal.opow_le_opow_left x (Ordinal.omega0_lt_epsilon o).le) _
    _ ≤ _ := Ordinal.nfp_le_fp hn.strictMono.monotone hs (le_of_eq (Ordinal.nfp_fp hn a))

/-- `Statement:` for every base `b` with `ε_o ≤ b < ε_(o+1)` and every seed `a ≤ ε_(o+1)`, the step
`b ^ ·` lands exactly at `ε_(o+1)`: `nfp_eq_of_sandwich` with floor `ε_o ^ ·`
(`nfp_epsilon_opow_eq_epsilon_succ`) and `c ^ ε_(o+1) ≤ ε_(o+1)` for every `c < ε_(o+1)`. -/
theorem band_opow (o b a : Ordinal.{u}) (h1 : Ordinal.epsilon o ≤ b)
    (h2 : b < Ordinal.epsilon (Order.succ o)) (ha : a ≤ Ordinal.epsilon (Order.succ o)) :
    Ordinal.nfp (fun x => b ^ x) a = Ordinal.epsilon (Order.succ o) := by
  have hpos : ∀ c : Ordinal.{u}, 0 < c → Monotone (fun x : Ordinal.{u} => c ^ x) :=
    fun c hc x y hxy => Ordinal.opow_le_opow_right hc hxy
  have hb0 : 0 < b := (Ordinal.epsilon_pos o).trans_le h1
  have habs : ∀ c < Ordinal.epsilon (Order.succ o),
      c ^ Ordinal.epsilon (Order.succ o) ≤ Ordinal.epsilon (Order.succ o) := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [Ordinal.zero_opow (Ordinal.epsilon_pos _).ne']; exact zero_le
    have hc0' : 0 < c := pos_iff_ne_zero.2 hc0
    have hmul : c * Ordinal.epsilon (Order.succ o) = Ordinal.epsilon (Order.succ o) := by
      conv_lhs => rw [← Ordinal.omega0_opow_epsilon (Order.succ o),
        ← Ordinal.omega0_opow_epsilon (Order.succ o)]
      rw [Ordinal.mul_omega0_opow_opow hc0'
          (by rwa [Ordinal.omega0_opow_epsilon, Ordinal.omega0_opow_epsilon]),
        Ordinal.omega0_opow_epsilon, Ordinal.omega0_opow_epsilon]
    calc c ^ Ordinal.epsilon (Order.succ o) ≤ (ω ^ c) ^ Ordinal.epsilon (Order.succ o) :=
          Ordinal.opow_le_opow_left _ (Ordinal.right_le_opow c Ordinal.one_lt_omega0)
      _ = ω ^ (c * Ordinal.epsilon (Order.succ o)) := (Ordinal.opow_mul _ _ _).symm
      _ = _ := by rw [hmul, Ordinal.omega0_opow_epsilon]
  exact nfp_eq_of_sandwich (hpos _ (Ordinal.epsilon_pos o)) (hpos _ hb0)
    (fun x => Ordinal.opow_le_opow_left x h1) (nfp_epsilon_opow_eq_epsilon_succ o a ha).ge ha
    (habs b h2)

-- Statement: CONTROL for `band_opow`, the base `ε_(o+1)` at the top of the band, outside
-- `b < ε_(o+1)`, lands strictly above it (`lt_nfp_opow_of_one_lt`).
example (o : Ordinal.{u}) :
    Ordinal.nfp (fun x => Ordinal.epsilon (Order.succ o) ^ x) 0 ≠ Ordinal.epsilon (Order.succ o) :=
  (lt_nfp_opow_of_one_lt _ 0
    (Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon _))).ne'

-- Statement: at `o = 0`, the base ε₀ from 0, ⊥ of `Ordinal`, lands exactly at ε₁.
example : Ordinal.nfp (fun x => (ε₀ : Ordinal.{u}) ^ x) 0 = Ordinal.epsilon 1 := by
  have := nfp_epsilon_opow_eq_epsilon_succ (0 : Ordinal.{u}) 0 (zero_le (a := _))
  rwa [Order.succ_eq_add_one, zero_add] at this

-- Statement: CONTROL for `nfp_epsilon_opow_eq_epsilon_succ`, the base ω, not an epsilon number, from 0
-- lands at ε₀, not at ε₁.
example : Ordinal.nfp (fun x => ω ^ x) (0 : Ordinal.{u}) ≠ Ordinal.epsilon 1 := by
  rw [nfp_seed_independent_below_epsilon0 0 (zero_le (a := _))]
  exact (veblen_right_strictMono 1 zero_lt_one).ne

-- Statement: CONTROL for `nfp_epsilon_opow_eq_epsilon_succ`, the seed `succ ε_(o+1)`, outside
-- `a ≤ ε_(o+1)`: at every index `o` the step `ε_o ^ ·` from it does not land at `ε_(o+1)`.
example (o : Ordinal.{u}) :
    Ordinal.nfp (fun x => Ordinal.epsilon o ^ x) (Order.succ (Ordinal.epsilon (Order.succ o))) ≠
      Ordinal.epsilon (Order.succ o) := fun h => by
  have := Ordinal.le_nfp (fun x => Ordinal.epsilon o ^ x)
    (Order.succ (Ordinal.epsilon (Order.succ o)))
  rw [h] at this
  exact (Order.lt_succ _).not_ge this

/-- `Statement:` for every fixed point `e` of `α ↦ ω^α` and every `c < e`, `c ^ e ≤ e`. -/
theorem opow_le_of_omega0_opow_eq {c e : Ordinal.{u}} (he : ω ^ e = e) (hc : c < e) :
    c ^ e ≤ e := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have : e ≠ 0 := by rintro rfl; simp at he
    rw [Ordinal.zero_opow this]; exact zero_le
  have hc0' : 0 < c := pos_iff_ne_zero.2 hc0
  have hmul : c * e = e := by
    conv_lhs => rw [← he, ← he]
    rw [Ordinal.mul_omega0_opow_opow hc0' (by rwa [he, he]), he, he]
  calc c ^ e ≤ (ω ^ c) ^ e :=
        Ordinal.opow_le_opow_left _ (Ordinal.right_le_opow c Ordinal.one_lt_omega0)
    _ = ω ^ (c * e) := (Ordinal.opow_mul _ _ _).symm
    _ = e := by rw [hmul, he]

/-- `Statement:` for every ordinal base `b ≥ ω` and every seed `a ≤ nfp (ω ^ ·) (succ b)`,
`nfp (b ^ ·) a = nfp (ω ^ ·) (succ b)`. `≤` by `opow_le_of_omega0_opow_eq` at that fixed point; `≥`
because `nfp (b ^ ·) a` is above `b` (`lt_nfp_opow_of_one_lt`) and fixed by `b ^ ·`, hence by `ω ^ ·`
from above. -/
theorem nfp_opow_eq_nfp_omega0_opow_succ (b a : Ordinal.{u}) (hb : ω ≤ b)
    (ha : a ≤ Ordinal.nfp (fun x => ω ^ x) (Order.succ b)) :
    Ordinal.nfp (fun x => b ^ x) a = Ordinal.nfp (fun x => ω ^ x) (Order.succ b) := by
  have h1 : 1 < b := Ordinal.one_lt_omega0.trans_le hb
  have hnb := Ordinal.isNormal_opow h1
  have hnω := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  have hfe : ω ^ Ordinal.nfp (fun x => ω ^ x) (Order.succ b) =
      Ordinal.nfp (fun x => ω ^ x) (Order.succ b) := Ordinal.nfp_fp hnω _
  have hbe : b < Ordinal.nfp (fun x => ω ^ x) (Order.succ b) :=
    (Order.lt_succ b).trans_le (Ordinal.le_nfp _ _)
  refine le_antisymm
    (Ordinal.nfp_le_fp hnb.strictMono.monotone ha (opow_le_of_omega0_opow_eq hfe hbe)) ?_
  have hfs := Ordinal.nfp_fp hnb a
  exact Ordinal.nfp_le_fp hnω.strictMono.monotone
    (Order.succ_le_of_lt (lt_nfp_opow_of_one_lt b a h1))
    ((Ordinal.opow_le_opow_left _ hb).trans hfs.le)

/-- `Statement:` for every ordinal base `b ≥ ω`, from the seed 0, ⊥ of `Ordinal`,
`nfp (b ^ ·) 0 = nfp (ω ^ ·) (succ b)`. -/
theorem nfp_opow_zero_eq_nfp_omega0_opow_succ (b : Ordinal.{u}) (hb : ω ≤ b) :
    Ordinal.nfp (fun x => b ^ x) 0 = Ordinal.nfp (fun x => ω ^ x) (Order.succ b) :=
  nfp_opow_eq_nfp_omega0_opow_succ b 0 hb zero_le

/-- `Statement:` for every ordinal base `b ≥ ω`, from the seed 1,
`nfp (b ^ ·) 1 = nfp (ω ^ ·) (succ b)`. -/
theorem nfp_opow_one_eq_nfp_omega0_opow_succ (b : Ordinal.{u}) (hb : ω ≤ b) :
    Ordinal.nfp (fun x => b ^ x) 1 = Ordinal.nfp (fun x => ω ^ x) (Order.succ b) :=
  nfp_opow_eq_nfp_omega0_opow_succ b 1 hb
    ((Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (Order.lt_succ b))).trans (Ordinal.le_nfp _ _))

/-- `Statement:` for every ordinal base `b ≥ ω`,
`IsLeast {e | ω ^ e = e ∧ b < e} (nfp (b ^ ·) 0)`. -/
theorem isLeast_nfp_opow_zero (b : Ordinal.{u}) (hb : ω ≤ b) :
    IsLeast {e : Ordinal.{u} | ω ^ e = e ∧ b < e} (Ordinal.nfp (fun x => b ^ x) 0) := by
  rw [nfp_opow_zero_eq_nfp_omega0_opow_succ b hb]
  have hnω := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  refine ⟨⟨Ordinal.nfp_fp hnω _, (Order.lt_succ b).trans_le (Ordinal.le_nfp _ _)⟩, ?_⟩
  rintro e ⟨hfe, hbe⟩
  exact Ordinal.nfp_le_fp hnω.strictMono.monotone (Order.succ_le_of_lt hbe) hfe.le

-- Statement: at the base ω the target `nfp (ω ^ ·) (succ ω)` is ε₀.
example : Ordinal.nfp (fun x => ω ^ x) (Order.succ (ω : Ordinal.{u})) = ε₀ := by
  rw [← nfp_opow_zero_eq_nfp_omega0_opow_succ _ le_rfl]
  exact nfp_seed_independent_below_epsilon0 0 zero_le

-- Statement: at the base ε₀, itself an epsilon number, the target `nfp (ω ^ ·) (succ ε₀)` is ε₁.
example : Ordinal.nfp (fun x => ω ^ x) (Order.succ (ε₀ : Ordinal.{u})) = Ordinal.epsilon 1 := by
  rw [← nfp_opow_zero_eq_nfp_omega0_opow_succ _ (Ordinal.omega0_lt_epsilon 0).le]
  have := nfp_epsilon_opow_eq_epsilon_succ (0 : Ordinal.{u}) 0 (zero_le (a := _))
  rwa [Order.succ_eq_add_one, zero_add] at this

-- Statement: for `ε_o ≤ b < ε_(o+1)`, `nfp (ω ^ ·) (succ b) = ε_(o+1)`: `band_opow` at the seed 0
-- with `nfp_opow_zero_eq_nfp_omega0_opow_succ`.
example (o b : Ordinal.{u}) (h1 : Ordinal.epsilon o ≤ b)
    (h2 : b < Ordinal.epsilon (Order.succ o)) :
    Ordinal.nfp (fun x => ω ^ x) (Order.succ b) = Ordinal.epsilon (Order.succ o) := by
  rw [← nfp_opow_zero_eq_nfp_omega0_opow_succ b ((Ordinal.omega0_lt_epsilon o).le.trans h1)]
  exact band_opow o b 0 h1 h2 zero_le

-- Statement: CONTROL for `isLeast_nfp_opow_zero`, the non-strict reading at the base ε₀: the least
-- fixed point of `ω ^ ·` at or above ε₀ is ε₀, and it differs from `nfp (ε₀ ^ ·) 0`.
example : Ordinal.nfp (fun x => ω ^ x) (ε₀ : Ordinal.{u}) ≠
    Ordinal.nfp (fun x => (ε₀ : Ordinal.{u}) ^ x) 0 := by
  rw [Ordinal.nfp_eq_self (Ordinal.omega0_opow_epsilon 0)]
  exact (epsilon0_lt_nfp_opow_of_epsilon0_le _ le_rfl).ne

-- Statement: CONTROL for `nfp_opow_zero_eq_nfp_omega0_opow_succ`, the base 2, outside `ω ≤ b`:
-- `nfp (2 ^ ·) 0` is ω, which `ω ^ ·` does not fix, so it is not `nfp (ω ^ ·) (succ 2)`.
example : Ordinal.nfp (fun x => (2 : Ordinal.{u}) ^ x) 0 ≠
    Ordinal.nfp (fun x => ω ^ x) (Order.succ 2) := by
  rw [show Ordinal.nfp (fun x => (2 : Ordinal.{u}) ^ x) 0 = ω by
    exact_mod_cast nfp_natOpow_eq_omega0 2 (by norm_num) 0 (by simp)]
  intro h
  have hfix := Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
    (Order.succ (2 : Ordinal.{u}))
  rw [← h] at hfix
  have hlt : (ω : Ordinal.{u}) < ω ^ ω := by
    simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 Ordinal.one_lt_omega0
  exact hlt.ne' hfix

-- Statement: the base `b = ω ^ ω`, strictly above ω, lands exactly at ε₀ (`nfp_opow_eq_epsilon0`).
example : Ordinal.nfp (fun x => (ω ^ ω : Ordinal.{0}) ^ x) 0 = ε₀ :=
  nfp_opow_eq_epsilon0 _ (Ordinal.left_le_opow _ Ordinal.omega0_pos)
    (by simpa [Ordinal.omega0_opow_epsilon] using
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Ordinal.omega0_lt_epsilon 0))
-- Statement: CONTROL for `nfp_opow_eq_epsilon0`, the base `b = ε₀`, outside `b < ε₀`, lands strictly
-- above ε₀.
example : ε₀ < Ordinal.nfp (fun x => (ε₀ : Ordinal.{0}) ^ x) 0 :=
  epsilon0_lt_nfp_opow_of_epsilon0_le _ le_rfl

-- Statement: CONTROL for `nfp_opow_eq_omega0_or_epsilon0_le`, the base `b = 1`: from 0 the step
-- `1 ^ ·` lands at neither ω nor ε₀ or above.
example : Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 ≠ ω ∧
    ¬ ε₀ ≤ Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 := by
  have h1 : Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 = 1 := by
    simp only [Ordinal.one_opow]
    refine le_antisymm (Ordinal.nfp_le fun n => ?_) ?_
    · cases n with
      | zero => exact zero_le_one
      | succ k => simp [Function.iterate_succ_apply']
    · exact Ordinal.iterate_le_nfp (fun _ => (1 : Ordinal.{u})) 0 1
  rw [h1]
  exact ⟨Ordinal.one_lt_omega0.ne,
    not_le.2 (Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 0))⟩

-- Statement: CONTROL for `nfp_opow_eq_omega0_iff`, the base `b = 1`, outside `1 < b`: `1 < ω` holds and
-- the step `1 ^ ·` from 0 does not land at ω, so the biconditional fails there.
example : ¬ (Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 = ω ↔ (1 : Ordinal.{u}) < ω) := by
  have h1 : Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 = 1 := by
    simp only [Ordinal.one_opow]
    refine le_antisymm (Ordinal.nfp_le fun n => ?_) ?_
    · cases n with
      | zero => exact zero_le_one
      | succ k => simp [Function.iterate_succ_apply']
    · exact Ordinal.iterate_le_nfp (fun _ => (1 : Ordinal.{u})) 0 1
  rw [h1]
  exact fun h => Ordinal.one_lt_omega0.ne (h.2 Ordinal.one_lt_omega0)

-- Statement: CONTROL for `epsilon0_le_nfp_opow_of_omega0_le`, the base `b = 1`, below ω: the step
-- `1 ^ ·` from 0 reaches 1.
example : Ordinal.nfp (fun x : Ordinal.{u} => 1 ^ x) 0 = 1 := by
  simp only [Ordinal.one_opow]
  refine le_antisymm (Ordinal.nfp_le fun n => ?_) ?_
  · cases n with
    | zero => exact zero_le_one
    | succ k => simp [Function.iterate_succ_apply']
  · exact Ordinal.iterate_le_nfp (fun _ => (1 : Ordinal.{u})) 0 1

-- Statement: the step `2 ^ ·` from 0 reaches ω.
example : Ordinal.nfp (fun x => (2 : Ordinal.{u}) ^ x) 0 = ω := by
  exact_mod_cast nfp_natOpow_eq_omega0 2 (by norm_num) 0 (by simp)
-- Statement: the step `ω ^ ·` from 0 reaches ε₀ (`nfp_seed_independent_below_epsilon0`).
example : Ordinal.nfp (fun x => ω ^ x) (0 : Ordinal.{u}) = ε₀ :=
  nfp_seed_independent_below_epsilon0 0 (by simp)
-- Statement: Mathlib, the step `ω + ·` from 0 reaches `ω * ω` (`Ordinal.nfp_add_zero`).
example : Ordinal.nfp (fun x => ω + x) (0 : Ordinal.{u}) = ω * ω := Ordinal.nfp_add_zero ω
-- Statement: Mathlib, the step `ω * ·` fixes the seed 0 (`Ordinal.nfp_mul_zero`) and from the seed 1
-- reaches `ω ^ ω` (`Ordinal.nfp_mul_one`).
example : Ordinal.nfp (fun x => ω * x) (0 : Ordinal.{u}) = 0 ∧
    Ordinal.nfp (fun x => ω * x) (1 : Ordinal.{u}) = ω ^ ω :=
  ⟨Ordinal.nfp_mul_zero ω, Ordinal.nfp_mul_one Ordinal.omega0_pos⟩
-- Statement: Mathlib, the identity step fixes every seed (`Ordinal.nfp_id`).
example : Ordinal.nfp id (0 : Ordinal.{u}) = 0 := by rw [Ordinal.nfp_id]; rfl
-- Statement: `2 ^ x ≤ ω ^ x` at every `x`, and the destinations from 0 are ω < ε₀.
example : (∀ x : Ordinal.{0}, (2 : Ordinal.{0}) ^ x ≤ ω ^ x) ∧
    Ordinal.nfp (fun x => (2 : Ordinal.{0}) ^ x) 0 < Ordinal.nfp (fun x => ω ^ x) 0 := by
  refine ⟨fun x => Ordinal.opow_le_opow_left x (Ordinal.natCast_lt_omega0 2).le, ?_⟩
  rw [show Ordinal.nfp (fun x => (2 : Ordinal.{0}) ^ x) 0 = ω by
      exact_mod_cast nfp_natOpow_eq_omega0 2 (by norm_num) 0 (by simp),
    nfp_seed_independent_below_epsilon0 0 (by simp)]
  exact Ordinal.omega0_lt_epsilon 0
-- Statement: CONTROL, the map from steps to destinations is not injective: `2 ^ ·` and `3 ^ ·` differ
-- at 1, satisfy `2 ^ x ≤ 3 ^ x` at every `x`, and both reach ω from 0.
example : (fun x => (2 : Ordinal.{0}) ^ x) ≠ (fun x => (3 : Ordinal.{0}) ^ x) ∧
    (∀ x : Ordinal.{0}, (2 : Ordinal.{0}) ^ x ≤ 3 ^ x) ∧
    Ordinal.nfp (fun x => (2 : Ordinal.{0}) ^ x) 0 = Ordinal.nfp (fun x => (3 : Ordinal.{0}) ^ x) 0 := by
  refine ⟨fun h => ?_, fun x => Ordinal.opow_le_opow_left x (by norm_num), ?_⟩
  · have := congrFun h 1
    simp at this
  · rw [show Ordinal.nfp (fun x => (2 : Ordinal.{0}) ^ x) 0 = ω by
        exact_mod_cast nfp_natOpow_eq_omega0 2 (by norm_num) 0 (by simp),
      show Ordinal.nfp (fun x => (3 : Ordinal.{0}) ^ x) 0 = ω by
        exact_mod_cast nfp_natOpow_eq_omega0 3 (by norm_num) 0 (by simp)]
-- Statement: CONTROL, the successor step from 0 reaches ω, and `ω + 1 ≠ ω`, so that limit is not a fixed
-- point of the step; by `Ordinal.nfp_fp` (a normal step fixes its `nfp`), the successor step is not normal
-- (third conjunct).
example : Ordinal.nfp (fun x : Ordinal.{u} => x + 1) 0 = ω ∧ ω + 1 ≠ (ω : Ordinal.{u}) ∧
    ¬ Order.IsNormal (fun x : Ordinal.{u} => x + 1) := by
  have hit : ∀ n : ℕ, (fun x : Ordinal.{u} => x + 1)^[n] 0 = n := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; rfl
  have hω : Ordinal.nfp (fun x : Ordinal.{u} => x + 1) 0 = ω :=
    le_antisymm (Ordinal.nfp_le fun n => by rw [hit]; exact (Ordinal.natCast_lt_omega0 n).le)
      (Ordinal.omega0_le.2 fun n => by rw [← hit]; exact Ordinal.iterate_le_nfp _ _ n)
  refine ⟨hω, (lt_add_one ω).ne', fun hn => (lt_add_one (ω : Ordinal.{u})).ne' ?_⟩
  have := Ordinal.nfp_fp hn 0
  rwa [hω] at this

/-- `Statement:` for every ordinal base `b ≥ ω`, a fixed point `x` of `b ^ ·` is a fixed point of
`ω ^ ·` strictly above `b`. Cantor 1897, § 20, Theorem H, for an infinite base; earlier formalized in
Rocq as Gaia's `ord_epsilon_p13` (`ZeroParadox/Ordinal/Epsilon0LeastFP.md`). -/
theorem omega0_opow_eq_self_and_lt_of_opow_eq_self {b x : Ordinal.{u}} (hb : ω ≤ b)
    (hx : b ^ x = x) : ω ^ x = x ∧ b < x := by
  have h1 : 1 < b := Ordinal.one_lt_omega0.trans_le hb
  have hbx : b < x := by
    by_contra h
    push Not at h
    rcases eq_or_ne x 0 with rfl | hx0
    · simp at hx
    · have hxb : x = b :=
        le_antisymm h ((Ordinal.left_le_opow b (pos_iff_ne_zero.2 hx0)).trans hx.le)
      rw [hxb] at hx
      exact (Ordinal.left_lt_opow h1 h1).ne' hx
  exact ⟨le_antisymm ((Ordinal.opow_le_opow_left x hb).trans hx.le)
    (Ordinal.right_le_opow x Ordinal.one_lt_omega0), hbx⟩

/-- `Statement:` for every ordinal base `b > 1`, a fixed point `x` of `ω ^ ·` strictly above `b` is a
fixed point of `b ^ ·`. Cantor 1897, § 20, Theorem G, its power clause; earlier formalized in Rocq as
Gaia's `ord_epsilon_p9` (`ZeroParadox/Ordinal/Epsilon0LeastFP.md`). -/
theorem opow_eq_self_of_omega0_opow_eq_self {b x : Ordinal.{u}} (hb : 1 < b)
    (hx : ω ^ x = x) (hbx : b < x) : b ^ x = x :=
  le_antisymm (opow_le_of_omega0_opow_eq hx hbx) (Ordinal.right_le_opow x hb)

/-- `Statement:` for every ordinal base `b ≥ ω`, `b ^ x = x ↔ ω ^ x = x ∧ b < x`: the fixed points of
`b ^ ·` are exactly the epsilon numbers strictly above `b`. Cantor 1897, § 20, Theorems G and H; Gaia
states the two directions as separate lemmas (`ZeroParadox/Ordinal/Epsilon0LeastFP.md`). -/
theorem opow_eq_self_iff_omega0_opow_eq_self_and_lt {b x : Ordinal.{u}} (hb : ω ≤ b) :
    b ^ x = x ↔ ω ^ x = x ∧ b < x :=
  ⟨omega0_opow_eq_self_and_lt_of_opow_eq_self hb, fun ⟨hx, hbx⟩ =>
    opow_eq_self_of_omega0_opow_eq_self (Ordinal.one_lt_omega0.trans_le hb) hx hbx⟩

-- Statement: CONTROL for `opow_eq_self_iff_omega0_opow_eq_self_and_lt`, outside `ω ≤ b` with `1 < b`
-- kept: at the base 2, `2 ^ ω = ω` and `ω ^ ω ≠ ω`, so the biconditional fails.
example : ¬ ∀ b x : Ordinal.{u}, 1 < b → (b ^ x = x ↔ ω ^ x = x ∧ b < x) := by
  intro h
  have h2 : ((2 : ℕ) : Ordinal.{u}) ^ ω = ω := Ordinal.natCast_opow_omega0 (by norm_num)
  have hω : (ω : Ordinal.{u}) ^ ω ≠ ω :=
    (Ordinal.left_lt_opow Ordinal.one_lt_omega0 Ordinal.one_lt_omega0).ne'
  exact hω ((h _ ω (by exact_mod_cast (by norm_num : 1 < 2))).1 h2).1

-- Statement: CONTROL for `omega0_opow_eq_self_and_lt_of_opow_eq_self`, the same base 2: a fixed
-- point of `b ^ ·` with `1 < b < ω` need not be fixed by `ω ^ ·`.
example : ¬ ∀ b x : Ordinal.{u}, 1 < b → b ^ x = x → ω ^ x = x := by
  intro h
  exact (Ordinal.left_lt_opow Ordinal.one_lt_omega0 Ordinal.one_lt_omega0).ne'
    (h ((2 : ℕ) : Ordinal.{u}) ω (by exact_mod_cast (by norm_num : 1 < 2))
      (Ordinal.natCast_opow_omega0 (by norm_num)))

-- Statement: CONTROL for `opow_eq_self_iff_omega0_opow_eq_self_and_lt`, the non-strict `b ≤ x`: at
-- `b = x = ε₀`, ε₀ is fixed by `ω ^ ·` and `ε₀ ≤ ε₀`, and `ε₀ ^ ε₀ ≠ ε₀`.
example : ¬ ∀ b x : Ordinal.{u}, ω ≤ b → (b ^ x = x ↔ ω ^ x = x ∧ b ≤ x) := by
  intro h
  have h1 : (1 : Ordinal.{u}) < ε₀ := Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 0)
  exact (Ordinal.left_lt_opow h1 h1).ne'
    ((h ε₀ ε₀ (Ordinal.omega0_lt_epsilon 0).le).2 ⟨Ordinal.omega0_opow_epsilon 0, le_rfl⟩)

-- Statement: CONTROL for `opow_eq_self_of_omega0_opow_eq_self`, the base 1, outside `1 < b`: ε₀ is
-- fixed by `ω ^ ·` and above 1, and `1 ^ ε₀ = 1 ≠ ε₀`.
example : ¬ ∀ b x : Ordinal.{u}, ω ^ x = x → b < x → b ^ x = x := by
  intro h
  have h1 : (1 : Ordinal.{u}) < ε₀ := Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 0)
  have := h 1 ε₀ (Ordinal.omega0_opow_epsilon 0) h1
  rw [Ordinal.one_opow] at this
  exact h1.ne this

-- Statement: CONTROL for `opow_eq_self_of_omega0_opow_eq_self`, outside `b < x` with `1 < b` kept: at
-- `b = ε₁`, `x = ε₀`, ε₀ is fixed by `ω ^ ·` and `1 < ε₁`, and `ε₁ ^ ε₀ ≥ ε₁ > ε₀`.
example : ¬ ∀ b x : Ordinal.{u}, 1 < b → ω ^ x = x → b ^ x = x := by
  intro h
  have h1 : (1 : Ordinal.{u}) < Ordinal.epsilon 1 :=
    Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 1)
  exact ((veblen_right_strictMono 1 zero_lt_one).trans_le
    (Ordinal.left_le_opow _ (Ordinal.epsilon_pos 0))).ne'
    (h _ ε₀ h1 (Ordinal.omega0_opow_epsilon 0))

-- Statement: CONTROL for `opow_eq_self_of_omega0_opow_eq_self`, the base 1 at every fixed point `x` of
-- `ω ^ ·`: `1 ^ x ≠ x`.
example (x : Ordinal.{u}) (hx : ω ^ x = x) : (1 : Ordinal.{u}) ^ x ≠ x := by
  intro h
  rw [Ordinal.one_opow] at h
  subst h
  rw [Ordinal.opow_one] at hx
  exact Ordinal.one_lt_omega0.ne' hx

/-! ### The tower as a motion — the ordinal face of the die's stage/closure shape

UP is `nfp (ω^·)` and OVER is `a ↦ ω^a`, a `Motion` in the sense of `ZeroParadox/Die.lean`. The stages
`(ω^·)^[n] 0` are not landings and all close at ε₀. Indexed in `ZeroParadox/DieCannotBe.lean` § VIII. -/

/-- `Statement:` on `Ordinal`, UP is `nfp (ω^·)` and OVER is `a ↦ ω^a`. -/
noncomputable def ordinalTowerMotion : Motion Ordinal.{u} :=
  Motion.ofTotal (Ordinal.nfp fun a => ω ^ a)
    (fun x => Ordinal.nfp_eq_self (Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) x))
    (fun a b => b = ω ^ a)

/-- `Statement:` a landing of the ordinal motion is a fixed point of `α ↦ ω^α`. -/
theorem ordinalTowerMotion_isLanding_iff (a : Ordinal.{u}) :
    ordinalTowerMotion.IsLanding a ↔ ω ^ a = a := by
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  refine ⟨fun h => ?_, fun h => Part.mem_some_iff.2 (Ordinal.nfp_eq_self h).symm⟩
  have h' : a = Ordinal.nfp (fun a => ω ^ a) a := Part.mem_some_iff.1 h
  have hfp := Ordinal.nfp_fp hn a
  rwa [← h'] at hfp

/-- `Statement:` UP is unchanged along a step: `nfp (ω^·) (ω^a) = nfp (ω^·) a`. -/
theorem ordinalTowerMotion_upStepInvariant : ordinalTowerMotion.{u}.UpStepInvariant := by
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  intro a b hab
  have hb : b = ω ^ a := hab
  subst hb
  show Part.some (Ordinal.nfp (fun a => ω ^ a) a) = Part.some (Ordinal.nfp (fun a => ω ^ a) (ω ^ a))
  congr 1
  refine le_antisymm (Ordinal.nfp_monotone hn.strictMono.monotone (hn.strictMono.id_le a)) ?_
  exact Ordinal.nfp_le_fp hn.strictMono.monotone
    ((hn.strictMono.monotone (Ordinal.le_nfp _ a)).trans (le_of_eq (Ordinal.nfp_fp hn a)))
    (le_of_eq (Ordinal.nfp_fp hn a))

/-- `Statement:` the tower stages `(ω^·)^[n] 0` form a run. -/
theorem ordinalTowerMotion_isRun :
    ordinalTowerMotion.{u}.IsRun (fun n => (fun a : Ordinal.{u} => ω ^ a)^[n] 0) :=
  fun n => Function.iterate_succ_apply' _ n 0

/-- `Statement:` the tower stages have the stage/closure shape, with closure ε₀. -/
theorem ordinalTowerMotion_stageClosure :
    ordinalTowerMotion.{u}.StageClosure (Set.range fun n => (fun a : Ordinal.{u} => ω ^ a)^[n] 0)
      (Part.some ε₀) := by
  rintro _ ⟨n, rfl⟩
  have hlt := Ordinal.iterate_omega0_opow_lt_epsilon_zero.{u} n
  refine ⟨fun h => nothing_between_is_a_step _ hlt ((ordinalTowerMotion_isLanding_iff _).1 h), ?_⟩
  show Part.some (Ordinal.nfp (fun a => ω ^ a) _) = Part.some ε₀
  rw [nfp_seed_independent_below_epsilon0 _ hlt.le]

/-- `Statement:` and in the run form, with the same closure. -/
theorem ordinalTowerMotion_runClosure :
    ordinalTowerMotion.{u}.RunClosure (fun n => (fun a : Ordinal.{u} => ω ^ a)^[n] 0)
      (Part.some ε₀) :=
  ⟨ordinalTowerMotion_isRun, ordinalTowerMotion_stageClosure⟩

/-- `Statement:` UP does not lower: at 0, ⊥ of `Ordinal`, it gives ε₀, and `ε₀ ≤ 0` fails. -/
theorem ordinalTowerMotion_not_upLowers : ¬ ordinalTowerMotion.{u}.UpLowers := fun h =>
  epsilon0_ne_zero (nonpos_iff_eq_zero.1
    (h 0 ε₀ (Part.mem_some_iff.2 Ordinal.epsilon_zero_eq_nfp)))

/-- `Statement:` under `Motion.ofFun (ω ^ ·)` on `Ordinal`, `y` steps to itself only iff `y` is
    `Ordinal.epsilon o` for some `o`; both directions. -/
theorem opow_selfOnlyAt_iff_epsilon (y : Ordinal.{u}) :
    (Motion.ofFun fun a : Ordinal.{u} => ω ^ a).SelfOnlyAt y ↔ ∃ o, Ordinal.epsilon o = y := by
  rw [Motion.selfOnlyAt_ofFun_iff]
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  rw [← Ordinal.mem_range_deriv hn]
  simp only [Set.mem_range, Ordinal.epsilon_eq_deriv]

/-- `Statement:` in `ordinalTowerMotion`, `y` steps to itself only iff `y` is `Ordinal.epsilon o` for
    some `o`; both directions. -/
theorem ordinalTowerMotion_selfOnlyAt_iff (y : Ordinal.{u}) :
    ordinalTowerMotion.SelfOnlyAt y ↔ ∃ o, Ordinal.epsilon o = y := by
  rw [← opow_selfOnlyAt_iff_epsilon, Motion.selfOnlyAt_ofFun_iff]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, fun b hb => hb.trans h⟩⟩

/-- `Statement:` the exponent depth of a notation: `0` at `ONote.zero`, and one more than the
    exponent's depth at `oadd e n a`. -/
def onoteExpDepth : ONote → ℕ
  | ONote.zero => 0
  | ONote.oadd e _ _ => onoteExpDepth e + 1

/-- `Statement:` CONTROL: under `Motion.ofFun omegaPow` on `ONote`, no notation steps to itself
    only. -/
theorem onote_omegaPow_not_selfOnlyAt (x : ONote) : ¬ (Motion.ofFun omegaPow).SelfOnlyAt x := by
  rw [Motion.selfOnlyAt_ofFun_iff]
  intro h
  have := congrArg onoteExpDepth h
  simp only [omegaPow, onoteExpDepth] at this
  omega

-- Statement: CONTROL: under `Motion.ofFun (ω ^ ·)`, 0 of `Ordinal` does not step to itself only.
example : ¬ (Motion.ofFun fun a : Ordinal => Ordinal.omega0 ^ a).SelfOnlyAt 0 := by
  rw [Motion.selfOnlyAt_ofFun_iff]; exact bot_is_not_a_step

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox
#print axioms epsilon0_is_fixedpoint
#print axioms epsilon0_least_fixedpoint
#print axioms nothing_between_is_a_step
#print axioms bot_is_not_a_step
#print axioms nfp_seed_independent_below_epsilon0
#print axioms nfp_seed_one_eq_seed_bot
#print axioms nfp_seed_successor_cell
#print axioms seed_eq_of_nfp_eq_epsilon_limit
#print axioms first_cell_eq_Iic
#print axioms successor_cell_eq_Ioc
#print axioms limit_cell_eq_singleton
#print axioms epsilon_add_one_add_epsilon_succ
#print axioms cellIso
#print axioms successor_cell_width
#print axioms eps0_isPrincipal_add
#print axioms add_eps0
#print axioms tailIso
#print axioms tail_type
#print axioms isPrincipal_add_edge
#print axioms eps0_no_cover_below
#print axioms eps0_edge
#print axioms card_epsilon0
#print axioms epsilon0_ne_zero
#print axioms epsilon0_ne_bot
#print axioms epsilon0_eq_veblen_one_zero
#print axioms nfp_le_nfp_of_le
#print axioms nfp_natOpow_eq_omega0
#print axioms epsilon0_le_nfp_opow_of_omega0_le
#print axioms nfp_opow_eq_omega0_or_epsilon0_le
#print axioms nfp_opow_eq_omega0_iff
#print axioms nfp_opow_eq_epsilon0
#print axioms epsilon0_lt_nfp_opow_of_epsilon0_le
#print axioms lt_nfp_opow_of_one_lt
#print axioms nfp_opow_eq_epsilon0_of_seed_le
#print axioms nfp_epsilon_opow_eq_epsilon_succ
#print axioms band_opow
#print axioms opow_le_of_omega0_opow_eq
#print axioms nfp_opow_eq_nfp_omega0_opow_succ
#print axioms nfp_opow_zero_eq_nfp_omega0_opow_succ
#print axioms nfp_opow_one_eq_nfp_omega0_opow_succ
#print axioms isLeast_nfp_opow_zero
#print axioms omega0_opow_eq_self_and_lt_of_opow_eq_self
#print axioms opow_eq_self_of_omega0_opow_eq_self
#print axioms opow_eq_self_iff_omega0_opow_eq_self_and_lt
#print axioms ordinalTowerMotion
#print axioms ordinalTowerMotion_isLanding_iff
#print axioms ordinalTowerMotion_upStepInvariant
#print axioms ordinalTowerMotion_isRun
#print axioms ordinalTowerMotion_stageClosure
#print axioms ordinalTowerMotion_runClosure
#print axioms ordinalTowerMotion_not_upLowers
#print axioms opow_selfOnlyAt_iff_epsilon
#print axioms ordinalTowerMotion_selfOnlyAt_iff
#print axioms onoteExpDepth
#print axioms onote_omegaPow_not_selfOnlyAt
end PurityCheck
