-- cut points of an order approached from one side and not reached there (joints and dual joints), with ⊤ and 0 of ℝ≥0∞, ⊤ of ℕ∞, NInf's ∞, the valuation of ℤ_[2]'s 0, and ε₀ as instances; and the limit roles of a self-map from below and from above, tabulated with seven properties of the map.

import ZeroParadox.Die
import ZeroParadox.Ordinal.Epsilon0MinMax
import ZeroParadox.Valuation.Scale
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# Joints and dual joints (cut points of an order approached from one side and not reached there), and a table of the limit roles of a self-map from both ends

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
Cut points, joints, dual joints (§ I), exchanged by the order dual (§ II); exclusions (§ III); the ends
of `ℝ≥0∞` and `ℕ∞` (§ IV); order-reversing maps, the 2-adic pole (§ V); `PinnedLimit`, NInf's ∞, ε₀
(§ VI); limit roles by map property (§ VII). A shared shape only: no equation between these points.
-/

namespace ZeroParadox

/-! ### § I. Cut points, joints, dual joints
`Reading:` "joint" here names the order-theoretic shape only; whether it is the joint of Tim's
2026-10-22 read (`ZeroParadox/DieCannotBe.lean` § I) is not claimed. At the canonical cut of a linear
order, `IsJoint` is Mathlib's `Order.IsSuccLimit` and `IsDualJoint` is `Order.IsPredLimit`, and there an
arbitrary pair `(A, B)` gives no further points (the two `example`s after the definitions). -/

section Defs

variable {α : Type*} [Preorder α]

/-- `Statement:` `A` lies below `B`, and `x` is the least upper bound of `A` and the greatest lower
    bound of `B`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: a conjunction of Mathlib's `IsLUB` and `IsGLB` at one point
-- for a pair of sets; Mathlib's `DedekindCut` is the completion's cut, not a point of the carrier.
def IsCutPoint (A B : Set α) (x : α) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, a ≤ b) ∧ IsLUB A x ∧ IsGLB B x

/-- `Statement:` a cut point of `(A, B)` lying in `B`, with `A` nonempty and without a greatest
    element. -/
-- [ZP-CUSTOM] extends: IsCutPoint (ZeroParadox/Order/DieJoints.lean) | reason: the one-sided form
-- over an arbitrary pair, approached from below and not reached there; at the canonical cut
-- `(Set.Iio x, Set.Ici x)` of a linear order it is Mathlib's `Order.IsSuccLimit x`.
def IsJoint (A B : Set α) (x : α) : Prop :=
  IsCutPoint A B x ∧ A.Nonempty ∧ (¬ ∃ m, IsGreatest A m) ∧ x ∈ B

/-- `Statement:` a cut point of `(A, B)` lying in `A`, with `B` nonempty and without a least
    element. -/
-- [ZP-CUSTOM] extends: IsCutPoint (ZeroParadox/Order/DieJoints.lean) | reason: the mirror of
-- `IsJoint`, approached from above and not reached there; at the canonical cut
-- `(Set.Iic x, Set.Ioi x)` of a linear order it is Mathlib's `Order.IsPredLimit x`.
def IsDualJoint (A B : Set α) (x : α) : Prop :=
  IsCutPoint A B x ∧ B.Nonempty ∧ (¬ ∃ m, IsLeast B m) ∧ x ∈ A

end Defs

-- `Statement:` in a linear order, `a` is a joint of (`Set.Iio a`, `Set.Ici a`) iff `a` is a
-- successor limit (`Order.IsSuccLimit`), iff `a` is a joint of some pair; all directions. One of them
-- is Mathlib's `IsLUB.isSuccLimit_of_notMem`.
example {α : Type*} [LinearOrder α] (a : α) :
    (IsJoint (Set.Iio a) (Set.Ici a) a ↔ Order.IsSuccLimit a) ∧
      ((∃ A B, IsJoint A B a) ↔ Order.IsSuccLimit a) := by
  have out : ∀ A B, IsJoint A B a → Order.IsSuccLimit a := fun A B ⟨⟨_, hl, _⟩, hne, hng, _⟩ =>
    hl.isSuccLimit_of_notMem hne fun h => hng ⟨a, h, hl.1⟩
  have back : Order.IsSuccLimit a → IsJoint (Set.Iio a) (Set.Ici a) a := by
    intro h
    refine ⟨⟨fun x hx y hy => (le_of_lt hx).trans hy, h.isLUB_Iio, isGLB_Ici⟩, ?_, ?_, le_refl a⟩
    · obtain ⟨b, hb⟩ := not_isMin_iff.1 h.not_isMin; exact ⟨b, hb⟩
    · rintro ⟨m, hm, hmax⟩
      exact absurd (h.isLUB_Iio.2 hmax) (not_le.2 hm)
  exact ⟨⟨out _ _, back⟩, fun ⟨A, B, h⟩ => out A B h, fun h => ⟨_, _, back h⟩⟩

-- `Statement:` in a linear order, `a` is a dual joint of (`Set.Iic a`, `Set.Ioi a`) iff `a` is a
-- predecessor limit (`Order.IsPredLimit`), iff `a` is a dual joint of some pair; all directions.
example {α : Type*} [LinearOrder α] (a : α) :
    (IsDualJoint (Set.Iic a) (Set.Ioi a) a ↔ Order.IsPredLimit a) ∧
      ((∃ A B, IsDualJoint A B a) ↔ Order.IsPredLimit a) := by
  have out : ∀ A B, IsDualJoint A B a → Order.IsPredLimit a := fun A B ⟨⟨_, _, hg⟩, hne, hng, _⟩ =>
    hg.isPredLimit_of_notMem hne fun h => hng ⟨a, h, hg.1⟩
  have back : Order.IsPredLimit a → IsDualJoint (Set.Iic a) (Set.Ioi a) a := by
    intro h
    refine ⟨⟨fun x hx y hy => hx.trans (le_of_lt hy), isLUB_Iic, h.isGLB_Ioi⟩, ?_, ?_, le_refl a⟩
    · obtain ⟨b, hb⟩ := not_isMax_iff.1 h.not_isMax; exact ⟨b, hb⟩
    · rintro ⟨m, hm, hmin⟩
      exact absurd (h.isGLB_Ioi.2 hmin) (not_le.2 hm)
  exact ⟨⟨out _ _, back⟩, fun ⟨A, B, h⟩ => out A B h, fun h => ⟨_, _, back h⟩⟩

/-! ### § II. The order dual exchanges joints and dual joints
`Reading:` INVERSION. Q2: the arrow is the order; run backwards (`αᵒᵈ`) a joint reads as a dual
joint and back. Q1: the § IV pair, 0 and ⊤ of `ℝ≥0∞`, exchanged by `x ↦ x⁻¹` (§ V). -/

/-- `Statement:` `x` is a joint of `(B, A)` in `αᵒᵈ` iff it is a dual joint of `(A, B)` in `α`;
    both directions. -/
theorem isJoint_toDual_iff {α : Type*} [Preorder α] (A B : Set α) (x : α) :
    IsJoint (α := αᵒᵈ) (OrderDual.ofDual ⁻¹' B) (OrderDual.ofDual ⁻¹' A) (OrderDual.toDual x) ↔
      IsDualJoint A B x := by
  constructor
  · rintro ⟨⟨hAB, hl, hg⟩, hne, hng, hx⟩
    exact ⟨⟨fun a ha b hb => hAB b hb a ha, hg, hl⟩, hne, fun ⟨m, hm⟩ => hng ⟨m, hm⟩, hx⟩
  · rintro ⟨⟨hAB, hl, hg⟩, hne, hng, hx⟩
    exact ⟨⟨fun b hb a ha => hAB a ha b hb, hg, hl⟩, hne, fun ⟨m, hm⟩ => hng ⟨m, hm⟩, hx⟩
-- `Reading:` at the canonical cut (§ I) Mathlib's form is `Order.isSuccLimit_toDual_iff`.

/-- `Statement:` `x` is a dual joint of `(B, A)` in `αᵒᵈ` iff it is a joint of `(A, B)` in `α`;
    both directions. -/
theorem isDualJoint_toDual_iff {α : Type*} [Preorder α] (A B : Set α) (x : α) :
    IsDualJoint (α := αᵒᵈ) (OrderDual.ofDual ⁻¹' B) (OrderDual.ofDual ⁻¹' A) (OrderDual.toDual x) ↔
      IsJoint A B x := by
  constructor
  · rintro ⟨⟨hAB, hl, hg⟩, hne, hng, hx⟩
    exact ⟨⟨fun a ha b hb => hAB b hb a ha, hg, hl⟩, hne, fun ⟨m, hm⟩ => hng ⟨m, hm⟩, hx⟩
  · rintro ⟨⟨hAB, hl, hg⟩, hne, hng, hx⟩
    exact ⟨⟨fun b hb a ha => hAB a ha b hb, hg, hl⟩, hne, fun ⟨m, hm⟩ => hng ⟨m, hm⟩, hx⟩

/-! ### § III. Exclusions: a least point is never a joint; a well-order has no dual joint -/

/-- `Statement:` if `x` is least in a preorder, then `x` is a joint of no `(A, B)`. -/
theorem not_isJoint_of_isBot {α : Type*} [Preorder α] {x : α} (hx : IsBot x) (A B : Set α) :
    ¬ IsJoint A B x := by
  rintro ⟨⟨-, hl, -⟩, ⟨a, ha⟩, hng, -⟩
  exact hng ⟨a, ha, fun b hb => (hl.1 hb).trans (hx a)⟩
-- `Reading:` at the canonical cut (§ I) Mathlib's form is `IsMin.not_isSuccLimit`.

/-- `Statement:` if `x` is greatest in a preorder, then `x` is a dual joint of no `(A, B)`. -/
theorem not_isDualJoint_of_isTop {α : Type*} [Preorder α] {x : α} (hx : IsTop x) (A B : Set α) :
    ¬ IsDualJoint A B x := by
  rintro ⟨⟨-, -, hg⟩, ⟨b, hb⟩, hng, -⟩
  exact hng ⟨b, hb, fun c hc => (hx b).trans (hg.1 hc)⟩

/-- `Statement:` if a linear order is well-founded (`WellFoundedLT`), then nothing in it is a dual
    joint. -/
theorem not_isDualJoint_of_wellFoundedLT {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (A B : Set α) (x : α) : ¬ IsDualJoint A B x := by
  rintro ⟨-, hne, hng, -⟩
  obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := α)).has_min B hne
  exact hng ⟨m, hm, fun b hb => not_lt.1 (hmin b hb)⟩

-- `Statement:` the instance at `Ordinal`: nothing in `Ordinal` is a dual joint.
example (A B : Set Ordinal.{0}) (x : Ordinal.{0}) : ¬ IsDualJoint A B x :=
  not_isDualJoint_of_wellFoundedLT A B x

-- `Statement:` CONTROL: linearity is a premise. `Finset Bool` is well-founded and not linear, and
-- `∅` is a dual joint of (`{∅}`, `{{true}, {false}}`), whose two points are incomparable.
example : WellFoundedLT (Finset Bool) ∧
    IsDualJoint ({∅} : Set (Finset Bool)) {{true}, {false}} ∅ := by
  refine ⟨inferInstance, ⟨?_, isLUB_singleton, ?_, ?_⟩, ⟨{true}, Or.inl rfl⟩, ?_, rfl⟩
  · rintro a rfl b -
    exact Finset.empty_subset b
  · rintro b -
    exact Finset.empty_subset b
  · intro y hy b hb
    have h1 := hy (Or.inl rfl) hb
    have h2 := hy (Or.inr rfl) hb
    simp only [Finset.mem_singleton] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  · rintro ⟨m, hm, hmin⟩
    have h1 : m ≤ {true} := hmin (Or.inl rfl)
    have h2 : m ≤ {false} := hmin (Or.inr rfl)
    rcases hm with rfl | rfl
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)

/-! ### § IV. The ends of `ℝ≥0∞` and `ℕ∞` -/

/-- `Statement:` ⊤ of `ℝ≥0∞` is a joint of (the finite values, `{⊤}`). -/
theorem ennreal_top_isJoint : IsJoint {x : ENNReal | x ≠ ⊤} {⊤} (⊤ : ENNReal) := by
  refine ⟨⟨fun a _ b hb => hb ▸ le_top, ⟨fun _ _ => le_top, fun y hy => ?_⟩,
    ⟨fun b hb => hb ▸ le_rfl, fun y _ => le_top⟩⟩, ⟨0, ENNReal.zero_ne_top⟩, ?_, rfl⟩
  · by_contra h
    have hyt : y ≠ ⊤ := fun e => h (e ▸ le_rfl)
    have h1 : y + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hyt, ENNReal.one_ne_top⟩
    exact absurd (hy h1) (not_le.2 (ENNReal.lt_add_right hyt one_ne_zero))
  · rintro ⟨m, hm, hmax⟩
    have h1 : m + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hm, ENNReal.one_ne_top⟩
    exact absurd (hmax h1) (not_le.2 (ENNReal.lt_add_right hm one_ne_zero))

/-- `Statement:` 0 of `ℝ≥0∞` is a dual joint of (`{0}`, the positive values). -/
theorem ennreal_zero_isDualJoint : IsDualJoint {(0 : ENNReal)} {x : ENNReal | 0 < x} 0 := by
  refine ⟨⟨fun a ha b hb => ha ▸ hb.le, ⟨fun a ha => ha ▸ le_rfl, fun y hy => hy rfl⟩,
    ⟨fun b hb => zero_le, fun y hy => ?_⟩⟩, ⟨1, show (0 : ENNReal) < 1 from zero_lt_one⟩, ?_, rfl⟩
  · by_contra h
    have hpos : 0 < y := not_le.1 h
    have hyt : y ≠ ⊤ := fun e => absurd (hy (show (0 : ENNReal) < 1 from zero_lt_one))
      (by rw [e]; exact not_le.2 ENNReal.one_lt_top)
    have := hy (show (0 : ENNReal) < y / 2 from ENNReal.half_pos hpos.ne')
    exact absurd this (not_le.2 (ENNReal.half_lt_self hpos.ne' hyt))
  · rintro ⟨m, hm, hmin⟩
    have hm0 : m ≠ 0 := (show (0 : ENNReal) < m from hm).ne'
    by_cases hmt : m = ⊤
    · exact absurd (hmin (show (0 : ENNReal) < 1 from zero_lt_one))
        (by rw [hmt]; exact not_le.2 ENNReal.one_lt_top)
    · exact absurd (hmin (show (0 : ENNReal) < m / 2 from ENNReal.half_pos hm0))
        (not_le.2 (ENNReal.half_lt_self hm0 hmt))

-- `Statement:` 0 of `ℝ≥0∞` is ⊥ of `ℝ≥0∞`, so it is a joint of no `(A, B)` (`not_isJoint_of_isBot`).
example (A B : Set ENNReal) : ¬ IsJoint A B 0 := not_isJoint_of_isBot (fun _ => zero_le) A B

/-- `Statement:` on `ℝ≥0∞`, `x ↦ x⁻¹` reverses the order, sends ⊤ to 0 and 0 to ⊤, and `x⁻¹` is
    positive iff `x ≠ ⊤`. -/
theorem ennreal_inv_exchanges :
    (∀ a b : ENNReal, a⁻¹ ≤ b⁻¹ ↔ b ≤ a) ∧ (⊤ : ENNReal)⁻¹ = 0 ∧ (0 : ENNReal)⁻¹ = ⊤ ∧
      (∀ x : ENNReal, 0 < x⁻¹ ↔ x ≠ ⊤) :=
  ⟨fun _ _ => ENNReal.inv_le_inv, ENNReal.inv_top, ENNReal.inv_zero, fun _ => ENNReal.inv_pos⟩

/-- `Statement:` ⊤ of `ℕ∞` is a joint of (the finite values, `{⊤}`). -/
theorem enat_top_isJoint : IsJoint (Set.range (Nat.cast : ℕ → ℕ∞)) {⊤} (⊤ : ℕ∞) := by
  refine ⟨⟨fun a _ b hb => hb ▸ le_top, ⟨fun _ _ => le_top, fun y hy => ?_⟩,
    ⟨fun b hb => hb ▸ le_rfl, fun y _ => le_top⟩⟩, ⟨0, 0, rfl⟩, ?_, rfl⟩
  · induction y using ENat.recTopCoe with
    | top => exact le_rfl
    | coe k =>
      have := hy ⟨k + 1, rfl⟩
      exact absurd (by exact_mod_cast this : k + 1 ≤ k) (by omega)
  · rintro ⟨_, ⟨n, rfl⟩, hm⟩
    have := hm ⟨n + 1, rfl⟩
    exact absurd (by exact_mod_cast this : n + 1 ≤ n) (by omega)

/-! ### § V. Order-reversing maps, and the 2-adic pole -/

/-- `Statement:` if `f` is onto and `f a ≤ f b ↔ b ≤ a`, then `f` sends a dual joint `x` of `(A, B)`
    to a joint `f x` of `(f '' B, f '' A)`. -/
theorem isJoint_image_of_isDualJoint {α β : Type*} [Preorder α] [Preorder β] (f : α → β)
    (hf : ∀ a b, f a ≤ f b ↔ b ≤ a) (hs : Function.Surjective f) {A B : Set α} {x : α}
    (h : IsDualJoint A B x) : IsJoint (f '' B) (f '' A) (f x) := by
  obtain ⟨⟨hAB, hl, hg⟩, hne, hng, hx⟩ := h
  refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hne.image f, ?_, Set.mem_image_of_mem f hx⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    exact (hf b a).2 (hAB a ha b hb)
  · rintro _ ⟨b, hb, rfl⟩
    exact (hf b x).2 (hg.1 hb)
  · intro y hy
    obtain ⟨z, rfl⟩ := hs y
    exact (hf x z).2 (hg.2 fun b hb => (hf b z).1 (hy ⟨b, hb, rfl⟩))
  · rintro _ ⟨a, ha, rfl⟩
    exact (hf x a).2 (hl.1 ha)
  · intro y hy
    obtain ⟨z, rfl⟩ := hs y
    exact (hf z x).2 (hl.2 fun a ha => (hf z a).1 (hy ⟨a, ha, rfl⟩))
  · rintro ⟨_, ⟨m, hm, rfl⟩, hmax⟩
    exact hng ⟨m, hm, fun b hb => (hf b m).1 (hmax ⟨b, hb, rfl⟩)⟩

/-- `Statement:` under the same hypotheses on `f`, a joint `x` of `(A, B)` goes to a dual joint
    `f x` of `(f '' B, f '' A)`. -/
theorem isDualJoint_image_of_isJoint {α β : Type*} [Preorder α] [Preorder β] (f : α → β)
    (hf : ∀ a b, f a ≤ f b ↔ b ≤ a) (hs : Function.Surjective f) {A B : Set α} {x : α}
    (h : IsJoint A B x) : IsDualJoint (f '' B) (f '' A) (f x) := by
  obtain ⟨⟨hAB, hl, hg⟩, hne, hng, hx⟩ := h
  refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hne.image f, ?_, Set.mem_image_of_mem f hx⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    exact (hf b a).2 (hAB a ha b hb)
  · rintro _ ⟨b, hb, rfl⟩
    exact (hf b x).2 (hg.1 hb)
  · intro y hy
    obtain ⟨z, rfl⟩ := hs y
    exact (hf x z).2 (hg.2 fun b hb => (hf b z).1 (hy ⟨b, hb, rfl⟩))
  · rintro _ ⟨a, ha, rfl⟩
    exact (hf x a).2 (hl.1 ha)
  · intro y hy
    obtain ⟨z, rfl⟩ := hs y
    exact (hf z x).2 (hl.2 fun a ha => (hf z a).1 (hy ⟨a, ha, rfl⟩))
  · rintro ⟨_, ⟨m, hm, rfl⟩, hmin⟩
    exact hng ⟨m, hm, fun a ha => (hf m a).1 (hmin ⟨a, ha, rfl⟩)⟩

-- `Statement:` INVERSION on `ℝ≥0∞`: `x ↦ x⁻¹` sends 0's dual joint (`ennreal_zero_isDualJoint`) to a
-- joint at `0⁻¹`, which is ⊤ of `ℝ≥0∞` (`ennreal_inv_exchanges`).
example : IsJoint ((·⁻¹) '' {x : ENNReal | 0 < x}) ((·⁻¹) '' {(0 : ENNReal)}) (0 : ENNReal)⁻¹ :=
  isJoint_image_of_isDualJoint _ (fun _ _ => ENNReal.inv_le_inv) (fun y => ⟨y⁻¹, inv_inv y⟩)
    ennreal_zero_isDualJoint

/-- `Statement:` on ℤ_[2], `q2Val` reverses the norm order, ℤ_[2]'s 0 has least norm, and its
    `q2Val` is ⊤ of `ℕ∞`, a joint of (the finite values, `{⊤}`). -/
theorem q2Val_zero_isJoint :
    (∀ x y : ℤ_[2], q2Val x ≤ q2Val y ↔ ‖y‖ ≤ ‖x‖) ∧ (∀ x : ℤ_[2], ‖(0 : ℤ_[2])‖ ≤ ‖x‖) ∧
      q2Val 0 = ⊤ ∧ IsJoint (Set.range (Nat.cast : ℕ → ℕ∞)) {⊤} (q2Val 0) := by
  refine ⟨q2Val_le_iff_norm_le, fun x => by rw [norm_zero]; exact norm_nonneg x, q2Val_bot, ?_⟩
  rw [q2Val_bot]
  exact enat_top_isJoint

/-! ### § VI. `PinnedLimit` gives a joint; NInf's ∞ and ε₀ -/

/-- `Statement:` in a partial order, if `c` occupies `PinnedLimit g s c`, then `c` is a joint of
    (the stages, the fixed points of `g`); one way. -/
theorem PinnedLimit.isJoint {α : Type*} [PartialOrder α] {g : α → α} {s : ℕ → α} {c : α}
    (h : PinnedLimit g s c) : IsJoint (Set.range s) {x | g x = x} c := by
  obtain ⟨hlub, hnot, hleast, -⟩ := h
  refine ⟨⟨fun a ha b hb => (hlub.1 ha).trans (hleast.2 hb), hlub, hleast.isGLB⟩, ⟨s 0, 0, rfl⟩,
    ?_, hleast.1⟩
  rintro ⟨m, hm, hmax⟩
  exact hnot (by rw [hlub.unique ⟨hmax, fun _ hy => hy hm⟩]; exact hm)

-- `Statement:` CONTROL: antisymmetry is a premise. Die.lean § XXIV's `Bool` preorder occupant of
-- `PinnedLimit id` (all points related) is no joint: its stages `{false}` have a greatest element.
example : ∃ inst : Preorder Bool, @PinnedLimit Bool inst id (fun _ => false) true ∧
    ¬ @IsJoint Bool inst (Set.range fun _ : ℕ => false) {x | id x = x} true :=
  ⟨{ le := fun _ _ => True, le_refl := fun _ => trivial, le_trans := fun _ _ _ _ _ => trivial,
      lt := fun _ _ => False, lt_iff_le_not_ge := fun _ _ => by simp },
    ⟨⟨fun _ _ => trivial, fun _ _ => trivial⟩, fun ⟨_, h⟩ => by simp at h, ⟨rfl, fun _ _ => trivial⟩,
      fun _ _ _ => trivial⟩,
    fun ⟨_, _, hng, _⟩ => hng ⟨false, ⟨0, rfl⟩, fun _ _ => trivial⟩⟩

/-- `Statement:` NInf's `∞` is a joint of (the finite stages, `{∞}`). -/
theorem NInf.infty_isJoint : IsJoint (Set.range NInf.ofNat) {NInf.infty} NInf.infty := by
  have h := NInf.pinnedLimitUnique_succ.2.1.isJoint
  have e : {x : NInf | NInf.succ x = x} = {NInf.infty} := Set.ext fun x => NInf.succ_fixed_iff x
  rwa [e] at h

-- `Statement:` ⊤ of `WithTop ℕ` is a joint of (the finite stages, the fixed points of `· + 1`), by
-- `pinnedLimitUnique_withTop`.
example : IsJoint (Set.range fun n : ℕ => (n : WithTop ℕ)) {x : WithTop ℕ | x + 1 = x} ⊤ :=
  pinnedLimitUnique_withTop.2.1.isJoint

universe u in
/-- `Statement:` ε₀ is a joint of (the ω-tower from ⊥ of `Ordinal`, the fixed points of `ω^·`). -/
theorem epsilon0_isJoint :
    IsJoint (Set.range fundamentalSeq.{u}) {o : Ordinal.{u} | Ordinal.omega0 ^ o = o}
      epsilonZero :=
  epsilon0_pinnedLimit.{u}.2.isJoint

-- `Statement:` something lies strictly above ε₀ in `Ordinal`, so it is no greatest point; and
-- ε₀ ≠ ⊥ of `Ordinal` (`epsilon0_ne_bot`): neither end.
example : epsilonZero.{0} < Order.succ epsilonZero ∧ epsilonZero.{0} ≠ ⊥ :=
  ⟨Order.lt_succ _, epsilon0_ne_bot⟩

-- `Statement:` CONTROL: the shape alone is not special to ε₀: ω is a joint of (the naturals, `Set.Ici ω`).
example : IsJoint (Set.range (Nat.cast : ℕ → Ordinal.{0})) (Set.Ici Ordinal.omega0) Ordinal.omega0 := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨fun _ hb => hb, fun y hy => hy (Set.mem_Ici.2 le_rfl)⟩⟩, ⟨0, 0, rfl⟩, ?_,
    Set.mem_Ici.2 le_rfl⟩
  · rintro _ ⟨n, rfl⟩ b hb; exact (Ordinal.natCast_lt_omega0 n).le.trans hb
  · rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le
  · intro y hy; exact Ordinal.omega0_le.2 fun n => hy ⟨n, rfl⟩
  · rintro ⟨_, ⟨n, rfl⟩, hm⟩
    have := hm ⟨n + 1, rfl⟩
    simp at this

-- `Statement:` CONTROL (no cut point at ε₀): against the fixed points at or above ε₁, the ω-tower has no cut point
-- at ε₀.
example : ¬ IsCutPoint (Set.range fundamentalSeq.{0})
    {o : Ordinal.{0} | Ordinal.omega0 ^ o = o ∧ Ordinal.epsilon 1 ≤ o} (Ordinal.epsilon 0) := by
  rintro ⟨_, _, hglb⟩
  have h1 : Ordinal.epsilon 1 ∈ lowerBounds
      {o : Ordinal.{0} | Ordinal.omega0 ^ o = o ∧ Ordinal.epsilon 1 ≤ o} := fun _ h => h.2
  exact absurd (hglb.2 h1) (not_le.2 (Ordinal.veblen_right_strictMono 1 zero_lt_one))

-- `Reading:` CARRIER. ε₀ ≠ ⊥ of `Ordinal` (`epsilon0_ne_bot`); ε₀, ⊤ of `ℝ≥0∞`, ⊤ of `ℕ∞` and
-- NInf's `∞` share the joint shape on four carriers, and no equation across them is well-typed.

/-! ### § VII. The limit roles of a self-map from both ends, tabulated with seven properties of the map
`Reading:` INVERSION. A role is reached from below along a climbing run, or from above when the same
map is read in `αᵒᵈ`; in a partial order an occupant is a joint or a dual joint. "Increasing" and
"decreasing" compare `g x` with `g (g x)`; they are not `Monotone` and `Antitone`. Sources: `ZeroParadox/Order/DieJoints.md`. -/

/-- `Statement:` in a partial order, if `c` occupies `PinnedLimitAbove g s c`, then `c` is a joint of
    (the stages, the fixed points of `g` at or above `s 0`); one way. -/
theorem PinnedLimitAbove.isJoint {α : Type*} [PartialOrder α] {g : α → α} {s : ℕ → α} {c : α}
    (h : PinnedLimitAbove g s c) : IsJoint (Set.range s) {x | g x = x ∧ s 0 ≤ x} c := by
  obtain ⟨hlub, hnot, hleast, -⟩ := h
  refine ⟨⟨fun a ha b hb => (hlub.1 ha).trans (hleast.2 hb), hlub, hleast.isGLB⟩, ⟨s 0, 0, rfl⟩,
    ?_, hleast.1⟩
  rintro ⟨m, hm, hmax⟩
  exact hnot (by rw [hlub.unique ⟨hmax, fun _ hy => hy hm⟩]; exact hm)

/-- `Statement:` in a partial order, if `c` occupies `PinnedLimitAbove` for `g` read in `αᵒᵈ`, then in
    `α` it is a dual joint of (the fixed points of `g` at or below `s 0`, the stages); one way. -/
theorem PinnedLimitAbove.isDualJoint {α : Type*} [PartialOrder α] {g : α → α} {s : ℕ → αᵒᵈ}
    {c : αᵒᵈ} (h : PinnedLimitAbove (OrderDual.toDual ∘ g ∘ OrderDual.ofDual) s c) :
    IsDualJoint {x | g x = x ∧ x ≤ OrderDual.ofDual (s 0)} (Set.range (OrderDual.ofDual ∘ s))
      (OrderDual.ofDual c) :=
  (isJoint_toDual_iff _ _ _).1 h.isJoint

section Roles

variable {α : Type*} [Preorder α]

/-- `Statement:` some run of `g` has an occupant of `PinnedLimitAbove` (the relative role). -/
-- [ZP-CUSTOM] extends: PinnedLimitAbove (ZeroParadox/Die.lean) | reason: the role with its run and
-- occupant quantified away, a yes/no property of the map.
def ReachedFromBelow (g : α → α) : Prop :=
  ∃ s c, (Motion.ofFun g).IsRun s ∧ PinnedLimitAbove g s c

/-- `Statement:` some run of `g` has an occupant of `PinnedLimit` (the strict role). -/
-- [ZP-CUSTOM] extends: PinnedLimit (ZeroParadox/Die.lean) | reason: as `ReachedFromBelow`, with the
-- least fixed point of the whole carrier.
def StrictlyReachedFromBelow (g : α → α) : Prop :=
  ∃ s c, (Motion.ofFun g).IsRun s ∧ PinnedLimit g s c

/-- `Statement:` `ReachedFromBelow` for `g` read in `αᵒᵈ`. -/
-- [ZP-CUSTOM] extends: ReachedFromBelow (ZeroParadox/Order/DieJoints.lean) | reason: the same role
-- at the other end; in a partial order the occupant is a dual joint (`PinnedLimitAbove.isDualJoint`).
def ReachedFromAbove (g : α → α) : Prop :=
  ReachedFromBelow (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)

/-- `Statement:` `StrictlyReachedFromBelow` for `g` read in `αᵒᵈ`. -/
-- [ZP-CUSTOM] extends: StrictlyReachedFromBelow (ZeroParadox/Order/DieJoints.lean) | reason: the
-- same role at the other end.
def StrictlyReachedFromAbove (g : α → α) : Prop :=
  StrictlyReachedFromBelow (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)

/-- `Statement:` the strict role from below implies the relative one; one way. At the other end it is
    this theorem in `αᵒᵈ`. -/
theorem StrictlyReachedFromBelow.reachedFromBelow {g : α → α} (h : StrictlyReachedFromBelow g) :
    ReachedFromBelow g :=
  let ⟨s, c, hs, hc⟩ := h
  ⟨s, c, hs, hc.toAbove⟩

private def ClimbingRunsStop (g : α → α) : Prop :=
  ∀ t : ℕ → α, (∀ n, t (n + 1) = g (t n)) → Monotone t → ∃ N, ∀ n, N ≤ n → t n = t N

end Roles

section Exclusions

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

private theorem climbingRunsStop_of_decreasing {g : α → α} (h : ∀ x, g (g x) ≤ g x) :
    ClimbingRunsStop g := fun t ht hm =>
  ⟨1, fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      refine le_antisymm ?_ (hm (by omega))
      rw [ht n, ih, ht 0]; exact h _⟩

private theorem climbingRunsStop_of_finite [Finite α] (g : α → α) : ClimbingRunsStop g :=
  fun t _ hm => by
    obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition (⟨t, hm⟩ : ℕ →o α)
    exact ⟨N, fun n hn => (hN n hn).symm⟩

private theorem ClimbingRunsStop.prodMap {g : α → α} {h : β → β} (hg : ClimbingRunsStop g)
    (hh : ClimbingRunsStop h) : ClimbingRunsStop (Prod.map g h) := fun t ht hm => by
  obtain ⟨N, hN⟩ := hg (fun n => (t n).1) (fun n => congrArg Prod.fst (ht n)) fun _ _ q => (hm q).1
  obtain ⟨M, hM⟩ := hh (fun n => (t n).2) (fun n => congrArg Prod.snd (ht n)) fun _ _ q => (hm q).2
  refine ⟨max N M, fun n hn => Prod.ext ?_ ?_⟩
  · exact (hN n (by omega)).trans (hN _ (by omega)).symm
  · exact (hM n (by omega)).trans (hM _ (by omega)).symm

/-- `Statement:` in a partial order, if a run `s` of `g` has `g (g x) ≤ g x` at one stage `x = s k`, the
    start `s 0` for instance, then nothing occupies `PinnedLimitAbove g s`; one way. No monotonicity of
    `g` is assumed. -/
theorem not_pinnedLimitAbove_of_map_map_le {g : α → α} {s : ℕ → α} (hs : (Motion.ofFun g).IsRun s)
    {k : ℕ} (h : g (g (s k)) ≤ g (s k)) (c : α) : ¬ PinnedLimitAbove g s c := by
  rintro ⟨hl, hn, -, hm⟩
  have hs' : ∀ n, s (n + 1) = g (s n) := hs
  have h1 : s (k + 2) = s (k + 1) :=
    le_antisymm (by rw [hs' (k + 1), hs' k]; exact h) (hm (Nat.le_succ _))
  have hk : ∀ n, s (k + 1 + n) = s (k + 1) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc, hs' (k + 1 + n), ih, ← hs' (k + 1), h1]
  refine hn ⟨k + 1, le_antisymm (hl.1 ⟨_, rfl⟩) (hl.2 ?_)⟩
  rintro _ ⟨n, rfl⟩
  exact (hm (Nat.le_add_left n (k + 1))).trans (hk n).le

/-- `Statement:` the other end, by order dual: if a run `s` of `g` read in `αᵒᵈ` has `g x ≤ g (g x)` in
    `α` at one stage `x = s k`, then nothing occupies `PinnedLimitAbove` along it; one way. -/
theorem not_pinnedLimitAbove_dual_of_le_map_map {g : α → α} {s : ℕ → αᵒᵈ}
    (hs : (Motion.ofFun (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)).IsRun s) {k : ℕ}
    (h : g (OrderDual.ofDual (s k)) ≤ g (g (OrderDual.ofDual (s k)))) (c : αᵒᵈ) :
    ¬ PinnedLimitAbove (OrderDual.toDual ∘ g ∘ OrderDual.ofDual) s c :=
  not_pinnedLimitAbove_of_map_map_le hs h c

/-- `Statement:` in a partial order, if `g (g x) ≤ g x` for every `x`, then no run of `g` reaches the
    role from below; one way. No monotonicity is assumed. -/
theorem not_reachedFromBelow_of_decreasing {g : α → α} (h : ∀ x, g (g x) ≤ g x) :
    ¬ ReachedFromBelow g :=
  fun ⟨s, c, hs, hc⟩ => not_pinnedLimitAbove_of_map_map_le hs (h (s 0)) c hc

/-- `Statement:` in a partial order, if `g x ≤ g (g x)` for every `x`, then no run of `g` reaches the
    role from above; one way. -/
theorem not_reachedFromAbove_of_increasing {g : α → α} (h : ∀ x, g x ≤ g (g x)) :
    ¬ ReachedFromAbove g :=
  fun ⟨s, c, hs, hc⟩ => not_pinnedLimitAbove_dual_of_le_map_map hs (h (OrderDual.ofDual (s 0))) c hc

/-- `Statement:` on a lattice, if a self-map `g` has the relative role from below and from above, then
    it is not idempotent, extensive, contractive, tensive, dually tensive, increasing or decreasing; one
    way. No monotonicity is assumed. -/
theorem not_property_of_reached_both {α : Type*} [Lattice α] {g : α → α}
    (hb : ReachedFromBelow g) (ha : ReachedFromAbove g) :
    (¬ ∀ x, g (g x) = g x) ∧ (¬ ∀ x, x ≤ g x) ∧ (¬ ∀ x, g x ≤ x) ∧ (¬ ∀ x, g x = g (x ⊓ g x)) ∧
      (¬ ∀ x, g x = g (x ⊔ g x)) ∧ (¬ ∀ x, g x ≤ g (g x)) ∧ ¬ ∀ x, g (g x) ≤ g x := by
  have hd : ¬ ∀ x, g (g x) ≤ g x := fun h => not_reachedFromBelow_of_decreasing h hb
  have hi : ¬ ∀ x, g x ≤ g (g x) := fun h => not_reachedFromAbove_of_increasing h ha
  refine ⟨fun h => hd fun x => (h x).le, fun h => hi fun x => h _, fun h => hd fun x => h _,
    fun h => ?_, fun h => ?_, hi, hd⟩
  · obtain ⟨s, c, hs, hc⟩ := ha
    have hd0 : s 0 ≤ (OrderDual.toDual ∘ g ∘ OrderDual.ofDual) (s 0) :=
      (hc.2.2.2 (Nat.zero_le 1)).trans (hs 0).le
    have h0 : g (OrderDual.ofDual (s 0)) ≤ OrderDual.ofDual (s 0) := hd0
    have e := h (OrderDual.ofDual (s 0))
    rw [inf_eq_right.2 h0] at e
    exact not_pinnedLimitAbove_dual_of_le_map_map hs e.le c hc
  · obtain ⟨s, c, hs, hc⟩ := hb
    have h0 : s 0 ≤ g (s 0) := (hc.2.2.2 (Nat.zero_le 1)).trans (hs 0).le
    have e := h (s 0)
    rw [sup_eq_right.2 h0] at e
    exact not_pinnedLimitAbove_of_map_map_le hs e.ge c hc

private theorem reached_fst {g : α → α} {h : β → β} (hh : ClimbingRunsStop h) {s : ℕ → α × β}
    {c : α × β} (hs : ∀ n, s (n + 1) = Prod.map g h (s n)) (hl : IsLUB (Set.range s) c)
    (hn : c ∉ Set.range s) (hm : Monotone s) :
    (∀ n, (s (n + 1)).1 = g (s n).1) ∧ IsLUB (Set.range fun n => (s n).1) c.1 ∧
      (c.1 ∉ Set.range fun n => (s n).1) ∧ Monotone fun n => (s n).1 := by
  have m1 : Monotone fun n => (s n).1 := fun _ _ q => (hm q).1
  have l1 : IsLUB (Set.range fun n => (s n).1) c.1 := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact (hl.1 ⟨n, rfl⟩).1, fun b hb => ?_⟩
    exact (hl.2 (show (b, c.2) ∈ upperBounds (Set.range s) by
      rintro _ ⟨n, rfl⟩; exact ⟨hb ⟨n, rfl⟩, (hl.1 ⟨n, rfl⟩).2⟩)).1
  refine ⟨fun n => congrArg Prod.fst (hs n), l1, ?_, m1⟩
  rintro ⟨k, hk⟩
  have hk' : (s k).1 = c.1 := hk
  obtain ⟨N, hN⟩ := hh (fun n => (s n).2) (fun n => congrArg Prod.snd (hs n)) fun _ _ q => (hm q).2
  have e1 : (s (max k N)).1 = c.1 := le_antisymm (l1.1 ⟨_, rfl⟩) (hk' ▸ m1 (le_max_left k N))
  have hub : (c.1, (s N).2) ∈ upperBounds (Set.range s) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨l1.1 ⟨n, rfl⟩, ?_⟩
    rcases le_total n N with a | a
    · exact (hm a).2
    · exact (hN n a).le
  have e2 : (s (max k N)).2 = c.2 :=
    le_antisymm (hl.1 ⟨_, rfl⟩).2 ((hl.2 hub).2.trans (hm (le_max_right k N)).2)
  exact hn ⟨max k N, Prod.ext e1 e2⟩

private theorem isLUB_range_prodMk {s : ℕ → α} {c : α} (m : β) (hl : IsLUB (Set.range s) c) :
    IsLUB (Set.range fun n => (s n, m)) (c, m) :=
  ⟨by rintro _ ⟨n, rfl⟩; exact ⟨hl.1 ⟨n, rfl⟩, le_rfl⟩, fun b hb =>
    ⟨hl.2 (by rintro _ ⟨n, rfl⟩; exact (hb ⟨n, rfl⟩).1), (hb ⟨0, rfl⟩).2⟩⟩

private theorem reachedFromBelow_prodMap {g : α → α} {h : β → β} (hh : ClimbingRunsStop h)
    (hf : ∃ m, IsLeast {x | h x = x} m) : ReachedFromBelow (Prod.map g h) ↔ ReachedFromBelow g := by
  constructor
  · rintro ⟨s, c, hs, hl, hn, ⟨⟨hx, h0⟩, hmin⟩, hm⟩
    obtain ⟨a, b, d, e⟩ := reached_fst hh hs hl hn hm
    have hx2 : h c.2 = c.2 := congrArg Prod.snd (show Prod.map g h c = c from hx)
    exact ⟨fun n => (s n).1, c.1, a, b, d, ⟨⟨congrArg Prod.fst hx, h0.1⟩, fun x ⟨y1, y2⟩ =>
      (hmin (show (x, c.2) ∈ {x | Prod.map g h x = x ∧ s 0 ≤ x} from
        ⟨Prod.ext y1 hx2, y2, h0.2⟩)).1⟩, e⟩
  · rintro ⟨s, c, hs, hl, hn, ⟨⟨hx, h0⟩, hmin⟩, hm⟩
    obtain ⟨m, hm1, -⟩ := hf
    exact ⟨fun n => (s n, m), (c, m), fun n => Prod.ext (hs n) hm1.symm, isLUB_range_prodMk m hl,
      fun ⟨n, q⟩ => hn ⟨n, congrArg Prod.fst q⟩, ⟨⟨Prod.ext hx hm1, h0, le_rfl⟩, fun y hy =>
        ⟨hmin ⟨congrArg Prod.fst hy.1, hy.2.1⟩, hy.2.2⟩⟩, fun _ _ q => ⟨hm q, le_rfl⟩⟩

private theorem strictlyReachedFromBelow_prodMap {g : α → α} {h : β → β} (hh : ClimbingRunsStop h)
    (hf : ∃ m, IsLeast {x | h x = x} m) :
    StrictlyReachedFromBelow (Prod.map g h) ↔ StrictlyReachedFromBelow g := by
  constructor
  · rintro ⟨s, c, hs, hl, hn, ⟨hx, hmin⟩, hm⟩
    obtain ⟨a, b, d, e⟩ := reached_fst hh hs hl hn hm
    have hx2 : h c.2 = c.2 := congrArg Prod.snd (show Prod.map g h c = c from hx)
    exact ⟨fun n => (s n).1, c.1, a, b, d, ⟨congrArg Prod.fst hx, fun x y1 =>
      (hmin (show (x, c.2) ∈ {x | Prod.map g h x = x} from Prod.ext y1 hx2)).1⟩, e⟩
  · rintro ⟨s, c, hs, hl, hn, ⟨hx, hmin⟩, hm⟩
    obtain ⟨m, hm1, hm2⟩ := hf
    exact ⟨fun n => (s n, m), (c, m), fun n => Prod.ext (hs n) hm1.symm, isLUB_range_prodMk m hl,
      fun ⟨n, q⟩ => hn ⟨n, congrArg Prod.fst q⟩, ⟨Prod.ext hx hm1, fun y hy =>
        ⟨hmin (congrArg Prod.fst hy), hm2 (congrArg Prod.snd hy)⟩⟩, fun _ _ q => ⟨hm q, le_rfl⟩⟩

end Exclusions

section Transport

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

private theorem ReachedFromBelow.map {g : α → α} {k : β → β} (e : α ≃o β)
    (h : ∀ x, e (g x) = k (e x)) : ReachedFromBelow g → ReachedFromBelow k := by
  rintro ⟨s, c, hs, l, n, ⟨⟨hf, h0⟩, hm⟩, mo⟩
  refine ⟨fun n => e (s n), e c, fun n => ?_, ?_, fun ⟨m, hh⟩ => n ⟨m, e.injective hh⟩,
    ⟨⟨?_, e.monotone h0⟩, ?_⟩, e.monotone.comp mo⟩
  · show e (s (n + 1)) = k (e (s n)); rw [← h]; exact congrArg e (hs n)
  · rw [show Set.range (fun n => e (s n)) = e '' Set.range s from Set.range_comp e s]
    exact e.isLUB_image'.2 l
  · show k (e c) = e c; rw [← h]; exact congrArg e hf
  · rintro y ⟨hy, h1⟩
    exact e.le_symm_apply.1 (hm ⟨e.injective (by rw [h, e.apply_symm_apply]; exact hy),
      e.le_symm_apply.2 h1⟩)

private theorem StrictlyReachedFromBelow.map {g : α → α} {k : β → β} (e : α ≃o β)
    (h : ∀ x, e (g x) = k (e x)) : StrictlyReachedFromBelow g → StrictlyReachedFromBelow k := by
  rintro ⟨s, c, hs, l, n, ⟨hf, hm⟩, mo⟩
  refine ⟨fun n => e (s n), e c, fun n => ?_, ?_, fun ⟨m, hh⟩ => n ⟨m, e.injective hh⟩, ⟨?_, ?_⟩,
    e.monotone.comp mo⟩
  · show e (s (n + 1)) = k (e (s n)); rw [← h]; exact congrArg e (hs n)
  · rw [show Set.range (fun n => e (s n)) = e '' Set.range s from Set.range_comp e s]
    exact e.isLUB_image'.2 l
  · show k (e c) = e c; rw [← h]; exact congrArg e hf
  · intro y hy
    exact e.le_symm_apply.1 (hm (show g (e.symm y) = e.symm y from
      e.injective (by rw [h, e.apply_symm_apply]; exact hy)))

private def dualTripleIso : (α × β × γᵒᵈ)ᵒᵈ ≃o γ × βᵒᵈ × αᵒᵈ where
  toFun x := (OrderDual.ofDual (OrderDual.ofDual x).2.2, OrderDual.toDual (OrderDual.ofDual x).2.1,
    OrderDual.toDual (OrderDual.ofDual x).1)
  invFun y := OrderDual.toDual (OrderDual.ofDual y.2.2, OrderDual.ofDual y.2.1, OrderDual.toDual y.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩

end Transport

/-- `Statement:` the eleven yes/no columns of a self-map of a lattice: idempotent, extensive,
    contractive, tensive, dually tensive, increasing, decreasing (B. Ganter, Order 40 (2023), p. 459;
    under other names H. Heijmans, SIAM Review 37 (1995), Definition 4.1),
    then the relative and strict roles from below, and the same two from above. -/
-- [ZP-CUSTOM] no Mathlib analog located as of 2026-12-25 (searches: `LEAN_CUSTOM_REGISTRY.md`) | reason: a pattern of the table, with each of the seven properties
-- spelled out; Mathlib bundles extensive with idempotent (`ClosureOperator`, `Nucleus`) and names
-- idempotent alone (`IsIdempotentElem`).
def HasPattern {α : Type*} [Lattice α] (g : α → α) (idem ext contr tens dtens incr decr below
    belowStrict above aboveStrict : Bool) : Prop :=
  ((∀ x, g (g x) = g x) ↔ idem) ∧ ((∀ x, x ≤ g x) ↔ ext) ∧ ((∀ x, g x ≤ x) ↔ contr) ∧
    ((∀ x, g x = g (x ⊓ g x)) ↔ tens) ∧ ((∀ x, g x = g (x ⊔ g x)) ↔ dtens) ∧
    ((∀ x, g x ≤ g (g x)) ↔ incr) ∧ ((∀ x, g (g x) ≤ g x) ↔ decr) ∧
    (ReachedFromBelow g ↔ below) ∧ (StrictlyReachedFromBelow g ↔ belowStrict) ∧
    (ReachedFromAbove g ↔ above) ∧ (StrictlyReachedFromAbove g ↔ aboveStrict)

/-- `Statement:` the rules on a pattern: the first seven clauses are Ganter's Theorem 1 with its duals
    (clauses 6 and 7 in an equivalent form, the `example` below), the
    next two are strict implies relative at each end, the last two are the exclusions. -/
-- [ZP-CUSTOM] no Mathlib analog located as of 2026-12-25 (searches: `LEAN_CUSTOM_REGISTRY.md`) | reason: the implication list of the table as a decidable condition.
abbrev PatternRules (idem ext contr tens dtens incr decr below belowStrict above aboveStrict : Bool) :
    Prop :=
  (idem ↔ incr ∧ decr) ∧ (ext → tens) ∧ (tens → incr) ∧ (contr → dtens) ∧ (dtens → decr) ∧
    (ext → decr → dtens) ∧ (contr → incr → tens) ∧ (belowStrict → below) ∧ (aboveStrict → above) ∧
    (decr → ¬ below) ∧ (incr → ¬ above)

-- `Statement:` given clauses 1 to 5, clauses 6 and 7 say the same as Ganter's item 4 and its dual, which
-- have idempotent in place of decreasing and of increasing.
example : ∀ idem ext contr tens dtens incr decr : Bool, (idem ↔ incr ∧ decr) → (ext → tens) →
    (tens → incr) → (contr → dtens) → (dtens → decr) →
    (((ext → decr → dtens) ∧ (contr → incr → tens)) ↔
      ((ext → idem → dtens) ∧ (contr → idem → tens))) := by
  decide

/-- `Statement:` for a monotone self-map of a lattice, in any universe, its pattern satisfies
    `PatternRules`; one way. Completeness is not assumed. -/
theorem HasPattern.rules {α : Type*} [Lattice α] {g : α → α} (m : Monotone g)
    {idem ext contr tens dtens incr decr below belowStrict above aboveStrict : Bool}
    (h : HasPattern g idem ext contr tens dtens incr decr below belowStrict above aboveStrict) :
    PatternRules idem ext contr tens dtens incr decr below belowStrict above aboveStrict := by
  obtain ⟨hi, hx, hk, ht, hs, hu, hd, hr, he, hr', he'⟩ := h
  simp only [PatternRules, ← hi, ← hx, ← hk, ← ht, ← hs, ← hu, ← hd, ← hr, ← he, ← hr', ← he']
  exact ⟨⟨fun h => ⟨fun y => (h y).ge, fun y => (h y).le⟩, fun h y => le_antisymm (h.2 y) (h.1 y)⟩,
    fun h y => by rw [inf_eq_left.2 (h y)], fun h y => (h y).le.trans (m inf_le_right),
    fun h y => by rw [sup_eq_left.2 (h y)], fun h y => (m le_sup_right).trans (h y).ge,
    fun h h' y => by rw [sup_eq_right.2 (h y)]; exact le_antisymm (h _) (h' y),
    fun h h' y => by rw [inf_eq_right.2 (h y)]; exact le_antisymm (h' y) (h _),
    StrictlyReachedFromBelow.reachedFromBelow, StrictlyReachedFromBelow.reachedFromBelow,
    not_reachedFromBelow_of_decreasing, not_reachedFromAbove_of_increasing⟩

private def FiniteColumns {α : Type} [Lattice α] (h : α → α) (x k t s u d : Bool) : Prop :=
  Monotone h ∧ ((∀ x, x ≤ h x) ↔ x) ∧ ((∀ x, h x ≤ x) ↔ k) ∧ ((∀ x, h x = h (x ⊓ h x)) ↔ t) ∧
    ((∀ x, h x = h (x ⊔ h x)) ↔ s) ∧ ((∀ x, h x ≤ h (h x)) ↔ u) ∧ ((∀ x, h (h x) ≤ h x) ↔ d)

private def meetTop (x : Bool × Bool) : Bool × Bool := (true, x.1 && x.2)
private def joinBot (x : Bool × Bool) : Bool × Bool := (false, x.1 || x.2)

set_option maxHeartbeats 1000000 in
-- the `Decidable` instances on the product carriers `Bool × Bool × Bool × Bool` and `Fin 3 × Fin 3`
-- are large
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
private theorem finite_witnesses :
    FiniteColumns (id : Bool → Bool) true true true true true true ∧
    FiniteColumns (fun _ : Bool => true) true false true true true true ∧
    FiniteColumns (fun _ : Bool => false) false true true true true true ∧
    FiniteColumns (fun _ : Fin 3 => 1) false false true true true true ∧
    FiniteColumns joinBot false false false true true true ∧
    FiniteColumns meetTop false false true false true true ∧
    FiniteColumns (Prod.map joinBot meetTop) false false false false true true ∧
    FiniteColumns (![1, 2, 2] : Fin 3 → Fin 3) true false true false true false ∧
    FiniteColumns (![1, 2, 2, 2] : Fin 4 → Fin 4) false false true false true false ∧
    FiniteColumns (Prod.map joinBot (![1, 2, 2] : Fin 3 → Fin 3)) false false false false true false ∧
    FiniteColumns (![0, 0, 1] : Fin 3 → Fin 3) false true false true false true ∧
    FiniteColumns (![1, 1, 1, 2] : Fin 4 → Fin 4) false false false true false true ∧
    FiniteColumns (Prod.map meetTop (![0, 0, 1] : Fin 3 → Fin 3)) false false false false false true ∧
    FiniteColumns (Prod.map (![1, 2, 2] : Fin 3 → Fin 3) (![0, 0, 1] : Fin 3 → Fin 3)) false false false false false false := by
  unfold FiniteColumns Monotone
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem exists_finiteColumns {i x k t s u d r e r' e' : Bool}
    (h : PatternRules i x k t s u d r e r' e') :
    ∃ (β : Type) (_ : CompleteLattice β) (_ : Finite β) (h : β → β), FiniteColumns h x k t s u d := by
  have mk : ∀ {β : Type} [L : Lattice β] [BoundedOrder β] [Fintype β] {h : β → β},
      FiniteColumns h x k t s u d → ∃ (β : Type) (_ : CompleteLattice β) (_ : Finite β) (h : β → β),
        FiniteColumns h x k t s u d :=
    fun {β} _ _ _ {h} w => ⟨β, Fintype.toCompleteLattice β, inferInstance, h, w⟩
  obtain ⟨-, h1, h2, h3, h4, h5, h6, -⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := finite_witnesses
  cases x <;> cases k <;> cases t <;> cases s <;> cases u <;> cases d <;> first
    | exact absurd (h1 rfl) (by decide)
    | exact absurd (h2 rfl) (by decide)
    | exact absurd (h3 rfl) (by decide)
    | exact absurd (h4 rfl) (by decide)
    | exact absurd (h5 rfl rfl) (by decide)
    | exact absurd (h6 rfl rfl) (by decide)
    | exact mk w1 | exact mk w2 | exact mk w3 | exact mk w4 | exact mk w5 | exact mk w6
    | exact mk w7 | exact mk w8 | exact mk w9 | exact mk w10 | exact mk w11 | exact mk w12
    | exact mk w13 | exact mk w14

private theorem enat_pinnedLimitAbove {g : ℕ∞ → ℕ∞} {s : ℕ → ℕ} (hm : StrictMono s) (hg : g ⊤ = ⊤)
    (hf : ∀ y, g y = y → ((s 0 : ℕ) : ℕ∞) ≤ y → y = ⊤) :
    PinnedLimitAbove g (fun n => (s n : ℕ∞)) ⊤ := by
  refine ⟨⟨fun _ _ => le_top, fun b hb => ?_⟩, ?_, ⟨⟨hg, le_top⟩, fun y hy => (hf y hy.1 hy.2).ge⟩,
    fun a b h => Nat.cast_le.2 (hm.monotone h)⟩
  · induction b using ENat.recTopCoe with
    | top => exact le_rfl
    | coe n =>
      have h1 : ((s (n + 1) : ℕ) : ℕ∞) ≤ n := hb ⟨n + 1, rfl⟩
      have h2 : s (n + 1) ≤ n := Nat.cast_le.1 h1
      have h3 : n + 1 ≤ s (n + 1) := hm.le_apply
      omega
  · rintro ⟨n, hn⟩; exact ENat.natCast_ne_top _ hn

private theorem enat_addOne_strictlyReached : StrictlyReachedFromBelow fun x : ℕ∞ => x + 1 := by
  have fix : ∀ y : ℕ∞, y + 1 = y → y = ⊤ := fun y h => by
    induction y using ENat.recTopCoe with
    | top => rfl
    | coe n => exact absurd (by exact_mod_cast h : n + 1 = n) (by omega)
  have h := enat_pinnedLimitAbove (g := fun x => x + 1) (s := id) strictMono_id (top_add 1)
    fun y h _ => fix y h
  exact ⟨_, ⊤, fun n => Nat.cast_succ n, h.1, h.2.1,
    ⟨top_add 1, fun y hy => (fix y hy).ge⟩, h.2.2.2⟩

private theorem exists_climbing {r e : Bool} (h : e → r) :
    ∃ (β : Type) (_ : CompleteLattice β) (g : β →o β), (∀ x, x ≤ g x) ∧
      (r = false → ∀ x, g x ≤ x) ∧ (ReachedFromBelow g ↔ r) ∧ (StrictlyReachedFromBelow g ↔ e) := by
  cases r <;> cases e
  · have q : ¬ ReachedFromBelow (OrderHom.id : Unit →o Unit) :=
      fun ⟨s, c, _, hc⟩ => not_pinnedLimitAbove_of_finite _ s c hc
    exact ⟨Unit, inferInstance, OrderHom.id, fun _ => le_rfl, fun _ _ => le_rfl,
      iff_of_false q (by decide), iff_of_false (fun h => q h.reachedFromBelow) (by decide)⟩
  · exact absurd (h rfl) (by decide)
  · have fix : ∀ y : ℕ∞, y + y = y → y = 0 ∨ y = ⊤ := fun y h => by
      induction y using ENat.recTopCoe with
      | top => exact Or.inr rfl
      | coe n =>
        have : n + n = n := by exact_mod_cast h
        exact Or.inl (by rw [show n = 0 by omega]; rfl)
    have b := enat_pinnedLimitAbove (g := fun x => x + x) (s := fun n => 2 ^ n)
      (pow_right_strictMono₀ (by norm_num)) (top_add _) fun y h h0 => (fix y h).resolve_left
        fun hy => by rw [hy] at h0; simp at h0
    refine ⟨ℕ∞, inferInstance, ⟨fun x => x + x, fun a b h => add_le_add h h⟩,
      fun x => le_self_add, fun h => absurd h (by decide),
      iff_of_true ⟨_, _, fun n => ?_, b⟩ rfl, iff_of_false ?_ (by decide)⟩
    · show ((2 ^ (n + 1) : ℕ) : ℕ∞) = ((2 ^ n : ℕ) : ℕ∞) + ((2 ^ n : ℕ) : ℕ∞)
      rw [← Nat.cast_add]; congr 1; ring
    · rintro ⟨s, c, -, hl, hn, ⟨-, hmin⟩, -⟩
      have hc : c ≤ 0 := hmin (add_zero 0)
      exact hn ⟨0, le_antisymm (hl.1 ⟨0, rfl⟩) (hc.trans bot_le)⟩
  · exact ⟨ℕ∞, inferInstance, ⟨fun x => x + 1, fun a b h => add_le_add h le_rfl⟩,
      fun x => le_self_add, fun h => absurd h (by decide),
      iff_of_true enat_addOne_strictlyReached.reachedFromBelow rfl,
      iff_of_true enat_addOne_strictlyReached rfl⟩

private theorem hasPattern_prodMap {A H B : Type} [CompleteLattice A] [CompleteLattice H]
    [CompleteLattice B] [Finite H] {g : A →o A} {h : H → H} {k : B →o B}
    {i x kk t s u d r e r' e' : Bool} (hR : PatternRules i x kk t s u d r e r' e')
    (xg : ∀ y, y ≤ g y) (cg : r = false → ∀ y, g y ≤ y) (rg : ReachedFromBelow g ↔ r)
    (eg : StrictlyReachedFromBelow g ↔ e) (hh : FiniteColumns h x kk t s u d)
    (xk : ∀ y, y ≤ k y) (ck : r' = false → ∀ y, k y ≤ y) (rk : ReachedFromBelow k ↔ r')
    (ek : StrictlyReachedFromBelow k ↔ e') :
    HasPattern (Prod.map g (Prod.map h (OrderDual.toDual ∘ k ∘ OrderDual.ofDual)))
      i x kk t s u d r e r' e' := by
  obtain ⟨ri, xt, tu, ks, sd, -, -, -, -, dr, ur⟩ := hR
  obtain ⟨mh, h1, h2, h3, h4, h5, h6⟩ := hh
  set k' : Bᵒᵈ → Bᵒᵈ := OrderDual.toDual ∘ k ∘ OrderDual.ofDual with hk'
  have gfix : d = true → ∀ y, g y = y := fun q y =>
    le_antisymm (cg (Bool.eq_false_iff.2 (dr q)) y) (xg y)
  have kfix : u = true → ∀ y, k' y = y := fun q y =>
    congrArg OrderDual.toDual (le_antisymm (ck (Bool.eq_false_iff.2 (ur q)) _) (xk _))
  have k'le : ∀ y, k' y ≤ y := fun y => xk (OrderDual.ofDual y)
  have cIncr : (∀ y, Prod.map g (Prod.map h k') y ≤
      Prod.map g (Prod.map h k') (Prod.map g (Prod.map h k') y)) ↔ u = true :=
    ⟨fun q => h5.1 fun y => (q (⊥, y, ⊥)).2.1, fun q y =>
      ⟨xg _, h5.2 q _, (kfix q (k' y.2.2)).ge⟩⟩
  have cDecr : (∀ y, Prod.map g (Prod.map h k') (Prod.map g (Prod.map h k') y) ≤
      Prod.map g (Prod.map h k') y) ↔ d = true :=
    ⟨fun q => h6.1 fun y => (q (⊥, y, ⊥)).2.1, fun q y =>
      ⟨(gfix q (g y.1)).le, h6.2 q _, k'le _⟩⟩
  have s1 : ClimbingRunsStop (Prod.map h k') :=
    (climbingRunsStop_of_finite h).prodMap (climbingRunsStop_of_decreasing fun y => k'le _)
  have l1 : ∃ m, IsLeast {y | Prod.map h k' y = y} m :=
    ⟨_, (OrderHom.prodMap ⟨h, mh⟩ (OrderHom.dual k)).isLeast_lfp⟩
  let h' : Hᵒᵈ → Hᵒᵈ := OrderDual.toDual ∘ h ∘ OrderDual.ofDual
  let g' : Aᵒᵈ → Aᵒᵈ := OrderDual.toDual ∘ g ∘ OrderDual.ofDual
  have s2 : ClimbingRunsStop (Prod.map h' g') :=
    (climbingRunsStop_of_finite h').prodMap
      (climbingRunsStop_of_decreasing fun y => xg (g (OrderDual.ofDual y)))
  have l2 : ∃ m, IsLeast {y | Prod.map h' g' y = y} m :=
    ⟨_, (OrderHom.prodMap (OrderHom.dual ⟨h, mh⟩) (OrderHom.dual g)).isLeast_lfp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, cIncr, cDecr, (reachedFromBelow_prodMap s1 l1).trans rg,
    (strictlyReachedFromBelow_prodMap s1 l1).trans eg, Iff.trans ⟨fun q => ?_, fun q => ?_⟩ rk,
    Iff.trans ⟨fun q => ?_, fun q => ?_⟩ ek⟩
  · rw [ri, ← cIncr, ← cDecr]
    exact ⟨fun h => ⟨fun y => (h y).ge, fun y => (h y).le⟩, fun h y => le_antisymm (h.2 y) (h.1 y)⟩
  · exact ⟨fun q => h1.1 fun y => (q (⊥, y, ⊥)).2.1, fun q y =>
      ⟨xg _, h1.2 q _, (kfix (tu (xt q)) y.2.2).ge⟩⟩
  · exact ⟨fun q => h2.1 fun y => (q (⊥, y, ⊥)).2.1, fun q y =>
      ⟨(gfix (sd (ks q)) y.1).le, h2.2 q _, k'le _⟩⟩
  · refine ⟨fun q => h3.1 fun y => congrArg (fun z => z.2.1) (q (⊥, y, ⊥)), fun q y => ?_⟩
    refine Prod.ext (congrArg g (inf_eq_left.2 (xg y.1)).symm) (Prod.ext (h3.2 q y.2.1) ?_)
    show k' y.2.2 = k' (y.2.2 ⊓ k' y.2.2)
    rw [kfix (tu q) y.2.2, inf_idem, kfix (tu q)]
  · refine ⟨fun q => h4.1 fun y => congrArg (fun z => z.2.1) (q (⊥, y, ⊥)), fun q y => ?_⟩
    refine Prod.ext ?_ (Prod.ext (h4.2 q y.2.1) (congrArg k' (sup_eq_left.2 (k'le y.2.2)).symm))
    show g y.1 = g (y.1 ⊔ g y.1)
    rw [gfix (sd q) y.1, sup_idem, gfix (sd q)]
  · exact (reachedFromBelow_prodMap s2 l2).1 (ReachedFromBelow.map dualTripleIso (fun _ => rfl) q)
  · exact ReachedFromBelow.map (g := Prod.map k (Prod.map h' g')) dualTripleIso.symm (fun _ => rfl)
      ((reachedFromBelow_prodMap s2 l2).2 q)
  · exact (strictlyReachedFromBelow_prodMap s2 l2).1
      (StrictlyReachedFromBelow.map dualTripleIso (fun _ => rfl) q)
  · exact StrictlyReachedFromBelow.map (g := Prod.map k (Prod.map h' g')) dualTripleIso.symm
      (fun _ => rfl) ((strictlyReachedFromBelow_prodMap s2 l2).2 q)

/-- `Statement:` over complete lattices in `Type` and monotone self-maps, a pattern of the eleven columns
    occurs iff it satisfies `PatternRules`; both directions. The "only if" half holds on every lattice, in
    every universe, and without `Classical.choice`: `HasPattern.rules`. -/
theorem exists_hasPattern_iff (idem ext contr tens dtens incr decr below belowStrict above
    aboveStrict : Bool) :
    (∃ (α : Type) (_ : CompleteLattice α) (g : α →o α),
      HasPattern g idem ext contr tens dtens incr decr below belowStrict above aboveStrict) ↔
      PatternRules idem ext contr tens dtens incr decr below belowStrict above aboveStrict := by
  constructor
  · rintro ⟨α, _, g, h⟩; exact h.rules g.monotone
  · intro hR
    obtain ⟨A, _, g, xg, cg, rg, eg⟩ := exists_climbing hR.2.2.2.2.2.2.2.1
    obtain ⟨B, _, k, xk, ck, rk, ek⟩ := exists_climbing hR.2.2.2.2.2.2.2.2.1
    obtain ⟨H, _, _, h, hh⟩ := exists_finiteColumns hR
    exact ⟨A × H × Bᵒᵈ, inferInstance, g.prodMap (OrderHom.prodMap ⟨h, hh.1⟩ (OrderHom.dual k)),
      hasPattern_prodMap hR xg cg rg eg hh xk ck rk ek⟩

/-- `Statement:` 34 of the 2048 patterns satisfy `PatternRules`. -/
theorem card_patternRules : (Finset.univ.filter fun p : Fin 11 → Bool => PatternRules (p 0) (p 1)
    (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10)).card = 34 := by decide +kernel

/-- `Statement:` 14 of the 128 patterns of the seven map properties satisfy `PatternRules` with no role
    filled. `Reading:` the number of nodes of Ganter's Figure 1. -/
theorem card_patternRules_no_role : (Finset.univ.filter fun p : Fin 7 → Bool => PatternRules (p 0)
    (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) false false false false).card = 14 := by decide +kernel

-- `Statement:` all four roles at once do occur, so the two hypotheses of `not_property_of_reached_both`
-- can hold together.
example : ∃ (α : Type) (_ : CompleteLattice α) (g : α →o α),
    HasPattern g false false false false false false false true true true true :=
  (exists_hasPattern_iff ..).2 (by decide)

-- `Statement:` CONTROL: the hypothesis of `not_reachedFromBelow_of_decreasing` is needed: add-one on
-- `ℕ∞` has the role from below, and `g (g x) ≤ g x` fails for it at 0 of `ℕ∞`.
example : ReachedFromBelow (fun x : ℕ∞ => x + 1) ∧ ¬ ∀ x : ℕ∞, x + 1 + 1 ≤ x + 1 :=
  ⟨enat_addOne_strictlyReached.reachedFromBelow, fun h => absurd (h 0) (by decide)⟩

-- `Statement:` CONTROL, the other end: the same map on `ℕ∞ᵒᵈ` has the role from above, and
-- `g x ≤ g (g x)` fails for it.
example : ReachedFromAbove (fun x : ℕ∞ᵒᵈ => OrderDual.toDual (OrderDual.ofDual x + 1)) ∧
    ¬ ∀ x : ℕ∞ᵒᵈ, OrderDual.toDual (OrderDual.ofDual x + 1) ≤
      OrderDual.toDual (OrderDual.ofDual x + 1 + 1) :=
  have h : ReachedFromAbove (fun x : ℕ∞ᵒᵈ => OrderDual.toDual (OrderDual.ofDual x + 1)) :=
    enat_addOne_strictlyReached.reachedFromBelow
  ⟨h, fun h' => not_reachedFromAbove_of_increasing h' h⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms IsCutPoint
#print axioms IsJoint
#print axioms IsDualJoint
#print axioms isJoint_toDual_iff
#print axioms isDualJoint_toDual_iff
#print axioms not_isJoint_of_isBot
#print axioms not_isDualJoint_of_isTop
#print axioms not_isDualJoint_of_wellFoundedLT
#print axioms ennreal_top_isJoint
#print axioms ennreal_zero_isDualJoint
#print axioms ennreal_inv_exchanges
#print axioms enat_top_isJoint
#print axioms isJoint_image_of_isDualJoint
#print axioms isDualJoint_image_of_isJoint
#print axioms q2Val_zero_isJoint
#print axioms PinnedLimit.isJoint
#print axioms NInf.infty_isJoint
#print axioms epsilon0_isJoint
#print axioms PinnedLimitAbove.isJoint
#print axioms PinnedLimitAbove.isDualJoint
#print axioms ReachedFromBelow
#print axioms StrictlyReachedFromBelow
#print axioms ReachedFromAbove
#print axioms StrictlyReachedFromAbove
#print axioms StrictlyReachedFromBelow.reachedFromBelow
#print axioms ClimbingRunsStop
#print axioms climbingRunsStop_of_decreasing
#print axioms climbingRunsStop_of_finite
#print axioms ClimbingRunsStop.prodMap
#print axioms not_pinnedLimitAbove_of_map_map_le
#print axioms not_pinnedLimitAbove_dual_of_le_map_map
#print axioms not_reachedFromBelow_of_decreasing
#print axioms not_reachedFromAbove_of_increasing
#print axioms not_property_of_reached_both
#print axioms reached_fst
#print axioms isLUB_range_prodMk
#print axioms reachedFromBelow_prodMap
#print axioms strictlyReachedFromBelow_prodMap
#print axioms ReachedFromBelow.map
#print axioms StrictlyReachedFromBelow.map
#print axioms dualTripleIso
#print axioms HasPattern
#print axioms PatternRules
#print axioms HasPattern.rules
#print axioms FiniteColumns
#print axioms meetTop
#print axioms joinBot
#print axioms finite_witnesses
#print axioms exists_finiteColumns
#print axioms enat_pinnedLimitAbove
#print axioms enat_addOne_strictlyReached
#print axioms exists_climbing
#print axioms hasPattern_prodMap
#print axioms exists_hasPattern_iff
#print axioms card_patternRules
#print axioms card_patternRules_no_role
end PurityCheck
