-- EXPERIMENTAL (branch scaffolding): order-theoretic template for a self-map and its adjoints, Mathlib only. Curated results indexed in ZeroParadox/MANIFEST.md.
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.Iterate
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Adjoints of a self-map: when they exist, and where their iteration lands

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Textbook order theory on Mathlib's `GaloisConnection`, the template for reading a corpus operator's
adjoints. § I-IV the theorems, § V controls. Long form: `AdjointTemplate.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ### § I. No adjoint across a moved extremum -/

/-- `Statement:` on a partial order with a least element, a self-map `f` with `f ⊥ ≠ ⊥` (⊥ of `α`)
is the lower adjoint of no map (Mathlib `GaloisConnection.l_bot`, stated as non-existence). -/
theorem no_upper_adjoint_of_moves_bot {α : Type*} [PartialOrder α] [OrderBot α] {f : α → α}
    (h : f ⊥ ≠ ⊥) : ¬ ∃ g : α → α, GaloisConnection f g :=
  fun ⟨_, gc⟩ => h gc.l_bot

/-- `Statement:` on a partial order with a greatest element, a self-map `f` with `f ⊤ ≠ ⊤` (⊤ of
`α`) is the upper adjoint of no map (Mathlib `GaloisConnection.u_top`). -/
theorem no_lower_adjoint_of_moves_top {α : Type*} [PartialOrder α] [OrderTop α] {f : α → α}
    (h : f ⊤ ≠ ⊤) : ¬ ∃ l : α → α, GaloisConnection l f :=
  fun ⟨_, gc⟩ => h gc.u_top

-- Statement: moving ⊥ of `α` rules out an upper adjoint, not an undo from below: successor on `ℕ`
-- moves 0, is the upper adjoint of truncated predecessor, and predecessor undoes it.
example : GaloisConnection (fun n : ℕ => n - 1) (fun n : ℕ => n + 1) ∧ (0 : ℕ) + 1 ≠ 0 ∧
    ∀ n : ℕ, (n + 1) - 1 = n :=
  ⟨fun a b => by show a - 1 ≤ b ↔ a ≤ b + 1; omega, by omega, fun n => by omega⟩

/-! ### § II. An inflationary map and its upper adjoint -/

/-- `Statement:` the upper adjoint `g` of an inflationary `f` (`x ≤ f x`) is deflationary. -/
theorem gc_upper_deflationary {α : Type*} [Preorder α] {f g : α → α} (gc : GaloisConnection f g)
    (hf : ∀ x, x ≤ f x) (a : α) : g a ≤ a :=
  (hf (g a)).trans (gc.l_u_le a)

/-- `Statement:` an inflationary `f` and its upper adjoint `g` have the same fixed points. -/
theorem gc_upper_fixed_iff' {α : Type*} [PartialOrder α] {f g : α → α}
    (gc : GaloisConnection f g) (hf : ∀ x, x ≤ f x) (a : α) : g a = a ↔ f a = a := by
  constructor
  · intro h
    exact le_antisymm (by have := gc.l_u_le a; rwa [h] at this) (hf a)
  · intro h
    exact le_antisymm (gc_upper_deflationary gc hf a) (gc.le_u (le_of_eq h))

-- Statement: the lower adjoint `l` of an inflationary `u` is deflationary; Mathlib's
-- `GaloisConnection.l_le` closes it, so no declaration is added.
example {α : Type*} [Preorder α] {l u : α → α} (gc : GaloisConnection l u)
    (hu : ∀ x, x ≤ u x) (y : α) : l y ≤ y :=
  gc.l_le (hu y)

/-! ### § III. Where iteration lands -/

/-- `Statement:` on a partial order with no infinite strictly descending chain (`WellFoundedLT`), a
monotone deflationary `g` reaches from the seed `a`, in finitely many steps, the greatest fixed point
of `g` at or below `a`, and stays there. -/
theorem descent_lands {α : Type*} [PartialOrder α] [WellFoundedLT α] {g : α → α}
    (hm : Monotone g) (hd : ∀ x, g x ≤ x) (a : α) :
    ∃ n, IsGreatest {p | g p = p ∧ p ≤ a} (g^[n] a) ∧ ∀ k, g^[n + k] a = g^[n] a := by
  have key : ∀ a : α, ∃ n, g (g^[n] a) = g^[n] a ∧ ∀ p, g p = p → p ≤ a → p ≤ g^[n] a := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      by_cases ha : g a = a
      · exact ⟨0, ha, fun p _ hpa => hpa⟩
      · obtain ⟨n, hfix, hgr⟩ := ih (g a) (lt_of_le_of_ne (hd a) ha)
        refine ⟨n + 1, ?_, fun p hp hpa => ?_⟩
        · rw [Function.iterate_succ_apply]; exact hfix
        · rw [Function.iterate_succ_apply]; exact hgr p hp (hp ▸ hm hpa)
  obtain ⟨n, hfix, hgr⟩ := key a
  refine ⟨n, ⟨⟨hfix, Function.iterate_le_id_of_le_id hd n a⟩, fun p ⟨hp, hpa⟩ => hgr p hp hpa⟩,
    fun k => ?_⟩
  rw [add_comm, Function.iterate_add_apply]; exact Function.iterate_fixed hfix k

/-- `Statement:` the order dual of `descent_lands`: on a partial order with no infinite strictly
ascending chain (`WellFoundedGT`), a monotone inflationary `f` reaches from `a`, in finitely many
steps, the least fixed point of `f` at or above `a`, and stays there. -/
theorem climb_lands_of_wfGT {α : Type*} [PartialOrder α] [WellFoundedGT α] {f : α → α}
    (hm : Monotone f) (hi : ∀ x, x ≤ f x) (a : α) :
    ∃ n, IsLeast {p | f p = p ∧ a ≤ p} (f^[n] a) ∧ ∀ k, f^[n + k] a = f^[n] a := by
  have below : ∀ p, f p = p → a ≤ p → ∀ n, f^[n] a ≤ p := by
    intro p hp hap n
    induction n with
    | zero => exact hap
    | succ n ih => rw [Function.iterate_succ_apply']; exact hp ▸ hm ih
  have key : ∀ a : α, ∃ n, f (f^[n] a) = f^[n] a := by
    intro a
    induction a using WellFoundedGT.induction with
    | _ a ih =>
      by_cases ha : f a = a
      · exact ⟨0, ha⟩
      · obtain ⟨n, hfix⟩ := ih (f a) (lt_of_le_of_ne (hi a) (Ne.symm ha))
        exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hfix⟩
  obtain ⟨n, hfix⟩ := key a
  refine ⟨n, ⟨⟨hfix, Function.id_le_iterate_of_id_le hi n a⟩, fun p ⟨hp, hap⟩ => below p hp hap n⟩,
    fun k => ?_⟩
  rw [add_comm, Function.iterate_add_apply]; exact Function.iterate_fixed hfix k

/-- `Statement:` if `f` is inflationary with upper adjoint `g` on a `WellFoundedLT` partial order,
iterating `g` from `a` reaches, in finitely many steps, the greatest fixed point OF `f` at or below
`a`, and stays there. -/
theorem template_descent {α : Type*} [PartialOrder α] [WellFoundedLT α] {f g : α → α}
    (gc : GaloisConnection f g) (hf : ∀ x, x ≤ f x) (a : α) :
    ∃ n, IsGreatest {p | f p = p ∧ p ≤ a} (g^[n] a) ∧ ∀ k, g^[n + k] a = g^[n] a := by
  obtain ⟨n, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := descent_lands gc.monotone_u (gc_upper_deflationary gc hf) a
  refine ⟨n, ⟨⟨(gc_upper_fixed_iff' gc hf _).1 h1, h2⟩, fun p ⟨hp, hpa⟩ => ?_⟩, h4⟩
  exact h3 ⟨(gc_upper_fixed_iff' gc hf _).2 hp, hpa⟩

/-- `Statement:` an injective `f` with `f a ≠ a` has no fixed point among its iterates from `a`. -/
theorem climb_never_finite {α : Type*} {f : α → α} (hf : Function.Injective f) {a : α}
    (ha : f a ≠ a) (n : ℕ) : f (f^[n] a) ≠ f^[n] a := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    intro h
    rw [Function.iterate_succ_apply'] at h
    exact ih (hf h)

/-! ### § IV. Lower adjoints on a well-order -/

/-- `Statement:` on a well-ordered conditionally complete linear order with a least element, a
monotone `u` whose values are cofinal has the lower adjoint `y ↦ sInf {x | y ≤ u x}`. -/
theorem exists_lower_adjoint_of_wellFoundedLT {α : Type*} [ConditionallyCompleteLinearOrderBot α]
    [WellFoundedLT α] {u : α → α} (hu : Monotone u) (hc : ∀ y, ∃ x, y ≤ u x) :
    GaloisConnection (fun y => sInf {x | y ≤ u x}) u := by
  intro y x
  constructor
  · intro h
    exact le_trans (csInf_mem (s := {x | y ≤ u x}) (hc y)) (hu h)
  · intro h
    exact csInf_le' h

-- Statement: the converse, on any preorders: an upper adjoint is monotone and cofinal, and `l y` is
-- the least element of `{x | y ≤ u x}` (Mathlib `GaloisConnection.isLeast_l`).
example {α β : Type*} [Preorder α] [Preorder β] {l : β → α} {u : α → β}
    (gc : GaloisConnection l u) :
    Monotone u ∧ (∀ y, ∃ x, y ≤ u x) ∧ ∀ y, IsLeast {x | y ≤ u x} (l y) :=
  ⟨gc.monotone_u, fun y => ⟨l y, gc.le_u_l y⟩, fun _ => gc.isLeast_l⟩

-- Statement: so on this carrier class, monotone and cofinal is exactly having a lower adjoint.
example {α : Type*} [ConditionallyCompleteLinearOrderBot α] [WellFoundedLT α] (u : α → α) :
    (∃ l, GaloisConnection l u) ↔ (Monotone u ∧ ∀ y, ∃ x, y ≤ u x) :=
  ⟨fun ⟨l, gc⟩ => ⟨gc.monotone_u, fun y => ⟨l y, gc.le_u_l y⟩⟩,
    fun ⟨hm, hc⟩ => ⟨_, exists_lower_adjoint_of_wellFoundedLT hm hc⟩⟩

/-! ### § V. Controls -/

-- Statement: CONTROL for `descent_lands`, kills `WellFoundedLT`: predecessor on `ℤ` is monotone and
-- deflationary (the next `example`), and no iterate is fixed. First unjustified step without it: the
-- well-founded induction.
example (a : ℤ) (n : ℕ) :
    (fun x : ℤ => x - 1) ((fun x : ℤ => x - 1)^[n] a) ≠ (fun x : ℤ => x - 1)^[n] a :=
  fun h => by simp at h

-- Statement: the predecessor control meets the remaining hypotheses: monotone and deflationary.
example : Monotone (fun x : ℤ => x - 1) ∧ ∀ x : ℤ, x - 1 ≤ x :=
  ⟨fun _ _ h => by simpa using h, fun _ => by omega⟩

-- Statement: CONTROL for `climb_never_finite`, injectivity is load-bearing, not the carrier: on `ℕ`
-- the capped successor `min (x + 1) 5` is not injective (4 and 5 both go to 5), moves 0, and reaches
-- the fixed point 5 at step 5. First unjustified step without injectivity: cancelling one `f`.
example : (fun x : ℕ => min (x + 1) 5) 4 = (fun x : ℕ => min (x + 1) 5) 5 ∧ (4 : ℕ) ≠ 5 ∧
    (fun x : ℕ => min (x + 1) 5) 0 ≠ 0 ∧
    (fun x : ℕ => min (x + 1) 5)^[5] 0 = 5 ∧ (fun x : ℕ => min (x + 1) 5) 5 = 5 := by
  decide

-- Statement: CONTROL for `climb_lands_of_wfGT`, kills `WellFoundedGT`: successor on `ℕ` is monotone
-- and inflationary (the next `example`), and no iterate from 0 is fixed. First unjustified step: the
-- well-founded induction.
example (n : ℕ) :
    (fun x : ℕ => x + 1) ((fun x : ℕ => x + 1)^[n] 0) ≠ (fun x : ℕ => x + 1)^[n] 0 := by
  simp

-- Statement: the successor control meets the remaining hypotheses: monotone and inflationary.
example : Monotone (fun x : ℕ => x + 1) ∧ ∀ x : ℕ, x ≤ x + 1 :=
  ⟨fun _ _ h => by simpa using h, fun _ => by omega⟩

-- Statement: `WellFoundedGT` is sufficient for `climb_lands_of_wfGT`'s conclusion, not necessary:
-- `ℕ` is not `WellFoundedGT`, and `max x 5` is monotone and inflationary on it and, from every seed
-- `a`, reaches at step 1 the least fixed point at or above `a`, and stays there.
example (a : ℕ) : ¬ WellFoundedGT ℕ ∧ Monotone (fun x : ℕ => max x 5) ∧ (∀ x : ℕ, x ≤ max x 5) ∧
    IsLeast {p : ℕ | max p 5 = p ∧ a ≤ p} ((fun x : ℕ => max x 5)^[1] a) ∧
    ∀ k, (fun x : ℕ => max x 5)^[1 + k] a = (fun x : ℕ => max x 5)^[1] a := by
  have hfix : max (max a 5) 5 = max a 5 := by omega
  refine ⟨fun h => ?_, fun _ _ h => max_le_max h le_rfl, fun x => le_max_left x 5,
    ⟨⟨hfix, le_max_left a 5⟩, fun p ⟨hp, hap⟩ => ?_⟩, fun k => ?_⟩
  · obtain ⟨m, _, hmin⟩ := h.has_min Set.univ ⟨0, trivial⟩
    exact hmin (m + 1) trivial (Nat.lt_succ_self m)
  · show max a 5 ≤ p
    omega
  · rw [add_comm, Function.iterate_add_apply]
    exact Function.iterate_fixed hfix k

/-- `Statement:` the map on `ℝ` that is the identity on `x ≤ 0` and `x + 1` on `x > 0`. -/
noncomputable def jumpR (x : ℝ) : ℝ := if x ≤ 0 then x else x + 1

/-- `Statement:` `jumpR` is monotone. -/
theorem jumpR_mono : Monotone jumpR := by
  intro x y h
  unfold jumpR
  split_ifs with h1 h2 h2 <;> linarith

/-- `Statement:` CONTROL for `exists_lower_adjoint_of_wellFoundedLT`: `jumpR` is monotone and cofinal
on `ℝ` and has no lower adjoint. `ℝ` fails `WellFoundedLT` and also has no least element (both
`example`s below); `jumpNN` isolates `WellFoundedLT`. First unjustified step: `csInf_mem`, since
`{x | 1/2 ≤ jumpR x}` is `(0, ∞)`, with no least element. -/
theorem jumpR_no_lower_adjoint : ¬ ∃ l : ℝ → ℝ, GaloisConnection l jumpR := by
  rintro ⟨l, gc⟩
  have hpos : ∀ x : ℝ, 0 < x → l (1 / 2) ≤ x := fun x hx =>
    (gc _ _).2 (by
      unfold jumpR; rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 hx))]; linarith)
  have h0 : l (1 / 2) ≤ 0 := le_of_forall_pos_lt_add fun e he => by
    have := hpos (e / 2) (by linarith); linarith
  have := (gc _ _).1 h0
  unfold jumpR at this; rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)] at this; norm_num at this

-- Statement: `jumpR` is cofinal.
example : ∀ y : ℝ, ∃ x, y ≤ jumpR x := by
  intro y
  refine ⟨|y| + 1, ?_⟩
  unfold jumpR
  split_ifs with h <;> linarith [abs_nonneg y, le_abs_self y]

-- Statement: `ℝ` is not `WellFoundedLT`.
example : ¬ WellFoundedLT ℝ := fun h => by
  obtain ⟨m, _, hmin⟩ := h.has_min Set.univ ⟨0, trivial⟩
  exact hmin (m - 1) trivial (by linarith)

-- Statement: `ℝ` has no least element, so `jumpR` also drops the least element the theorem assumes.
example : ¬ ∃ b : ℝ, ∀ x, b ≤ x := fun ⟨b, hb⟩ => by linarith [hb (b - 1)]

/-- `Statement:` the map on `ℝ≥0` that is the identity on `x ≤ 1` and `x + 1` on `x > 1`. -/
noncomputable def jumpNN (x : NNReal) : NNReal := if x ≤ 1 then x else x + 1

/-- `Statement:` `jumpNN` is monotone. -/
theorem jumpNN_mono : Monotone jumpNN := by
  intro x y h
  unfold jumpNN
  split_ifs with h1 h2 h2
  · exact h
  · exact h.trans le_self_add
  · exact absurd (h.trans h2) h1
  · exact add_le_add_left h 1

/-- `Statement:` `jumpNN` is cofinal. -/
theorem jumpNN_cofinal : ∀ y : NNReal, ∃ x, y ≤ jumpNN x := by
  intro y
  refine ⟨y + 1, ?_⟩
  unfold jumpNN
  split_ifs with h
  · exact le_self_add
  · exact le_self_add.trans le_self_add

/-- `Statement:` CONTROL for `exists_lower_adjoint_of_wellFoundedLT` isolating `WellFoundedLT`: `ℝ≥0`
has a least element and `jumpNN` is monotone and cofinal, yet has no lower adjoint. First unjustified
step without it: `csInf_mem`, since `{x | 2 ≤ jumpNN x}` is `(1, ∞)`, with no least element. -/
theorem jumpNN_no_lower_adjoint : ¬ ∃ l : NNReal → NNReal, GaloisConnection l jumpNN := by
  rintro ⟨l, gc⟩
  have hgt : ∀ x : NNReal, 1 < x → l 2 ≤ x := fun x hx => (gc _ _).2 (by
    unfold jumpNN; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.2 hx))]
    calc (2 : NNReal) = 1 + 1 := by norm_num
      _ ≤ x + 1 := add_le_add_left hx.le 1)
  have h1 : l 2 ≤ 1 := le_of_forall_gt_imp_ge_of_dense hgt
  have h2 := (gc 2 (l 2)).1 le_rfl
  unfold jumpNN at h2
  simp only [h1, ↓reduceIte] at h2
  have : (2 : NNReal) ≤ 1 := h2.trans h1
  norm_num at this

-- Statement: `ℝ≥0` is not `WellFoundedLT`.
example : ¬ WellFoundedLT NNReal := by
  intro h
  obtain ⟨m, hm, hmin⟩ := h.has_min {x : NNReal | 0 < x} ⟨1, show (0 : NNReal) < 1 from one_pos⟩
  have hm' : (0 : NNReal) < m := hm
  exact hmin (m / 2) (show (0 : NNReal) < m / 2 from half_pos hm') (half_lt_self hm')

-- Statement: every other hypothesis of `exists_lower_adjoint_of_wellFoundedLT` is discharged for
-- `jumpNN`: the `ConditionallyCompleteLinearOrderBot ℝ≥0` instance, `jumpNN_mono` and `jumpNN_cofinal`,
-- so `WellFoundedLT` is the only missing one. The hypothesis is refuted just above, so the conclusion
-- here is vacuous; what the `example` records is that the application elaborates with nothing else.
example (_ : WellFoundedLT NNReal) : ∃ l, GaloisConnection l jumpNN :=
  ⟨_, exists_lower_adjoint_of_wellFoundedLT jumpNN_mono jumpNN_cofinal⟩

-- Statement: CONTROL for `exists_lower_adjoint_of_wellFoundedLT`, kills cofinality: the constant-0
-- map on `ℕ` is monotone, not cofinal, and has no lower adjoint. First unjustified step without it:
-- `csInf_mem` on the empty set `{x | 1 ≤ 0}`.
example : Monotone (fun _ : ℕ => (0 : ℕ)) ∧ ¬ (∀ y : ℕ, ∃ x, y ≤ (fun _ : ℕ => (0 : ℕ)) x) ∧
    ¬ ∃ l : ℕ → ℕ, GaloisConnection l (fun _ : ℕ => (0 : ℕ)) := by
  refine ⟨fun _ _ _ => le_rfl, fun h => by obtain ⟨_, hx⟩ := h 1; simp at hx, ?_⟩
  rintro ⟨l, hl⟩
  have := (hl 1 (l 1)).1 le_rfl
  simp at this

-- Statement: the carrier instances the `ℕ` controls use: `WellFoundedLT ℕ` and
-- `ConditionallyCompleteLinearOrderBot ℕ`.
example : WellFoundedLT ℕ ∧ Nonempty (ConditionallyCompleteLinearOrderBot ℕ) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

-- Statement: landing does not imply being an upper adjoint: the same constant-0 map is deflationary
-- and, from every seed `a`, reaches at step 1 the greatest fixed point at or below `a` and stays there
-- (the conclusion of `descent_lands` at `n = 1`), with no lower adjoint by the control above.
example (a : ℕ) : (∀ x : ℕ, (fun _ : ℕ => (0 : ℕ)) x ≤ x) ∧
    IsGreatest {p : ℕ | (fun _ : ℕ => (0 : ℕ)) p = p ∧ p ≤ a} ((fun _ : ℕ => (0 : ℕ))^[1] a) ∧
    ∀ k, (fun _ : ℕ => (0 : ℕ))^[1 + k] a = (fun _ : ℕ => (0 : ℕ))^[1] a := by
  refine ⟨fun _ => Nat.zero_le _, ⟨⟨rfl, Nat.zero_le a⟩, fun p ⟨hp, _⟩ => ?_⟩, fun k => ?_⟩
  · have hp0 : p = 0 := hp.symm
    subst hp0
    exact Nat.zero_le _
  · rw [add_comm, Function.iterate_add_apply]
    exact Function.iterate_fixed rfl k

-- Statement: CONTROL for `template_descent`, kills `x ≤ f x`: truncated predecessor and successor on
-- `ℕ` form a Galois connection, the predecessor is not inflationary, and iterating the successor from
-- 1 never reaches the greatest fixed point of `f` at or below 1. First unjustified step without it:
-- `gc_upper_deflationary`.
example : GaloisConnection (fun x : ℕ => x - 1) (fun y : ℕ => y + 1) ∧ ¬ (∀ x : ℕ, x ≤ x - 1) ∧
    ¬ ∃ n, IsGreatest {p : ℕ | p - 1 = p ∧ p ≤ 1} ((fun y : ℕ => y + 1)^[n] 1) := by
  refine ⟨fun x y => by show x - 1 ≤ y ↔ x ≤ y + 1; omega, fun h => by have := h 1; omega, ?_⟩
  have it : ∀ n, (fun y : ℕ => y + 1)^[n] 1 = n + 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  rintro ⟨n, hmem, _⟩
  obtain ⟨h1, _⟩ := hmem
  rw [it] at h1
  omega

-- Statement: CONTROL for the converse of `no_upper_adjoint_of_moves_bot`: fixing ⊥ of `Bool × Bool`
-- is not sufficient. This monotone map fixes ⊥ and has no upper adjoint. First unjustified step:
-- `GaloisConnection.l_sup`, since `f ((true, false) ⊔ (false, true)) = (true, true)`.
example : ∃ f : Bool × Bool → Bool × Bool, Monotone f ∧ f ⊥ = ⊥ ∧ ¬ ∃ g, GaloisConnection f g := by
  refine ⟨fun p => if p = (true, true) then (true, true) else if p = (false, false) then (false, false)
    else (true, false), by decide, by decide, ?_⟩
  rintro ⟨g, gc⟩
  have := gc.l_sup (a₁ := ((true, false) : Bool × Bool)) (a₂ := ((false, true) : Bool × Bool))
  revert this
  decide

/-- `Statement:` `round` on `ℝ` is the upper adjoint of `y ↦ ⌈y⌉ - 1/2`. -/
theorem round_gc :
    GaloisConnection (fun y : ℝ => (⌈y⌉ : ℝ) - 1 / 2) (fun x : ℝ => (round x : ℝ)) := by
  intro y x
  show (⌈y⌉ : ℝ) - 1 / 2 ≤ x ↔ y ≤ (round x : ℝ)
  rw [round_eq, sub_le_iff_le_add, ← Int.le_floor, Int.ceil_le]

-- Statement: CONTROL for `gc_upper_fixed_iff'`, kills the inflationary hypothesis: in `round_gc`
-- the adjoints have different fixed points, `round 0 = 0` and `⌈0⌉ - 1/2 ≠ 0`. First unjustified
-- step without it: `hf a`.
example : (round (0 : ℝ) : ℝ) = 0 ∧ ((⌈(0 : ℝ)⌉ : ℝ) - 1 / 2) ≠ 0 := by
  norm_num

/-! ### § VI. The lower adjoint of a join map `· ⊔ a`: distributivity, and the fork
A lower adjoint `l` of `· ⊔ a` sends `y` to the least `x` with `y ≤ x ⊔ a`, the least element of the
candidate set `{x | y ≤ x ⊔ a}`. -/

/-- `Statement:` on any lattice, if `· ⊔ a` has a lower adjoint then `a` distributes over binary meets,
`(x ⊓ y) ⊔ a = (x ⊔ a) ⊓ (y ⊔ a)` (Mathlib `GaloisConnection.u_inf`). -/
theorem sup_distrib_of_gc {α : Type*} [Lattice α] {a : α} {l : α → α}
    (gc : GaloisConnection l (· ⊔ a)) (x y : α) : (x ⊓ y) ⊔ a = (x ⊔ a) ⊓ (y ⊔ a) :=
  gc.u_inf

/-- `Statement:` on any lattice, with no finiteness hypothesis, if every join map `· ⊔ a` has a lower
adjoint then the lattice is distributive, in the form of the `le_sup_inf` field of `DistribLattice`. -/
theorem distrib_of_forall_gc_sup {α : Type*} [Lattice α]
    (h : ∀ a : α, ∃ l : α → α, GaloisConnection l (· ⊔ a)) :
    ∀ x y z : α, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z := by
  intro x y z
  obtain ⟨l, gc⟩ := h x
  have := sup_distrib_of_gc gc y z
  calc (x ⊔ y) ⊓ (x ⊔ z) = (y ⊔ x) ⊓ (z ⊔ x) := by rw [sup_comm x y, sup_comm x z]
    _ = y ⊓ z ⊔ x := this.symm
    _ ≤ x ⊔ y ⊓ z := (sup_comm _ _).le

/-- `Statement:` on a finite bounded lattice, `· ⊔ a` has a lower adjoint iff `a` distributes over
binary meets; both directions. The adjoint built is `y ↦` the meet of `{x | y ≤ x ⊔ a}`. -/
theorem gc_sup_iff_finite {α : Type*} [Lattice α] [BoundedOrder α] [Finite α] (a : α) :
    (∃ l : α → α, GaloisConnection l (· ⊔ a)) ↔ ∀ x y : α, (x ⊓ y) ⊔ a = (x ⊔ a) ⊓ (y ⊔ a) := by
  classical
  have := Fintype.ofFinite α
  constructor
  · rintro ⟨l, gc⟩ x y; exact sup_distrib_of_gc gc x y
  · intro h
    have key : ∀ s : Finset α, s.inf id ⊔ a = s.inf (· ⊔ a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih => rw [Finset.inf_insert, Finset.inf_insert, ← ih]; exact h b _
    refine ⟨fun y => (Finset.univ.filter (fun x => y ≤ x ⊔ a)).inf id, fun y x => ⟨?_, ?_⟩⟩
    · intro hle
      have hy : y ≤ (Finset.univ.filter (fun x => y ≤ x ⊔ a)).inf id ⊔ a := by
        rw [key]; exact Finset.le_inf fun b hb => (Finset.mem_filter.1 hb).2
      exact hy.trans (sup_le_sup_right hle a)
    · intro hy
      exact Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)

/-- `Statement:` on a finite bounded lattice, every join map `· ⊔ a` has a lower adjoint iff the
lattice is distributive; both directions. -/
theorem forall_gc_sup_iff_distrib_finite {α : Type*} [Lattice α] [BoundedOrder α] [Finite α] :
    (∀ a : α, ∃ l : α → α, GaloisConnection l (· ⊔ a)) ↔
      ∀ x y z : α, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z := by
  refine ⟨distrib_of_forall_gc_sup, fun hd a => (gc_sup_iff_finite a).2 fun x y => ?_⟩
  refine le_antisymm (le_inf (sup_le_sup_right inf_le_left a) (sup_le_sup_right inf_le_right a)) ?_
  calc (x ⊔ a) ⊓ (y ⊔ a) = (a ⊔ x) ⊓ (a ⊔ y) := by rw [sup_comm x a, sup_comm y a]
    _ ≤ a ⊔ x ⊓ y := hd a x y
    _ = x ⊓ y ⊔ a := sup_comm _ _

/-- `Statement:` on a lattice with no infinite strictly descending chain (`WellFoundedLT`), `· ⊔ a`
has a lower adjoint iff for every `y` the candidate set `{x | y ≤ x ⊔ a}` has exactly one minimal
element; both directions. -/
theorem gc_sup_iff_unique_minimal {α : Type*} [Lattice α] [WellFoundedLT α] (a : α) :
    (∃ l : α → α, GaloisConnection l (· ⊔ a)) ↔
      ∀ y : α, ∃! m, Minimal (fun x => y ≤ x ⊔ a) m := by
  constructor
  · rintro ⟨l, gc⟩ y
    refine ⟨l y, ⟨gc.le_u_l y, fun c hc _ => (gc y c).2 hc⟩, fun m hm => ?_⟩
    exact le_antisymm (hm.2 (gc.le_u_l y) ((gc y m).2 hm.1)) ((gc y m).2 hm.1)
  · intro h
    choose l hl huniq using h
    refine ⟨l, fun y x => ⟨fun hle => (hl y).1.trans (sup_le_sup_right hle a), fun hx => ?_⟩⟩
    obtain ⟨b, hbx, hb⟩ := exists_minimal_le_of_wellFoundedLT (fun x => y ≤ x ⊔ a) x hx
    rw [← huniq y b hb]; exact hbx

/-- `Statement:` on a `WellFoundedLT` lattice the candidate set `{x | y ≤ x ⊔ a}` has a minimal
element, so where `gc_sup_iff_unique_minimal` fails some candidate set has two distinct minimal
elements. -/
theorem exists_minimal_candidate {α : Type*} [Lattice α] [WellFoundedLT α] (a y : α) :
    ∃ m, Minimal (fun x => y ≤ x ⊔ a) m :=
  exists_minimal_of_wellFoundedLT _ ⟨y, le_sup_left⟩

/-- `Statement:` the order dual: on a finite bounded lattice, `· ⊓ a` has an upper adjoint iff `a`
distributes over binary joins, `(x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a)`; both directions. -/
theorem gc_inf_iff_finite {α : Type*} [Lattice α] [BoundedOrder α] [Finite α] (a : α) :
    (∃ u : α → α, GaloisConnection (· ⊓ a) u) ↔ ∀ x y : α, (x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a) := by
  classical
  have := Fintype.ofFinite α
  constructor
  · rintro ⟨u, gc⟩ x y; exact gc.l_sup
  · intro h
    have key : ∀ s : Finset α, s.sup id ⊓ a = s.sup (· ⊓ a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih => rw [Finset.sup_insert, Finset.sup_insert, ← ih]; exact h b _
    refine ⟨fun y => (Finset.univ.filter (fun x => x ⊓ a ≤ y)).sup id, fun x y => ⟨?_, ?_⟩⟩
    · intro hx
      exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
    · intro hle
      have hy : (Finset.univ.filter (fun x => x ⊓ a ≤ y)).sup id ⊓ a ≤ y := by
        rw [key]; exact Finset.sup_le fun b hb => (Finset.mem_filter.1 hb).2
      exact (inf_le_inf_right a hle).trans hy

-- Statement: Mathlib, on a co-Heyting algebra `· \ a` is the lower adjoint of `a ⊔ ·` (`gc_sdiff_sup`).
example {α : Type*} [GeneralizedCoheytingAlgebra α] (a : α) : GaloisConnection (· \ a) (a ⊔ ·) :=
  gc_sdiff_sup

-- Statement: Mathlib, on a Heyting algebra `a ⇨ ·` is the upper adjoint of `a ⊓ ·` (`gc_inf_himp`).
example {α : Type*} [GeneralizedHeytingAlgebra α] (a : α) : GaloisConnection (a ⊓ ·) (a ⇨ ·) :=
  gc_inf_himp

/-- `Statement:` `WithBot (Finset ℕ)ᵒᵈ`: finite sets of `ℕ` ordered by reverse inclusion, with a new
least element below. -/
abbrev CL := WithBot (Finset ℕ)ᵒᵈ

-- Statement: `CL` is a distributive lattice, by Mathlib instances.
example : DistribLattice CL := inferInstance

/-- `Statement:` `CL` is distributive. -/
theorem cl_distrib : ∀ x y z : CL, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z :=
  fun _ _ _ => le_sup_inf

/-- `Statement:` in `CL`, the join of `↑(toDual s)` and `↑(toDual t)` is `↑(toDual (s ∩ t))`. -/
lemma cl_coe_sup (s t : Finset ℕ) :
    ((OrderDual.toDual s : (Finset ℕ)ᵒᵈ) : CL) ⊔ ((OrderDual.toDual t : (Finset ℕ)ᵒᵈ) : CL) =
      ((OrderDual.toDual (s ∩ t) : (Finset ℕ)ᵒᵈ) : CL) := by
  rw [← WithBot.coe_sup]; rfl

/-- `Statement:` in `CL`, `↑(toDual s) ≤ ↑(toDual t)` iff `t ⊆ s`. -/
lemma cl_coe_le (s t : Finset ℕ) :
    ((OrderDual.toDual s : (Finset ℕ)ᵒᵈ) : CL) ≤ ((OrderDual.toDual t : (Finset ℕ)ᵒᵈ) : CL) ↔
      t ⊆ s := by
  rw [WithBot.coe_le_coe, OrderDual.toDual_le_toDual]

/-- `Statement:` CONTROL for the backward direction of `gc_sup_iff_finite` and
`forall_gc_sup_iff_distrib_finite`, kills `Fintype`: `CL` is distributive (`cl_distrib`), and at
`a := ↑(toDual {0})` the map `· ⊔ a` has no lower adjoint. First unjustified step without finiteness:
taking the meet of the candidate set. -/
theorem cl_join_no_lower_adjoint :
    ¬ ∃ l : CL → CL,
      GaloisConnection l (· ⊔ ((OrderDual.toDual ({0} : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL)) := by
  rintro ⟨l, gc⟩
  have hy := gc.le_u_l ((OrderDual.toDual (∅ : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL)
  by_cases hb : l ((OrderDual.toDual (∅ : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL) = ⊥
  · rw [hb, bot_sup_eq, cl_coe_le] at hy
    exact absurd (hy (Finset.mem_singleton_self 0)) (Finset.notMem_empty 0)
  obtain ⟨d, hly⟩ := WithBot.ne_bot_iff_exists.1 hb
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, OrderDual.toDual s = d := ⟨OrderDual.ofDual d, rfl⟩
  subst hs
  rw [← hly, cl_coe_sup, cl_coe_le] at hy
  have h0 : (0 : ℕ) ∉ s := fun h => by
    have : (0 : ℕ) ∈ s ∩ {0} := Finset.mem_inter.2 ⟨h, Finset.mem_singleton_self 0⟩
    exact absurd (hy this) (Finset.notMem_empty 0)
  have hm0 : s.sup id + 1 ≠ 0 := Nat.succ_ne_zero _
  have hcand : ((OrderDual.toDual (∅ : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL) ≤
      ((OrderDual.toDual (insert (s.sup id + 1) s) : (Finset ℕ)ᵒᵈ) : CL) ⊔
      ((OrderDual.toDual ({0} : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL) := by
    rw [cl_coe_sup, cl_coe_le]
    intro x hx
    rcases Finset.mem_inter.1 hx with ⟨hx1, hx2⟩
    rw [Finset.mem_singleton] at hx2; subst hx2
    rcases Finset.mem_insert.1 hx1 with h | h
    · exact absurd h.symm hm0
    · exact absurd h h0
  have hle := (gc _ _).2 hcand
  rw [← hly, cl_coe_le] at hle
  have hms := hle (Finset.mem_insert_self (s.sup id + 1) s)
  have : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) hms
  omega

/-- `Statement:` CONTROL for `exists_minimal_candidate`, kills
`WellFoundedLT`: for `y := ↑(toDual ∅)`, ⊤ of `CL`, each candidate `↑(toDual s)` with `0 ∉ s` has a
strictly smaller candidate, so the candidate set has no minimal element. -/
theorem cl_no_minimal_candidate :
    ∀ s : Finset ℕ, (0 : ℕ) ∉ s →
      ∃ t : Finset ℕ, (0 : ℕ) ∉ t ∧
        ((OrderDual.toDual t : (Finset ℕ)ᵒᵈ) : CL) < ((OrderDual.toDual s : (Finset ℕ)ᵒᵈ) : CL) := by
  intro s h0
  refine ⟨insert (s.sup id + 1) s, ?_, ?_⟩
  · rw [Finset.mem_insert]; push Not; exact ⟨by omega, h0⟩
  · rw [lt_iff_le_not_ge, cl_coe_le, cl_coe_le]
    refine ⟨Finset.subset_insert _ _, fun h => ?_⟩
    have := Finset.le_sup (f := id) (h (Finset.mem_insert_self _ s))
    simp only [id] at this; omega

-- Statement: at `CL` the premise of the backward direction of `gc_sup_iff_unique_minimal` fails: at
-- ⊤ of `CL`, `y ≤ x ⊔ ↑(toDual {0})` has no unique minimal `x`, so that direction holds vacuously
-- there.
example : ¬ ∀ y : CL, ∃! m, Minimal
    (fun x => y ≤ x ⊔ ((OrderDual.toDual ({0} : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL)) m := by
  intro h
  obtain ⟨m, hm, -⟩ := h ((OrderDual.toDual (∅ : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL)
  induction m using WithBot.recBotCoe with
  | bot =>
    have h1 := hm.1
    simp only [bot_sup_eq] at h1
    rw [cl_coe_le] at h1
    exact absurd (h1 (Finset.mem_singleton_self 0)) (Finset.notMem_empty 0)
  | coe d =>
    obtain ⟨s, rfl⟩ : ∃ s : Finset ℕ, OrderDual.toDual s = d := ⟨OrderDual.ofDual d, rfl⟩
    have h1 := hm.1
    simp only at h1
    rw [cl_coe_sup, cl_coe_le] at h1
    have h0 : (0 : ℕ) ∉ s := fun h => by
      have : (0 : ℕ) ∈ s ∩ {0} := Finset.mem_inter.2 ⟨h, Finset.mem_singleton_self 0⟩
      exact absurd (h1 this) (Finset.notMem_empty 0)
    obtain ⟨t, ht0, hlt⟩ := cl_no_minimal_candidate s h0
    have htc : ((OrderDual.toDual (∅ : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL) ≤
        ((OrderDual.toDual t : (Finset ℕ)ᵒᵈ) : CL) ⊔
          ((OrderDual.toDual ({0} : Finset ℕ) : (Finset ℕ)ᵒᵈ) : CL) := by
      rw [cl_coe_sup, cl_coe_le]
      intro x hx
      rcases Finset.mem_inter.1 hx with ⟨hx1, hx2⟩
      rw [Finset.mem_singleton] at hx2; subst hx2
      exact absurd hx1 ht0
    exact absurd (hm.2 htc hlt.le) (not_le_of_gt hlt)

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms no_upper_adjoint_of_moves_bot
#print axioms no_lower_adjoint_of_moves_top
#print axioms gc_upper_deflationary
#print axioms gc_upper_fixed_iff'
#print axioms descent_lands
#print axioms climb_lands_of_wfGT
#print axioms template_descent
#print axioms climb_never_finite
#print axioms exists_lower_adjoint_of_wellFoundedLT
#print axioms jumpR
#print axioms jumpR_mono
#print axioms jumpR_no_lower_adjoint
#print axioms round_gc
#print axioms jumpNN
#print axioms jumpNN_mono
#print axioms jumpNN_cofinal
#print axioms jumpNN_no_lower_adjoint
#print axioms sup_distrib_of_gc
#print axioms distrib_of_forall_gc_sup
#print axioms gc_sup_iff_finite
#print axioms forall_gc_sup_iff_distrib_finite
#print axioms gc_sup_iff_unique_minimal
#print axioms exists_minimal_candidate
#print axioms gc_inf_iff_finite
#print axioms CL
#print axioms cl_distrib
#print axioms cl_coe_sup
#print axioms cl_coe_le
#print axioms cl_join_no_lower_adjoint
#print axioms cl_no_minimal_candidate
end PurityCheck
