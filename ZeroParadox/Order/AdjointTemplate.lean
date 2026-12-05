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

/-! ### § V. Controls -/

-- Statement: CONTROL for `descent_lands`, kills `WellFoundedLT`: predecessor on `ℤ` is monotone and
-- deflationary, and no iterate is fixed. First unjustified step without it: the well-founded induction.
example (a : ℤ) (n : ℕ) :
    (fun x : ℤ => x - 1) ((fun x : ℤ => x - 1)^[n] a) ≠ (fun x : ℤ => x - 1)^[n] a :=
  fun h => by simp at h

-- Statement: CONTROL for `climb_never_finite`, injectivity is load-bearing, not the carrier: on `ℕ`
-- the non-injective `min (x + 1) 5` moves 0 and reaches the fixed point 5 at step 5. First
-- unjustified step without injectivity: cancelling one `f`.
example : (fun x : ℕ => min (x + 1) 5)^[5] 0 = 5 ∧ (fun x : ℕ => min (x + 1) 5) 5 = 5 := by
  decide

-- Statement: CONTROL for `climb_lands_of_wfGT`, kills `WellFoundedGT`: successor on `ℕ` is monotone
-- and inflationary, and no iterate from 0 is fixed. First unjustified step: the well-founded induction.
example (n : ℕ) :
    (fun x : ℕ => x + 1) ((fun x : ℕ => x + 1)^[n] 0) ≠ (fun x : ℕ => x + 1)^[n] 0 := by
  simp

/-- `Statement:` the map on `ℝ` that is the identity on `x ≤ 0` and `x + 1` on `x > 0`. -/
noncomputable def jumpR (x : ℝ) : ℝ := if x ≤ 0 then x else x + 1

/-- `Statement:` `jumpR` is monotone. -/
theorem jumpR_mono : Monotone jumpR := by
  intro x y h
  unfold jumpR
  split_ifs with h1 h2 h2 <;> linarith

/-- `Statement:` CONTROL for `exists_lower_adjoint_of_wellFoundedLT`, kills `WellFoundedLT`: `jumpR`
is monotone and cofinal on `ℝ` and has no lower adjoint. First unjustified step without it:
`csInf_mem`, since `{x | 1/2 ≤ jumpR x}` is `(0, ∞)`, with no least element. -/
theorem jumpR_no_lower_adjoint : ¬ ∃ l : ℝ → ℝ, GaloisConnection l jumpR := by
  rintro ⟨l, gc⟩
  have hpos : ∀ x : ℝ, 0 < x → l (1 / 2) ≤ x := fun x hx =>
    (gc _ _).2 (by
      unfold jumpR; rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 hx))]; linarith)
  have h0 : l (1 / 2) ≤ 0 := le_of_forall_pos_lt_add fun e he => by
    have := hpos (e / 2) (by linarith); linarith
  have := (gc _ _).1 h0
  unfold jumpR at this; rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)] at this; norm_num at this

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
end PurityCheck
