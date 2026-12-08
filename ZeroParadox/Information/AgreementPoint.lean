-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): in Cantor space, every route in the cylinder set of `x` at depth `n` agrees with `x` below `n`, and two of them differ at position `n` exactly when the letter type is nontrivial; at every node, the root being depth 0. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.DieBranches
import ZeroParadox.Computability.OffsetReader
import ZeroParadox.Category.IgnoranceSeam
import ZeroParadox.Valuation.DoublingAndTree
import Mathlib.Order.LatticeIntervals
import Mathlib.Tactic

/-!
# Cylinder sets in Cantor space: agreement below the node, a branch at the next position

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I pointers to what Mathlib and the corpus already state; § II two routes in a cylinder set differ at
the next position iff the letter type is nontrivial, with the `Unit` control; § III both at every node.
Long form: `AgreementPoint.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open PiNat

/-! ### § I. Already stated: pointers -/

-- Statement: Mathlib, a route lies in the cylinder set of `x` at depth `n` iff it agrees with `x`
--   below `n`.
#check @PiNat.mem_cylinder_iff
-- Statement: Mathlib, the depth-0 cylinder set is all of Cantor space (the root).
#check @PiNat.cylinder_zero
-- Statement: Mathlib, cylinder sets shrink as the depth grows.
#check @PiNat.cylinder_anti
-- Statement: Mathlib, any `a` is ⊥ of `Set.Ici a`, in any preorder.
#check @Set.Ici.coe_bot
-- Statement: the empty word is ⊥ of the prefix order `PrefixHist`
--   (`ZeroParadox/Computability/OffsetReader.lean` § V).
#check (inferInstance : OrderBot (PrefixHist Bool))
-- Statement: one digit covers the empty word in the prefix order
--   (`ZeroParadox/Category/IgnoranceSeam.lean` § VII, which also states both poles at every `w`).
#check @first_digit_covers
-- Statement: two points of `BTree` below a common point are comparable.
#check @btree_down_chain
-- Statement: given `f` carrying `L` as the prefix order, some other branch agrees with that of `s`
--   at depths `0..n`.
#check @wordBranch_near

/-! ### § II. The next position -/

/-- `Statement:` two routes in the cylinder set of `x : ℕ → β` at depth `n` differ at position `n`
iff `β` is nontrivial; both directions. -/
theorem cylinder_next_differs_iff {β : Type*} (x : ℕ → β) (n : ℕ) :
    (∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n) ↔ Nontrivial β := by
  constructor
  · rintro ⟨y, -, z, -, h⟩
    exact ⟨⟨y n, z n, h⟩⟩
  · intro hβ
    obtain ⟨a, b, hab⟩ := exists_pair_ne β
    refine ⟨Function.update x n a, ?_, Function.update x n b, ?_, by simpa using hab⟩ <;>
    · exact mem_cylinder_iff.2 fun i hi => Function.update_of_ne (by omega) _ _

/-- `Statement:` in Cantor space `ℕ → Bool`, two routes in the cylinder set of `x` at depth `n`
differ at position `n`. -/
theorem cylinder_next_differs (x : ℕ → Bool) (n : ℕ) :
    ∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n :=
  (cylinder_next_differs_iff x n).2 inferInstance

/-- `Statement:` CONTROL, for routes `ℕ → Unit` no two routes in a cylinder set differ at the next
position. -/
theorem cylinder_next_forced (x : ℕ → Unit) (n : ℕ) :
    ¬ ∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n := by
  rintro ⟨y, -, z, -, h⟩
  exact h rfl

/-! ### § III. At every node -/

/-- `Statement:` for every `x : ℕ → Bool` and every depth `n`, every route in the cylinder set of `x`
at depth `n` agrees with `x` below `n`, and two of them differ at position `n`. -/
theorem cylinder_agree_and_branch (x : ℕ → Bool) (n : ℕ) :
    (∀ y ∈ cylinder x n, ∀ i < n, y i = x i) ∧
      ∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n :=
  ⟨fun _ hy => mem_cylinder_iff.1 hy, cylinder_next_differs x n⟩

-- Reading: "agreement point" (Tim, 2026-12-07) names ⊥ of the prefix order, the empty word: every
--   route passes through it, and which branch comes next is open. A node, taken as a start, is
--   ⊥ of its own `Set.Ici` in the prefix order. This is not `ZeroParadox/Information/Dial.lean` § X's
--   "every tape is a local bottom", where a ROUTE is sent to ⊥ of `ℕ → Bool` by `xorOffset` in the
--   pointwise order.

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms cylinder_next_differs_iff
#print axioms cylinder_next_differs
#print axioms cylinder_next_forced
#print axioms cylinder_agree_and_branch
end PurityCheck
