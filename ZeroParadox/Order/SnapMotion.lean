-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the join map x ↦ x ⊔ a as the closure operator whose closed points are the up-set of a, read as a position and as a motion. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.Snap
import ZeroParadox.Ordinal.SnapNucleus
import ZeroParadox.Die
import Mathlib.Order.Closure
import Mathlib.Order.Atoms
import Mathlib.Tactic

/-!
# The join map: a position read as a motion, and back

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
The join map `x ↦ x ⊔ a` as a closure operator and as the die's `Motion.ofFun`, its closed points the
up-set of `a` (§ I–III); T-SNAP's join conjunct in that form (§ IV); controls (§ V). Prior art, the
direction of each implication and fences: `ZeroParadox/Order/SnapMotion.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ### § I. The join map is a closure operator; its closed points are the up-set -/

section Join
variable {α : Type*} [SemilatticeSup α]

/-- `Statement:` the fixed points of `x ↦ x ⊔ a` are the up-set `Set.Ici a`. -/
theorem fixedPoints_joinMap (a : α) : Function.fixedPoints (fun x => x ⊔ a) = Set.Ici a := by
  ext x; simp [Function.mem_fixedPoints, Function.IsFixedPt, sup_eq_left]

/-- `Statement:` the image of `x ↦ x ⊔ a` is the up-set `Set.Ici a`. -/
theorem range_joinMap (a : α) : Set.range (fun x => x ⊔ a) = Set.Ici a := by
  ext y; constructor
  · rintro ⟨x, rfl⟩; exact le_sup_right
  · intro h; exact ⟨y, sup_eq_left.2 h⟩

/-- `Statement:` `x ↦ x ⊔ a` as a Mathlib `ClosureOperator` (monotone, inflationary, idempotent). -/
def joinClosure (a : α) : ClosureOperator α :=
  ClosureOperator.mk' (fun x => x ⊔ a) (fun _ _ h => sup_le_sup_right h a) (fun _ => le_sup_left)
    (fun x => by rw [sup_assoc, sup_idem])

/-- `Statement:` the closed points of `joinClosure a` are the `x` with `a ≤ x`. -/
theorem joinClosure_isClosed_iff (a x : α) : (joinClosure a).IsClosed x ↔ a ≤ x := by
  rw [ClosureOperator.isClosed_iff]; exact sup_eq_left

-- `Statement:` the closed points are the image, by Mathlib's `setOfPred_isClosed_eq_range_closure`.
example (a : α) : {x | (joinClosure a).IsClosed x} = Set.range (fun x => x ⊔ a) :=
  ClosureOperator.setOfPred_isClosed_eq_range_closure

/-! ### § II. Position to motion, and back -/

/-- `Statement:` `a ↦ (fun x => x ⊔ a)` is one-to-one; no least element is assumed. -/
theorem joinMap_injective : Function.Injective (fun a : α => fun x : α => x ⊔ a) := by
  intro a b h
  have h1 := congrFun h a; have h2 := congrFun h b
  simp only [sup_idem] at h1 h2
  exact le_antisymm (h2 ▸ le_sup_right) (h1 ▸ le_sup_right)

/-- `Statement:` given ⊥ of `α`, the join map sends ⊥ of `α` to `a`, and `a` is the least fixed point
of the join map. So evaluation at ⊥ of `α` is a left inverse of `joinMap_injective`'s map. -/
theorem joinMap_bot [OrderBot α] (a : α) :
    (⊥ : α) ⊔ a = a ∧ IsLeast (Function.fixedPoints (fun x => x ⊔ a)) a := by
  refine ⟨bot_sup_eq a, ?_⟩
  rw [fixedPoints_joinMap]; exact isLeast_Ici

/-- `Statement:` the join map is the identity iff `a` is ⊥ of `α`. -/
theorem joinMap_eq_id_iff [OrderBot α] (a : α) : (fun x : α => x ⊔ a) = id ↔ a = ⊥ := by
  constructor
  · intro h; have := congrFun h ⊥; simpa using this
  · rintro rfl; funext x; simp

/-! ### § III. The two faces under one motion (the die's `Motion.ofFun`) -/

/-- `Statement:` under `Motion.ofFun (· ⊔ a)`, ⊥ of `α` leaves iff `a ≠ ⊥`, and `a` steps to itself
only. -/
theorem joinMotion_faces [OrderBot α] (a : α) :
    ((Motion.ofFun (fun x : α => x ⊔ a)).LeavesAt ⊥ ↔ a ≠ ⊥) ∧
      (Motion.ofFun (fun x : α => x ⊔ a)).SelfOnlyAt a := by
  refine ⟨?_, (Motion.selfOnlyAt_ofFun_iff _ a).2 (sup_idem a)⟩
  rw [Motion.leavesAt_ofFun_iff]; simp

-- `Statement:` at one point under one motion the two faces exclude each other
-- (`Motion.not_selfOnlyAt_and_leavesAt`).
example [OrderBot α] (a : α) :
    ¬ ((Motion.ofFun (fun x : α => x ⊔ a)).SelfOnlyAt ⊥ ∧
      (Motion.ofFun (fun x : α => x ⊔ a)).LeavesAt ⊥) :=
  Motion.not_selfOnlyAt_and_leavesAt _ _

-- `Statement:` CONTROL, every point `a` is ⊥ of `α` sent through SOME closure operator, its join
-- closure; so "`a` is the image of ⊥ of `α` under a closure" says nothing until the closure is named.
example [OrderBot α] (a : α) : ∃ c : ClosureOperator α, c ⊥ = a := ⟨joinClosure a, bot_sup_eq a⟩

end Join

-- `Statement:` CONTROL, every point is the only fixed point of SOME map, the constant one; so "a
-- position is the fixed point of a motion" says nothing until the motion is named.
example {α : Type*} (y : α) : Function.fixedPoints (fun _ : α => y) = {y} := by
  ext x; simp [Function.mem_fixedPoints, Function.IsFixedPt, eq_comm]

-- `Statement:` CONTROL `Unit`: the join map is `id` and nothing leaves.
example : (fun x : Unit => x ⊔ ()) = id ∧ ¬ (Motion.ofFun (fun x : Unit => x ⊔ ())).LeavesAt () := by
  refine ⟨funext fun _ => rfl, ?_⟩
  rw [Motion.leavesAt_ofFun_iff]; simp

-- `Statement:` `Bool`: under `(· ⊔ true)`, `false` (⊥ of `Bool`) leaves and `true` steps only to itself.
example : (Motion.ofFun (fun x : Bool => x ⊔ true)).LeavesAt false ∧
    (Motion.ofFun (fun x : Bool => x ⊔ true)).SelfOnlyAt true :=
  ⟨(Motion.leavesAt_ofFun_iff _ _).2 (by decide), (Motion.selfOnlyAt_ofFun_iff _ _).2 (by decide)⟩

/-! ### § IV. ZP-A's vocabulary: T-SNAP's join conjunct is the join motion applied to `S 0` -/

/-- `Statement:` in a `ZPSemilattice`, under `t_snap_given`'s binders, the map `x ↦ join x (S 1)`
sends `S 0` to `S 1` (T-SNAP's join conjunct), its fixed points are the up-set `{x | le (S 1) x}` of
`t_snap_accessible_proper_subset`, and ⊥ of `L` is not among them. -/
theorem zp_snap_as_motion {L : Type*} [ZPSemilattice L] (S : ℕ → L)
    (hcc1 : S 0 = ZPSemilattice.bot) (hocc : S 1 ≠ S 0) :
    ZPSemilattice.join (S 0) (S 1) = S 1 ∧
      Function.fixedPoints (fun x => ZPSemilattice.join x (S 1)) = {x | ZPSemilattice.le (S 1) x} ∧
      ZPSemilattice.bot ∉ Function.fixedPoints (fun x => ZPSemilattice.join x (S 1)) := by
  refine ⟨(t_snap_given S hcc1 hocc).2.2, ?_, ?_⟩
  · ext x
    show ZPSemilattice.join x (S 1) = x ↔ ZPSemilattice.join (S 1) x = x
    rw [ZPSemilattice.join_comm]
  · intro h
    have h' : ZPSemilattice.join ZPSemilattice.bot (S 1) = ZPSemilattice.bot := h
    rw [ZPSemilattice.bot_join] at h'
    exact hocc (h'.trans hcc1.symm)

-- `Statement:` for every `s` of `L`, the map `x ↦ join s x` is the identity on all of `L` iff `s` is ⊥ of
-- `L` (`da2_bottom_characterization`, read with the map named); by `join_comm` it is the map
-- `x ↦ join x s` of `zp_snap_as_motion`, at `s := S 1`.
example {L : Type*} [ZPSemilattice L] (s : L) :
    (fun x => ZPSemilattice.join s x) = id ↔ s = ZPSemilattice.bot := by
  rw [← da2_bottom_characterization]; exact ⟨fun h x => congrFun h x, fun h => funext h⟩

/-! ### § V. Steps off a fixed source, closures by their closed points, and the ε₀ closure -/

-- `Statement:` covers of ⊥ of `α` are its atoms, as subtypes (Mathlib `bot_covBy_iff`).
example {α : Type*} [PartialOrder α] [OrderBot α] : {a : α // ⊥ ⋖ a} ≃ {a : α // IsAtom a} :=
  Equiv.subtypeEquivRight fun _ => bot_covBy_iff

-- `Statement:` CONTROL, off a source that is not fixed a step is not determined by its target: in
-- `Set Bool`, `{true} ⋖ univ` and `{false} ⋖ univ` are distinct steps with one target.
example : ({true} : Set Bool) ⋖ Set.univ ∧ ({false} : Set Bool) ⋖ Set.univ ∧
    ({true} : Set Bool) ≠ {false} := by
  have h : ∀ b : Bool, ({b} : Set Bool) ⋖ Set.univ := fun b => by
    have : (Set.univ : Set Bool) = insert (!b) {b} := by
      ext x; cases x <;> cases b <;> simp
    rw [this]; exact Set.covBy_insert (by cases b <;> simp)
  exact ⟨h true, h false, by simp⟩

/-- `Statement:` for a closure operator `c` on a partial order with ⊥ of `α`, `c ⊥` is the least
closed point. -/
theorem isLeast_closure_bot {α : Type*} [PartialOrder α] [OrderBot α] (c : ClosureOperator α) :
    IsLeast {x | c.IsClosed x} (c ⊥) :=
  ⟨c.isClosed_closure ⊥, fun _ hx => ClosureOperator.closure_min bot_le hx⟩

-- `Statement:` a closure operator is determined by its closed points (Mathlib
-- `ClosureOperator.ext_isClosed`).
example {α : Type*} [PartialOrder α] (c d : ClosureOperator α)
    (h : ∀ x, c.IsClosed x ↔ d.IsClosed x) : c = d :=
  ClosureOperator.ext_isClosed c d h

-- `Statement:` `snapNucleus` sends ⊥ of `Ordinal` to ε₀, fixes ε₀, and moves ⊥ of `Ordinal`.
example : snapNucleus (⊥ : Ordinal) = epsilonZero ∧ snapNucleus epsilonZero = epsilonZero ∧
    snapNucleus (⊥ : Ordinal) ≠ ⊥ :=
  ⟨snapNucleus_bot, snapNucleus_epsilon0, snapNucleus_bot_ne_bot⟩

/-- `Statement:` `snapNucleus` on `Ordinal` is not the join map `x ↦ x ⊔ ε₀`: under the join map
`ε₀ + 1` would be fixed, and it is not a fixed point of `α ↦ ω ^ α`. -/
theorem snapNucleus_ne_joinMap :
    (fun x : Ordinal => snapNucleus x) ≠ fun x => x ⊔ epsilonZero := by
  rw [← snapNucleus_bot]
  intro h
  set e := snapNucleus (⊥ : Ordinal) with he
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  have hfix : ∀ y, Ordinal.omega0 ^ snapNucleus y = snapNucleus y := fun y => Ordinal.nfp_fp hn y
  have h1 : snapNucleus (e + 1) = e + 1 := by
    have := congrFun h (e + 1); simpa [le_add_right] using this
  have he1 : Ordinal.omega0 ^ (e + 1) = e + 1 := by have := hfix (e + 1); rwa [h1] at this
  have hee : Ordinal.omega0 ^ e = e := hfix ⊥
  have hpos : (1 : Ordinal) < e := by
    have h0 : e ≠ 0 := by
      intro h0; rw [h0] at hee; simp at hee
    have h1' : e ≠ 1 := by
      intro h1'; rw [h1', Ordinal.opow_one] at hee; exact (ne_of_gt Ordinal.one_lt_omega0) hee
    exact lt_of_le_of_ne (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)) (Ne.symm h1')
  rw [Ordinal.opow_add, Ordinal.opow_one, hee] at he1
  have hle : e * 2 ≤ e * Ordinal.omega0 :=
    by gcongr; exact (Ordinal.natCast_lt_omega0 2).le
  have h2 : e * 2 = e + e := by
    rw [show (2 : Ordinal) = 1 + 1 by norm_num, mul_add, mul_one]
  have hlt : e + 1 < e + e := (add_lt_add_iff_left e).2 hpos
  rw [he1] at hle; rw [h2] at hle
  exact absurd hle (not_le.2 hlt)

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms fixedPoints_joinMap
#print axioms range_joinMap
#print axioms joinClosure
#print axioms joinClosure_isClosed_iff
#print axioms joinMap_injective
#print axioms joinMap_bot
#print axioms joinMap_eq_id_iff
#print axioms joinMotion_faces
#print axioms zp_snap_as_motion
#print axioms isLeast_closure_bot
#print axioms snapNucleus_ne_joinMap
end PurityCheck
