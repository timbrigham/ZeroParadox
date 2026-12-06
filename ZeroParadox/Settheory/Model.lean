import ZeroParadox.Valuation.Scale
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Tactic
import ZeroParadox.Order.AdjointTemplate

/-!
# ZPJ — Concrete ValuationStructure Instance: (ℕ∞, min, ⊤)

## Engineer's Take

The abstract machine in ZPJ_Scale proves that *if* a type has a scale operation with
the right valuation behaviour, *then* AFA content follows. This file builds the type
that has that behaviour. The concrete carrier is ℕ∞ = WithTop ℕ — the extended naturals
— where the join operation is min, the bottom element is ⊤ (the natural maximum), and
scale is just add-one. ⊤ + 1 = ⊤ in WithTop ℕ, so ⊤ is the unique fixed point.
Everything else is provable by arithmetic.

*(Editor's note, outside the Take: the Take above says "ZPJ_Scale", a pre-reorg module name that
resolves to nothing at HEAD — it is now `ZeroParadox/Valuation/Scale.lean`. **The Take is Tim's voice
and is left exactly as written**; a mechanical path sweep rewrote it on 2026-08-02 and was reverted.
Only Tim edits a Take, so the pointer lives here instead.)*

## The model

ℕ∞ with join = min and bot = ⊤ satisfies ZPSemilattice:

  - A1–A3: min is associative, commutative, idempotent
  - A4: min ⊤ x = x because ⊤ is the maximum, so x ≤ ⊤ for all x

With scale = (· + 1) and val = id, ValuationStructure holds:

  - scale_bot: ⊤ + 1 = ⊤   (WithTop.top_add)
  - val_bot:   id ⊤ = ⊤     (trivial)
  - val_unique: id x = ⊤ → x = ⊤   (trivial)
  - val_scale: x ≠ ⊤ → id (x + 1) = id x + 1   (rfl)

The induced ZP order reverses ℕ∞'s natural order: x ≤_ZP y iff min x y = y iff x ≥ y.
So ⊤ is the ZP-bottom (valuation ∞, unique fixed point), and 0 is the ZP-maximum
(valuation 0, the fully constrained state).

## The indexed-family picture

The abstract gap in ZeroParadox/Valuation/Scale.lean asked for an infinite domain where scale can increase
valuation without bound. ℕ∞ resolves this: each n : ℕ is a level with val n = n,
scale shifts n to n + 1, and iterating scale from n never reaches ⊤ of ℕ∞ (the iterate example below;
no convergence is stated). Reading: the "indexed family (L₀, L₁, ...)" as Lₙ = {n, ⊤}, not built here.

## What this delivers

The full derivation chain now has a concrete model:

  (ℕ∞, min, ⊤) : ZPSemilattice
    + ValuationStructure (scale = +1, val = id)
    → AbstractSelfApp (via toAbstractSelfApp)
    → AFA content: natInf_selfMem_singleton = {⊤}

All results are sorry-free and derived from ℕ∞ arithmetic + ZeroParadox/Valuation/Scale.lean theorems.
-/

namespace ZeroParadox

open ZeroParadox ZPSemilattice
open ZeroParadox

/-! ## § I. ZPSemilattice Instance for ℕ∞ -/

/-- ℕ∞ with join = min and bot = ⊤ is a ZPSemilattice.
    The ZP partial order (x ≤_ZP y ↔ min x y = y) reverses ℕ∞'s natural ordering. -/
-- [ZP-CUSTOM] instance: ZPSemilattice ℕ∞ with inverted order | reason: Mathlib's WithTop ℕ has ≤ as its standard order (⊤ is maximum). Here join = min and bot = ⊤ — a deliberate reversal. The ZP partial order x ≤_ZP y ↔ min x y = y makes ⊤ the bottom (valuation ∞) and 0 the maximum (fully constrained). No Mathlib instance covers this inverted reading.
noncomputable instance instNatInfZPS : ZPSemilattice ℕ∞ where
  join       := min
  bot        := ⊤
  join_assoc := min_assoc
  join_comm  := min_comm
  join_idem  := min_self
  bot_join   := fun _ => min_eq_right le_top

/-! ## § II. ValuationStructure Instance for ℕ∞ -/

/-- ℕ∞ carries a ValuationStructure with scale = (· + 1) and val = id.
    All four axioms reduce to one-line ℕ∞ arithmetic. -/
-- [ZP-CUSTOM] instance: ValuationStructure ℕ∞ (scale = +1, val = id) | reason: The concrete model witnessing that ValuationStructure's abstract gap (a type satisfying all four axioms) has an actual inhabitant. val = id works because ℕ∞ already carries its own depth as its value; scale = +1 satisfies val_scale by rfl.
noncomputable instance instNatInfVal : ValuationStructure ℕ∞ where
  scale      := fun x => x + 1
  val        := id
  scale_bot  := WithTop.top_add 1
  val_bot    := rfl
  val_unique := fun _x hx => hx
  val_scale  := fun _x _hx => rfl

-- Reading: CARRIER, this model only (not abstract `collect`). Its join, ⊥ and scale are the min-plus
-- semiring's addition, zero and multiplication by `trop 1` in Mathlib's `MinTropical ℕ∞`
-- (`MinTropical.trop_top`, `MinTropical.untrop_add`, `MinTropical.untrop_mul`), so `scale_bot` is `zero_mul`:
-- "∞ is the zero of this semiring" (Pin, "Tropical Semirings", in *Idempotency* (Cambridge UP 1998);
-- author's preprint p. 3).

-- Statement: `trop` sends this model's join to tropical `+`, ⊥ to tropical `0` and scale to `* trop 1`,
-- so `scale_bot` is `zero_mul`.
example : (∀ x y : ℕ∞, MinTropical.trop (join x y) = MinTropical.trop x + MinTropical.trop y) ∧
    MinTropical.trop (bot : ℕ∞) = 0 ∧
    (∀ x : ℕ∞, MinTropical.trop (ValuationStructure.scale x) =
      MinTropical.trop x * MinTropical.trop (1 : ℕ∞)) ∧
    MinTropical.trop (ValuationStructure.scale (bot : ℕ∞)) = 0 :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, zero_mul (MinTropical.trop (1 : ℕ∞))⟩

-- Statement: scale is deflationary in the ZP order and not inflationary, join is inflationary, and
-- `scale_bot` follows from deflationarity alone (the arrow beside `t_snap_irreversible`).
example : (∀ x : ℕ∞, le (ValuationStructure.scale x) x) ∧
    ¬ (∀ x : ℕ∞, le x (ValuationStructure.scale x)) ∧ (∀ y z : ℕ∞, le z (join y z)) ∧
    ValuationStructure.scale (bot : ℕ∞) = bot := by
  have hd : ∀ x : ℕ∞, le (ValuationStructure.scale x) x := fun x =>
    show min (x + 1) x = x from min_eq_right le_self_add
  refine ⟨hd, fun h => ?_, fun y z => ?_, le_antisymm (hd _) (bot_le _)⟩
  · have h0 : min (0 : ℕ∞) (0 + 1) = 0 + 1 := h 0
    simp at h0
  · show min z (min y z) = min y z; simp

-- Statement: iterating scale from any element other than ⊥ never reaches ⊥.
example (x : ℕ∞) (hx : x ≠ bot) (k : ℕ) : ValuationStructure.scale^[k] x ≠ bot := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact WithTop.add_ne_top.mpr ⟨ih, WithTop.one_ne_top⟩

/-- `Statement:` in ℕ∞'s own order, not the reversed ZP order, `· + 1` has no upper adjoint: it
moves 0 of `ℕ∞`, ⊥ of `ℕ∞` in that order (`no_upper_adjoint_of_moves_bot`). -/
theorem enat_succ_no_upper_adjoint : ¬ ∃ g : ℕ∞ → ℕ∞, GaloisConnection (· + 1) g :=
  no_upper_adjoint_of_moves_bot (by simp)

/-- `Statement:` in ℕ∞'s own order, `y ↦ y - 1` is the lower adjoint of `· + 1`
(Mathlib `tsub_le_iff_right`). -/
theorem enat_pred_gc : GaloisConnection (fun y : ℕ∞ => y - 1) (· + 1) :=
  fun _ _ => tsub_le_iff_right

/-- `Statement:` from `n : ℕ`, `n` steps of `y ↦ y - 1` reach 0 of `ℕ∞`, and ⊤ of `ℕ∞` is fixed. -/
theorem enat_pred_descent (n : ℕ) :
    (fun y : ℕ∞ => y - 1)^[n] (n : ℕ∞) = 0 ∧ (⊤ : ℕ∞) - 1 = ⊤ := by
  refine ⟨?_, by simp⟩
  have : ∀ m k : ℕ, (fun y : ℕ∞ => y - 1)^[k] (m : ℕ∞) = ((m - k : ℕ) : ℕ∞) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      norm_cast
  simpa using this n n

/-! ## § III. Derived AFA Content -/

/-- The unique fixed point of (· + 1) in ℕ∞ is ⊤. -/
theorem natInf_scale_unique_fp (x : ℕ∞) (h : x + 1 = x) : x = ⊤ :=
  scale_unique_fp x h

/-- {x : ℕ∞ | x + 1 = x} = {⊤}. -/
theorem natInf_selfMem_singleton :
    {x : ℕ∞ | x + 1 = x} = ({⊤} : Set ℕ∞) :=
  val_selfMem_singleton

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox

#print axioms instNatInfZPS
#print axioms instNatInfVal
#print axioms natInf_scale_unique_fp
#print axioms natInf_selfMem_singleton
#print axioms enat_succ_no_upper_adjoint
#print axioms enat_pred_gc
#print axioms enat_pred_descent

end PurityCheck
