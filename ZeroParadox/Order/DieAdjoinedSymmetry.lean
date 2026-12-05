-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the symmetries of a carrier with one adjoined point, `Option α`: free, the adjoined point moves; pinned by an order or a step relation, the symmetries are exactly those of `α`. Curated results indexed in ZeroParadox/MANIFEST.md.

import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# One adjoined point: free or pinned

## Engineer's Take

You know the difference between this being rooted or unrooted and there being either two or three
depending on if it's in a position or not... All of that explains a whole lot of things throughout the
corpus that I've never quite been able to put my finger on.. I think that might be a big unifying
thread

---

## Formal Overview (AI-assisted)
The adjoined point `none` of `Option α` with no structure (§ I), under an order (§ II), under a step
relation (§ III); counts and controls (§ IV). Standard: a point stabiliser in the symmetric group on
`n + 1` letters is the symmetric group on `n`.
-/

namespace ZeroParadox

open Equiv

/-! ### § I. No structure: the adjoined point moves, and its stabiliser is `Perm α` -/

-- The `DecidableEq` binder is kept on purpose: it builds the transposition without `Classical.choice`.
set_option linter.unusedDecidableInType false in
/-- `Statement:` some permutation of `Option α` moves `none` iff `α` is inhabited. -/
theorem perm_option_moves_none_iff (α : Type*) [DecidableEq α] :
    (∃ σ : Perm (Option α), σ none ≠ none) ↔ Nonempty α := by
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨a, -⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨a⟩
  · rintro ⟨a⟩
    -- the transposition of `none` and `some a`, by hand (`Equiv.swap` carries `Classical.choice`)
    let t : Option α → Option α := fun x => match x with
      | none => some a
      | some b => if b = a then none else some b
    have tt : ∀ x, t (t x) = x := by
      intro x
      cases x with
      | none => simp only [t, ite_true]
      | some b =>
        by_cases h : b = a
        · subst h; simp only [t, ite_true]
        · simp [t, h]
    exact ⟨⟨t, t, tt, tt⟩, Option.some_ne_none a⟩

/-- `Statement:` a permutation of `Option α` fixes `none` iff it is `Equiv.optionCongr e` for a
    permutation `e` of `α`. -/
theorem perm_option_fixes_none_iff {α : Type*} (σ : Perm (Option α)) :
    σ none = none ↔ ∃ e : Perm α, σ = e.optionCongr := by
  constructor
  · intro h0
    have hs : ∀ (τ : Perm (Option α)), τ none = none → ∀ x : α, (τ (some x)).isSome := by
      intro τ ht x
      cases hx : τ (some x) with
      | none => exact absurd (τ.injective (hx.trans ht.symm)) (Option.some_ne_none x)
      | some y => rfl
    have h0' : σ.symm none = none := by
      conv_lhs => rw [← h0]
      exact Equiv.symm_apply_apply σ none
    refine ⟨⟨fun x => (σ (some x)).get (hs σ h0 x), fun x => (σ.symm (some x)).get (hs σ.symm h0' x),
      fun x => ?_, fun x => ?_⟩, ?_⟩
    · apply Option.some_injective
      simp only [Option.some_get, Equiv.symm_apply_apply]
    · apply Option.some_injective
      simp only [Option.some_get, Equiv.apply_symm_apply]
    · apply Equiv.ext
      intro x
      cases x with
      | none => exact h0
      | some x => exact (Option.some_get _).symm
  · rintro ⟨e, rfl⟩
    rfl

/-! ### § II. An order pins the adjoined point -/

section
-- [ZP port] Lean 4.35: Mathlib's `WithBot`/`WithTop` `Preorder` carries `Classical.choice`; pin the
-- bare `instLE`, as `ZeroParadox/Die.lean` § XV does.
attribute [local instance high] WithBot.instLE WithTop.instLE

/-- `Statement:` every order automorphism of `WithBot α` fixes ⊥ of `WithBot α`. -/
theorem withBot_orderIso_fixes_bot {α : Type*} [LE α] (e : WithBot α ≃o WithBot α) :
    e ⊥ = ⊥ := by
  have h1 : e ⊥ ≤ e (e.symm ⊥) := e.le_iff_le.2 (WithBot.LE.bot_le _)
  rw [e.apply_symm_apply] at h1
  cases hx : e ⊥ with
  | bot => rfl
  | coe a => rw [hx] at h1; cases h1

/-- `Statement:` every order automorphism of `WithTop α` fixes ⊤ of `WithTop α`. -/
theorem withTop_orderIso_fixes_top {α : Type*} [LE α] (e : WithTop α ≃o WithTop α) :
    e ⊤ = ⊤ := by
  have h1 : e (e.symm ⊤) ≤ e ⊤ := e.le_iff_le.2 (WithTop.LE.le_top _)
  rw [e.apply_symm_apply] at h1
  cases hx : e ⊤ with
  | top => rfl
  | coe a => rw [hx] at h1; cases h1

end

/-! ### § III. A step relation pins the adjoined point -/

/-- `Statement:` under the relation "`a` is `none` and `b` is not", a permutation of `Option α` is
    a symmetry iff it fixes `none`. -/
theorem adjoinedSource_sym_iff {α : Type*} (σ : Perm (Option α)) :
    (∀ a b, (σ a = none ∧ σ b ≠ none ↔ a = none ∧ b ≠ none)) ↔ σ none = none := by
  constructor
  · intro h
    cases hx : σ.symm none with
    | none =>
      have := congrArg σ hx
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    | some d => exact ((h none (some d)).2 ⟨rfl, Option.some_ne_none d⟩).1
  · intro h0 a b
    have key : ∀ x, σ x = none ↔ x = none := fun x =>
      ⟨fun hx => σ.injective (hx.trans h0.symm), fun hx => hx ▸ h0⟩
    exact and_congr (key a) (not_congr (key b))

/-- `Statement:` if `α` has two distinct points, under the symmetric relation "exactly one of `a`,
    `b` is `none`", a permutation of `Option α` is a symmetry iff it fixes `none`. -/
theorem adjoinedHub_sym_iff {α : Type*} {a₁ a₂ : α} (h12 : a₁ ≠ a₂) (σ : Perm (Option α)) :
    (∀ a b, ((σ a = none ∧ σ b ≠ none) ∨ (σ b = none ∧ σ a ≠ none) ↔
      (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none))) ↔ σ none = none := by
  constructor
  · intro h
    cases hc : σ none with
    | none => rfl
    | some c =>
      have h1 := (h (some a₁) none).2 (Or.inr ⟨rfl, Option.some_ne_none _⟩)
      have h2 := (h (some a₂) none).2 (Or.inr ⟨rfl, Option.some_ne_none _⟩)
      rw [hc] at h1 h2
      have e1 : σ (some a₁) = none := by
        rcases h1 with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h (Option.some_ne_none c)
      have e2 : σ (some a₂) = none := by
        rcases h2 with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h (Option.some_ne_none c)
      exact absurd (Option.some_injective _ (σ.injective (e1.trans e2.symm))) h12
  · intro h0 a b
    have key : ∀ x, σ x = none ↔ x = none := fun x =>
      ⟨fun hx => σ.injective (hx.trans h0.symm), fun hx => hx ▸ h0⟩
    exact or_congr (and_congr (key a) (not_congr (key b))) (and_congr (key b) (not_congr (key a)))

/-! ### § IV. Counts, and the projective line over the two-element field -/

/-- `Statement:` on `Option (ZMod 2)`, a permutation fixes `none` iff it is a translation
    `z ↦ z + d` on `ZMod 2`. -/
theorem perm_option_zmod2_fixes_none_iff (σ : Perm (Option (ZMod 2))) :
    σ none = none ↔ ∃ d : ZMod 2, ∀ z, σ (some z) = some (z + d) := by
  revert σ
  decide

-- Statement: `Option (Fin 2)` has 6 permutations, and 2 of them fix `none`.
example : Fintype.card (Perm (Option (Fin 2))) = 6 ∧
    (Finset.univ.filter fun σ : Perm (Option (Fin 2)) => σ none = none).card = 2 := by
  decide
-- Statement: symmetry counts on `Option (Fin 2)`: under "`a ≠ b`" 6; with `none` stepping to every
-- point 2; under the undirected star at `none` 2; under the chain `none < some 0 < some 1` 1.
example :
    (Finset.univ.filter fun σ : Perm (Option (Fin 2)) => ∀ a b : Option (Fin 2),
      (σ a ≠ σ b ↔ a ≠ b)).card = 6 ∧
    (Finset.univ.filter fun σ : Perm (Option (Fin 2)) => ∀ a b : Option (Fin 2),
      (σ a = none ∧ σ b ≠ none ↔ a = none ∧ b ≠ none)).card = 2 ∧
    (Finset.univ.filter fun σ : Perm (Option (Fin 2)) => ∀ a b : Option (Fin 2),
      ((σ a = none ∧ σ b ≠ none) ∨ (σ b = none ∧ σ a ≠ none) ↔
        (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none))).card = 2 ∧
    (Finset.univ.filter fun σ : Perm (Option (Fin 2)) => ∀ a b : Option (Fin 2),
      ((σ a = none ∧ σ b ≠ none) ∨ (σ a = some 0 ∧ σ b = some 1) ↔
        (a = none ∧ b ≠ none) ∨ (a = some 0 ∧ b = some 1))).card = 1 := by
  decide
-- Statement: the strict order of `WithBot (Fin 2)` (⊥ of `WithBot (Fin 2)` below the chain `0 < 1`)
-- has 1 symmetry, and the bare carrier `WithBot (Fin 2)` has 6 permutations.
example :
    letI : Fintype (WithBot (Fin 2)) := inferInstanceAs (Fintype (Option (Fin 2)))
    letI : DecidableEq (WithBot (Fin 2)) := inferInstanceAs (DecidableEq (Option (Fin 2)))
    (Finset.univ.filter fun σ : Perm (WithBot (Fin 2)) => ∀ a b : WithBot (Fin 2),
      (σ a < σ b ↔ a < b)).card = 1 ∧ Fintype.card (Perm (WithBot (Fin 2))) = 6 := by
  decide
-- Statement: CONTROLS: `Fin 3` with no relation 6, as a chain 1; `Option Unit` 2; `Option Empty` 1.
example :
    Fintype.card (Perm (Fin 3)) = 6 ∧
    (Finset.univ.filter fun σ : Perm (Fin 3) => ∀ a b : Fin 3, (σ a < σ b ↔ a < b)).card = 1 ∧
    Fintype.card (Perm (Option Unit)) = 2 ∧ Fintype.card (Perm (Option Empty)) = 1 := by
  decide
-- Statement: CONTROL: with one leaf (`α = Unit`) the undirected star at `none` is one edge, and a
-- symmetry of it moves `none`.
example : ∃ σ : Perm (Option Unit), σ none ≠ none ∧ ∀ a b : Option Unit,
    ((σ a = none ∧ σ b ≠ none) ∨ (σ b = none ∧ σ a ≠ none) ↔
      (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none)) := by
  decide
-- Statement: four points, `Option (Option (Fin 2))`: 24 permutations; under the undirected star at
-- `none` 6; with `none` below every point and `some none` above every point, the two `some (some _)`
-- incomparable, 2.
example :
    Fintype.card (Perm (Option (Option (Fin 2)))) = 24 ∧
    (Finset.univ.filter fun σ : Perm (Option (Option (Fin 2))) => ∀ a b : Option (Option (Fin 2)),
      ((σ a = none ∧ σ b ≠ none) ∨ (σ b = none ∧ σ a ≠ none) ↔
        (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none))).card = 6 ∧
    (Finset.univ.filter fun σ : Perm (Option (Option (Fin 2))) => ∀ a b : Option (Option (Fin 2)),
      ((σ a = none ∧ σ b ≠ none) ∨ (σ b = some none ∧ σ a ≠ some none) ↔
        (a = none ∧ b ≠ none) ∨ (b = some none ∧ a ≠ some none))).card = 2 := by
  decide

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms perm_option_moves_none_iff
#print axioms perm_option_fixes_none_iff
#print axioms withBot_orderIso_fixes_bot
#print axioms withTop_orderIso_fixes_top
#print axioms adjoinedSource_sym_iff
#print axioms adjoinedHub_sym_iff
#print axioms perm_option_zmod2_fixes_none_iff
end PurityCheck
