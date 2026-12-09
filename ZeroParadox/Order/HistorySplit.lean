-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the play-from-the-cut idempotent on route × cut depth splits through the history tree; the retraction keeps the first n letters and has the back clause; the section pads and plays, and has the back clause iff the alphabet is a subsingleton. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.HistoryTree
import ZeroParadox.Information.AgreementPoint
import Mathlib.Tactic

/-!
# The history tree as the splitting of the play-from-the-cut idempotent

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`cutWord` and `padPlay` split the idempotent UP of `playMotion σ` through `hist β` (`cutWord_padPlay`,
`padPlay_cutWord`). Prior art and the first unjustified step: `ZeroParadox/Order/HistoryTree.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.HistoryTree

open ZeroParadox PiNat Function

variable {β : Type}

/-- `Statement:` on route × cut depth, UP `(y, n) ↦ (cylResolve σ y n, n)`, step: depth plus one
and the new route in the cylinder of the old one at the old depth. -/
def playMotion (σ : List β → β) : Motion ((ℕ → β) × ℕ) :=
  Motion.ofTotal (fun p => (cylResolve σ p.1 p.2, p.2))
    (fun p => by simp only [cylResolve_idem]) (fun p p' => p'.2 = p.2 + 1 ∧ p'.1 ∈ cylinder p.1 p.2)

/-- `Statement:` at depth `n`, the first component of UP of `playMotion σ` is UP of
`cylResolveMotion σ n st`, for every step relation `st`. -/
theorem playMotion_up (σ : List β → β) (y : ℕ → β) (n : ℕ) (st : (ℕ → β) → (ℕ → β) → Prop) :
    ((playMotion σ).up (y, n)).map Prod.fst = (cylResolveMotion σ n st).up y := by
  simp [playMotion, cylResolveMotion, Motion.ofTotal]

/-- `Statement:` the first `n` letters of the route `y`, for `(y, n)`. -/
def cutWord (p : (ℕ → β) × ℕ) : List β := (List.range p.2).map p.1

/-- `Statement:` routes in one cylinder at depth `n` have the same `cutWord` there. -/
theorem cutWord_eq_of_mem_cylinder {y z : ℕ → β} {n : ℕ} (h : z ∈ cylinder y n) :
    cutWord (z, n) = cutWord (y, n) := by
  unfold cutWord; apply List.map_congr_left; intro i hi
  exact mem_cylinder_iff.1 h i (List.mem_range.1 hi)

/-- `Statement:` `cutWord` is a strict map of motions from `playMotion σ` to `hist β`. -/
def cutWordHom (σ : List β → β) : Motion.Hom (playMotion σ) (hist β) where
  toFun := cutWord
  map_step := by
    rintro ⟨y, n⟩ ⟨y', n'⟩ ⟨h1, h2⟩
    simp only at h1 h2; subst h1
    refine ⟨y' n, ?_⟩
    show (List.range (n + 1)).map y' = _
    rw [List.range_succ, List.map_append]; simp only [List.map_cons, List.map_nil]
    rw [show (List.range n).map y' = cutWord (y', n) from rfl, cutWord_eq_of_mem_cylinder h2]
  map_up := by
    rintro ⟨y, n⟩
    simp only [playMotion, hist, Motion.ofTotal, Part.map_some, id]
    congr 1
    exact (cutWord_eq_of_mem_cylinder (cylResolve_mem_cylinder σ y n)).symm

/-- `Statement:` `cutWordHom σ` has the back clause (`Motion.StepBack`). -/
theorem cutWord_stepBack (σ : List β → β) :
    Motion.StepBack (playMotion σ) (hist β) (cutWordHom σ).toFun := by
  rintro ⟨y, n⟩ c ⟨b, hb⟩
  refine ⟨(update y n b, n + 1), ⟨rfl, update_mem_cylinder y n b⟩, ?_⟩
  rw [hb]; show (List.range (n + 1)).map (update y n b) = cutWord (y, n) ++ [b]
  rw [List.range_succ, List.map_append]; simp only [List.map_cons, List.map_nil, update_self]
  congr 1
  apply List.map_congr_left; intro i hi
  exact update_of_ne (Nat.ne_of_lt (List.mem_range.1 hi)) _ _

/-- `Statement:` `cutWord` on `(ℕ → Bool) × ℕ` is not one-to-one. -/
theorem cutWord_not_injective : ¬ Injective (cutWord : (ℕ → Bool) × ℕ → List Bool) := fun h => by
  have := congrArg (fun p => p.1 0) (@h ((fun _ => true), 0) ((fun _ => false), 0) rfl)
  simp at this

/-- `Statement:` `cutWord` is one-to-one iff `β` is a subsingleton; both directions. -/
theorem cutWord_injective_iff : Injective (cutWord : (ℕ → β) × ℕ → List β) ↔ Subsingleton β := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have := congrArg (fun p => p.1 0) (@h ((fun _ => a), 0) ((fun _ => b), 0) rfl)
    simpa using this
  · intro _ p q h
    have hl := congrArg List.length h
    simp only [cutWord, List.length_map, List.length_range] at hl
    exact Prod.ext (funext fun _ => Subsingleton.elim _ _) hl

/-- `Statement:` pad `w` with `default` to a route, play `σ` from depth `w.length`, keep that depth. -/
def padPlay [Inhabited β] (σ : List β → β) (w : List β) : (ℕ → β) × ℕ :=
  (cylResolve σ (fun k => w.getD k default) w.length, w.length)

/-- `Statement:` reading the padded route below `w.length` returns `w`. -/
theorem map_range_getD [Inhabited β] (w : List β) :
    (List.range w.length).map (fun k => w.getD k default) = w := by
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- `Statement:` `cutWord ∘ padPlay σ` is the identity. -/
theorem cutWord_padPlay [Inhabited β] (σ : List β → β) (w : List β) :
    cutWord (padPlay σ w) = w := by
  unfold padPlay cutWord; simp only
  rw [← map_range_getD w]
  simp only [List.length_map, List.length_range]
  apply List.map_congr_left; intro i hi
  rw [map_range_getD]
  exact cylResolve_of_lt σ _ (List.mem_range.1 hi)

/-- `Statement:` `padPlay σ ∘ cutWord` is UP of `playMotion σ`. -/
theorem padPlay_cutWord [Inhabited β] (σ : List β → β) (p : (ℕ → β) × ℕ) :
    padPlay σ (cutWord p) = (cylResolve σ p.1 p.2, p.2) := by
  obtain ⟨y, n⟩ := p
  unfold padPlay; simp only [cutWord, List.length_map, List.length_range]
  congr 1
  apply (cylResolve_eq_iff σ _ y n).2
  refine mem_cylinder_iff.2 fun i hi => ?_
  simp [List.getD_eq_getElem?_getD, hi]

/-- `Statement:` `padPlay σ` is a strict map of motions from `hist β` to `playMotion σ`. -/
def padPlayHom [Inhabited β] (σ : List β → β) : Motion.Hom (hist β) (playMotion σ) where
  toFun := padPlay σ
  map_step := by
    rintro w _ ⟨b, rfl⟩
    refine ⟨show (w ++ [b]).length = w.length + 1 by
      rw [List.length_append, List.length_singleton], mem_cylinder_iff.2 fun i hi => ?_⟩
    simp only [padPlay] at hi ⊢
    rw [cylResolve_of_lt σ _ hi, cylResolve_of_lt σ _ (by rw [List.length_append]; omega)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  map_up w := by
    simp only [playMotion, hist, Motion.ofTotal, Part.map_some, id, padPlay, cylResolve_idem]

/-- `Statement:` for `σ` constantly `false`, `padPlayHom σ` does not have the back clause. -/
theorem padPlay_not_stepBack :
    ¬ Motion.StepBack (hist Bool) (playMotion (fun _ => false))
      (padPlayHom (fun _ => false)).toFun := by
  intro h
  obtain ⟨w', ⟨b, rfl⟩, he⟩ := h [] ((fun _ => true), 1)
    ⟨rfl, mem_cylinder_iff.2 fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have := congrArg (fun p => p.1 1) he
  cases b <;> exact absurd this (by decide)

/-- `Statement:` for every `σ`, `padPlayHom σ` has the back clause iff `β` is a subsingleton; both
directions. -/
theorem padPlay_stepBack_iff [Inhabited β] (σ : List β → β) :
    Motion.StepBack (hist β) (playMotion σ) (padPlayHom σ).toFun ↔ Subsingleton β := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have hstep : ∀ y : ℕ → β, (playMotion σ).step ((padPlayHom σ).toFun []) (y, 1) := fun _ =>
      ⟨rfl, mem_cylinder_iff.2 fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    have pre : ∀ y : ℕ → β, y 0 = default → padPlay σ [default] = (y, 1) := fun y hy0 => by
      obtain ⟨w', ⟨c, rfl⟩, he⟩ := h [] (y, 1) (hstep y)
      have hw := congrArg cutWord he
      rw [show (padPlayHom σ).toFun ([] ++ [c]) = padPlay σ ([] ++ [c]) from rfl,
        cutWord_padPlay] at hw
      have hc : c = default := by
        simpa [cutWord, hy0] using hw
      subst hc; exact he
    have h1 := pre (Function.update (fun _ => default) 1 a) (by simp)
    have h2 := pre (Function.update (fun _ => default) 1 b) (by simp)
    have := congrArg (fun p => p.1 1) (h1.symm.trans h2)
    simpa using this
  · intro _ w c hc
    refine ⟨w ++ [default], ⟨default, rfl⟩, Prod.ext (funext fun _ => Subsingleton.elim _ _) ?_⟩
    obtain ⟨h2, -⟩ := hc
    show (w ++ [default]).length = c.2
    rw [h2]; simp [padPlayHom, padPlay]
-- Reading: `padPlay` reads a commit as the branch played onward by a policy; a step of the play may
--   leave the policy, and a word cannot record that.

-- Statement: CONTROL `Unit`: every policy gives the same play (`cylResolve_forced_unit`).
example (σ σ' : List Unit → Unit) (y : ℕ → Unit) (n : ℕ) : cylResolve σ y n = cylResolve σ' y n :=
  cylResolve_forced_unit σ σ' y n

end ZeroParadox.HistoryTree

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.HistoryTree
#print axioms playMotion
#print axioms playMotion_up
#print axioms cutWord
#print axioms cutWord_eq_of_mem_cylinder
#print axioms cutWordHom
#print axioms cutWord_stepBack
#print axioms cutWord_not_injective
#print axioms cutWord_injective_iff
#print axioms padPlay
#print axioms map_range_getD
#print axioms cutWord_padPlay
#print axioms padPlay_cutWord
#print axioms padPlayHom
#print axioms padPlay_not_stepBack
#print axioms padPlay_stepBack_iff
end PurityCheck
