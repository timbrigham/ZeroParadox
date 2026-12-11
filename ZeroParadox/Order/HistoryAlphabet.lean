-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the alphabet of the history tree; its step is single-valued iff the alphabet has at most one letter, and fails iff a two-element type embeds, so the least branching alphabet size is 2, the size of `OntologicalStates` and MP-1's least prime. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Valuation.Padic
import ZeroParadox.Order.HistoryTree
import Mathlib.Tactic

/-!
# The alphabet of the history tree: branching from two letters, and MP-1's least prime

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`HistFunctional β`: the step of `hist β` is right-unique (`Relator.RightUnique`). It holds iff `β` has
at most one letter (§ I), and fails iff a two-element type, `OntologicalStates` or any other, embeds
in `β` (§ II); the least size at which it fails is 2, MP-1's least prime (§ III). Prior art and controls: `ZeroParadox/Order/HistoryAlphabet.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.HistoryTree

open ZeroParadox

/-- `Statement:` the step of `hist β` is single-valued. -/
def HistFunctional (β : Type) : Prop :=
  ∀ w v v', (hist β).step w v → (hist β).step w v' → v = v'

-- Statement: `HistFunctional β` is `Relator.RightUnique` of the step of `hist β`.
example (β : Type) : HistFunctional β ↔ Relator.RightUnique (hist β).step :=
  ⟨fun h _ _ _ => h _ _ _, fun h _ _ _ hv hv' => h hv hv'⟩

/-! ### § I. Single-valued iff at most one letter -/

/-- `Statement:` for finite `β`, the step of `hist β` is not single-valued iff `β` has more than one
element; both directions. -/
theorem hist_branches_iff_one_lt_card (β : Type) [Fintype β] :
    ¬ HistFunctional β ↔ 1 < Fintype.card β := by
  unfold HistFunctional
  rw [hist_functional_iff, not_subsingleton_iff_nontrivial, Fintype.one_lt_card_iff_nontrivial]

/-- `Statement:` for finite `β`, the step of `hist β` is single-valued iff `β` has at most one
element; both directions. -/
theorem hist_functional_iff_card_le_one (β : Type) [Fintype β] :
    HistFunctional β ↔ Fintype.card β ≤ 1 := by
  unfold HistFunctional
  rw [hist_functional_iff, Fintype.card_le_one_iff_subsingleton]
-- Reading: the child step (append a letter) is single-valued exactly at zero or one letters: at one
--   the tree is a single path, at zero it is the root alone, the empty word, ⊥ of the prefix order
--   (the `Empty` and `Unit` controls of § IV). Run backward, the parent step (drop the last letter)
--   is single-valued for every alphabet (`hist_no_fanIn`).

/-- `Statement:` on `Fin n`, the step of `hist (Fin n)` is single-valued iff `n ≤ 1`; both
directions. -/
theorem hist_fin_functional_iff (n : ℕ) : HistFunctional (Fin n) ↔ n ≤ 1 := by
  unfold HistFunctional
  rw [hist_functional_iff]
  constructor
  · intro hs
    by_contra hn
    have := hs.elim (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
    simp [Fin.ext_iff] at this
  · intro hn
    exact ⟨fun a b => Fin.ext (by omega)⟩

/-- `Statement:` 2 is the least `n` such that some `β` with `n` elements has a step of `hist β` that
is not single-valued. -/
theorem hist_branch_threshold :
    IsLeast {n : ℕ | ∃ (β : Type) (_ : Fintype β), Fintype.card β = n ∧ ¬ HistFunctional β} 2 := by
  refine ⟨⟨Fin 2, inferInstance, Fintype.card_fin 2, fun h => ?_⟩, ?_⟩
  · exact absurd ((hist_fin_functional_iff 2).1 h) (by omega)
  · rintro n ⟨β, _, rfl, h⟩
    exact (hist_branches_iff_one_lt_card β).1 h

/-- `Statement:` the least element of the set of `hist_branch_threshold` is
`Fintype.card OntologicalStates`. -/
theorem hist_branch_threshold_eq_states :
    IsLeast {n : ℕ | ∃ (β : Type) (_ : Fintype β), Fintype.card β = n ∧ ¬ HistFunctional β}
      (Fintype.card OntologicalStates) := by
  have h : Fintype.card OntologicalStates = 2 := by decide
  rw [h]; exact hist_branch_threshold

/-! ### § II. Branching iff a two-element type embeds -/

/-- `Statement:` two distinct letters make the step of `hist β` not single-valued. -/
theorem hist_branches_of_ne (β : Type) (a b : β) (hab : a ≠ b) : ¬ HistFunctional β := by
  intro h
  exact hab (by simpa using h [] [a] [b] ⟨a, rfl⟩ ⟨b, rfl⟩)

/-- `Statement:` an embedding `OntologicalStates ↪ β` makes the step of `hist β` not single-valued. -/
theorem hist_branches_of_embed (β : Type) (e : OntologicalStates ↪ β) : ¬ HistFunctional β :=
  hist_branches_of_ne β (e .null) (e .exist) (fun h => OntologicalStates.noConfusion (e.injective h))

/-- `Statement:` the step of `hist β` is not single-valued iff `OntologicalStates` embeds in `β`;
both directions. -/
theorem hist_branches_iff_ontStates_embed (β : Type) :
    ¬ HistFunctional β ↔ Nonempty (OntologicalStates ↪ β) := by
  refine ⟨fun hβ => ?_, fun ⟨e⟩ => hist_branches_of_embed β e⟩
  unfold HistFunctional at hβ
  rw [hist_functional_iff, not_subsingleton_iff_nontrivial] at hβ
  obtain ⟨a, b, hab⟩ := exists_pair_ne β
  refine ⟨⟨fun s => match s with | .null => a | .exist => b, ?_⟩⟩
  intro x y hxy
  cases x <;> cases y <;> first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab

-- `[DecidableEq β]` decides `a = b` in the proof, which keeps it choice-free.
set_option linter.unusedDecidableInType false in
/-- `Statement:` for `β` with decidable equality, if `OntologicalStates` does not embed in `β`, then
`β` is a subsingleton. -/
theorem subsingleton_of_isEmpty_ontStates_embed (β : Type) [DecidableEq β]
    (h : IsEmpty (OntologicalStates ↪ β)) : Subsingleton β := by
  refine ⟨fun a b => if hab : a = b then hab else ?_⟩
  refine (h.false ⟨fun s => match s with | .null => a | .exist => b, ?_⟩).elim
  intro x y hxy
  cases x <;> cases y <;> first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab

/-- `Statement:` if `β` has at most one element, `OntologicalStates` does not embed in `β`. -/
theorem isEmpty_ontStates_embed_of_subsingleton (β : Type) [Subsingleton β] :
    IsEmpty (OntologicalStates ↪ β) :=
  ⟨fun f => OntologicalStates.noConfusion (f.injective (Subsingleton.elim (f .null) (f .exist)))⟩

-- Statement: without `[DecidableEq β]`, the direction of `subsingleton_of_isEmpty_ontStates_embed`
-- holds through `hist_branches_iff_ontStates_embed` and `hist_functional_iff`.
example (β : Type) (h : IsEmpty (OntologicalStates ↪ β)) : Subsingleton β :=
  (hist_functional_iff β).1 (not_not.1 fun hb => h.false ((hist_branches_iff_ontStates_embed β).1 hb).some)

/-- `Statement:` for every `γ` with two elements, the step of `hist β` is not single-valued iff `γ`
embeds in `β`; both directions. -/
theorem hist_branches_iff_embed_of_card_two (β γ : Type) [Fintype γ] (hγ : Fintype.card γ = 2) :
    ¬ HistFunctional β ↔ Nonempty (γ ↪ β) := by
  rw [hist_branches_iff_ontStates_embed]
  have hO : Fintype.card OntologicalStates = Fintype.card γ := by rw [hγ]; decide
  obtain ⟨e⟩ := Fintype.card_eq.1 hO
  exact ⟨fun ⟨f⟩ => ⟨e.symm.toEmbedding.trans f⟩, fun ⟨f⟩ => ⟨e.toEmbedding.trans f⟩⟩

/-- `Statement:` for every `γ` with an equivalence `γ ≃ Bool`, the step of `hist β` is not
single-valued iff `γ` embeds in `β`; both directions. -/
theorem hist_branches_iff_embed_of_equiv_bool (β γ : Type) (e : γ ≃ Bool) :
    ¬ HistFunctional β ↔ Nonempty (γ ↪ β) := by
  let _ : Fintype γ := Fintype.ofEquiv Bool e.symm
  exact hist_branches_iff_embed_of_card_two β γ (by rw [Fintype.card_congr e]; rfl)

/-- `Statement:` for `γ ≃ Bool`, an embedding `γ ↪ β` makes the step of `hist β` not single-valued. -/
theorem hist_branches_of_bool_embed (β γ : Type) (e : γ ≃ Bool) (f : γ ↪ β) : ¬ HistFunctional β :=
  hist_branches_of_ne β (f (e.symm false)) (f (e.symm true))
    (fun h => absurd (e.symm.injective (f.injective h)) (by decide))

/-- `Statement:` the least element of the set of `hist_branch_threshold` is `Fintype.card Bool`. -/
theorem hist_branch_threshold_bool :
    IsLeast {n : ℕ | ∃ (β : Type) (_ : Fintype β), Fintype.card β = n ∧ ¬ HistFunctional β}
      (Fintype.card Bool) :=
  ⟨⟨Bool, inferInstance, rfl, hist_branches_of_ne Bool true false (by decide)⟩,
    fun _ ⟨β, _, h, hb⟩ => h ▸ (hist_branches_iff_one_lt_card β).1 hb⟩

-- Statement: CONTROL `Unit`: `Fin 2` does not embed in it, and its step is single-valued.
example : IsEmpty (Fin 2 ↪ Unit) ∧ HistFunctional Unit :=
  ⟨⟨fun f => absurd (f.injective (Subsingleton.elim (f 0) (f 1))) (by decide)⟩,
    (hist_functional_iff_card_le_one Unit).2 (by simp)⟩

/-! ### § III. MP-1's least prime and the branching threshold -/

/-- `Statement:` if `p` is least among primes at least `Fintype.card OntologicalStates` (MP-1), then
the step of `hist (Fin p)` is not single-valued and that of `hist (Fin (p - 1))` is. -/
theorem mp1_base_is_branch_threshold (p : ℕ)
    (hmp1 : IsLeast {q : ℕ | Nat.Prime q ∧ Fintype.card OntologicalStates ≤ q} p) :
    ¬ HistFunctional (Fin p) ∧ HistFunctional (Fin (p - 1)) := by
  have hp := t0_mp1_least_prime_unique p hmp1
  subst hp
  exact ⟨fun h => absurd ((hist_fin_functional_iff 2).1 h) (by omega),
    (hist_fin_functional_iff 1).2 le_rfl⟩

/-- `Statement:` if `n` is least in the set of `hist_branch_threshold`, then `n` is least among
primes at least `Fintype.card OntologicalStates` (MP-1). -/
theorem branch_threshold_is_mp1_base (n : ℕ)
    (hn : IsLeast {m : ℕ | ∃ (β : Type) (_ : Fintype β), Fintype.card β = m ∧ ¬ HistFunctional β} n) :
    IsLeast {q : ℕ | Nat.Prime q ∧ Fintype.card OntologicalStates ≤ q} n := by
  rw [hn.unique hist_branch_threshold]; exact t0_mp1_least_prime

/-- `Statement:` the least branching size is 2: if `n` is least in the set of
`hist_branch_threshold`, then `n = 2`. Neither MP-1 nor `t0_mp1_faithful_nonredundant` enters its
hypothesis or its proof. -/
theorem branch_threshold_faithful_nonredundant (n : ℕ)
    (hn : IsLeast {m : ℕ | ∃ (β : Type) (_ : Fintype β), Fintype.card β = m ∧ ¬ HistFunctional β} n) :
    n = 2 :=
  hn.unique hist_branch_threshold
-- Reading: both thresholds equal 2 because both reduce to a two-element type; MP-1's prime
--   condition does no work for the tree. `Fin 3` branches and fails MP-1's non-redundancy, and
--   `Fin 4` branches while 4 is not prime (the controls of § IV). The embedding form holds for every
--   two-element type (`hist_branches_iff_embed_of_card_two`), so it sees `OntologicalStates` only
--   through its count.

/-! ### § IV. Controls -/

-- Statement: CONTROL `Empty` and `Unit`: the step is single-valued.
example : HistFunctional Empty ∧ HistFunctional Unit :=
  ⟨(hist_functional_iff_card_le_one Empty).2 (by simp),
    (hist_functional_iff_card_le_one Unit).2 (by simp)⟩

-- Statement: CONTROL `Bool`: the step is not single-valued.
example : ¬ HistFunctional Bool := hist_branches_of_ne Bool true false (by decide)

-- Statement: CONTROL `Fin 3`: the step is not single-valued, and 3 exceeds
-- `Fintype.card OntologicalStates`, failing the non-redundancy premise of `t0_mp1_faithful_nonredundant`.
example : ¬ HistFunctional (Fin 3) ∧ ¬ (Fintype.card (Fin 3) ≤ Fintype.card OntologicalStates) :=
  ⟨fun h => absurd ((hist_fin_functional_iff 3).1 h) (by omega), by decide⟩

-- Statement: CONTROL `Fin 4`: the step is not single-valued, and 4 is not prime.
example : ¬ HistFunctional (Fin 4) ∧ ¬ Nat.Prime 4 :=
  ⟨fun h => absurd ((hist_fin_functional_iff 4).1 h) (by omega), by decide⟩

end ZeroParadox.HistoryTree

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.HistoryTree
#print axioms HistFunctional
#print axioms hist_branches_iff_one_lt_card
#print axioms hist_functional_iff_card_le_one
#print axioms hist_fin_functional_iff
#print axioms hist_branch_threshold
#print axioms hist_branch_threshold_eq_states
#print axioms hist_branches_of_ne
#print axioms hist_branches_of_embed
#print axioms hist_branches_iff_ontStates_embed
#print axioms subsingleton_of_isEmpty_ontStates_embed
#print axioms isEmpty_ontStates_embed_of_subsingleton
#print axioms hist_branches_iff_embed_of_card_two
#print axioms hist_branches_iff_embed_of_equiv_bool
#print axioms hist_branches_of_bool_embed
#print axioms hist_branch_threshold_bool
#print axioms mp1_base_is_branch_threshold
#print axioms branch_threshold_is_mp1_base
#print axioms branch_threshold_faithful_nonredundant
end PurityCheck
