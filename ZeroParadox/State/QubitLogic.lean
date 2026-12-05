import ZeroParadox.State.QubitCHSH
import Mathlib.Tactic

/-!
# The subspace lattice of the real qubit plane is not distributive; the coordinate subspaces form a distributive sublattice that the Hadamard leaves

## Engineer's Take

"For what it's worth, I think that all of the classical logic is going to sit inside of the die..  the non-classical logic is going to be in the motion of the die object.. our newer content"

"I've got no reason to think that.. it's just a gut reaction.. specifically regarding the wave particle duality of how things are treated"

---
## Formal Overview (AI-assisted)
§ I coordinate subspaces `coordSub S`: a lattice embedding of `Finset ι`, so distributive. § II the
Birkhoff–von Neumann quantum logic of `Fin 2 → ℝ`: modular (Mathlib instance), not distributive.
§ III which motions keep the coordinate sublattice. Die side: `ZeroParadox/Die.lean` § XVII-a. Prior
art: formal-papers `PaperLib/Logic/NonClassical/OrthomodularLattice.lean`. No physical claims.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Matrix

/-! ### § I. Coordinate subspaces: a distributive sublattice -/

/-- the second standard basis vector `![0, 1]` of `Fin 2 → ℝ`. -/
def ket1R : Fin 2 → ℝ := ![0, 1]

/-- the coordinate subspace `{v | ∀ i ∉ S, v i = 0}` of `ι → ℝ`. -/
def coordSub {ι : Type*} (S : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

/-- `Statement:` `v ∈ coordSub S ↔ ∀ i, i ∉ S → v i = 0`. -/
theorem mem_coordSub {ι : Type*} (S : Finset ι) (v : ι → ℝ) :
    v ∈ coordSub S ↔ ∀ i, i ∉ S → v i = 0 := Iff.rfl

/-- `Statement:` `coordSub S ≤ coordSub T ↔ S ⊆ T`. -/
theorem coordSub_le_iff {ι : Type*} [DecidableEq ι] (S T : Finset ι) :
    coordSub S ≤ coordSub T ↔ S ⊆ T := by
  constructor
  · intro h i hi
    by_contra hT
    have := h (show Pi.single i (1 : ℝ) ∈ coordSub S from fun j hj => by
      have : j ≠ i := fun e => hj (e ▸ hi)
      simp [this]) i hT
    simp at this
  · intro h v hv i hi; exact hv i (fun hs => hi (h hs))

/-- `Statement:` `coordSub (S ∩ T) = coordSub S ⊓ coordSub T`. -/
theorem coordSub_inf {ι : Type*} (S T : Finset ι) [DecidableEq ι] :
    coordSub (S ∩ T) = coordSub S ⊓ coordSub T := by
  ext v
  simp only [Submodule.mem_inf, mem_coordSub, Finset.mem_inter, not_and_or]
  constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · exact h1 i hi
    · exact h2 i hi

/-- `Statement:` `coordSub (S ∪ T) = coordSub S ⊔ coordSub T`. -/
theorem coordSub_sup {ι : Type*} [DecidableEq ι] (S T : Finset ι) :
    coordSub (S ∪ T) = coordSub S ⊔ coordSub T := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_sup]
    refine ⟨fun i => if i ∈ S then v i else 0, fun i hi => by simp [hi],
      fun i => if i ∈ S then 0 else v i, fun i hi => ?_, ?_⟩
    · by_cases hs : i ∈ S
      · simp [hs]
      · simp only [hs, ite_false]; exact hv i (by simp [hs, hi])
    · ext i; by_cases hs : i ∈ S <;> simp [hs]
  · exact sup_le ((coordSub_le_iff _ _).2 Finset.subset_union_left)
      ((coordSub_le_iff _ _).2 Finset.subset_union_right)

/-- `Statement:` `coordSub ∅ = ⊥`. -/
theorem coordSub_bot {ι : Type*} : coordSub (∅ : Finset ι) = ⊥ := by
  ext v; simp only [mem_coordSub, Finset.notMem_empty, not_false_eq_true, forall_const,
    Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- `Statement:` `coordSub univ = ⊤`. -/
theorem coordSub_top {ι : Type*} [Fintype ι] : coordSub (Finset.univ : Finset ι) = ⊤ := by
  ext v; simp [mem_coordSub]

/-- `coordSub` as a lattice homomorphism `Finset ι → Submodule ℝ (ι → ℝ)`. -/
def coordSubHom (ι : Type*) [DecidableEq ι] : LatticeHom (Finset ι) (Submodule ℝ (ι → ℝ)) where
  toFun := coordSub
  map_sup' S T := coordSub_sup S T
  map_inf' S T := coordSub_inf S T

/-- `Statement:` `coordSubHom ι` is injective. -/
theorem coordSubHom_injective (ι : Type*) [DecidableEq ι] :
    Function.Injective (coordSubHom ι) := fun _ _ h =>
  Finset.Subset.antisymm ((coordSub_le_iff _ _).1 (le_of_eq h)) ((coordSub_le_iff _ _).1 (ge_of_eq h))

/-- `Statement:` `coordSub S ⊓ (coordSub T ⊔ coordSub U) =
    (coordSub S ⊓ coordSub T) ⊔ (coordSub S ⊓ coordSub U)`. -/
theorem coordSub_distrib {ι : Type*} [DecidableEq ι] (S T U : Finset ι) :
    coordSub S ⊓ (coordSub T ⊔ coordSub U) =
      (coordSub S ⊓ coordSub T) ⊔ (coordSub S ⊓ coordSub U) := by
  rw [← coordSub_sup, ← coordSub_inf, ← coordSub_inf, ← coordSub_inf, ← coordSub_sup,
    Finset.inter_union_distrib_left]

/-- `Statement:` `ℝ ∙ ket0R = coordSub {0}`. -/
theorem span_ket0R_eq : (ℝ ∙ ket0R) = coordSub ({0} : Finset (Fin 2)) := by
  ext v
  rw [Submodule.mem_span_singleton, mem_coordSub]
  constructor
  · rintro ⟨r, rfl⟩ i hi
    fin_cases i
    · simp at hi
    · simp [ket0R]
  · intro h
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i
    · simp [ket0R]
    · simp [ket0R, h 1 (by simp)]

/-- `Statement:` `ℝ ∙ ket1R = coordSub {1}`. -/
theorem span_ket1R_eq : (ℝ ∙ ket1R) = coordSub ({1} : Finset (Fin 2)) := by
  ext v
  rw [Submodule.mem_span_singleton, mem_coordSub]
  constructor
  · rintro ⟨r, rfl⟩ i hi
    fin_cases i
    · simp [ket1R]
    · simp at hi
  · intro h
    refine ⟨v 1, ?_⟩
    ext i; fin_cases i
    · simp [ket1R, h 0 (by simp)]
    · simp [ket1R]

/-! ### § II. The subspace lattice: modular, not distributive -/

/-- `Statement:` `(ℝ ∙ ketPlusR) ⊓ (ℝ ∙ ket0R) = ⊥`. -/
theorem plus_inf_ket0 : (ℝ ∙ ketPlusR) ⊓ (ℝ ∙ ket0R) = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hv
  obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hv
  have h1 := congrFun hs 1
  simp [ket0R, ketPlusR] at h1
  rw [Submodule.mem_bot, ← h1]; simp

/-- `Statement:` `(ℝ ∙ ketPlusR) ⊓ (ℝ ∙ ket1R) = ⊥`. -/
theorem plus_inf_ket1 : (ℝ ∙ ketPlusR) ⊓ (ℝ ∙ ket1R) = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hv
  obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hv
  have h0 := congrFun hs 0
  simp [ket1R, ketPlusR] at h0
  rw [Submodule.mem_bot, ← h0]; simp

/-- `Statement:` `(ℝ ∙ ket0R) ⊔ (ℝ ∙ ket1R) = ⊤`. -/
theorem ket0_sup_ket1 : (ℝ ∙ ket0R) ⊔ (ℝ ∙ ket1R) = ⊤ := by
  rw [span_ket0R_eq, span_ket1R_eq, ← coordSub_sup]
  have : ({0} ∪ {1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [this, coordSub_top]

/-- `Statement:` `ℝ ∙ ketPlusR ≠ ⊥`. -/
theorem plus_ne_bot : (ℝ ∙ ketPlusR) ≠ ⊥ := by
  rw [Ne, Submodule.span_singleton_eq_bot]
  intro h; have := congrFun h 0; simp [ketPlusR] at this

/-- `Statement:` the distributive law fails at `ℝ ∙ ketPlusR, ℝ ∙ ket0R, ℝ ∙ ket1R`. -/
theorem subspace_not_distrib :
    (ℝ ∙ ketPlusR) ⊓ ((ℝ ∙ ket0R) ⊔ (ℝ ∙ ket1R)) ≠
      ((ℝ ∙ ketPlusR) ⊓ (ℝ ∙ ket0R)) ⊔ ((ℝ ∙ ketPlusR) ⊓ (ℝ ∙ ket1R)) := by
  rw [ket0_sup_ket1, inf_top_eq, plus_inf_ket0, plus_inf_ket1, sup_bot_eq]
  exact plus_ne_bot

/-- `Statement:` not every triple of subspaces of `Fin 2 → ℝ` satisfies the distributive law.
    `Reading:` the failing triple uses three lines and no motion. -/
theorem subspace_not_distribLattice :
    ¬ ∀ a b c : Submodule ℝ (Fin 2 → ℝ), a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
  fun h => subspace_not_distrib (h _ _ _)

-- Statement: the subspace lattice is modular (Mathlib's `Submodule` instance).
example : IsModularLattice (Submodule ℝ (Fin 2 → ℝ)) := inferInstance

/-- `Statement:` `ℝ ∙ ketPlusR` is no coordinate subspace. -/
theorem plus_not_coord : ∀ S : Finset (Fin 2), (ℝ ∙ ketPlusR) ≠ coordSub S := by
  intro S h
  have hp : ketPlusR ∈ coordSub S := h ▸ Submodule.mem_span_singleton_self _
  have h0 : (0 : Fin 2) ∈ S := by by_contra hc; have := hp 0 hc; simp [ketPlusR] at this
  have h1 : (1 : Fin 2) ∈ S := by by_contra hc; have := hp 1 hc; simp [ketPlusR] at this
  have hk : ket0R ∈ coordSub S := fun i hi => by fin_cases i <;> simp_all
  rw [← h, Submodule.mem_span_singleton] at hk
  obtain ⟨r, hr⟩ := hk
  have a := congrFun hr 0; have b := congrFun hr 1
  simp [ketPlusR, ket0R] at a b
  rw [b] at a; norm_num at a

/-! ### § III. Motions on and off the coordinate sublattice -/

/-- `Statement:` the image of `coordSub {0}` under `hadamard` is no coordinate subspace.
    `Reading:` the Hadamard is a motion that leaves the Boolean sublattice. -/
theorem hadamard_leaves_coord :
    ∀ S : Finset (Fin 2),
      (coordSub ({0} : Finset (Fin 2))).map (Matrix.toLin' hadamard) ≠ coordSub S := by
  intro S
  rw [← span_ket0R_eq, hadamard_exchanges_lines.1]
  exact plus_not_coord S

/-- `Statement:` the image of `coordSub {0}` under `quarterTurn` is `coordSub {1}`.
    `Reading:` CONTROL: the quarter turn is a motion that stays on the Boolean sublattice. -/
theorem quarterTurn_stays_coord :
    (coordSub ({0} : Finset (Fin 2))).map (Matrix.toLin' quarterTurn) =
      coordSub ({1} : Finset (Fin 2)) := by
  have h : quarterTurn *ᵥ ket0R = ket1R := by
    ext i; fin_cases i <;> simp [quarterTurn, ket0R, ket1R, mulVec, dotProduct, Fin.sum_univ_two]
  rw [← span_ket0R_eq, ← span_ket1R_eq, Submodule.map_span, Set.image_singleton,
    Matrix.toLin'_apply, h]

/-- `Statement:` the image of `coordSub S` under `diagonal d` is `≤ coordSub S`. -/
theorem diagonal_map_coord_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (S : Finset ι) :
    (coordSub S).map (Matrix.toLin' (Matrix.diagonal d)) ≤ coordSub S := by
  rintro _ ⟨v, hv, rfl⟩ i hi
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, hv i hi]

/-- `Statement:` relabelling the index by `σ` carries `coordSub S` onto `coordSub (S.map σ)`.
    `Reading:` CONTROL: permutations are motions that stay on the Boolean sublattice. -/
theorem perm_map_coord {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (S : Finset ι) :
    (coordSub S).map (LinearMap.funLeft ℝ ℝ σ.symm) = coordSub (S.map σ.toEmbedding) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩ i hi
    simp only [LinearMap.funLeft_apply]
    apply hv
    intro hs; apply hi
    exact Finset.mem_map.2 ⟨σ.symm i, hs, by simp⟩
  · intro w hw
    refine ⟨w ∘ σ, fun i hi => ?_, ?_⟩
    · apply hw
      intro h; obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
      simp only [Equiv.toEmbedding_apply] at hji
      exact hi (σ.injective hji ▸ hj)
    · ext i; simp [LinearMap.funLeft_apply]

/-! `Reading:` Tim's split, set against the measurements, both faces. Agreeing: the die side's
closed-set lattice is distributive at every motion (`Motion.closed_inf_sup`, `ZeroParadox/Die.lean`),
and the Hadamard carries a coordinate line off the distributive sublattice (`hadamard_leaves_coord`).
Disagreeing: the quarter turn and every permutation are motions that stay Boolean
(`quarterTurn_stays_coord`, `perm_map_coord`); the failing triple of `subspace_not_distrib` needs no
motion at all; and the die side is Boolean under symmetric moves (`Motion.isCompl_closed`), not
Boolean under the one-way motion `Motion.oneWay` (`Motion.oneWay_not_complemented`), and Boolean
under the one-way `3`-cycle example in `ZeroParadox/Die.lean` § XVII-a. -/

end ZeroParadox

section PurityCheck
open ZeroParadox
#print axioms ket1R
#print axioms coordSub
#print axioms mem_coordSub
#print axioms coordSub_le_iff
#print axioms coordSub_inf
#print axioms coordSub_sup
#print axioms coordSub_bot
#print axioms coordSub_top
#print axioms coordSubHom
#print axioms coordSubHom_injective
#print axioms coordSub_distrib
#print axioms span_ket0R_eq
#print axioms span_ket1R_eq
#print axioms plus_inf_ket0
#print axioms plus_inf_ket1
#print axioms ket0_sup_ket1
#print axioms plus_ne_bot
#print axioms subspace_not_distrib
#print axioms subspace_not_distribLattice
#print axioms plus_not_coord
#print axioms hadamard_leaves_coord
#print axioms quarterTurn_stays_coord
#print axioms diagonal_map_coord_le
#print axioms perm_map_coord
end PurityCheck
