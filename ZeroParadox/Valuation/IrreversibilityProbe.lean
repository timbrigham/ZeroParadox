import ZeroParadox.Valuation.PoleCorners
import ZeroParadox.Order.Snap
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# Probe: is irreversibility (the snap direction) a fifth independent requirement?

## Engineer's Take

I wanted to probe whether the one direction we cannot reverse is its own requirement or whether it falls out
of the rest. We know exactly which direction we cannot make the transition on, and the probe says that
direction is not free, it is forced. The pole is two elements because two is where self-reference forces the
collapse.

This was the first real probe, testing whether the snap is its own requirement or falls out of the rest.
Sometimes it helps to work through this from the ground up. Much of what is here re-derives results the
framework already has, and that is fine. The movement of the thought process itself was what I needed.

---

## Formal Overview (AI-assisted)

**The experiment.** The requirement axes so far: (1) the pole / four corners, (2) the μ/ν fixed-point fork,
(3) point-and-field via a chain, (4) branching / field. Candidate **fifth** axis: *irreversibility* — the
one-way snap direction (the collapse that forgets its origin). Independence test (the model / counter-model
method): does a structure exist that satisfies the other axes but is fully **reversible**? If yes,
irreversibility is a genuine independent axis; if the other axes force it, it is determined.

**Result: irreversibility is NOT a free fifth axis — the order forces it, and so, at the pole, does self-reference.**

* **Order face — forced in every model.** `t_snap_irreversible` (`Order/Snap.lean`) is parametric in the
  carrier `L`: in *any* `ZPSemilattice`, `x ≤ y ∧ x ≠ y` forbids a `z` with `join y z = x`. This is just
  antisymmetry — it holds in every model, so it is forced by the order axioms, not independent.
* **Topological face — symmetric, so no direction.** `Statement:` CARRIER: total disconnectedness (axis 4)
  forbids a continuous path between distinct points, either way round (`disconnectedness_forbids_path`,
  `ZeroParadox/Valuation/BranchingSnapChain.lean`).
* **Pole face — forced at cardinality 2, and only there** (`unique_fp_not_injective_iff`, nonempty
  types). `pole_selfref_forces_irreversible`: at the
  two-element pole, a self-map with a **unique fixed point** (self-reference) *cannot be injective* — it must
  be a collapse (`decide`). So self-reference forces irreversibility *on the pole*. But
  `probe3_reversible_with_unique_fp` exhibits a **counter-model at three elements**: `![0,2,1]` on `Fin 3` is
  a **bijection** (fully reversible) with a **unique fixed point** — self-reference *without* irreversibility.

**The finding the probe surfaces.** Irreversibility is not independent — it is forced by the order
(antisymmetry) and, at the pole, by self-reference. And the pole face
locates the size: **among nonempty types, two is exactly the cardinality at which self-reference forces the
one-way collapse** (`unique_fp_not_injective_iff`). So axis 1 (the two-element pole / four corners) and the snap (irreversibility) are
**linked by cardinality**: the pole's size is what makes the one-way *collapse* unavoidable **given a
self-map with a unique fixed point**.

`Statement:` non-injectivity at cardinality two, and at no other size of a nonempty type. No motion appears in it.
`Reading:` the framework reads that collapse as the snap. Conjectural: the statement mentions no
transition, so occurrence is not carried by it.

This is the third probe to return "already forced" in the *derivability* sense (after height and iterative-bottoms), further evidence the requirement set is
closing.

**Honest scope.** Probes B/C test the *self-map* notion of irreversibility (injective vs. collapse); the
framework's snap is the *order* one, forced by antisymmetry. No single theorem is claimed to unify the faces.
-/

namespace ZeroParadox

open ZeroParadox.Pole

/-! ### § I. Probe B — at the two-element pole, self-reference forces the collapse. -/

/-- Witness form (decidable): at the pole, a self-map with a unique fixed point (unfolded) has a collision. -/
theorem pole_selfref_not_inj_witness :
    ∀ f : Pole → Pole, (∃ p, f p = p ∧ ∀ q, f q = q → q = p) → ∃ a b, f a = f b ∧ a ≠ b := by decide

/-- **At the pole, a unique fixed point forces non-injectivity.** Every self-map of the two-element pole with
a *unique* fixed point (the self-reference requirement) is **not injective** — it must be a collapse
(`cornerZero` / `cornerInfty`), the one-way snap direction. Finite exhaustion. -/
theorem pole_selfref_forces_irreversible (f : Pole → Pole) (h : ∃! p, f p = p) :
    ¬ Function.Injective f := by
  obtain ⟨p, hp, huniq⟩ := h
  exact Function.not_injective_iff.mpr (pole_selfref_not_inj_witness f ⟨p, hp, huniq⟩)

/-! ### § II. Probe C — at three elements, self-reference does NOT force irreversibility. -/

/-- A counter-model at three elements: fix `0`, swap `1 ↔ 2`. -/
def probe3 : Fin 3 → Fin 3 := ![0, 2, 1]

theorem probe3_unique_fp_witness : probe3 0 = 0 ∧ ∀ x, probe3 x = x → x = 0 := by decide
theorem probe3_inj_witness : ∀ a b, probe3 a = probe3 b → a = b := by decide
theorem probe3_surj_witness : ∀ y, ∃ x, probe3 x = y := by decide

theorem probe3_unique_fp : ∃! x, probe3 x = x :=
  ⟨0, probe3_unique_fp_witness.1, probe3_unique_fp_witness.2⟩

/-- **The counter-model.** `probe3` has a **unique fixed point** (self-reference) *and* is a **bijection**
(fully reversible). So at three elements, self-reference does **not** force irreversibility. Every size:
`unique_fp_not_injective_iff`. -/
theorem probe3_reversible_with_unique_fp :
    (∃! x, probe3 x = x) ∧ Function.Bijective probe3 :=
  ⟨probe3_unique_fp, (fun a b h => probe3_inj_witness a b h), probe3_surj_witness⟩

/-! ### § III. The threshold — irreversibility is forced by self-reference at the pole, not beyond. -/

/-- **Irreversibility is forced at the pole (card 2), not at card 3.** At the two-element pole every self-map
with a unique fixed point is non-injective, while at three elements a reversible witness with a unique fixed
point exists. Every size: `unique_fp_not_injective_iff`.

    `Statement:` non-injectivity, given a unique fixed point on a two-element carrier.
    `Reading:` the framework reads this as the snap's irreversibility. Conjectural — the statement
    carries no transition. -/
theorem irreversibility_forced_at_pole_not_beyond :
    (∀ f : Pole → Pole, (∃! p, f p = p) → ¬ Function.Injective f) ∧
    (∃ g : Fin 3 → Fin 3, (∃! x, g x = x) ∧ Function.Bijective g) :=
  ⟨fun f h => pole_selfref_forces_irreversible f h, probe3, probe3_reversible_with_unique_fp⟩

/-- One fixed point, the other `n + 2` rotated. -/
private theorem fin_unique_fp_bijective (n : ℕ) :
    ∃ g : Fin (n + 3) → Fin (n + 3), (∃! x, g x = x) ∧ Function.Bijective g := by
  let e : Option (Fin (n + 2)) ≃ Fin (n + 3) := (finSuccEquiv (n + 2)).symm
  let p : Equiv.Perm (Option (Fin (n + 2))) := Equiv.optionCongr (finRotate (n + 2))
  refine ⟨fun x => e (p (e.symm x)), ⟨e none, by simp [p], fun y hy => ?_⟩,
    e.bijective.comp (p.bijective.comp e.symm.bijective)⟩
  have h : p (e.symm y) = e.symm y := by simpa using congrArg e.symm hy
  rcases hq : e.symm y with _ | a
  · rw [← hq]; simp
  · rw [hq] at h
    simp [p] at h

/-- `Statement:` on a nonempty type of any size, every self-map with a unique fixed point is non-injective iff
the type has exactly two points. At the other sizes the witness is a permutation: fix one point and derange the
rest, here by a rotation, or on an infinite type by swapping two copies of it (`exists_derangement_of_nontrivial`,
in google-deepmind/formal-papers, is that step for any type with at least two points; commit and file in
`ZeroParadox/Computability/SelfCopyPrice.md`). Counted, these
permutations are the rencontres numbers with one fixed point, `h(n,1) = n·h(n-1,0)` (Navarrete,
arXiv:1610.01987, § 6, p. 11); for `n ≥ 1` that is zero only at `n = 2` (Mathlib `numDerangements_one`,
`numDerangements_add_two`). -/
theorem unique_fp_not_injective_iff {α : Type*} [Nonempty α] :
    (∀ f : α → α, (∃! x, f x = x) → ¬ Function.Injective f) ↔ Nat.card α = 2 := by
  cases finite_or_infinite α
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    rw [Nat.card_congr e, Nat.card_fin]
    constructor
    · intro h
      match n, e with
      | 0, e => exact (e (Classical.arbitrary α)).elim0
      | 1, e =>
        have : Subsingleton α := e.subsingleton
        exact absurd Function.injective_id
          (h id ⟨Classical.arbitrary α, rfl, fun _ _ => Subsingleton.elim _ _⟩)
      | 2, _ => rfl
      | n + 3, e =>
        obtain ⟨g, ⟨x, hx, hu⟩, hg⟩ := fin_unique_fp_bijective n
        refine absurd (e.symm.injective.comp (hg.1.comp e.injective))
          (h _ ⟨e.symm x, by simp [hx], fun y hy => ?_⟩)
        rw [← hu (e y) (by simpa using congrArg e hy), e.symm_apply_apply]
    · rintro rfl f ⟨x, hx, hu⟩ hi
      obtain ⟨y, hy⟩ : ∃ y, y ≠ x := by
        have : Nontrivial α := e.nontrivial
        exact exists_ne x
      have hfy : f y ≠ y := fun h => hy (hu y h)
      have hfx : f y ≠ x := fun h => hy (hi (h.trans hx.symm))
      have key : ∀ a b c : Fin 2, a = b ∨ b = c ∨ a = c := by decide
      rcases key (e (f y)) (e y) (e x) with h | h | h
      · exact hfy (e.injective h)
      · exact hy (e.injective h)
      · exact hfx (e.injective h)
  · have hc : Cardinal.mk (Option (α ⊕ α)) = Cardinal.mk α := by
      have h := Cardinal.aleph0_le_mk α
      rw [Cardinal.mk_option, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self h,
        Cardinal.add_one_eq h]
    obtain ⟨e⟩ := Cardinal.eq.1 hc
    let p : Equiv.Perm (Option (α ⊕ α)) := Equiv.optionCongr (Equiv.sumComm α α)
    refine ⟨fun h => absurd (e.injective.comp (p.injective.comp e.symm.injective))
      (h _ ⟨e none, by simp [p], fun y hy => ?_⟩), fun h => by simp at h⟩
    have h : p (e.symm y) = e.symm y := by simpa using congrArg e.symm hy
    rcases hq : e.symm y with _ | a | a
    · rw [← hq]; simp
    all_goals rw [hq] at h; simp [p] at h

-- Statement: `Nonempty` is needed: on `Empty` no self-map has a fixed point, so the left side holds, and
-- `Empty` has no points.
example : (∀ f : Empty → Empty, (∃! x, f x = x) → ¬ Function.Injective f) ∧ Nat.card Empty ≠ 2 :=
  ⟨fun _ ⟨x, _⟩ => x.elim, by simp⟩

end ZeroParadox

section PurityCheck
open ZeroParadox
#print axioms pole_selfref_forces_irreversible
#print axioms probe3_reversible_with_unique_fp
#print axioms irreversibility_forced_at_pole_not_beyond
#print axioms fin_unique_fp_bijective
#print axioms unique_fp_not_injective_iff
end PurityCheck
