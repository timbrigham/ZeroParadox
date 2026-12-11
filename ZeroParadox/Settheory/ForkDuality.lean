-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the fork schema under the opposite category: a terminal F-coalgebra is an initial F.op-algebra and an initial F-algebra a terminal F.op-coalgebra, the F.op comparison is the F comparison read in Cᵒᵖ, so collapse (algebraic compactness at F) is self-dual; lattice corollary and triviality gauges. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Settheory.ForkSchema
import Mathlib.Order.Atoms
import Mathlib.Tactic

/-!
# The fork under duality: initial and terminal swap, the comparison is kept

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
Over `ZeroParadox/Settheory/ForkSchema.lean` § IV. Standard: if `C` is algebraically compact so is
`Cᵒᵖ` (Freyd, via nLab; Cpo-enriched: Peressotti). Here at one functor, choice-free: `forkComparisonCF_op`.
Sources, prior mechanizations (agda-categories, MeTTapedia), delta: `ZeroParadox/Settheory/ForkDuality.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open CategoryTheory CategoryTheory.Endofunctor Opposite

universe v u

/-! ## § I. Coalgebras of `F` as algebras of `F.op` -/

section Op

variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- `Statement:` an `F`-coalgebra `(V, s)` as the `F.op`-algebra `(op V, s.op)`. -/
def coalgebraToAlgebraOp (V : Coalgebra F) : Algebra F.op := ⟨op V.V, V.str.op⟩

/-- `Statement:` an `F`-algebra `(A, a)` as the `F.op`-coalgebra `(op A, a.op)`. -/
def algebraToCoalgebraOp (A : Algebra F) : Coalgebra F.op := ⟨op A.a, A.str.op⟩

/-- `Statement:` an `F.op`-algebra `(B, b)` as the `F`-coalgebra `(unop B, b.unop)`. -/
def algebraOpToCoalgebra (B : Algebra F.op) : Coalgebra F := ⟨B.a.unop, B.str.unop⟩

/-- `Statement:` an `F.op`-coalgebra `(B, b)` as the `F`-algebra `(unop B, b.unop)`. -/
def coalgebraOpToAlgebra (B : Coalgebra F.op) : Algebra F := ⟨B.V.unop, B.str.unop⟩

/-- `Statement:` a terminal `F`-coalgebra `T` gives an initial `F.op`-algebra on `op T.V`. -/
def isInitialOp {T : Coalgebra F} (hT : IsTerminalCoalgebra T) :
    IsInitialAlgebra (coalgebraToAlgebraOp T) where
  desc B :=
    { f := (hT.lift (algebraOpToCoalgebra B)).f.op
      h := by
        apply Quiver.Hom.unop_inj
        simp only [unop_comp]
        exact (hT.lift (algebraOpToCoalgebra B)).h }
  uniq B m := by
    let g : algebraOpToCoalgebra B ⟶ T :=
      ⟨m.f.unop, by simpa [coalgebraToAlgebraOp, algebraOpToCoalgebra] using
        (congrArg Quiver.Hom.unop m.h)⟩
    apply Algebra.Hom.ext
    show m.f = (hT.lift (algebraOpToCoalgebra B)).f.op
    rw [← hT.uniq _ g]
    rfl

/-- `Statement:` an initial `F`-algebra `I` gives a terminal `F.op`-coalgebra on `op I.a`. -/
def isTerminalOp {I : Algebra F} (hI : IsInitialAlgebra I) :
    IsTerminalCoalgebra (algebraToCoalgebraOp I) where
  lift B :=
    { f := (hI.desc (coalgebraOpToAlgebra B)).f.op
      h := by
        apply Quiver.Hom.unop_inj
        simp only [unop_comp]
        exact (hI.desc (coalgebraOpToAlgebra B)).h }
  uniq B m := by
    let g : I ⟶ coalgebraOpToAlgebra B :=
      ⟨m.f.unop, by simpa [algebraToCoalgebraOp, coalgebraOpToAlgebra] using
        (congrArg Quiver.Hom.unop m.h)⟩
    apply Coalgebra.Hom.ext
    show m.f = (hI.desc (coalgebraOpToAlgebra B)).f.op
    rw [← hI.uniq _ g]
    rfl

end Op

/-! ## § II. The comparison is kept, so collapse is self-dual -/

section Comparison

variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- `Statement:` the `F.op` comparison from the initial `F.op`-algebra `op T.V` to the terminal
`F.op`-coalgebra `op I.a` is the `F` comparison `I.a ⟶ T.V` read as a morphism of `Cᵒᵖ`.
`Reading:` INVARIANT: the opposite category and the order dual swap the fork's ends and keep its
comparison arrow. What is proved to survive them: non-collapse (`forkCollapsesCF_op_iff`,
`collapse_dual_iff`) and, for the identity's fork, the cover `⊥ ⋖ ⊤` (the `example` in § III
stating `(⊥ : βᵒᵈ) ⋖ ⊤ ↔ (⊥ : β) ⋖ ⊤`, by `toDual_covBy_toDual_iff`). Not every carrier survives:
see the `ℕᵒᵈ` control at the end of § III. -/
theorem forkComparisonCF_op {I : Algebra F} (hI : IsInitialAlgebra I) {T : Coalgebra F}
    (hT : IsTerminalCoalgebra T) :
    forkComparisonCF (isInitialOp hT) (isTerminalOp hI) = (forkComparisonCF hI hT).op := by
  set g := forkComparisonCF hI hT with hg
  set σ : F.obj T.V ⟶ T.V := (isInitialOp hT).strInv.unop with hσ
  have hTσ : T.str ≫ σ = 𝟙 T.V := by
    have := congrArg Quiver.Hom.unop (isInitialOp hT).strInv_str
    simpa [coalgebraToAlgebraOp, hσ] using this
  have hgc : hI.strInv ≫ F.map g = g ≫ T.str := (hT.lift hI.toCoalgebra).h
  have key : F.map g ≫ σ = I.str ≫ g := by
    calc F.map g ≫ σ = (I.str ≫ hI.strInv) ≫ F.map g ≫ σ := by
          rw [hI.str_strInv, Category.id_comp]
      _ = I.str ≫ (hI.strInv ≫ F.map g) ≫ σ := by simp only [Category.assoc]
      _ = I.str ≫ g ≫ T.str ≫ σ := by rw [hgc]; simp only [Category.assoc]
      _ = I.str ≫ g := by rw [hTσ, Category.comp_id]
  let m : (isInitialOp hT).toCoalgebra ⟶ algebraToCoalgebraOp I :=
    { f := g.op
      h := by
        apply Quiver.Hom.unop_inj
        exact key }
  exact (congrArg Coalgebra.Hom.f ((isTerminalOp hI).uniq _ m)).symm

/-- `Statement:` the fork of `F` collapses at `(I, T)` iff the fork of `F.op` collapses at
`(op T, op I)`. -/
theorem forkCollapsesCF_op_iff_op {I : Algebra F} (hI : IsInitialAlgebra I) {T : Coalgebra F}
    (hT : IsTerminalCoalgebra T) :
    ForkCollapsesCF (isInitialOp hT) (isTerminalOp hI) ↔ ForkCollapsesCF hI hT := by
  unfold ForkCollapsesCF
  rw [forkComparisonCF_op]
  constructor
  · rintro ⟨⟨d, h1, h2⟩⟩
    exact ⟨⟨d.unop, congrArg Quiver.Hom.unop h2, congrArg Quiver.Hom.unop h1⟩⟩
  · rintro ⟨⟨d, h1, h2⟩⟩
    exact ⟨⟨d.op, congrArg Quiver.Hom.op h2, congrArg Quiver.Hom.op h1⟩⟩

/-- `Statement:` collapse of `F` at any initial algebra and terminal coalgebra is equivalent to
collapse of `F.op` at any initial algebra and terminal coalgebra. -/
theorem forkCollapsesCF_op_iff {I : Algebra F} (hI : IsInitialAlgebra I) {T : Coalgebra F}
    (hT : IsTerminalCoalgebra T) {I' : Algebra F.op} (hI' : IsInitialAlgebra I')
    {T' : Coalgebra F.op} (hT' : IsTerminalCoalgebra T') :
    ForkCollapsesCF hI hT ↔ ForkCollapsesCF hI' hT' :=
  (forkCollapsesCF_op_iff_op hI hT).symm.trans
    (forkCollapsesCF_iff (isInitialOp hT) hI' (isTerminalOp hI) hT')

end Comparison

/-! ## § III. Complete lattices -/

section Lattice

variable {α : Type u} [CompleteLattice α]

/-- `Statement:` the fork of the order dual `OrderHom.dual f` collapses iff the fork of `f` does. -/
theorem collapse_dual_iff (f : α →o α) :
    ForkCollapsesCF (lfpIsInitialAlgebra (OrderHom.dual f))
        (gfpIsTerminalCoalgebra (OrderHom.dual f)) ↔
      ForkCollapsesCF (lfpIsInitialAlgebra f) (gfpIsTerminalCoalgebra f) := by
  rw [forkCollapsesCF_iff_lfp_eq_gfp, forkCollapsesCF_iff_lfp_eq_gfp]
  exact ⟨fun h => (congrArg OrderDual.ofDual h).symm, fun h => congrArg OrderDual.toDual h.symm⟩

-- `Statement:` the dual's comparison, read in `α`, is the inequality `lfp f ≤ gfp f` itself.
example (f : α →o α) :
    ((OrderHom.dual f).lfp ≤ (OrderHom.dual f).gfp) ↔ (f.lfp ≤ f.gfp) :=
  Iff.rfl

-- `Statement:` CONTROL: the identity on `Boolᵒᵈ` does not collapse, transported from `Bool`.
example : ¬ ForkCollapsesCF (lfpIsInitialAlgebra (OrderHom.dual (OrderHom.id : Bool →o Bool)))
    (gfpIsTerminalCoalgebra (OrderHom.dual (OrderHom.id : Bool →o Bool))) := by
  rw [collapse_dual_iff, forkCollapsesCF_iff_lfp_eq_gfp]
  intro h
  have h1 : (OrderHom.id : Bool →o Bool).lfp = false :=
    le_antisymm (OrderHom.lfp_le _ le_rfl) bot_le
  have h2 : (OrderHom.id : Bool →o Bool).gfp = true :=
    le_antisymm le_top (OrderHom.le_gfp _ le_rfl)
  exact Bool.false_ne_true (h1.symm.trans (h.trans h2))

/-- `Statement:` for `x ≤ y`, the monotone clamp `z ↦ (z ⊔ x) ⊓ y`. -/
def clamp {x y : α} (_hxy : x ≤ y) : α →o α :=
  ⟨fun z => (z ⊔ x) ⊓ y, fun _ _ h => inf_le_inf_right _ (sup_le_sup_right h _)⟩

/-- `Statement:` the least fixed point of `clamp hxy` is `x`. -/
theorem clamp_lfp {x y : α} (hxy : x ≤ y) : (clamp hxy).lfp = x := by
  apply le_antisymm
  · exact OrderHom.lfp_le _ (show (x ⊔ x) ⊓ y ≤ x by simp [hxy])
  · exact OrderHom.le_lfp _ fun z hz => le_trans (le_inf le_sup_right hxy) hz

/-- `Statement:` the greatest fixed point of `clamp hxy` is `y`. -/
theorem clamp_gfp {x y : α} (hxy : x ≤ y) : (clamp hxy).gfp = y := by
  apply le_antisymm
  · exact OrderHom.gfp_le _ fun z hz => le_trans hz inf_le_right
  · exact OrderHom.le_gfp _ (show y ≤ (y ⊔ x) ⊓ y by simp [hxy])

/-- `Statement:` the fork of `clamp hxy` collapses iff `x = y`; so every pair `x < y` is the fork of
some monotone map that does not collapse. -/
theorem clamp_collapses_iff {x y : α} (hxy : x ≤ y) :
    ForkCollapsesCF (lfpIsInitialAlgebra (clamp hxy)) (gfpIsTerminalCoalgebra (clamp hxy)) ↔
      x = y := by
  rw [forkCollapsesCF_iff_lfp_eq_gfp, clamp_lfp, clamp_gfp]

/-- `Statement:` in a bounded partial order, if `⊥ ⋖ ⊤` then no point differs from both ⊥ of `β`
and ⊤ of `β`. -/
theorem bot_covBy_top_no_middle {β : Type u} [PartialOrder β] [BoundedOrder β]
    (h : (⊥ : β) ⋖ ⊤) (x : β) : ¬ (x ≠ ⊥ ∧ x ≠ ⊤) := fun hx =>
  h.2 (lt_of_le_of_ne bot_le (Ne.symm hx.1)) (lt_of_le_of_ne le_top hx.2)

/-- `Statement:` in a bounded partial order, if `⊥ ⋖ ⊤` then every point is ⊥ of `β` or ⊤ of `β`. -/
theorem bot_covBy_top_two {β : Type u} [PartialOrder β] [BoundedOrder β] (h : (⊥ : β) ⋖ ⊤)
    (x : β) : x = ⊥ ∨ x = ⊤ :=
  (eq_or_ne x ⊥).imp_right fun h1 =>
    Classical.byContradiction fun h2 => bot_covBy_top_no_middle h x ⟨h1, h2⟩

/-- `Statement:` if `bot_covBy_top_two` holds in every bounded partial order on a `Type`, excluded
    middle holds; the reduction runs at `Prop` ordered by implication, `False ⋖ True`, with the order
    and its bounds built in the proof and passed explicitly (the instance hazard of
    `ZeroParadox/Category/ChoiceCannotBe.lean` § III). -/
theorem em_of_bot_covBy_top_two
    (h : ∀ (β : Type) [PartialOrder β] [BoundedOrder β], (⊥ : β) ⋖ ⊤ → ∀ x : β, x = ⊥ ∨ x = ⊤) :
    ∀ p : Prop, p ∨ ¬ p := by
  intro p
  let po : PartialOrder Prop :=
    { le := fun a b => a → b
      le_refl := fun _ => id
      le_trans := fun _ _ _ f g => g ∘ f
      le_antisymm := fun _ _ f g => propext ⟨f, g⟩ }
  let bo : @BoundedOrder Prop po.toLE :=
    { top := True, le_top := fun _ _ => trivial, bot := False, bot_le := fun _ h => h.elim }
  have hcov : @CovBy Prop po.toLT False True :=
    ⟨⟨fun h => h.elim, fun h => h trivial⟩, fun c h1 h2 => h1.2 fun hc => h2.2 fun _ => hc⟩
  rcases @h Prop po bo hcov p with h0 | h1
  · exact Or.inr fun hp => (cast h0 hp : False)
  · exact Or.inl (cast h1.symm trivial)

-- `Statement:` the standard name: in a bounded partial order, `⊥ ⋖ ⊤` iff `β` is a simple order
-- (`bot_covBy_iff`, `isSimpleOrder_iff_isAtom_top`).
example {β : Type u} [PartialOrder β] [BoundedOrder β] : (⊥ : β) ⋖ ⊤ ↔ IsSimpleOrder β :=
  bot_covBy_iff.trans isSimpleOrder_iff_isAtom_top.symm

-- `Statement:` the cover survives the order dual: `⊥ ⋖ ⊤` in `βᵒᵈ` iff `⊥ ⋖ ⊤` in `β`.
example {β : Type u} [PartialOrder β] [BoundedOrder β] : (⊥ : βᵒᵈ) ⋖ ⊤ ↔ (⊥ : β) ⋖ ⊤ :=
  toDual_covBy_toDual_iff

-- `Statement:` the identity's least fixed point is ⊥ of `α` and its greatest is ⊤ of `α`.
example : (OrderHom.id : α →o α).lfp = ⊥ ∧ (OrderHom.id : α →o α).gfp = ⊤ :=
  ⟨le_antisymm (OrderHom.lfp_le _ le_rfl) bot_le, le_antisymm le_top (OrderHom.le_gfp _ le_rfl)⟩

-- `Statement:` CONTROL: on `Bool` the identity's fork `false → true` is a cover.
example : (⊥ : Bool) ⋖ ⊤ := ⟨by decide, fun c h1 h2 => by cases c <;> simp_all⟩

-- `Statement:` CONTROL: on `Prop` the identity's fork `False → True` is a cover.
example : (⊥ : Prop) ⋖ ⊤ := by
  refine ⟨⟨fun _ => trivial, fun h => h trivial⟩, fun c h1 h2 => ?_⟩
  by_cases hc : c
  · exact h2.2 (fun _ => hc)
  · exact h1.2 (fun h => absurd h hc)

-- `Statement:` CONTROL: on `Fin 3` the identity's fork `0 → 2` is not a cover (`1` lies between).
example : ¬ ((⊥ : Fin 3) ⋖ ⊤) := fun h => h.2 (c := 1) (by decide) (by decide)

-- `Statement:` CONTROL: on `Unit`, ⊥ of `Unit` = ⊤ of `Unit`, and the identity's fork collapses.
example : ForkCollapsesCF (lfpIsInitialAlgebra (OrderHom.id : Unit →o Unit))
    (gfpIsTerminalCoalgebra (OrderHom.id : Unit →o Unit)) :=
  (forkCollapsesCF_iff_lfp_eq_gfp _).mpr rfl

-- `Statement:` CONTROL: on `ℕ` (not a complete lattice) the identity has no terminal coalgebra.
example (T : Coalgebra (OrderHom.id : ℕ →o ℕ).toFunctor) : IsEmpty (IsTerminalCoalgebra T) :=
  ⟨fun h => absurd (show T.V + 1 ≤ T.V from leOfHom (h.lift ⟨T.V + 1, homOfLE le_rfl⟩).f)
    (by omega)⟩

-- `Statement:` CONTROL: `ℕᵒᵈ` has no least element.
example : ¬ ∃ b : ℕᵒᵈ, ∀ x : ℕᵒᵈ, b ≤ x := fun ⟨b, hb⟩ =>
  absurd (hb (OrderDual.toDual (OrderDual.ofDual b + 1))) (by
    show ¬ (OrderDual.ofDual b + 1 ≤ OrderDual.ofDual b); omega)

end Lattice

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms coalgebraToAlgebraOp
#print axioms algebraToCoalgebraOp
#print axioms algebraOpToCoalgebra
#print axioms coalgebraOpToAlgebra
#print axioms isInitialOp
#print axioms isTerminalOp
#print axioms forkComparisonCF_op
#print axioms forkCollapsesCF_op_iff_op
#print axioms forkCollapsesCF_op_iff
#print axioms collapse_dual_iff
#print axioms clamp
#print axioms clamp_lfp
#print axioms clamp_gfp
#print axioms clamp_collapses_iff
#print axioms bot_covBy_top_no_middle
#print axioms bot_covBy_top_two
#print axioms em_of_bot_covBy_top_two
end PurityCheck
