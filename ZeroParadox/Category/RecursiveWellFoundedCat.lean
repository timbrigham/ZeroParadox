-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): Taylor's theorem (Adámek–Milius–Moss Thm 8.6) that a recursive coalgebra is well-founded, in any category with pullbacks and a subobject classifier, for an endofunctor preserving inverse images. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Category.NextTimeCategorical
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Limits.EpiMono
import Mathlib.Tactic

/-!
# Recursive implies well-founded, categorically (Taylor; Adámek–Milius–Moss Thm 8.6)

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`isWellFoundedCoalgCat_of_isRecursiveCoalgCat` is AMM arXiv:1910.09401v2 Thm 8.6 (after Taylor) with
AMM's proof; `typesClassifier` supplies `Type u`'s classifier. AMM Ex 8.8: `ZeroParadox/Category/RecursiveWellFoundedControl.lean`. Sources,
hypotheses against AMM's, library search and controls: `ZeroParadox/Category/RecursiveWellFoundedCat.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

universe v u

/-! ### § I. Preservation of inverse images -/

section General
variable {C : Type u} [Category.{v} C]

/-- `Statement:` `F` preserves inverse images (AMM § 8): it sends every pullback square whose
bottom edge `g` is a monomorphism to a pullback square. -/
def PreservesInverseImages (F : C ⥤ C) : Prop :=
  ∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono g],
    IsPullback fst snd f g → IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g)

/-- `Statement:` a functor preserving inverse images preserves monomorphisms (a mono's kernel pair
is the identity square, `mono_iff_isPullback`). -/
theorem PreservesInverseImages.preservesMonomorphisms {F : C ⥤ C}
    (hF : PreservesInverseImages F) : F.PreservesMonomorphisms where
  preserves {X Y} m _ := by
    have h := hF ((mono_iff_isPullback m).1 inferInstance)
    rw [F.map_id] at h
    exact (mono_iff_isPullback _).2 h

/-! ### § II. Next time through the classifier, and the theorem -/

variable (F : C ⥤ C) [F.PreservesMonomorphisms]

/-- `Statement:` `subobjectPost` sends a subobject `s` to `Subobject.mk (F.map s.arrow)`. -/
theorem subobjectPost_eq_mk_arrow {X : C} (s : Subobject X) :
    (subobjectPost F X).obj s = Subobject.mk (F.map s.arrow) := by
  conv_lhs => rw [← Subobject.mk_arrow s]
  rfl

variable [HasPullbacks C]

/-- `Statement:` the top subobject `⊤` of `Subobject X` is a fixed point of next time. -/
theorem nextTimeCat_top {X : C} (α : X ⟶ F.obj X) : (nextTimeCat F α).obj ⊤ = ⊤ := by
  show (Subobject.pullback α).obj ((subobjectPost F X).obj ⊤) = ⊤
  rw [subobjectPost_eq_mk_arrow, Subobject.mk_eq_top_of_isIso, Subobject.pullback_top]

/-- `Statement:` the `F`-algebra on the classifier object `c.Ω` with structure map the
characteristic map of `F.map c.truth` (AMM p. 34, "`F Ω → Ω`"). -/
noncomputable def classifierAlgebra (c : Subobject.Classifier C) : Algebra F :=
  ⟨c.Ω, c.χ (F.map c.truth)⟩

/-- `Statement:` if `F` preserves inverse images, the characteristic map of next time of `s` is
`α ≫ F.map (χ s) ≫ (classifierAlgebra F c).str` (AMM p. 34, the pasted rectangle). -/
theorem χ_nextTimeCat_arrow (hF : PreservesInverseImages F) (c : Subobject.Classifier C)
    {X : C} (α : X ⟶ F.obj X) (s : Subobject X) :
    c.χ ((nextTimeCat F α).obj s).arrow
      = α ≫ F.map (c.χ s.arrow) ≫ (classifierAlgebra F c).str := by
  have key : (Subobject.pullback (α ≫ F.map (c.χ s.arrow) ≫ c.χ (F.map c.truth))).obj
      c.truth_as_subobject = (nextTimeCat F α).obj s := by
    rw [Subobject.pullback_comp, Subobject.pullback_comp, c.pullback_χ_obj_mk_truth,
      Subobject.pullback_obj_mk (hF (c.isPullback s.arrow)).flip, ← subobjectPost_eq_mk_arrow]
    rfl
  rw [← key, c.χ_pullback_obj_mk_truth_arrow]
  rfl

/-- `Statement:` **AMM Thm 8.6 (Taylor).** In a category with pullbacks and a subobject classifier
`c`, if `F` preserves inverse images, every recursive `F`-coalgebra `(X, α)` is well-founded.
The direction is recursive ⇒ well-founded only. -/
theorem isWellFoundedCoalgCat_of_isRecursiveCoalgCat (hF : PreservesInverseImages F)
    (c : Subobject.Classifier C) {X : C} (α : X ⟶ F.obj X)
    (hrec : IsRecursiveCoalgCat (⟨X, α⟩ : Coalgebra F)) : IsWellFoundedCoalgCat F α := by
  intro s hs
  obtain ⟨h, -, hu⟩ := hrec (classifierAlgebra F c)
  have e1 : c.χ s.arrow = h := hu _ (by
    have := χ_nextTimeCat_arrow F hF c α s
    rw [hs] at this
    exact this)
  have e2 : c.χ (⊤ : Subobject X).arrow = h := hu _ (by
    have := χ_nextTimeCat_arrow F hF c α ⊤
    rw [nextTimeCat_top] at this
    exact this)
  have hs' : s = (Subobject.pullback (c.χ s.arrow)).obj c.truth_as_subobject := by
    rw [c.pullback_χ_obj_mk_truth, Subobject.mk_arrow]
  have ht' : (⊤ : Subobject X)
      = (Subobject.pullback (c.χ (⊤ : Subobject X).arrow)).obj c.truth_as_subobject := by
    rw [c.pullback_χ_obj_mk_truth, Subobject.mk_arrow]
  rw [hs', ht', e1, e2]

/-- `Statement:` the same, with the classifier supplied by `[HasSubobjectClassifier C]`. -/
theorem isWellFoundedCoalgCat_of_isRecursiveCoalgCat_of_hasClassifier [HasSubobjectClassifier C]
    (hF : PreservesInverseImages F) {X : C} (α : X ⟶ F.obj X)
    (hrec : IsRecursiveCoalgCat (⟨X, α⟩ : Coalgebra F)) : IsWellFoundedCoalgCat F α :=
  isWellFoundedCoalgCat_of_isRecursiveCoalgCat F hF
    HasSubobjectClassifier.exists_classifier.some α hrec

end General

/-! ### § III. `Type u` -/

section Types

/-- `Statement:` a subobject classifier for `Type u`: `Ω = ULift Prop`, truth `_ ↦ ⟨True⟩`, and
`χ m x = ⟨∃ u, m u = x⟩`. -/
noncomputable def typesClassifier : Subobject.Classifier (Type u) :=
  Subobject.Classifier.mkOfTerminalΩ₀ PUnit.{u+1} Types.isTerminalPUnit (ULift.{u} Prop)
    (TypeCat.ofHom fun _ => ⟨True⟩)
    (fun {_ X} m _ => TypeCat.ofHom fun x : X => ⟨∃ u, m u = x⟩)
    (fun {U X} m _ => by
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext u; show (∃ v, m v = m u) ↔ True; exact ⟨fun _ => trivial, fun _ => ⟨u, rfl⟩⟩
      · rintro a b ⟨hab, -⟩; exact (mono_iff_injective m).1 inferInstance hab
      · intro x _ hx
        have : ∃ u, m u = x := by
          have := congrArg ULift.down hx
          change (∃ u, m u = x) = True at this
          exact this ▸ trivial
        obtain ⟨u, hu⟩ := this
        exact ⟨u, hu, rfl⟩)
    (fun {U X} m _ χ' hχ' => by
      ext x
      change (ConcreteCategory.hom χ' x).down ↔ ∃ u, m u = x
      constructor
      · intro hx
        obtain ⟨u, hu, -⟩ := Types.exists_of_isPullback hχ' x PUnit.unit
          (ULift.ext (propext ⟨fun _ => trivial, fun _ => hx⟩))
        exact ⟨u, hu⟩
      · rintro ⟨u, rfl⟩
        have := congrArg ULift.down (ConcreteCategory.congr_hom hχ'.w u)
        change (ConcreteCategory.hom χ' (m u)).down = True at this
        exact this ▸ trivial)

/-- `Statement:` `Type u` has a subobject classifier. Stated as a theorem, not an instance. -/
theorem hasSubobjectClassifier_types : HasSubobjectClassifier (Type u) := ⟨⟨typesClassifier⟩⟩

/-- `Statement:` AMM Cor 8.7's recursive ⇒ well-founded half, for `Type u`: if
`F : Type u ⥤ Type u` preserves inverse images, every recursive `F`-coalgebra is well-founded. -/
theorem isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types (F : Type u ⥤ Type u)
    [F.PreservesMonomorphisms] (hF : PreservesInverseImages F) {X : Type u} (α : X ⟶ F.obj X)
    (hrec : IsRecursiveCoalgCat (⟨X, α⟩ : Coalgebra F)) : IsWellFoundedCoalgCat F α :=
  isWellFoundedCoalgCat_of_isRecursiveCoalgCat F hF typesClassifier α hrec

/-- `Statement:` the functor of a polynomial functor preserves inverse images (AMM Ex 2.3(1) p. 5).
The mono hypothesis on `g` is not used. -/
theorem preservesInverseImages_pfunctor (P : PFunctor.{u, u}) :
    PreservesInverseImages (ofTypeFunctor P.Obj) := by
  intro W X Y Z t l r b _ h
  rw [Types.isPullback_iff] at h ⊢
  obtain ⟨hw, hinj, hex⟩ := h
  refine ⟨by rw [← Functor.map_comp, hw, Functor.map_comp], ?_, ?_⟩
  · rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ ⟨h₁, h₂⟩
    change (⟨a₁, _⟩ : P.Obj X) = ⟨a₂, _⟩ at h₁
    change (⟨a₁, _⟩ : P.Obj Y) = ⟨a₂, _⟩ at h₂
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h₁
    obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 h₂
    have e₁ := eq_of_heq h₁
    have e₂ := eq_of_heq h₂
    congr 1
    funext i
    exact hinj _ _ ⟨congrFun e₁ i, congrFun e₂ i⟩
  · rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ he
    change (⟨a₁, _⟩ : P.Obj Z) = ⟨a₂, _⟩ at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    have e := eq_of_heq he
    have hc : ∀ i, ∃ w, t w = g₁ i ∧ l w = g₂ i := fun i => hex _ _ (congrFun e i)
    refine ⟨⟨a₁, fun i => (hc i).choose⟩, ?_, ?_⟩
    · show (⟨a₁, _⟩ : P.Obj X) = ⟨a₁, g₁⟩
      congr 1; funext i; exact (hc i).choose_spec.1
    · show (⟨a₁, _⟩ : P.Obj Y) = ⟨a₁, g₂⟩
      congr 1; funext i; exact (hc i).choose_spec.2

/-- `Statement:` the identity functor on `Type u` preserves inverse images. -/
theorem preservesInverseImages_id : PreservesInverseImages (𝟭 (Type u)) := fun h => h

/-- `Statement:` hence the identity functor on `Type u` preserves monomorphisms. -/
instance preservesMonomorphisms_id_types : (𝟭 (Type u)).PreservesMonomorphisms :=
  preservesInverseImages_id.preservesMonomorphisms

/-- `Statement:` CONTROL. For the identity functor, the self-loop `(PUnit, 𝟙)` is NOT well-founded:
every subobject is a fixed point of next time, including the empty one. -/
theorem not_isWellFoundedCoalgCat_selfLoop :
    ¬ IsWellFoundedCoalgCat (𝟭 (Type u)) (𝟙 PUnit.{u+1}) := by
  intro h
  have : Mono (TypeCat.ofHom (PEmpty.elim : PEmpty.{u+1} → PUnit.{u+1})) :=
    (mono_iff_injective _).2 fun x => x.elim
  have hfix : ∀ s : Subobject PUnit.{u+1}, (nextTimeCat (𝟭 (Type u)) (𝟙 PUnit)).obj s = s := by
    intro s
    show (Subobject.pullback (𝟙 PUnit.{u+1})).obj
      ((subobjectPost (𝟭 (Type u)) PUnit.{u+1}).obj s) = s
    rw [Subobject.pullback_id, subobjectPost_eq_mk_arrow]
    exact Subobject.mk_arrow s
  have htop := h _ (hfix (Subobject.mk (TypeCat.ofHom (PEmpty.elim : PEmpty.{u+1} → PUnit.{u+1}))))
  have := (toSet_eq_univ_iff _).2 htop
  rw [toSet_mk] at this
  have hm : PUnit.unit ∈ Set.range (ConcreteCategory.hom
      (TypeCat.ofHom (PEmpty.elim : PEmpty.{u+1} → PUnit.{u+1}))) := this ▸ Set.mem_univ _
  obtain ⟨x, -⟩ := hm
  exact x.elim

-- `Statement:` CONTROL, second route: the theorem's contrapositive re-derives that the self-loop is
-- not recursive (`NextTimeCategorical.lean` § VI proves it directly with two solutions into `Bool`).
example : ¬ IsRecursiveCoalgCat (⟨PUnit.{u+1}, 𝟙 _⟩ : Coalgebra (𝟭 (Type u))) := fun h =>
  not_isWellFoundedCoalgCat_selfLoop
    (isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types _ preservesInverseImages_id _ h)

-- `Statement:` the categorical route recovers the recursive ⇒ well-founded half of
-- `isRecursiveCoalgCat_iff_isWellFoundedCoalgCat` for every polynomial functor.
example (P : PFunctor.{u, u}) {X : Type u} (α : X ⟶ (ofTypeFunctor P.Obj).obj X)
    (h : IsRecursiveCoalgCat (⟨X, α⟩ : Coalgebra (ofTypeFunctor P.Obj))) :
    IsWellFoundedCoalgCat (ofTypeFunctor P.Obj) α :=
  isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types _ (preservesInverseImages_pfunctor P) α h

end Types

end ZeroParadox

/-! ## Axiom Purity Check

`Subobject` carries `Classical.choice` in its type (`NextTimeCategorical.lean`'s purity note), so
every declaration here is choice-carrying. -/
section PurityCheck
open ZeroParadox

#print axioms ZeroParadox.PreservesInverseImages
#print axioms ZeroParadox.PreservesInverseImages.preservesMonomorphisms
#print axioms ZeroParadox.subobjectPost_eq_mk_arrow
#print axioms ZeroParadox.nextTimeCat_top
#print axioms ZeroParadox.classifierAlgebra
#print axioms ZeroParadox.χ_nextTimeCat_arrow
#print axioms ZeroParadox.isWellFoundedCoalgCat_of_isRecursiveCoalgCat
#print axioms ZeroParadox.isWellFoundedCoalgCat_of_isRecursiveCoalgCat_of_hasClassifier
#print axioms ZeroParadox.typesClassifier
#print axioms ZeroParadox.hasSubobjectClassifier_types
#print axioms ZeroParadox.isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types
#print axioms ZeroParadox.preservesInverseImages_pfunctor
#print axioms ZeroParadox.preservesInverseImages_id
#print axioms ZeroParadox.preservesMonomorphisms_id_types
#print axioms ZeroParadox.not_isWellFoundedCoalgCat_selfLoop

end PurityCheck
