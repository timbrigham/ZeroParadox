-- EXPERIMENTAL (branch scaffolding): the categorical form of the next-time operator, and the bridge
-- to the concrete one. Curated/load-bearing results are indexed in ZeroParadox/BottomCannotBe.lean
-- and classified in ZeroParadox/MANIFEST.md.
import ZeroParadox.Category.WellFoundedCoalgebra
import ZeroParadox.Settheory.ForkSchema
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# The next-time operator, categorically — and the bridge to the concrete one

## Engineer's Take

While working through the span question with my AI assistant, I asked whether this is one of those
meta level cases where these are the requirements we need to meet, and the commonly named version of
those requirements already exists somewhere. It did. When the category list came back, three of the
four lines sounded really damn familiar.

The question after that was whether to name the bridges or build them. Then whether bridge one was
buildable at all. And before spending anything on it, what elevating this to an instance actually buys
us, especially on the information theory side. That last one is worth keeping in view: the honest
answer at the time was that it buys a citation and not new mathematics.

We built it anyway, because knowing whether the requirements are met is worth having settled rather
than left open. I defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview
Adámek–Milius–Moss Def 4.1 and 4.3 built at full generality, plus `isWellFoundedCoalgCat_iff`, which
proves the categorical and concrete predicates equivalent for polynomial functors on `Type u`. ⚠ AMM
are not the origin of either definition. Locators, credit chain and technique: `ZeroParadox/Category/NextTimeCategorical.md`.
-/

namespace ZeroParadox

open CategoryTheory CategoryTheory.Limits

universe v u

/-! ### § I. A mono-preserving functor's action on subobjects -/

section General
variable {C : Type u} [Category.{v} C] (F : C ⥤ C) [F.PreservesMonomorphisms]

/-- **A mono-preserving functor acts on `MonoOver`.**

**Closest prior art — Mathlib has this for EQUIVALENCES.** `MonoOver.congr (e : C ≌ D) : MonoOver X ≌
MonoOver (e.functor.obj X)` (`Mathlib/CategoryTheory/Subobject/MonoOver.lean`) has functor field
literally `lift (Over.post e.functor)` — the same construction, character for character. **The delta is
the hypothesis:** an equivalence preserves monomorphisms automatically, so `congr` never needs to
assume it; this asks only `[F.PreservesMonomorphisms]` and gives a functor rather than an equivalence. -/
def monoOverPost (X : C) : MonoOver X ⥤ MonoOver (F.obj X) :=
  MonoOver.lift (Over.post F) (fun f => by
    have : Mono f.arrow := f.mono
    exact F.map_mono f.arrow)

/-- **Hence on `Subobject`.** ⚠ Not located in Mathlib as of 2026-08-05. All **three** of its
`Subobject X ⥤ Subobject Y` functors are along a *morphism*, not a functor: `Subobject.map` (along a
**mono**), `Subobject.pullback` (contravariantly along any morphism), and `Subobject.«exists»` (the
direct image, needing `HasImages`). Structural corroboration rather than a bare grep:
**`PreservesMonomorphisms` appears nowhere in `Mathlib/CategoryTheory/Subobject/`** — the subobject
development never takes that hypothesis at all. -/
def subobjectPost (X : C) : Subobject X ⥤ Subobject (F.obj X) :=
  Subobject.lower (monoOverPost F X)

/-- `Statement:` it computes on `Subobject.mk` — by `rfl`, because `Subobject.lower` is
`ThinSkeleton.map`, a plain `Quotient.map`. -/
theorem subobjectPost_mk {X A : C} (i : A ⟶ X) [Mono i] :
    (subobjectPost F X).obj (Subobject.mk i) = Subobject.mk (F.map i) := rfl

/-! ### § II. AMM Def 4.1 and 4.3, at full generality -/

/-- **AMM Def 4.1 — the next time operator, categorically.** `⃝(s) = α⁻¹(F s)`: push the subobject
through `F`, then pull back along the coalgebra structure map. Stated for **any** category with
pullbacks and **any** mono-preserving endofunctor. -/
noncomputable def nextTimeCat [HasPullbacks C] {X : C} (α : X ⟶ F.obj X) :
    Subobject X ⥤ Subobject X :=
  subobjectPost F X ⋙ Subobject.pullback α

/-- **AMM Def 4.3, categorically** — the only fixed point of next time is the whole object. AMM write
"`id_A` is the only fixed point"; `id_A` as a subobject is `⊤`. -/
def IsWellFoundedCoalgCat [HasPullbacks C] {X : C} (α : X ⟶ F.obj X) : Prop :=
  ∀ s : Subobject X, (nextTimeCat F α).obj s = s → s = ⊤

end General

/-! ### § III. The computable descent `Subobject X → Set X` -/

section Types
variable {X : Type u}

/-- Isomorphic monos have the same image, **because `Set X` is a partial order**: push the iso through
Mathlib's own `monoOverEquivalenceSet` functor and read it off by antisymmetry. This is what makes the
`Quotient.lift` below well-defined without touching the noncomputable order iso. -/
theorem range_eq_of_monoOver_iso {m n : MonoOver X} (e : m ≅ n) :
    (Types.monoOverEquivalenceSet X).functor.obj m
      = (Types.monoOverEquivalenceSet X).functor.obj n :=
  le_antisymm (leOfHom ((Types.monoOverEquivalenceSet X).functor.mapIso e).hom)
    (leOfHom ((Types.monoOverEquivalenceSet X).functor.mapIso e).inv)

/-- **The computable descent.** See the overview's technique note for why this exists rather than
`Types.subobjectEquivSet`, and for the fence on claiming the two are the same function. -/
def toSet : Subobject X → Set X :=
  Quotient.lift (fun m : MonoOver X => (Types.monoOverEquivalenceSet X).functor.obj m)
    (fun _ _ ⟨e⟩ => range_eq_of_monoOver_iso e)

/-- `Statement:` **it computes** — by `rfl`. This is the fact the noncomputable iso could not supply,
and everything downstream rests on it. -/
theorem toSet_mk {A : Type u} (i : A ⟶ X) [Mono i] :
    toSet (Subobject.mk i) = Set.range (ConcreteCategory.hom i) := rfl

theorem toSet_eq_range_arrow (s : Subobject X) :
    toSet s = Set.range (ConcreteCategory.hom s.arrow) := by
  conv_lhs => rw [← Subobject.mk_arrow s]
  exact toSet_mk s.arrow

/-- `Statement:` **pullback is preimage.** AMM's `α⁻¹(−)` computes to the set-theoretic preimage. -/
theorem toSet_pullback {Y : Type u} (α : X ⟶ Y) (t : Subobject Y) :
    toSet ((Subobject.pullback α).obj t) = (ConcreteCategory.hom α) ⁻¹' toSet t := by
  rw [Subobject.pullback_obj, toSet_mk, toSet_eq_range_arrow]
  exact Types.range_pullbackSnd t.arrow α

/-- `Statement:` **the functor acts by image.** -/
theorem toSet_subobjectPost (F : Type u ⥤ Type u) [F.PreservesMonomorphisms] (s : Subobject X) :
    toSet ((subobjectPost F X).obj s) = Set.range (ConcreteCategory.hom (F.map s.arrow)) := by
  conv_lhs => rw [← Subobject.mk_arrow s]
  rw [subobjectPost_mk, toSet_mk]

/-- `Statement:` the image of a polynomial functor's action is exactly "**every child lands in the
image**". ⚠ Injectivity of `i` is **not** needed — read the signature: there is no such hypothesis. -/
theorem mem_range_pfunctor_map {P : PFunctor.{u, u}} {A : Type u} (i : A → X) (z : P.Obj X) :
    z ∈ Set.range (P.map i) ↔ ∀ b, z.2 b ∈ Set.range i := by
  obtain ⟨a, g⟩ := z
  constructor
  · rintro ⟨⟨a', h⟩, heq⟩ b
    change (⟨a', i ∘ h⟩ : P.Obj X) = ⟨a, g⟩ at heq
    cases heq
    exact ⟨h b, rfl⟩
  · intro hg
    refine ⟨⟨a, fun b => (hg b).choose⟩, ?_⟩
    show (⟨a, i ∘ fun b => (hg b).choose⟩ : P.Obj X) = ⟨a, g⟩
    congr 1
    funext b
    exact (hg b).choose_spec

/-- The `ofTypeFunctor` coercion round-trip, isolated so the bridge's rewrite chain stays readable. -/
theorem ofTypeFunctor_pfunctor_map (P : PFunctor.{u, u}) {A : Type u} (i : A ⟶ X) :
    ⇑(ConcreteCategory.hom ((ofTypeFunctor P.Obj).map i)) = P.map ⇑(ConcreteCategory.hom i) := rfl

/-- `Statement:` `toSet` sends `⊤` to `Set.univ`, and **only** `⊤` — a mono with full image is
surjective, hence bijective, hence an isomorphism. -/
theorem toSet_eq_univ_iff (s : Subobject X) : toSet s = Set.univ ↔ s = ⊤ := by
  rw [toSet_eq_range_arrow, Set.range_eq_univ, ← Subobject.isIso_arrow_iff_eq_top,
    isIso_iff_bijective]
  exact ⟨fun h => ⟨(mono_iff_injective s.arrow).mp inferInstance, h⟩, fun h => h.2⟩

/-- `Statement:` every set arises from a subobject. -/
theorem toSet_surjective (S : Set X) : ∃ s : Subobject X, toSet s = S := by
  haveI := subtype_val_mono S
  exact ⟨Subobject.mk (TypeCat.ofHom (Subtype.val : S → X)), by
    rw [toSet_mk]; exact Subtype.range_val⟩

/-- `Statement:` image containment gives `≤` — a mono whose image sits inside another's factors
through it. -/
theorem le_of_toSet_le {s t : Subobject X} (h : toSet s ≤ toSet t) : s ≤ t := by
  rw [toSet_eq_range_arrow, toSet_eq_range_arrow] at h
  refine Subobject.le_of_comm (TypeCat.ofHom (fun a => (h ⟨a, rfl⟩).choose)) ?_
  ext a
  exact (h ⟨a, rfl⟩).choose_spec

/-- `Statement:` hence `toSet` is injective. -/
theorem toSet_injective : Function.Injective (toSet (X := X)) := fun _ _ h =>
  le_antisymm (le_of_toSet_le (le_of_eq h)) (le_of_toSet_le (le_of_eq h.symm))

/-! ### § IV. The bridge -/

/-- **`Statement:` THE OPERATORS CORRESPOND.** AMM's categorical next-time operator computes, under
`toSet`, to this corpus's concrete `nextTime`. -/
theorem toSet_nextTimeCat (P : PFunctor.{u, u}) (α : X ⟶ (ofTypeFunctor P.Obj).obj X)
    (s : Subobject X) :
    toSet ((nextTimeCat (ofTypeFunctor P.Obj) α).obj s)
      = nextTime (P := P) (ConcreteCategory.hom α) (toSet s) := by
  show toSet ((Subobject.pullback α).obj ((subobjectPost _ X).obj s)) = _
  rw [toSet_pullback, toSet_subobjectPost, ofTypeFunctor_pfunctor_map]
  ext x
  simp only [Set.mem_preimage, nextTime, Set.mem_setOf_eq, toSet_eq_range_arrow]
  exact mem_range_pfunctor_map _ _

/-- **`Statement:` BRIDGE 1.** For a polynomial functor on `Type u`, `IsWellFoundedCoalg` and the
categorical `IsWellFoundedCoalgCat` are **equivalent** — that, and only that, is what the theorem says.

`Reading:` the framework reads this as "the concrete predicate **is** AMM Def 4.3". That step is a
judgement about whether `IsWellFoundedCoalgCat` transcribes their Def 4.3 faithfully, which no Lean
statement can carry; the locator table in the overview is the evidence for it.

**What this does and does not license.** It closes the *predicate transport*, so results stated with
`IsWellFoundedCoalg` are results about AMM's notion. It does **not** formalize AMM Thm 7.6, and does
not by itself earn every instance-of claim: AMM's
ambient hypotheses are discharged separately (all four, smoothness clause (b) included), and that
discharge is what the instance-of claim would additionally require. -/
theorem isWellFoundedCoalgCat_iff (P : PFunctor.{u, u})
    (α : X ⟶ (ofTypeFunctor P.Obj).obj X) :
    IsWellFoundedCoalgCat (ofTypeFunctor P.Obj) α
      ↔ IsWellFoundedCoalg (P := P) (ConcreteCategory.hom α) := by
  constructor
  · intro hcat S hS
    obtain ⟨s, rfl⟩ := toSet_surjective S
    exact (toSet_eq_univ_iff s).mpr (hcat s (toSet_injective (by rw [toSet_nextTimeCat, hS])))
  · intro hset s hs
    rw [← toSet_eq_univ_iff]
    exact hset _ (by rw [← toSet_nextTimeCat, hs])

end Types

/-! ### § V. Recursive coalgebras, categorically (AMM Def 3.2, after Osius)

Prior art: AMM arXiv:1910.09401v2 Def 3.2 p. 11 (crediting Osius for the definition), Ex 3.3(2) p. 11;
the invertible case: AMM arXiv:2104.09837 Remark 2.10 (after Capretta, Uustalu, Vene 2006, Prop. 7),
Wißmann, Milius arXiv:2405.09504 Lemma 2.20 (Agda). AMM Cor 3.4 p. 12 (initial algebra = terminal
recursive coalgebra) is NOT formalized here; on `Type u` via `Limits.IsInitial` it is in
zariuq/MeTTapedia@7d2656ba `lean/mettapedia/Mettapedia/Coalgebra/InitialFinal/Recursive.lean`
(`coalgebraOfInitial_finalRecursive`, `algebraOfFinalRecursive_initial`). Here: any category,
initiality as `IsInitialAlgebra` (`ZeroParadox/Settheory/ForkSchema.lean` § IV). -/

section RecursiveCat
open CategoryTheory.Endofunctor
variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- `Statement:` **recursive coalgebra (AMM Def 3.2, a definition AMM credit to Osius).** Every `F`-algebra `A` admits exactly one
coalgebra-to-algebra morphism `h : V.V ⟶ A.a`, i.e. `h = V.str ≫ F.map h ≫ A.str`. -/
def IsRecursiveCoalgCat (V : Coalgebra F) : Prop :=
  ∀ A : Algebra F, ∃! h : V.V ⟶ A.a, h = V.str ≫ F.map h ≫ A.str

/-- `Statement:` if `β` is a two-sided inverse of `α`, then `h` is a coalgebra-to-algebra morphism
from `α` to `A` iff `h` is an algebra morphism from `β` to `A`. -/
theorem solution_iff_of_inverse {X : C} {α : X ⟶ F.obj X} {β : F.obj X ⟶ X}
    (hαβ : α ≫ β = 𝟙 X) (hβα : β ≫ α = 𝟙 (F.obj X)) (A : Algebra F) (h : X ⟶ A.a) :
    h = α ≫ F.map h ≫ A.str ↔ F.map h ≫ A.str = β ≫ h := by
  constructor
  · intro hh
    conv_rhs => rw [hh]
    rw [← Category.assoc, hβα, Category.id_comp]
  · intro hh
    rw [hh, ← Category.assoc, hαβ, Category.id_comp]

/-- `Statement:` if `β` is a two-sided inverse of `α`, the coalgebra `(X, α)` is recursive iff
every algebra receives exactly one algebra morphism from `(X, β)` (initiality stated as a
proposition). -/
theorem isRecursiveCoalgCat_iff_initial {X : C} {α : X ⟶ F.obj X} {β : F.obj X ⟶ X}
    (hαβ : α ≫ β = 𝟙 X) (hβα : β ≫ α = 𝟙 (F.obj X)) :
    IsRecursiveCoalgCat (⟨X, α⟩ : Coalgebra F) ↔
      ∀ B : Algebra F, ∃ m : (⟨X, β⟩ : Algebra F) ⟶ B, ∀ m', m' = m := by
  constructor
  · intro hrec B
    obtain ⟨h, hh, hu⟩ := hrec B
    refine ⟨⟨h, (solution_iff_of_inverse hαβ hβα B h).1 hh⟩, fun m' => ?_⟩
    exact Algebra.Hom.ext (hu m'.f ((solution_iff_of_inverse hαβ hβα B m'.f).2 m'.h))
  · intro hini B
    obtain ⟨m, hm⟩ := hini B
    refine ⟨m.f, (solution_iff_of_inverse hαβ hβα B m.f).2 m.h, fun h hh => ?_⟩
    exact congrArg Algebra.Hom.f (hm ⟨h, (solution_iff_of_inverse hαβ hβα B h).1 hh⟩)

/-- `Statement:` an initial algebra `I`, read as a coalgebra along `hI.strInv` (Lambek), is
recursive (AMM Ex 3.3(2)). -/
theorem IsInitialAlgebra.isRecursiveCoalgCat {I : Algebra F} (hI : IsInitialAlgebra I) :
    IsRecursiveCoalgCat hI.toCoalgebra :=
  (isRecursiveCoalgCat_iff_initial (β := I.str) hI.strInv_str hI.str_strInv).2
    fun B => ⟨hI.desc B, hI.uniq B⟩

end RecursiveCat

/-! ### § VI. The recursive bridge on `Type u` -/

section TypesRecursive
open CategoryTheory.Endofunctor
variable {X : Type u}

/-- `Statement:` for a polynomial functor on `Type u`, `IsRecursiveCoalgCat` of `(X, α)` and the
concrete `IsRecursiveCoalg` of the underlying function are equivalent. -/
theorem isRecursiveCoalgCat_iff (P : PFunctor.{u, u}) (α : X ⟶ (ofTypeFunctor P.Obj).obj X) :
    IsRecursiveCoalgCat (⟨X, α⟩ : Coalgebra (ofTypeFunctor P.Obj))
      ↔ IsRecursiveCoalg (P := P) (ConcreteCategory.hom α) := by
  constructor
  · intro hcat A e
    obtain ⟨h, hh, hu⟩ := hcat ⟨A, TypeCat.ofHom e⟩
    refine ⟨ConcreteCategory.hom h, fun x => ConcreteCategory.congr_hom hh x, ?_⟩
    intro g hg
    have := hu (TypeCat.ofHom g) (by ext x; exact hg x)
    rw [← this]; rfl
  · intro hset A
    obtain ⟨h, hh, hu⟩ := hset A.a (ConcreteCategory.hom A.str)
    refine ⟨TypeCat.ofHom h, by ext x; exact hh x, ?_⟩
    intro g hg
    have := hu (ConcreteCategory.hom g) (fun x => ConcreteCategory.congr_hom hg x)
    ext x; exact congrFun this x

/-- `Statement:` for a polynomial functor on `Type u`, the categorical recursive and well-founded
predicates agree: `IsRecursiveCoalgCat` of `(X, α)` iff `IsWellFoundedCoalgCat` of `α`. -/
theorem isRecursiveCoalgCat_iff_isWellFoundedCoalgCat (P : PFunctor.{u, u})
    (α : X ⟶ (ofTypeFunctor P.Obj).obj X) :
    IsRecursiveCoalgCat (⟨X, α⟩ : Coalgebra (ofTypeFunctor P.Obj))
      ↔ IsWellFoundedCoalgCat (ofTypeFunctor P.Obj) α :=
  (isRecursiveCoalgCat_iff P α).trans
    ((isRecursiveCoalg_iff _).trans (isWellFoundedCoalgCat_iff P α).symm)

-- `Statement:` CONTROL (identity functor, empty carrier): `(PEmpty, 𝟙)` is recursive.
example : IsRecursiveCoalgCat (⟨PEmpty.{u+1}, 𝟙 _⟩ : Coalgebra (𝟭 (Type u))) :=
  fun A => ⟨TypeCat.ofHom fun x => x.elim, by ext x; exact x.elim,
    fun _ _ => by ext x; exact x.elim⟩

-- `Statement:` CONTROL (identity functor, the self-loop): `(PUnit, 𝟙)` is NOT recursive; the algebra
-- `𝟙` on `ULift Bool` receives the two solutions `const true` and `const false`.
example : ¬ IsRecursiveCoalgCat (⟨PUnit.{u+1}, 𝟙 _⟩ : Coalgebra (𝟭 (Type u))) := by
  intro h
  obtain ⟨_, -, hu⟩ := h ⟨ULift.{u} Bool, 𝟙 _⟩
  have a := hu (TypeCat.ofHom fun _ => ⟨true⟩) (by ext; rfl)
  have b := hu (TypeCat.ofHom fun _ => ⟨false⟩) (by ext; rfl)
  have := congrArg (fun k => (ConcreteCategory.hom k PUnit.unit).down) (a.trans b.symm)
  exact Bool.noConfusion this

-- `Statement:` CONTROL (invertibility is load-bearing in `isRecursiveCoalgCat_iff_initial`): for
-- `Option`, the coalgebra `(PUnit, const none)` is recursive, while no algebra on `PUnit` is initial.
example : IsRecursiveCoalgCat
    (⟨PUnit.{1}, TypeCat.ofHom fun _ => (none : Option PUnit)⟩ : Coalgebra (ofTypeFunctor Option)) :=
  fun A => ⟨TypeCat.ofHom fun _ => ConcreteCategory.hom A.str none, by ext; rfl,
    fun g hg => by ext x; exact ConcreteCategory.congr_hom hg x⟩
example (s : Option PUnit.{1} → PUnit.{1}) :
    ¬ ∀ B : Algebra (ofTypeFunctor Option),
      ∃ m : (⟨PUnit.{1}, TypeCat.ofHom s⟩ : Algebra (ofTypeFunctor Option)) ⟶ B, ∀ m', m' = m := by
  intro h
  obtain ⟨m, -⟩ := h ⟨Bool, TypeCat.ofHom fun o => match o with | none => false | some b => !b⟩
  have h1 : false = ConcreteCategory.hom m.f PUnit.unit := by
    have := ConcreteCategory.congr_hom m.h (none : Option PUnit.{1})
    exact this
  have h2 : (!ConcreteCategory.hom m.f PUnit.unit) = ConcreteCategory.hom m.f PUnit.unit := by
    have := ConcreteCategory.congr_hom m.h (some PUnit.unit : Option PUnit.{1})
    exact this
  rw [← h1] at h2
  exact Bool.noConfusion h2

end TypesRecursive

end ZeroParadox

/-! ## Axiom Purity Check

`CategoryTheory.Subobject` and `MonoOver` carry `Classical.choice` **in the TYPE**, so every result
below mentioning them is choice-carrying no matter how it is proved, and nothing is claimed removable.
⚠ Subobject-freedom is necessary but NOT sufficient — `mem_range_pfunctor_map` selects with `.choose`
independently. Measured footprints and the control pair: `ZeroParadox/Category/NextTimeCategorical.md`. -/

section PurityCheck
open ZeroParadox

#print axioms ZeroParadox.monoOverPost
#print axioms ZeroParadox.subobjectPost
#print axioms ZeroParadox.subobjectPost_mk
#print axioms ZeroParadox.nextTimeCat
#print axioms ZeroParadox.IsWellFoundedCoalgCat
#print axioms ZeroParadox.range_eq_of_monoOver_iso
#print axioms ZeroParadox.toSet
#print axioms ZeroParadox.toSet_mk
#print axioms ZeroParadox.toSet_eq_range_arrow
#print axioms ZeroParadox.toSet_pullback
#print axioms ZeroParadox.toSet_subobjectPost
#print axioms ZeroParadox.mem_range_pfunctor_map
#print axioms ZeroParadox.ofTypeFunctor_pfunctor_map
#print axioms ZeroParadox.toSet_eq_univ_iff
#print axioms ZeroParadox.toSet_surjective
#print axioms ZeroParadox.le_of_toSet_le
#print axioms ZeroParadox.toSet_injective
#print axioms ZeroParadox.toSet_nextTimeCat
#print axioms ZeroParadox.isWellFoundedCoalgCat_iff
-- § V and § VI: no `Subobject` and no `Limits` in the statements. Measured 2026-11-28:
-- `IsRecursiveCoalgCat`, `solution_iff_of_inverse` no axioms; the next three `[propext, Quot.sound]`;
-- `isRecursiveCoalgCat_iff_isWellFoundedCoalgCat` carries `Classical.choice` through
-- `isWellFoundedCoalgCat_iff` (the `Subobject` side).
#print axioms ZeroParadox.IsRecursiveCoalgCat
#print axioms ZeroParadox.solution_iff_of_inverse
#print axioms ZeroParadox.isRecursiveCoalgCat_iff_initial
#print axioms ZeroParadox.IsInitialAlgebra.isRecursiveCoalgCat
#print axioms ZeroParadox.isRecursiveCoalgCat_iff
#print axioms ZeroParadox.isRecursiveCoalgCat_iff_isWellFoundedCoalgCat

end PurityCheck
