-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): Adámek–Milius–Moss Example 8.8, a Set functor preserving monomorphisms but not inverse images, with a recursive coalgebra that is not well-founded. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Category.RecursiveWellFoundedCat
import Mathlib.Tactic

/-!
# The inverse-image hypothesis of recursive ⇒ well-founded is load-bearing (AMM Ex 8.8)

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
AMM arXiv:1910.09401v2 Ex 8.8: functor `R` of Ex 2.3(5) (`distinctPairFunctor`), coalgebra of Ex 3.6
(`distinctPairCoalg`). Sources, the corrected case split of `R f`, prior formalization:
`ZeroParadox/Category/RecursiveWellFoundedControl.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

universe u

/-! ### § I. The functor `R` (AMM Ex 2.3(5)) -/

/-- `Statement:` `R X = {(x, y) ∈ X × X : x ≠ y} + {d}`, with `d` read as `none`. -/
def DistinctPairObj (X : Type u) : Type u := Option {p : X × X // p.1 ≠ p.2}

/-- `Statement:` `R f` fixes `d`, sends `(x, y)` to `(f x, f y)` when `f x ≠ f y`, and to `d`
otherwise. -/
noncomputable def distinctPairMap {X Y : Type u} (f : X → Y) :
    DistinctPairObj X → DistinctPairObj Y
  | none => none
  | some p => @dite _ (f p.1.1 = f p.1.2) (Classical.propDecidable _) (fun _ => none)
      (fun h => some ⟨(f p.1.1, f p.1.2), h⟩)

/-- `Statement:` if `f x = f y`, then `R f (x, y) = d`. -/
theorem distinctPairMap_some_of_eq {X Y : Type u} (f : X → Y) (p : {p : X × X // p.1 ≠ p.2})
    (h : f p.1.1 = f p.1.2) : distinctPairMap f (some p) = none :=
  dite_eq_left h

/-- `Statement:` if `f x ≠ f y`, then `R f (x, y) = (f x, f y)`. -/
theorem distinctPairMap_some_of_ne {X Y : Type u} (f : X → Y) (p : {p : X × X // p.1 ≠ p.2})
    (h : f p.1.1 ≠ f p.1.2) : distinctPairMap f (some p) = some ⟨(f p.1.1, f p.1.2), h⟩ :=
  dite_eq_right h

/-- `Statement:` the functor `R : Type u ⥤ Type u` of AMM Ex 2.3(5). -/
noncomputable def distinctPairFunctor : Type u ⥤ Type u where
  obj := DistinctPairObj
  map f := TypeCat.ofHom (distinctPairMap f)
  map_id X := by
    ext x
    rcases x with _ | p
    · rfl
    · exact distinctPairMap_some_of_ne id p p.2
  map_comp f g := by
    ext x
    rcases x with _ | p
    · rfl
    · show distinctPairMap (g ∘ f) (some p) = distinctPairMap g (distinctPairMap f (some p))
      by_cases hf : f p.1.1 = f p.1.2
      · rw [distinctPairMap_some_of_eq f p hf,
          distinctPairMap_some_of_eq (g ∘ f) p (congrArg g hf)]
        rfl
      · rw [distinctPairMap_some_of_ne f p hf]
        by_cases hg : g (f p.1.1) = g (f p.1.2)
        · rw [distinctPairMap_some_of_eq (g ∘ f) p hg, distinctPairMap_some_of_eq g _ hg]
        · rw [distinctPairMap_some_of_ne (g ∘ f) p hg, distinctPairMap_some_of_ne g _ hg]
          rfl

/-- `Statement:` `R` preserves monomorphisms: an injective `f` never merges a pair. -/
instance preservesMonomorphisms_distinctPairFunctor :
    distinctPairFunctor.{u}.PreservesMonomorphisms where
  preserves {X Y} f hf := by
    have hinj : Function.Injective f := (mono_iff_injective f).1 hf
    rw [mono_iff_injective]
    have key : ∀ p : {p : X × X // p.1 ≠ p.2},
        distinctPairMap f (some p) = some ⟨(f p.1.1, f p.1.2), hinj.ne p.2⟩ :=
      fun p => distinctPairMap_some_of_ne f p (hinj.ne p.2)
    rintro (_ | p) (_ | q) h
    · rfl
    · change none = distinctPairMap f (some q) at h
      rw [key] at h
      exact absurd h (by simp)
    · change distinctPairMap f (some p) = none at h
      rw [key] at h
      exact absurd h (by simp)
    · change distinctPairMap f (some p) = distinctPairMap f (some q) at h
      rw [key, key] at h
      have h' := congrArg (fun o => Option.map (fun r => r.1) o) h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
      congr 1
      exact Subtype.ext (Prod.ext (hinj h'.1) (hinj h'.2))

/-! ### § II. The coalgebra `(C, γ)` (AMM Ex 3.6) -/

/-- `Statement:` `C = {0, 1}` (as `ULift Bool`), `γ 0 = γ 1 = (0, 1)`. -/
noncomputable def distinctPairCoalg :
    ULift.{u} Bool ⟶ distinctPairFunctor.{u}.obj (ULift.{u} Bool) :=
  TypeCat.ofHom fun _ => some ⟨(⟨false⟩, ⟨true⟩), by simp⟩

/-- `Statement:` `(C, γ)` is recursive. The proof exhibits, for an algebra `A`, the constant map at
`A.str d` as the unique solution. -/
theorem isRecursiveCoalgCat_distinctPairCoalg :
    IsRecursiveCoalgCat (⟨ULift.{u} Bool, distinctPairCoalg⟩ : Coalgebra distinctPairFunctor) := by
  intro A
  let pr : {p : ULift.{u} Bool × ULift.{u} Bool // p.1 ≠ p.2} := ⟨(⟨false⟩, ⟨true⟩), by simp⟩
  have eqn : ∀ (g : ULift.{u} Bool ⟶ A.a), g = distinctPairCoalg ≫ distinctPairFunctor.map g ≫ A.str →
      ∀ x, g x = A.str (distinctPairMap g (some pr)) :=
    fun g hg x => ConcreteCategory.congr_hom hg x
  refine ⟨TypeCat.ofHom fun _ => A.str none, ?_, ?_⟩
  · ext x
    show A.str none = A.str (distinctPairMap (fun _ => A.str none) (some pr))
    rw [distinctPairMap_some_of_eq _ pr rfl]
  · intro g hg
    have hx := eqn g hg
    have hsame : g pr.1.1 = g pr.1.2 := by
      by_contra hne
      have h0 := hx ⟨false⟩
      have h1 := hx ⟨true⟩
      rw [distinctPairMap_some_of_ne g pr hne] at h0 h1
      exact hne (h0.trans h1.symm)
    ext x
    show g x = A.str none
    rw [hx x, distinctPairMap_some_of_eq g pr hsame]

/-- `Statement:` `(C, γ)` is not well-founded. The proof's witness is the empty subobject, a fixed
point of next time. -/
theorem not_isWellFoundedCoalgCat_distinctPairCoalg :
    ¬ IsWellFoundedCoalgCat distinctPairFunctor.{u} distinctPairCoalg := by
  intro hwf
  let e : PEmpty.{u+1} ⟶ ULift.{u} Bool := TypeCat.ofHom PEmpty.elim
  have : Mono e := (mono_iff_injective _).2 fun x => x.elim
  have hfix : (nextTimeCat distinctPairFunctor.{u} distinctPairCoalg.{u}).obj (Subobject.mk e)
      = Subobject.mk e := by
    apply toSet_injective
    show toSet ((Subobject.pullback distinctPairCoalg.{u}).obj
      ((subobjectPost distinctPairFunctor.{u} _).obj (Subobject.mk e))) = _
    rw [toSet_pullback, toSet_subobjectPost, toSet_mk]
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exfalso
      rcases y with _ | q
      · change (none : Option _) = some _ at hy
        cases hy
      · have hm : (Subobject.mk e).arrow q.1.1 ∈ toSet (Subobject.mk e) := by
          rw [toSet_eq_range_arrow]
          exact ⟨_, rfl⟩
        rw [toSet_mk] at hm
        obtain ⟨z, -⟩ := hm
        exact z.elim
    · rintro ⟨z, -⟩
      exact z.elim
  have htop := (toSet_eq_univ_iff _).2 (hwf _ hfix)
  rw [toSet_mk] at htop
  have hm : (⟨false⟩ : ULift.{u} Bool) ∈ Set.range (ConcreteCategory.hom e) :=
    htop ▸ Set.mem_univ _
  obtain ⟨z, -⟩ := hm
  exact z.elim

/-! ### § III. Hence `R` does not preserve inverse images -/

/-- `Statement:` `R` does not preserve inverse images, by the contrapositive of
`isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types`. -/
theorem not_preservesInverseImages_distinctPairFunctor :
    ¬ PreservesInverseImages distinctPairFunctor.{u} := fun hF =>
  not_isWellFoundedCoalgCat_distinctPairCoalg
    (isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types _ hF _
      isRecursiveCoalgCat_distinctPairCoalg)

-- `Statement:` CONTROL, `R` does not preserve inverse images, by a second route (AMM Ex 2.3(5)'s own
-- witness). The proof's square has corners `∅`, `{0}`, `{0, 1}`, `{0, 1}`; in Mathlib's
-- `IsPullback fst snd f g` it has right edge `f = const 1` and bottom edge `g`, the mono picking `0`
-- (AMM draw `const₁` at the bottom). It is a pullback, and its image under `R` is not.
example : ¬ PreservesInverseImages distinctPairFunctor.{u} := by
  intro hF
  have : Mono (TypeCat.ofHom fun _ : PUnit.{u+1} => (⟨false⟩ : ULift.{u} Bool)) :=
    (mono_iff_injective _).2 fun _ _ _ => rfl
  have hpb : IsPullback (TypeCat.ofHom (PEmpty.elim : PEmpty.{u+1} → ULift.{u} Bool))
      (TypeCat.ofHom (PEmpty.elim : PEmpty.{u+1} → PUnit.{u+1}))
      (TypeCat.ofHom fun _ : ULift.{u} Bool => (⟨true⟩ : ULift.{u} Bool))
      (TypeCat.ofHom fun _ : PUnit.{u+1} => (⟨false⟩ : ULift.{u} Bool)) := by
    rw [Types.isPullback_iff]
    refine ⟨by ext x; exact x.elim, fun a => a.elim, fun x y h => ?_⟩
    exact Bool.noConfusion (congrArg ULift.down h)
  have himg := hF hpb
  rw [Types.isPullback_iff] at himg
  obtain ⟨-, -, hex⟩ := himg
  obtain ⟨w, hw, -⟩ := hex (some ⟨(⟨false⟩, ⟨true⟩), by simp⟩) none
    (distinctPairMap_some_of_eq _ _ rfl)
  rcases w with _ | q
  · cases hw
  · exact q.1.1.elim

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox

#print axioms ZeroParadox.DistinctPairObj
#print axioms ZeroParadox.distinctPairMap
#print axioms ZeroParadox.distinctPairMap_some_of_eq
#print axioms ZeroParadox.distinctPairMap_some_of_ne
#print axioms ZeroParadox.distinctPairFunctor
#print axioms ZeroParadox.preservesMonomorphisms_distinctPairFunctor
#print axioms ZeroParadox.distinctPairCoalg
#print axioms ZeroParadox.isRecursiveCoalgCat_distinctPairCoalg
#print axioms ZeroParadox.not_isWellFoundedCoalgCat_distinctPairCoalg
#print axioms ZeroParadox.not_preservesInverseImages_distinctPairFunctor

end PurityCheck
