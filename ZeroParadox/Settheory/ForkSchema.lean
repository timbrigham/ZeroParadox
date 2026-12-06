import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
import ZeroParadox.Settheory.FixedPointFork
import ZeroParadox.Settheory.Coalgebra

/-!
# ZP-P: the fork schema, initial algebra against terminal coalgebra

`forkComparison` is the canonical map from an initial algebra to a terminal coalgebra (via Lambek's
lemma); `ForkCollapses` says it is an isomorphism, Barr's *algebraically compact* condition on a functor
(Freyd's, on a category), at chosen data. § II complete lattices, § III functors on `Type u`
(`idPFFunctor` on `Type`). § IV restates it over explicit universal properties: its general theorems
carry no `Classical.choice`, except the five bridges to `IsInitial` / `IsTerminal` (`PurityCheck`),
and its `Bool` control does (`CompleteLattice Bool`). QPF sibling: `canonicalCmp`. Sources and prior
Lean: `ZeroParadox/Settheory/ForkSchema.md`. -/

namespace ZeroParadox

set_option maxHeartbeats 400000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

universe v u

/-! ## § I. The comparison map and the collapse predicate -/

section General

variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- `Statement:` an initial algebra `I` as an `F`-coalgebra on the same carrier, with structure map
the inverse of `I.str` (`Algebra.Initial.strInv`, Lambek's lemma). -/
def initialAsCoalgebra {I : Algebra F} (hI : IsInitial I) : Coalgebra F :=
  ⟨I.a, Algebra.Initial.strInv hI⟩

/-- `Statement:` the canonical comparison from the initial algebra's carrier to the terminal
coalgebra's carrier: the underlying map of the unique coalgebra morphism
`initialAsCoalgebra hI ⟶ T`. -/
def forkComparison {I : Algebra F} (hI : IsInitial I) {T : Coalgebra F} (hT : IsTerminal T) :
    I.a ⟶ T.V :=
  (hT.from (initialAsCoalgebra hI)).f

/-- `Statement:` `forkComparison` is the carrier map of every coalgebra morphism
`initialAsCoalgebra hI ⟶ T`. -/
theorem forkComparison_unique {I : Algebra F} (hI : IsInitial I) {T : Coalgebra F}
    (hT : IsTerminal T) (m : initialAsCoalgebra hI ⟶ T) : m.f = forkComparison hI hT :=
  congrArg Coalgebra.Hom.f (hT.hom_ext m _)

/-- `Statement:` the fork collapses at `(I, T)` when `forkComparison hI hT` is an isomorphism in `C`.
This is Barr's *algebraically compact* condition on `F`, stated at chosen data. -/
def ForkCollapses {I : Algebra F} (hI : IsInitial I) {T : Coalgebra F} (hT : IsTerminal T) : Prop :=
  IsIso (forkComparison hI hT)

end General

/-! ## § II. Complete lattices: Knaster–Tarski as initial algebra and terminal coalgebra -/

section Lattice

variable {α : Type u} [CompleteLattice α] (f : α →o α)

/-- `Statement:` the least fixed point as an `f.toFunctor`-algebra (`f (lfp f) ≤ lfp f`). -/
def lfpAlgebra : Algebra f.toFunctor := ⟨f.lfp, homOfLE f.map_lfp.le⟩

/-- `Statement:` the greatest fixed point as an `f.toFunctor`-coalgebra (`gfp f ≤ f (gfp f)`). -/
def gfpCoalgebra : Coalgebra f.toFunctor := ⟨f.gfp, homOfLE f.map_gfp.ge⟩

/-- `Statement:` `lfpAlgebra f` is an initial algebra (an algebra is a pre-fixed point `f a ≤ a`,
and `lfp f` lies below each one). Same construction as MeTTapedia's `lfpIsInitial`
(`ZeroParadox/Settheory/ForkSchema.md`). -/
def lfpIsInitial : IsInitial (lfpAlgebra f) :=
  IsInitial.ofUniqueHom
    (fun B => ⟨homOfLE (f.lfp_le (leOfHom B.str)), Subsingleton.elim _ _⟩)
    (fun _ _ => Algebra.Hom.ext (Subsingleton.elim _ _))

/-- `Statement:` `gfpCoalgebra f` is a terminal coalgebra. -/
def gfpIsTerminal : IsTerminal (gfpCoalgebra f) :=
  IsTerminal.ofUniqueHom
    (fun B => ⟨homOfLE (f.le_gfp (leOfHom B.str)), Subsingleton.elim _ _⟩)
    (fun _ _ => Coalgebra.Hom.ext (Subsingleton.elim _ _))

-- `Statement:` the comparison at the lattice data is the inequality `lfp f ≤ gfp f`.
example : f.lfp ≤ f.gfp := leOfHom (forkComparison (lfpIsInitial f) (gfpIsTerminal f))

/-- `Statement:` at the lattice data, the fork collapses iff `lfp f = gfp f`. -/
theorem forkCollapses_iff_lfp_eq_gfp :
    ForkCollapses (lfpIsInitial f) (gfpIsTerminal f) ↔ f.lfp = f.gfp := by
  constructor
  · rintro ⟨⟨g, -, -⟩⟩
    exact le_antisymm f.lfp_le_gfp (leOfHom g)
  · intro h
    exact ⟨⟨homOfLE h.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- `Statement:` at the lattice data, the fork collapses iff `f` has a unique fixed point
(`forkCollapses_iff_lfp_eq_gfp` composed with `fork_collapse_iff`). -/
theorem forkCollapses_iff_existsUnique_fixed :
    ForkCollapses (lfpIsInitial f) (gfpIsTerminal f) ↔ ∃! x, f x = x :=
  (forkCollapses_iff_lfp_eq_gfp f).trans (fork_collapse_iff f)

-- `Statement:` CONTROL: a constant map has one fixed point, and its fork collapses.
example {β : Type u} [CompleteLattice β] (c : β) :
    ForkCollapses (lfpIsInitial (OrderHom.const β c)) (gfpIsTerminal (OrderHom.const β c)) :=
  (forkCollapses_iff_existsUnique_fixed _).mpr ⟨c, rfl, fun _ hy => hy.symm⟩

-- `Statement:` CONTROL: the identity on `Bool` fixes both `false` and `true`, and its fork does
-- not collapse.
example : ¬ ForkCollapses (lfpIsInitial (OrderHom.id : Bool →o Bool))
    (gfpIsTerminal (OrderHom.id : Bool →o Bool)) := by
  rw [forkCollapses_iff_existsUnique_fixed]
  rintro ⟨x, -, hu⟩
  exact Bool.false_ne_true ((hu false rfl).trans (hu true rfl).symm)

-- `Statement:` CONTROL: on the one-point lattice `PUnit` every monotone map's fork collapses,
-- so membership of `PUnit` carries no information.
example (g : PUnit.{u + 1} →o PUnit.{u + 1}) :
    ForkCollapses (lfpIsInitial g) (gfpIsTerminal g) :=
  (forkCollapses_iff_lfp_eq_gfp g).mpr (Subsingleton.elim _ _)

end Lattice

/-! ## § III. Functors on `Type u` -/

section Types

variable {F : Type u ⥤ Type u}

/-- `Statement:` if `F.obj PEmpty` is empty, `PEmpty` carries an `F`-algebra. -/
def pemptyAlgebra (F : Type u ⥤ Type u) (h : IsEmpty (F.obj PEmpty)) : Algebra F :=
  ⟨PEmpty, TypeCat.ofHom fun x => h.elim x⟩

/-- `Statement:` that algebra is initial. -/
def pemptyIsInitial (F : Type u ⥤ Type u) (h : IsEmpty (F.obj PEmpty)) :
    IsInitial (pemptyAlgebra F h) :=
  IsInitial.ofUniqueHom
    (fun B => ⟨TypeCat.ofHom fun e => e.elim, by ext x; exact h.elim x⟩)
    (fun _ _ => Algebra.Hom.ext (by ext e; exact e.elim))

/-- `Statement:` a point `x` of `F.obj PUnit` makes `PUnit` an `F`-coalgebra. -/
def punitCoalgebra (F : Type u ⥤ Type u) (x : F.obj PUnit) : Coalgebra F :=
  ⟨PUnit, TypeCat.ofHom fun _ => x⟩

/-- `Statement:` if moreover `F.obj PUnit` is a subsingleton, that coalgebra is terminal. -/
def punitIsTerminal (F : Type u ⥤ Type u) (x : F.obj PUnit) (h : Subsingleton (F.obj PUnit)) :
    IsTerminal (punitCoalgebra F x) :=
  IsTerminal.ofUniqueHom
    (fun B => ⟨TypeCat.ofHom fun _ => PUnit.unit, by ext y; exact h.elim _ _⟩)
    (fun _ _ => Coalgebra.Hom.ext (by ext y; rfl))

/-- `Statement:` on `Type u`, if the initial algebra's carrier is empty and the terminal
coalgebra's carrier is inhabited, the fork does not collapse. -/
theorem not_forkCollapses_of_isEmpty_of_nonempty {I : Algebra F} (hI : IsInitial I)
    {T : Coalgebra F} (hT : IsTerminal T) (hIe : IsEmpty I.a) (hTn : Nonempty T.V) :
    ¬ ForkCollapses hI hT := by
  rintro ⟨⟨g, -, -⟩⟩
  obtain ⟨t⟩ := hTn
  exact hIe.false (g t)

/-- `Statement:` `idPF_Coalgebra.Obj` as an endofunctor of `Type`. -/
abbrev idPFFunctor : Type ⥤ Type := ofTypeFunctor idPF_Coalgebra.Obj

/-- `Statement:` for every initial algebra and terminal coalgebra of `idPFFunctor`, the fork does
not collapse. The carriers are compared with `QPF.Fix` and `QPF.Cofix` through
`categorical_fork_strict`. -/
theorem idPF_fork_not_collapses {I : Algebra idPFFunctor} (hI : IsInitial I)
    {T : Coalgebra idPFFunctor} (hT : IsTerminal T) : ¬ ForkCollapses hI hT := by
  obtain ⟨hFix, ⟨c⟩⟩ := categorical_fork_strict
  let A : Algebra idPFFunctor := ⟨QPF.Fix idPF_Coalgebra.Obj, TypeCat.ofHom QPF.Fix.mk⟩
  let B : Coalgebra idPFFunctor := ⟨QPF.Cofix idPF_Coalgebra.Obj, TypeCat.ofHom QPF.Cofix.dest⟩
  exact not_forkCollapses_of_isEmpty_of_nonempty hI hT
    ⟨fun i => hFix.false ((hI.to A).f i)⟩ ⟨(hT.from B).f c⟩

/-- `Statement:` for every initial algebra and terminal coalgebra of the identity functor on
`Type u`, the fork does not collapse. -/
theorem id_fork_not_collapses {I : Algebra (𝟭 (Type u))} (hI : IsInitial I)
    {T : Coalgebra (𝟭 (Type u))} (hT : IsTerminal T) : ¬ ForkCollapses hI hT := by
  let A : Algebra (𝟭 (Type u)) := ⟨PEmpty, 𝟙 _⟩
  let B : Coalgebra (𝟭 (Type u)) := ⟨PUnit, 𝟙 _⟩
  exact not_forkCollapses_of_isEmpty_of_nonempty hI hT
    ⟨fun i => ((hI.to A).f i).elim⟩ ⟨(hT.from B).f PUnit.unit⟩

-- `Statement:` CONTROL (non-vacuity): `idPFFunctor` has an initial algebra on `PEmpty` and a
-- terminal coalgebra on `PUnit`, so `idPF_fork_not_collapses` is not about an empty class.
example : (h : IsEmpty (idPFFunctor.obj PEmpty.{1})) → (x : idPFFunctor.obj PUnit.{1}) →
    Subsingleton (idPFFunctor.obj PUnit.{1}) →
    Nonempty (IsInitial (pemptyAlgebra idPFFunctor h)) ∧
    Nonempty (IsTerminal (punitCoalgebra idPFFunctor x)) :=
  fun h x hs => ⟨⟨pemptyIsInitial _ h⟩, ⟨punitIsTerminal _ x hs⟩⟩

-- `Statement:` and the three hypotheses of that example hold for `idPFFunctor`.
example : IsEmpty (idPFFunctor.obj PEmpty.{1}) ∧ Nonempty (idPFFunctor.obj PUnit.{1}) ∧
    Subsingleton (idPFFunctor.obj PUnit.{1}) :=
  ⟨⟨fun x => (x.2 PUnit.unit).elim⟩, ⟨⟨PUnit.unit, fun _ => PUnit.unit⟩⟩,
    ⟨fun ⟨⟨⟩, f⟩ ⟨⟨⟩, g⟩ => by rw [show f = g from funext fun _ => rfl]⟩⟩

-- `Statement:` CONTROL (non-vacuity): the identity functor on `Type u` has the same two.
example : Nonempty (IsInitial (pemptyAlgebra (𝟭 (Type u)) (inferInstanceAs (IsEmpty PEmpty)))) ∧
    Nonempty (IsTerminal (punitCoalgebra (𝟭 (Type u)) PUnit.unit)) :=
  ⟨⟨pemptyIsInitial _ _⟩, ⟨punitIsTerminal _ _ (inferInstanceAs (Subsingleton PUnit))⟩⟩

end Types

/-! ## § IV. Choice-free variant: initiality as an explicit universal property -/

section ChoiceFree

variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

/-- `Statement:` `I` is an initial `F`-algebra, as data: a morphism to each algebra, equal to every
morphism with the same source and target. -/
structure IsInitialAlgebra (I : Algebra F) where
  /-- the morphism to `B` -/
  desc : ∀ B : Algebra F, I ⟶ B
  /-- every morphism to `B` is `desc B` -/
  uniq : ∀ (B : Algebra F) (m : I ⟶ B), m = desc B

/-- `Statement:` `T` is a terminal `F`-coalgebra, as data: a morphism from each coalgebra, equal to
every morphism with the same source and target. -/
structure IsTerminalCoalgebra (T : Coalgebra F) where
  /-- the morphism from `B` -/
  lift : ∀ B : Coalgebra F, B ⟶ T
  /-- every morphism from `B` is `lift B` -/
  uniq : ∀ (B : Coalgebra F) (m : B ⟶ T), m = lift B

-- `Statement:` NO-GO gauge: `IsInitialAlgebra` fails for the algebra on `true` of the identity on
-- `Bool`, which has no morphism to the algebra on `false`.
example : IsEmpty (IsInitialAlgebra
    (⟨true, homOfLE le_rfl⟩ : Algebra (OrderHom.id : Bool →o Bool).toFunctor)) :=
  ⟨fun h => absurd (leOfHom (h.desc ⟨false, homOfLE le_rfl⟩).f) (by decide)⟩

-- `Statement:` NO-GO gauge: `IsTerminalCoalgebra` fails for the coalgebra on `false` of the
-- identity on `Bool`.
example : IsEmpty (IsTerminalCoalgebra
    (⟨false, homOfLE le_rfl⟩ : Coalgebra (OrderHom.id : Bool →o Bool).toFunctor)) :=
  ⟨fun h => absurd (leOfHom (h.lift ⟨true, homOfLE le_rfl⟩).f) (by decide)⟩

namespace IsInitialAlgebra

variable {I : Algebra F} (hI : IsInitialAlgebra I)

/-- `Statement:` the candidate inverse of `I.str`, the carrier map of `hI.desc (F I, F I.str)`. -/
def strInv : I.a ⟶ F.obj I.a := (hI.desc ⟨F.obj I.a, F.map I.str⟩).f

/-- `Statement:` `strInv ≫ I.str = 𝟙` (half of Lambek's lemma). -/
theorem strInv_str : hI.strInv ≫ I.str = 𝟙 I.a := by
  let s : (⟨F.obj I.a, F.map I.str⟩ : Algebra F) ⟶ I := ⟨I.str, rfl⟩
  exact congrArg Algebra.Hom.f ((hI.uniq I (hI.desc _ ≫ s)).trans (hI.uniq I (𝟙 I)).symm)

/-- `Statement:` `I.str ≫ strInv = 𝟙` (the other half of Lambek's lemma). -/
theorem str_strInv : I.str ≫ hI.strInv = 𝟙 (F.obj I.a) := by
  show I.str ≫ (hI.desc ⟨F.obj I.a, F.map I.str⟩).f = _
  rw [← (hI.desc ⟨F.obj I.a, F.map I.str⟩).h, ← F.map_comp,
    show (hI.desc ⟨F.obj I.a, F.map I.str⟩).f ≫ I.str = 𝟙 I.a from hI.strInv_str, F.map_id]

/-- `Statement:` `I` as an `F`-coalgebra with structure map `strInv`. -/
def toCoalgebra : Coalgebra F := ⟨I.a, hI.strInv⟩

/-- `Statement:` between two initial algebras, `desc` is also a morphism of the coalgebras
`toCoalgebra`. -/
def coalgebraHom {I' : Algebra F} (hI' : IsInitialAlgebra I') :
    hI.toCoalgebra ⟶ hI'.toCoalgebra where
  f := (hI.desc I').f
  h := by
    show hI.strInv ≫ F.map (hI.desc I').f = (hI.desc I').f ≫ hI'.strInv
    calc hI.strInv ≫ F.map (hI.desc I').f
        = hI.strInv ≫ F.map (hI.desc I').f ≫ I'.str ≫ hI'.strInv := by
          rw [hI'.str_strInv, Category.comp_id]
      _ = hI.strInv ≫ I.str ≫ (hI.desc I').f ≫ hI'.strInv := by
          rw [← Category.assoc (F.map _), (hI.desc I').h, Category.assoc]
      _ = (hI.desc I').f ≫ hI'.strInv := by
          rw [← Category.assoc, hI.strInv_str, Category.id_comp]

/-- `Statement:` the carrier maps between two initial algebras compose to the identity. -/
theorem desc_desc {I' : Algebra F} (hI' : IsInitialAlgebra I') : (hI.desc I').f ≫ (hI'.desc I).f = 𝟙 I.a :=
  congrArg Algebra.Hom.f ((hI.uniq I (hI.desc I' ≫ hI'.desc I)).trans (hI.uniq I (𝟙 I)).symm)

/-- `Statement:` Mathlib's `IsInitial` gives the explicit form. -/
def ofIsInitial (h : IsInitial I) : IsInitialAlgebra I :=
  ⟨fun B => h.to B, fun _ m => h.hom_ext m _⟩

/-- `Statement:` the explicit form gives Mathlib's `IsInitial`. -/
def isInitial : IsInitial I := IsInitial.ofUniqueHom hI.desc hI.uniq

end IsInitialAlgebra

namespace IsTerminalCoalgebra

variable {T : Coalgebra F} (hT : IsTerminalCoalgebra T)

/-- `Statement:` the candidate inverse of `T.str`, the carrier map of `hT.lift (F T, F T.str)`. -/
def strInv : F.obj T.V ⟶ T.V := (hT.lift ⟨F.obj T.V, F.map T.str⟩).f

/-- `Statement:` `T.str ≫ strInv = 𝟙` (half of Lambek's lemma, terminal-coalgebra form). -/
theorem str_strInv : T.str ≫ hT.strInv = 𝟙 T.V := by
  let s : T ⟶ (⟨F.obj T.V, F.map T.str⟩ : Coalgebra F) := ⟨T.str, rfl⟩
  exact congrArg Coalgebra.Hom.f ((hT.uniq T (s ≫ hT.lift _)).trans (hT.uniq T (𝟙 T)).symm)

/-- `Statement:` `strInv ≫ T.str = 𝟙` (the other half, terminal-coalgebra form). -/
theorem strInv_str : hT.strInv ≫ T.str = 𝟙 (F.obj T.V) := by
  show (hT.lift ⟨F.obj T.V, F.map T.str⟩).f ≫ T.str = _
  rw [← (hT.lift ⟨F.obj T.V, F.map T.str⟩).h, ← F.map_comp,
    show T.str ≫ (hT.lift ⟨F.obj T.V, F.map T.str⟩).f = 𝟙 T.V from hT.str_strInv, F.map_id]

/-- `Statement:` the carrier maps between two terminal coalgebras compose to the identity. -/
theorem lift_lift {T' : Coalgebra F} (hT' : IsTerminalCoalgebra T') :
    (hT'.lift T).f ≫ (hT.lift T').f = 𝟙 T.V :=
  congrArg Coalgebra.Hom.f ((hT.uniq T (hT'.lift T ≫ hT.lift T')).trans (hT.uniq T (𝟙 T)).symm)

/-- `Statement:` Mathlib's `IsTerminal` gives the explicit form. -/
def ofIsTerminal (h : IsTerminal T) : IsTerminalCoalgebra T :=
  ⟨fun B => h.from B, fun _ m => h.hom_ext m _⟩

/-- `Statement:` the explicit form gives Mathlib's `IsTerminal`. -/
def isTerminal : IsTerminal T := IsTerminal.ofUniqueHom hT.lift hT.uniq

end IsTerminalCoalgebra

/-- `Statement:` the canonical comparison over the explicit forms: the carrier map of
`hT.lift hI.toCoalgebra`. -/
def forkComparisonCF {I : Algebra F} (hI : IsInitialAlgebra I) {T : Coalgebra F}
    (hT : IsTerminalCoalgebra T) : I.a ⟶ T.V :=
  (hT.lift hI.toCoalgebra).f

/-- `Statement:` the fork collapses at `(I, T)` when `forkComparisonCF hI hT` is an isomorphism. -/
def ForkCollapsesCF {I : Algebra F} (hI : IsInitialAlgebra I) {T : Coalgebra F}
    (hT : IsTerminalCoalgebra T) : Prop :=
  IsIso (forkComparisonCF hI hT)

/-- `Statement:` at Mathlib's data, `ForkCollapsesCF` is `ForkCollapses`. -/
theorem forkCollapsesCF_ofIsInitial_iff {I : Algebra F} (hI : IsInitial I) {T : Coalgebra F}
    (hT : IsTerminal T) :
    ForkCollapsesCF (IsInitialAlgebra.ofIsInitial hI) (IsTerminalCoalgebra.ofIsTerminal hT) ↔
      ForkCollapses hI hT :=
  Iff.rfl

/-- `Statement:` if `a` and `b` have two-sided inverses and `c` is an isomorphism, so is
`a ≫ c ≫ b`. -/
theorem isIso_comp_comp {W X Y Z : C} (a : W ⟶ X) (a' : X ⟶ W) (ha : a ≫ a' = 𝟙 W)
    (ha' : a' ≫ a = 𝟙 X) (c : X ⟶ Y) (b : Y ⟶ Z) (b' : Z ⟶ Y) (hb : b ≫ b' = 𝟙 Y)
    (hb' : b' ≫ b = 𝟙 Z) (hc : IsIso c) : IsIso (a ≫ c ≫ b) := by
  obtain ⟨d, hcd, hdc⟩ := hc.out
  refine ⟨⟨b' ≫ d ≫ a', ?_, ?_⟩⟩
  · simp only [Category.assoc, reassoc_of% hb, reassoc_of% hcd, ha]
  · simp only [Category.assoc, reassoc_of% ha', reassoc_of% hdc, hb']

/-- `Statement:` collapse does not depend on the chosen initial algebra and terminal coalgebra
(one direction). -/
theorem forkCollapsesCF_of_forkCollapsesCF {I I' : Algebra F} (hI : IsInitialAlgebra I)
    (hI' : IsInitialAlgebra I') {T T' : Coalgebra F} (hT : IsTerminalCoalgebra T)
    (hT' : IsTerminalCoalgebra T') (h : ForkCollapsesCF hI' hT') : ForkCollapsesCF hI hT := by
  have hc : forkComparisonCF hI hT =
      (hI.desc I').f ≫ forkComparisonCF hI' hT' ≫ (hT.lift T').f :=
    (congrArg Coalgebra.Hom.f
      (hT.uniq hI.toCoalgebra (hI.coalgebraHom hI' ≫ hT'.lift hI'.toCoalgebra ≫ hT.lift T'))).symm
  unfold ForkCollapsesCF
  rw [hc]
  exact isIso_comp_comp _ _ (hI.desc_desc hI') (hI'.desc_desc hI) _ _ _ (hT'.lift_lift hT)
    (hT.lift_lift hT') h

/-- `Statement:` collapse does not depend on the chosen initial algebra and terminal coalgebra. -/
theorem forkCollapsesCF_iff {I I' : Algebra F} (hI : IsInitialAlgebra I)
    (hI' : IsInitialAlgebra I') {T T' : Coalgebra F} (hT : IsTerminalCoalgebra T)
    (hT' : IsTerminalCoalgebra T') : ForkCollapsesCF hI hT ↔ ForkCollapsesCF hI' hT' :=
  ⟨forkCollapsesCF_of_forkCollapsesCF hI' hI hT' hT,
    forkCollapsesCF_of_forkCollapsesCF hI hI' hT hT'⟩

/-- `Statement:` `lfpAlgebra f` is initial in the explicit form. -/
def lfpIsInitialAlgebra {α : Type u} [CompleteLattice α] (f : α →o α) :
    IsInitialAlgebra (lfpAlgebra f) :=
  ⟨fun B => ⟨homOfLE (f.lfp_le (leOfHom B.str)), Subsingleton.elim _ _⟩,
    fun _ _ => Algebra.Hom.ext (Subsingleton.elim _ _)⟩

/-- `Statement:` `gfpCoalgebra f` is terminal in the explicit form. -/
def gfpIsTerminalCoalgebra {α : Type u} [CompleteLattice α] (f : α →o α) :
    IsTerminalCoalgebra (gfpCoalgebra f) :=
  ⟨fun B => ⟨homOfLE (f.le_gfp (leOfHom B.str)), Subsingleton.elim _ _⟩,
    fun _ _ => Coalgebra.Hom.ext (Subsingleton.elim _ _)⟩

/-- `Statement:` at the lattice data, the fork collapses iff `lfp f = gfp f`. -/
theorem forkCollapsesCF_iff_lfp_eq_gfp {α : Type u} [CompleteLattice α] (f : α →o α) :
    ForkCollapsesCF (lfpIsInitialAlgebra f) (gfpIsTerminalCoalgebra f) ↔ f.lfp = f.gfp := by
  constructor
  · rintro ⟨⟨g, -, -⟩⟩
    exact le_antisymm f.lfp_le_gfp (leOfHom g)
  · intro h
    exact ⟨⟨homOfLE h.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- `Statement:` at the lattice data, the fork collapses iff `f` has a unique fixed point. -/
theorem forkCollapsesCF_iff_existsUnique_fixed {α : Type u} [CompleteLattice α] (f : α →o α) :
    ForkCollapsesCF (lfpIsInitialAlgebra f) (gfpIsTerminalCoalgebra f) ↔ ∃! x, f x = x :=
  (forkCollapsesCF_iff_lfp_eq_gfp f).trans (fork_collapse_iff f)

-- `Statement:` CONTROL: the identity on `Bool` has two fixed points and its fork does not collapse.
example : ¬ ForkCollapsesCF (lfpIsInitialAlgebra (OrderHom.id : Bool →o Bool))
    (gfpIsTerminalCoalgebra (OrderHom.id : Bool →o Bool)) := by
  rw [forkCollapsesCF_iff_existsUnique_fixed]
  rintro ⟨x, -, hu⟩
  exact Bool.false_ne_true ((hu false rfl).trans (hu true rfl).symm)

/-- `Statement:` on `Type u`, an empty initial carrier and an inhabited terminal carrier block
collapse. -/
theorem not_forkCollapsesCF_of_isEmpty_of_nonempty {F : Type u ⥤ Type u} {I : Algebra F}
    (hI : IsInitialAlgebra I) {T : Coalgebra F} (hT : IsTerminalCoalgebra T) (hIe : IsEmpty I.a)
    (hTn : Nonempty T.V) : ¬ ForkCollapsesCF hI hT := by
  rintro ⟨⟨g, -, -⟩⟩
  obtain ⟨t⟩ := hTn
  exact hIe.false (g t)

/-- `Statement:` for every explicit initial algebra and terminal coalgebra of `idPFFunctor`, the
fork does not collapse (carriers compared with `PEmpty` and `PUnit`, not `QPF.Fix`/`QPF.Cofix`). -/
theorem idPF_fork_not_collapsesCF {I : Algebra idPFFunctor} (hI : IsInitialAlgebra I)
    {T : Coalgebra idPFFunctor} (hT : IsTerminalCoalgebra T) : ¬ ForkCollapsesCF hI hT := by
  let A : Algebra idPFFunctor := ⟨PEmpty, TypeCat.ofHom fun x => (x.2 PUnit.unit).elim⟩
  let B : Coalgebra idPFFunctor := ⟨PUnit, TypeCat.ofHom fun _ => ⟨PUnit.unit, fun _ => PUnit.unit⟩⟩
  exact not_forkCollapsesCF_of_isEmpty_of_nonempty hI hT
    ⟨fun i => ((hI.desc A).f i).elim⟩ ⟨(hT.lift B).f PUnit.unit⟩

/-- `Statement:` the same for the identity functor on `Type u`. -/
theorem id_fork_not_collapsesCF {I : Algebra (𝟭 (Type u))} (hI : IsInitialAlgebra I)
    {T : Coalgebra (𝟭 (Type u))} (hT : IsTerminalCoalgebra T) : ¬ ForkCollapsesCF hI hT := by
  let A : Algebra (𝟭 (Type u)) := ⟨PEmpty, 𝟙 _⟩
  let B : Coalgebra (𝟭 (Type u)) := ⟨PUnit, 𝟙 _⟩
  exact not_forkCollapsesCF_of_isEmpty_of_nonempty hI hT
    ⟨fun i => ((hI.desc A).f i).elim⟩ ⟨(hT.lift B).f PUnit.unit⟩

-- `Statement:` CONTROL (non-vacuity): `idPFFunctor` has an explicit initial algebra on `PEmpty`
-- and an explicit terminal coalgebra on `PUnit`.
example : Nonempty (IsInitialAlgebra
      (⟨PEmpty, TypeCat.ofHom fun x => (x.2 PUnit.unit).elim⟩ : Algebra idPFFunctor)) ∧
    Nonempty (IsTerminalCoalgebra
      (⟨PUnit, TypeCat.ofHom fun _ => ⟨PUnit.unit, fun _ => PUnit.unit⟩⟩ : Coalgebra idPFFunctor)) :=
  ⟨⟨⟨fun B => ⟨TypeCat.ofHom fun e => e.elim, by ext x; exact (x.2 PUnit.unit).elim⟩,
      fun _ _ => Algebra.Hom.ext (by ext e; exact e.elim)⟩⟩,
    ⟨⟨fun B => ⟨TypeCat.ofHom fun _ => PUnit.unit, by
        ext y; exact (⟨fun ⟨⟨⟩, f⟩ ⟨⟨⟩, g⟩ => by rw [show f = g from funext fun _ => rfl]⟩ :
          Subsingleton (idPFFunctor.obj PUnit.{1})).elim _ _⟩,
      fun _ _ => Coalgebra.Hom.ext (by ext y)⟩⟩⟩

end ChoiceFree

section PurityCheck
-- Every declaration that mentions `IsInitial` / `IsTerminal` reports `Classical.choice`. Measured
-- 2026-11-28: Mathlib's `Limits.Cocone` and `Limits.IsColimit` carry it in the TYPE, while
-- `Endofunctor.Algebra`, `Endofunctor.Coalgebra` and `IsIso` report no axioms. The footprint is
-- the limits layer's; the order-theoretic spine `fork_collapse_iff` stays `[propext, Quot.sound]`.
#print axioms initialAsCoalgebra
#print axioms forkComparison
#print axioms forkComparison_unique
#print axioms ForkCollapses
#print axioms lfpAlgebra
#print axioms gfpCoalgebra
#print axioms lfpIsInitial
#print axioms gfpIsTerminal
#print axioms forkCollapses_iff_lfp_eq_gfp
#print axioms forkCollapses_iff_existsUnique_fixed
#print axioms pemptyAlgebra
#print axioms pemptyIsInitial
#print axioms punitCoalgebra
#print axioms punitIsTerminal
#print axioms not_forkCollapses_of_isEmpty_of_nonempty
#print axioms idPFFunctor
#print axioms idPF_fork_not_collapses
#print axioms id_fork_not_collapses
-- § IV: five declarations mention `IsInitial`/`IsTerminal` and carry `Classical.choice`
-- (`IsInitialAlgebra.ofIsInitial`, `IsInitialAlgebra.isInitial`, `IsTerminalCoalgebra.ofIsTerminal`,
-- `IsTerminalCoalgebra.isTerminal`, `forkCollapsesCF_ofIsInitial_iff`); the rest avoid `Limits`.
#print axioms IsInitialAlgebra
#print axioms IsTerminalCoalgebra
#print axioms IsInitialAlgebra.strInv
#print axioms IsInitialAlgebra.strInv_str
#print axioms IsInitialAlgebra.str_strInv
#print axioms IsInitialAlgebra.toCoalgebra
#print axioms IsInitialAlgebra.coalgebraHom
#print axioms IsInitialAlgebra.desc_desc
#print axioms IsInitialAlgebra.ofIsInitial
#print axioms IsInitialAlgebra.isInitial
#print axioms IsTerminalCoalgebra.strInv
#print axioms IsTerminalCoalgebra.str_strInv
#print axioms IsTerminalCoalgebra.strInv_str
#print axioms IsTerminalCoalgebra.lift_lift
#print axioms IsTerminalCoalgebra.ofIsTerminal
#print axioms IsTerminalCoalgebra.isTerminal
#print axioms forkComparisonCF
#print axioms ForkCollapsesCF
#print axioms forkCollapsesCF_ofIsInitial_iff
#print axioms isIso_comp_comp
#print axioms forkCollapsesCF_of_forkCollapsesCF
#print axioms forkCollapsesCF_iff
#print axioms lfpIsInitialAlgebra
#print axioms gfpIsTerminalCoalgebra
#print axioms forkCollapsesCF_iff_lfp_eq_gfp
#print axioms forkCollapsesCF_iff_existsUnique_fixed
#print axioms not_forkCollapsesCF_of_isEmpty_of_nonempty
#print axioms idPF_fork_not_collapsesCF
#print axioms id_fork_not_collapsesCF
end PurityCheck

end ZeroParadox
