import ZeroParadox.Order.Atlas

set_option maxHeartbeats 400000

/-!
# The atlas and the die: two representations, related

## Engineer's Take

I get the feeling that both of these might be viable representations.

---

## Formal Overview (AI-assisted)
§ I: `ZeroParadox/Order/Atlas.lean` § III through `ZeroParadox/Die.lean`. § II: ⊥ against die maps.
§ III: motions as the vertices, strict die maps as the generators. § IV: a motion on an atlas's points; the die atlas is not small at its own level; it injects into the die atlas one universe up (`climb`).
Prior art and fences: `ZeroParadox/Order/Atlas.md`.
-/

namespace ZeroParadox

open CategoryTheory Order

/-! ### § I. The two-chart atlas read through the die -/

/-- `Statement:` the coercion `Ordinal → WithBot Ordinal` is a strict die map from the motion of
    `ordinalUpAndOver` to the motion of `phaseUpAndOver`. -/
def embedHom : Motion.Hom ordinalUpAndOver.{0}.toMotion phaseUpAndOver.{0}.toMotion where
  toFun o := (o : WithBot Ordinal.{0})
  map_step h := WithBot.coe_covBy_coe.2 h
  map_up x := by
    show Part.some (phaseUpAndOver.up (x : WithBot Ordinal.{0})) =
      (Part.some (ordinalUpAndOver.up x)).map _
    rw [Part.map_some]
    rfl

/-- `Statement:` the atlas generator `embed` acts as `embedHom`. -/
theorem embed_map_eq_embedHom (o : Ordinal.{0}) :
    (Paths.lift twoChartMap).map TwoGen.embed.path o = embedHom.toFun o :=
  rfl

/-- `Statement:` `upOrd` carries `a` to `b` iff `b` is the die UP value at `a`. -/
theorem via_upOrd_iff (a b : Ordinal.{0}) :
    TwoVia TwoGen.upOrd.path a b ↔ b ∈ ordinalUpAndOver.toMotion.up a := by
  show ordinalUpAndOver.up a = b ↔ b ∈ Part.some (ordinalUpAndOver.up a)
  rw [Part.mem_some_iff, eq_comm]

/-- `Statement:` `upPhase` carries `a` to `b` iff `b` is the die UP value at `a`. -/
theorem via_upPhase_iff (a b : WithBot Ordinal.{0}) :
    TwoVia TwoGen.upPhase.path a b ↔ b ∈ phaseUpAndOver.toMotion.up a := by
  show phaseUpAndOver.up a = b ↔ b ∈ Part.some (phaseUpAndOver.up a)
  rw [Part.mem_some_iff, eq_comm]

/-- `Statement:` `overOrd` carries `a` to `b` iff `b` covers `a`, the die step. -/
theorem via_overOrd_iff (a b : Ordinal.{0}) :
    TwoVia TwoGen.overOrd.path a b ↔ ordinalUpAndOver.toMotion.step a b := by
  show Order.succ a = b ↔ a ⋖ b
  exact ⟨fun h => h ▸ Order.covBy_succ a, fun h => (Order.covBy_succ a).unique_right h⟩

/-- `Statement:` `overPhase` carries `a` to `b` iff `b` covers `a`, the die step. -/
theorem via_overPhase_iff (a b : WithBot Ordinal.{0}) :
    TwoVia TwoGen.overPhase.path a b ↔ phaseUpAndOver.toMotion.step a b := by
  show phaseCover a = b ↔ a ⋖ b
  exact ⟨fun h => h ▸ covBy_phaseCover a, fun h => (covBy_phaseCover a).unique_right h⟩

/-- `Statement:` a die landing of the ordinal chart lands in the phase chart after `embed`. -/
theorem isLanding_embed {o : Ordinal.{0}} (h : ordinalUpAndOver.toMotion.IsLanding o) :
    phaseUpAndOver.toMotion.IsLanding (o : WithBot Ordinal.{0}) :=
  embedHom.toLax.isLanding h

/-! ### § II. Preserving the floor and being a die map come apart, both ways -/

/-- `Statement:` `embed` is a strict die map (`embedHom`), and it does not carry 0, ⊥ of `Ordinal`,
    to ⊥ of `WithBot Ordinal`. -/
theorem embed_dieMap_not_floor :
    Nonempty (Motion.Hom ordinalUpAndOver.{0}.toMotion phaseUpAndOver.{0}.toMotion) ∧
      ¬ TwoVia TwoGen.embed.path (0 : Ordinal.{0}) (⊥ : WithBot Ordinal.{0}) :=
  ⟨⟨embedHom⟩, WithBot.coe_ne_bot⟩

/-- `Statement:` `upPhase` carries ⊥ of `WithBot Ordinal` to itself, and no lax die map of the phase
    motion to itself has `phaseUpAndOver.up` as its map: the step `⊥ ⋖ ↑0` would go to
    `⊥ ⋖ ↑ε₀`, which fails. -/
theorem upPhase_floor_not_dieMap :
    TwoVia TwoGen.upPhase.path (⊥ : WithBot Ordinal.{0}) (⊥ : WithBot Ordinal.{0}) ∧
      ∀ φ : Motion.LaxHom phaseUpAndOver.{0}.toMotion phaseUpAndOver.toMotion,
        φ.toFun ≠ phaseUpAndOver.up := by
  refine ⟨rfl, fun φ hφ => ?_⟩
  have hs : phaseUpAndOver.toMotion.step (⊥ : WithBot Ordinal.{0}) ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) :=
    WithBot.bot_covBy_coe.2 isMin_bot
  have h := φ.map_step hs
  rw [hφ] at h
  have h1 : phaseUpAndOver.up (⊥ : WithBot Ordinal.{0}) = ⊥ := rfl
  have h2 : phaseUpAndOver.up ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) =
      ((Ordinal.epsilon 0 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
    show ((ordinalUpAndOver.up 0 : Ordinal.{0}) : WithBot Ordinal.{0}) = _
    rw [ordinalUpAndOver_up, Ordinal.epsilon_zero_eq_nfp]
  change (phaseUpAndOver.up ⊥) ⋖ (phaseUpAndOver.up _) at h
  rw [h1, h2] at h
  exact h.2 (WithBot.bot_lt_coe 0)
    (WithBot.coe_lt_coe.2 (Ordinal.epsilon_pos 0))

/-! ### § III. The die inside an atlas: motions as charts, strict die maps as generators -/

universe u

/-- `Statement:` a chart of the die atlas: a carrier in `Type u` with a motion on it. -/
structure MotionChart where
  /-- The carrier. -/
  carrier : Type u
  /-- The motion. -/
  motion : Motion carrier

/-- `Statement:` NO-GO gauge, `MotionChart` is trivially inhabited: the empty carrier with the
    identity UP and the empty step. -/
def trivialMotionChart : MotionChart.{u} :=
  ⟨PEmpty, Motion.ofTotal id (fun _ => rfl) (fun _ _ => False)⟩

/-- `Statement:` the generators between two charts are the strict die maps. -/
instance : Quiver MotionChart.{u} := ⟨fun M N => Motion.Hom M.motion N.motion⟩

/-- `Statement:` each chart's carrier, and each strict die map's underlying function. -/
def motionChartMap : MotionChart.{u} ⥤q Type u where
  obj M := M.carrier
  map φ := TypeCat.ofHom (Motion.Hom.toFun φ)

/-- `Statement:` the die atlas, the category of elements of `Paths.lift motionChartMap`. -/
abbrev DieAtlas := (Paths.lift motionChartMap.{u}).Elements

/-- `Statement:` along every morphism of the die atlas a landing goes to a landing: the floor is a
    ROLE carried by the maps, with no `Bot` field anywhere. -/
theorem dieAtlas_isLanding_of_hom {x y : DieAtlas.{u}} (h : x ⟶ y)
    (hx : (x.obj : MotionChart.{u}).motion.IsLanding x.val) :
    (y.obj : MotionChart.{u}).motion.IsLanding y.val :=
  Atlas.hom_preserves motionChartMap
    (fun z : DieAtlas.{u} => (z.obj : MotionChart.{u}).motion.IsLanding z.val)
    (fun (e : Motion.Hom _ _) _ ha => e.toLax.isLanding ha) h hx

/-- `Statement:` the constant map to the point of `Motion.unitMotion` is a strict die map out of
    every motion `Motion.ofTotal f hf s`. -/
def toUnitHom {α : Type} (f : α → α) (hf : ∀ x, f (f x) = f x) (s : α → α → Prop) :
    Motion.Hom (Motion.ofTotal f hf s) Motion.unitMotion where
  toFun _ := ()
  map_step _ := trivial
  map_up x := by
    show Part.some (id ()) = (Part.some (f x)).map _
    rw [Part.map_some]

-- `Statement:` CONTROL — with every strict die map as a generator, any two points of motions built by
-- `Motion.ofTotal` on carriers in `Type` lie in one class of the equivalence relation generated by
-- the die atlas's morphisms: both map to the point of `Motion.unitMotion`.
example {α β : Type} (f : α → α) (hf : ∀ x, f (f x) = f x) (s : α → α → Prop)
    (g : β → β) (hg : ∀ x, g (g x) = g x) (t : β → β → Prop) (a : α) (b : β) :
    Relation.EqvGen (fun x y : DieAtlas.{0} => Nonempty (x ⟶ y))
      ((Paths.lift motionChartMap).elementsMk
        ((Paths.of MotionChart).obj ⟨α, Motion.ofTotal f hf s⟩) a)
      ((Paths.lift motionChartMap).elementsMk
        ((Paths.of MotionChart).obj ⟨β, Motion.ofTotal g hg t⟩) b) :=
  .trans _ ((Paths.lift motionChartMap).elementsMk
      ((Paths.of MotionChart).obj ⟨Unit, Motion.unitMotion⟩) ())  _
    (.rel _ _ ⟨⟨(Paths.of MotionChart.{0}).map (toUnitHom f hf s), rfl⟩⟩)
    (.symm _ _ (.rel _ _ ⟨⟨(Paths.of MotionChart.{0}).map (toUnitHom g hg t), rfl⟩⟩))

/-! ### § IV. An atlas inside the die: a motion on the atlas's points -/

universe v w

/-- `Statement:` given, at each chart `X`, a generator `U X : X ⟶ X` acting idempotently, the motion
    on the atlas's points whose UP applies `U` and whose step is one generator. -/
def Atlas.toMotion {V : Type v} [Quiver.{w} V] (φ : V ⥤q Type u) (U : ∀ X : V, X ⟶ X)
    (hU : ∀ (X : V) (a : φ.obj X), φ.map (U X) (φ.map (U X) a) = φ.map (U X) a) :
    Motion (Paths.lift φ).Elements :=
  Motion.ofTotal
    (fun x => (Paths.lift φ).elementsMk x.obj (φ.map (U x.obj) x.val))
    (fun x => congrArg ((Paths.lift φ).elementsMk x.obj) (hU x.obj x.val))
    (fun x y => ∃ e : @Quiver.Hom V _ x.obj y.obj, φ.map e x.val = y.val)

/-- `Statement:` the UP generator of each chart of the two-chart atlas. -/
def twoUp : ∀ X : TwoChart, X ⟶ X
  | .ord => TwoGen.upOrd
  | .phase => TwoGen.upPhase

/-- `Statement:` the two-chart atlas as a motion: UP by `upOrd` and `upPhase`, step by one generator. -/
noncomputable def twoAtlasMotion : Motion TwoAtlas :=
  Atlas.toMotion twoChartMap twoUp (fun X a => by
    cases X with
    | ord => exact ordinalUpAndOver.up.idempotent a
    | phase => exact phaseUpAndOver.up.idempotent a)

/-- `Statement:` in `twoAtlasMotion`, ⊥ of `WithBot Ordinal` in the `phase` chart and `ε₀` in the
    `ord` chart are landings, and 0, ⊥ of `Ordinal`, in the `ord` chart is not. -/
theorem twoAtlasMotion_landings :
    twoAtlasMotion.IsLanding
        ((Paths.lift twoChartMap).elementsMk ((Paths.of TwoChart).obj TwoChart.phase)
          (⊥ : WithBot Ordinal.{0})) ∧
      twoAtlasMotion.IsLanding
        ((Paths.lift twoChartMap).elementsMk ((Paths.of TwoChart).obj TwoChart.ord)
          (Ordinal.epsilon 0 : Ordinal.{0})) ∧
      ¬ twoAtlasMotion.IsLanding
        ((Paths.lift twoChartMap).elementsMk ((Paths.of TwoChart).obj TwoChart.ord)
          (0 : Ordinal.{0})) := by
  refine ⟨Part.mem_some_iff.2 rfl, ?_, ?_⟩
  · show _ ∈ Part.some _
    rw [Part.mem_some_iff]
    show (Paths.lift twoChartMap).elementsMk TwoChart.ord (Ordinal.epsilon 0 : Ordinal.{0}) =
      (Paths.lift twoChartMap).elementsMk TwoChart.ord (ordinalUpAndOver.up (Ordinal.epsilon 0))
    rw [ordinalUpAndOver_up, Ordinal.nfp_eq_self (Ordinal.omega0_opow_epsilon 0)]
  · intro h
    have h' := congrArg (fun z : TwoAtlas => rank z) (Part.mem_some_iff.1 h)
    change (0 : Ordinal.{0}) = ordinalUpAndOver.up 0 at h'
    rw [ordinalUpAndOver_up, ← Ordinal.epsilon_zero_eq_nfp] at h'
    exact (Ordinal.epsilon_pos 0).ne h'

/-- `Statement:` the die atlas of charts in `Type u`, with UP the identity map `Motion.Hom.id` at
    each chart, is a motion on `DieAtlas.{u}`, a chart of `MotionChart.{u + 1}`. -/
def dieAtlasChart : MotionChart.{u + 1} :=
  ⟨DieAtlas.{u}, Atlas.toMotion motionChartMap (fun M => Motion.Hom.id M.motion) (fun _ _ => rfl)⟩

-- `Statement:` the points of the die atlas of charts in `Type u` form a type in `Type (u + 1)`.
example : Type (u + 1) := DieAtlas.{u}

/-- `Statement:` `DieAtlas.{u}` is not `Small.{u}`: no type in `Type u` is equivalent to it. The
    proof injects `Cardinal.{u}` into the points, sending `c` to the point `none` of a chart on
    `Option c.out` (`Cardinal.mk_option`, `Cardinal.add_one_inj`), so it uses `Cardinal.out`, and
    then applies Mathlib's `not_small_cardinal`. -/
theorem not_small_dieAtlas : ¬ Small.{u} DieAtlas.{u} := fun _ =>
  not_small_cardinal.{u, u} (small_of_injective (f := fun c : Cardinal.{u} =>
      (Paths.lift motionChartMap.{u}).elementsMk
        ((Paths.of MotionChart.{u}).obj
          ⟨Option c.out, Motion.ofTotal id (fun _ => rfl) (fun _ _ => False)⟩)
        (none : Option c.out))
    (fun c d h => by
      have h2 : (Option c.out : Type u) = Option d.out :=
        congrArg (fun p : DieAtlas.{u} => (p.1 : MotionChart.{u}).carrier) h
      have h3 : Cardinal.mk (Option c.out) = Cardinal.mk (Option d.out) := by rw [h2]
      rw [Cardinal.mk_option, Cardinal.mk_option, Cardinal.mk_out, Cardinal.mk_out] at h3
      exact Cardinal.add_one_inj.1 h3))

/-- `Statement:` no chart of `MotionChart.{u}` has a carrier equivalent to `DieAtlas.{u}`. -/
theorem not_exists_chart_equiv :
    ¬ ∃ c : MotionChart.{u}, Nonempty (c.carrier ≃ DieAtlas.{u}) := by
  rintro ⟨c, ⟨e⟩⟩
  exact not_small_dieAtlas ⟨⟨c.carrier, ⟨e.symm⟩⟩⟩

/-- `Statement:` a point of `DieAtlas.{u}` as a point of `DieAtlas.{u + 1}`, in the chart
    `dieAtlasChart.{u}`. -/
def climb (x : DieAtlas.{u}) : DieAtlas.{u + 1} :=
  (Paths.lift motionChartMap.{u + 1}).elementsMk
    ((Paths.of MotionChart.{u + 1}).obj dieAtlasChart.{u}) x

/-- `Statement:` for every universe `u`, `climb` is injective, and no map from `DieAtlas.{u}` to
    `DieAtlas.{u + 1}` is surjective. -/
theorem climb_strict : Function.Injective climb.{u} ∧
    ¬ ∃ f : DieAtlas.{u} → DieAtlas.{u + 1}, Function.Surjective f := by
  refine ⟨fun x y h => ?_, fun ⟨f, hf⟩ => not_small_dieAtlas.{u + 1} (small_of_surjective hf)⟩
  unfold climb at h
  injection h

/-- `Statement:` limit side: the die atlas has no section, since the chart `trivialMotionChart` has
    an empty carrier. -/
theorem dieAtlas_sections_empty : (Paths.lift motionChartMap.{u}).sections = ∅ :=
  Set.eq_empty_of_forall_notMem fun s _ =>
    (show PEmpty.{u + 1} from s trivialMotionChart.{u}).elim

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox

#print axioms embedHom
#print axioms embed_map_eq_embedHom
#print axioms via_upOrd_iff
#print axioms via_upPhase_iff
#print axioms via_overOrd_iff
#print axioms via_overPhase_iff
#print axioms isLanding_embed
#print axioms embed_dieMap_not_floor
#print axioms upPhase_floor_not_dieMap
#print axioms MotionChart
#print axioms MotionChart.carrier
#print axioms MotionChart.motion
#print axioms trivialMotionChart
#print axioms motionChartMap
#print axioms DieAtlas
#print axioms dieAtlas_isLanding_of_hom
#print axioms toUnitHom
#print axioms Atlas.toMotion
#print axioms twoUp
#print axioms twoAtlasMotion
#print axioms twoAtlasMotion_landings
#print axioms dieAtlasChart
#print axioms not_small_dieAtlas
#print axioms not_exists_chart_equiv
#print axioms climb
#print axioms climb_strict
#print axioms dieAtlas_sections_empty

end PurityCheck
