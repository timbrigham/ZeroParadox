import ZeroParadox.Order.ChoiceFreeWithTop
import Mathlib.Order.Cover
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.PFun
import Mathlib.Logic.Relation
import Mathlib.Computability.Partrec
import Mathlib.Data.ENat.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteSublattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Atoms.Finite
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.Seq.Computation
import Mathlib.Order.GameAdd
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# The die: an order-free motion, its switches, and its premises

## Engineer's Take

The die is the outline of the class that everything should be adhering to. The entire shape of
up and over is what gave rise to the premise of the die to start with. It's the motion that it
represents, the literal up and over. I don't know if that's going to be the exact shape of what
we're representing or an instance of it. Something has to exist inside of the die's parameters,
and there is no necessity that it has to actually be used within a specific context. I could see
one leg or the other not being visible from a given point of view, existing but not usable.
Nothing in this initial set of values should be considered binding. It's just a starting place,
and these forms are meant to be adaptable as we learn.

The die has evolved, and it is on version two now. I think what we are describing with the die is the uniform shape of what makes a wall a wall and a floor a floor throughout the rest of the corpus. I have a fundamental belief that bottom is equal to zero and infinity at the same time. If we can make the claim about bottom at the end, and bottom at n and n plus one, that sure sounds to me like we can pick the way that we are viewing the object.

---

## Formal Overview (AI-assisted)
Version 2; the index `ZeroParadox/DieCannotBe.lean` numbers its sections differently. Here: MOTION (§ I–IV; no order); VIEWS
(§ XII, § XIV–XV; an order as data); CELLS (§ IX–XI, § XVI; arrival, fan-in); TRAP SETS (§ XII–XIII, § XVI); the DATUM behind a
cell (§ V–VIII, § XIII); MAPS, ORDERS, QUOTIENTS, BISIMULATIONS (§ XIII, XVII–XXII); TWO COPIES of a motion, pairing and doubling (§ XXVI).
-/

namespace ZeroParadox

universe u

/-! ### § I. The motion -/

/-- `Statement:` a partial self-map `up` whose every value is a fixed point of `up`, and a
    relation `step`. `Reading:` UP is `up`, OVER is `step`; a landing is a fixed point of `up`. UP
    is an idempotent of the monoid of partial endofunctions (Cockett and Hofstra, APAL 156 (2008),
    p. 187, Example (iii)), inside Par; it need not be a restriction idempotent (`f = f̄`, Cockett
    and Lack, TCS 270 (2002), p. 227), which in Par are the partial identities (Cockett and
    Hofstra, p. 186): the identity UP is one, the `Bool` control below is not. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: pairs an idempotent partial map (Mathlib `PFun`) with a
-- step relation. The pair without `up_idem` is a Mathlib `Endofunctor.Coalgebra` for `Part × Set`
-- (`motionEquiv`, § XX); the `up_idem` law on the `Part` component has no Mathlib analog.
structure Motion (α : Type u) where
  /-- The UP leg, a partial map; total or partial is the switch of § II. -/
  up : α →. α
  /-- Idempotence in partial form: every value of `up` is a landing. -/
  up_idem : ∀ x y, y ∈ up x → y ∈ up y
  /-- The OVER leg, any relation. -/
  step : α → α → Prop

/-! NO-GO gauge — `Motion` is trivially inhabited: every type carries one (identity UP, empty step;
`ZeroParadox/DieCannotBe.lean` § 0). It is a record; the premises below carry the content. -/

-- Statement: the `up_idem` field is idempotence under `PFun.comp`.
example {α : Type u} (u : α →. α) : (∀ x y, y ∈ u x → y ∈ u y) ↔ u.comp u = u := by
  constructor
  · intro h
    funext x
    apply Part.ext
    intro y
    rw [PFun.comp_apply, Part.mem_bind_iff (g := u)] -- [ZP port] Lean 4.35: `g` named through `PFun`
    exact ⟨fun ⟨z, hz, hyz⟩ => (Part.mem_unique (h x z hz) hyz) ▸ hz,
      fun hy => ⟨y, hy, h x y hy⟩⟩
  · intro h x y hy
    have hy' : y ∈ (u.comp u) x := by rw [congrFun h x]; exact hy
    rw [PFun.comp_apply, Part.mem_bind_iff (g := u)] at hy' -- [ZP port] Lean 4.35: as above
    obtain ⟨z, hz, hyz⟩ := hy'
    exact Part.mem_unique hz hy ▸ hyz

-- Statement: the identity UP, `x ↦ Part.some x`, is a partial identity: every value equals its argument.
example {α : Type u} : ∀ x y : α, y ∈ (Part.some x) → y = x := fun _ _ h => Part.mem_some_iff.1 h

-- Statement: control: the constant map `true` on `Bool` meets `up_idem` and is not a partial
-- identity (some value differs from its argument).
example : (∀ x y, y ∈ (fun _ : Bool => Part.some true) x → y ∈ (fun _ : Bool => Part.some true) y) ∧
    ¬ ∀ x y, y ∈ (fun _ : Bool => Part.some true) x → y = x :=
  ⟨fun _ _ h => (Part.mem_some_iff.1 h) ▸ Part.mem_some true,
    fun h => absurd (h false true (Part.mem_some true)) (by decide)⟩

namespace Motion

variable {α : Type u} (M : Motion α)

/-- `Statement:` `y` is a landing: `up` is defined at `y` and returns `y`. -/
def IsLanding (y : α) : Prop := y ∈ M.up y

/-- `Statement:` a total idempotent map and a relation give a motion. -/
def ofTotal (f : α → α) (hf : ∀ x, f (f x) = f x) (s : α → α → Prop) : Motion α where
  up x := Part.some (f x)
  up_idem x y h := by
    rw [Part.mem_some_iff] at h ⊢
    subst h
    exact (hf x).symm
  step := s

/-! ### § II. The switches -/

/-- `Statement:` the UP switch at `total`: `up` is defined everywhere. -/
def UpTotal : Prop := ∀ x, (M.up x).Dom

/-- `Statement:` climb: from a landing `y`, a step to `b`, and `up b` is defined and is neither `b` nor `y`. -/
def Climb : Prop := ∃ y b z, M.IsLanding y ∧ M.step y b ∧ z ∈ M.up b ∧ z ≠ b ∧ z ≠ y

/-- `Statement:` loop: from a landing `y`, a step to some `b ≠ y`, and `up b` returns to `y`. -/
def Loop : Prop := ∃ y b, M.IsLanding y ∧ M.step y b ∧ b ≠ y ∧ y ∈ M.up b

/-- `Statement:` loop at a landing `y`: a step to some `b ≠ y`, and `up b` returns to `y`. -/
def LoopAt (y : α) : Prop := M.IsLanding y ∧ ∃ b, M.step y b ∧ b ≠ y ∧ y ∈ M.up b

/-- `Statement:` a loop exists iff a loop at some `y` exists; both directions. -/
theorem loop_iff_exists_loopAt : M.Loop ↔ ∃ y, M.LoopAt y :=
  ⟨fun ⟨y, b, hy, hs, hb, hu⟩ => ⟨y, hy, b, hs, hb, hu⟩,
   fun ⟨y, hy, b, hs, hb, hu⟩ => ⟨y, b, hy, hs, hb, hu⟩⟩

/-! ### § III. Premises on a motion -/

/-- `Statement:` some point is a landing. -/
def HasLanding : Prop := ∃ y, M.IsLanding y

/-- `Statement:` OVER exists from some landing. -/
def OverAtLanding : Prop := ∃ y b, M.IsLanding y ∧ M.step y b

/-- `Statement:` the corner, over-then-up: a landing steps to `b`, and `up b` is a point `≠ b`. -/
def Corner : Prop := ∃ y b z, M.IsLanding y ∧ M.step y b ∧ z ∈ M.up b ∧ z ≠ b

/-- `Statement:` the elbow, up-then-over: `up` sends `x` to a point `y ≠ x`, and `y` steps. -/
def Elbow : Prop := ∃ x y b, y ∈ M.up x ∧ y ≠ x ∧ M.step y b

/-- `Statement:` from a landing, a step to a point where `up` is undefined. -/
def OverToUndefined : Prop := ∃ y b, M.IsLanding y ∧ M.step y b ∧ ¬ (M.up b).Dom

/-- `Statement:` `ofTotal` is total. -/
theorem ofTotal_upTotal (f : α → α) (hf : ∀ x, f (f x) = f x) (s : α → α → Prop) :
    (ofTotal f hf s).UpTotal := fun _ => trivial

/-- `Statement:` a total motion has no step into a point where `up` is undefined. -/
theorem not_overToUndefined_of_upTotal (h : M.UpTotal) : ¬ M.OverToUndefined :=
  fun ⟨_, b, _, _, hb⟩ => hb (h b)

/-- `Statement:` if the motion climbs, its corner fires; one way, the converse refuted on `Bool`
    (`ZeroParadox/DieCannotBe.lean` § I: a `Bool` motion whose corner fires and which does not climb). -/
theorem climb_corner : M.Climb → M.Corner :=
  fun ⟨y, b, z, hy, hs, hz, hzb, _⟩ => ⟨y, b, z, hy, hs, hz, hzb⟩

/-- `Statement:` if the motion loops, its corner fires; one way, the converse refuted by
    `ordinalSuccMotion` (`ZeroParadox/DieCannotBe.lean` § XV: a climb, hence a corner, and no loop). -/
theorem loop_corner : M.Loop → M.Corner :=
  fun ⟨y, b, hy, hs, hby, hyb⟩ => ⟨y, b, y, hy, hs, hyb, Ne.symm hby⟩

/-- `Statement:` the corner fires iff a landing `y` steps to some `b` that is not a landing and
    `up b` is defined; both directions. `Reading:` the corner is a crossing of the joint: OVER
    leaves the set of landings and UP sends `b` to a landing (`up_idem`), `y` itself in a loop and
    another landing in a climb. -/
theorem corner_iff_crossing :
    M.Corner ↔ ∃ y b z, M.IsLanding y ∧ M.step y b ∧ ¬ M.IsLanding b ∧ z ∈ M.up b := by
  constructor
  · rintro ⟨y, b, z, hy, hs, hz, hzb⟩
    exact ⟨y, b, z, hy, hs, fun hb => hzb (Part.mem_unique hz hb), hz⟩
  · rintro ⟨y, b, z, hy, hs, hb, hz⟩
    exact ⟨y, b, z, hy, hs, hz, fun e => hb (e ▸ M.up_idem b z hz)⟩

-- The `DecidableEq` binder is kept in the type on purpose: `corner_iff_loop_or_climb_classical`
-- below is the same statement without it, and the PurityCheck prints both footprints.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, the corner fires iff the motion loops or climbs; both
    directions. The two are not exclusive (`ZeroParadox/DieCannotBe.lean` § I, the `Fin 4` example). -/
theorem corner_iff_loop_or_climb [DecidableEq α] : M.Corner ↔ M.Loop ∨ M.Climb := by
  refine ⟨fun ⟨y, b, z, hy, hs, hz, hzb⟩ => ?_, fun h => h.elim M.loop_corner M.climb_corner⟩
  by_cases hzy : z = y
  · subst hzy
    exact Or.inl ⟨z, b, hy, hs, fun e => hzb e.symm, hz⟩
  · exact Or.inr ⟨y, b, z, hy, hs, hz, hzb, hzy⟩

/-- `Statement:` the same with no `DecidableEq` binder, proved with `classical`. -/
theorem corner_iff_loop_or_climb_classical : M.Corner ↔ M.Loop ∨ M.Climb := by
  classical
  exact M.corner_iff_loop_or_climb

/-- `Statement:` if, on every motion on every `β : Type`, a corner gives a loop or a climb, excluded
    middle holds; one way. The reduction runs on `Option Prop`: UP the identity on `some _` and
    `none ↦ some p`, one step `some True → none`; a loop there gives `p`, a climb gives `¬ p`. -/
theorem em_of_corner_loop_or_climb
    (H : ∀ (β : Type) (M : Motion β), M.Corner → M.Loop ∨ M.Climb) : ∀ p : Prop, p ∨ ¬ p := by
  intro p
  let u : Option Prop → Part (Option Prop) := fun x => match x with
    | none => Part.some (some p)
    | some q => Part.some (some q)
  have hu : ∀ x y, y ∈ u x → y ∈ u y := by
    intro x y h
    cases x with
    | none => rw [Part.mem_some_iff.1 h]; exact Part.mem_some _
    | some q => rw [Part.mem_some_iff.1 h]; exact Part.mem_some _
  let N : Motion (Option Prop) := ⟨u, hu, fun a b => a = some True ∧ b = none⟩
  have hc : N.Corner := ⟨some True, none, some p, Part.mem_some _, ⟨rfl, rfl⟩, Part.mem_some _,
    fun h => by cases h⟩
  rcases H _ N hc with ⟨y, b, _, ⟨rfl, rfl⟩, _, hyb⟩ | ⟨y, b, z, _, ⟨rfl, rfl⟩, hz, _, hzy⟩
  · have e : some True = some p := Part.mem_some_iff.1 hyb
    exact Or.inl ((Option.some_inj.1 e) ▸ trivial)
  · have e : z = some p := Part.mem_some_iff.1 hz
    subst e
    exact Or.inr fun hp => hzy (by rw [eq_true hp])

/-- `Statement:` with no binder, if the corner fires, it is not the case that the motion neither
    loops nor climbs. -/
theorem not_not_loop_or_climb_of_corner (h : M.Corner) : ¬¬ (M.Loop ∨ M.Climb) := by
  obtain ⟨y, b, z, hy, hs, hz, hzb⟩ := h
  intro hn
  refine hn (Or.inr ⟨y, b, z, hy, hs, hz, hzb, fun hzy => hn (Or.inl ?_)⟩)
  subst hzy
  exact ⟨z, b, hy, hs, fun e => hzb e.symm, hz⟩

/-- `Statement:` if, on every motion on `Bool`, `¬¬ Corner` gives `Corner`, excluded middle holds;
    one way. The reduction runs on `ofTotal (fun _ => false) _ (fun _ _ => q)`, whose corner fires
    iff `q`, at `q := p ∨ ¬ p`. -/
theorem em_of_dne_corner (H : ∀ M : Motion Bool, ¬¬ M.Corner → M.Corner) :
    ∀ p : Prop, p ∨ ¬ p := by
  have key : ∀ q : Prop,
      (ofTotal (fun _ : Bool => false) (fun _ => rfl) (fun _ _ => q)).Corner ↔ q := fun q =>
    ⟨fun ⟨_, _, _, _, hs, _, _⟩ => hs,
     fun hq => ⟨false, true, false, Part.mem_some _, hq, Part.mem_some _, by decide⟩⟩
  intro p
  exact (key _).1 (H _ fun n => n ((key _).2 (Or.inr fun hp => n ((key _).2 (Or.inl hp)))))

/-- `Statement:` on every motion, `¬¬ Corner` gives `Corner`, proved with `Classical.byContradiction`. -/
theorem corner_of_not_not_classical : ¬¬ M.Corner → M.Corner :=
  fun h => Classical.byContradiction h

/-- `Statement:` if the corner fires, OVER exists from some landing; one way. -/
theorem corner_overAtLanding : M.Corner → M.OverAtLanding :=
  fun ⟨y, b, _, hy, hs, _, _⟩ => ⟨y, b, hy, hs⟩

/-- `Statement:` a corner gives a step between two distinct points; that the step starts at a landing
    is `corner_leavesAt`. -/
theorem corner_step_moves : M.Corner → ∃ y b, M.step y b ∧ b ≠ y :=
  fun ⟨y, b, _, hy, hs, hz, hzb⟩ =>
    ⟨y, b, hs, fun hb => hzb (by rw [hb] at hz ⊢; exact Part.mem_unique hz hy)⟩

/-- `Statement:` a climb gives three pairwise distinct points. -/
theorem climb_three : M.Climb → ∃ y b z : α, y ≠ b ∧ b ≠ z ∧ z ≠ y :=
  fun ⟨y, b, z, hy, _, hz, hzb, hzy⟩ =>
    ⟨y, b, z, fun hyb => hzy (by rw [← hyb] at hz; exact Part.mem_unique hz hy),
      Ne.symm hzb, hzy⟩

/-- `Statement:` a run OVER, UP, OVER (a landing `y` steps to `b`, `up b = z ≠ b`, `z` steps to `c`)
    gives a corner and an elbow. -/
theorem corner_elbow_of_over_up_over {y b z c : α} (hy : M.IsLanding y) (hs : M.step y b)
    (hz : z ∈ M.up b) (hzb : z ≠ b) (hc : M.step z c) : M.Corner ∧ M.Elbow :=
  ⟨⟨y, b, z, hy, hs, hz, hzb⟩, ⟨b, z, c, hz, hzb, hc⟩⟩

/-- `Statement:` a run UP, OVER, UP (`up x = y ≠ x`, `y` steps to `b`, `up b = z ≠ b`) gives a
    corner and an elbow; `y` is a landing by `up_idem`. -/
theorem corner_elbow_of_up_over_up {x y b z : α} (hy : y ∈ M.up x) (hyx : y ≠ x)
    (hs : M.step y b) (hz : z ∈ M.up b) (hzb : z ≠ b) : M.Corner ∧ M.Elbow :=
  ⟨⟨y, b, z, M.up_idem x y hy, hs, hz, hzb⟩, ⟨x, y, b, hy, hyx, hs⟩⟩

end Motion

/-! ### § IV. The smallest step, derived -/

/-- `Statement:` the reachability preorder of a relation: `a ≤ b` iff `b` is reachable from `a`
    in zero or more steps (`Relation.ReflTransGen`). -/
@[reducible] def reachPreorder {α : Type u} (R : α → α → Prop) : Preorder α where
  le := Relation.ReflTransGen R
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- `Statement:` if `b` is the only `R`-successor of `y` and `b` does not reach `y`, then
    `y ⋖ b` in the reachability preorder. One way: the index records the converse's non-member. -/
theorem unique_succ_covBy {α : Type u} (R : α → α → Prop) {y b : α} (hR : R y b)
    (huniq : ∀ c, R y c → c = b) (hback : ¬ Relation.ReflTransGen R b y) :
    @CovBy α (reachPreorder R).toLT y b := by
  letI := reachPreorder R
  -- the head case of `ReflTransGen`, by induction: Mathlib's `cases_head` carries choice
  have head : ∀ {c}, Relation.ReflTransGen R y c →
      c = y ∨ ∃ d, R y d ∧ Relation.ReflTransGen R d c := by
    intro c h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases ih with h | ⟨d, hd, hdb⟩
      · exact Or.inr ⟨_, h ▸ hbc, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨d, hd, hdb.tail hbc⟩
  refine ⟨⟨Relation.ReflTransGen.single hR, hback⟩, fun c hyc hcb => ?_⟩
  rcases head hyc.1 with h | ⟨d, hd, hdc⟩
  · exact hyc.2 (h ▸ Relation.ReflTransGen.refl)
  · exact hcb.2 (huniq d hd ▸ hdc)

/-! ### § V. Order premises -/

section OrderPremises

variable (α : Type u) [PartialOrder α] [OrderBot α]

/-- `Statement:` ⊥ of `α` has a cover. -/
def BotCovered : Prop := ∃ a : α, ⊥ ⋖ a

/-- `Statement:` some `a` above ⊥ of `α` has `[⊥, a] = {⊥, a}`. -/
def BotIntervalTwo : Prop := ∃ a : α, ⊥ < a ∧ ∀ c, c ≤ a → c = ⊥ ∨ c = a

/-- `Statement:` every non-maximal point of `α` has a cover. -/
def EveryStepCovered : Prop := ∀ x : α, ¬ IsMax x → ∃ b, x ⋖ b

/-- `Statement:` ⊥ of `α` has at most one cover. -/
def UniqueBotCover : Prop := ∀ a b : α, ⊥ ⋖ a → ⊥ ⋖ b → a = b

variable {α}

/-- `Statement:` if some first interval of `α` has two points, ⊥ of `α` has a cover; the converse is
    `botCovered_botIntervalTwo`, given `DecidableEq α`. -/
theorem botIntervalTwo_botCovered : BotIntervalTwo α → BotCovered α :=
  fun ⟨a, h, h2⟩ => ⟨a, covBy_of_eq_or_eq h fun c _ => h2 c⟩

-- The `DecidableEq` binder is kept in the type on purpose: `botCovered_botIntervalTwo_classical`
-- below is the same direction without it, and the PurityCheck prints both footprints.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, a cover of ⊥ of `α` gives a two-point first interval. -/
theorem botCovered_botIntervalTwo [DecidableEq α] : BotCovered α → BotIntervalTwo α :=
  fun ⟨a, h⟩ => ⟨a, h.lt, fun c hc =>
    if hca : c = a then Or.inr hca else
      if hcb : c = ⊥ then Or.inl hcb else
        absurd (lt_of_le_of_ne hc hca) (h.2 (lt_of_le_of_ne bot_le (Ne.symm hcb)))⟩

/-- `Statement:` the same direction with no `DecidableEq` binder, proved with `classical`. -/
theorem botCovered_botIntervalTwo_classical : BotCovered α → BotIntervalTwo α := by
  classical
  exact botCovered_botIntervalTwo

/-- `Statement:` if a cover of ⊥ gives a two-point first interval in every partial order with a
    least element on a `Type`, weak excluded middle holds; the reduction runs at `Prop`, below the
    witness `a`, at `p ∧ a`. -/
theorem wem_of_botCovered_botIntervalTwo
    (h : ∀ (β : Type) [PartialOrder β] [OrderBot β], BotCovered β → BotIntervalTwo β) :
    ∀ p : Prop, ¬ p ∨ ¬ ¬ p := by
  intro p
  have hcov : BotCovered Prop :=
    ⟨True, ⟨⟨fun h => h.elim, fun h => h trivial⟩, fun c h1 h2 => h1.2 fun hc => h2.2 fun _ => hc⟩⟩
  obtain ⟨a, hlt, h2⟩ := h Prop hcov
  rcases h2 (p ∧ a) (fun h => h.2) with e | e
  · exact Or.inl fun hp => hlt.2 fun ha => by
      have hpa : p ∧ a := ⟨hp, ha⟩
      rw [e] at hpa
      exact hpa
  · exact Or.inr fun hnp => hlt.2 fun ha => by
      have hpa : p ∧ a := by rw [e]; exact ha
      exact hnp hpa.1

/-- `Statement:` if every non-maximal point of `α` has a cover and some point is not ⊥ of `α`, then
    ⊥ of `α` has a cover; one way. -/
theorem everyStepCovered_botCovered (h : EveryStepCovered α) (hne : ∃ a : α, a ≠ ⊥) :
    BotCovered α :=
  let ⟨_, ha⟩ := hne
  h ⊥ fun hm => ha (le_bot_iff.mp (hm bot_le))

omit [OrderBot α] in
/-- `Statement:` if `α` is finite, every non-maximal point of `α` has a cover; through Mathlib's
    `instIsStronglyAtomicOfWellFoundedLT` (`Mathlib/Order/Atoms.lean`), reached by
    `Finite.to_wellFoundedLT`. -/
theorem everyStepCovered_of_finite [Finite α] : EveryStepCovered α := fun x hx => by
  obtain ⟨b, hb⟩ := not_isMax_iff.1 hx
  obtain ⟨c, hc, -⟩ := exists_covBy_le_of_lt hb
  exact ⟨c, hc⟩

/-- `Statement:` if `α` is finite and some point is not ⊥ of `α`, then ⊥ of `α` has a cover; one way. -/
theorem botCovered_of_finite [Finite α] (hne : ∃ a : α, a ≠ ⊥) : BotCovered α :=
  everyStepCovered_botCovered everyStepCovered_of_finite hne

end OrderPremises

/-! ### § VI. Stages and their shared closure -/

namespace Motion

variable {α : Type u} (M : Motion α)

/-- `Statement:` UP is unchanged along a step: `step a b` gives `up a = up b`. -/
def UpStepInvariant : Prop := ∀ a b, M.step a b → M.up a = M.up b

/-- `Statement:` `s` is a run: each stage steps to the next. -/
def IsRun (s : ℕ → α) : Prop := ∀ n, M.step (s n) (s (n + 1))

/-- `Statement:` the stage/closure shape: no point of `S` is a landing, and UP sends every point of
    `S` to the one value `c`, which may be undefined. -/
def StageClosure (S : Set α) (c : Part α) : Prop :=
  ∀ s ∈ S, ¬ M.IsLanding s ∧ M.up s = c

variable {M}

/-- `Statement:` with UP unchanged along steps, UP is constant along a run. -/
theorem up_run_const (h : M.UpStepInvariant) {s : ℕ → α} (hs : M.IsRun s) (n : ℕ) :
    M.up (s n) = M.up (s 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _ _ (hs n)).symm.trans ih

/-- `Statement:` with UP unchanged along steps, a run with no landing among its stages has the
    stage/closure shape, with closure `up (s 0)`. -/
theorem stageClosure_of_run (h : M.UpStepInvariant) {s : ℕ → α} (hs : M.IsRun s)
    (hint : ∀ n, ¬ M.IsLanding (s n)) : M.StageClosure (Set.range s) (M.up (s 0)) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨hint n, up_run_const h hs n⟩

/-- `Statement:` over a nonempty stage set, a defined closure is a landing. -/
theorem StageClosure.isLanding_of_mem {S : Set α} {c : Part α} (h : M.StageClosure S c)
    (hne : S.Nonempty) {y : α} (hy : y ∈ c) : M.IsLanding y := by
  obtain ⟨s, hs⟩ := hne
  have hys : y ∈ M.up s := (h s hs).2 ▸ hy
  exact M.up_idem s y hys

/-- `Statement:` over a nonempty stage set, a defined closure is not one of the stages. -/
theorem StageClosure.not_mem_of_mem {S : Set α} {c : Part α} (h : M.StageClosure S c)
    (hne : S.Nonempty) {y : α} (hy : y ∈ c) : y ∉ S :=
  fun hyS => (h y hyS).1 (h.isLanding_of_mem hne hy)

/-- `Statement:` a nonempty stage set has at most one closure. -/
theorem StageClosure.unique {S : Set α} {c d : Part α} (h₁ : M.StageClosure S c)
    (h₂ : M.StageClosure S d) (hne : S.Nonempty) : c = d := by
  obtain ⟨s, hs⟩ := hne
  exact (h₁ s hs).2.symm.trans (h₂ s hs).2

variable (M)

/-- `Statement:` every run with no landing among its stages closes at `up` of its first stage. -/
def RunsClose : Prop :=
  ∀ s : ℕ → α, M.IsRun s → (∀ n, ¬ M.IsLanding (s n)) → M.StageClosure (Set.range s) (M.up (s 0))

/-- `Statement:` the run form of the shape: `s` is a run, and its stages close at `c`. -/
def RunClosure (s : ℕ → α) (c : Part α) : Prop := M.IsRun s ∧ M.StageClosure (Set.range s) c

variable {M}

/-- `Statement:` UP unchanged along steps gives `RunsClose`; one way. -/
theorem runsClose_of_upStepInvariant (h : M.UpStepInvariant) : M.RunsClose :=
  fun _ hs hint => stageClosure_of_run h hs hint

/-- `Statement:` the run form gives the set form on the run's range; one way. -/
theorem RunClosure.stageClosure {s : ℕ → α} {c : Part α} (h : M.RunClosure s c) :
    M.StageClosure (Set.range s) c := h.2

/-- `Statement:` if no stage of `s` is a landing and `up (s n) ≠ up (s 0)` for some `n`, the carrier
    has three pairwise distinct points. `Reading:` the proof's witnesses are `s n`, `s 0`, and a value
    of UP at one of them. -/
theorem three_of_not_runClose {s : ℕ → α} (hint : ∀ n, ¬ M.IsLanding (s n)) {n : ℕ}
    (hne : M.up (s n) ≠ M.up (s 0)) : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hab : s n ≠ s 0 := fun e => hne (e ▸ rfl)
  have nl : ∀ {x y : α}, y ∈ M.up x → ¬ M.IsLanding x → y ≠ x :=
    fun hy hx e => hx (e ▸ M.up_idem _ _ hy)
  by_cases h1 : (M.up (s n)).Dom
  · refine ⟨s n, s 0, (M.up (s n)).get h1, hab, fun e => hint 0 (e ▸ M.up_idem _ _ (Part.get_mem h1)),
      (nl (Part.get_mem h1) (hint n)).symm⟩
  · by_cases h0 : (M.up (s 0)).Dom
    · exact ⟨s n, s 0, (M.up (s 0)).get h0, hab, (nl (Part.get_mem h0) (hint 0)).symm,
        fun e => hint n (e ▸ M.up_idem _ _ (Part.get_mem h0))⟩
    · exact absurd ((Part.eq_none_iff'.2 h1).trans (Part.eq_none_iff'.2 h0).symm) hne

/-- `Statement:` with UP total, the same hypotheses give four pairwise distinct points. `Reading:`
    the proof's witnesses are `s n`, `s 0`, and the two UP values. -/
theorem four_of_not_runClose (ht : M.UpTotal) {s : ℕ → α} (hint : ∀ n, ¬ M.IsLanding (s n))
    {n : ℕ} (hne : M.up (s n) ≠ M.up (s 0)) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hy : (M.up (s n)).get (ht _) ∈ M.up (s n) := Part.get_mem _
  have hz : (M.up (s 0)).get (ht _) ∈ M.up (s 0) := Part.get_mem _
  have hyl := M.up_idem _ _ hy
  have hzl := M.up_idem _ _ hz
  refine ⟨s n, s 0, _, _, fun e => hne (e ▸ rfl), fun e => hint n (e ▸ hyl),
    fun e => hint n (e ▸ hzl), fun e => hint 0 (e ▸ hyl), fun e => hint 0 (e ▸ hzl), fun e => hne ?_⟩
  rw [Part.eq_some_iff.2 hy, Part.eq_some_iff.2 hz, e]

/-- `Statement:` if `three_of_not_runClose` holds for every motion on every `α : Type`, excluded
    middle holds; the reduction gives `¬¬ q → q` on `Bool ⊕ PLift q`, where UP at `inl false` is
    defined exactly when `q` holds. -/
theorem em_of_three_of_not_runClose
    (h : ∀ (α : Type) (M : Motion α) (s : ℕ → α), (∀ n, ¬ M.IsLanding (s n)) → ∀ n : ℕ,
      M.up (s n) ≠ M.up (s 0) → ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    ∀ p : Prop, p ∨ ¬ p := by
  have dne : ∀ q : Prop, ¬ ¬ q → q := by
    intro q hnn
    let u : Sum Bool (PLift q) → Part (Sum Bool (PLift q)) := fun x => match x with
      | Sum.inl false => ⟨q, fun h => Sum.inr ⟨h⟩⟩
      | Sum.inl true => Part.none
      | Sum.inr h => Part.some (Sum.inr h)
    have hu : ∀ x y, y ∈ u x → y ∈ u y := by
      intro x y hy
      match x, hy with
      | Sum.inl false, ⟨_, e⟩ => subst e; exact Part.mem_some _
      | Sum.inl true, ⟨h, _⟩ => exact h.elim
      | Sum.inr _, hy => rw [Part.mem_some_iff.1 hy]; exact Part.mem_some _
    let M : Motion (Sum Bool (PLift q)) := ⟨u, hu, fun _ _ => True⟩
    let s : ℕ → Sum Bool (PLift q) := fun n => match n with
      | 0 => Sum.inl false
      | _ + 1 => Sum.inl true
    have hint : ∀ n, ¬ M.IsLanding (s n) := by
      intro n hl
      match n, hl with
      | 0, ⟨_, e⟩ => cases e
      | _ + 1, ⟨h, _⟩ => exact h.elim
    have hne : M.up (s 1) ≠ M.up (s 0) := fun e => hnn fun hq => by
      have hd : (M.up (s 1)).Dom := e ▸ (show (M.up (s 0)).Dom from hq)
      exact hd.elim
    obtain ⟨a, b, c, hab, hbc, hac⟩ := h _ M s hint 1 hne
    match a, b, c, hab, hbc, hac with
    | Sum.inr h, _, _, _, _, _ => exact h.down
    | _, Sum.inr h, _, _, _, _ => exact h.down
    | _, _, Sum.inr h, _, _, _ => exact h.down
    | Sum.inl x, Sum.inl y, Sum.inl z, hab, hbc, hac =>
      exfalso
      cases x <;> cases y <;> cases z <;>
        first | exact hab rfl | exact hbc rfl | exact hac rfl
  exact fun p => dne _ fun hn => hn (Or.inr fun hp => hn (Or.inl hp))

/-! ### § VII. The registration switch: is closure-definedness data? -/

variable (M)

/-- `Statement:` some COMPUTABLE `Bool` test decides, at every point, whether `up` is defined. -/
def RegisteredComputable [Primcodable α] : Prop :=
  ∃ d : α → Bool, Computable d ∧ ∀ a, d a = true ↔ (M.up a).Dom

/-- `Statement:` a decision of whether `up` is defined, at every point, exists as data. -/
def RegisteredDecidable : Prop := Nonempty (∀ a, Decidable (M.up a).Dom)

variable {M}

/-- `Statement:` a motion presented by an `Option`-valued UP, through `Part.ofOption`. -/
def ofOption (u : α → Option α) (hu : ∀ x y, y ∈ u x → y ∈ u y) (s : α → α → Prop) : Motion α where
  up x := Part.ofOption (u x)
  up_idem x y h := by
    rw [Part.mem_ofOption] at h ⊢
    exact hu x y h
  step := s

/-- `Statement:` a total motion has a decision of definedness. -/
theorem registeredDecidable_of_upTotal (h : M.UpTotal) : M.RegisteredDecidable :=
  ⟨fun a => isTrue (h a)⟩

/-- `Statement:` an `Option`-presented motion has a decision of definedness. -/
theorem ofOption_registeredDecidable (u : α → Option α) (hu : ∀ x y, y ∈ u x → y ∈ u y)
    (s : α → α → Prop) : (ofOption u hu s).RegisteredDecidable :=
  ⟨fun a => Part.ofOptionDecidable (u a)⟩

/-- `Statement:` a computable test gives a decision of definedness; one way. -/
theorem registeredDecidable_of_registeredComputable [Primcodable α]
    (h : M.RegisteredComputable) : M.RegisteredDecidable := by
  obtain ⟨d, -, hd⟩ := h
  exact ⟨fun a => decidable_of_iff _ (hd a)⟩

/-- `Statement:` classically every motion has a decision of definedness. -/
theorem registeredDecidable_of_classical : M.RegisteredDecidable := by
  classical
  exact ⟨fun _ => inferInstance⟩

/-- `Statement:` if every motion on every `β : Type` has a decision of definedness, excluded middle
    holds; the reduction runs on `Unit`, with UP defined exactly where `p` holds. -/
theorem em_of_registeredDecidable (h : ∀ (β : Type) (M : Motion β), M.RegisteredDecidable) :
    ∀ p : Prop, p ∨ ¬ p := by
  intro p
  obtain ⟨d⟩ := h Unit ⟨fun _ => Part.mk p (fun _ => ()), fun _ _ hy => hy, fun _ _ => False⟩
  exact match d () with
    | isTrue hp => Or.inl hp
    | isFalse hn => Or.inr hn

/-- `Statement:` a total motion on a `Primcodable` carrier has a computable test. -/
theorem registeredComputable_of_upTotal [Primcodable α] (h : M.UpTotal) :
    M.RegisteredComputable :=
  ⟨fun _ => true, Computable.const true, fun a => ⟨fun _ => h a, fun _ => rfl⟩⟩

/-- `Statement:` an `Option`-presented motion with a computable UP has a computable test. -/
theorem ofOption_registeredComputable [Primcodable α] (u : α → Option α) (hu : ∀ x y, y ∈ u x → y ∈ u y)
    (s : α → α → Prop) (hc : Computable u) : (ofOption u hu s).RegisteredComputable :=
  ⟨fun a => (u a).isSome, Primrec.option_isSome.to_comp.comp hc,
    fun _ => (Part.ofOption_dom _).symm⟩

/-! ### § VIII. The OVER leg's WHICH: selection -/

variable (M)

/-- `Statement:` at every point with a successor, a successor is chosen, as data. -/
def SelectedData : Prop := Nonempty (∀ a, (∃ b, M.step a b) → {b // M.step a b})

/-- `Statement:` one map `f` has `step a (f a)` at every point `a` with a successor. -/
def SelectedTotal : Prop := ∃ f : α → α, ∀ a, (∃ b, M.step a b) → M.step a (f a)

variable {M}

/-- `Statement:` a total selector gives a data selector; one way. -/
theorem selectedData_of_selectedTotal (h : M.SelectedTotal) : M.SelectedData :=
  let ⟨f, hf⟩ := h
  ⟨fun a ha => ⟨f a, hf a ha⟩⟩

/-- `Statement:` a data selector, with a decision at every point of whether a successor exists,
    gives a total selector. -/
theorem selectedTotal_of_selectedData (hd : ∀ a, Decidable (∃ b, M.step a b))
    (h : M.SelectedData) : M.SelectedTotal := by
  obtain ⟨g⟩ := h
  refine ⟨fun a => @dite _ (∃ b, M.step a b) (hd a) (fun ha => (g a ha).1) (fun _ => a),
    fun a ha => ?_⟩
  show M.step a (@dite _ _ (hd a) _ _)
  rw [dif_pos ha]
  exact (g a ha).2

/-- `Statement:` classically every motion has a total selector. -/
theorem selectedTotal_of_classical : M.SelectedTotal := by
  classical
  exact selectedTotal_of_selectedData (fun _ => inferInstance)
    ⟨fun _ ha => ⟨Classical.choose ha, Classical.choose_spec ha⟩⟩

/-- `Statement:` if every motion on every `β : Type` has a data selector, excluded middle holds; the
    reduction runs on `(Bool → Prop) × Bool`, with OVER `(S, _) → (S, b)` when `S b`, at the pair
    `b = true ∨ p`, `b = false ∨ p`. -/
theorem em_of_selectedData (h : ∀ (β : Type) (M : Motion β), M.SelectedData) :
    ∀ p : Prop, p ∨ ¬ p := by
  intro p
  obtain ⟨g⟩ := h _ (ofTotal id (fun _ => rfl)
    (fun x y : (Bool → Prop) × Bool => y.1 = x.1 ∧ x.1 y.2))
  let pick : ∀ S : Bool → Prop, (∃ b, S b) → Bool := fun S hS =>
    (g (S, true) (hS.elim fun b hb => ⟨(S, b), rfl, hb⟩)).1.2
  have spec : ∀ (S : Bool → Prop) (hS : ∃ b, S b), S (pick S hS) := fun S hS =>
    (g (S, true) (hS.elim fun b hb => ⟨(S, b), rfl, hb⟩)).2.2
  have cong : ∀ (X Y : Bool → Prop) hX hY, X = Y → pick X hX = pick Y hY := by
    intro X Y hX hY e; subst e; rfl
  rcases spec (fun b => b = true ∨ p) ⟨true, Or.inl rfl⟩ with h1 | h1
  · rcases spec (fun b => b = false ∨ p) ⟨false, Or.inl rfl⟩ with h2 | h2
    · exact Or.inr fun hp => absurd (h1.symm.trans ((cong _ _ ⟨true, Or.inl rfl⟩
        ⟨false, Or.inl rfl⟩ (funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩)).trans
        h2)) (by decide)
    · exact Or.inl h2
  · exact Or.inl h1

/-- `Statement:` if every motion on `ℕ` with a `Bool`-valued step (`step a b ↔ r a b = true`) has a total
    selector, then every `r : ℕ → Bool` takes the value `true` somewhere or is `false` everywhere (the
    limited principle of omniscience); one way. The reduction reads the selector at `0` of the step
    `r a b = r b`. `Reading:` a total selector gives each row of the step a putative root, the
    pointwise content of Escardó's selection function (Def 2.1, p. 3, preprint of JSL 78(3) (2013);
    there a functional, here an existence per step, with `true` and `false` exchanged), and the
    reduction is the argument of his Lemma 2.2 (p. 3) at X = ℕ. -/
theorem lpo_of_selectedTotal_nat_boolStep
    (h : ∀ r : ℕ → ℕ → Bool, (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).SelectedTotal) :
    ∀ r : ℕ → Bool, (∃ n, r n = true) ∨ ∀ n, r n = false := by
  intro r
  obtain ⟨f, hf⟩ := h (fun _ b => r b)
  cases hr : r (f 0)
  · exact Or.inr fun n => by
      cases hn : r n
      · rfl
      · exact absurd (show r (f 0) = true from hf 0 ⟨n, hn⟩) (by rw [hr]; decide)
  · exact Or.inl ⟨f 0, hr⟩

/-- `Statement:` a step given by a function `f` (`step a b ↔ b = f a`) has the total selector `f`. -/
theorem selectedTotal_of_fun (f : α → α) (h : ∀ a b, M.step a b ↔ b = f a) : M.SelectedTotal :=
  ⟨f, fun a _ => (h a (f a)).2 rfl⟩

/-- `Statement:` a step given by an `Option`-valued `f` (`step a b ↔ f a = some b`) has the total
    selector `a ↦ (f a).getD a`. -/
theorem selectedTotal_of_option (f : α → Option α) (h : ∀ a b, M.step a b ↔ f a = some b) :
    M.SelectedTotal := by
  refine ⟨fun a => (f a).getD a, fun a ⟨b, hb⟩ => ?_⟩
  have hb' := (h a b).1 hb
  rw [h]
  show f a = some ((f a).getD a)
  rw [hb']
  rfl

/-- `Statement:` if `α` has points `u ≠ v` and a `Bool` test `t` with `t b = true ↔ b = u`, and every
    `Prop`-valued step on `α` has a total selector, weak excluded middle holds; the reduction reads
    the selector at `u` of the step to `u` when `p` and to `v` when `¬ p`. -/
theorem wem_of_selectedTotal_propStep (u v : α) (huv : u ≠ v) (t : α → Bool)
    (ht : ∀ b, t b = true ↔ b = u)
    (H : ∀ s : α → α → Prop, (ofTotal id (fun _ => rfl) s).SelectedTotal) :
    ∀ p : Prop, ¬ p ∨ ¬ ¬ p := by
  intro p
  obtain ⟨f, hf⟩ := H (fun _ b => (b = u ∧ p) ∨ (b = v ∧ ¬ p))
  cases hfu : t (f u) with
  | true =>
    have e := (ht _).1 hfu
    refine Or.inr fun hnp => ?_
    rcases hf u ⟨v, Or.inr ⟨rfl, hnp⟩⟩ with ⟨_, hp⟩ | ⟨hv, _⟩
    · exact hnp hp
    · exact huv (e.symm.trans hv)
  | false =>
    refine Or.inl fun hp => ?_
    rcases hf u ⟨u, Or.inl ⟨rfl, hp⟩⟩ with ⟨hu, _⟩ | ⟨_, hnp⟩
    · rw [(ht _).2 hu] at hfu; cases hfu
    · exact hnp hp

/-! ### § IX. The OVER leg's WHETHER: what OVER does at a point -/

variable (M)

/-- `Statement:` no step leaves `y`. `Reading:` a normal form (irreducible) in the abstract-reduction-system reading (Waldmann, Automated Reasoning lecture notes (2011), p. 2, citing Baader–Nipkow ch. 2). -/
def NoStepAt (y : α) : Prop := ∀ b, ¬ M.step y b

/-- `Statement:` `y` steps to itself and to nothing else. -/
def SelfOnlyAt (y : α) : Prop := M.step y y ∧ ∀ b, M.step y b → b = y

/-- `Statement:` `y` steps to some point other than `y`. -/
def LeavesAt (y : α) : Prop := ∃ b, M.step y b ∧ b ≠ y

/-- `Statement:` at `y`, no step, or a step to itself only, or a step elsewhere. -/
def OverTrichotomy (y : α) : Prop := M.NoStepAt y ∨ M.SelfOnlyAt y ∨ M.LeavesAt y

variable {M}

-- The `DecidableEq` binder is kept in the type on purpose: the proof cases on `decEq`, and the
-- PurityCheck prints the footprint that binder buys.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, a step given by an `Option`-valued `f` meets the
    trichotomy at every point. -/
theorem overTrichotomy_of_option [DecidableEq α] (f : α → Option α)
    (h : ∀ a b, M.step a b ↔ f a = some b) (y : α) : M.OverTrichotomy y := by
  cases hf : f y with
  | none => exact Or.inl fun b hb => by rw [h, hf] at hb; cases hb
  | some b =>
    cases decEq b y with -- [ZP port] Lean 4.35: rcases on `Decidable` no longer binds names
    | isFalse hne => exact Or.inr (Or.inr ⟨b, (h y b).2 hf, hne⟩)
    | isTrue heq =>
      subst heq
      exact Or.inr (Or.inl ⟨(h _ _).2 hf,
        fun c hc => (Option.some_injective _ (hf.symm.trans ((h _ c).1 hc))).symm⟩)

/-- `Statement:` if the trichotomy holds at every point of every motion on `ℕ` with a `Bool`-valued
    step (`step a b ↔ r a b = true`), then every `r : ℕ → Bool` takes the value `true` somewhere or is
    `false` everywhere (the limited principle of omniscience); one way. `Reading:` `ℕ` has decidable
    equality, so what the uniform form costs here is the search over the carrier. -/
theorem lpo_of_trichotomy_nat_boolStep
    (H : ∀ r : ℕ → ℕ → Bool, ∀ y,
      (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y) :
    ∀ r : ℕ → Bool, (∃ n, r n = true) ∨ ∀ n, r n = false := by
  intro r
  rcases H (fun _ b => r b) 0 with h | ⟨hs, _⟩ | ⟨b, hb, _⟩
  · exact Or.inr fun n => by
      cases hn : r n
      · rfl
      · exact absurd hn (h n)
  · exact Or.inl ⟨0, hs⟩
  · exact Or.inl ⟨b, hb⟩

/-- `Statement:` if, at a point `y` of `α`, the trichotomy holds for every `Prop`-valued step on `α`,
    excluded middle holds; the reduction reads the step `a ↦ {b | p ∧ b = y}` at `y`. -/
theorem em_of_trichotomy_propStep (y : α)
    (H : ∀ s : α → α → Prop, (ofTotal id (fun _ => rfl) s).OverTrichotomy y) :
    ∀ p : Prop, p ∨ ¬ p := by
  intro p
  rcases H (fun _ b => p ∧ b = y) with h | ⟨⟨hp, _⟩, _⟩ | ⟨b, ⟨_, hb⟩, hne⟩
  · exact Or.inr fun hp => h y ⟨hp, rfl⟩
  · exact Or.inl hp
  · exact absurd hb hne

/-- `Statement:` if excluded middle holds, every motion meets the trichotomy at every point. -/
theorem trichotomy_of_em (em : ∀ p : Prop, p ∨ ¬ p) (M : Motion α) (y : α) :
    M.OverTrichotomy y := by
  rcases em (∃ b, M.step y b ∧ b ≠ y) with h1 | h1
  · exact Or.inr (Or.inr h1)
  · rcases em (M.step y y) with h2 | h2
    · refine Or.inr (Or.inl ⟨h2, fun b hb => ?_⟩)
      rcases em (b = y) with e | e
      · exact e
      · exact absurd ⟨b, hb, e⟩ h1
    · refine Or.inl fun b hb => ?_
      rcases em (b = y) with e | e
      · exact h2 (e ▸ hb)
      · exact h1 ⟨b, hb, e⟩

/-- `Statement:` if `y` has at most one successor and steps to itself, `y` steps to itself only; no
    order is used. `Reading:` the order-free trap beside § XII's order traps. -/
theorem selfOnlyAt_of_step_self {y : α} (hu : ∀ b c, M.step y b → M.step y c → b = c) (hy : M.step y y) :
    M.SelfOnlyAt y :=
  ⟨hy, fun b hb => hu b y hb hy⟩

/-- `Statement:` if the corner fires, some landing steps elsewhere; one way. -/
theorem corner_leavesAt (h : M.Corner) : ∃ y, M.IsLanding y ∧ M.LeavesAt y :=
  let ⟨y, b, _, hy, hs, hz, hzb⟩ := h
  ⟨y, hy, b, hs, fun hb => hzb (by rw [hb] at hz ⊢; exact Part.mem_unique hz hy)⟩

/-! ### § X. OVER run backwards: fan-in and reversal -/

variable (M)

/-- `Statement:` `y` has two distinct predecessors. -/
def FanIn (y : α) : Prop := ∃ a b, a ≠ b ∧ M.step a y ∧ M.step b y

/-- `Statement:` the reversed motion: the same UP, and OVER flipped. -/
def reverse : Motion α := ⟨M.up, M.up_idem, flip M.step⟩

variable {M}

/-- `Statement:` reversal leaves UP unchanged. -/
theorem reverse_up : M.reverse.up = M.up := rfl

/-- `Statement:` reversing twice returns the motion. -/
theorem reverse_reverse : M.reverse.reverse = M := rfl

/-- `Statement:` fan-in at `y` is two distinct successors of `y` in the reversed motion. -/
theorem fanIn_iff_reverse (y : α) :
    M.FanIn y ↔ ∃ a b, a ≠ b ∧ M.reverse.step y a ∧ M.reverse.step y b := Iff.rfl

/-- `Statement:` a step given by a one-to-one function has no fan-in. -/
theorem not_fanIn_of_injective (f : α → α) (hf : Function.Injective f)
    (h : ∀ a b, M.step a b ↔ b = f a) (y : α) : ¬ M.FanIn y :=
  fun ⟨a, b, hab, ha, hb⟩ => hab (hf (((h a y).1 ha).symm.trans ((h b y).1 hb)))

/-- `Statement:` an involution `σ` with `step a b ↔ step (σ b) (σ a)` maps the points with no
    predecessor (`M.reverse.NoStepAt`) one-to-one onto the points with no successor (`NoStepAt`). -/
theorem bijOn_sources_sinks {σ : α → α} (hσ : Function.Involutive σ)
    (hr : ∀ a b, M.step a b ↔ M.step (σ b) (σ a)) :
    Set.BijOn σ {y | M.reverse.NoStepAt y} {y | M.NoStepAt y} := by
  refine ⟨fun y hy b hb => hy (σ b) ?_, hσ.injective.injOn,
    fun z hz => ⟨σ z, fun a ha => hz (σ a) ?_, hσ z⟩⟩
  · show M.step (σ b) y
    have h := (hr (σ b) y).2
    rw [hσ b] at h
    exact h hb
  · have h := (hr a (σ z)).1 ha
    rw [hσ z] at h
    exact h

/-- `Statement:` if OVER is `<` on a preorder with a least element and no maximal element, no
    involution `σ` has `a < b ↔ σ b < σ a`: ⊥ of `α` is a source and no point is a sink
    (`bijOn_sources_sinks`). Well-foundedness is not assumed. -/
theorem not_exists_involution_reverses_lt [Preorder α] [OrderBot α] [NoMaxOrder α] :
    ¬ ∃ σ : α → α, Function.Involutive σ ∧
      ∀ a b, (ofTotal (id : α → α) (fun _ => rfl) (· < ·)).step a b ↔
        (ofTotal (id : α → α) (fun _ => rfl) (· < ·)).step (σ b) (σ a) := by
  rintro ⟨σ, hσ, hr⟩
  have hb := bijOn_sources_sinks hσ hr
  have src : (ofTotal (id : α → α) (fun _ => rfl) (· < ·)).reverse.NoStepAt (⊥ : α) :=
    fun _ ha => not_lt_bot ha
  obtain ⟨c, hc⟩ := exists_gt (σ ⊥)
  exact hb.mapsTo src c hc

/-- `Statement:` a value `z` of `up` is an `up`-preimage of itself. -/
theorem mem_up_self_of_mem_up {x z : α} (h : z ∈ M.up x) : z ∈ M.up z :=
  M.up_idem x z h

/-! ### § XI. A self-map as input: two encodings, and where the corner fires -/

variable (M) in
/-- `Statement:` a point does not both step to itself only and step elsewhere. -/
theorem not_selfOnlyAt_and_leavesAt (y : α) : ¬ (M.SelfOnlyAt y ∧ M.LeavesAt y) :=
  fun ⟨⟨_, hu⟩, ⟨b, hb, hne⟩⟩ => hne (hu b hb)

/-- `Statement:` if `y` steps to itself, `y` steps to itself only, or steps to itself and elsewhere;
    proved by `by_cases`. -/
theorem selfOnlyAt_or_step_self_and_leavesAt {y : α} (hy : M.step y y) :
    M.SelfOnlyAt y ∨ (M.step y y ∧ M.LeavesAt y) := by
  by_cases h : M.LeavesAt y
  · exact Or.inr ⟨hy, h⟩
  · refine Or.inl ⟨hy, fun b hb => ?_⟩
    by_contra hne
    exact h ⟨b, hb, hne⟩

/-- `Statement:` if `y` has at most one successor, `y` does not both step to itself and step
    elsewhere. -/
theorem not_step_self_and_leavesAt_of_subsingleton {y : α}
    (hu : ∀ b c, M.step y b → M.step y c → b = c) : ¬ (M.step y y ∧ M.LeavesAt y) :=
  fun ⟨hy, hl⟩ => not_selfOnlyAt_and_leavesAt M y ⟨selfOnlyAt_of_step_self hu hy, hl⟩

/-- `Statement:` if `y` steps to itself and steps elsewhere, `y` has two distinct successors. -/
theorem two_successors_of_step_self_and_leavesAt {y : α} (h : M.step y y ∧ M.LeavesAt y) :
    ∃ b c, M.step y b ∧ M.step y c ∧ b ≠ c :=
  let ⟨hp, b, hb, hne⟩ := h
  ⟨y, b, hp, hb, hne.symm⟩

/-- `Statement:` if UP is unchanged along steps, the motion does not climb; one way. -/
theorem not_climb_of_upStepInvariant (h : M.UpStepInvariant) : ¬ M.Climb :=
  fun ⟨y, b, _, hy, hs, hz, _, hzy⟩ => hzy (Part.mem_unique (h y b hs ▸ hz) hy)

/-- `Statement:` the motion of a self-map `g`: UP the identity, OVER the graph of `g`.
    `Reading:` every point is a landing, and OVER carries `g` (encoding 1). -/
def ofFun (g : α → α) : Motion α :=
  ofTotal id (fun _ => rfl) (fun x y => y = g x)

/-- `Statement:` in `ofFun g`, `y` steps to itself only iff `g y = y`; both directions. -/
theorem selfOnlyAt_ofFun_iff (g : α → α) (y : α) : (ofFun g).SelfOnlyAt y ↔ g y = y :=
  ⟨fun h => h.1.symm, fun h => ⟨h.symm, fun _ hb => hb.trans h⟩⟩

/-- `Statement:` in `ofFun g`, `y` steps elsewhere iff `g y ≠ y`; both directions. -/
theorem leavesAt_ofFun_iff (g : α → α) (y : α) : (ofFun g).LeavesAt y ↔ g y ≠ y :=
  ⟨fun ⟨_, hb, hne⟩ h => hne (hb.trans h), fun h => ⟨g y, rfl, h⟩⟩

/-- `Statement:` in `ofFun g` no point both steps to itself and steps elsewhere. -/
theorem not_step_self_and_leavesAt_ofFun (g : α → α) (y : α) :
    ¬ ((ofFun g).step y y ∧ (ofFun g).LeavesAt y) :=
  not_step_self_and_leavesAt_of_subsingleton fun _ _ hb hc => hb.trans hc.symm

/-- `Statement:` in `ofFun Not` every proposition steps elsewhere, since `p ≠ ¬ p`. -/
theorem leavesAt_ofFun_not (p : Prop) : (ofFun Not).LeavesAt p :=
  (leavesAt_ofFun_iff Not p).2 fun h => iff_not_self (iff_of_eq h).symm

/-- `Statement:` UP the partial identity on the fixed points of `g`, OVER the graph of `g`.
    `Reading:` the landings carry `g`'s fixed points (encoding 2). -/
def ofFixedPoints (g : α → α) : Motion α where
  up x := ⟨g x = x, fun _ => x⟩
  up_idem x y h := by
    obtain ⟨hx, rfl⟩ := h
    exact ⟨hx, rfl⟩
  step x y := y = g x

/-- `Statement:` in `ofFixedPoints g`, `y` is a landing iff `g y = y`; both directions. -/
theorem isLanding_ofFixedPoints_iff (g : α → α) (y : α) :
    (ofFixedPoints g).IsLanding y ↔ g y = y :=
  ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, rfl⟩⟩

variable (M) in
/-- `Statement:` if OVER is the graph of a function `g` and every landing is a fixed point of `g`,
    the corner does not fire; one way, for any UP. -/
theorem not_corner_of_fun (g : α → α) (hstep : ∀ a b, M.step a b ↔ b = g a)
    (hfix : ∀ y, M.IsLanding y → g y = y) : ¬ M.Corner := by
  rintro ⟨y, b, z, hy, hs, hz, hne⟩
  have hb : b = y := ((hstep y b).1 hs).trans (hfix y hy)
  subst hb
  exact hne (Part.mem_unique hz hy)

/-- `Statement:` the corner of `ofFixedPoints g` does not fire, for every `g`. -/
theorem not_corner_ofFixedPoints (g : α → α) : ¬ (ofFixedPoints g).Corner :=
  not_corner_of_fun _ g (fun _ _ => Iff.rfl) fun y hy => (isLanding_ofFixedPoints_iff g y).1 hy

/-- `Statement:` if `r` is idempotent and `r x = x ↔ g x = x` for every `x`, then the motion with UP
    `r` and OVER the graph of `h` fires the corner iff some fixed point `y` of `g` has `h y` not fixed
    by `g`; both directions. -/
theorem corner_ofTotal_iff (r g h : α → α) (hr : ∀ x, r (r x) = r x)
    (hfix : ∀ x, r x = x ↔ g x = x) :
    (ofTotal r hr (fun a b => b = h a)).Corner ↔ ∃ y, g y = y ∧ g (h y) ≠ h y := by
  constructor
  · rintro ⟨y, b, z, hy, hs, hz, hzb⟩
    have hy' : y = r y := Part.mem_some_iff.1 hy
    have hz' : z = r b := Part.mem_some_iff.1 hz
    have hs' : b = h y := hs
    refine ⟨y, (hfix y).1 hy'.symm, fun hb => hzb ?_⟩
    rw [hz', hs']
    exact (hfix (h y)).2 hb
  · rintro ⟨y, hy, hb⟩
    exact ⟨y, h y, r (h y), Part.mem_some_iff.2 ((hfix y).2 hy).symm, rfl,
      Part.mem_some_iff.2 rfl, fun e => hb ((hfix _).1 e)⟩

/-- `Statement:` the motion of an `Option`-valued map `g`: UP the identity, OVER `g x = some y`. -/
def ofPartialFun (g : α → Option α) : Motion α :=
  ofTotal id (fun _ => rfl) (fun x y => g x = some y)

/-- `Statement:` in `ofPartialFun g`, no step leaves `y` iff `g y = none`; both directions. -/
theorem noStepAt_ofPartialFun_iff (g : α → Option α) (y : α) :
    (ofPartialFun g).NoStepAt y ↔ g y = none := by
  constructor
  · intro h
    cases hy : g y with
    | none => rfl
    | some b => exact absurd hy (h b)
  · intro h b hb
    have hb' : g y = some b := hb
    rw [h] at hb'
    cases hb'

/-- `Statement:` in `ofPartialFun g`, `y` steps to itself only iff `g y = some y`; both directions. -/
theorem selfOnlyAt_ofPartialFun_iff (g : α → Option α) (y : α) :
    (ofPartialFun g).SelfOnlyAt y ↔ g y = some y :=
  ⟨fun h => h.1, fun h => ⟨h, fun b hb => Option.some_injective _ ((hb : g y = some b).symm.trans h)⟩⟩

/-- `Statement:` in `ofPartialFun g`, `y` steps elsewhere iff `g y = some b` with `b ≠ y`; both
    directions. -/
theorem leavesAt_ofPartialFun_iff (g : α → Option α) (y : α) :
    (ofPartialFun g).LeavesAt y ↔ ∃ b, g y = some b ∧ b ≠ y :=
  Iff.rfl

/-- `Statement:` if `g` is one-to-one, the reverse of `ofFun g` has at most one successor at each
    point, and at `y` it has no step iff `y` is not a value of `g`, steps to itself only iff
    `g y = y`, and steps elsewhere iff `g x = y` for some `x ≠ y`. -/
theorem reverse_ofFun_of_injective (g : α → α) (hg : Function.Injective g) (y : α) :
    (∀ a b, (ofFun g).reverse.step y a → (ofFun g).reverse.step y b → a = b) ∧
    ((ofFun g).reverse.NoStepAt y ↔ ∀ x, g x ≠ y) ∧
    ((ofFun g).reverse.SelfOnlyAt y ↔ g y = y) ∧
    ((ofFun g).reverse.LeavesAt y ↔ ∃ x, g x = y ∧ x ≠ y) := by
  refine ⟨fun a b (ha : y = g a) (hb : y = g b) => hg (ha.symm.trans hb), ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · intro h x hx; exact h x hx.symm
  · intro h b (hb : y = g b); exact h b hb.symm
  · intro h; exact h.1.symm
  · intro h; exact ⟨h.symm, fun b (hb : y = g b) => hg (hb.symm.trans h.symm)⟩
  · rintro ⟨b, (hb : y = g b), hne⟩; exact ⟨b, hb.symm, hne⟩
  · rintro ⟨x, hx, hne⟩; exact ⟨x, hx.symm, hne⟩

/-! ### § XII. The pair run backwards, and leg polarity against a carrier order -/

variable (M)

/-- `Statement:` the reversed motion has an elbow iff UP sends some `x` to `y ≠ x` and some step
    ARRIVES at `y`: UP and OVER meet at one point. -/
theorem elbow_reverse_iff :
    M.reverse.Elbow ↔ ∃ x y b, y ∈ M.up x ∧ y ≠ x ∧ M.step b y := Iff.rfl

/-- `Statement:` the reversed motion has a corner iff some `b` steps to a landing `y` and `up b`
    is a point other than `b`: OVER and UP leave one point. -/
theorem corner_reverse_iff :
    M.reverse.Corner ↔ ∃ y b z, M.IsLanding y ∧ M.step b y ∧ z ∈ M.up b ∧ z ≠ b := Iff.rfl

/-- `Statement:` UP raises: every value of `up x` is at or above `x` in the carrier order. -/
def UpRaises [LE α] : Prop := ∀ x y, y ∈ M.up x → x ≤ y

/-- `Statement:` UP lowers: every value of `up x` is at or below `x` in the carrier order. -/
def UpLowers [LE α] : Prop := ∀ x y, y ∈ M.up x → y ≤ x

/-- `Statement:` OVER raises: every step `x → y` has `x ≤ y` in the carrier order. -/
def StepRaises [LE α] : Prop := ∀ x y, M.step x y → x ≤ y

/-- `Statement:` OVER lowers: every step `x → y` has `y ≤ x` in the carrier order. -/
def StepLowers [LE α] : Prop := ∀ x y, M.step x y → y ≤ x

/-- `Statement:` the legs agree: UP raises and OVER raises. -/
def Agree [LE α] : Prop := M.UpRaises ∧ M.StepRaises

/-- `Statement:` the legs oppose: UP lowers and OVER raises. -/
def Oppose [LE α] : Prop := M.UpLowers ∧ M.StepRaises

variable {M}

/-- `Statement:` in the order dual, UP raises iff it lowers in the original order. -/
theorem upRaises_dual [LE α] : @UpRaises αᵒᵈ M _ ↔ M.UpLowers := Iff.rfl

/-- `Statement:` in the order dual, OVER raises iff it lowers in the original order. -/
theorem stepRaises_dual [LE α] : @StepRaises αᵒᵈ M _ ↔ M.StepLowers := Iff.rfl

/-- `Statement:` the order dual flips both legs: agreeing there is both legs lowering here. -/
theorem agree_dual [LE α] : @Agree αᵒᵈ M _ ↔ M.UpLowers ∧ M.StepLowers := Iff.rfl

/-- `Statement:` and opposing there is UP raising and OVER lowering here. -/
theorem oppose_dual [LE α] : @Oppose αᵒᵈ M _ ↔ M.UpRaises ∧ M.StepLowers := Iff.rfl

/-- `Statement:` INVARIANT: reversal leaves whether UP raises unchanged. -/
theorem upRaises_reverse [LE α] : M.reverse.UpRaises ↔ M.UpRaises := Iff.rfl

/-- `Statement:` INVARIANT: reversal leaves whether UP lowers unchanged. -/
theorem upLowers_reverse [LE α] : M.reverse.UpLowers ↔ M.UpLowers := Iff.rfl

/-- `Statement:` reversal flips the OVER leg only: OVER raises in the reverse iff it lowers here. -/
theorem stepRaises_reverse [LE α] : M.reverse.StepRaises ↔ M.StepLowers :=
  ⟨fun h x y hs => h y x hs, fun h x y hs => h y x hs⟩

/-- `Statement:` the reversed motion agrees in the order dual iff the motion opposes. -/
theorem agree_dual_reverse_iff [LE α] : @Agree αᵒᵈ M.reverse _ ↔ M.Oppose :=
  ⟨fun h => ⟨h.1, fun x y hs => h.2 y x hs⟩, fun h => ⟨h.1, fun x y hs => h.2 y x hs⟩⟩

/-- `Statement:` in a partial order, agreeing legs give no loop: from a landing `y`, a step to `b`
    gives `y ≤ b`, UP from `b` back to `y` gives `b ≤ y`, so `b = y` by antisymmetry. -/
theorem not_loop_of_agree [PartialOrder α] (h : M.Agree) : ¬ M.Loop :=
  fun ⟨y, b, _, hs, hby, hyb⟩ => hby (le_antisymm (h.1 b y hyb) (h.2 y b hs))

/-- `Statement:` in a partial order, if OVER raises, a step from `y` to some `x ≤ y` has `x = y`:
    no step goes strictly down. -/
theorem eq_of_step_le_of_stepRaises [PartialOrder α] (h : M.StepRaises) {x y : α}
    (hs : M.step y x) (hxy : x ≤ y) : x = y :=
  le_antisymm hxy (h y x hs)

/-- `Statement:` in a partial order with ⊥, if OVER raises, every step into ⊥ of `α` starts at ⊥ of
    `α`. -/
theorem eq_bot_of_step_to_bot [PartialOrder α] [OrderBot α] (h : M.StepRaises) (a : α)
    (hs : M.step a ⊥) : a = ⊥ :=
  le_bot_iff.mp (h a ⊥ hs)

/-- `Statement:` in a partial order with ⊥, if OVER lowers, every step out of ⊥ of `α` ends at ⊥ of
    `α`. -/
theorem eq_bot_of_step_from_bot [PartialOrder α] [OrderBot α] (h : M.StepLowers) (b : α)
    (hs : M.step ⊥ b) : b = ⊥ :=
  le_bot_iff.mp (h ⊥ b hs)

/-! ### § XIII. Further trap data: emptiness, a rank, accessibility, monotonicity; and maps of motions -/

/-- `Statement:` if every step `a → b` gives a map `E a → E b`, `E y` is empty, and for every `a`
    either `E a` is inhabited or `a = y`, every step into `y` starts at `y`. No order is used, and the
    step need not be single-valued. -/
theorem eq_of_step_to_isEmpty {E : α → Type*} (hstep : ∀ a b, M.step a b → Nonempty (E a → E b))
    {y : α} (hy : IsEmpty (E y)) (hne : ∀ a, Nonempty (E a) ∨ a = y) (a : α)
    (hs : M.step a y) : a = y := by
  obtain ⟨f⟩ := hstep a y hs
  rcases hne a with hx | h
  · obtain ⟨x⟩ := hx
    exact ((Function.isEmpty f).false x).elim
  · exact h

/-- `Statement:` in `ofFun g`, every step into `y` starts at `y` iff every `x` with `g^[n] x = y` for
    some `n` is `y`; both directions. `Reading:` the seam between "no other start ever reaches `y`"
    (safety) and "orbits eventually reach `y`" (liveness), named as in Alpern and Schneider, IPL 21
    (1985), pp. 181–182; theirs are properties of executions, these of a step relation. The second
    is `Arrives` (§ XVI), and the two meet in `noEntry_ofFun_iff_arrives`. -/
theorem eq_of_step_to_ofFun_iff_iterate (g : α → α) (y : α) :
    (∀ a, (ofFun g).step a y → a = y) ↔ ∀ x n, g^[n] x = y → x = y := by
  constructor
  · intro h x n
    induction n generalizing x with
    | zero => exact fun hx => hx
    | succ n ih =>
      intro hx
      rw [Function.iterate_succ_apply] at hx
      exact h x (show y = g x from (ih (g x) hx).symm)
  · intro h a ha
    exact h a 1 (show y = g a from ha).symm

/-- `Statement:` if a rank `v : α → ℕ∞` drops by at least one along every step, it drops by at least
    one along every run of one or more steps. -/
theorem rank_add_one_le_of_transGen (v : α → ℕ∞) (hv : ∀ a b, M.step a b → v b + 1 ≤ v a)
    {a c : α} (h : Relation.TransGen M.step a c) : v c + 1 ≤ v a := by
  induction h with
  | single hs => exact hv _ _ hs
  | tail _ hbc ih => exact le_trans (le_trans (hv _ _ hbc) le_self_add) ih

/-- `Statement:` with such a rank, every point on a cycle of steps has rank ⊤ of `ℕ∞`. -/
theorem rank_eq_top_of_cycle (v : α → ℕ∞) (hv : ∀ a b, M.step a b → v b + 1 ≤ v a) {y : α}
    (hy : Relation.TransGen M.step y y) : v y = ⊤ := by
  have h := rank_add_one_le_of_transGen v hv hy
  by_contra hne
  exact lt_irrefl _ ((ENat.add_one_le_iff hne).1 h)

/-- `Statement:` with such a rank, if `p` is the only point of rank ⊤ of `ℕ∞`, every point that
    steps to itself is `p`; one way. -/
theorem eq_of_step_self_of_rank (v : α → ℕ∞) (p : α) (hv : ∀ a b, M.step a b → v b + 1 ≤ v a)
    (hu : ∀ x, v x = ⊤ → x = p) {y : α} (hy : M.step y y) : y = p :=
  hu y (rank_eq_top_of_cycle v hv (Relation.TransGen.single hy))

/-- `Statement:` if an `ℕ`-valued rank drops by at least one along every step, no point lies on a
    cycle of steps. -/
theorem not_cycle_of_nat_rank (r : α → ℕ) (hv : ∀ a b, M.step a b → r b + 1 ≤ r a) (y : α) :
    ¬ Relation.TransGen M.step y y := by
  have key : ∀ a c, Relation.TransGen M.step a c → r c + 1 ≤ r a := by
    intro a c h
    induction h with
    | single hs => exact hv _ _ hs
    | tail _ hbc ih => have := hv _ _ hbc; omega
  intro hy
  have := key y y hy
  omega

/-- `Statement:` if `p` steps to itself only, every point reachable from `p` is `p`. -/
theorem eq_of_reflTransGen_of_selfOnlyAt {p x : α} (hp : M.SelfOnlyAt p)
    (h : Relation.ReflTransGen M.step p x) : x = p := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => subst ih; exact hp.2 _ hbc

/-- `Statement:` if `p` steps to itself only, every run starting at `p` stays at `p`. -/
theorem run_const_of_selfOnlyAt {p : α} (hp : M.SelfOnlyAt p) {s : ℕ → α} (hs : M.IsRun s)
    (h0 : s 0 = p) (n : ℕ) : s n = p := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hp.2 _ (ih ▸ hs n)

/-- `Statement:` with a rank `v : α → ℕ∞` dropping by at least one along every step, every point
    reachable from a point that steps to itself only has rank ⊤ of `ℕ∞`. -/
theorem rank_eq_top_of_reflTransGen_selfOnlyAt (v : α → ℕ∞)
    (hv : ∀ a b, M.step a b → v b + 1 ≤ v a) {p x : α} (hp : M.SelfOnlyAt p)
    (h : Relation.ReflTransGen M.step p x) : v x = ⊤ :=
  (eq_of_reflTransGen_of_selfOnlyAt hp h) ▸
    rank_eq_top_of_cycle v hv (Relation.TransGen.single hp.1)

/-- `Statement:` for any relation `r`, a point on a cycle of `r` is not accessible (Mathlib `Acc`). -/
theorem not_acc_of_cycle (r : α → α → Prop) {c : α} (h : Relation.TransGen r c c) :
    ¬ Acc r c := fun hc => by
  induction hc with
  | intro a _ ih =>
    obtain ⟨b, hab, hba⟩ := Relation.TransGen.tail'_iff.1 h
    exact ih b hba (Relation.TransGen.head' hba hab)

/-- `Statement:` for any relation `r`, if `c` reaches `a` by `r`-steps and `a` is accessible, `c` is
    accessible. -/
theorem acc_of_reflTransGen (r : α → α → Prop) {c a : α} (h : Relation.ReflTransGen r c a)
    (ha : Acc r a) : Acc r c := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact ih (ha.inv hbc)

/-- `Statement:` on a finite carrier, `a` is not accessible iff some `c` lies on a cycle of `r` and
    reaches `a` by `r`-steps. -/
theorem not_acc_iff_reaches_cycle (r : α → α → Prop) [Finite α] {a : α} :
    ¬ Acc r a ↔ ∃ c, Relation.ReflTransGen r c a ∧ Relation.TransGen r c c := by
  constructor
  · intro hna
    by_contra hno
    push Not at hno
    let r' : α → α → Prop := fun x y => Relation.TransGen r x y ∧ Relation.ReflTransGen r y a
    haveI : IsTrans α r' := ⟨fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2⟩⟩
    haveI : Std.Irrefl r' := ⟨fun x h => hno x h.2 h.1⟩
    have wf : WellFounded r' := Finite.wellFounded_of_trans_of_irrefl r'
    have key : ∀ y, Relation.ReflTransGen r y a → Acc r y := fun y =>
      wf.induction y (C := fun y => Relation.ReflTransGen r y a → Acc r y)
        (fun y ih hy => Acc.intro y fun x hx =>
          ih x ⟨Relation.TransGen.single hx, hy⟩ (Relation.ReflTransGen.head hx hy))
    exact hna (key a Relation.ReflTransGen.refl)
  · rintro ⟨c, hca, hcc⟩ ha
    exact not_acc_of_cycle r hcc (acc_of_reflTransGen r hca ha)

/-- `Statement:` if `not_acc_iff_reaches_cycle` holds for every relation on every finite `α : Type`,
    excluded middle holds; the reduction gives `¬¬ q → q` on `Unit` with `r _ _ := q`, whose `Finite`
    instance is built by hand from `Unit ≃ Fin 1`. -/
theorem em_of_not_acc_iff_reaches_cycle
    (h : ∀ (α : Type) (r : α → α → Prop) [Finite α] (a : α),
      ¬ Acc r a ↔ ∃ c, Relation.ReflTransGen r c a ∧ Relation.TransGen r c c) :
    ∀ p : Prop, p ∨ ¬ p := by
  have dne : ∀ q : Prop, ¬ ¬ q → q := by
    intro q hnn
    have hacc : ∀ x : Unit, Acc (fun _ _ => q) x → ¬ q := by
      intro x hx
      induction hx with
      | intro x _ ih => exact fun hq => ih () hq hq
    have hfin : Finite Unit := Finite.intro (α := Unit) (n := 1)
      ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun x => Fin.ext (by have := x.2; omega)⟩
    obtain ⟨_, _, hcc⟩ := (@h Unit (fun _ _ => q) hfin ()).1 fun ha => hnn (hacc () ha)
    cases hcc with
    | single h => exact h
    | tail _ h => exact h
  exact fun p => dne _ fun hn => hn (Or.inr fun hp => hn (Or.inl hp))

/-- `Statement:` for any relation `r` (`r x a` read as a step from `a` to `x`), if a rank
    `v : α → ℕ∞` drops by at least one along every step and `v a ≠ ⊤`, then `a` is accessible. -/
theorem acc_of_rank_ne_top (r : α → α → Prop) (v : α → ℕ∞) (hv : ∀ a x, r x a → v x + 1 ≤ v a)
    {a : α} (h : v a ≠ ⊤) : Acc r a := by
  have main : ∀ k : ℕ, ∀ a, v a ≤ k → Acc r a := by
    intro k
    induction k with
    | zero =>
      intro a ha
      refine Acc.intro a fun x hx => ?_
      have := le_trans (hv a x hx) ha
      simp at this
    | succ k ih =>
      intro a ha
      refine Acc.intro a fun x hx => ih x ?_
      have h1 := le_trans (hv a x hx) ha
      have hx : v x ≠ ⊤ := by
        intro ht; rw [ht, top_add, top_le_iff] at h1; exact ENat.coe_ne_top _ h1
      obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hx
      rw [← hj] at h1 ⊢
      have : j + 1 ≤ k + 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : j ≤ k)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
  exact main k a hk.symm.le

/-- `Statement:` under the same rank hypothesis, if `a` is not accessible, `v a` is ⊤ of `ℕ∞`. -/
theorem rank_eq_top_of_not_acc (r : α → α → Prop) (v : α → ℕ∞)
    (hv : ∀ a x, r x a → v x + 1 ≤ v a) {a : α} (h : ¬ Acc r a) : v a = ⊤ := by
  by_contra hne
  exact h (acc_of_rank_ne_top r v hv hne)

/-- `Statement:` at an accessible `a`, `Set.ncard` of the points `c` that reach `a` by one or more
    `r`-steps (`Relation.TransGen r c a`; steps from `a` down to `c` under the reading of
    `acc_of_rank_ne_top`) (their number on a finite carrier; `Set.ncard` is 0 on an infinite set), and ⊤ of `ℕ∞`
    elsewhere. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's `Acc.rank` (`Mathlib/SetTheory/Ordinal/Rank.lean`)
-- is `Ordinal`-valued and takes the `Acc` proof as an argument; this is total, `ℕ∞`-valued, and
-- counts strict descendants, so it is a rank of the die's `ℕ∞` form on a finite carrier.
noncomputable def accHeight (r : α → α → Prop) (a : α) : ℕ∞ := by
  classical
  exact if Acc r a then (Set.ncard {c | Relation.TransGen r c a} : ℕ∞) else ⊤

/-- `Statement:` `accHeight r a ≠ ⊤` iff `a` is accessible. -/
theorem accHeight_ne_top_iff (r : α → α → Prop) {a : α} : accHeight r a ≠ ⊤ ↔ Acc r a := by
  unfold accHeight
  constructor
  · intro h
    by_contra ha
    rw [if_neg ha] at h
    exact h rfl
  · intro ha
    rw [if_pos ha]
    exact ENat.coe_ne_top _

/-- `Statement:` on a finite carrier, `accHeight r` drops by at least one along every step. -/
theorem accHeight_drops (r : α → α → Prop) [Finite α] :
    ∀ a x, r x a → accHeight r x + 1 ≤ accHeight r a := by
  intro a x hx
  unfold accHeight
  by_cases ha : Acc r a
  · have hx' : Acc r x := ha.inv hx
    rw [if_pos hx', if_pos ha]
    have hss : {c | Relation.TransGen r c x} ⊂ {c | Relation.TransGen r c a} :=
      ⟨fun c hc => Relation.TransGen.tail hc hx,
        fun hsub => not_acc_of_cycle r (hsub (Relation.TransGen.single hx)) hx'⟩
    have := Set.ncard_lt_ncard hss (Set.toFinite _)
    exact_mod_cast Nat.succ_le_of_lt this
  · rw [if_neg ha]
    exact le_top

/-- `Statement:` on a finite carrier, every rank dropping by at least one along every step is ⊤ of
    `ℕ∞` at `a` iff `a` is not accessible. -/
theorem forall_rank_eq_top_iff_not_acc (r : α → α → Prop) [Finite α] {a : α} :
    (∀ v : α → ℕ∞, (∀ a x, r x a → v x + 1 ≤ v a) → v a = ⊤) ↔ ¬ Acc r a :=
  ⟨fun h ha => (accHeight_ne_top_iff r).2 ha (h _ (accHeight_drops r)),
    fun hna v hv => rank_eq_top_of_not_acc r v hv hna⟩

/-- `Statement:` on a complete lattice, for a monotone `f`, the least fixed point `OrderHom.lfp f`
    steps to itself only in `ofFun f` (Knaster–Tarski, `OrderHom.map_lfp`). -/
theorem selfOnlyAt_ofFun_lfp {β : Type*} [CompleteLattice β] (f : β →o β) :
    (ofFun f).SelfOnlyAt f.lfp :=
  (selfOnlyAt_ofFun_iff f _).2 (OrderHom.map_lfp f)

/-- `Statement:` on a complete lattice, if `ofFun f` steps elsewhere at every point, `f` is not
    monotone; one way. -/
theorem not_monotone_of_forall_leavesAt {β : Type*} [CompleteLattice β] (f : β → β)
    (h : ∀ y, (ofFun f).LeavesAt y) : ¬ Monotone f := fun hm =>
  not_selfOnlyAt_and_leavesAt _ (OrderHom.lfp ⟨f, hm⟩) ⟨selfOnlyAt_ofFun_lfp ⟨f, hm⟩, h _⟩

/-- `Statement:` `c` semiconjugates `A` to `B` iff it is the map of a relation homomorphism
    (Mathlib `RelHom`) from the step of `ofFun A` to the step of `ofFun B`; both directions. -/
theorem semiconj_iff_exists_relHom {β γ : Type*} (A : β → β) (B : γ → γ) (c : β → γ) :
    Function.Semiconj c A B ↔ ∃ φ : (ofFun A).step →r (ofFun B).step, ⇑φ = c := by
  constructor
  · intro h
    exact ⟨⟨c, fun {a b} (hab : b = A a) => show c b = B (c a) by rw [hab]; exact h a⟩, rfl⟩
  · rintro ⟨φ, rfl⟩ x
    exact φ.map_rel (a := x) (b := A x) rfl

/-- `Statement:` a relation homomorphism carries a self-step to a self-step, so none exists from a
    motion with a self-step into a motion with none. -/
theorem isEmpty_relHom_of_step_self {β γ : Type*} {M : Motion β} {N : Motion γ} {y : β}
    (hy : M.step y y) (hN : ∀ t, ¬ N.step t t) : IsEmpty (M.step →r N.step) :=
  ⟨fun φ => hN (φ y) (φ.map_rel hy)⟩

/-- `Statement:` if `y` steps to itself only and `φ y` has at most one successor, `φ y` steps to
    itself only. -/
theorem selfOnlyAt_relHom {β γ : Type*} {M : Motion β} {N : Motion γ} (φ : M.step →r N.step)
    {y : β} (hy : M.SelfOnlyAt y) (hu : ∀ b c, N.step (φ y) b → N.step (φ y) c → b = c) :
    N.SelfOnlyAt (φ y) :=
  selfOnlyAt_of_step_self hu (φ.map_rel hy.1)

/-- `Statement:` a relation isomorphism (Mathlib `RelIso`) from the steps of `ofFun f` to the steps
    of `ofFun g` carries fixed points of `f` to fixed points of `g`; both directions. -/
theorem fixed_iff_of_relIso {β γ : Type*} {f : β → β} {g : γ → γ}
    (e : (ofFun f).step ≃r (ofFun g).step) (y : β) : f y = y ↔ g (e y) = e y := by
  have := @RelIso.map_rel_iff _ _ _ _ e y y
  exact ⟨fun h => (this.2 h.symm).symm, fun h => (this.1 h.symm).symm⟩

/-! ### § XIV. Views: a carrier order passed as data, and restriction to an up-closed set -/

/-- `Statement:` if `L₂ x y ↔ L₁ y x` for all `x y`, then for every motion OVER raises under `L₂`
    iff it lowers under `L₁`. `stepRaises_dual` is the case where `L₂` is the order dual. -/
theorem stepRaises_iff_of_dual (L₁ L₂ : LE α) (hd : ∀ x y, L₂.le x y ↔ L₁.le y x)
    (N : Motion α) : @StepRaises α N L₂ ↔ @StepLowers α N L₁ :=
  ⟨fun h x y hs => (hd x y).1 (h x y hs), fun h x y hs => (hd x y).2 (h x y hs)⟩

/-- `Statement:` under the same hypothesis, UP raises under `L₂` iff it lowers under `L₁`. -/
theorem upRaises_iff_of_dual (L₁ L₂ : LE α) (hd : ∀ x y, L₂.le x y ↔ L₁.le y x)
    (N : Motion α) : @UpRaises α N L₂ ↔ @UpLowers α N L₁ :=
  ⟨fun h x y hs => (hd x y).1 (h x y hs), fun h x y hs => (hd x y).2 (h x y hs)⟩

/-- `Statement:` under any `≤`, if OVER lowers and `y` is the only point `≤ y`, every step out of
    `y` ends at `y`. No antisymmetry and no `OrderBot` is assumed. -/
theorem eq_of_step_from_of_stepLowers [LE α] (h : M.StepLowers) {y : α}
    (hy : ∀ b, b ≤ y → b = y) (b : α) (hs : M.step y b) : b = y :=
  hy b (h y b hs)

/-- `Statement:` under any `≤`, if OVER raises and `y` is the only point `≥ y`, every step out of
    `y` ends at `y` (`eq_of_step_from_of_stepLowers` in the order dual). -/
theorem eq_of_step_from_of_stepRaises [LE α] (h : M.StepRaises) {y : α}
    (hy : ∀ b, y ≤ b → b = y) (b : α) (hs : M.step y b) : b = y :=
  eq_of_step_from_of_stepLowers (α := αᵒᵈ) (M := M) h hy b hs

variable (M) in
/-- `Statement:` every value of UP at a point of `S` lies in `S`. -/
def UpClosed (S : Set α) : Prop := ∀ x ∈ S, ∀ y ∈ M.up x, y ∈ S

variable (M) in
/-- `Statement:` every step from a point of `S` lands in `S`. -/
def StepClosed (S : Set α) : Prop := ∀ x ∈ S, ∀ b, M.step x b → b ∈ S

variable (M) in
/-- `Statement:` the motion on the subtype of an UP-closed `S`: UP defined where `M`'s is, with the
    same value; OVER Mathlib's `Subrel`, the steps of `M` between points of `S`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's `Subrel` restricts the OVER relation; for the
-- partial map UP, `PFun.restrict` shrinks the domain and `Part.restrict` replaces a domain, and a
-- codomain restriction of a `PFun` to a set its values stay in was not located as of 2026-10-21
-- (the search is recorded in `LEAN_CUSTOM_REGISTRY.md`).
def restrict (S : Set α) (hup : M.UpClosed S) : Motion S where
  up x := ⟨(M.up x.1).Dom, fun h => ⟨(M.up x.1).get h, hup x.1 x.2 _ (Part.get_mem h)⟩⟩
  up_idem x y h := by
    obtain ⟨hd, rfl⟩ := h
    obtain ⟨h1, e1⟩ := M.up_idem _ _ (Part.get_mem (o := M.up x.1) hd)
    exact ⟨h1, Subtype.ext e1⟩
  step := Subrel M.step (· ∈ S)

/-- `Statement:` in the restriction, `y` is a value of UP at `x` iff it is so in `M`. -/
theorem mem_restrict_up {S : Set α} (hup : M.UpClosed S) (x y : S) :
    y ∈ (M.restrict S hup).up x ↔ y.1 ∈ M.up x.1 :=
  ⟨fun ⟨h, e⟩ => by subst e; exact Part.get_mem (o := M.up x.1) h, fun ⟨h, e⟩ => ⟨h, Subtype.ext e⟩⟩

/-- `Statement:` a landing of the restriction is a landing of `M` lying in `S`; both directions. -/
theorem restrict_isLanding_iff {S : Set α} (hup : M.UpClosed S) (y : S) :
    (M.restrict S hup).IsLanding y ↔ M.IsLanding y.1 :=
  mem_restrict_up hup y y

/-- `Statement:` a step of the restriction is a step of `M`; both directions. -/
theorem restrict_step_iff {S : Set α} (hup : M.UpClosed S) (x y : S) :
    (M.restrict S hup).step x y ↔ M.step x.1 y.1 := Iff.rfl

/-- `Statement:` if `S` is also OVER-closed, every step of `M` from a point of `S` is a step of the
    restriction. -/
theorem restrict_step_complete {S : Set α} (hup : M.UpClosed S) (hst : M.StepClosed S) (x : S)
    (b : α) (hb : M.step x.1 b) : ∃ b' : S, (M.restrict S hup).step x b' ∧ b'.1 = b :=
  ⟨⟨b, hst x.1 x.2 b hb⟩, hb, rfl⟩

variable (M) in
/-- `Statement:` the inclusion of `S` is a relation embedding (Mathlib `RelEmbedding`) of the
    restriction's steps into `M`'s; with `restrictVal_up`, UP commutes with it. -/
def restrictVal (S : Set α) (hup : M.UpClosed S) : (M.restrict S hup).step ↪r M.step :=
  Subrel.relEmbedding M.step (· ∈ S)

/-- `Statement:` UP commutes with `restrictVal`. -/
theorem restrictVal_up {S : Set α} (hup : M.UpClosed S) (x y : S) :
    y ∈ (M.restrict S hup).up x ↔ M.restrictVal S hup y ∈ M.up (M.restrictVal S hup x) :=
  mem_restrict_up hup x y

variable (M) in
/-- `Statement:` for `T ⊆ S`, `Set.inclusion` is a relation embedding of the restriction to `T`
    into the restriction to `S`. -/
def restrictInclusion {S T : Set α} (hS : M.UpClosed S) (hT : M.UpClosed T) (h : T ⊆ S) :
    (M.restrict T hT).step ↪r (M.restrict S hS).step :=
  Subrel.inclusionEmbedding M.step h

/-- `Statement:` UP commutes with `restrictInclusion`. -/
theorem restrictInclusion_up {S T : Set α} (hS : M.UpClosed S) (hT : M.UpClosed T) (h : T ⊆ S)
    (x y : T) : y ∈ (M.restrict T hT).up x ↔
      M.restrictInclusion hS hT h y ∈ (M.restrict S hS).up (M.restrictInclusion hS hT h x) :=
  (mem_restrict_up hT x y).trans (mem_restrict_up hS (Set.inclusion h x) (Set.inclusion h y)).symm

/-- `Statement:` in a preorder, if UP raises, every `Set.Ici a` is UP-closed. -/
theorem upClosed_Ici [Preorder α] (h : M.UpRaises) (a : α) : M.UpClosed (Set.Ici a) :=
  fun _ hx y hy => le_trans hx (h _ y hy)

/-- `Statement:` in a preorder, if OVER raises, every `Set.Ici a` is OVER-closed. -/
theorem stepClosed_Ici [Preorder α] (h : M.StepRaises) (a : α) : M.StepClosed (Set.Ici a) :=
  fun _ hx b hb => le_trans hx (h _ b hb)

/-- `Statement:` in a preorder, if OVER raises, OVER of the restriction to `Set.Ici a` raises in the
    subtype order. -/
theorem restrict_stepRaises_Ici [Preorder α] (h : M.StepRaises) (a : α)
    (hup : M.UpClosed (Set.Ici a)) : (M.restrict (Set.Ici a) hup).StepRaises :=
  fun x y hs => h x.1 y.1 hs

/-- `Statement:` an empty carrier has at most one motion. One exists on every carrier, the identity UP
    with the empty step (the `example` at `Type u` in `ZeroParadox/DieCannotBe.lean` § 0), and on
    `Empty` the `Nonempty` example of § II there. -/
theorem subsingleton_of_isEmpty [IsEmpty α] : Subsingleton (Motion α) :=
  ⟨fun ⟨u, _, s⟩ ⟨u', _, s'⟩ => by
    have hu : u = u' := funext fun x => isEmptyElim x
    have hs : s = s' := funext fun x => isEmptyElim x
    subst hu; subst hs; rfl⟩

end Motion

/-! ### § XV. Views on an adjoined point, the empty carrier, and the ends of a view -/

/-- `Statement:` in a partial order, `x` is both least and greatest iff every point is `x`. -/
theorem isBot_and_isTop_iff {X : Type u} [PartialOrder X] (x : X) :
    (IsBot x ∧ IsTop x) ↔ ∀ y, y = x :=
  ⟨fun ⟨hb, ht⟩ y => le_antisymm (ht y) (hb y),
   fun h => ⟨fun y => (h y).symm ▸ le_rfl, fun y => (h y).symm ▸ le_rfl⟩⟩

/-- `Statement:` in a partial order, if `a` is a lower bound of `A` and an upper bound of `B`, every
    point of `A ∩ B` is `a`. -/
theorem inter_subset_of_mem_lowerBounds_upperBounds {X : Type u} [PartialOrder X] {A B : Set X}
    {a : X} (hA : a ∈ lowerBounds A) (hB : a ∈ upperBounds B) : A ∩ B ⊆ {a} :=
  fun _ hx => le_antisymm (hB hx.2) (hA hx.1)

-- Statement: at `A = B`, a least point that is also a least upper bound makes the set a subsingleton
-- (Mathlib `Set.subsingleton_of_isLUB_le_isGLB`).
example {X : Type u} [PartialOrder X] {S : Set X} {a : X} (h1 : IsLeast S a) (h2 : IsLUB S a) :
    S.Subsingleton :=
  Set.subsingleton_of_isLUB_le_isGLB h1.isGLB h2 le_rfl

/-- `Statement:` in a partial order, an antitone involution fixing a least point `a` makes every
    point `a`. -/
theorem eq_of_antitone_involutive_isBot {X : Type u} [PartialOrder X] {g : X → X}
    (hg : Antitone g) (hi : Function.Involutive g) {a : X} (ha : IsBot a) (hfix : g a = a) :
    ∀ y, y = a := fun y => by
  have h2 : g y = a := le_antisymm (hfix ▸ hg (ha y)) (ha _)
  rw [← hi y, h2, hfix]

/-- `Statement:` the same at a greatest point. -/
theorem eq_of_antitone_involutive_isTop {X : Type u} [PartialOrder X] {g : X → X}
    (hg : Antitone g) (hi : Function.Involutive g) {a : X} (ha : IsTop a) (hfix : g a = a) :
    ∀ y, y = a := fun y => by
  have h2 : g y = a := le_antisymm (ha _) (hfix ▸ hg (ha y))
  rw [← hi y, h2, hfix]

-- Reading (cited, not claimed): an antitone involution `Ψ` on a poset with least point 0 makes `Ψ(0)`
-- greatest (Clavier, Guo, Paycha and Zhang, "From Orthocomplementations to Locality", SIGMA 17 (2021)
-- 027, Lemma 4.11, pp. 11-12, citing Cattaneo and Manià 1974, Prop. 1.3(iii), as cited there); with
-- `g a = a` that greatest point is `a`, and `isBot_and_isTop_iff` gives the collapse. Without an order,
-- a fixed pole collapses only the two poles an involution swaps (`fixed_pole_forces_collapse`,
-- `ZeroParadox/Algebra/WheelFrac.lean`).

-- Statement: CONTROLS on `Bool`: `not` is an antitone involution fixing no point; `id` is an involution
-- fixing ⊥ of `Bool` and is not antitone.
example : Antitone not ∧ Function.Involutive not ∧ ∀ x, not x ≠ x := by
  refine ⟨fun a b h => ?_, Bool.not_not, by decide⟩
  revert a b; decide
example : Function.Involutive (id : Bool → Bool) ∧ IsBot false ∧ ¬ Antitone (id : Bool → Bool) :=
  ⟨fun _ => rfl, fun _ => Bool.false_le _, fun h => absurd (h (Bool.false_le true)) (by decide)⟩

section
-- [ZP port] Lean 4.35: Mathlib proves `WithBot`/`WithTop.le_def` by `grind`, so their `Preorder`
-- carries `Classical.choice`; pin the bare `instLE` here and prove from its constructors.
attribute [local instance high] WithBot.instLE WithTop.instLE

/-- `Statement:` on `WithBot σ`, ⊥ is also greatest iff `σ` is empty. -/
theorem withBot_bot_isBot_and_isTop_iff {σ : Type u} [Preorder σ] :
    (IsBot (⊥ : WithBot σ) ∧ IsTop (⊥ : WithBot σ)) ↔ IsEmpty σ := by
  constructor
  · rintro ⟨-, ht⟩
    exact ⟨fun a => by cases ht a⟩
  · intro h
    refine ⟨fun x => WithBot.LE.bot_le x, fun x => ?_⟩
    induction x using WithBot.recBotCoe with
    | bot => exact WithBot.LE.bot_le _
    | coe a => exact isEmptyElim a

/-- `Statement:` on `WithTop σ`, ⊤ is also least iff `σ` is empty. -/
theorem withTop_top_isBot_and_isTop_iff {σ : Type u} [Preorder σ] :
    (IsBot (⊤ : WithTop σ) ∧ IsTop (⊤ : WithTop σ)) ↔ IsEmpty σ := by
  constructor
  · rintro ⟨hb, -⟩
    exact ⟨fun a => by cases hb a⟩
  · intro h
    refine ⟨fun x => ?_, fun x => WithTop.LE.le_top x⟩
    induction x using WithTop.recTopCoe with
    | top => exact WithTop.LE.le_top _
    | coe a => exact isEmptyElim a

end

/-- `Statement:` ⊥ of `WithBot σ` has a cover iff `σ` has a minimal point. -/
theorem botCovered_withBot_iff {σ : Type u} [PartialOrder σ] :
    BotCovered (WithBot σ) ↔ ∃ a : σ, IsMin a := by
  constructor
  · rintro ⟨a, h⟩
    induction a using WithBot.recBotCoe with
    | bot => exact absurd h.lt (lt_irrefl _)
    | coe a => exact ⟨a, WithBot.bot_covBy_coe.1 h⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, WithBot.bot_covBy_coe.2 ha⟩

section
-- [ZP port] Lean 4.35: Mathlib's `WithTop` orders carry `Classical.choice`; scope `ZeroParadox/Order/ChoiceFreeWithTop.lean`'s.
attribute [local instance high] withTopPreorderCF withTopPartialOrderCF withTopOrderBotCF

/-- `Statement:` if `σ` has a least point and no maximal point, ⊥ of `WithTop σ` has a cover iff ⊥
    of `σ` has one. -/
theorem botCovered_withTop_iff {σ : Type u} [PartialOrder σ] [OrderBot σ] [NoMaxOrder σ] :
    BotCovered (WithTop σ) ↔ BotCovered σ := by
  have inv : ∀ {x y : σ}, (x : WithTop σ) < y → x < y := fun h => by
    change WithTop.LT _ _ at h
    cases h with | coe_lt_coe h => exact h
  constructor
  · rintro ⟨a, h⟩
    induction a using WithTop.recTopCoe with
    | top =>
      obtain ⟨b, hb⟩ := exists_gt (⊥ : σ)
      exact (h.2 (WithTop.LT.coe_lt_coe hb) (WithTop.LT.lt_top b)).elim
    | coe a => exact ⟨a, inv h.1, fun c h1 h2 => h.2 (WithTop.LT.coe_lt_coe h1) (WithTop.LT.coe_lt_coe h2)⟩
  · rintro ⟨a, h⟩
    refine ⟨a, WithTop.LT.coe_lt_coe h.1, fun c h1 h2 => ?_⟩
    induction c using WithTop.recTopCoe with
    | top => change WithTop.LT _ _ at h2; cases h2
    | coe c => exact h.2 (inv h1) (inv h2)

end

/-- `Statement:` under any `≤`, an empty carrier has no least-element and no greatest-element
    structure. -/
theorem isEmpty_orderBot_and_orderTop {α : Type u} [LE α] [IsEmpty α] :
    IsEmpty (OrderBot α) ∧ IsEmpty (OrderTop α) :=
  ⟨⟨fun h => isEmptyElim h.bot⟩, ⟨fun h => isEmptyElim h.top⟩⟩

/-- `Statement:` under the `≤` on `α`, a least point exists iff `b = true`, and a greatest point
    exists iff `t = true`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's `OrderBot` and `OrderTop` are data, and
-- `∃ x, IsBot x` is one proposition; this pairs the two existence questions of one `≤` as a cell
-- indexed by two `Bool`s, so that the order dual's exchange of the answers is one lemma
-- (`poleEnds_of_dual`).
def PoleEnds (α : Type u) [LE α] (b t : Bool) : Prop :=
  ((∃ x : α, IsBot x) ↔ b = true) ∧ ((∃ x : α, IsTop x) ↔ t = true)

/-- `Statement:` a `≤` is in at most one cell. -/
theorem poleEnds_unique {α : Type u} [LE α] {b t b' t' : Bool} (h : PoleEnds α b t)
    (h' : PoleEnds α b' t') : b = b' ∧ t = t' :=
  ⟨Bool.eq_iff_iff.2 (h.1.symm.trans h'.1), Bool.eq_iff_iff.2 (h.2.symm.trans h'.2)⟩

/-- `Statement:` if `L₂ x y ↔ L₁ y x` for all `x y`, then `L₂` is in cell `(b, t)` iff `L₁` is in
    cell `(t, b)`. -/
theorem poleEnds_of_dual {α : Type u} (L₁ L₂ : LE α) (hd : ∀ x y, L₂.le x y ↔ L₁.le y x)
    (b t : Bool) : @PoleEnds α L₂ b t ↔ @PoleEnds α L₁ t b := by
  have hb : (∃ x : α, @IsBot α L₂ x) ↔ ∃ x : α, @IsTop α L₁ x :=
    exists_congr fun x => forall_congr' fun y => hd x y
  have ht : (∃ x : α, @IsTop α L₂ x) ↔ ∃ x : α, @IsBot α L₁ x :=
    exists_congr fun x => forall_congr' fun y => hd y x
  unfold PoleEnds
  rw [hb, ht]
  exact And.comm

/-- `Statement:` the order dual `αᵒᵈ` is in cell `(b, t)` iff `α` is in cell `(t, b)`. -/
theorem poleEnds_dual {α : Type u} [LE α] (b t : Bool) : PoleEnds αᵒᵈ b t ↔ PoleEnds α t b :=
  poleEnds_of_dual (α := α) inferInstance (inferInstance : LE αᵒᵈ) (fun _ _ => Iff.rfl) b t

/-- `Statement:` the order dual exchanges the cells `(true, false)` and `(false, true)` and keeps
    the cells `(false, false)` and `(true, true)`. -/
theorem poleEnds_dual_cells {α : Type u} [LE α] :
    (PoleEnds αᵒᵈ true false ↔ PoleEnds α false true) ∧
    (PoleEnds αᵒᵈ false true ↔ PoleEnds α true false) ∧
    (PoleEnds αᵒᵈ false false ↔ PoleEnds α false false) ∧
    (PoleEnds αᵒᵈ true true ↔ PoleEnds α true true) :=
  ⟨poleEnds_dual _ _, poleEnds_dual _ _, poleEnds_dual _ _, poleEnds_dual _ _⟩

/-- `Statement:` in a partial order with a least point `a` and a greatest point `b`, `a ≠ b` iff
    the carrier has two distinct points (`Nontrivial`). -/
theorem ends_ne_iff_nontrivial {α : Type u} [PartialOrder α] {a b : α} (ha : IsBot a)
    (hb : IsTop b) : a ≠ b ↔ Nontrivial α := by
  refine ⟨fun h => ⟨⟨a, b, h⟩⟩, fun hn e => ?_⟩
  subst e
  obtain ⟨x, y, hxy⟩ := hn
  have h := (isBot_and_isTop_iff a).1 ⟨ha, hb⟩
  exact hxy ((h x).trans (h y).symm)

/-- `Statement:` the carrier is inhabited iff `i = true`, and the `≤` is in cell `(b, t)`. -/
-- [ZP-CUSTOM] extends: PoleEnds (ZeroParadox/Die.lean) | reason: `PoleEnds` puts `Empty` and ℤ in one
-- cell; this adds Mathlib's `Nonempty` as a third `Bool` so the two separate, and the order dual
-- keeps it (`poleEndsInhabited_dual`).
def PoleEndsInhabited (α : Type u) [LE α] (i b t : Bool) : Prop :=
  (Nonempty α ↔ i = true) ∧ PoleEnds α b t

/-- `Statement:` a `≤` is in at most one such cell. -/
theorem poleEndsInhabited_unique {α : Type u} [LE α] {i b t i' b' t' : Bool}
    (h : PoleEndsInhabited α i b t) (h' : PoleEndsInhabited α i' b' t') :
    i = i' ∧ b = b' ∧ t = t' :=
  ⟨Bool.eq_iff_iff.2 (h.1.symm.trans h'.1), poleEnds_unique h.2 h'.2⟩

/-- `Statement:` the order dual `αᵒᵈ` is in cell `(i, b, t)` iff `α` is in cell `(i, t, b)`. -/
theorem poleEndsInhabited_dual {α : Type u} [LE α] (i b t : Bool) :
    PoleEndsInhabited αᵒᵈ i b t ↔ PoleEndsInhabited α i t b :=
  and_congr Iff.rfl (poleEnds_dual b t)

/-- `Statement:` if a least or a greatest point exists, the carrier is inhabited. -/
theorem poleEndsInhabited_of_end {α : Type u} [LE α] {i b t : Bool}
    (h : PoleEndsInhabited α i b t) (hbt : b = true ∨ t = true) : i = true := by
  refine h.1.1 ?_
  rcases hbt with hb | ht
  · obtain ⟨x, -⟩ := h.2.1.2 hb; exact ⟨x⟩
  · obtain ⟨x, -⟩ := h.2.2.2 ht; exact ⟨x⟩

namespace Motion

variable {α : Type u} {M : Motion α}

/-! ### § XVI. Arrival and fan-in -/

variable (M) in
/-- `Statement:` `x` arrives at `y`: `x = y`, or `x` has a step and every step from `x` lands at a
    point that arrives at `y`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's `Relation.ReflTransGen` and
-- `StateTransition.Reaches` state that SOME path reaches `y`; this implies that every run passes
-- through `y` (`exists_run_eq_of_arrives`), and the converse holds classically given `[DecidableEq α]`
-- and a step at every point other than `y` (`arrives_of_forall_run`). Mathlib's `Acc` of the step with `y` removed as a
-- source is the nearest form (`acc_of_arrives`, `arrives_of_acc`); the dated search is in
-- `LEAN_CUSTOM_REGISTRY.md`.
inductive Arrives (y : α) : α → Prop
  | here : Arrives y y
  | next {x : α} : (∃ b, M.step x b) → (∀ b, M.step x b → Arrives y b) → Arrives y x

/-- `Statement:` if `x` arrives at `y`, some path of steps leads from `x` to `y`. -/
theorem reflTransGen_of_arrives {y x : α} (h : M.Arrives y x) : Relation.ReflTransGen M.step x y := by
  induction h with
  | here => exact Relation.ReflTransGen.refl
  | next hex _ ih =>
    obtain ⟨b, hb⟩ := hex
    exact Relation.ReflTransGen.head hb (ih b hb)

/-- `Statement:` if `x` arrives at `y`, every run starting at `x` visits `y`. -/
theorem exists_run_eq_of_arrives {y x : α} (h : M.Arrives y x) :
    ∀ s : ℕ → α, M.IsRun s → s 0 = x → ∃ n, s n = y := by
  induction h with
  | here => intro s _ h0; exact ⟨0, h0⟩
  | @next x _ _ ih =>
    intro s hs h0
    have h1 : M.step x (s 1) := by rw [← h0]; exact hs 0
    obtain ⟨n, hn⟩ := ih (s 1) h1 (fun k => s (k + 1)) (fun k => hs (k + 1)) rfl
    exact ⟨n + 1, hn⟩

/-- `Statement:` in `ofFun g`, `x` arrives at `y` iff `g^[n] x = y` for some `n`; both directions. -/
theorem arrives_ofFun_iff (g : α → α) (y x : α) :
    (ofFun g).Arrives y x ↔ ∃ n, g^[n] x = y := by
  constructor
  · intro h
    induction h with
    | here => exact ⟨0, rfl⟩
    | @next x _ _ ih =>
      obtain ⟨n, hn⟩ := ih (g x) rfl
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      obtain rfl : x = y := hn
      exact Arrives.here
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      exact Arrives.next ⟨g x, rfl⟩ (fun b hb => by
        have hb' : b = g x := hb
        subst hb'
        exact ih (g x) hn)

/-- `Statement:` in `ofFun g`, a path of steps from `x` to `y` gives `g^[n] x = y` for some `n`. -/
theorem iterate_of_reflTransGen_ofFun (g : α → α) {x y : α}
    (h : Relation.ReflTransGen (ofFun g).step x y) : ∃ n, g^[n] x = y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]; exact hbc.symm⟩

/-- `Statement:` in `ofFun g`, `x` arrives at `y` iff some path of steps leads from `x` to `y`; both
    directions. -/
theorem arrives_ofFun_iff_reflTransGen (g : α → α) (y x : α) :
    (ofFun g).Arrives y x ↔ Relation.ReflTransGen (ofFun g).step x y :=
  ⟨reflTransGen_of_arrives, fun h => (arrives_ofFun_iff g y x).2 (iterate_of_reflTransGen_ofFun g h)⟩

/-- `Statement:` if every point has at most one successor, a path of steps from `x` to `y` gives that
    `x` arrives at `y`. -/
theorem arrives_of_reflTransGen_of_det (hdet : ∀ a b c, M.step a b → M.step a c → b = c)
    {x y : α} (h : Relation.ReflTransGen M.step x y) : M.Arrives y x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Arrives.here
  | head hac _ ih => exact Arrives.next ⟨_, hac⟩ (fun d hd => (hdet _ _ _ hac hd) ▸ ih)

/-- `Statement:` if every step into `y` starts at `y`, every path of steps ending at `y` starts at
    `y`. -/
theorem eq_of_reflTransGen_of_noEntry {y : α} (hF : ∀ a, M.step a y → a = y) {x : α}
    (h : Relation.ReflTransGen M.step x y) : x = y := by
  have key : ∀ c, Relation.ReflTransGen M.step x c → c = y → x = y := by
    intro c hc
    induction hc with
    | refl => exact id
    | tail _ hbc ih => intro hc; subst hc; exact ih (hF _ hbc)
  exact key y h rfl

variable (M) in
/-- `Statement:` every step into `y` starts at `y` iff every path of steps ending at `y` starts at `y`;
    both directions, in any motion. -/
theorem noEntry_iff_noReach (y : α) :
    (∀ a, M.step a y → a = y) ↔ ∀ x, Relation.ReflTransGen M.step x y → x = y :=
  ⟨fun h _ hx => eq_of_reflTransGen_of_noEntry h hx,
   fun h a ha => h a (Relation.ReflTransGen.single ha)⟩

/-- `Statement:` if some `x ≠ y` arrives at `y`, not every step into `y` starts at `y`. -/
theorem not_noEntry_of_arrives {x y : α} (h : M.Arrives y x) (hxy : x ≠ y) :
    ¬ ∀ a, M.step a y → a = y :=
  fun hF => hxy (eq_of_reflTransGen_of_noEntry hF (reflTransGen_of_arrives h))

/-- `Statement:` in `ofFun g`, every step into `y` starts at `y` iff every point arriving at `y` is
    `y`; both directions. -/
theorem noEntry_ofFun_iff_arrives (g : α → α) (y : α) :
    (∀ a, (ofFun g).step a y → a = y) ↔ ∀ x, (ofFun g).Arrives y x → x = y := by
  rw [eq_of_step_to_ofFun_iff_iterate]
  exact ⟨fun h x hx => let ⟨n, hn⟩ := (arrives_ofFun_iff g y x).1 hx; h x n hn,
    fun h x n hn => h x ((arrives_ofFun_iff g y x).2 ⟨n, hn⟩)⟩

/-- `Statement:` in `ofFun g`, if every step into `y` starts at `y` and every point arrives at `y`,
    every point is `y`. -/
theorem eq_of_noEntry_of_forall_arrives (g : α → α) (y : α)
    (hF : ∀ a, (ofFun g).step a y → a = y) (hA : ∀ x, (ofFun g).Arrives y x) : ∀ x, x = y :=
  fun x => (noEntry_ofFun_iff_arrives g y).1 hF x (hA x)

/-- `Statement:` if `x` arrives at `y`, `x` is accessible (Mathlib `Acc`) for the step with `y`
    removed as a source. -/
theorem acc_of_arrives {y x : α} (h : M.Arrives y x) :
    Acc (fun b a => a ≠ y ∧ M.step a b) x := by
  induction h with
  | here => exact Acc.intro _ fun _ hb => absurd rfl hb.1
  | next _ _ ih => exact Acc.intro _ fun b hb => ih b hb.2

-- The `DecidableEq` binder is kept in the type on purpose: the proof cases on it, and the
-- PurityCheck prints the footprint that binder buys.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, if every point other than `y` has a step, accessibility for
    the step with `y` removed as a source gives arrival at `y`. -/
theorem arrives_of_acc [DecidableEq α] {y : α} (hprog : ∀ a, a ≠ y → ∃ b, M.step a b) {x : α}
    (hx : Acc (fun b a => a ≠ y ∧ M.step a b) x) : M.Arrives y x := by
  induction hx with
  | intro x _ ih =>
    by_cases hxy : x = y
    · subst hxy; exact Arrives.here
    · exact Arrives.next (hprog x hxy) (fun b hb => ih b ⟨hxy, hb⟩)

-- The `DecidableEq` binder is kept in the type on purpose, as for `arrives_of_acc`.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, if every point other than `y` has a step and every run
    from `x` visits `y`, then `x` arrives at `y`: the converse of `exists_run_eq_of_arrives` under
    that hypothesis. A run from `x` avoiding `y` is a descending chain of the step with `y` removed
    as a source (Mathlib `not_acc_iff_exists_descending_chain`), so `x` is accessible and
    `arrives_of_acc` applies. `Reading:` the forward half is axiom-free and this proof pays in
    `Classical.choice`, the chain being built by choice; no finite-branching or finite-carrier
    hypothesis is used. -/
theorem arrives_of_forall_run [DecidableEq α] {y : α} (hprog : ∀ a, a ≠ y → ∃ b, M.step a b)
    {x : α} (h : ∀ s : ℕ → α, M.IsRun s → s 0 = x → ∃ n, s n = y) : M.Arrives y x := by
  apply arrives_of_acc hprog
  by_contra hacc
  obtain ⟨f, hf0, hf⟩ := not_acc_iff_exists_descending_chain.mp hacc
  obtain ⟨n, hn⟩ := h f (fun n => (hf n).2) hf0
  exact (hf n).1 hn

-- Statement: CONTROL: without a step at every point other than `y` the converse fails: on `Bool`
-- with the empty step there are no runs, so every run from `true` visits `false`, and `true` does
-- not arrive at `false`.
example : let M := ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => False)
    (∀ s : ℕ → Bool, M.IsRun s → s 0 = true → ∃ n, s n = false) ∧ ¬ M.Arrives false true := by
  intro M
  refine ⟨fun s hs _ => (hs 0).elim, fun h => ?_⟩
  cases h with
  | next hex _ => exact hex.elim fun _ hb => hb

set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality and a step at every point other than `y`, `x` arrives at `y`
    iff every run from `x` visits `y`; both directions. -/
theorem arrives_iff_forall_run [DecidableEq α] {y : α} (hprog : ∀ a, a ≠ y → ∃ b, M.step a b)
    (x : α) : M.Arrives y x ↔ ∀ s : ℕ → α, M.IsRun s → s 0 = x → ∃ n, s n = y :=
  ⟨exists_run_eq_of_arrives, arrives_of_forall_run hprog⟩

/-- `Statement:` in `ofFun g`, the orbit of `x` is eventually constant at `y` iff `x` arrives at `y`
    and `y` steps to itself only; both directions. -/
theorem reach_and_stay_iff (g : α → α) (x y : α) :
    (∃ N, ∀ k, N ≤ k → g^[k] x = y) ↔ (ofFun g).Arrives y x ∧ (ofFun g).SelfOnlyAt y := by
  rw [arrives_ofFun_iff, selfOnlyAt_ofFun_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨⟨N, hN N le_rfl⟩, ?_⟩
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [Function.iterate_succ_apply', hN N le_rfl] at h1
    exact h1
  · rintro ⟨⟨n, hn⟩, hy⟩
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_add_apply, hn, Function.iterate_fixed hy]

/-- `Statement:` if the stages of a run `s` close at `c` (`StageClosure`), no point of `c` is arrived
    at from `s 0`. -/
theorem not_arrives_of_stageClosure {s : ℕ → α} (hs : M.IsRun s) {c : Part α}
    (hc : M.StageClosure (Set.range s) c) {y : α} (hy : y ∈ c) : ¬ M.Arrives y (s 0) := fun h =>
  let ⟨n, hn⟩ := exists_run_eq_of_arrives h s hs rfl
  hc.not_mem_of_mem ⟨s 0, 0, rfl⟩ hy ⟨n, hn⟩

/-- `Statement:` the reverse of `ofFun g` has at most one successor at every point iff `g` is
    one-to-one; both directions. -/
theorem reverse_ofFun_subsingleton_iff (g : α → α) :
    (∀ y a b, (ofFun g).reverse.step y a → (ofFun g).reverse.step y b → a = b) ↔
      Function.Injective g :=
  ⟨fun h a b hab => h (g b) a b hab.symm rfl,
   fun hg _ a b (ha : _ = g a) (hb : _ = g b) => hg (ha.symm.trans hb)⟩

/-- `Statement:` every point has a step in the reverse of `ofFun g` iff `g` is onto; both
    directions. -/
theorem reverse_ofFun_total_iff (g : α → α) :
    (∀ y, ∃ a, (ofFun g).reverse.step y a) ↔ Function.Surjective g :=
  ⟨fun h y => let ⟨a, ha⟩ := h y; ⟨a, ha.symm⟩, fun h y => let ⟨a, ha⟩ := h y; ⟨a, ha.symm⟩⟩

-- The `DecidableEq` binder is kept in the type on purpose: the proof cases on it, and the
-- PurityCheck prints the footprint that binder buys.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, no point of `ofFun g` has fan-in iff `g` is one-to-one;
    both directions. -/
theorem not_fanIn_ofFun_iff_injective [DecidableEq α] (g : α → α) :
    (∀ y, ¬ (ofFun g).FanIn y) ↔ Function.Injective g := by
  refine ⟨fun h a b hab => ?_, fun hg y => not_fanIn_of_injective g hg (fun _ _ => Iff.rfl) y⟩
  by_cases hne : a = b
  · exact hne
  · exact absurd ⟨a, b, hne, hab.symm ▸ rfl, rfl⟩ (h (g b))

/-- `Statement:` the reverse of `ofFun g` is the step of a function `h` iff `g` is one-to-one and
    onto; both directions. -/
theorem reverse_ofFun_isFun_iff_bijective (g : α → α) :
    (∃ h : α → α, ∀ y a, (ofFun g).reverse.step y a ↔ a = h y) ↔ Function.Bijective g := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun a b hab => ?_, fun y => ⟨h y, ((hh y (h y)).2 rfl).symm⟩⟩
    exact ((hh (g a) a).1 rfl).trans ((hh (g a) b).1 hab).symm
  · intro hb
    refine ⟨Function.surjInv hb.2, fun y a => ⟨fun (ha : y = g a) => ?_, fun ha => ?_⟩⟩
    · exact hb.1 (ha ▸ (Function.surjInv_eq hb.2 y).symm)
    · show y = g a
      rw [ha, Function.surjInv_eq hb.2 y]

/-- `Statement:` if `g` is not one-to-one, some point of `ofFun g` has fan-in; proved with
    `classical`. -/
theorem exists_fanIn_ofFun_of_not_injective (g : α → α) (h : ¬ Function.Injective g) :
    ∃ y, (ofFun g).FanIn y := by
  classical
  by_contra hn
  exact h fun a b hab => by
    by_contra hne
    exact hn ⟨g b, a, b, hne, hab.symm, rfl⟩

/-- `Statement:` on `Bool`, if `g` is not one-to-one, some point of `ofFun g` has fan-in; by cases on
    the two values of `g`. -/
theorem exists_fanIn_bool (g : Bool → Bool) (h : ¬ Function.Injective g) :
    ∃ y, (ofFun g).FanIn y := by
  cases h1 : g true <;> cases h2 : g false
  · exact ⟨false, true, false, by decide, h1.symm, h2.symm⟩
  · refine absurd (fun a b hab => ?_) h
    cases a <;> cases b
    · rfl
    · rw [h1, h2] at hab; exact absurd hab (by decide)
    · rw [h1, h2] at hab; exact absurd hab (by decide)
    · rfl
  · refine absurd (fun a b hab => ?_) h
    cases a <;> cases b
    · rfl
    · rw [h1, h2] at hab; exact absurd hab (by decide)
    · rw [h1, h2] at hab; exact absurd hab (by decide)
    · rfl
  · exact ⟨true, true, false, by decide, h1.symm, h2.symm⟩

/-- `Statement:` if, for every `g : ℕ → ℕ`, not one-to-one gives a point of `ofFun g` with fan-in, then
    for every `r : ℕ → Bool`, `¬¬ (∃ n, r n = true)` gives `∃ n, r n = true` (Markov's principle); one
    way. The reduction uses `g n = 0` once `r` has taken the value `true` at or below `n`, and
    `g n = n + 1` before. -/
theorem mp_of_exists_fanIn_nat
    (H : ∀ g : ℕ → ℕ, ¬ Function.Injective g → ∃ y, (ofFun g).FanIn y) :
    ∀ r : ℕ → Bool, ¬ ¬ (∃ n, r n = true) → ∃ n, r n = true := by
  intro r hnn
  obtain ⟨fired, hf0, hfs⟩ : ∃ f : ℕ → Bool, f 0 = r 0 ∧ ∀ m, f (m + 1) = (f m || r (m + 1)) :=
    ⟨fun n => Nat.rec (motive := fun _ => Bool) (r 0) (fun m acc => acc || r (m + 1)) n, rfl,
      fun _ => rfl⟩
  have fired_iff : ∀ n, fired n = true ↔ ∃ k, k ≤ n ∧ r k = true := by
    intro n
    induction n with
    | zero =>
      rw [hf0]
      refine ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact h
    | succ m ih =>
      rw [hfs, Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · obtain ⟨k, hk, hr⟩ := ih.1 h; exact ⟨k, Nat.le_succ_of_le hk, hr⟩
        · exact ⟨m + 1, le_rfl, h⟩
      · rintro ⟨k, hk, hr⟩
        rcases Nat.lt_or_ge k (m + 1) with hlt | hge
        · exact Or.inl (ih.2 ⟨k, Nat.le_of_lt_succ hlt, hr⟩)
        · obtain rfl : k = m + 1 := Nat.le_antisymm hk hge
          exact Or.inr hr
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ n, g n = bif fired n then 0 else n + 1 := ⟨_, fun _ => rfl⟩
  have hni : ¬ Function.Injective g := by
    intro hinj
    apply hnn
    rintro ⟨k, hk⟩
    have h1 : fired k = true := (fired_iff k).2 ⟨k, le_rfl, hk⟩
    have h2 : fired (k + 1) = true := (fired_iff (k + 1)).2 ⟨k, by omega, hk⟩
    have hgk : g k = g (k + 1) := by rw [hg, hg, h1, h2]; rfl
    have := hinj hgk
    omega
  obtain ⟨y, a, b, hab, ha, hb⟩ := H g hni
  have e : g a = g b := (show y = g a from ha).symm.trans (show y = g b from hb)
  cases hfa : fired a
  · cases hfb : fired b
    · exfalso
      have e' : a + 1 = b + 1 := by
        rw [hg, hg, hfa, hfb] at e
        exact e
      exact hab (by omega)
    · obtain ⟨k, -, hk⟩ := (fired_iff b).1 hfb
      exact ⟨k, hk⟩
  · obtain ⟨k, -, hk⟩ := (fired_iff a).1 hfa
    exact ⟨k, hk⟩

/-- `Statement:` if `y` has fan-in, not every step into `y` starts at `y`. -/
theorem not_noEntry_of_fanIn {y : α} (h : M.FanIn y) : ¬ ∀ a, M.step a y → a = y :=
  fun hF => let ⟨a, b, hab, ha, hb⟩ := h; hab ((hF a ha).trans (hF b hb).symm)

-- The `DecidableEq` binder is kept in the type on purpose, as for `not_fanIn_ofFun_iff_injective`.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, if `g y = y` and some `x ≠ y` arrives at `y` in `ofFun g`,
    `y` has fan-in. -/
theorem fanIn_ofFun_of_arrives [DecidableEq α] (g : α → α) {x y : α} (hy : g y = y)
    (hxy : x ≠ y) (h : (ofFun g).Arrives y x) : (ofFun g).FanIn y := by
  obtain ⟨n, hn⟩ := (arrives_ofFun_iff g y x).1 h
  induction n generalizing x with
  | zero => exact absurd hn hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    by_cases hgx : g x = y
    · exact ⟨x, y, hxy, hgx.symm, hy.symm⟩
    · exact ih hgx ((arrives_ofFun_iff g y (g x)).2 ⟨n, hn⟩) hn

/-- `Statement:` if `g` is one-to-one and `g y = y`, every point arriving at `y` in `ofFun g` is
    `y`. -/
theorem eq_of_arrives_ofFun_of_injective (g : α → α) (hg : Function.Injective g) {x y : α}
    (hy : g y = y) (h : (ofFun g).Arrives y x) : x = y := by
  obtain ⟨n, hn⟩ := (arrives_ofFun_iff g y x).1 h
  exact (hg.iterate n) (hn.trans (Function.iterate_fixed hy n).symm)

/-! ### § XVII. Orders on motions -/

variable (M) in
/-- `Statement:` `S` is UP-closed and OVER-closed. -/
def Closed (S : Set α) : Prop := M.UpClosed S ∧ M.StepClosed S

variable (M) in
/-- `Statement:` the sets closed under UP and OVER, as a complete sublattice of `Set α` (Mathlib
    `CompleteSublattice`): closed under arbitrary unions and intersections. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: built with Mathlib's `CompleteSublattice.mk'` from the two
-- closure conditions of a motion; Mathlib has the constructor, not this family of sets.
def closedSublattice : CompleteSublattice (Set α) :=
  CompleteSublattice.mk' {S | M.Closed S}
    (fun _ hs => ⟨fun x ⟨_, ht, hx⟩ y hy => ⟨_, ht, (hs ht).1 x hx y hy⟩,
                  fun x ⟨_, ht, hx⟩ b hb => ⟨_, ht, (hs ht).2 x hx b hb⟩⟩)
    (fun _ hs => ⟨fun x hx y hy t ht => (hs ht).1 x (hx t ht) y hy,
                  fun x hx b hb t ht => (hs ht).2 x (hx t ht) b hb⟩)

/-! #### § XVII-a. The closed-set lattice: a frame at every motion, Boolean under symmetric moves

`Reading:` standard terms: the closed sets are the open sets of an Alexandrov topology, a frame
(complete Heyting algebra); Boolean when UP and OVER are symmetric (`isCompl_closed`). A one-way step
does not decide it: `oneWay` has a closed set with no complement (`oneWay_not_complemented`), and the
`3`-cycle example after `oneWay_closed_iff` has only one-way steps and every closed set complemented.
The motion side: `ZeroParadox/State/QubitLogic.lean`. -/

variable (M) in
/-- `Statement:` `a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)` in `M.closedSublattice`, for every motion `M`. -/
theorem closed_inf_sup (a b c : M.closedSublattice) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  apply Subtype.ext
  exact Set.inter_union_distrib_left (a : Set α) b c

variable (M) in
/-- `Statement:` `a ⊓ sSup s ≤ ⨆ b ∈ s, a ⊓ b` in `M.closedSublattice` (the frame law). -/
theorem closed_inf_sSup (a : M.closedSublattice) (s : Set M.closedSublattice) :
    a ⊓ sSup s ≤ ⨆ b ∈ s, a ⊓ b := by
  intro x hx
  have hx' : x ∈ (a : Set α) ∧ x ∈ (↑(sSup s) : Set α) := hx
  rw [CompleteSublattice.coe_sSup] at hx'
  obtain ⟨hxa, hxs⟩ := hx'
  obtain ⟨_, ⟨b, hb, rfl⟩, hxb⟩ := hxs
  have : a ⊓ b ≤ ⨆ b ∈ s, a ⊓ b := le_iSup₂_of_le b hb le_rfl
  exact this ⟨hxa, hxb⟩

variable (M) in
/-- `Statement:` if UP and OVER are symmetric, the complement of a closed set is closed. -/
theorem closed_compl (hup : ∀ x y, y ∈ M.up x → x ∈ M.up y)
    (hst : ∀ a b, M.step a b → M.step b a) {S : Set α} (hS : M.Closed S) : M.Closed Sᶜ := by
  refine ⟨fun x hx y hy hyS => hx ?_, fun x hx b hb hbS => hx ?_⟩
  · exact hS.1 y hyS x (hup x y hy)
  · exact hS.2 b hbS x (hst x b hb)

variable (M) in
/-- `Statement:` if UP and OVER are symmetric, every `a : M.closedSublattice` has a complement. -/
theorem isCompl_closed (hup : ∀ x y, y ∈ M.up x → x ∈ M.up y)
    (hst : ∀ a b, M.step a b → M.step b a) (a : M.closedSublattice) :
    ∃ c : M.closedSublattice, IsCompl a c := by
  refine ⟨⟨(a : Set α)ᶜ, closed_compl M hup hst a.2⟩, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]; apply Subtype.ext
    exact Set.inter_compl_self (a : Set α)
  · rw [codisjoint_iff]; apply Subtype.ext
    exact Set.union_compl_self (a : Set α)

/-- `Statement:` for an involution `g`, `ofFun g` has symmetric UP and symmetric OVER. -/
theorem ofFun_involutive_symm (g : α → α) (hg : Function.Involutive g) :
    (∀ x y, y ∈ (ofFun g).up x → x ∈ (ofFun g).up y) ∧
    (∀ a b, (ofFun g).step a b → (ofFun g).step b a) := by
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · have h' : y = x := Part.mem_some_iff.1 h
    subst h'; exact Part.mem_some _
  · show a = g b
    have h' : b = g a := h
    rw [h', hg]

/-- the motion on `Bool` with trivial UP and the single one-way step `false → true`. -/
def oneWay : Motion Bool := ofTotal id (fun _ => rfl) (fun a b => a = false ∧ b = true)

/-- `Statement:` `oneWay.Closed {true}`. -/
theorem oneWay_closed_true : oneWay.Closed {true} :=
  ⟨fun x hx y hy => by
    have : y = x := Part.mem_some_iff.1 hy
    rw [this]; exact hx,
   fun x hx b hb => hb.2⟩

/-- `Statement:` `{true}` has no complement in `oneWay.closedSublattice`.
    `Reading:` CONTROL for `isCompl_closed`: drop symmetry and complements can fail. -/
theorem oneWay_not_complemented :
    ¬ ∃ c : oneWay.closedSublattice,
      IsCompl (⟨{true}, oneWay_closed_true⟩ : oneWay.closedSublattice) c := by
  rintro ⟨c, hd, hc⟩
  have hd' : ({true} ∩ (c : Set Bool)) = ∅ := congrArg Subtype.val (disjoint_iff.1 hd)
  have hc' : ({true} ∪ (c : Set Bool)) = Set.univ := congrArg Subtype.val (codisjoint_iff.1 hc)
  have hf : false ∈ (c : Set Bool) := by
    have : false ∈ ({true} ∪ (c : Set Bool)) := by rw [hc']; trivial
    simpa using this
  have ht : true ∈ (c : Set Bool) := c.2.2 false hf true ⟨rfl, rfl⟩
  have : true ∈ ({true} ∩ (c : Set Bool)) := ⟨rfl, ht⟩
  rw [hd'] at this; exact this

/-- `Statement:` `oneWay.Closed S ↔ S = ∅ ∨ S = {true} ∨ S = Set.univ`.
    `Reading:` the three-element chain, a Heyting algebra that is not Boolean. -/
theorem oneWay_closed_iff (S : Set Bool) :
    oneWay.Closed S ↔ S = ∅ ∨ S = {true} ∨ S = Set.univ := by
  constructor
  · rintro ⟨-, hs⟩
    by_cases hf : false ∈ S
    · have ht : true ∈ S := hs false hf true ⟨rfl, rfl⟩
      right; right; ext b; cases b <;> simp [hf, ht]
    · by_cases ht : true ∈ S
      · right; left; ext b; cases b <;> simp [hf, ht]
      · left; ext b; cases b <;> simp [hf, ht]
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
    · exact oneWay_closed_true
    · exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

-- Statement: CONTROL: on `Fin 3` with trivial UP and the step `b = a + 1`, no step has a reverse
-- step, and every element of `closedSublattice` has a complement.
example :
    let M : Motion (Fin 3) := ofTotal id (fun _ => rfl) (fun a b => b = a + 1)
    (∀ a b, M.step a b → ¬ M.step b a) ∧
      ∀ a : M.closedSublattice, ∃ c : M.closedSublattice, IsCompl a c := by
  intro M
  have back : ∀ x : Fin 3, x ≠ x + 1 + 1 := by decide
  have key : ∀ x : Fin 3, x + 1 + 1 + 1 = x := by decide
  refine ⟨fun a b hab hba => ?_, fun a => ?_⟩
  · have h1 : b = a + 1 := hab
    have h2 : a = b + 1 := hba
    exact back a (h1 ▸ h2)
  have hc : M.Closed (a : Set (Fin 3))ᶜ := by
    refine ⟨fun x hx y hy hyS => hx ?_, fun x hx b hb hbS => hx ?_⟩
    · have hyx : y = x := Part.mem_some_iff.1 hy
      exact hyx ▸ hyS
    · have hb' : b = x + 1 := hb
      have h1 := a.2.2 b hbS (b + 1) rfl
      have h2 := a.2.2 (b + 1) h1 (b + 1 + 1) rfl
      rwa [hb', key] at h2
  refine ⟨⟨_, hc⟩, ?_, ?_⟩
  · rw [disjoint_iff]; apply Subtype.ext
    exact Set.inter_compl_self (a : Set (Fin 3))
  · rw [codisjoint_iff]; apply Subtype.ext
    exact Set.union_compl_self (a : Set (Fin 3))

section
-- [ZP port] Lean 4.35: `subset_rfl`/`Subset.trans` on `Set` now go through
-- `Set.instCompleteAtomicBooleanAlgebra`, which carries `Classical.choice`; erasing the two
-- Boolean-algebra instances here routes them through the choice-free `Set.instDistribLattice`.
attribute [-instance] Set.instCompleteAtomicBooleanAlgebra Set.instBooleanAlgebra

/-- `Statement:` `restrictInclusion` along `S ⊆ S` is the identity. -/
theorem restrictInclusion_refl {S : Set α} (hS : M.UpClosed S) (x : S) :
    M.restrictInclusion hS hS subset_rfl x = x := rfl

/-- `Statement:` `restrictInclusion` along `U ⊆ T` then `T ⊆ S` is `restrictInclusion` along
    `U ⊆ S`. -/
theorem restrictInclusion_trans {S T U : Set α} (hS : M.UpClosed S) (hT : M.UpClosed T)
    (hU : M.UpClosed U) (hTS : T ⊆ S) (hUT : U ⊆ T) (x : U) :
    M.restrictInclusion hS hT hTS (M.restrictInclusion hT hU hUT x) =
      M.restrictInclusion hS hU (hUT.trans hTS) x := rfl

end

/-- `Statement:` `M ≤ N` when `M` and `N` have the same UP and every step of `M` is a step of `N`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: an order on the die's own record `Motion`: equality of the
-- UP leg and inclusion of the OVER relation; Mathlib orders relations by `≤` on `α → α → Prop`, not
-- this pair.
instance instLE : LE (Motion α) :=
  ⟨fun M N => M.up = N.up ∧ ∀ a b, M.step a b → N.step a b⟩

/-- `Statement:` that `≤` is a partial order on the motions of `α`. -/
instance instPartialOrder : PartialOrder (Motion α) where
  le_refl _ := ⟨rfl, fun _ _ h => h⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun a b h => h₂.2 a b (h₁.2 a b h)⟩
  le_antisymm M N h₁ h₂ := by
    obtain ⟨u, hu, s⟩ := M
    obtain ⟨u', hu', s'⟩ := N
    obtain ⟨rfl, h12⟩ := h₁
    have hs : s = s' := funext fun a => funext fun b => propext ⟨h12 a b, h₂.2 a b⟩
    subst hs
    rfl

variable {N : Motion α}

/-- `Statement:` if `M ≤ N`, the identity is a relation homomorphism from `M`'s steps to `N`'s. -/
def leHom (h : M ≤ N) : M.step →r N.step := ⟨id, fun {a b} hab => h.2 a b hab⟩

/-- `Statement:` if `M ≤ N`, `M` and `N` have the same landings. -/
theorem isLanding_iff_of_le (h : M ≤ N) (y : α) : M.IsLanding y ↔ N.IsLanding y := by
  unfold IsLanding
  rw [h.1]

/-- `Statement:` if `M ≤ N` and every step of `N` into `y` starts at `y`, so does every step of `M`. -/
theorem noEntry_anti (h : M ≤ N) (y : α) :
    (∀ a, N.step a y → a = y) → ∀ a, M.step a y → a = y :=
  fun hN a ha => hN a (h.2 a y ha)

/-- `Statement:` if `M ≤ N` and every step of `N` out of `y` ends at `y`, so does every step of `M`. -/
theorem noExit_anti (h : M ≤ N) (y : α) :
    (∀ b, N.step y b → b = y) → ∀ b, M.step y b → b = y :=
  fun hN b hb => hN b (h.2 y b hb)

/-- `Statement:` if `M ≤ N` and no step of `N` leaves `y`, no step of `M` leaves `y`. -/
theorem noStepAt_anti (h : M ≤ N) (y : α) : N.NoStepAt y → M.NoStepAt y :=
  fun hN b hb => hN b (h.2 y b hb)

/-- `Statement:` if `M ≤ N` and `y` steps elsewhere in `M`, it steps elsewhere in `N`. -/
theorem leavesAt_mono (h : M ≤ N) (y : α) : M.LeavesAt y → N.LeavesAt y :=
  fun ⟨b, hb, hne⟩ => ⟨b, h.2 y b hb, hne⟩

/-- `Statement:` if `M ≤ N` and `y` has fan-in in `M`, it has fan-in in `N`. -/
theorem fanIn_mono (h : M ≤ N) (y : α) : M.FanIn y → N.FanIn y :=
  fun ⟨a, b, hab, ha, hb⟩ => ⟨a, b, hab, h.2 a y ha, h.2 b y hb⟩

/-- `Statement:` if `M ≤ N` and the corner of `M` fires, the corner of `N` fires. -/
theorem corner_mono (h : M ≤ N) : M.Corner → N.Corner := by
  rintro ⟨y, b, z, hy, hs, hz, hne⟩
  refine ⟨y, b, z, (isLanding_iff_of_le h y).1 hy, h.2 y b hs, ?_, hne⟩
  rw [← h.1]
  exact hz

/-- `Statement:` if `M ≤ N` and `M` climbs, `N` climbs. -/
theorem climb_mono (h : M ≤ N) : M.Climb → N.Climb := by
  rintro ⟨y, b, z, hy, hs, hz, h1, h2⟩
  refine ⟨y, b, z, (isLanding_iff_of_le h y).1 hy, h.2 y b hs, ?_, h1, h2⟩
  rw [← h.1]
  exact hz

/-- `Statement:` INVARIANT: `M.reverse ≤ N.reverse` iff `M ≤ N`. -/
theorem reverse_le_iff : M.reverse ≤ N.reverse ↔ M ≤ N :=
  ⟨fun h => ⟨h.1, fun a b hab => h.2 b a hab⟩, fun h => ⟨h.1, fun a b hab => h.2 b a hab⟩⟩

/-! ### § XVIII. Quotients of a motion -/

variable (M) in
/-- `Statement:` related starts have related successors: if `s a a'` and `a` steps to `b`, then `a'`
    steps to some `b'` with `s b b'`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: for a setoid, a bisimulation of a relation step (the back
-- clause follows by symmetry; `DieCannotBe.lean` § XXII); Mathlib's `IsBisimulation` is stated for
-- `Stream'`, `Seq` and `Computation`, `StateTransition.Respects` for `Option`-valued steps, and
-- `Quotient.map'` takes a function; the dated search is in `LEAN_CUSTOM_REGISTRY.md`.
def StepCompat (s : Setoid α) : Prop :=
  ∀ a a' b, s.r a a' → M.step a b → ∃ b', M.step a' b' ∧ s.r b b'

variable (M) in
/-- `Statement:` on the classes of `s`, UP the identity and OVER Mathlib's `Relation.Map` of `M`'s
    OVER along the class map. `M`'s UP is not carried to the classes (`quotUp` carries it under
    `UpCompat`). -/
-- [ZP-CUSTOM] no Mathlib analog | reason: pairs the identity UP with Mathlib's `Relation.Map` of the
-- step along `Quotient.mk`; Mathlib has the image relation, not the motion.
def quot (s : Setoid α) : Motion (Quotient s) :=
  ofTotal id (fun _ => rfl) (Relation.Map M.step (Quotient.mk s) (Quotient.mk s))

variable (M) in
/-- `Statement:` the class map is a relation homomorphism (Mathlib `RelHom`) from `M`'s steps to the
    quotient's, for every setoid. -/
def quotHom (s : Setoid α) : M.step →r (M.quot s).step :=
  ⟨Quotient.mk s, fun {a b} h => ⟨a, b, h, rfl, rfl⟩⟩

/-- `Statement:` if `s` is step-compatible, the class of `a` steps to `Y` iff `a` steps to some `b`
    in `Y`; both directions. -/
theorem quot_step_mk_iff {s : Setoid α} (h : M.StepCompat s) (a : α) (Y : Quotient s) :
    (M.quot s).step (Quotient.mk s a) Y ↔ ∃ b, M.step a b ∧ Quotient.mk s b = Y := by
  constructor
  · rintro ⟨a', b, hst, ha', rfl⟩
    obtain ⟨b', hb', hbb'⟩ := h a' a b (Quotient.exact ha') hst
    exact ⟨b', hb', (Quotient.sound hbb').symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨a, b, hb, rfl, rfl⟩

/-- `Statement:` if `s` is step-compatible, the class of `a` steps to itself only iff some successor of
    `a` is related to `a` and every successor of `a` is; both directions. -/
theorem quot_selfOnlyAt_mk_iff {s : Setoid α} (h : M.StepCompat s) (a : α) :
    (M.quot s).SelfOnlyAt (Quotient.mk s a) ↔
      (∃ b, M.step a b ∧ s.r b a) ∧ ∀ b, M.step a b → s.r b a := by
  unfold SelfOnlyAt
  rw [quot_step_mk_iff h]
  constructor
  · rintro ⟨⟨b, hb, he⟩, hall⟩
    exact ⟨⟨b, hb, Quotient.exact he⟩,
      fun c hc => Quotient.exact (hall _ ((quot_step_mk_iff h a _).2 ⟨c, hc, rfl⟩))⟩
  · rintro ⟨⟨b, hb, hba⟩, hall⟩
    refine ⟨⟨b, hb, Quotient.sound hba⟩, fun Y hY => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (quot_step_mk_iff h a Y).1 hY
    exact Quotient.sound (hall c hc)

/-- `Statement:` if `g` sends related points to related points (the hypothesis of Mathlib's
    `Quotient.map'`), `s` is step-compatible for `ofFun g`. -/
theorem stepCompat_ofFun {g : α → α} {s : Setoid α} (hg : ∀ a b, s.r a b → s.r (g a) (g b)) :
    (ofFun g).StepCompat s := fun a a' b h hb =>
  ⟨g a', rfl, show s.r b (g a') from (show b = g a from hb) ▸ hg a a' h⟩

/-- `Statement:` under the same hypothesis, OVER of the quotient of `ofFun g` is OVER of
    `ofFun (Quotient.map' g hg)`; both directions. -/
theorem quot_ofFun_step_iff {g : α → α} {s : Setoid α} (hg : ∀ a b, s.r a b → s.r (g a) (g b))
    (X Y : Quotient s) : ((ofFun g).quot s).step X Y ↔ (ofFun (Quotient.map' g hg)).step X Y := by
  induction X using Quotient.ind with
  | _ a =>
    rw [quot_step_mk_iff (stepCompat_ofFun hg)]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (show b = g a from hb) ▸ rfl
    · intro h
      exact ⟨g a, rfl, h.symm⟩

-- Statement: CONTROL: on `Fin 3` with classes `{0, 1}` and `{2}`, the map `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`
-- does not send related points to related points; the quotient steps the class of `0` to itself and
-- elsewhere, and that class, read at its representative `1`, steps to itself while `1` has no
-- successor in it (so `quot_step_mk_iff` fails at `1`).
example : let s : Setoid (Fin 3) := Setoid.ker fun x : Fin 3 => decide (x = 2)
    let g : Fin 3 → Fin 3 := fun x => if x = 1 then 2 else x
    (¬ ∀ a b, s.r a b → s.r (g a) (g b)) ∧
    ((ofFun g).quot s).step (Quotient.mk s 0) (Quotient.mk s 0) ∧
    ((ofFun g).quot s).LeavesAt (Quotient.mk s 0) ∧
    ((ofFun g).quot s).step (Quotient.mk s 1) (Quotient.mk s 0) ∧
    ¬ ∃ b, (ofFun g).step 1 b ∧ Quotient.mk s b = Quotient.mk s 0 := by
  intro s g
  have k0 : ¬ s.r 2 0 := by show ¬ (decide ((2 : Fin 3) = 2) = decide ((0 : Fin 3) = 2)); decide
  have k1 : ¬ s.r 0 2 := by show ¬ (decide ((0 : Fin 3) = 2) = decide ((2 : Fin 3) = 2)); decide
  refine ⟨fun h => k1 (h 0 1 (by show decide _ = decide _; decide)), ⟨0, 0, rfl, rfl, rfl⟩,
    ⟨Quotient.mk s 2, ⟨1, 2, rfl, Quotient.sound (by show decide _ = decide _; decide), rfl⟩,
      fun h => k0 (Quotient.exact h)⟩,
    ⟨0, 0, rfl, Quotient.sound (by show decide _ = decide _; decide), rfl⟩, ?_⟩
  rintro ⟨b, hb, he⟩
  have hb' : b = 2 := hb
  subst hb'
  exact k0 (Quotient.exact he)

variable (M) in
/-- `Statement:` related points have related UP values: if `s a a'` and `y ∈ up a`, then some
    `y' ∈ up a'` has `s y y'`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: the UP-leg twin of `StepCompat`, for a partial map
-- (Mathlib `Part`) and a setoid; the dated search is in `LEAN_CUSTOM_REGISTRY.md`.
def UpCompat (s : Setoid α) : Prop :=
  ∀ a a' y, s.r a a' → y ∈ M.up a → ∃ y', y' ∈ M.up a' ∧ s.r y y'

-- Statement: under `UpCompat`, related points have UP defined at both or at neither.
example {s : Setoid α} (h : M.UpCompat s) {a a' : α} (r : s.r a a') :
    (M.up a).Dom ↔ (M.up a').Dom := by
  rw [Part.dom_iff_mem, Part.dom_iff_mem]
  exact ⟨fun ⟨y, hy⟩ => let ⟨y', hy', _⟩ := h a a' y r hy; ⟨y', hy'⟩,
    fun ⟨y', hy'⟩ => let ⟨y, hy, _⟩ := h a' a y' (s.symm r) hy'; ⟨y, hy⟩⟩

/-- `Statement:` under `UpCompat`, related points have the same UP after the class map. -/
theorem upCompat_map_eq {s : Setoid α} (h : M.UpCompat s) {a a' : α} (r : s.r a a') :
    (M.up a).map (Quotient.mk s) = (M.up a').map (Quotient.mk s) := by
  apply Part.ext
  intro Z
  simp only [Part.mem_map_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨y', hy', hyy'⟩ := h a a' y r hy
    exact ⟨y', hy', (Quotient.sound hyy').symm⟩
  · rintro ⟨y', hy', rfl⟩
    obtain ⟨y, hy, hyy⟩ := h a' a y' (s.symm r) hy'
    exact ⟨y, hy, (Quotient.sound hyy).symm⟩

variable (M) in
/-- `Statement:` under `UpCompat`, on the classes of `s`: UP the class of `up a` at the class of `a`
    (`up_idem` descends), OVER as in `quot`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: `Quotient.lift` of `Part.map` of the UP leg along
-- `Quotient.mk`, paired with `quot`'s OVER; Mathlib has the lift, not a partial map on the classes.
def quotUp (s : Setoid α) (h : M.UpCompat s) : Motion (Quotient s) where
  up := fun X => Quotient.lift (fun a => (M.up a).map (Quotient.mk s))
    (fun _ _ r => upCompat_map_eq h r) X
  up_idem := by
    intro X Y hY
    induction X using Quotient.ind with
    | _ a =>
      obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).1 hY
      exact (Part.mem_map_iff _).2 ⟨y, M.up_idem a y hy, rfl⟩
  step := Relation.Map M.step (Quotient.mk s) (Quotient.mk s)

/-- `Statement:` UP of `quotUp` at the class of `a` is defined with value `Y` iff some `y ∈ up a` has
    class `Y`; both directions. -/
theorem mem_quotUp_up_mk_iff {s : Setoid α} (h : M.UpCompat s) (a : α) (Y : Quotient s) :
    Y ∈ (M.quotUp s h).up (Quotient.mk s a) ↔ ∃ y, y ∈ M.up a ∧ Quotient.mk s y = Y :=
  Part.mem_map_iff _

/-- `Statement:` the class of `a` is a landing of `quotUp` iff some `y ∈ up a` is related to `a`;
    both directions. -/
theorem isLanding_quotUp_mk_iff {s : Setoid α} (h : M.UpCompat s) (a : α) :
    (M.quotUp s h).IsLanding (Quotient.mk s a) ↔ ∃ y, y ∈ M.up a ∧ s.r y a := by
  unfold IsLanding
  rw [mem_quotUp_up_mk_iff]
  exact ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, Quotient.exact he⟩,
    fun ⟨y, hy, hr⟩ => ⟨y, hy, Quotient.sound hr⟩⟩

/-- `Statement:` if `a` is a landing, its class is a landing of `quotUp`. One way: the converse is
    refuted by the `Fin 3` example below. -/
theorem isLanding_quotUp_mk {s : Setoid α} (h : M.UpCompat s) {a : α} (ha : M.IsLanding a) :
    (M.quotUp s h).IsLanding (Quotient.mk s a) :=
  (isLanding_quotUp_mk_iff h a).2 ⟨a, ha, s.refl a⟩

/-- `Statement:` OVER of `quotUp` is OVER of `quot`. -/
theorem quotUp_step {s : Setoid α} (h : M.UpCompat s) : (M.quotUp s h).step = (M.quot s).step :=
  rfl

/-- `Statement:` if UP is the identity, `UpCompat` holds for every setoid. -/
theorem upCompat_of_up_eq_some (hu : ∀ x, M.up x = Part.some x) (s : Setoid α) : M.UpCompat s :=
  fun _ a' _ r hy => ⟨a', by rw [hu]; exact Part.mem_some a',
    by rw [hu] at hy; rw [Part.mem_some_iff.1 hy]; exact r⟩

/-- `Statement:` if UP is the identity, `quotUp` is `quot`. -/
theorem quotUp_eq_quot (hu : ∀ x, M.up x = Part.some x) (s : Setoid α) :
    M.quotUp s (upCompat_of_up_eq_some hu s) = M.quot s := by
  unfold quotUp quot ofTotal
  congr 1
  funext X
  induction X using Quotient.ind with
  | _ a =>
    show (M.up a).map (Quotient.mk s) = Part.some (Quotient.mk s a)
    rw [hu, Part.map_some]

/-- `Statement:` a total idempotent `r` sending related points to related points gives `UpCompat`
    for `ofTotal r`. -/
theorem upCompat_ofTotal {r : α → α} (hr : ∀ x, r (r x) = r x) (st : α → α → Prop) {s : Setoid α}
    (hs : ∀ a b, s.r a b → s.r (r a) (r b)) : (ofTotal r hr st).UpCompat s :=
  fun a a' _ h hy => ⟨r a', Part.mem_some _, (Part.mem_some_iff.1 hy) ▸ hs a a' h⟩

-- Statement: `ofFun g` has the identity UP, so its `quotUp` is its `quot`.
example (g : α → α) (s : Setoid α) :
    (ofFun g).quotUp s (upCompat_of_up_eq_some (M := ofFun g) (fun _ => rfl) s) =
      (ofFun g).quot s :=
  quotUp_eq_quot (fun _ => rfl) s

-- Statement: MEMBER with a non-identity UP: on `Fin 3` with classes `{0, 1}` and `{2}`, `r` sends `1`
-- to `0` and fixes `0`, `2`; `UpCompat` holds, the class of `1` is a landing of `quotUp`, and `1` is
-- not a landing (the converse of `isLanding_quotUp_mk` fails).
example : let s : Setoid (Fin 3) := Setoid.ker fun x : Fin 3 => decide (x = 2)
    let r : Fin 3 → Fin 3 := fun x => if x = 1 then 0 else x
    ∃ hr : ∀ x, r (r x) = r x, ∃ h : (ofTotal r hr (fun _ _ => False)).UpCompat s,
      ((ofTotal r hr (fun _ _ => False)).quotUp s h).IsLanding (Quotient.mk s 1) ∧
      ¬ (ofTotal r hr (fun _ _ => False)).IsLanding 1 := by
  intro s r
  have hr : ∀ x, r (r x) = r x := by decide
  have hs : ∀ a b : Fin 3, decide (a = 2) = decide (b = 2) →
      decide ((if a = 1 then 0 else a) = 2) = decide ((if b = 1 then 0 else b) = 2) := by decide
  refine ⟨hr, upCompat_ofTotal hr _ (fun a b h => hs a b h), ?_, ?_⟩
  · rw [isLanding_quotUp_mk_iff]
    exact ⟨0, Part.mem_some _, by show decide _ = decide _; decide⟩
  · intro h
    exact absurd (Part.mem_some_iff.1 h) (by decide)

-- Statement: CONTROL: on the same classes, `r` sending `1` to `2` (and fixing `0`, `2`) is idempotent
-- and not `UpCompat`: `0` and `1` are related, their UP values `0` and `2` are not.
example : let s : Setoid (Fin 3) := Setoid.ker fun x : Fin 3 => decide (x = 2)
    let r : Fin 3 → Fin 3 := fun x => if x = 1 then 2 else x
    ∃ hr : ∀ x, r (r x) = r x, ¬ (ofTotal r hr (fun _ _ => False)).UpCompat s := by
  intro s r
  have hr : ∀ x, r (r x) = r x := by decide
  refine ⟨hr, fun h => ?_⟩
  obtain ⟨y', hy', hr'⟩ := h 0 1 0 (by show decide _ = decide _; decide) (Part.mem_some _)
  have : y' = 2 := Part.mem_some_iff.1 hy'
  subst this
  exact absurd hr' (by show ¬ (decide _ = decide _); decide)

end Motion

/-! ### § XIX. Maps of motions with the UP leg: strict, lax, and the back clause -/

namespace Motion

variable {α β γ δ : Type*}

/-- `Statement:` `f` sends UP values at `x` to UP values at `f x`. `Reading:` the square commuting up
    to the restriction order of Cockett and Lack, TCS 270 (2002), § 2.1.4, p. 230 (`upLax_iff_le`). -/
def UpLax (M : Motion α) (N : Motion β) (f : α → β) : Prop :=
  ∀ x y, y ∈ M.up x → f y ∈ N.up (f x)

/-- `Statement:` UP at `f x` in `N` is UP at `x` in `M` mapped by `f`, at every `x`. `Reading:` the
    UP square commutes in Par; for carriers in `Type`, it is Mathlib's coalgebra morphism for the
    functor `Part` (next `example`). -/
def UpStrict (M : Motion α) (N : Motion β) (f : α → β) : Prop :=
  ∀ x, N.up (f x) = (M.up x).map f

-- Statement: for carriers in `Type`, `UpStrict` is `CategoryTheory.Endofunctor.Coalgebra.Hom` for
-- `ofTypeFunctor Part`, with UP as the structure map; both directions.
example {α β : Type} (M : Motion α) (N : Motion β) (f : α → β) :
    UpStrict M N f ↔
      ∃ h : CategoryTheory.Endofunctor.Coalgebra.Hom (F := CategoryTheory.ofTypeFunctor Part)
        ⟨α, TypeCat.ofHom M.up⟩ ⟨β, TypeCat.ofHom N.up⟩,
        h.f = TypeCat.ofHom f := by
  constructor
  · intro h
    refine ⟨⟨TypeCat.ofHom f, ?_⟩, rfl⟩
    ext x
    exact (h x).symm
  · rintro ⟨⟨g, hg⟩, rfl⟩ x
    exact (CategoryTheory.ConcreteCategory.congr_hom hg x).symm

/-- `Statement:` every step out of `f a` in `N` is the image under `f` of a step out of `a` in `M`.
    `Reading:` with step preservation, Rutten's homomorphism of transition systems, TCS 249 (2000),
    p. 10, conditions 1–2 ("functional bisimulations", p. 13). -/
def StepBack (M : Motion α) (N : Motion β) (f : α → β) : Prop :=
  ∀ a c, N.step (f a) c → ∃ b, M.step a b ∧ f b = c

-- Reading: `StepBack` also resembles the back condition of a bounded morphism (p-morphism) of modal
-- logic: the zag clause of Blackburn and van Benthem, *Modal Logic: A Semantic Perspective*,
-- Definition 3.4 (p. 13 of the copy consulted, a 2005 preprint of a handbook chapter).

-- Statement: `StepBack` is `Relation.Fibration` of the reversed steps, by `Iff.rfl`.
example (M : Motion α) (N : Motion β) (f : α → β) :
    StepBack M N f ↔ Relation.Fibration M.reverse.step N.reverse.step f := Iff.rfl

/-- `Statement:` a strict map of motions: a map carrying steps to steps, with `UpStrict`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: a Mathlib `RelHom` on the OVER leg paired with a commuting
-- square on the partial UP leg; Mathlib has each half separately (`RelHom`, and
-- `Endofunctor.Coalgebra.Hom` for `Part`). For carriers in one universe, with the back clause
-- added, the pair is Mathlib's `Endofunctor.Coalgebra.Hom` for `Part × Set` (`coalgHom_iff`, § XX);
-- without it, not.
structure Hom (M : Motion α) (N : Motion β) where
  /-- The underlying map. -/
  toFun : α → β
  /-- Steps go to steps. -/
  map_step : ∀ {a b}, M.step a b → N.step (toFun a) (toFun b)
  /-- The UP square commutes. -/
  map_up : UpStrict M N toFun

/-- `Statement:` a lax map of motions: a map carrying steps to steps, with `UpLax`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: as `Motion.Hom`, with the UP square lax in the restriction
-- order.
structure LaxHom (M : Motion α) (N : Motion β) where
  /-- The underlying map. -/
  toFun : α → β
  /-- Steps go to steps. -/
  map_step : ∀ {a b}, M.step a b → N.step (toFun a) (toFun b)
  /-- UP values go to UP values. -/
  map_up : UpLax M N toFun

variable {M : Motion α} {N : Motion β} {P : Motion γ}

/-- `Statement:` `UpLax` iff, at every `x`, UP at `x` mapped by `f` is `≤` UP at `f x` in `Part`'s
    order; both directions. -/
theorem upLax_iff_le (f : α → β) : UpLax M N f ↔ ∀ x, (M.up x).map f ≤ N.up (f x) := by
  constructor
  · intro h x z hz
    obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).1 hz
    exact h x y hy
  · intro h x y hy
    exact h x (f y) ((Part.mem_map_iff _).2 ⟨y, hy, rfl⟩)

/-- `Statement:` `UpStrict` gives `UpLax`; one way (the NO-GO `example` "lax is not strict" below). -/
theorem upStrict_upLax {f : α → β} (h : UpStrict M N f) : UpLax M N f :=
  fun x y hy => by rw [h x]; exact Part.mem_map f hy

/-- `Statement:` `UpStrict` iff `UpLax` and, at every `x`, UP defined at `f x` in `N` gives UP defined
    at `x` in `M`; both directions. -/
theorem upStrict_iff {f : α → β} :
    UpStrict M N f ↔ UpLax M N f ∧ ∀ x, (N.up (f x)).Dom → (M.up x).Dom := by
  constructor
  · intro h
    refine ⟨upStrict_upLax h, fun x hd => ?_⟩
    rw [h x] at hd
    exact hd
  · rintro ⟨hl, hd⟩ x
    apply Part.ext
    intro z
    constructor
    · intro hz
      have hdom : (M.up x).Dom := hd x (Part.dom_iff_mem.2 ⟨z, hz⟩)
      have hy := Part.get_mem hdom
      rw [Part.mem_unique hz (hl x _ hy)]
      exact Part.mem_map f hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).1 hz
      exact hl x y hy

/-- `Statement:` if UP of `M` is total, `UpLax` gives `UpStrict`. -/
theorem upStrict_of_upLax_of_upTotal {f : α → β} (hM : M.UpTotal) (h : UpLax M N f) :
    UpStrict M N f :=
  upStrict_iff.2 ⟨h, fun x _ => hM x⟩

/-- `Statement:` a strict map is a lax map with the same underlying map. -/
def Hom.toLax (φ : Hom M N) : LaxHom M N := ⟨φ.toFun, φ.map_step, upStrict_upLax φ.map_up⟩

/-- `Statement:` if UP of `M` is total, a lax map is a strict map with the same underlying map. -/
def LaxHom.toHomOfUpTotal (hM : M.UpTotal) (φ : LaxHom M N) : Hom M N :=
  ⟨φ.toFun, φ.map_step, upStrict_of_upLax_of_upTotal hM φ.map_up⟩

/-- `Statement:` the identity is a strict map. -/
def Hom.id (M : Motion α) : Hom M M :=
  ⟨fun x => x, fun h => h, fun _ => (Part.map_id' (fun _ => rfl) _).symm⟩

/-- `Statement:` strict maps compose. -/
def Hom.comp (ψ : Hom N P) (φ : Hom M N) : Hom M P :=
  ⟨ψ.toFun ∘ φ.toFun, fun h => ψ.map_step (φ.map_step h), fun x => by
    show P.up (ψ.toFun (φ.toFun x)) = _
    rw [ψ.map_up, φ.map_up, Part.map_map]⟩

/-- `Statement:` the identity is a left unit, by `rfl`. -/
theorem Hom.id_comp (φ : Hom M N) : (Hom.id N).comp φ = φ := rfl

/-- `Statement:` the identity is a right unit, by `rfl`. -/
theorem Hom.comp_id (φ : Hom M N) : φ.comp (Hom.id M) = φ := rfl

/-- `Statement:` composition is associative, by `rfl`. -/
theorem Hom.comp_assoc {Q : Motion δ} (χ : Hom P Q) (ψ : Hom N P) (φ : Hom M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

/-- `Statement:` the identity is a lax map. -/
def LaxHom.id (M : Motion α) : LaxHom M M := ⟨fun x => x, fun h => h, fun _ _ h => h⟩

/-- `Statement:` lax maps compose. -/
def LaxHom.comp (ψ : LaxHom N P) (φ : LaxHom M N) : LaxHom M P :=
  ⟨ψ.toFun ∘ φ.toFun, fun h => ψ.map_step (φ.map_step h),
    fun x y hy => ψ.map_up _ _ (φ.map_up x y hy)⟩

/-- `Statement:` `toLax` preserves composition, by `rfl`. -/
theorem Hom.toLax_comp (ψ : Hom N P) (φ : Hom M N) : (ψ.comp φ).toLax = ψ.toLax.comp φ.toLax := rfl

/-- `Statement:` a strict map is, with the same underlying map, a strict map of the reverses. -/
def Hom.reverse (φ : Hom M N) : Hom M.reverse N.reverse := ⟨φ.toFun, fun h => φ.map_step h, φ.map_up⟩

/-- `Statement:` reversing a strict map twice returns it, by `rfl`. -/
theorem Hom.reverse_reverse (φ : Hom M N) : φ.reverse.reverse = φ := rfl

/-- `Statement:` reversal preserves composition, by `rfl`. -/
theorem Hom.reverse_comp (ψ : Hom N P) (φ : Hom M N) :
    (ψ.comp φ).reverse = ψ.reverse.comp φ.reverse := rfl

/-- `Statement:` if UP is the identity on both motions, a relation homomorphism (Mathlib `RelHom`) of
    the steps is a strict map. -/
def ofRelHomIdUp (hM : ∀ x, M.up x = Part.some x) (hN : ∀ y, N.up y = Part.some y)
    (φ : M.step →r N.step) : Hom M N :=
  ⟨φ, fun h => φ.map_rel h, fun x => by rw [hM, hN, Part.map_some]⟩

/-- `Statement:` `c` semiconjugates `A` to `B` iff some strict map from `ofFun A` to `ofFun B` has
    underlying map `c`; both directions. -/
theorem semiconj_iff_exists_hom (A : α → α) (B : β → β) (c : α → β) :
    Function.Semiconj c A B ↔ ∃ φ : Hom (ofFun A) (ofFun B), φ.toFun = c := by
  rw [semiconj_iff_exists_relHom]
  constructor
  · rintro ⟨φ, rfl⟩; exact ⟨ofRelHomIdUp (fun _ => rfl) (fun _ => rfl) φ, rfl⟩
  · rintro ⟨φ, rfl⟩; exact ⟨⟨φ.toFun, φ.map_step⟩, rfl⟩

/-- `Statement:` every strict map from `ofFun A` to `ofFun B` has the back clause. -/
theorem stepBack_ofFun {A : α → α} {B : β → β} (φ : Hom (ofFun A) (ofFun B)) :
    StepBack (ofFun A) (ofFun B) φ.toFun :=
  fun a c (hc : c = B (φ.toFun a)) =>
    ⟨A a, rfl, (φ.map_step (a := a) (b := A a) rfl).symm ▸ hc.symm⟩

section transfer
variable (φ : LaxHom M N)
include φ

/-- `Statement:` along a lax map, a landing goes to a landing. -/
theorem LaxHom.isLanding {y : α} (hy : M.IsLanding y) : N.IsLanding (φ.toFun y) := φ.map_up y y hy

/-- `Statement:` along a lax map, if `M` has a landing, `N` has one. -/
theorem LaxHom.hasLanding : M.HasLanding → N.HasLanding := fun ⟨_, hy⟩ => ⟨_, φ.isLanding hy⟩

/-- `Statement:` along a lax map, if OVER exists from a landing of `M`, it exists from a landing of `N`. -/
theorem LaxHom.overAtLanding : M.OverAtLanding → N.OverAtLanding :=
  fun ⟨_, _, hy, hs⟩ => ⟨_, _, φ.isLanding hy, φ.map_step hs⟩

/-- `Statement:` along an onto lax map, if UP of `M` is total, UP of `N` is total. -/
theorem LaxHom.upTotal (hs : Function.Surjective φ.toFun) (hM : M.UpTotal) : N.UpTotal := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact Part.dom_iff_mem.2 ⟨_, φ.map_up x _ (Part.get_mem (hM x))⟩

/-- `Statement:` along a one-to-one lax map, if the corner of `M` fires, the corner of `N` fires. -/
theorem LaxHom.corner (hi : Function.Injective φ.toFun) : M.Corner → N.Corner :=
  fun ⟨_, b, z, hy, hs, hz, hzb⟩ =>
    ⟨_, _, _, φ.isLanding hy, φ.map_step hs, φ.map_up b z hz, fun e => hzb (hi e)⟩

/-- `Statement:` along a one-to-one lax map, if `M` loops, `N` loops. -/
theorem LaxHom.loop (hi : Function.Injective φ.toFun) : M.Loop → N.Loop :=
  fun ⟨y, b, hy, hs, hby, hyb⟩ =>
    ⟨_, _, φ.isLanding hy, φ.map_step hs, fun e => hby (hi e), φ.map_up b y hyb⟩

/-- `Statement:` along a one-to-one lax map, if `M` climbs, `N` climbs. -/
theorem LaxHom.climb (hi : Function.Injective φ.toFun) : M.Climb → N.Climb :=
  fun ⟨_, b, z, hy, hs, hz, hzb, hzy⟩ =>
    ⟨_, _, _, φ.isLanding hy, φ.map_step hs, φ.map_up b z hz, fun e => hzb (hi e),
      fun e => hzy (hi e)⟩

/-- `Statement:` along a one-to-one lax map, if `M` has an elbow, `N` has one. -/
theorem LaxHom.elbow (hi : Function.Injective φ.toFun) : M.Elbow → N.Elbow :=
  fun ⟨x, y, _, hy, hyx, hs⟩ => ⟨_, _, _, φ.map_up x y hy, fun e => hyx (hi e), φ.map_step hs⟩

/-- `Statement:` along a one-to-one lax map, if `y` steps elsewhere, its image steps elsewhere. -/
theorem LaxHom.leavesAt (hi : Function.Injective φ.toFun) {y : α} :
    M.LeavesAt y → N.LeavesAt (φ.toFun y) :=
  fun ⟨_, hb, hne⟩ => ⟨_, φ.map_step hb, fun e => hne (hi e)⟩

/-- `Statement:` along a one-to-one lax map, if `y` has fan-in, its image has fan-in. -/
theorem LaxHom.fanIn (hi : Function.Injective φ.toFun) {y : α} : M.FanIn y → N.FanIn (φ.toFun y) :=
  fun ⟨_, _, hab, ha, hb⟩ => ⟨_, _, fun e => hab (hi e), φ.map_step ha, φ.map_step hb⟩

/-- `Statement:` along a lax map, if no step leaves the image of `y`, no step leaves `y`. -/
theorem LaxHom.noStepAt_of_image {y : α} : N.NoStepAt (φ.toFun y) → M.NoStepAt y :=
  fun h _ hb => h _ (φ.map_step hb)

/-- `Statement:` along a lax map with the back clause, if no step leaves `y`, no step leaves its image. -/
theorem LaxHom.noStepAt (hb : StepBack M N φ.toFun) {y : α} :
    M.NoStepAt y → N.NoStepAt (φ.toFun y) :=
  fun h c hc => let ⟨_, hs, _⟩ := hb y c hc; h _ hs

/-- `Statement:` along a lax map with the back clause, if `y` steps to itself only, so does its image. -/
theorem LaxHom.selfOnlyAt (hb : StepBack M N φ.toFun) {y : α} :
    M.SelfOnlyAt y → N.SelfOnlyAt (φ.toFun y) :=
  fun ⟨h1, h2⟩ => ⟨φ.map_step h1, fun c hc => let ⟨b, hs, e⟩ := hb y c hc; e ▸ (h2 b hs) ▸ rfl⟩

/-- `Statement:` along a lax map with the back clause, if the image of `y` steps elsewhere, `y` steps
    elsewhere. -/
theorem LaxHom.leavesAt_of_image (hb : StepBack M N φ.toFun) {y : α} :
    N.LeavesAt (φ.toFun y) → M.LeavesAt y :=
  fun ⟨c, hc, hne⟩ => let ⟨b, hs, e⟩ := hb y c hc; ⟨b, hs, fun h => hne (e ▸ h ▸ rfl)⟩

/-- `Statement:` along a one-to-one lax map with the back clause, if the image of `y` steps to itself
    only, `y` steps to itself only. -/
theorem LaxHom.selfOnlyAt_of_image (hb : StepBack M N φ.toFun) (hi : Function.Injective φ.toFun)
    {y : α} : N.SelfOnlyAt (φ.toFun y) → M.SelfOnlyAt y :=
  fun ⟨h1, h2⟩ =>
    let ⟨_, hs, e⟩ := hb y _ h1
    ⟨(hi e) ▸ hs, fun _ hc => hi (h2 _ (φ.map_step hc))⟩

/-- `Statement:` along a lax map with the back clause, if `x` arrives at `y`, the image of `x` arrives
    at the image of `y`. -/
theorem LaxHom.arrives (hb : StepBack M N φ.toFun) {y x : α} (h : M.Arrives y x) :
    N.Arrives (φ.toFun y) (φ.toFun x) := by
  induction h with
  | here => exact Arrives.here
  | next hex _ ih =>
    obtain ⟨b, hb'⟩ := hex
    exact Arrives.next ⟨_, φ.map_step hb'⟩ fun c hc => by
      obtain ⟨b, hs, rfl⟩ := hb _ c hc
      exact ih b hs

end transfer

/-- `Statement:` along a strict map, if UP of `N` is total, UP of `M` is total. -/
theorem Hom.upTotal_of (φ : Hom M N) (hN : N.UpTotal) : M.UpTotal := fun x => by
  have := hN (φ.toFun x); rw [φ.map_up] at this; exact this

/-- `Statement:` along a one-to-one strict map, if the image of `y` is a landing, `y` is a landing. -/
theorem Hom.isLanding_of_image (φ : Hom M N) (hi : Function.Injective φ.toFun) {y : α}
    (h : N.IsLanding (φ.toFun y)) : M.IsLanding y := by
  unfold IsLanding at h; rw [φ.map_up] at h
  obtain ⟨z, hz, e⟩ := (Part.mem_map_iff _).1 h
  exact hi e ▸ hz

-- Statement: NO-GO, lax is not strict: on `Unit`, UP undefined in the source and the identity in the
-- target; the identity map is lax and not strict, and is one-to-one, and `()` is not a landing of the
-- source while its image is a landing of the target.
example : let M : Motion Unit :=
      ⟨fun _ => Part.none, fun _ _ h => (Part.notMem_none _ h).elim, fun _ _ => False⟩
    UpLax M (ofFun id) id ∧ ¬ UpStrict M (ofFun id) id ∧ ¬ M.IsLanding () ∧
      (ofFun (id : Unit → Unit)).IsLanding () := by
  intro M
  refine ⟨fun _ _ h => (Part.notMem_none _ h).elim, fun h => ?_, Part.notMem_none _, Part.mem_some _⟩
  have hd : ((ofFun (id : Unit → Unit)).up ()).Dom := trivial
  rw [h ()] at hd
  exact hd

-- Statement: NO-GO, the back clause is not carried by reversal: from `Bool` with OVER `_ → false` to
-- `Unit` with every step, the constant map has the back clause, and between the reverses it does not.
example : let M : Motion Bool := ofTotal id (fun _ => rfl) (fun _ b => b = false)
    let N : Motion Unit := ofTotal id (fun _ => rfl) (fun _ _ => True)
    StepBack M N (fun _ => ()) ∧ ¬ StepBack M.reverse N.reverse (fun _ => ()) := by
  intro M N
  refine ⟨fun _ _ _ => ⟨false, rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨b, hb, -⟩ := h true () trivial
  cases (hb : true = false)

-- Statement: NO-GO, the corner and stepping elsewhere are not carried forward without one-to-one: the
-- constant strict map from `Bool` (UP constant `true`, OVER `true → false`) to `Unit` (UP the identity,
-- every step); the source fires the corner and `true` steps elsewhere, the target does neither, and
-- `false`, not a landing of the source, goes to a landing.
example : let M := ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => a = true ∧ b = false)
    let N := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)
    ∃ φ : Hom M N, M.Corner ∧ ¬ N.Corner ∧ M.LeavesAt true ∧ ¬ N.LeavesAt (φ.toFun true) ∧
      ¬ M.IsLanding false ∧ N.IsLanding (φ.toFun false) := by
  intro M N
  refine ⟨⟨fun _ => (), fun _ => trivial, fun _ => ?_⟩,
    ⟨true, false, true, Part.mem_some _, ⟨rfl, rfl⟩, Part.mem_some _, by decide⟩,
    fun ⟨_, _, _, _, _, _, h⟩ => h rfl, ⟨false, ⟨rfl, rfl⟩, by decide⟩,
    fun h => by obtain ⟨_, _, h⟩ := h; exact h rfl,
    fun h => absurd (Part.mem_some_iff.1 h) (by decide), Part.mem_some _⟩
  show Part.some () = (Part.some true).map _
  rw [Part.map_some]

-- Statement: NO-GO, a climb is not carried forward without one-to-one and a loop is not reflected: the
-- strict map `0, 2 ↦ true`, `1 ↦ false` from `Fin 3` (UP `1 ↦ 2`, else fixed; OVER `0 → 1`), which
-- climbs and does not loop, to `Bool` (UP constant `true`, OVER `true → false`), which loops and, on
-- two points, does not climb (`climb_three`).
example : let M := (ofTotal (fun x : Fin 3 => if x = 1 then 2 else x) (by decide)
      (fun a b => a = 0 ∧ b = 1))
    let N := ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => a = true ∧ b = false)
    ∃ φ : Hom M N, M.Climb ∧ ¬ M.Loop ∧ N.Loop ∧ ¬ N.Climb ∧ φ.toFun 1 = false := by
  intro M N
  refine ⟨⟨fun x => decide (x ≠ 1), ?_, ?_⟩,
    ⟨0, 1, 2, Part.mem_some_iff.2 (by decide), ⟨rfl, rfl⟩, Part.mem_some_iff.2 (by decide),
      by decide, by decide⟩, ?_,
    ⟨true, false, Part.mem_some _, ⟨rfl, rfl⟩, by decide, Part.mem_some _⟩, ?_, rfl⟩
  · rintro a b ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · intro x
    show Part.some true = (Part.some (if x = 1 then 2 else x)).map _
    rw [Part.map_some]; congr 1; revert x; decide
  · rintro ⟨y, b, hy, ⟨rfl, rfl⟩, -, hyb⟩
    exact absurd (Part.mem_some_iff.1 hyb) (by decide)
  · intro h
    obtain ⟨y, b, z, hyb, hbz, hzy⟩ := N.climb_three h
    revert hyb hbz hzy; revert y b z; decide

-- Statement: NO-GO, arrival is not carried forward without the back clause: the identity from the step
-- `true → false` on `Bool` to the steps out of `true`; `true` arrives at `false` in the source, and in
-- the target the run staying at `true` never visits `false`.
example : let M : Motion Bool := ofTotal id (fun _ => rfl) (fun a b => a = true ∧ b = false)
    let N : Motion Bool := ofTotal id (fun _ => rfl) (fun a _ => a = true)
    ∃ φ : Hom M N, M.Arrives false true ∧ ¬ N.Arrives (φ.toFun false) (φ.toFun true) := by
  intro M N
  refine ⟨⟨id, fun h => h.1, fun _ => rfl⟩,
    Arrives.next ⟨false, rfl, rfl⟩ (fun b ⟨_, hb⟩ => hb ▸ Arrives.here), fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_run_eq_of_arrives h (fun _ => true) (fun _ => rfl) rfl
  exact absurd hn (by decide)

-- Statement: CONTROL, `Unit` with the identity UP and every step: every motion has a lax map into it,
-- and a strict map into it exists iff UP of the source is total; both directions. Reading: into this
-- target, a lax map existing carries no content; a strict one carries exactly UP-totality of the source.
example (M : Motion α) :
    Nonempty (LaxHom M (ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True))) ∧
      (Nonempty (Hom M (ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True))) ↔ M.UpTotal) :=
  let φ : LaxHom M (ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)) :=
    ⟨fun _ => (), fun _ => trivial, fun _ _ _ => Part.mem_some _⟩
  ⟨⟨φ⟩, fun ⟨ψ⟩ => ψ.upTotal_of (fun _ => trivial), fun h => ⟨φ.toHomOfUpTotal h⟩⟩

-- Statement: NO-GO, a landing is not reflected without onto: a strict map from a motion on `Empty`,
-- which has no landing, into `Unit` with the identity UP, which has one.
example : ∃ (M : Motion Empty) (_ : Hom M (ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True))),
    ¬ M.HasLanding ∧ (ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)).HasLanding :=
  ⟨ofTotal id (fun _ => rfl) (fun _ _ => False), ⟨Empty.elim, fun {a} _ => a.elim, fun x => x.elim⟩,
    fun ⟨y, _⟩ => y.elim, ⟨(), Part.mem_some _⟩⟩

end Motion

/-! ### § XX. A motion as a coalgebra for `Part × Set`
`Reading:` an `F`-coalgebra is a set `S` with a map `S → F S` (Rutten, "Universal coalgebra", TCS 249
(2000), § 2, p. 8). Here `F` is the product of Mathlib's `ofTypeFunctor Part` and `ofTypeFunctor Set`;
a motion is such a coalgebra with one further law on the `Part` component (`motionEquiv`). -/

namespace Motion

open CategoryTheory

/-- `Statement:` the structure map of a motion: `x ↦ (up x, {b | step x b})`. -/
def structMap {α : Type u} (M : Motion α) : α → Part α × Set α := fun x => (M.up x, {b | M.step x b})

/-- `Statement:` a motion as a coalgebra (Mathlib `Endofunctor.Coalgebra`) for the product (Mathlib
    `FunctorToTypes.prod`) of `ofTypeFunctor Part` and `ofTypeFunctor Set`, with map `structMap`. -/
def toCoalgebra {α : Type u} (M : Motion α) :
    Endofunctor.Coalgebra (FunctorToTypes.prod (ofTypeFunctor Part.{u}) (ofTypeFunctor Set.{u})) :=
  ⟨α, TypeCat.ofHom M.structMap⟩

-- Statement: that functor sends `f` to `Part.map f` on the first component and to the image `f ''` on
-- the second, by `rfl`.
example {X Y : Type u} (f : X ⟶ Y) (p : Part X × Set X) :
    (FunctorToTypes.prod (ofTypeFunctor Part.{u}) (ofTypeFunctor Set.{u})).map f p =
      (p.1.map f, f '' p.2) := rfl

/-- `Statement:` an equivalence (Mathlib `Equiv`) between motions on `α` and maps
    `c : α → Part α × Set α` whose first component satisfies `up_idem`'s law; its forward map is
    `structMap` (next `example`). `Reading:` `up_idem` is a law on the structure map that the functor
    does not express (the `Bool` control below fails it). -/
def motionEquiv (α : Type u) :
    Motion α ≃ {c : α → Part α × Set α // ∀ x y, y ∈ (c x).1 → y ∈ (c y).1} where
  toFun M := ⟨M.structMap, M.up_idem⟩
  invFun c := ⟨fun x => (c.1 x).1, c.2, fun x b => b ∈ (c.1 x).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Statement: the forward map of `motionEquiv` is `structMap`, by `rfl`.
example {α : Type u} (M : Motion α) : (motionEquiv α M).1 = M.structMap := rfl

-- Statement: CONTROL: the law is a restriction: on `Bool`, the map `b ↦ (some (!b), ∅)` is a structure
-- map whose first component fails it.
example : ¬ ∀ x y : Bool, y ∈ (Part.some (!x), (∅ : Set Bool)).1 →
    y ∈ (Part.some (!y), (∅ : Set Bool)).1 := fun h =>
  absurd (Part.mem_some_iff.1 (h true false (Part.mem_some _))) (by decide)

/-- `Statement:` some coalgebra homomorphism (Mathlib `Endofunctor.Coalgebra.Hom`) from
    `M.toCoalgebra` to `N.toCoalgebra` has underlying map `f` iff `f` carries steps to steps, has the
    back clause (`StepBack`) and has `UpStrict`; both directions. `Reading:` these are the strict maps
    with the back clause; the `Set` half is Rutten's homomorphism of transition systems, TCS 249
    (2000), p. 10, and the `Part` half is § XIX's `UpStrict` `example`. -/
theorem coalgHom_iff {α β : Type u} (M : Motion α) (N : Motion β) (f : α → β) :
    (∃ h : Endofunctor.Coalgebra.Hom M.toCoalgebra N.toCoalgebra, h.f = TypeCat.ofHom f) ↔
      (∀ a b, M.step a b → N.step (f a) (f b)) ∧ StepBack M N f ∧ UpStrict M N f := by
  have pw : (∀ x, ((M.up x).map f, f '' {b | M.step x b}) = (N.up (f x), {c | N.step (f x) c})) ↔
      ((∀ a b, M.step a b → N.step (f a) (f b)) ∧ StepBack M N f ∧ UpStrict M N f) := by
    constructor
    · intro h
      refine ⟨fun a b hab => ?_, fun a c hc => ?_, fun x => (congrArg Prod.fst (h x)).symm⟩
      · have e : f '' {b | M.step a b} = {c | N.step (f a) c} := congrArg Prod.snd (h a)
        have hm : f b ∈ f '' {b | M.step a b} := ⟨b, hab, rfl⟩
        rw [e] at hm
        exact hm
      · have e : f '' {b | M.step a b} = {c | N.step (f a) c} := congrArg Prod.snd (h a)
        have hm : c ∈ {c | N.step (f a) c} := hc
        rw [← e] at hm
        obtain ⟨b, hb, rfl⟩ := hm
        exact ⟨b, hb, rfl⟩
    · rintro ⟨hf, hb, hu⟩ x
      refine Prod.ext (hu x).symm (Set.ext fun c => ⟨?_, ?_⟩)
      · rintro ⟨b, hb', rfl⟩
        exact hf x b hb'
      · intro hc
        obtain ⟨b, hs, rfl⟩ := hb x c hc
        exact ⟨b, hs, rfl⟩
  rw [← pw]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩ x
    exact ConcreteCategory.congr_hom hg x
  · intro h
    refine ⟨⟨TypeCat.ofHom f, ?_⟩, rfl⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact h x

-- Statement: CONTROL: a strict map that is no coalgebra homomorphism: the identity from `Unit` with no
-- step to `Unit` with every step.
example : let M := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => False)
    let N := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)
    ∃ φ : Hom M N, ¬ ∃ h : Endofunctor.Coalgebra.Hom M.toCoalgebra N.toCoalgebra,
      h.f = TypeCat.ofHom φ.toFun := by
  intro M N
  refine ⟨⟨id, fun h => h.elim, fun _ => rfl⟩, fun h => ?_⟩
  obtain ⟨-, hb, -⟩ := (coalgHom_iff M N _).1 h
  obtain ⟨_, hb', -⟩ := hb () () trivial
  exact hb'

/-- `Statement:` if `f` is onto and `v (f x) = (u x).map f` at every `x`, `u` satisfying `up_idem`'s law
    gives `v` satisfying it. One way (the `Bool` control below). `Reading:` closure of the law under
    homomorphic images, one of a covariety's three closure conditions (Rutten, TCS 249 (2000), p. 7;
    Theorem 17.3, p. 64). -/
theorem idem_of_surj {α β : Type*} (u : α →. α) (v : β →. β) (f : α → β)
    (hf : Function.Surjective f) (hc : ∀ x, v (f x) = (u x).map f)
    (hu : ∀ x y, y ∈ u x → y ∈ u y) : ∀ x y, y ∈ v x → y ∈ v y := by
  intro x y hy
  obtain ⟨x, rfl⟩ := hf x
  rw [hc] at hy
  obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).1 hy
  rw [hc]
  exact Part.mem_map f (hu x z hz)

/-- `Statement:` if `f` is one-to-one and `v (f x) = (u x).map f` at every `x`, `v` satisfying
    `up_idem`'s law gives `u` satisfying it. One way (the `Empty` control below). `Reading:` closure
    under subsystems, a second of the three (same pages). Closure under sums, the third, is not
    stated here, so no covariety is claimed. -/
theorem idem_of_inj {α β : Type*} (u : α →. α) (v : β →. β) (f : α → β)
    (hf : Function.Injective f) (hc : ∀ x, v (f x) = (u x).map f)
    (hv : ∀ x y, y ∈ v x → y ∈ v y) : ∀ x y, y ∈ u x → y ∈ u y := by
  intro x y hy
  have h1 : f y ∈ v (f x) := by rw [hc]; exact Part.mem_map f hy
  have h2 := hv _ _ h1
  rw [hc] at h2
  obtain ⟨z, hz, e⟩ := (Part.mem_map_iff _).1 h2
  exact hf e ▸ hz

-- Statement: CONTROL: the constant map from `Bool` onto `Unit` makes the square commute between the
-- swap on `Bool`, which fails the law, and the identity on `Unit`, which satisfies it; so the law is
-- not reflected along an onto map, and `idem_of_inj` needs one-to-one.
example : let u : Bool →. Bool := fun b => Part.some (!b)
    let v : Unit →. Unit := fun x => Part.some x
    (∀ x, v ((fun _ => ()) x) = (u x).map (fun _ => ())) ∧ (∀ x y, y ∈ v x → y ∈ v y) ∧
      ¬ ∀ x y, y ∈ u x → y ∈ u y := by
  intro u v
  refine ⟨fun x => by simp [u, v, Part.map_some], fun x y h => ?_, fun h => ?_⟩
  · rw [Part.mem_some_iff.1 h]; exact Part.mem_some _
  · have := h true false (Part.mem_some _)
    exact absurd (Part.mem_some_iff.1 this) (by decide)

-- Statement: CONTROL: the map out of `Empty` into `Bool` is one-to-one and makes the square commute
-- vacuously, the source satisfies the law and the swap on `Bool` does not; so the law is not carried
-- forward along a one-to-one map, and `idem_of_surj` needs onto.
example : (∀ x : Empty, (fun b : Bool => Part.some (!b)) (Empty.elim x) =
      ((fun _ : Empty => (Part.none : Part Empty)) x).map Empty.elim) ∧
    ¬ ∀ x y : Bool, y ∈ (fun b : Bool => Part.some (!b)) x → y ∈ (fun b : Bool => Part.some (!b)) y :=
  ⟨fun x => x.elim, fun h => absurd (Part.mem_some_iff.1 (h true false (Part.mem_some _))) (by decide)⟩

end Motion

/-! ### § XXI. Observation: a motion and a map out of it, as a pair
`Reading:` an observation is a second argument (a strict map `φ`, or a map `obs` into any type). Some
results here take the observation explicitly; others derive it from the motion's own data, its UP's
domain (`upCompat_ker_dom`) or the idempotent `r` it is built from (`upCompat_ker_up`), and
`collapseEquiv` concerns `r` alone. The observer is the map and
the observed motion is its source; when the map is a strict onto map with the back clause, the motion
it maps onto is its homomorphic image (what the observer shows). -/

namespace Motion

variable {α β O : Type*} {M : Motion α} {N : Motion β}

/-- `Statement:` the kernel of a strict map is UP-compatible. -/
theorem Hom.upCompat_ker (φ : Hom M N) : M.UpCompat (Setoid.ker φ.toFun) := by
  intro a a' y (r : φ.toFun a = φ.toFun a') hy
  have h1 : φ.toFun y ∈ N.up (φ.toFun a') := by
    rw [← r, φ.map_up]; exact Part.mem_map _ hy
  rw [φ.map_up] at h1
  obtain ⟨y', hy', e⟩ := (Part.mem_map_iff _).1 h1
  exact ⟨y', hy', e.symm⟩

/-- `Statement:` the kernel of a strict map with the back clause is step-compatible. `Reading:` with
    `upCompat_ker`, `isBisim_of_compat` (§ XXII) makes this kernel a bisimulation in Rutten's sense
    (TCS 249 (2000), p. 11). The bisimulation half of Rutten's Proposition* 5.7 (p. 33) for
    `Part × Set` is `isBisim_ker`
    (§ XXII); its star marks weak-pullback preservation, which § XXII proves for this functor. -/
theorem Hom.stepCompat_ker (φ : Hom M N) (hb : StepBack M N φ.toFun) :
    M.StepCompat (Setoid.ker φ.toFun) := by
  intro a a' b (r : φ.toFun a = φ.toFun a') hs
  have h1 : N.step (φ.toFun a') (φ.toFun b) := r ▸ φ.map_step hs
  obtain ⟨b', hb', e⟩ := hb a' _ h1
  exact ⟨b', hb', e.symm⟩

variable (M) in
/-- `Statement:` for an UP-compatible setoid, the class map is a strict map into `quotUp`. -/
def mkHom (s : Setoid α) (hu : M.UpCompat s) : Hom M (M.quotUp s hu) :=
  ⟨Quotient.mk s, fun {a b} h => ⟨a, b, h, rfl, rfl⟩, fun _ => rfl⟩

/-- `Statement:` if the setoid is also step-compatible, the class map has the back clause.
    `Reading:` with `mkHom_surjective` and `coalgHom_iff`, an onto coalgebra homomorphism: the
    existence half of Rutten's Proposition 5.8 (p. 34), for a compatible setoid; uniqueness is not built. -/
theorem mkHom_stepBack (s : Setoid α) (hu : M.UpCompat s) (hc : M.StepCompat s) :
    StepBack M (M.quotUp s hu) (mkHom M s hu).toFun := fun a c h =>
  (quot_step_mk_iff hc a c).1 h

/-- `Statement:` the class map is onto. -/
theorem mkHom_surjective (s : Setoid α) (hu : M.UpCompat s) :
    Function.Surjective (mkHom M s hu).toFun := Quotient.mk_surjective

/-! `Reading:` the collapse of a total die by "same landing", the kernel of UP: Tim's simplification
action (2026-11-13). `mkHom` and `mkHom_surjective` give its class map. -/

/-- `Statement:` the landings of `ofTotal r hr st` are the fixed points of `r`; both directions. -/
theorem isLanding_ofTotal_iff {r : α → α} (hr : ∀ x, r (r x) = r x) (st : α → α → Prop) (y : α) :
    (ofTotal r hr st).IsLanding y ↔ r y = y := by
  show y ∈ Part.some (r y) ↔ _
  rw [Part.mem_some_iff, eq_comm]

/-- `Statement:` the kernel of `r` is UP-compatible for `ofTotal r hr st`. -/
theorem upCompat_ker_up {r : α → α} (hr : ∀ x, r (r x) = r x) (st : α → α → Prop) :
    (ofTotal r hr st).UpCompat (Setoid.ker r) :=
  upCompat_ofTotal hr st (fun a b (h : r a = r b) => by
    show r (r a) = r (r b); rw [hr, hr]; exact h)

/-- `Statement:` in `quotUp` of `ofTotal r hr st` by the kernel of `r`, every class is a landing. -/
theorem collapse_all_landings {r : α → α} (hr : ∀ x, r (r x) = r x) (st : α → α → Prop) :
    ∀ X, ((ofTotal r hr st).quotUp (Setoid.ker r) (upCompat_ker_up hr st)).IsLanding X := by
  rintro ⟨a⟩
  exact (isLanding_quotUp_mk_iff (upCompat_ker_up hr st) a).2
    ⟨r a, Part.mem_some _, (hr a : r (r a) = r a)⟩

/-- `Statement:` the classes of the kernel of `r` are in bijection with the fixed points of `r`.
    `Reading:` the idempotent case of Mathlib's `Setoid.quotientKerEquivRange`
    (`Mathlib/Order/Setoid/Basic.lean`), with the fixed points in place of the range; the choice-free
    match is `Setoid.quotientKerEquivOfRightInverse`, and `collapseEquiv` splits `r` (a split
    idempotent, in the sense of `CategoryTheory.IsIdempotentComplete`). -/
def collapseEquiv {r : α → α} (hr : ∀ x, r (r x) = r x) :
    Quotient (Setoid.ker r) ≃ {y // r y = y} where
  toFun := Quotient.lift (fun a => (⟨r a, hr a⟩ : {y // r y = y}))
    (fun a b (h : r a = r b) => Subtype.ext h)
  invFun y := Quotient.mk _ y.1
  left_inv := by
    rintro ⟨a⟩
    exact Quotient.sound (show r (r a) = r a from hr a)
  right_inv y := Subtype.ext y.2

/-- `Statement:` `collapseEquiv` sends the class of `a` to `r a`. -/
theorem collapseEquiv_mk {r : α → α} (hr : ∀ x, r (r x) = r x) (a : α) :
    ((collapseEquiv hr (Quotient.mk _ a)) : α) = r a := rfl

/-- `Statement:` along an onto strict map, UP of `M` is total iff UP of `N` is; both directions. -/
theorem Hom.upTotal_iff (φ : Hom M N) (hs : Function.Surjective φ.toFun) : M.UpTotal ↔ N.UpTotal :=
  ⟨φ.toLax.upTotal hs, φ.upTotal_of⟩

/-- `Statement:` along an onto strict map, `M` has a landing iff `N` has one; both directions. -/
theorem Hom.hasLanding_iff (φ : Hom M N) (hs : Function.Surjective φ.toFun) :
    M.HasLanding ↔ N.HasLanding := by
  refine ⟨φ.toLax.hasLanding, fun ⟨Y, hY⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := hs Y
  have h : φ.toFun x ∈ N.up (φ.toFun x) := hY
  rw [φ.map_up] at h
  obtain ⟨z, hz, -⟩ := (Part.mem_map_iff _).1 h
  exact ⟨z, M.up_idem x z hz⟩

/-- `Statement:` along a lax map with the back clause, no step leaves `y` iff none leaves its image;
    both directions. -/
theorem LaxHom.noStepAt_iff (φ : LaxHom M N) (hb : StepBack M N φ.toFun) (y : α) :
    M.NoStepAt y ↔ N.NoStepAt (φ.toFun y) :=
  ⟨φ.noStepAt hb, φ.noStepAt_of_image⟩

/-- `Statement:` along an onto strict map with the back clause, if the corner of `N` fires, the corner
    of `M` fires. One way (the `Bool` NO-GO below). -/
theorem Hom.corner_of_image (φ : Hom M N) (hb : StepBack M N φ.toFun)
    (hs : Function.Surjective φ.toFun) : N.Corner → M.Corner := by
  rintro ⟨Y, B, Z, hY, hYB, hZ, hZB⟩
  obtain ⟨y, rfl⟩ := hs Y
  have h : φ.toFun y ∈ N.up (φ.toFun y) := hY
  rw [φ.map_up] at h
  obtain ⟨y', hy', e⟩ := (Part.mem_map_iff _).1 h
  rw [← e] at hYB
  obtain ⟨b, hb', rfl⟩ := hb y' B hYB
  rw [φ.map_up] at hZ
  obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).1 hZ
  exact ⟨y', b, z, M.up_idem y y' hy', hb', hz, fun h => hZB (h ▸ rfl)⟩

/-- `Statement:` along an onto strict map with the back clause, if `N` climbs, `M` climbs. One way
    (the `Fin 4` NO-GO below). -/
theorem Hom.climb_of_image (φ : Hom M N) (hb : StepBack M N φ.toFun)
    (hs : Function.Surjective φ.toFun) : N.Climb → M.Climb := by
  rintro ⟨Y, B, Z, hY, hYB, hZ, hZB, hZY⟩
  obtain ⟨y, rfl⟩ := hs Y
  have h : φ.toFun y ∈ N.up (φ.toFun y) := hY
  rw [φ.map_up] at h
  obtain ⟨y', hy', e⟩ := (Part.mem_map_iff _).1 h
  rw [← e] at hYB hZY
  obtain ⟨b, hb', rfl⟩ := hb y' B hYB
  rw [φ.map_up] at hZ
  obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).1 hZ
  exact ⟨y', b, z, M.up_idem y y' hy', hb', hz, fun h => hZB (h ▸ rfl), fun h => hZY (h ▸ rfl)⟩

-- Statement: NO-GO, a climb seen as a loop: on `Fin 4`, UP `1 ↦ 2`, `3 ↦ 0`, else fixed; OVER `0 → 1`,
-- `2 → 3`. The map `x ↦ decide (x = 1 ∨ x = 3)` to `Bool` (UP constant `false`, OVER `false → true`) is
-- a strict onto map with the back clause; the source climbs and does not loop, the target loops and
-- does not climb. So a climb is not carried forward and a loop is not reflected.
example : let r : Fin 4 → Fin 4 := fun x => if x = 1 then 2 else if x = 3 then 0 else x
    let st : Fin 4 → Fin 4 → Prop := fun a b => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
    let N := ofTotal (fun _ : Bool => false) (fun _ => rfl) (fun a b => a = false ∧ b = true)
    ∃ hr : ∀ x, r (r x) = r x, ∃ φ : Hom (ofTotal r hr st) N,
      StepBack (ofTotal r hr st) N φ.toFun ∧ Function.Surjective φ.toFun ∧
      (ofTotal r hr st).Climb ∧ ¬ (ofTotal r hr st).Loop ∧ N.Loop ∧ ¬ N.Climb := by
  intro r st N
  have hr : ∀ x, r (r x) = r x := by decide
  let g : Fin 4 → Bool := fun x => decide (x = 1 ∨ x = 3)
  have hstep : ∀ a b, st a b → g a = false ∧ g b = true := by
    intro a b h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hgr : ∀ x, g (r x) = false := by decide
  have hback : ∀ a, g a = false → ∃ b, st a b ∧ g b = true := by decide
  refine ⟨hr, ⟨g, fun h => hstep _ _ h, fun x => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Part.some false = (Part.some (r x)).map g
    rw [Part.map_some, hgr]
  · rintro a c ⟨ha, rfl⟩
    exact hback a ha
  · intro c; cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨0, 1, 2, Part.mem_some_iff.2 (by decide), Or.inl ⟨rfl, rfl⟩,
      Part.mem_some_iff.2 (by decide), by decide, by decide⟩
  · rintro ⟨y, b, -, hs, -, hyb⟩
    have e : y = r b := Part.mem_some_iff.1 hyb
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd e (by decide)
  · exact ⟨false, true, Part.mem_some _, ⟨rfl, rfl⟩, by decide, Part.mem_some _⟩
  · intro h
    obtain ⟨y, b, z, hyb, hbz, hzy⟩ := N.climb_three h
    revert hyb hbz hzy; revert y b z; decide

-- Statement: NO-GO, a loop seen as a stutter: on `Bool`, UP constant `true`, OVER `b → !b`; the constant
-- map onto `Unit` (UP the identity, every step) is a strict onto map with the back clause; the source
-- loops and fires the corner and `true` does not step to itself only, the target does not loop, does
-- not fire the corner, and `()` steps to itself only. So the loop and the corner are not carried
-- forward, and stepping to itself only is not reflected.
example : let M := ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => b = !a)
    let N := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)
    ∃ φ : Hom M N, StepBack M N φ.toFun ∧ Function.Surjective φ.toFun ∧
      M.Loop ∧ M.Corner ∧ ¬ M.SelfOnlyAt true ∧ ¬ N.Loop ∧ ¬ N.Corner ∧ N.SelfOnlyAt (φ.toFun true) := by
  intro M N
  refine ⟨⟨fun _ => (), fun _ => trivial, fun _ => by
      show Part.some () = (Part.some true).map _; rw [Part.map_some]⟩,
    fun a _ _ => ⟨!a, rfl, rfl⟩, fun _ => ⟨true, rfl⟩,
    ⟨true, false, Part.mem_some _, rfl, by decide, Part.mem_some _⟩,
    ⟨true, false, true, Part.mem_some _, rfl, Part.mem_some _, by decide⟩,
    fun ⟨h, _⟩ => Bool.noConfusion (show true = false from h),
    fun ⟨_, _, _, _, h, _⟩ => h rfl, fun ⟨_, _, _, _, _, _, h⟩ => h rfl,
    ⟨trivial, fun _ _ => rfl⟩⟩

variable (M) in
/-- `Statement:` if the kernel of `obs` is step-compatible, the class of `a` steps elsewhere in the
    quotient iff `a` has a successor with a different observation; both directions. -/
theorem quot_leavesAt_iff (obs : α → O) (hc : M.StepCompat (Setoid.ker obs)) (a : α) :
    (M.quot (Setoid.ker obs)).LeavesAt (Quotient.mk _ a) ↔ ∃ b, M.step a b ∧ obs b ≠ obs a := by
  constructor
  · rintro ⟨Y, hY, hne⟩
    obtain ⟨b, hb, rfl⟩ := (quot_step_mk_iff hc a Y).1 hY
    exact ⟨b, hb, fun e => hne (Quotient.sound e)⟩
  · rintro ⟨b, hb, hne⟩
    exact ⟨Quotient.mk _ b, (quot_step_mk_iff hc a _).2 ⟨b, hb, rfl⟩,
      fun e => hne (Quotient.exact e)⟩

variable (M) in
/-- `Statement:` under the same hypothesis, if the class of `a` steps elsewhere, `a` steps elsewhere.
    One way (`carry` under `Prod.fst`, `ZeroParadox/DieCannotBe.lean` § XXV). -/
theorem leavesAt_of_quot (obs : α → O) (hc : M.StepCompat (Setoid.ker obs)) (a : α)
    (h : (M.quot (Setoid.ker obs)).LeavesAt (Quotient.mk _ a)) : M.LeavesAt a :=
  let ⟨b, hb, hne⟩ := (quot_leavesAt_iff M obs hc a).1 h
  ⟨b, hb, fun e => hne (e ▸ rfl)⟩

variable (M) in
/-- `Statement:` the kernel of a one-to-one `obs` is step-compatible. -/
theorem stepCompat_ker_of_injective (obs : α → O) (hi : Function.Injective obs) :
    M.StepCompat (Setoid.ker obs) := fun a a' b r hs =>
  (hi r : a = a') ▸ ⟨b, hs, rfl⟩

/-- `Statement:` if the kernel of `obs` is UP-compatible, some `D` on `O` has `(up a).Dom ↔ D (obs a)`
    at every `a`. -/
theorem dom_factor (obs : α → O) (hu : M.UpCompat (Setoid.ker obs)) :
    ∃ D : O → Prop, ∀ a, (M.up a).Dom ↔ D (obs a) := by
  refine ⟨fun o => ∃ a, obs a = o ∧ (M.up a).Dom, fun a => ⟨fun h => ⟨a, rfl, h⟩, ?_⟩⟩
  rintro ⟨a', e, hd⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hd
  obtain ⟨y', hy', -⟩ := hu a' a y e hy
  exact Part.dom_iff_mem.2 ⟨y', hy'⟩

/-- `Statement:` if `(up a).Dom ↔ D (obs a)` at every `a`, and `D` is decided at every point of `O`
    (passed as data `dD`), registration is decided (`RegisteredDecidable`). -/
theorem registeredDecidable_of_factor (obs : α → O) (D : O → Prop) (dD : ∀ o, Decidable (D o))
    (hD : ∀ a, (M.up a).Dom ↔ D (obs a)) : M.RegisteredDecidable :=
  ⟨fun a => @decidable_of_iff _ _ (hD a).symm (dD (obs a))⟩

/-- `Statement:` the kernel of the definedness map `a ↦ (up a).Dom` is UP-compatible. -/
theorem upCompat_ker_dom : M.UpCompat (Setoid.ker fun a => (M.up a).Dom) := by
  intro a a' y (r : (M.up a).Dom = (M.up a').Dom) hy
  have hd : (M.up a').Dom := r ▸ Part.dom_iff_mem.2 ⟨y, hy⟩
  refine ⟨(M.up a').get hd, Part.get_mem hd, ?_⟩
  show (M.up y).Dom = (M.up _).Dom
  exact propext ⟨fun _ => Part.dom_iff_mem.2 ⟨_, M.up_idem _ _ (Part.get_mem hd)⟩,
    fun _ => Part.dom_iff_mem.2 ⟨y, M.up_idem _ _ hy⟩⟩

-- Statement: CONTROL, the constant observation on `Bool` with UP defined at `true` only: no `D` on
-- `Unit` has `(up a).Dom ↔ D ()` at every `a`.
example : let M : Motion Bool := ⟨fun b => ⟨b = true, fun _ => b⟩, fun _ _ ⟨h, e⟩ => ⟨e ▸ h, rfl⟩,
      fun _ _ => False⟩
    ¬ ∃ D : Unit → Prop, ∀ a, (M.up a).Dom ↔ D ((fun _ => ()) a) := by
  intro M ⟨D, hD⟩
  have h1 := (hD true).1 rfl
  have h2 := (hD false).2 h1
  exact absurd h2 (by decide)

end Motion

/-! ### § XXII. Weak pullbacks for `Part × Set`, and bisimulations of motions
`Reading:` Rutten, "Universal coalgebra", TCS 249 (2000), defines a weak pullback as a pullback
without uniqueness of the mediating map (Appendix, p. 74), and from Convention 4.4 (p. 28) assumes
the functor preserves weak pullbacks, starring each result whose proof uses it; Proposition A.3
(p. 76) reads this as "transforms weak pullbacks into weak pullbacks", which is
`PreservesWeakPullbacks`. `PreservesWeakPullbacksElementwise` is the elementwise form over the
canonical pullback `{(a, b) | f a = g b}` (p. 74): Rutten's form gives it without `Classical.choice`
(`PreservesWeakPullbacks.elementwise`), and it gives Rutten's form with `Classical.choice`
(`PreservesWeakPullbacksElementwise.preserves`). -/

open CategoryTheory

/-- `Statement:` the square `k ≫ f = l ≫ g` commutes, and every commuting cone `(X, i, j)` has
    some mediating `h` with `h ≫ k = i` and `h ≫ l = j`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's `IsPullback` requires a unique mediating map;
-- the dated search is in `LEAN_CUSTOM_REGISTRY.md`.
def IsWeakPullback {A B C W : Type u} (f : A ⟶ C) (g : B ⟶ C) (k : W ⟶ A) (l : W ⟶ B) : Prop :=
  k ≫ f = l ≫ g ∧ ∀ (X : Type u) (i : X ⟶ A) (j : X ⟶ B), i ≫ f = j ≫ g →
    ∃ h : X ⟶ W, h ≫ k = i ∧ h ≫ l = j

/-- `Statement:` `F` sends every square satisfying `IsWeakPullback` to one satisfying it. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: over `IsWeakPullback`; Mathlib's `PreservesLimit` is for
-- limits with unique mediating maps.
def PreservesWeakPullbacks (F : Type u ⥤ Type u) : Prop :=
  ∀ {A B C W : Type u} (f : A ⟶ C) (g : B ⟶ C) (k : W ⟶ A) (l : W ⟶ B),
    IsWeakPullback f g k l → IsWeakPullback (F.map f) (F.map g) (F.map k) (F.map l)

/-- `Statement:` for every `x : F A` and `y : F B` with `F f x = F g y`, some `z` in `F` of
    Mathlib's `Types.PullbackObj f g` (the pairs with `f a = g b`) maps to `x` and `y` under `F` of
    the two projections. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: the elementwise form of `PreservesWeakPullbacks`, over
-- Mathlib's `Types.PullbackObj`.
def PreservesWeakPullbacksElementwise (F : Type u ⥤ Type u) : Prop :=
  ∀ {A B C : Type u} (f : A ⟶ C) (g : B ⟶ C) (x : F.obj A) (y : F.obj B), F.map f x = F.map g y →
    ∃ z : F.obj (Limits.Types.PullbackObj f g),
      F.map (TypeCat.ofHom fun p : Limits.Types.PullbackObj f g => p.1.1) z = x ∧
        F.map (TypeCat.ofHom fun p : Limits.Types.PullbackObj f g => p.1.2) z = y

/-- `Statement:` `PreservesWeakPullbacks F` gives `PreservesWeakPullbacksElementwise F`. -/
theorem PreservesWeakPullbacks.elementwise {F : Type u ⥤ Type u} (h : PreservesWeakPullbacks F) :
    PreservesWeakPullbacksElementwise F := by
  intro A B C f g x y e
  have hpb : IsWeakPullback f g (TypeCat.ofHom fun p : Limits.Types.PullbackObj f g => p.1.1)
      (TypeCat.ofHom fun p : Limits.Types.PullbackObj f g => p.1.2) :=
    ⟨by ext p; exact p.2, fun X i j e =>
      ⟨TypeCat.ofHom fun x => ⟨(i x, j x), ConcreteCategory.congr_hom e x⟩, rfl, rfl⟩⟩
  obtain ⟨-, hm⟩ := h f g _ _ hpb
  obtain ⟨m, h1, h2⟩ := hm PUnit (TypeCat.ofHom fun _ => x) (TypeCat.ofHom fun _ => y)
    (by ext; exact e)
  exact ⟨m PUnit.unit, ConcreteCategory.congr_hom h1 _, ConcreteCategory.congr_hom h2 _⟩

/-- `Statement:` `PreservesWeakPullbacksElementwise F` gives `PreservesWeakPullbacks F`.
    `Reading:` the proof picks each lift with `Classical.choice`; whether that is avoidable is not
    claimed. -/
theorem PreservesWeakPullbacksElementwise.preserves {F : Type u ⥤ Type u}
    (h : PreservesWeakPullbacksElementwise F) : PreservesWeakPullbacks F := by
  intro A B C W f g k l ⟨hc, hw⟩
  obtain ⟨m, hm1, hm2⟩ := hw (Limits.Types.PullbackObj f g)
    (TypeCat.ofHom fun p => p.1.1) (TypeCat.ofHom fun p => p.1.2) (by ext p; exact p.2)
  refine ⟨by rw [← F.map_comp, ← F.map_comp, hc], fun X i j e => ?_⟩
  have hz : ∀ x, ∃ z : F.obj (Limits.Types.PullbackObj f g),
      F.map (TypeCat.ofHom fun p : Limits.Types.PullbackObj f g => p.1.1) z = i x ∧
        F.map (TypeCat.ofHom fun p : Limits.Types.PullbackObj f g => p.1.2) z = j x :=
    fun x => h f g _ _ (ConcreteCategory.congr_hom e x)
  refine ⟨TypeCat.ofHom fun x => F.map m (Classical.choose (hz x)), ?_, ?_⟩
  · ext x
    change F.map k (F.map m _) = i x
    rw [← Functor.map_comp_apply, hm1]
    exact (Classical.choose_spec (hz x)).1
  · ext x
    change F.map l (F.map m _) = j x
    rw [← Functor.map_comp_apply, hm2]
    exact (Classical.choose_spec (hz x)).2

namespace PreservesWeakPullbacksElementwise

/-- `Statement:` Mathlib's `ofTypeFunctor Part` satisfies `PreservesWeakPullbacksElementwise`. -/
theorem part : PreservesWeakPullbacksElementwise (ofTypeFunctor Part.{u}) := by
  intro A B C f g x y e
  have e' : x.map f = y.map g := e
  have hd : x.Dom → y.Dom := fun h => by
    have : (x.map f).Dom := h
    rw [e'] at this; exact this
  have hd' : y.Dom → x.Dom := fun h => by
    have : (y.map g).Dom := h
    rw [← e'] at this; exact this
  have hr : ∀ h : x.Dom, f (x.get h) = g (y.get (hd h)) := fun h => by
    have m1 : f (x.get h) ∈ x.map f := Part.mem_map f (Part.get_mem h)
    have m2 : g (y.get (hd h)) ∈ y.map g := Part.mem_map g (Part.get_mem (hd h))
    rw [e'] at m1
    exact Part.mem_unique m1 m2
  refine ⟨⟨x.Dom, fun h => ⟨(x.get h, y.get (hd h)), hr h⟩⟩, ?_, ?_⟩
  · exact Part.ext' Iff.rfl (fun _ _ => rfl)
  · exact Part.ext' ⟨hd, hd'⟩ (fun _ _ => rfl)

/-- `Statement:` Mathlib's `ofTypeFunctor Set` satisfies `PreservesWeakPullbacksElementwise`. -/
theorem set : PreservesWeakPullbacksElementwise (ofTypeFunctor Set.{u}) := by
  intro A B C f g x y e
  change Set A at x
  change Set B at y
  have e' : f '' x = g '' y := e
  refine ⟨{p | p.1.1 ∈ x ∧ p.1.2 ∈ y}, ?_, ?_⟩
  · show (fun p : Limits.Types.PullbackObj f g => p.1.1) '' _ = x
    ext a
    refine ⟨fun ⟨p, ⟨ha, _⟩, e1⟩ => e1 ▸ ha, fun ha => ?_⟩
    have hm : f a ∈ g '' y := e' ▸ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hfb⟩ := hm
    exact ⟨⟨(a, b), hfb.symm⟩, ⟨ha, hb⟩, rfl⟩
  · show (fun p : Limits.Types.PullbackObj f g => p.1.2) '' _ = y
    ext b
    refine ⟨fun ⟨p, ⟨_, hb⟩, e1⟩ => e1 ▸ hb, fun hb => ?_⟩
    have hm : g b ∈ f '' x := e'.symm ▸ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hga⟩ := hm
    exact ⟨⟨(a, b), hga⟩, ⟨ha, hb⟩, rfl⟩

/-- `Statement:` if `F` and `G` satisfy `PreservesWeakPullbacksElementwise`, so does Mathlib's
    `FunctorToTypes.prod F G`. -/
theorem prod {F G : Type u ⥤ Type u} (hF : PreservesWeakPullbacksElementwise F)
    (hG : PreservesWeakPullbacksElementwise G) :
    PreservesWeakPullbacksElementwise (FunctorToTypes.prod F G) := by
  intro A B C f g x y e
  obtain ⟨z1, h11, h12⟩ := hF f g x.1 y.1 (congrArg Prod.fst e)
  obtain ⟨z2, h21, h22⟩ := hG f g x.2 y.2 (congrArg Prod.snd e)
  exact ⟨(z1, z2), Prod.ext h11 h21, Prod.ext h12 h22⟩

/-- `Statement:` `FunctorToTypes.prod (ofTypeFunctor Part) (ofTypeFunctor Set)`, the functor of
    `Motion.toCoalgebra` (§ XX), satisfies `PreservesWeakPullbacksElementwise`. -/
theorem partSet :
    PreservesWeakPullbacksElementwise
      (FunctorToTypes.prod (ofTypeFunctor Part.{u}) (ofTypeFunctor Set.{u})) :=
  prod part set

end PreservesWeakPullbacksElementwise

-- Statement: the functor of `Motion.toCoalgebra` satisfies `PreservesWeakPullbacks` (by
-- `partSet.preserves`, so with `Classical.choice`).
example :
    PreservesWeakPullbacks (FunctorToTypes.prod (ofTypeFunctor Part.{u}) (ofTypeFunctor Set.{u})) :=
  PreservesWeakPullbacksElementwise.partSet.preserves

-- Statement: NO-GO, constructed here: the functor `S ↦ (S → Prop) → Prop`,
-- `f ↦ (x ↦ (V ↦ x (V ∘ f)))` fails `PreservesWeakPullbacksElementwise`, at `f : Bool → Bool`
-- constant `false` and `g : Unit → Bool` constant `true`, whose pullback is empty. Reading: the
-- functor is the contravariant powerset composed with itself, the neighbourhood functor with `Prop`
-- in place of `2` (the two agree only classically); Gumm and Freese (arXiv:2103.09566, p. 1) name the
-- neighbourhood functor as an exception to weak preservation of pullbacks.
example : ¬ PreservesWeakPullbacksElementwise
    { obj := fun S : Type => (S → Prop) → Prop
      map := fun f => TypeCat.ofHom fun x V => x fun a => V (f a) } := by
  intro h
  let f : Bool ⟶ Bool := TypeCat.ofHom fun _ => false
  let g : Unit ⟶ Bool := TypeCat.ofHom fun _ => true
  let x : (Bool → Prop) → Prop := fun A => A true ∧ ¬ A false
  let y : (Unit → Prop) → Prop := fun _ => False
  obtain ⟨z, hz, -⟩ := h f g x y
    (funext fun V => propext ⟨fun ⟨h1, h2⟩ => h2 h1, False.elim⟩)
  have hP : (fun p : Limits.Types.PullbackObj f g => p.1.1 = true) = fun _ => False :=
    funext fun p => (Bool.false_ne_true p.2).elim
  have h1 : x (fun b => b = true) := ⟨rfl, by decide⟩
  have h2 : x (fun b => b = true) = x (fun _ => False) := by
    rw [← congrFun hz (fun b => b = true), ← congrFun hz (fun _ => False)]
    show z (fun p : Limits.Types.PullbackObj f g => p.1.1 = true) = z (fun _ => False)
    rw [hP]
  rw [h2] at h1
  exact h1.1

namespace Motion

variable {α β γ : Type*}

/-- `Statement:` some `c` on the pairs related by `R` has, at every pair `p`, its `Part.map` and
    image along the first projection equal to `M.structMap p.1.1`, and along the second equal to
    `N.structMap p.1.2`. `Reading:` for carriers in one universe, `isBisim_iff_coalgHom` states it as
    Rutten's bisimulation (TCS 249 (2000), p. 11) for the functor of § XX. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: over `Motion`, the die's project-local structure; the
-- dated search is in `LEAN_CUSTOM_REGISTRY.md`.
def IsBisim (M : Motion α) (N : Motion β) (R : α → β → Prop) : Prop :=
  ∃ c : {p : α × β // R p.1 p.2} → Part {p : α × β // R p.1 p.2} × Set {p : α × β // R p.1 p.2},
    ∀ p, ((c p).1.map (fun q => q.1.1), (fun q => q.1.1) '' (c p).2) = M.structMap p.1.1 ∧
         ((c p).1.map (fun q => q.1.2), (fun q => q.1.2) '' (c p).2) = N.structMap p.1.2

/-- `Statement:` `IsBisim M N R` iff at every pair with `R a b`: UP is defined at `a` iff at `b`,
    the two UP values are related, each step from `a` is matched by a step from `b` to a related
    point, and each step from `b` by one from `a`; both directions. -/
theorem isBisim_iff (M : Motion α) (N : Motion β) (R : α → β → Prop) :
    IsBisim M N R ↔ ∀ a b, R a b →
      ((M.up a).Dom ↔ (N.up b).Dom) ∧
      (∀ (ha : (M.up a).Dom) (hb : (N.up b).Dom), R ((M.up a).get ha) ((N.up b).get hb)) ∧
      (∀ a', M.step a a' → ∃ b', N.step b b' ∧ R a' b') ∧
      (∀ b', N.step b b' → ∃ a', M.step a a' ∧ R a' b') := by
  constructor
  · rintro ⟨c, hc⟩ a b r
    let p : {p : α × β // R p.1 p.2} := ⟨(a, b), r⟩
    obtain ⟨h1, h2⟩ := hc p
    have u1 : (c p).1.map (fun q => q.1.1) = M.up a := congrArg Prod.fst h1
    have u2 : (c p).1.map (fun q => q.1.2) = N.up b := congrArg Prod.fst h2
    have s1 : (fun q : {p : α × β // R p.1 p.2} => q.1.1) '' (c p).2 = {x | M.step a x} :=
      congrArg Prod.snd h1
    have s2 : (fun q : {p : α × β // R p.1 p.2} => q.1.2) '' (c p).2 = {x | N.step b x} :=
      congrArg Prod.snd h2
    have dA : (M.up a).Dom ↔ (c p).1.Dom := by rw [← u1]; exact Iff.rfl
    have dB : (N.up b).Dom ↔ (c p).1.Dom := by rw [← u2]; exact Iff.rfl
    refine ⟨dA.trans dB.symm, fun ha hb => ?_, fun a' ha' => ?_, fun b' hb' => ?_⟩
    · obtain ⟨q, hq⟩ := Part.dom_iff_mem.1 (dA.1 ha)
      have m1 : q.1.1 ∈ M.up a := by
        have := Part.mem_map (fun q : {p : α × β // R p.1 p.2} => q.1.1) hq; rwa [u1] at this
      have m2 : q.1.2 ∈ N.up b := by
        have := Part.mem_map (fun q : {p : α × β // R p.1 p.2} => q.1.2) hq; rwa [u2] at this
      rw [Part.get_eq_of_mem m1 ha, Part.get_eq_of_mem m2 hb]
      exact q.2
    · have : a' ∈ (fun q : {p : α × β // R p.1 p.2} => q.1.1) '' (c p).2 := s1 ▸ ha'
      obtain ⟨q, hq, rfl⟩ := this
      have : q.1.2 ∈ {x | N.step b x} := s2 ▸ ⟨q, hq, rfl⟩
      exact ⟨q.1.2, this, q.2⟩
    · have : b' ∈ (fun q : {p : α × β // R p.1 p.2} => q.1.2) '' (c p).2 := s2 ▸ hb'
      obtain ⟨q, hq, rfl⟩ := this
      have : q.1.1 ∈ {x | M.step a x} := s1 ▸ ⟨q, hq, rfl⟩
      exact ⟨q.1.1, this, q.2⟩
  · intro h
    refine ⟨fun p => (⟨(M.up p.1.1).Dom, fun hd => ⟨((M.up p.1.1).get hd,
        (N.up p.1.2).get ((h _ _ p.2).1.1 hd)), (h _ _ p.2).2.1 _ _⟩⟩,
        {q | M.step p.1.1 q.1.1 ∧ N.step p.1.2 q.1.2}), fun p => ⟨?_, ?_⟩⟩
    · refine Prod.ext (Part.ext' Iff.rfl (fun _ _ => rfl)) (Set.ext fun a' => ⟨?_, ?_⟩)
      · rintro ⟨q, ⟨h1, -⟩, rfl⟩; exact h1
      · intro ha'
        obtain ⟨b', hb', r⟩ := (h _ _ p.2).2.2.1 a' ha'
        exact ⟨⟨(a', b'), r⟩, ⟨ha', hb'⟩, rfl⟩
    · refine Prod.ext (Part.ext' (h _ _ p.2).1 (fun _ _ => rfl)) (Set.ext fun b' => ⟨?_, ?_⟩)
      · rintro ⟨q, ⟨-, h2⟩, rfl⟩; exact h2
      · intro hb'
        obtain ⟨a', ha', r⟩ := (h _ _ p.2).2.2.2 b' hb'
        exact ⟨⟨(a', b'), r⟩, ⟨ha', hb'⟩, rfl⟩

/-- `Statement:` `IsBisim M N R` iff some structure map `str` on the pairs related by `R`, for the
    functor of `Motion.toCoalgebra` (§ XX), makes the two projections the underlying maps of
    coalgebra homomorphisms (Mathlib `Endofunctor.Coalgebra.Hom`) into `M.toCoalgebra` and
    `N.toCoalgebra`; both directions. `Reading:` Rutten's bisimulation, TCS 249 (2000), p. 11. -/
theorem isBisim_iff_coalgHom {α β : Type u} (M : Motion α) (N : Motion β) (R : α → β → Prop) :
    IsBisim M N R ↔
      ∃ str : {p : α × β // R p.1 p.2} ⟶
          (FunctorToTypes.prod (ofTypeFunctor Part.{u}) (ofTypeFunctor Set.{u})).obj
            {p : α × β // R p.1 p.2},
        (∃ h : Endofunctor.Coalgebra.Hom ⟨_, str⟩ M.toCoalgebra,
            h.f = TypeCat.ofHom fun q => q.1.1) ∧
        ∃ h : Endofunctor.Coalgebra.Hom ⟨_, str⟩ N.toCoalgebra,
            h.f = TypeCat.ofHom fun q => q.1.2 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨TypeCat.ofHom c, ⟨⟨TypeCat.ofHom fun q => q.1.1, ?_⟩, rfl⟩,
      ⟨⟨TypeCat.ofHom fun q => q.1.2, ?_⟩, rfl⟩⟩
    · apply ConcreteCategory.hom_ext
      intro p
      exact (hc p).1
    · apply ConcreteCategory.hom_ext
      intro p
      exact (hc p).2
  · rintro ⟨str, ⟨⟨g1, hg1⟩, rfl⟩, ⟨⟨g2, hg2⟩, rfl⟩⟩
    exact ⟨fun p => str p,
      fun p => ⟨ConcreteCategory.congr_hom hg1 p, ConcreteCategory.congr_hom hg2 p⟩⟩

-- Statement: CONTROL: on `Bool` with UP the identity and the one step `false → true`, the map onto
-- `Unit` (UP the identity, every step) is a strict map whose kernel is not a bisimulation (`false`
-- steps, `true` does not) and which has no back clause (`StepBack`).
example : let M := ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a b => a = false ∧ b = true)
    let N := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)
    ∃ φ : Hom M N, ¬ IsBisim M M (fun a a' => φ.toFun a = φ.toFun a') ∧
      ¬ StepBack M N φ.toFun := by
  intro M N
  refine ⟨⟨fun _ => (), fun _ => trivial, fun x => by
    show Part.some () = (Part.some x).map _; rw [Part.map_some]⟩, fun h => ?_, fun hb => ?_⟩
  · obtain ⟨-, -, fo, -⟩ := (isBisim_iff M M _).1 h false true rfl
    obtain ⟨b', ⟨h1, -⟩, -⟩ := fo true ⟨rfl, rfl⟩
    exact Bool.noConfusion h1
  · obtain ⟨b, ⟨h1, -⟩, -⟩ := hb true () trivial
    exact Bool.noConfusion h1

/-- `Statement:` equality is a bisimulation from a motion to itself. `Reading:` Rutten's
    Proposition 5.1 (TCS 249 (2000), p. 31). -/
theorem isBisim_eq (M : Motion α) : IsBisim M M Eq :=
  (isBisim_iff M M Eq).2 fun a _ e => by
    subst e
    exact ⟨Iff.rfl, fun _ _ => rfl, fun a' h => ⟨a', h, rfl⟩, fun a' h => ⟨a', h, rfl⟩⟩

/-- `Statement:` if `R` is a bisimulation from `M` to `N`, `flip R` is one from `N` to `M`.
    `Reading:` Rutten's Theorem 5.2 (p. 31). -/
theorem isBisim_flip {M : Motion α} {N : Motion β} {R : α → β → Prop} (h : IsBisim M N R) :
    IsBisim N M (flip R) := by
  rw [isBisim_iff] at h ⊢
  intro b a r
  obtain ⟨d, g, fo, ba⟩ := h a b r
  exact ⟨d.symm, fun hb ha => g ha hb, fun b' hb' => ba b' hb', fun a' ha' => fo a' ha'⟩

/-- `Statement:` if `R` is a bisimulation from `M` to `N` and `Q` one from `N` to `P`, their
    composite (Mathlib `Relation.Comp`) is one from `M` to `P`. `Reading:` Rutten's Theorem* 5.4
    (p. 32), proved here from `isBisim_iff`. -/
theorem isBisim_comp {M : Motion α} {N : Motion β} {P : Motion γ} {R : α → β → Prop}
    {Q : β → γ → Prop} (hR : IsBisim M N R) (hQ : IsBisim N P Q) :
    IsBisim M P (Relation.Comp R Q) := by
  rw [isBisim_iff] at hR hQ ⊢
  rintro a c ⟨b, rab, qbc⟩
  obtain ⟨d1, g1, f1, b1⟩ := hR a b rab
  obtain ⟨d2, g2, f2, b2⟩ := hQ b c qbc
  refine ⟨d1.trans d2, fun ha hc => ⟨_, g1 ha (d1.1 ha), g2 (d1.1 ha) hc⟩,
    fun a' ha' => ?_, fun c' hc' => ?_⟩
  · obtain ⟨b', hb', r'⟩ := f1 a' ha'
    obtain ⟨c', hc', q'⟩ := f2 b' hb'
    exact ⟨c', hc', b', r', q'⟩
  · obtain ⟨b', hb', q'⟩ := b2 c' hc'
    obtain ⟨a', ha', r'⟩ := b1 b' hb'
    exact ⟨a', ha', b', r', q'⟩

/-- `Statement:` `a` and `b` are related by some bisimulation from `M` to `N`. `Reading:` the union
    of all bisimulations, Rutten's `∼` of Corollary 5.6 (p. 33). -/
-- [ZP-CUSTOM] no Mathlib analog | reason: over `Motion.IsBisim`.
def Bisimilar (M : Motion α) (N : Motion β) (a : α) (b : β) : Prop := ∃ R, IsBisim M N R ∧ R a b

/-- `Statement:` `Bisimilar M M` is an equivalence relation (Mathlib `Equivalence`). `Reading:` the
    equivalence half of the last clause of Rutten's Corollary 5.6 (p. 33), that the greatest
    bisimulation on one system is a bisimulation equivalence; the bisimulation half is
    `isBisim_bisimilar` at `N := M`. Transitivity here uses `isBisim_comp`. -/
theorem bisimilar_equivalence (M : Motion α) : Equivalence (Bisimilar M M) :=
  ⟨fun _ => ⟨Eq, isBisim_eq M, rfl⟩,
   fun ⟨R, hR, r⟩ => ⟨flip R, isBisim_flip hR, r⟩,
   fun ⟨R, hR, r⟩ ⟨Q, hQ, q⟩ => ⟨Relation.Comp R Q, isBisim_comp hR hQ, _, r, q⟩⟩

/-- `Statement:` `Bisimilar M N` is a bisimulation from `M` to `N`. `Reading:` Rutten's Corollary
    5.6 (p. 33): the greatest bisimulation exists. -/
theorem isBisim_bisimilar (M : Motion α) (N : Motion β) : IsBisim M N (Bisimilar M N) := by
  rw [isBisim_iff]
  rintro a b ⟨R, hR, r⟩
  rw [isBisim_iff] at hR
  obtain ⟨d, g, fo, ba⟩ := hR a b r
  refine ⟨d, fun ha hb => ⟨R, (isBisim_iff M N R).2 hR, g ha hb⟩, fun a' ha' => ?_,
    fun b' hb' => ?_⟩
  · obtain ⟨b', hb', r'⟩ := fo a' ha'; exact ⟨b', hb', R, (isBisim_iff M N R).2 hR, r'⟩
  · obtain ⟨a', ha', r'⟩ := ba b' hb'; exact ⟨a', ha', R, (isBisim_iff M N R).2 hR, r'⟩

/-- `Statement:` if `s` is UP- and step-compatible, `s` is a bisimulation from `M` to itself. -/
theorem isBisim_of_compat (M : Motion α) (s : Setoid α) (hu : M.UpCompat s) (hc : M.StepCompat s) :
    IsBisim M M s.r := by
  rw [isBisim_iff]
  intro a a' r
  have hd : ∀ {x x'}, s.r x x' → (M.up x).Dom → (M.up x').Dom := fun r h => by
    obtain ⟨y', hy', -⟩ := hu _ _ _ r (Part.get_mem h); exact Part.dom_iff_mem.2 ⟨y', hy'⟩
  refine ⟨⟨hd r, hd (s.symm r)⟩, fun ha ha' => ?_, fun b hb => hc _ _ _ r hb, fun b hb => ?_⟩
  · obtain ⟨y', hy', r'⟩ := hu _ _ _ r (Part.get_mem ha)
    rw [Part.get_eq_of_mem hy' ha']; exact r'
  · obtain ⟨b', hb', r'⟩ := hc _ _ _ (s.symm r) hb
    exact ⟨b', hb', s.symm r'⟩

/-- `Statement:` if `f` carries steps to steps and has `StepBack` and `UpStrict`, the kernel of `f`
    is a bisimulation from `M` to itself. `Reading:` for carriers in one universe, by `coalgHom_iff`
    (§ XX) the hypotheses say `f` is a coalgebra homomorphism; the bisimulation half of Rutten's
    Proposition* 5.7 (p. 33). -/
theorem isBisim_ker {M : Motion α} {N : Motion β} {f : α → β}
    (hf : ∀ a b, M.step a b → N.step (f a) (f b)) (hb : StepBack M N f) (hu : UpStrict M N f) :
    IsBisim M M (fun a a' => f a = f a') := by
  rw [isBisim_iff]
  intro a a' r
  have dA : (M.up a).Dom ↔ (N.up (f a)).Dom := by rw [hu]; exact Iff.rfl
  have dA' : (M.up a').Dom ↔ (N.up (f a')).Dom := by rw [hu]; exact Iff.rfl
  refine ⟨dA.trans (r ▸ dA'.symm), fun ha ha' => ?_, fun a1 h1 => ?_, fun a1 h1 => ?_⟩
  · have m : f ((M.up a).get ha) ∈ N.up (f a) := by rw [hu]; exact Part.mem_map f (Part.get_mem ha)
    have m' : f ((M.up a').get ha') ∈ N.up (f a') := by
      rw [hu]; exact Part.mem_map f (Part.get_mem ha')
    rw [r] at m
    exact Part.mem_unique m m'
  · obtain ⟨b, hs, e⟩ := hb a' (f a1) (r ▸ hf a a1 h1)
    exact ⟨b, hs, e.symm⟩
  · obtain ⟨b, hs, e⟩ := hb a (f a1) (r.symm ▸ hf a' a1 h1)
    exact ⟨b, hs, e⟩

/-- `Statement:` the kernel of the underlying map of a coalgebra homomorphism (Mathlib
    `Endofunctor.Coalgebra.Hom`) from `M.toCoalgebra` to `N.toCoalgebra` is a bisimulation from `M`
    to itself. -/
theorem isBisim_ker_coalgHom {α β : Type u} {M : Motion α} {N : Motion β}
    (h : Endofunctor.Coalgebra.Hom M.toCoalgebra N.toCoalgebra) :
    IsBisim M M (fun a a' => h.f a = h.f a') := by
  obtain ⟨hf, hb, hu⟩ := (coalgHom_iff M N (fun a => h.f a)).1 ⟨h, rfl⟩
  exact isBisim_ker hf hb hu

/-- `Statement:` if `f` carries steps to steps and has `StepBack` and `UpStrict`, and `Q` is a
    bisimulation from `N` to itself, `fun a a' => Q (f a) (f a')` is one from `M` to itself.
    `Reading:` for carriers in one universe, Rutten's Proposition* 5.9(2) (p. 34). -/
theorem isBisim_preimage {M : Motion α} {N : Motion β} {f : α → β}
    (hf : ∀ a b, M.step a b → N.step (f a) (f b)) (hb : StepBack M N f) (hu : UpStrict M N f)
    {Q : β → β → Prop} (hQ : IsBisim N N Q) : IsBisim M M (fun a a' => Q (f a) (f a')) := by
  rw [isBisim_iff] at hQ ⊢
  intro a a' q
  obtain ⟨d, g, fo, ba⟩ := hQ _ _ q
  have dA : (M.up a).Dom ↔ (N.up (f a)).Dom := by rw [hu]; exact Iff.rfl
  have dA' : (M.up a').Dom ↔ (N.up (f a')).Dom := by rw [hu]; exact Iff.rfl
  refine ⟨dA.trans (d.trans dA'.symm), fun ha ha' => ?_, fun a1 h1 => ?_, fun a1 h1 => ?_⟩
  · have m : f ((M.up a).get ha) ∈ N.up (f a) := by rw [hu]; exact Part.mem_map f (Part.get_mem ha)
    have m' : f ((M.up a').get ha') ∈ N.up (f a') := by
      rw [hu]; exact Part.mem_map f (Part.get_mem ha')
    have := g (dA.1 ha) (dA'.1 ha')
    rw [Part.get_eq_of_mem m, Part.get_eq_of_mem m'] at this
    exact this
  · obtain ⟨t, ht, qt⟩ := fo (f a1) (hf a a1 h1)
    obtain ⟨b, hs, rfl⟩ := hb a' t ht
    exact ⟨b, hs, qt⟩
  · obtain ⟨t, ht, qt⟩ := ba (f a1) (hf a' a1 h1)
    obtain ⟨b, hs, rfl⟩ := hb a t ht
    exact ⟨b, hs, qt⟩

end Motion

/-! ### § XXIII. The adjoined point: tagged or a limit
`Reading:` a second coordinate on the adjoined-points switch (`ZeroParadox/DieCannotBe.lean` § I):
one point adjoined to the finite stages of `ℕ` as a constructor (`Option ℕ`, the tagged point;
Mathlib's `ENat` is `WithTop ℕ`), or as their limit (`NInf`, the untagged point: Escardó's
one-point compactification of `ℕ`, the generic convergent sequence, preprint of JSL 78(3) (2013),
p. 1). `ℕ` adjoins none. Other carriers in the corpus include, on the limit side, final coalgebras
of `1 + X` (`⟨Bool, fun b => cond b PUnit PEmpty⟩`): `Cofix natPF_NatListRegime.Obj` with `natInfinity`
(`ZeroParadox/Computability/NatListRegime.lean`, `ZeroParadox/Computability/GroundZero.lean`) and
`M natPF_RootCutTrichotomy` (`mixed_cofix_nonempty`, `ZeroParadox/Computability/RootCutTrichotomy.lean`);
on the tagged side, `ENat` in `enat_fp_iff` (`ZeroParadox/Miniature.lean`). -/

/-- `Statement:` Escardó's `ℕ∞`: the decreasing sequences, `x (i + 1) = true → x i = true`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's `ENat` (`WithTop ℕ`) and `OnePoint ℕ`
-- (`Option ℕ`) adjoin the point at infinity as a constructor; the decreasing-sequence presentation
-- was not located in the pinned Mathlib (the dated search is in `LEAN_CUSTOM_REGISTRY.md`).
def NInf : Type := {x : ℕ → Bool // ∀ i, x (i + 1) = true → x i = true}

namespace NInf

/-- `Statement:` the finite stage `n̲ = 1ⁿ0^ω`. -/
def ofNat (n : ℕ) : NInf := ⟨fun i => decide (i < n), fun i h => by
  simp only [decide_eq_true_eq] at h ⊢; omega⟩

/-- `Statement:` the point `∞ = 1^ω`. -/
def infty : NInf := ⟨fun _ => true, fun _ _ => rfl⟩

/-- `Statement:` points agreeing at every index are equal. -/
theorem ext {x y : NInf} (h : ∀ i, x.1 i = y.1 i) : x = y := Subtype.ext (funext h)

/-- `Statement:` a `true` at `n` gives `true` at every `i ≤ n`. -/
theorem true_le (x : NInf) {n : ℕ} (h : x.1 n = true) : ∀ i, i ≤ n → x.1 i = true := by
  induction n with
  | zero => intro i hi; rw [Nat.le_zero.1 hi]; exact h
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · exact ih (x.2 n h) i (by omega)
    · rw [show i = n + 1 by omega]; exact h

/-- `Statement:` a `false` at `n` gives `false` at every `i ≥ n`. -/
theorem false_ge (x : NInf) {n : ℕ} (h : x.1 n = false) : ∀ i, n ≤ i → x.1 i = false := by
  intro i hi
  cases hx : x.1 i
  · rfl
  · rw [true_le x hx n hi] at h; cases h

/-- `Statement:` if `x n = false`, `x = k̲` for some `k ≤ n` (Escardó, Lemma 3.2, p. 4). -/
theorem eq_ofNat_of_false (x : NInf) : ∀ n, x.1 n = false → ∃ k, k ≤ n ∧ x = ofNat k := by
  intro n
  induction n with
  | zero =>
    intro h
    refine ⟨0, le_refl _, ext fun i => ?_⟩
    rw [false_ge x h i (Nat.zero_le _)]; rfl
  | succ n ih =>
    intro h
    cases hn : x.1 n with
    | false => obtain ⟨k, hk, e⟩ := ih hn; exact ⟨k, by omega, e⟩
    | true =>
      refine ⟨n + 1, le_refl _, ext fun i => ?_⟩
      show x.1 i = decide (i < n + 1)
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · rw [true_le x hn i (by omega)]; exact (decide_eq_true hlt).symm
      · rw [false_ge x h i hge]; exact (decide_eq_false (Nat.not_lt.2 hge)).symm

/-- `Statement:` a point other than every `k̲` is `∞` (Escardó, Lemma 3.3, p. 4). -/
theorem eq_infty_of_ne_ofNat (x : NInf) (h : ∀ k, x ≠ ofNat k) : x = infty :=
  ext fun n => by
    cases hx : x.1 n with
    | true => rfl
    | false => obtain ⟨k, _, e⟩ := eq_ofNat_of_false x n hx; exact absurd e (h k)

/-- `Statement:` no finite stage is `∞`. -/
theorem ofNat_ne_infty (n : ℕ) : ofNat n ≠ infty := fun h => by
  have := congrArg (fun x : NInf => x.1 n) h; simp [ofNat, infty] at this

/-- `Statement:` `epsSeq p n = p 0̲ && … && p n̲`. -/
def epsSeq (p : NInf → Bool) : ℕ → Bool
  | 0 => p (ofNat 0)
  | n + 1 => epsSeq p n && p (ofNat (n + 1))

/-- `Statement:` the point with sequence `epsSeq p` (Escardó, Theorem 3.5, p. 5). -/
def eps (p : NInf → Bool) : NInf := ⟨epsSeq p, fun i h => by
  simp only [epsSeq, Bool.and_eq_true] at h; exact h.1⟩

/-- `Statement:` if `epsSeq p n = true`, then `p n̲ = true`. -/
theorem eps_ofNat_val (p : NInf → Bool) (n : ℕ) : epsSeq p n = true → p (ofNat n) = true := by
  cases n with
  | zero => exact id
  | succ n => intro h; simp only [epsSeq, Bool.and_eq_true] at h; exact h.2

/-- `Statement:` if `p (eps p) = true`, `p` is `true` everywhere: `eps` is a selection function
    (Escardó, Definition 2.1, p. 3, and Theorem 3.5, p. 5). -/
theorem eps_spec (p : NInf → Bool) (h : p (eps p) = true) : ∀ x, p x = true := by
  have hall : ∀ n, epsSeq p n = true := by
    intro n
    induction n with
    | zero =>
      cases h0 : epsSeq p 0 with
      | true => rfl
      | false =>
        have e : eps p = ofNat 0 := ext fun i => by
          show epsSeq p i = decide (i < 0)
          have := false_ge (eps p) (show (eps p).1 0 = false from h0) i (Nat.zero_le _)
          rw [show epsSeq p i = false from this]; exact (decide_eq_false (Nat.not_lt_zero i)).symm
        rw [e] at h; exact absurd h (by simpa [epsSeq] using h0)
    | succ n ih =>
      cases h1 : epsSeq p (n + 1) with
      | true => rfl
      | false =>
        have e : eps p = ofNat (n + 1) := ext fun i => by
          show epsSeq p i = decide (i < n + 1)
          rcases Nat.lt_or_ge i (n + 1) with hlt | hge
          · rw [show epsSeq p i = true from
              true_le (eps p) (show (eps p).1 n = true from ih) i (by omega)]
            exact (decide_eq_true hlt).symm
          · rw [show epsSeq p i = false from
              false_ge (eps p) (show (eps p).1 (n + 1) = false from h1) i hge]
            exact (decide_eq_false (Nat.not_lt.2 hge)).symm
        rw [e] at h
        simp only [epsSeq, ih, Bool.true_and] at h1
        rw [h] at h1; cases h1
  have hinf : eps p = infty := ext hall
  have hω : p infty = true := hinf ▸ h
  intro x
  cases hx : p x with
  | true => rfl
  | false =>
    exfalso
    have : ∀ k, x ≠ ofNat k := fun k e => by
      rw [e, eps_ofNat_val p k (hall k)] at hx; cases hx
    rw [eq_infty_of_ne_ofNat x this, hω] at hx; cases hx

/-- `Statement:` every `p : NInf → Bool` is `false` somewhere or `true` everywhere (Escardó,
    Corollary 3.6, p. 5). -/
theorem omniscient (p : NInf → Bool) : (∃ x, p x = false) ∨ ∀ x, p x = true := by
  cases h : p (eps p) with
  | false => exact Or.inl ⟨eps p, h⟩
  | true => exact Or.inr (eps_spec p h)

/-- `Statement:` `detSeq r n = !r 0 && … && !r n`. -/
def detSeq (r : ℕ → Bool) : ℕ → Bool
  | 0 => !r 0
  | n + 1 => detSeq r n && !r (n + 1)

/-- `Statement:` the point with sequence `detSeq r`. -/
def det (r : ℕ → Bool) : NInf := ⟨detSeq r, fun i h => by
  simp only [detSeq, Bool.and_eq_true] at h; exact h.1⟩

/-- `Statement:` if `detSeq r n = true`, `r k = false` for every `k ≤ n`. -/
theorem detSeq_true (r : ℕ → Bool) : ∀ n, detSeq r n = true → ∀ k ≤ n, r k = false := by
  intro n
  induction n with
  | zero => intro h k hk; rw [Nat.le_zero.1 hk]; simpa [detSeq] using h
  | succ n ih =>
    intro h k hk
    simp only [detSeq, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_or_ge k (n + 1) with hl | hg
    · exact ih h.1 k (by omega)
    · rw [show k = n + 1 by omega]; exact h.2

/-- `Statement:` if `detSeq r n = false`, `r k = true` for some `k ≤ n`. -/
theorem detSeq_false (r : ℕ → Bool) : ∀ n, detSeq r n = false → ∃ k, k ≤ n ∧ r k = true := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, le_rfl, by simpa [detSeq] using h⟩
  | succ n ih =>
    intro h
    simp only [detSeq, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
    rcases h with h | h
    · obtain ⟨k, hk, e⟩ := ih h; exact ⟨k, by omega, e⟩
    · exact ⟨n + 1, le_rfl, h⟩

/-- `Statement:` `det r = ∞` iff `r` is `false` everywhere; both directions. -/
theorem det_eq_infty_iff (r : ℕ → Bool) : det r = infty ↔ ∀ n, r n = false := by
  constructor
  · intro hinf n
    exact detSeq_true r n (by
      have := congrArg (fun x : NInf => x.1 n) hinf; simpa [det, infty] using this) n le_rfl
  · intro hall
    exact ext fun n => by
      show detSeq r n = true
      induction n with
      | zero => simp [detSeq, hall 0]
      | succ n ih => simp [detSeq, ih, hall (n + 1)]

/-- `Statement:` on `Bool`, `(a != b) = false ↔ a = b`; both directions. -/
theorem bool_bne_eq_false_iff (a b : Bool) : (a != b) = false ↔ a = b := by
  cases a <;> cases b <;> exact ⟨fun h => by first | rfl | exact absurd h (by decide),
    fun h => by first | rfl | exact absurd h (by decide)⟩

/-- `Statement:` `x = y` iff `x.1 n != y.1 n` is `false` at every `n`; both directions. -/
theorem eq_iff_all_bne_false (x y : NInf) : x = y ↔ ∀ n, (x.1 n != y.1 n) = false :=
  ⟨fun e n => by rw [e]; exact (bool_bne_eq_false_iff _ _).2 rfl,
   fun h => ext fun n => (bool_bne_eq_false_iff _ _).1 (h n)⟩

/-- `Statement:` `none ↦ ∞`, `some n ↦ n̲`. -/
def ofOption : Option ℕ → NInf
  | none => infty
  | some n => ofNat n

/-- `Statement:` successor: prepend a `true`. -/
def succ (x : NInf) : NInf := ⟨fun i => match i with
  | 0 => true
  | j + 1 => x.1 j, fun i h => by
    cases i with
    | zero => rfl
    | succ j => exact x.2 j h⟩

/-- `Statement:` `succ ∞ = ∞`. -/
theorem succ_infty : succ infty = infty := ext fun i => by cases i <;> rfl

/-- `Statement:` `succ n̲ = (n + 1)̲`. -/
theorem succ_ofNat (n : ℕ) : succ (ofNat n) = ofNat (n + 1) := ext fun i => by
  cases i with
  | zero => exact (decide_eq_true (Nat.succ_pos n)).symm
  | succ j =>
    show decide (j < n) = decide (j + 1 < n + 1)
    exact decide_eq_decide.2 Nat.succ_lt_succ_iff.symm

/-- `Statement:` if `succ y = ∞`, then `y = ∞`. -/
theorem infty_of_succ_eq_infty {y : NInf} (h : succ y = infty) : y = infty :=
  ext fun j => congrArg (fun z : NInf => z.1 (j + 1)) h

/-- `Statement:` for every `p : NInf → Bool`, some point other than `∞` has `p = false`, or every
    finite stage has `p = true` (Escardó, Lemma 8.1, p. 14, by his proof). -/
theorem exists_ne_infty_eq_false_or (p : NInf → Bool) :
    (∃ x, x ≠ infty ∧ p x = false) ∨ ∀ n, p (ofNat n) = true := by
  rcases omniscient (fun y => p y == p (succ y)) with ⟨y, hy⟩ | hall
  · have hne : y ≠ infty := fun e => by
      subst e
      rw [succ_infty] at hy
      cases h : p infty <;> rw [h] at hy <;> exact absurd hy (by decide)
    have hne' : succ y ≠ infty := fun e => hne (infty_of_succ_eq_infty e)
    left
    cases hp : p y with
    | false => exact ⟨y, hne, hp⟩
    | true =>
      cases hs : p (succ y) with
      | false => exact ⟨succ y, hne', hs⟩
      | true => rw [hp, hs] at hy; exact absurd hy (by decide)
  · cases h0 : p (ofNat 0) with
    | false => exact Or.inl ⟨ofNat 0, ofNat_ne_infty 0, h0⟩
    | true =>
      right
      intro n
      induction n with
      | zero => exact h0
      | succ n ih =>
        have := hall (ofNat n)
        rw [succ_ofNat, ih] at this
        cases hq : p (ofNat (n + 1)) with
        | true => rfl
        | false => rw [hq] at this; exact absurd this (by decide)

/-- `Statement:` `NInf` is separated: `¬¬ (b = y) → b = y` (Escardó's term, p. 5). -/
theorem separated {b y : NInf} (h : ¬¬ b = y) : b = y := ext fun i => by
  cases hb : b.1 i <;> cases hy : y.1 i
  · rfl
  · exact absurd (fun e : b = y => by rw [e, hy] at hb; cases hb) h
  · exact absurd (fun e : b = y => by rw [e, hy] at hb; cases hb) h
  · rfl

/-- `Statement:` a point other than `∞` is not not a finite stage. -/
theorem not_not_exists_ofNat (x : NInf) (hx : x ≠ infty) : ¬¬ ∃ k, x = ofNat k :=
  fun hn => hx (eq_infty_of_ne_ofNat x fun k e => hn ⟨k, e⟩)

/-- `Statement:` `isAt 0 b = !b 0`, `isAt (m + 1) b = b m && !b (m + 1)`. -/
def isAt : ℕ → NInf → Bool
  | 0, b => !b.1 0
  | m + 1, b => b.1 m && !b.1 (m + 1)

/-- `Statement:` `isAt m b = true ↔ b = m̲`: a `Bool` test isolating each finite stage; both
    directions. -/
theorem isAt_iff (m : ℕ) (b : NInf) : isAt m b = true ↔ b = ofNat m := by
  constructor
  · intro h
    cases m with
    | zero =>
      have h0 : b.1 0 = false := by
        cases hb : b.1 0
        · rfl
        · simp [isAt, hb] at h
      obtain ⟨k, hk, e⟩ := eq_ofNat_of_false b 0 h0
      rw [e, show k = 0 by omega]
    | succ m =>
      simp only [isAt, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨k, hk, e⟩ := eq_ofNat_of_false b (m + 1) h.2
      have hm : (ofNat k).1 m = true := e ▸ h.1
      have hmk : m < k := of_decide_eq_true hm
      rw [e, show k = m + 1 by omega]
  · rintro rfl
    cases m with
    | zero => rfl
    | succ m =>
      show (decide (m < m + 1) && !decide (m + 1 < m + 1)) = true
      rw [decide_eq_true (Nat.lt_succ_self m), decide_eq_false (Nat.lt_irrefl _)]; rfl

/-- `Statement:` `hmap y z` is `z i || (succ z i && !y i)` at every `i`. -/
def hmap (y z : NInf) : NInf := ⟨fun i => z.1 i || ((succ z).1 i && !y.1 i), fun i h => by
  change (z.1 (i + 1) || ((succ z).1 (i + 1) && !y.1 (i + 1))) = true at h
  change (z.1 i || ((succ z).1 i && !y.1 i)) = true
  cases hz : z.1 (i + 1) with
  | true => rw [z.2 i hz]; rfl
  | false =>
    rw [hz, Bool.false_or] at h
    have : (succ z).1 (i + 1) = z.1 i := rfl
    rw [this, Bool.and_eq_true] at h
    rw [h.1]; rfl⟩

/-- `Statement:` if `y n = true`, `hmap y n̲ = n̲`. -/
theorem hmap_ofNat_of_true (y : NInf) (n : ℕ) (hy : y.1 n = true) :
    hmap y (ofNat n) = ofNat n := ext fun i => by
  show ((ofNat n).1 i || ((succ (ofNat n)).1 i && !y.1 i)) = (ofNat n).1 i
  rw [succ_ofNat]
  show (decide (i < n) || (decide (i < n + 1) && !y.1 i)) = decide (i < n)
  rcases Nat.lt_trichotomy i n with h | h | h
  · rw [decide_eq_true h]; rfl
  · subst h; rw [hy, decide_eq_false (Nat.lt_irrefl i)]; cases decide (i < i + 1) <;> rfl
  · rw [decide_eq_false (by omega : ¬ i < n), decide_eq_false (by omega : ¬ i < n + 1)]; rfl

/-- `Statement:` if `y n = false`, `hmap y n̲ = (n + 1)̲`. -/
theorem hmap_ofNat_of_false (y : NInf) (n : ℕ) (hy : y.1 n = false) :
    hmap y (ofNat n) = ofNat (n + 1) := ext fun i => by
  show ((ofNat n).1 i || ((succ (ofNat n)).1 i && !y.1 i)) = (ofNat (n + 1)).1 i
  rw [succ_ofNat]
  show (decide (i < n) || (decide (i < n + 1) && !y.1 i)) = decide (i < n + 1)
  rcases Nat.lt_trichotomy i n with h | h | h
  · rw [decide_eq_true h, decide_eq_true (by omega : i < n + 1)]; rfl
  · subst h
    rw [hy, decide_eq_false (Nat.lt_irrefl i), decide_eq_true (Nat.lt_succ_self i)]; rfl
  · rw [decide_eq_false (by omega : ¬ i < n), decide_eq_false (by omega : ¬ i < n + 1)]; rfl

/-- `Statement:` `hmap y n̲ ≠ y` at every finite stage. -/
theorem hmap_ofNat_ne (y : NInf) (n : ℕ) : hmap y (ofNat n) ≠ y := by
  cases hy : y.1 n with
  | true =>
    rw [hmap_ofNat_of_true y n hy]
    intro e
    have := congrArg (fun z : NInf => z.1 n) e -- [ZP port] Lean 4.35: arrives beta-reduced
    rw [hy] at this
    exact absurd this (by rw [show (ofNat n).1 n = false from decide_eq_false (Nat.lt_irrefl n)]; decide)
  | false =>
    rw [hmap_ofNat_of_false y n hy]
    intro e
    have := congrArg (fun z : NInf => z.1 n) e -- [ZP port] Lean 4.35: arrives beta-reduced
    rw [hy] at this
    exact absurd this (by
      rw [show (ofNat (n + 1)).1 n = true from decide_eq_true (Nat.lt_succ_self n)]; decide)

/-- `Statement:` if `z ≠ ∞`, then `hmap y z ≠ y`. -/
theorem hmap_ne_of_ne_infty (y z : NInf) (hz : z ≠ infty) : hmap y z ≠ y := fun e =>
  hz (eq_infty_of_ne_ofNat z fun k ek => by rw [ek] at e; exact hmap_ofNat_ne y k e)

/-- `Statement:` every finite stage other than `y` is `hmap y j̲` for some `j`. -/
theorem exists_hmap_eq (y : NInf) (k : ℕ) (hk : ofNat k ≠ y) :
    ∃ j, hmap y (ofNat j) = ofNat k := by
  cases hyk : y.1 k with
  | true => exact ⟨k, hmap_ofNat_of_true y k hyk⟩
  | false =>
    cases k with
    | zero =>
      have : isAt 0 y = true := by show (!y.1 0) = true; rw [hyk]; rfl
      exact absurd ((isAt_iff 0 y).1 this).symm hk
    | succ j =>
      cases hyj : y.1 j with
      | false => exact ⟨j, hmap_ofNat_of_false y j hyj⟩
      | true =>
        have : isAt (j + 1) y = true := by
          show (y.1 j && !y.1 (j + 1)) = true; rw [hyj, hyk]; rfl
        exact absurd ((isAt_iff (j + 1) y).1 this).symm hk

end NInf

namespace Motion

/-- `Statement:` if a `Bool` test `t` isolates `y` (`t b = true ↔ b = y`), every `Bool`-valued step
    on `NInf` meets the trichotomy at `y`. `Reading:` "isolates": Escardó,
    arXiv:2609.10447v3, Def. 3.2. -/
theorem overTrichotomy_ninf_of_isolating (y : NInf) (t : NInf → Bool)
    (ht : ∀ b, t b = true ↔ b = y) (r : NInf → NInf → Bool) :
    (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y := by
  rcases NInf.omniscient (fun b => !(r y b && !t b)) with ⟨b, hb⟩ | hall
  · have hb2 : (!(r y b && !t b)) = false := hb
    have h1 : r y b = true ∧ t b = false := by
      revert hb2; cases r y b <;> cases t b <;> decide
    refine Or.inr (Or.inr ⟨b, h1.1, fun e => ?_⟩)
    have := (ht b).2 e
    rw [h1.2] at this; cases this
  · have key : ∀ b, r y b = true → t b = true := fun b hb => by
      have h3 : (!(r y b && !t b)) = true := hall b
      revert h3 hb; cases r y b <;> cases t b <;> decide
    cases hyy : r y y with
    | true => exact Or.inr (Or.inl ⟨hyy, fun b hb => (ht b).1 (key b hb)⟩)
    | false =>
      refine Or.inl fun b hb => ?_
      have hb' : r y b = true := hb
      have e := (ht b).1 (key b hb')
      rw [e, hyy] at hb'; cases hb'

/-- `Statement:` every `Bool`-valued step on `NInf` meets the trichotomy at every point, with no
    hypothesis. `Reading:` Escardó's Lemma 8.1 (`NInf.exists_ne_infty_eq_false_or`) composed with
    `NInf.hmap`, which avoids `y` at every `z ≠ ∞` (`NInf.hmap_ne_of_ne_infty`), and
    `NInf.separated`; the route is constructed here. -/
theorem overTrichotomy_ninf_boolStep (r : NInf → NInf → Bool) (y : NInf) :
    (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y := by
  cases hyy : r y y with
  | false =>
    rcases NInf.omniscient (fun b => !r y b) with ⟨b, hb⟩ | hall
    · have hb2 : (!r y b) = false := hb
      have hb' : r y b = true := by revert hb2; cases r y b <;> decide
      exact Or.inr (Or.inr ⟨b, hb', fun e => by rw [e, hyy] at hb'; cases hb'⟩)
    · exact Or.inl fun b hb => by
        have hb' : r y b = true := hb
        have h3 : (!r y b) = true := hall b
        rw [hb'] at h3; cases h3
  | true =>
    rcases NInf.exists_ne_infty_eq_false_or (fun z => !r y (NInf.hmap y z)) with ⟨z, hz, hq⟩ | hB
    · have hq2 : (!r y (NInf.hmap y z)) = false := hq
      have hq' : r y (NInf.hmap y z) = true := by revert hq2; cases r y (NInf.hmap y z) <;> decide
      exact Or.inr (Or.inr ⟨NInf.hmap y z, hq', NInf.hmap_ne_of_ne_infty y z hz⟩)
    · have hB' : ∀ n, r y (NInf.hmap y (NInf.ofNat n)) = false := fun n => by
        have h3 : (!r y (NInf.hmap y (NInf.ofNat n))) = true := hB n
        revert h3; cases r y (NInf.hmap y (NInf.ofNat n)) <;> decide
      cases hinf : r y NInf.infty with
      | false =>
        refine Or.inr (Or.inl ⟨hyy, fun b hb => NInf.separated fun hne => ?_⟩)
        have hb' : r y b = true := hb
        have hbinf : b ≠ NInf.infty := fun e => by rw [e, hinf] at hb'; cases hb'
        apply NInf.not_not_exists_ofNat b hbinf
        rintro ⟨k, rfl⟩
        obtain ⟨j, hj⟩ := NInf.exists_hmap_eq y k hne
        have := hB' j
        rw [hj, hb'] at this; cases this
      | true =>
        rcases NInf.exists_ne_infty_eq_false_or (fun x => !r y x) with ⟨x, hx, hpx⟩ | hN
        · have hpx2 : (!r y x) = false := hpx
          have hpx' : r y x = true := by revert hpx2; cases r y x <;> decide
          have hy : y ≠ NInf.infty := by
            intro e
            apply NInf.not_not_exists_ofNat x hx
            rintro ⟨k, rfl⟩
            have := hB' k
            rw [NInf.hmap_ofNat_of_true y k (by rw [e]; rfl), hpx'] at this; cases this
          exact Or.inr (Or.inr ⟨NInf.infty, hinf, fun e => hy e.symm⟩)
        · have hN' : ∀ n, r y (NInf.ofNat n) = false := fun n => by
            have h3 : (!r y (NInf.ofNat n)) = true := hN n
            revert h3; cases r y (NInf.ofNat n) <;> decide
          have hyinf : y = NInf.infty := NInf.eq_infty_of_ne_ofNat y fun k e => by
            have := hN' k; rw [← e, hyy] at this; cases this
          refine Or.inr (Or.inl ⟨hyy, fun b hb => ?_⟩)
          have hb' : r y b = true := hb
          rw [hyinf]
          exact NInf.eq_infty_of_ne_ofNat b fun k e => by rw [e, hN' k] at hb'; cases hb'

/-- `Statement:` every `Bool`-valued step on `NInf` has a total selector, `a ↦ eps (b ↦ !r a b)`. -/
theorem selectedTotal_ninf_boolStep (r : NInf → NInf → Bool) :
    (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).SelectedTotal := by
  refine ⟨fun a => NInf.eps (fun b => !r a b), fun a ⟨b, hb⟩ => ?_⟩
  show r a (NInf.eps fun b => !r a b) = true
  cases h : r a (NInf.eps fun b => !r a b) with
  | true => rfl
  | false =>
    have := NInf.eps_spec (fun b => !r a b) (show (!r a (NInf.eps fun b => !r a b)) = true by
      rw [h]; rfl) b
    have hb' : r a b = true := hb
    have h2 : (!r a b) = true := this
    rw [hb'] at h2; cases h2

/-- `Statement:` if the trichotomy holds at every point of every `Bool`-valued step on `Option ℕ`,
    then the limited principle of omniscience (LPO) holds; read at `none`. -/
theorem lpo_of_trichotomy_option_boolStep
    (H : ∀ (r : Option ℕ → Option ℕ → Bool) (y : Option ℕ),
      (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y) :
    ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false := by
  intro α
  rcases H (fun _ b => b.elim false α) none with h | ⟨hs, _⟩ | ⟨b, hb, _⟩
  · exact Or.inr fun n => by
      cases hn : α n with
      | false => rfl
      | true => exact absurd (show (some n).elim false α = true from hn) (h (some n))
  · exact absurd (show false = true from hs) Bool.false_ne_true
  · cases b with
    | none => exact absurd (show false = true from hb) Bool.false_ne_true
    | some n => exact Or.inl ⟨n, hb⟩

/-- `Statement:` and back: LPO gives the trichotomy at every point of every `Bool`-valued step on
    `Option ℕ`. -/
theorem overTrichotomy_option_boolStep_of_lpo
    (h : ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false)
    (r : Option ℕ → Option ℕ → Bool) (y : Option ℕ) :
    (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y := by
  have hb : ∀ b, (r y b && !decide (b = y)) = true → r y b = true ∧ b ≠ y := by
    intro b hb
    cases decEq b y with -- [ZP port] Lean 4.35: rcases on `Decidable` no longer binds names
    | isFalse hne =>
      cases hr : r y b
      · rw [hr] at hb; cases hb
      · exact ⟨rfl, hne⟩
    | isTrue he =>
      rw [decide_eq_true he] at hb
      cases hr : r y b <;> rw [hr] at hb <;> cases hb
  have hc : ∀ b, (r y b && !decide (b = y)) = false → r y b = true → b = y := by
    intro b hb hr
    cases decEq b y with -- [ZP port] Lean 4.35: rcases on `Decidable` no longer binds names
    | isFalse hne => rw [hr, decide_eq_false hne] at hb; cases hb
    | isTrue he => exact he
  rcases h (fun n => r y (some n) && !decide (some n = y)) with ⟨n, hn⟩ | hall
  · exact Or.inr (Or.inr ⟨some n, hb _ hn⟩)
  · cases hnone : (r y none && !decide (none = y)) with
    | true => exact Or.inr (Or.inr ⟨none, hb _ hnone⟩)
    | false =>
      have hall' : ∀ b, r y b = true → b = y := by
        intro b hr
        cases b with
        | none => exact hc none hnone hr
        | some n => exact hc (some n) (hall n) hr
      cases hyy : r y y with
      | true => exact Or.inr (Or.inl ⟨hyy, hall'⟩)
      | false =>
        refine Or.inl fun b hs => ?_
        have hr : r y b = true := hs
        have e := hall' b hr
        rw [e, hyy] at hr; cases hr

/-- `Statement:` if every `Bool`-valued step on `Option ℕ` has a total selector, then LPO; one way,
    read at `none`. -/
theorem lpo_of_selectedTotal_option_boolStep
    (h : ∀ r : Option ℕ → Option ℕ → Bool,
      (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).SelectedTotal) :
    ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false := by
  intro α
  obtain ⟨f, hf⟩ := h (fun _ b => b.elim false α)
  have key : ∀ n, α n = true → (f none).elim false α = true := fun n hn => hf none ⟨some n, hn⟩
  cases hfn : f none with
  | none =>
    refine Or.inr fun n => ?_
    cases hn : α n with
    | false => rfl
    | true =>
      have := key n hn
      rw [hfn] at this; cases this
  | some m =>
    cases hm : α m with
    | true => exact Or.inl ⟨m, hm⟩
    | false =>
      refine Or.inr fun n => ?_
      cases hn : α n with
      | false => rfl
      | true =>
        have := key n hn
        rw [hfn] at this
        have h2 : α m = true := this
        rw [hm] at h2; cases h2

end Motion

namespace NInf

/-- `Statement:` if a `Bool` test `t` isolates `∞`, deciding membership in `{∞}`, the weak limited
    principle of omniscience (WLPO) holds. `Reading:` "isolates": `∞` is isolated (Escardó,
    arXiv:2609.10447v3, Def. 3.2, p. 14), as data; compare his Examples 3.3(5) with the `Nonempty`
    iff example (`ZeroParadox/DieCannotBe.lean` § XXVII), of which this is the forward direction at
    the `Prop` level. By `isolating_infty_iff`, `t` satisfies TypeTopology's `basic-discontinuity`;
    its `basic-discontinuity-taboo` (`Taboos.BasicDiscontinuity`, retrieved 2026-10-29, for the
    `ℕ∞`-indexed `WLPO`) is Escardó's WLPO row with Lemma 3.3 (JSL 78(3) (2013), preprint p. 4). -/
theorem wlpo_of_isolating_infty (t : NInf → Bool) (ht : ∀ b, t b = true ↔ b = infty) :
    ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false := fun r => by
  cases h : t (det r) with
  | true => exact Or.inl ((det_eq_infty_iff r).1 ((ht _).1 h))
  | false =>
    refine Or.inr fun hall => ?_
    rw [(ht _).2 ((det_eq_infty_iff r).2 hall)] at h; cases h

/-- `Statement:` a `Bool` test isolates `∞` iff it is `false` at every `n̲` and `true` at `∞`; both
    directions, right to left by Escardó's Lemma 3.3 (p. 4, `eq_infty_of_ne_ofNat`). -/
theorem isolating_infty_iff (t : NInf → Bool) :
    (∀ b, t b = true ↔ b = infty) ↔ ((∀ n, t (ofNat n) = false) ∧ t infty = true) := by
  constructor
  · intro ht
    refine ⟨fun n => ?_, (ht _).2 rfl⟩
    cases h : t (ofNat n) with
    | false => rfl
    | true => exact absurd ((ht _).1 h) (ofNat_ne_infty n)
  · rintro ⟨h0, h1⟩ b
    constructor
    · intro hb
      exact eq_infty_of_ne_ofNat b fun k e => by rw [e, h0 k] at hb; cases hb
    · rintro rfl; exact h1

/-- `Statement:` if WLPO holds, any two points of `NInf` are equal or not. -/
theorem eqOr_of_wlpo (h : ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false)
    (x y : NInf) : x = y ∨ x ≠ y :=
  (h (fun n => x.1 n != y.1 n)).imp (eq_iff_all_bne_false x y).2
    (fun hn e => hn ((eq_iff_all_bne_false x y).1 e))

/-- `Statement:` if every point of `NInf` is `∞` or not, WLPO holds (Escardó, p. 4, the WLPO row,
    right to left). -/
theorem wlpo_of_eqOr_infty (h : ∀ x : NInf, x = infty ∨ x ≠ infty) :
    ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false := fun r =>
  (h (det r)).imp (det_eq_infty_iff r).1 (fun hne hall => hne ((det_eq_infty_iff r).2 hall))

/-- `Statement:` WLPO iff any two points of `NInf` are equal or not; both directions. `Reading:`
    compare TypeTopology `Taboos.WLPO` (`WLPO` there type-valued, `ℕ∞`-indexed); ours is the `Prop`
    form of its `WLPO-traditional`, bits complemented (`ZeroParadox/DieCannotBe.lean` § XXVII). -/
theorem wlpo_iff_eqOr :
    (∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false) ↔ ∀ x y : NInf, x = y ∨ x ≠ y :=
  ⟨eqOr_of_wlpo, fun h => wlpo_of_eqOr_infty fun x => h x infty⟩

end NInf

namespace Motion

/-- `Statement:` if some `Bool`-valued step on `NInf` steps from `∞` to `∞` only, WLPO holds. -/
theorem wlpo_of_selfOnlyAt_infty (r : NInf → NInf → Bool)
    (h : (ofTotal id (fun _ => rfl) (fun a b => r a b = true)).SelfOnlyAt NInf.infty) :
    ∀ α : ℕ → Bool, (∀ n, α n = false) ∨ ¬ ∀ n, α n = false :=
  NInf.wlpo_of_isolating_infty (r NInf.infty) fun b => ⟨fun hb => h.2 b hb, fun e => e ▸ h.1⟩

/-- `Statement:` if `p ∞ = true`, WLPO holds or `p` is `true` at some point other than `∞`: the
    trichotomy at `∞` of the step `a ↦ {b | p b}`, by `overTrichotomy_ninf_boolStep`. -/
theorem wlpo_or_leavesAt_infty (p : NInf → Bool) (hp : p NInf.infty = true) :
    (∀ α : ℕ → Bool, (∀ n, α n = false) ∨ ¬ ∀ n, α n = false) ∨
      ∃ b, b ≠ NInf.infty ∧ p b = true := by
  rcases overTrichotomy_ninf_boolStep (fun _ b => p b) NInf.infty with h | h | ⟨b, hb, hne⟩
  · exact absurd hp (h NInf.infty)
  · exact Or.inl (wlpo_of_selfOnlyAt_infty _ h)
  · exact Or.inr ⟨b, hne, hb⟩

end Motion

/-- `Statement:` WLPO as data: at every `r : ℕ → Bool`, a decision of `∀ n, r n = false`. -/
def WLPOData : Type := ∀ r : ℕ → Bool, Decidable (∀ n, r n = false)

/-- `Statement:` LPO as data: at every `r : ℕ → Bool`, a decision of `∃ n, r n = true`. -/
def LPOData : Type := ∀ r : ℕ → Bool, Decidable (∃ n, r n = true)

namespace NInf

/-- `Statement:` WLPO as data gives decidable equality on `NInf` (compare TypeTopology `Taboos.WLPO`,
    `WLPO-gives-ℕ∞-discrete` after `WLPO-traditional-gives-WLPO`, each taking funext). -/
def decEq_of_wlpoData (d : WLPOData) : DecidableEq NInf := fun x y =>
  @decidable_of_iff _ _ (eq_iff_all_bne_false x y).symm (d fun n => x.1 n != y.1 n)

/-- `Statement:` decidable equality on `NInf` gives WLPO as data (compare TypeTopology `Taboos.WLPO`,
    `ℕ∞-discrete-gives-WLPO`, then `WLPO-gives-WLPO-traditional`, which takes funext). -/
def wlpoData_of_decEq (d : DecidableEq NInf) : WLPOData := fun r =>
  @decidable_of_iff _ _ (det_eq_infty_iff r) (d (det r) infty)

/-- `Statement:` WLPO with unique choice into `Bool` (a hypothesis) gives decidable equality on
    `NInf`. -/
def decEq_of_wlpo_uc (uc : ∀ P : Bool → Prop, (∃! b, P b) → {b : Bool // P b})
    (h : ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false) : DecidableEq NInf := fun x y =>
  let P : Bool → Prop := fun b => (b = true ∧ x = y) ∨ (b = false ∧ x ≠ y)
  have hu : ∃! b, P b := by
    rcases eqOr_of_wlpo h x y with e | ne
    · exact ⟨true, Or.inl ⟨rfl, e⟩, fun b hb => hb.elim And.left (fun h' => absurd e h'.2)⟩
    · exact ⟨false, Or.inr ⟨rfl, ne⟩, fun b hb => hb.elim (fun h' => absurd h'.2 ne) And.left⟩
  match uc P hu with
  | ⟨true, hb⟩ => isTrue (hb.elim And.right (fun h' => absurd h'.1 (by decide)))
  | ⟨false, hb⟩ => isFalse (hb.elim (fun h' => absurd h'.1 (by decide)) And.right)

/-- `Statement:` CONTROL: `NInf` has decidable equality by `Classical.decEq`, with no WLPO hypothesis. -/
noncomputable def decEq_classical : DecidableEq NInf := Classical.decEq NInf

/-- `Statement:` a `Bool` test isolating `∞` gives decidable equality on `NInf`. -/
def decEq_of_isolating_infty (t : NInf → Bool) (ht : ∀ b, t b = true ↔ b = infty) :
    DecidableEq NInf := decEq_of_wlpoData fun r =>
  @decidable_of_iff _ _ ((ht (det r)).trans (det_eq_infty_iff r)) (instDecidableEqBool (t (det r)) true)

/-- `Statement:` and back: decidable equality on `NInf` gives that a `Bool` test isolating `∞`
    exists. -/
theorem isolating_infty_of_decEq (d : DecidableEq NInf) :
    ∃ t : NInf → Bool, ∀ b, t b = true ↔ b = infty :=
  ⟨fun b => @decide _ (d b infty), fun b => @decide_eq_true_iff _ (d b infty)⟩

/-- `Statement:` a map `NInf → Option ℕ` sending exactly `∞` to `none` gives WLPO (Escardó, p. 4,
    the WLPO row, right to left). -/
theorem wlpo_of_tag (g : NInf → Option ℕ) (hg : ∀ x, g x = none ↔ x = infty) :
    ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false :=
  wlpo_of_isolating_infty (fun x => (g x).isNone) fun b => by
    show (g b).isNone = true ↔ b = infty
    cases hb : g b with
    | none => exact ⟨fun _ => (hg b).1 hb, fun _ => rfl⟩
    | some n =>
      refine ⟨fun h => Bool.noConfusion h, fun e => ?_⟩
      have := (hg b).2 e
      rw [hb] at this; cases this

-- The `DecidableEq` binder is kept in the type on purpose: the proof cases on it, and the
-- PurityCheck prints the footprint that binder buys.
set_option linter.unusedDecidableInType false in
/-- `Statement:` if `D` has decidable equality and a map `g : NInf → D` has `g x = g ∞ ↔ x = ∞` at
    every `x`, WLPO holds. `wlpo_of_tag` has the hypotheses of the case `D = Option ℕ`, there with
    `g ∞ = none` (`ZeroParadox/DieCannotBe.lean` § XXVII). -/
theorem wlpo_of_discrete_tag {D : Type*} [DecidableEq D] (g : NInf → D)
    (hg : ∀ x, g x = g infty ↔ x = infty) :
    ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false := fun r => by
  by_cases h : g (det r) = g infty
  · exact Or.inl ((det_eq_infty_iff r).1 ((hg _).1 h))
  · exact Or.inr fun hall => h (by rw [(det_eq_infty_iff r).2 hall])

/-- `Statement:` `toPart x` is defined iff `x n = false` for some `n`, with value the least such `n`. -/
def toPart (x : NInf) : Part ℕ := ⟨∃ n, x.1 n = false, fun h => Nat.find h⟩

/-- `Statement:` `n ∈ toPart x ↔ x = n̲`; both directions. -/
theorem mem_toPart_iff (x : NInf) (n : ℕ) : n ∈ toPart x ↔ x = ofNat n := by
  constructor
  · rintro ⟨h, hv⟩
    have hv' : Nat.find h = n := hv
    have hs : x.1 n = false := hv' ▸ Nat.find_spec h
    obtain ⟨k, hk, e⟩ := eq_ofNat_of_false x n hs
    have hxk : x.1 k = false := by
      rw [e]; exact decide_eq_false (Nat.lt_irrefl k)
    have := Nat.find_min' h hxk
    rw [e, show k = n by omega]
  · rintro rfl
    have hd : ∃ m, (ofNat n).1 m = false := ⟨n, decide_eq_false (Nat.lt_irrefl n)⟩
    refine ⟨hd, ?_⟩
    show Nat.find hd = n
    have h1 : Nat.find hd ≤ n := Nat.find_min' hd (decide_eq_false (Nat.lt_irrefl n))
    have h2 : ¬ Nat.find hd < n := fun hk => by
      have hs := Nat.find_spec hd
      have : (ofNat n).1 (Nat.find hd) = true := decide_eq_true hk
      rw [this] at hs; cases hs
    omega

/-- `Statement:` `toPart` is one-to-one. -/
theorem toPart_injective : Function.Injective toPart := by
  have key : ∀ x y : NInf, toPart x = toPart y → ∀ n, x.1 n = false → x = y := by
    intro x y hxy n hn
    obtain ⟨k, -, hk⟩ := eq_ofNat_of_false x n hn
    have hky : k ∈ toPart y := hxy ▸ (mem_toPart_iff x k).2 hk
    exact hk.trans ((mem_toPart_iff y k).1 hky).symm
  intro x y hxy
  exact ext fun n => by
    cases hx : x.1 n with
    | false => exact (congrArg (fun z : NInf => z.1 n) (key x y hxy n hx)).symm.trans hx |>.symm
    | true =>
      cases hy : y.1 n with
      | false =>
        have e := key y x hxy.symm n hy
        have := congrArg (fun z : NInf => z.1 n) e
        rw [hy, hx] at this; exact this.symm -- [ZP port] Lean 4.35: `congrArg` result arrives beta-reduced
      | true => rfl

/-- `Statement:` `toPart ∘ ofOption = Part.ofOption` on `Option ℕ`. -/
theorem toPart_ofOption (o : Option ℕ) : toPart (ofOption o) = Part.ofOption o := by
  apply Part.ext
  intro n
  rw [mem_toPart_iff, Part.mem_ofOption]
  cases o with
  | none =>
    exact ⟨fun h => absurd h.symm (ofNat_ne_infty n), fun h => by cases h⟩
  | some m =>
    constructor
    · intro h
      have := congrArg (fun z : NInf => z.1 m) h
      have h2 := congrArg (fun z : NInf => z.1 n) h
      simp [ofOption, ofNat] at this h2
      exact congrArg some (by omega)
    · intro h; cases h; rfl

/-- `Statement:` partial elements of `ℕ` defined iff `∃ n, α n = true`, for some `α`. -/
def RosPart : Type := {o : Part ℕ // ∃ α : ℕ → Bool, (o.Dom ↔ ∃ n, α n = true)}

/-- `Statement:` `toPart x` with the witness `α = fun n => !x n` for its definedness. -/
def toRos (x : NInf) : RosPart := ⟨toPart x, ⟨fun n => !x.1 n,
  ⟨fun ⟨n, h⟩ => ⟨n, by simp [h]⟩, fun ⟨n, h⟩ => ⟨n, by simpa using h⟩⟩⟩⟩

/-- `Statement:` if `toRos` is onto, LPO holds; the proof reads the preimage of the element with
    value `0` defined iff `∃ n, α n = true` at bit `0`. -/
theorem lpo_of_toRos_surjective (h : Function.Surjective toRos) :
    ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false := by
  intro α
  obtain ⟨x, hx⟩ := h ⟨⟨∃ n, α n = true, fun _ => 0⟩, ⟨α, Iff.rfl⟩⟩
  have hx' : toPart x = ⟨∃ n, α n = true, fun _ => 0⟩ := congrArg Subtype.val hx
  cases h0 : x.1 0 with
  | false =>
    left
    have hd : (toPart x).Dom := ⟨0, h0⟩
    rw [hx'] at hd; exact hd
  | true =>
    right
    intro n
    cases hn : α n with
    | false => rfl
    | true =>
      have hm : (0 : ℕ) ∈ toPart x := by rw [hx']; exact ⟨⟨n, hn⟩, rfl⟩
      rw [(mem_toPart_iff x 0).1 hm] at h0
      exact absurd h0 (by decide)

/-- `Statement:` if LPO holds, `toRos` is onto. -/
theorem toRos_surjective_of_lpo (h : ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false) :
    Function.Surjective toRos := by
  rintro ⟨o, α, hα⟩
  rcases h α with hex | hall
  · have hd : o.Dom := hα.2 hex
    refine ⟨ofNat (o.get hd), Subtype.ext (Part.ext fun n => ?_)⟩
    show n ∈ toPart (ofOption (some (o.get hd))) ↔ n ∈ o
    rw [toPart_ofOption, Part.mem_ofOption]
    exact ⟨fun e => (Option.some_injective _ e) ▸ Part.get_mem hd,
      fun hn => congrArg some (Part.mem_unique (Part.get_mem hd) hn)⟩
  · refine ⟨infty, Subtype.ext (Part.ext fun n => ?_)⟩
    show n ∈ toPart infty ↔ n ∈ o
    constructor
    · rintro ⟨⟨m, hm⟩, _⟩; cases hm
    · rintro ⟨hd, _⟩
      obtain ⟨m, hm⟩ := hα.1 hd
      rw [hall m] at hm; cases hm

/-- `Statement:` `toRos` is onto iff LPO; both directions. `Reading:` compare Escardó and Knapp,
    CSL 2017, § 2.8, p. 21:6: "the decidability of Rosolini propositions is known as LPO". -/
theorem toRos_surjective_iff :
    Function.Surjective toRos ↔ ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false :=
  ⟨lpo_of_toRos_surjective, toRos_surjective_of_lpo⟩

/-- `Statement:` every proposition `p` has some `α : ℕ → Bool` with `p ↔ ∃ n, α n = true`. -/
def AllRosolini : Prop := ∀ p : Prop, ∃ α : ℕ → Bool, (p ↔ ∃ n, α n = true)

/-- `Statement:` if excluded middle holds, `AllRosolini` holds. -/
theorem allRosolini_of_em (em : ∀ p : Prop, p ∨ ¬ p) : AllRosolini := fun p =>
  (em p).elim (fun hp => ⟨fun _ => true, ⟨fun _ => ⟨0, rfl⟩, fun _ => hp⟩⟩)
    (fun hn => ⟨fun _ => false, ⟨fun hp => absurd hp hn, fun ⟨_, h⟩ => by cases h⟩⟩)

/-- `Statement:` if `AllRosolini` and LPO hold, excluded middle holds. -/
theorem em_of_allRosolini_lpo (hr : AllRosolini)
    (hl : ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false) : ∀ p : Prop, p ∨ ¬ p := fun p => by
  obtain ⟨α, hα⟩ := hr p
  rcases hl α with h | h
  · exact Or.inl (hα.2 h)
  · exact Or.inr fun hp => by obtain ⟨n, hn⟩ := hα.1 hp; rw [h n] at hn; cases hn

/-- `Statement:` the inclusion `RosPart → Part ℕ` is onto iff `AllRosolini`; both directions. -/
theorem rosIncl_surjective_iff :
    Function.Surjective (Subtype.val : RosPart → Part ℕ) ↔ AllRosolini := by
  constructor
  · intro h p
    obtain ⟨⟨o, hro⟩, ho⟩ := h ⟨p, fun _ => 0⟩
    obtain ⟨α, hα⟩ := hro
    refine ⟨α, ?_⟩
    have ho' : o = ⟨p, fun _ => 0⟩ := ho
    subst ho'
    exact hα
  · intro h o
    exact ⟨⟨o, h o.Dom⟩, rfl⟩

/-- `Statement:` a map `g : NInf → Option ℕ` with `g x = some n ↔ x = n̲` gives LPO (Escardó, p. 4,
    the LPO row `ℕ∞ = ℕ ∪ {∞}`, right to left; compare his Corollary 3.7, p. 5). -/
theorem lpo_of_exactTag (g : NInf → Option ℕ) (hg : ∀ x n, g x = some n ↔ x = ofNat n) :
    ∀ r : ℕ → Bool, (∃ n, r n = true) ∨ ∀ n, r n = false := by
  intro r
  cases hx : g (det r) with
  | some k =>
    left
    have e := (hg _ k).1 hx
    have hd : (det r).1 k = false := by rw [e]; exact decide_eq_false (Nat.lt_irrefl k)
    obtain ⟨j, _, hj⟩ := detSeq_false r k hd
    exact ⟨j, hj⟩
  | none =>
    right
    have hinf : det r = infty :=
      eq_infty_of_ne_ofNat _ fun k e => by rw [(hg _ k).2 e] at hx; cases hx
    exact (det_eq_infty_iff r).1 hinf

/-- `Statement:` a map `g : Part ℕ → NInf` with `g o = n̲ ↔ n ∈ o` gives excluded middle. -/
theorem em_of_partToNInf (g : Part ℕ → NInf) (hg : ∀ o n, g o = ofNat n ↔ n ∈ o) :
    ∀ p : Prop, p ∨ ¬ p := by
  intro p
  let o : Part ℕ := ⟨p, fun _ => 0⟩
  cases h : (g o).1 0 with
  | false =>
    left
    obtain ⟨k, _, e⟩ := eq_ofNat_of_false (g o) 0 h
    exact ((hg o k).1 e).1
  | true =>
    right
    intro hp
    have e := (hg o 0).2 ⟨hp, rfl⟩
    rw [e] at h; cases h

/-- `Statement:` `toComp x` is `none` at `n` where `x n = true`, and `some ()` where `x n = false`. -/
def toComp (x : NInf) : Computation Unit :=
  ⟨fun n => bif x.1 n then none else some (), fun n a h => by
    cases hx : x.1 n with
    | true => simp [hx] at h
    | false =>
      have := false_ge x hx (n + 1) (Nat.le_succ n)
      show (bif x.1 (n + 1) then none else some ()) = some a
      rw [this]; cases a; rfl⟩

/-- `Statement:` `ofComp c` is `true` at `n` where `c` is `none` at `n`. -/
def ofComp (c : Computation Unit) : NInf :=
  ⟨fun n => (c.1 n).isNone, fun i h => by
    change (c.1 (i + 1)).isNone = true at h
    change (c.1 i).isNone = true
    cases hc : c.1 i with
    | none => rfl
    | some a =>
      have := c.2 hc
      rw [this] at h; cases h⟩

/-- `Statement:` `NInf ≃ Computation Unit` (Mathlib's delay type at `Unit`), by `toComp` and `ofComp`.
    `Reading:` compare C. Knapp, "Partial Functions and Recursion in Univalent Type Theory," 2020
    (arXiv:2011.00272), § 4.1, Lemma 4.4 (p. 76) and Theorem 4.7 (p. 78) at `X = 1`, where his `ℕ∞`
    is the sequences with at most one `1`. -/
def ninfEquivComp : NInf ≃ Computation Unit where
  toFun := toComp
  invFun := ofComp
  left_inv x := ext fun n => by
    show ((bif x.1 n then none else some ()) : Option Unit).isNone = x.1 n
    cases x.1 n <;> rfl
  right_inv c := Subtype.ext (funext fun n => by
    show (bif (c.1 n).isNone then none else some ()) = c.1 n
    cases c.1 n with
    | none => rfl
    | some a => cases a; rfl)

/-- `Statement:` `toComp ∞` is Mathlib's `Computation.empty Unit`, by `rfl`. -/
theorem toComp_infty : toComp infty = Computation.empty Unit := rfl

/-- `Statement:` `toComp (succ x)` is Mathlib's `Computation.think (toComp x)`, for every `x`. -/
theorem toComp_succ (x : NInf) : toComp (succ x) = Computation.think (toComp x) := by
  apply Subtype.ext; funext n; cases n <;> rfl

/-- `Statement:` `ofNat` is one-to-one. -/
theorem ofNat_injective : Function.Injective ofNat := by
  have key : ∀ a b, a < b → ofNat a ≠ ofNat b := fun a b hab h => by
    have e : (ofNat a).1 a = (ofNat b).1 a := congrArg (fun x : NInf => x.1 a) h
    rw [show (ofNat a).1 a = false from decide_eq_false (Nat.lt_irrefl a),
      show (ofNat b).1 a = true from decide_eq_true hab] at e
    cases e
  intro a b h
  rcases Nat.lt_trichotomy a b with hab | e | hab
  · exact absurd h (key a b hab)
  · exact e
  · exact absurd h.symm (key b a hab)

/-- `Statement:` `ofOption` is one-to-one. -/
theorem ofOption_injective : Function.Injective ofOption := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some m => exact absurd h.symm (ofNat_ne_infty m)
  | some n =>
    cases b with
    | none => exact absurd h (ofNat_ne_infty n)
    | some m => exact congrArg some (ofNat_injective h)

/-- `Statement:` if two maps `NInf → NInf` agree at `∞` and at every `n̲`, they agree at every point.
    `Reading:` the two-map form of Escardó's Lemma 3.4, by the same argument, with Lemma 3.3
    (pp. 4–5); it is the `Y = ℕ∞` instance of `ℕ∞-density` in TypeTopology's module
    `TypeTopology.GenericConvergentSequence`. -/
theorem density (f g : NInf → NInf) (hinf : f infty = g infty)
    (hn : ∀ n, f (ofNat n) = g (ofNat n)) : ∀ x, f x = g x := fun x =>
  separated fun hne => hne (by
    have : x = infty := eq_infty_of_ne_ofNat x fun n e => hne (e ▸ hn n)
    rw [this]; exact hinf)

/-- `Statement:` every point of `NInf` is not not in the range of `ofOption`. `Reading:` Escardó's
    fullness of `ℕ ∪ {∞}` (Lemma 3.3, p. 4; TypeTopology `ι𝟙-dense`, `not-finite-is-∞`). -/
theorem not_not_mem_range_ofOption (x : NInf) : ¬¬ x ∈ Set.range ofOption := fun hx =>
  hx ⟨none, (eq_infty_of_ne_ofNat x fun n e => hx ⟨some n, e.symm⟩).symm⟩

/-- `Statement:` if `r` is a left inverse of `ofOption` (a retraction of it), then `r` is a right
    inverse of `ofOption` (a section of it), by `density`. -/
theorem rightInverse_of_leftInverse (r : NInf → Option ℕ)
    (h : Function.LeftInverse r ofOption) : Function.RightInverse r ofOption :=
  density (fun x => ofOption (r x)) id (congrArg ofOption (h none))
    (fun n => congrArg ofOption (h (some n)))

/-- `Statement:` `r` is a left inverse of `ofOption` iff it is a right inverse; both directions. -/
theorem leftInverse_iff_rightInverse (r : NInf → Option ℕ) :
    Function.LeftInverse r ofOption ↔ Function.RightInverse r ofOption :=
  ⟨rightInverse_of_leftInverse r, fun h o => ofOption_injective (h (ofOption o))⟩

/-- `Statement:` if `ofOption` has a right inverse, LPO holds (compare TypeTopology `Taboos.LPO`,
    `ι𝟙-has-section-gives-LPO`). -/
theorem lpo_of_rightInverse (r : NInf → Option ℕ) (h : Function.RightInverse r ofOption) :
    ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false :=
  lpo_of_exactTag r fun x n =>
    ⟨fun e => by rw [← h x, e]; rfl, fun e => ofOption_injective (by rw [h x, e]; rfl)⟩

/-- `Statement:` if `ofOption` has a left inverse, LPO holds: `rightInverse_of_leftInverse`, then
    `lpo_of_rightInverse`. -/
theorem lpo_of_leftInverse (r : NInf → Option ℕ) (h : Function.LeftInverse r ofOption) :
    ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false :=
  lpo_of_rightInverse r (rightInverse_of_leftInverse r h)

/-- `Statement:` `ofOption` is onto iff LPO; both directions (Escardó, p. 4, the LPO row). -/
theorem surjective_ofOption_iff :
    Function.Surjective ofOption ↔ ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false := by
  constructor
  · intro h α
    obtain ⟨o, ho⟩ := h (det α)
    cases o with
    | none => exact Or.inr ((det_eq_infty_iff α).1 ho.symm)
    | some n =>
      have hd : (det α).1 n = false := by
        rw [← ho]; exact decide_eq_false (Nat.lt_irrefl n)
      obtain ⟨j, -, hj⟩ := detSeq_false α n hd
      exact Or.inl ⟨j, hj⟩
  · intro h x
    rcases h fun n => !x.1 n with ⟨n, hn⟩ | hall
    · have hn' : x.1 n = false := by
        cases e : x.1 n with
        | false => rfl
        | true => rw [e] at hn; cases hn
      obtain ⟨k, -, e⟩ := eq_ofNat_of_false x n hn'
      exact ⟨some k, e.symm⟩
    · refine ⟨none, (ext fun n => ?_).symm⟩
      have hn := hall n
      cases e : x.1 n with
      | true => rfl
      | false => rw [e] at hn; cases hn

/-- `Statement:` from LPO as data, `x ↦ some n` if `x n = false` for some `n`, with `n` the least
    such index (`toPart`), and `x ↦ none` otherwise. -/
def ofLPOData (d : LPOData) (x : NInf) : Option ℕ :=
  @dite _ (∃ n, x.1 n = false)
    (@decidable_of_iff _ _ ⟨fun ⟨n, hn⟩ => ⟨n, by simpa using hn⟩,
      fun ⟨n, hn⟩ => ⟨n, by simp [hn]⟩⟩ (d fun n => !x.1 n))
    (fun h => some ((toPart x).get h)) (fun _ => none)

/-- `Statement:` `ofLPOData d` is a right inverse of `ofOption`. -/
theorem rightInverse_ofLPOData (d : LPOData) :
    Function.RightInverse (ofLPOData d) ofOption := fun x => by
  unfold ofLPOData
  split
  · next h => exact ((mem_toPart_iff x _).1 (Part.get_mem h)).symm
  · next h =>
    exact (eq_infty_of_ne_ofNat x fun k e => h ⟨k, by
      rw [e]; exact decide_eq_false (Nat.lt_irrefl k)⟩).symm

/-- `Statement:` LPO as data gives `NInf ≃ Option ℕ`, with inverse `ofOption` (compare TypeTopology
    `Taboos.LPO`, `LPO-gives-ι𝟙-is-equiv`). -/
def equivOptionOfLPOData (d : LPOData) : NInf ≃ Option ℕ where
  toFun := ofLPOData d
  invFun := ofOption
  left_inv := rightInverse_ofLPOData d
  right_inv := (leftInverse_iff_rightInverse _).2 (rightInverse_ofLPOData d)

/-- `Statement:` CONTROL: `NInf ≃ Option ℕ` from `Classical.dec`, with no LPO hypothesis. -/
noncomputable def equivOptionClassical : NInf ≃ Option ℕ :=
  equivOptionOfLPOData fun _ => Classical.dec _

/-- `Statement:` the carrier `Option ℕ ⊕ NInf`. `Reading:` the tagged reading beside the limit reading. -/
abbrev TaggedOrLimit : Type := Option ℕ ⊕ NInf

/-- `Statement:` UP on `TaggedOrLimit`: `inl o ↦ inr (ofOption o)`, `inr x ↦ inr x`. -/
def toLimit : TaggedOrLimit → TaggedOrLimit
  | .inl o => .inr (ofOption o)
  | .inr x => .inr x

/-- `Statement:` `toLimit` is idempotent. -/
theorem toLimit_idem (p : TaggedOrLimit) : toLimit (toLimit p) = toLimit p := by
  cases p <;> rfl

/-- `Statement:` OVER from `r : NInf → Option ℕ`: `inr x` steps to `inl o` iff `r x = o`, and no
    other step holds. -/
def returnStep (r : NInf → Option ℕ) : TaggedOrLimit → TaggedOrLimit → Prop
  | .inr x, .inl o => r x = o
  | _, _ => False

/-- `Statement:` the motion with UP `toLimit` and OVER `returnStep r`. -/
def returnMotion (r : NInf → Option ℕ) : Motion TaggedOrLimit :=
  Motion.ofTotal toLimit toLimit_idem (returnStep r)

end NInf

namespace Motion

/-- `Statement:` `returnMotion r` loops at `inr x` iff `ofOption (r x) = x`; both directions. -/
theorem loopAt_returnMotion_iff (r : NInf → Option ℕ) (x : NInf) :
    (NInf.returnMotion r).LoopAt (.inr x) ↔ NInf.ofOption (r x) = x := by
  constructor
  · rintro ⟨-, b, hs, -, hu⟩
    cases b with
    | inr _ => exact (show False from hs).elim
    | inl o =>
      have hs' : r x = o := hs
      have hu' : (Sum.inr x : NInf.TaggedOrLimit) = .inr (NInf.ofOption o) :=
        Part.mem_some_iff.1 hu
      rw [hs']; exact (Sum.inr_injective hu').symm
  · intro h
    exact ⟨Part.mem_some _, .inl (r x), rfl, Sum.inl_ne_inr,
      Part.mem_some_iff.2 (congrArg Sum.inr h.symm)⟩

/-- `Statement:` `returnMotion r` loops at every `inr x` iff `r` is a right inverse of `ofOption`;
    both directions. -/
theorem loopAt_all_iff_rightInverse (r : NInf → Option ℕ) :
    (∀ x, (NInf.returnMotion r).LoopAt (.inr x)) ↔ Function.RightInverse r NInf.ofOption :=
  forall_congr' (loopAt_returnMotion_iff r)

/-- `Statement:` `returnMotion r` loops at every `inr (ofOption o)` iff `r` is a left inverse of
    `ofOption`; both directions. -/
theorem loopAt_image_iff_leftInverse (r : NInf → Option ℕ) :
    (∀ o, (NInf.returnMotion r).LoopAt (.inr (NInf.ofOption o))) ↔
      Function.LeftInverse r NInf.ofOption :=
  forall_congr' fun _ => (loopAt_returnMotion_iff r _).trans NInf.ofOption_injective.eq_iff

/-- `Statement:` `returnMotion r` loops at every `inr (ofOption o)` iff at every `inr x`; both
    directions, left to right by `NInf.rightInverse_of_leftInverse`. -/
theorem loopAt_image_iff_loopAt_all (r : NInf → Option ℕ) :
    (∀ o, (NInf.returnMotion r).LoopAt (.inr (NInf.ofOption o))) ↔
      ∀ x, (NInf.returnMotion r).LoopAt (.inr x) :=
  (loopAt_image_iff_leftInverse r).trans
    ((NInf.leftInverse_iff_rightInverse r).trans (loopAt_all_iff_rightInverse r).symm)

/-- `Statement:` if `returnMotion r` loops at every `inr (ofOption o)`, LPO holds. -/
theorem lpo_of_loopAt_image (r : NInf → Option ℕ)
    (h : ∀ o, (NInf.returnMotion r).LoopAt (.inr (NInf.ofOption o))) :
    ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false :=
  NInf.lpo_of_leftInverse r ((loopAt_image_iff_leftInverse r).1 h)

end Motion

/-! Searchability of the carrier against the `Bool`-valued OVER leg. `Omniscient` and `Searchable`
are Escardó's (preprint of JSL 78(3) (2013), p. 1 and Definition 2.1, p. 3) in the polarity of LPO
(`ZeroParadox/Category/LawvereTaboo.lean`): a `true` point, or `false` everywhere. `NInf.omniscient`
and `NInf.eps_spec` (with `NInf.covered_limit_searchable`) state the same for `NInf` in the other
polarity, `p` replaced by `!p`. The instances on `ℕ` and `Option ℕ`
(`Motion.lpo_of_trichotomy_nat_boolStep`, `Motion.lpo_of_trichotomy_option_boolStep`) are cases of the
theorems below, not proved through them; on `NInf`, `Motion.overTrichotomy_ninf_boolStep` proves the
trichotomy outright, an instance of the hypothesis the theorems below take as input. -/

/-- `Statement:` every `p : X → Bool` is `true` somewhere or `false` everywhere. -/
def Omniscient (X : Type u) : Prop := ∀ p : X → Bool, (∃ x, p x = true) ∨ ∀ x, p x = false

/-- `Statement:` a selection function `ε`: `p (ε p) = true` or `p` is `false` everywhere. -/
def Searchable (X : Type u) : Prop :=
  ∃ ε : (X → Bool) → X, ∀ p : X → Bool, p (ε p) = true ∨ ∀ x, p x = false

/-- `Statement:` for each `p : X → Bool`, some `x` has `p x = true` or `p` is `false` everywhere. -/
def PointwiseSearchable (X : Type u) : Prop :=
  ∀ p : X → Bool, ∃ x, p x = true ∨ ∀ y, p y = false

/-- `Statement:` every `p : X → Bool` is `true` at some point other than `y`, or `true` at `y` only. -/
def OmniscientAway (X : Type u) (y : X) : Prop :=
  ∀ p : X → Bool, (∃ b, p b = true ∧ b ≠ y) ∨ ∀ b, p b = true → b = y

/-- `Statement:` every `Bool`-valued step on `X`, with identity UP, meets the trichotomy at every
    point. -/
def BoolStepTrichotomy (X : Type u) : Prop :=
  ∀ (r : X → X → Bool) (y : X),
    (Motion.ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y

/-- `Statement:` every `Bool`-valued step on `X`, with identity UP, has a total selector. -/
def BoolStepSelected (X : Type u) : Prop :=
  ∀ r : X → X → Bool, (Motion.ofTotal id (fun _ => rfl) (fun a b => r a b = true)).SelectedTotal

/-- `Statement:` `BoolStepTrichotomy X` iff `OmniscientAway X y` at every `y`; both directions. -/
theorem boolStepTrichotomy_iff_omniscientAway {X : Type u} :
    BoolStepTrichotomy X ↔ ∀ y, OmniscientAway X y := by
  constructor
  · intro H y p
    rcases H (fun _ b => p b) y with h | ⟨_, hu⟩ | ⟨b, hb, hne⟩
    · exact Or.inr fun b hb => absurd hb (h b)
    · exact Or.inr fun b hb => hu b hb
    · exact Or.inl ⟨b, hb, hne⟩
  · intro H r y
    rcases H y (r y) with ⟨b, hb, hne⟩ | h
    · exact Or.inr (Or.inr ⟨b, hb, hne⟩)
    · cases hyy : r y y with
      | false =>
        refine Or.inl fun b hb => ?_
        have hb' : r y b = true := hb
        have e := h b hb'
        subst e
        rw [hyy] at hb'
        cases hb'
      | true => exact Or.inr (Or.inl ⟨hyy, fun b hb => h b hb⟩)

/-- `Statement:` `OmniscientAway X y` at one `y` gives `Omniscient X`. -/
theorem omniscient_of_omniscientAway {X : Type u} {y : X} (h : OmniscientAway X y) :
    Omniscient X := by
  intro p
  rcases h p with ⟨b, hb, _⟩ | h
  · exact Or.inl ⟨b, hb⟩
  · cases hy : p y with
    | true => exact Or.inl ⟨y, hy⟩
    | false =>
      refine Or.inr fun b => ?_
      cases hb : p b with
      | false => rfl
      | true =>
        have e := h b hb
        subst e
        rw [hy] at hb
        exact hb.symm

/-- `Statement:` on an inhabited `X`, `BoolStepTrichotomy X` gives `Omniscient X`. -/
theorem omniscient_of_boolStepTrichotomy {X : Type u} (hn : Nonempty X)
    (h : BoolStepTrichotomy X) : Omniscient X :=
  let ⟨y⟩ := hn
  omniscient_of_omniscientAway (boolStepTrichotomy_iff_omniscientAway.1 h y)

-- The `DecidableEq` binder is kept in the type on purpose: `em_of_omniscient_imp_boolStepTrichotomy`
-- below prices dropping it.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, `Omniscient X` gives `BoolStepTrichotomy X`. -/
theorem boolStepTrichotomy_of_omniscient {X : Type u} [DecidableEq X] (h : Omniscient X) :
    BoolStepTrichotomy X := by
  refine boolStepTrichotomy_iff_omniscientAway.2 fun y p => ?_
  rcases h (fun b => p b && !decide (b = y)) with ⟨b, hb⟩ | hall
  · have h1 : p b = true ∧ decide (b = y) = false := by
      revert hb; cases p b <;> cases decide (b = y) <;> decide
    exact Or.inl ⟨b, h1.1, of_decide_eq_false h1.2⟩
  · refine Or.inr fun b hb => ?_
    have h3 : (p b && !decide (b = y)) = false := hall b
    rw [hb] at h3
    have h2 : decide (b = y) = true := by revert h3; cases decide (b = y) <;> decide
    exact of_decide_eq_true h2

/-- `Statement:` a carrier whose points are all equal has `BoolStepTrichotomy`. -/
theorem boolStepTrichotomy_of_subsingleton {X : Type u} (hs : ∀ a b : X, a = b) :
    BoolStepTrichotomy X := by
  intro r y
  cases hyy : r y y with
  | false =>
    refine Or.inl fun b hb => ?_
    have hb' : r y b = true := hb
    rw [hs b y, hyy] at hb'
    cases hb'
  | true => exact Or.inr (Or.inl ⟨hyy, fun b _ => hs b y⟩)

/-- `Statement:` if `BoolStepTrichotomy X → Omniscient X` on every `X : Type`, the `Nonempty`
    premise dropped, excluded middle holds; one way, on `{_u : Unit // P}`. -/
theorem em_of_boolStepTrichotomy_imp_omniscient
    (H : ∀ X : Type, BoolStepTrichotomy X → Omniscient X) : ∀ P : Prop, P ∨ ¬ P := by
  intro P
  rcases H {_u : Unit // P} (boolStepTrichotomy_of_subsingleton fun _ _ => Subtype.ext rfl)
    (fun _ => true) with ⟨⟨_, hp⟩, _⟩ | h
  · exact Or.inl hp
  · exact Or.inr fun hp => absurd (h ⟨(), hp⟩) (by decide)

/-- `Statement:` if `Omniscient X → BoolStepTrichotomy X` on every inhabited `X : Type`, the
    `DecidableEq` premise dropped, excluded middle holds; one way, on `Bool` with `true` and `false`
    identified exactly when `P`. `Reading:` the quotient is Diaconescu's (Diaconescu 1975, Proc. AMS
    51(1), p. 177, diagram (1): the coequalizer of the composites `i₁ ∘ m, i₂ ∘ m : A' ⇉ A + A` for a
    mono `m : A' ↪ A`; here `A = 1` and `A'` is the subobject `P` of `1`, so `A + A` is `Bool`); the
    corpus's own § II version,
    `em_of_choiceFragment` (`ZeroParadox/Category/ExcludedMiddleBridge.lean`), is the two-predicate
    form and builds no quotient. -/
theorem em_of_omniscient_imp_boolStepTrichotomy
    (H : ∀ X : Type, Nonempty X → Omniscient X → BoolStepTrichotomy X) :
    ∀ P : Prop, P ∨ ¬ P := by
  intro P
  let s : Setoid Bool :=
    { r := fun a b => a = b ∨ P
      iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
        fun h1 h2 => h1.elim (fun e => h2.elim (fun e' => Or.inl (e.trans e')) Or.inr) Or.inr⟩ }
  have hom : Omniscient (Quotient s) := by
    intro p
    cases h1 : p (Quotient.mk s true) with
    | true => exact Or.inl ⟨_, h1⟩
    | false =>
      cases h2 : p (Quotient.mk s false) with
      | true => exact Or.inl ⟨_, h2⟩
      | false =>
        refine Or.inr fun x => Quotient.ind (motive := fun x => p x = false) (fun b => ?_) x
        cases b
        · exact h2
        · exact h1
  have T := H (Quotient s) ⟨Quotient.mk s true⟩ hom
  rcases T (fun _ _ => true) (Quotient.mk s true) with h | ⟨_, h⟩ | ⟨b, _, hne⟩
  · exact (h (Quotient.mk s true) rfl).elim
  · have e := h (Quotient.mk s false) rfl
    have hr : false = true ∨ P := Quotient.exact e
    rcases hr with hr | hp
    · cases hr
    · exact Or.inl hp
  · refine Or.inr fun hp => hne ?_
    exact Quotient.ind (motive := fun b => b = Quotient.mk s true)
      (fun _ => Quotient.sound (Or.inr hp)) b

/-- `Statement:` `Searchable X` gives `BoolStepSelected X`, the selector `a ↦ ε (r a)`: Escardó's
    Proposition 2.4 (JSL 78(3) (2013), preprint p. 3), `f(x) = ε(y ↦ a(x, y))`, its case `Y = X`. -/
theorem boolStepSelected_of_searchable {X : Type u} (h : Searchable X) : BoolStepSelected X := by
  obtain ⟨ε, hε⟩ := h
  intro r
  refine ⟨fun a => ε (r a), fun a ⟨b, hb⟩ => ?_⟩
  rcases hε (r a) with h | h
  · exact h
  · have hb' : r a b = true := hb
    rw [h b] at hb'
    cases hb'

/-- `Statement:` on an inhabited `X`, `BoolStepSelected X` gives `PointwiseSearchable X`. -/
theorem pointwiseSearchable_of_boolStepSelected {X : Type u} (hn : Nonempty X)
    (h : BoolStepSelected X) : PointwiseSearchable X := by
  obtain ⟨x0⟩ := hn
  intro p
  obtain ⟨f, hf⟩ := h (fun _ b => p b)
  refine ⟨f x0, ?_⟩
  cases hp : p (f x0) with
  | true => exact Or.inl rfl
  | false =>
    refine Or.inr fun b => ?_
    cases hb : p b with
    | false => rfl
    | true =>
      have h' : p (f x0) = true := hf x0 ⟨b, hb⟩
      rw [hp] at h'
      exact h'.symm

/-- `Statement:` on an inhabited `X`, `PointwiseSearchable X ↔ Omniscient X`; both directions. With
    `boolStepSelected_of_searchable` and `pointwiseSearchable_of_boolStepSelected` it recovers Escardó's
    Lemma 2.2 (searchable implies omniscient; JSL 78(3) (2013), preprint p. 3). -/
theorem pointwiseSearchable_iff_omniscient {X : Type u} (hn : Nonempty X) :
    PointwiseSearchable X ↔ Omniscient X := by
  refine ⟨fun h p => ?_, fun h p => ?_⟩
  · obtain ⟨x, hx | hx⟩ := h p
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr hx
  · rcases h p with ⟨x, hx⟩ | h
    · exact ⟨x, Or.inl hx⟩
    · obtain ⟨x0⟩ := hn
      exact ⟨x0, Or.inr h⟩

/-- `Statement:` `Empty` has `BoolStepSelected` and is not `Searchable`. -/
theorem boolStepSelected_empty_not_searchable :
    BoolStepSelected Empty ∧ ¬ Searchable Empty :=
  ⟨fun _ => ⟨id, fun a => a.elim⟩, fun ⟨ε, _⟩ => (ε fun _ => true).elim⟩

/-- `Statement:` `Omniscient (Option X) ↔ Omniscient X`; both directions. -/
theorem omniscient_option_iff {X : Type u} : Omniscient (Option X) ↔ Omniscient X := by
  constructor
  · intro h p
    rcases h (fun o => o.elim false p) with ⟨x, hx⟩ | hall
    · cases x with
      | none => cases hx
      | some x => exact Or.inl ⟨x, hx⟩
    · exact Or.inr fun x => hall (some x)
  · intro h p
    cases hn : p none with
    | true => exact Or.inl ⟨none, hn⟩
    | false =>
      rcases h (fun x => p (some x)) with ⟨x, hx⟩ | hall
      · exact Or.inl ⟨some x, hx⟩
      · exact Or.inr fun o => by
          cases o with
          | none => exact hn
          | some x => exact hall x

/-! ### § XXIV. A limit pinned from two directions: `PinnedLimit`
`Reading:` Tim's role (2026-11-03), "squishy" in his word: a value pinned from below as the least
upper bound of the stages of a climbing run (`Monotone s`) it is not a stage of, and from the step
map as its least fixed point. The run `s (n + 1) = g (s n)` is `(Motion.ofFun g).IsRun s`, stated beside the role at each
occupant. The ε₀ occupant is `epsilon0_pinnedLimit` (`ZeroParadox/Ordinal/Epsilon0MinMax.lean` § III). -/

section PinnedLimit

variable {α : Type*} [Preorder α]

/-- `Statement:` `c` is the least upper bound of the stages `Set.range s`, is not a stage, and is the
    least fixed point of `g`, and the run climbs (`Monotone s`). `Reading:` the standard name, for a
    monotone `g` and the run from the least element of a partial order, is closure ordinal ω
    (`pinnedLimit_iff_closure_omega`). -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's Kleene theorems for an ω-continuous map
-- (`fixedPoints.lfp_eq_sSup_iterate` on a complete lattice,
-- `OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint` on an ω-complete partial
-- order) and `Ordinal.nfp` state the sup and leastness halves; this is the
-- four-clause predicate on a preorder, with the not-a-stage and climbing clauses.
def PinnedLimit (g : α → α) (s : ℕ → α) (c : α) : Prop :=
  IsLUB (Set.range s) c ∧ c ∉ Set.range s ∧ IsLeast {x | g x = x} c ∧ Monotone s

/-- `Statement:` `PinnedLimit g s c`, and every fixed point of `g` is `c`. -/
def PinnedLimitUnique (g : α → α) (s : ℕ → α) (c : α) : Prop :=
  PinnedLimit g s c ∧ ∀ x, g x = x → x = c

/-- `Statement:` `PinnedLimit` with clause (c) relative to the first stage: `c` is the least fixed
    point of `g` at or above `s 0`. -/
-- [ZP-CUSTOM] extends: PinnedLimit (ZeroParadox/Die.lean) | reason: the least fixed point above a
-- seed, which `PinnedLimit` (least over the whole carrier) cannot see at a seed above the least one;
-- Mathlib's `OrderHom.nextFixed` is that fixed point on a complete lattice, for a seed `x ≤ f x`.
def PinnedLimitAbove (g : α → α) (s : ℕ → α) (c : α) : Prop :=
  IsLUB (Set.range s) c ∧ c ∉ Set.range s ∧ IsLeast {x | g x = x ∧ s 0 ≤ x} c ∧ Monotone s

/-- `Statement:` `PinnedLimit g s c → PinnedLimitAbove g s c`, for every run. -/
theorem PinnedLimit.toAbove {g : α → α} {s : ℕ → α} {c : α} (h : PinnedLimit g s c) :
    PinnedLimitAbove g s c :=
  ⟨h.1, h.2.1, ⟨⟨h.2.2.1.1, h.1.1 ⟨0, rfl⟩⟩, fun _ hx => h.2.2.1.2 hx.1⟩, h.2.2.2⟩

/-- `Statement:` when `s 0` is ⊥ of `α`, `PinnedLimitAbove g s c ↔ PinnedLimit g s c`; both
    directions. -/
theorem pinnedLimitAbove_iff_of_bot [OrderBot α] {g : α → α} {s : ℕ → α} {c : α} (hs : s 0 = ⊥) :
    PinnedLimitAbove g s c ↔ PinnedLimit g s c :=
  ⟨fun h => ⟨h.1, h.2.1, ⟨h.2.2.1.1.1, fun _ hx => h.2.2.1.2 ⟨hx, hs ▸ bot_le⟩⟩, h.2.2.2⟩,
    PinnedLimit.toAbove⟩

end PinnedLimit

/-- `Statement:` on a partial order `α` with a least element, for a monotone `g`, `PinnedLimit` at the
    run `g^[n] ⊥` from ⊥ of `α` holds iff `c` is the least upper bound of the stages, `g c = c`, and no stage is
    fixed; both directions. `Reading:` the right side is closure ordinal ω, "we reached the (least)
    fixed point for the first time at stage ω. We say that ω is the closure ordinal of these
    operators" (A. Das and L. Melgaard, *Cyclic proofs for arithmetical inductive definitions*, FSCD
    2023, doi:10.4230/LIPIcs.FSCD.2023.23, 23:4, Example 2.9, there on `𝒫(ℕ)`). -/
theorem pinnedLimit_iff_closure_omega {α : Type*} [PartialOrder α] [OrderBot α] (g : α → α)
    (hg : Monotone g) (c : α) :
    PinnedLimit g (fun n => g^[n] ⊥) c ↔
      (IsLUB (Set.range fun n => g^[n] ⊥) c ∧ g c = c ∧ ∀ n, g (g^[n] ⊥) ≠ g^[n] ⊥) := by
  have chain : Monotone (fun n => g^[n] ⊥) := hg.monotone_iterate_of_le_map bot_le
  have below : ∀ x, g x = x → ∀ n, g^[n] ⊥ ≤ x := fun x hx n => by
    induction n with
    | zero => exact bot_le
    | succ k ih => rw [Function.iterate_succ_apply', ← hx]; exact hg ih
  constructor
  · rintro ⟨hlub, hnot, ⟨hfix, _⟩, _⟩
    refine ⟨hlub, hfix, fun k hk => hnot ⟨k, ?_⟩⟩
    have const : ∀ m, g^[k + m] ⊥ = g^[k] ⊥ := fun m => by
      induction m with
      | zero => rfl
      | succ j ih => rw [← add_assoc, Function.iterate_succ_apply', ih, hk]
    have ub : ∀ n, g^[n] ⊥ ≤ g^[k] ⊥ := fun n => by
      rcases le_total n k with h | h
      · exact chain h
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h; rw [const m]
    exact le_antisymm (hlub.1 ⟨k, rfl⟩) (hlub.2 (by rintro _ ⟨n, rfl⟩; exact ub n))
  · rintro ⟨hlub, hfix, hnf⟩
    refine ⟨hlub, fun ⟨k, hk⟩ => hnf k (by simp only at hk; rw [hk]; exact hfix),
      ⟨hfix, fun x hx => ?_⟩, chain⟩
    exact hlub.2 (by rintro _ ⟨n, rfl⟩; exact below x hx n)

/-- `Statement:` on a finite partial order, `PinnedLimitAbove g s c` fails for every `g`, `s` and `c`:
    a climbing run there is eventually constant (the ascending chain condition, Mathlib
    `wellFoundedGT_iff_monotone_chain_condition`), so the least upper bound of its stages is a stage. -/
theorem not_pinnedLimitAbove_of_finite {α : Type*} [PartialOrder α] [Finite α] (g : α → α)
    (s : ℕ → α) (c : α) : ¬ PinnedLimitAbove g s c := by
  rintro ⟨hlub, hnot, _, hs⟩
  obtain ⟨N, hN⟩ := wellFoundedGT_iff_monotone_chain_condition.1 inferInstance ⟨s, hs⟩
  refine hnot ⟨N, le_antisymm (hlub.1 ⟨N, rfl⟩) (hlub.2 ?_)⟩
  rintro _ ⟨k, rfl⟩
  rcases le_total k N with h | h
  · exact hs h
  · exact (hN k h).ge

/-- `Statement:` on a finite partial order, `PinnedLimit g s c` fails for every `g`, `s` and `c`. -/
theorem not_pinnedLimit_of_finite {α : Type*} [PartialOrder α] [Finite α] (g : α → α)
    (s : ℕ → α) (c : α) : ¬ PinnedLimit g s c :=
  fun h => not_pinnedLimitAbove_of_finite g s c h.toAbove

/-- `Statement:` if nothing other than `c` is at or below `c`, then `c` occupies no
    `PinnedLimitAbove g s`, for every `g` and `s`. -/
theorem not_pinnedLimitAbove_of_minimal {α : Type*} [Preorder α] {g : α → α} {s : ℕ → α} {c : α}
    (hmin : ∀ z, z ≤ c → z = c) : ¬ PinnedLimitAbove g s c :=
  fun h => h.2.1 ⟨0, hmin _ (h.1.1 ⟨0, rfl⟩)⟩

/-- `Statement:` if `g` fixes a least point `b` that nothing else is at or below, no point occupies
    `PinnedLimit g s`, for every run `s`. One direction. -/
theorem not_pinnedLimit_of_fixed_floor {α : Type*} [Preorder α] {g : α → α} {b : α}
    (hbot : IsBot b) (hmin : ∀ z, z ≤ b → z = b) (hfix : g b = b) (s : ℕ → α) (c : α) :
    ¬ PinnedLimit g s c := by
  intro h
  have hc : c = b := hmin c (h.2.2.1.2 hfix)
  subst hc
  exact not_pinnedLimitAbove_of_minimal hmin h.toAbove

/-- `Statement:` an equivalence `e : α ≃ β` with `e (g x) = h (e x)` for every `x` sends
    `PinnedLimitUnique g s c` to `PinnedLimitUnique h (e ∘ s) (e c)` in the preorder on `β` lifted
    along `e.symm`. -/
theorem pinnedLimitUnique_transport {α β : Type*} [Preorder α] (e : α ≃ β) {g : α → α}
    {h : β → β} (hc : ∀ x, e (g x) = h (e x)) {s : ℕ → α} {c : α} (hp : PinnedLimitUnique g s c) :
    @PinnedLimitUnique β (Preorder.lift e.symm) h (e ∘ s) (e c) := by
  letI : Preorder β := Preorder.lift e.symm
  have fixiff : ∀ y, h y = y ↔ g (e.symm y) = e.symm y := fun y => by
    constructor
    · intro hy; apply e.injective; rw [hc, e.apply_symm_apply, hy]
    · intro hy; have := congrArg e hy; rw [hc, e.apply_symm_apply] at this; exact this
  obtain ⟨⟨⟨hub, hlst⟩, hnot, ⟨hfix, hleast⟩, hmono⟩, huniq⟩ := hp
  refine ⟨⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    show e.symm (e (s n)) ≤ e.symm (e c)
    rw [e.symm_apply_apply, e.symm_apply_apply]; exact hub ⟨n, rfl⟩
  · intro b hb
    have hc' : c ≤ e.symm b := hlst (by
      rintro _ ⟨n, rfl⟩
      have := hb ⟨n, rfl⟩
      change e.symm (e (s n)) ≤ e.symm b at this
      rwa [e.symm_apply_apply] at this)
    show e.symm (e c) ≤ e.symm b
    rwa [e.symm_apply_apply]
  · rintro ⟨n, hn⟩
    exact hnot ⟨n, e.injective hn⟩
  · show h (e c) = e c
    rw [← hc, show g c = c from hfix]
  · intro y hy
    show e.symm (e c) ≤ e.symm y
    rw [e.symm_apply_apply]
    exact hleast ((fixiff y).1 hy)
  · intro m n hmn
    show e.symm (e (s m)) ≤ e.symm (e (s n))
    rw [e.symm_apply_apply, e.symm_apply_apply]; exact hmono hmn
  · intro y hy
    rw [← huniq _ ((fixiff y).1 hy), e.apply_symm_apply]

-- `Statement:` CONTROL: antisymmetry is a premise of the exclusion. On `Bool` preordered by `x ≤ y`
-- for all `x`, `y` (not a partial order), the constant run at `false` climbs and `true` occupies
-- `PinnedLimit id`.
example : ∃ inst : Preorder Bool, @PinnedLimit Bool inst id (fun _ => false) true :=
  ⟨{ le := fun _ _ => True, le_refl := fun _ => trivial, le_trans := fun _ _ _ _ _ => trivial,
      lt := fun _ _ => False, lt_iff_le_not_ge := fun _ _ => by simp },
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩, fun ⟨_, h⟩ => by simp at h, ⟨rfl, fun _ _ => trivial⟩,
    fun _ _ _ => trivial⟩

-- `Statement:` CONTROL: on `Finset Bool` (four points) the step sending `{false}` to `{true}`,
-- `{true}` and `∅` to `{false}`, and fixing only `univ`, has the alternating run; `univ` is the least
-- upper bound of its stages, is not a stage, and is the least fixed point, the run does not climb, and
-- no point occupies `PinnedLimitUnique` there (`not_pinnedLimit_of_finite`). The climbing clause is
-- what fails here. The exclusion names no clause: at the `Fin 3` CONTROL below the run climbs and its
-- least upper bound `2` is a stage.
example : (Motion.ofFun fun x : Finset Bool =>
      if x = Finset.univ then Finset.univ else if x = {false} then {true} else {false}).IsRun
      (fun n => if n % 2 = 0 then {false} else {true}) ∧
    (IsLUB (Set.range fun n => if n % 2 = 0 then ({false} : Finset Bool) else {true}) Finset.univ ∧
      Finset.univ ∉ Set.range (fun n => if n % 2 = 0 then ({false} : Finset Bool) else {true}) ∧
      IsLeast {x : Finset Bool | (if x = Finset.univ then Finset.univ else
        if x = {false} then {true} else {false}) = x} Finset.univ) ∧
    ¬ Monotone (fun n => if n % 2 = 0 then ({false} : Finset Bool) else {true}) ∧
    ∀ c, ¬ PinnedLimitUnique (fun x : Finset Bool =>
      if x = Finset.univ then Finset.univ else if x = {false} then {true} else {false})
      (fun n => if n % 2 = 0 then {false} else {true}) c := by
  have fix : ∀ x : Finset Bool, (if x = Finset.univ then Finset.univ else
      if x = {false} then {true} else {false}) = x ↔ x = Finset.univ := by decide
  refine ⟨fun n => ?_, ⟨⟨fun _ _ => Finset.subset_univ _, fun b hb => ?_⟩, ?_, ?_⟩,
    fun h => absurd (h (Nat.zero_le 1)) (by decide), fun c h => not_pinnedLimit_of_finite _ _ c h.1⟩
  · show (if (n + 1) % 2 = 0 then ({false} : Finset Bool) else {true}) =
      (fun x : Finset Bool => if x = Finset.univ then Finset.univ else
        if x = {false} then {true} else {false}) (if n % 2 = 0 then {false} else {true})
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_neg (by omega : ¬ (n + 1) % 2 = 0), if_pos h]; decide
    · rw [if_pos (by omega : (n + 1) % 2 = 0), if_neg (by omega : ¬ n % 2 = 0)]; decide
  · have h0 : ({false} : Finset Bool) ⊆ b := hb ⟨0, rfl⟩
    have h1 : ({true} : Finset Bool) ⊆ b := hb ⟨1, rfl⟩
    intro y _
    cases y
    · exact h0 (Finset.mem_singleton_self _)
    · exact h1 (Finset.mem_singleton_self _)
  · rintro ⟨n, hn⟩
    dsimp only at hn
    split_ifs at hn <;> exact absurd hn (by decide)
  · exact ⟨(fix _).2 rfl, fun x hx => ((fix x).1 hx) ▸ le_rfl⟩

-- `Statement:` on a complete lattice, for an ω-Scott-continuous `f`, `lfp f` meets clauses (a) and
-- (c) at the run from ⊥ of that lattice (Kleene's fixed-point theorem, Mathlib
-- `fixedPoints.lfp_eq_sSup_iterate`); the premises are the complete lattice and ω-Scott-continuity.
example {β : Type*} [CompleteLattice β] (f : β →o β)
    (h : OmegaCompletePartialOrder.ωScottContinuous f) :
    IsLUB (Set.range fun n => (⇑f)^[n] ⊥) f.lfp ∧ IsLeast {x | f x = x} f.lfp :=
  ⟨by rw [fixedPoints.lfp_eq_sSup_iterate f h]; exact isLUB_iSup,
    ⟨f.map_lfp, fun _ hx => f.lfp_le_fixed hx⟩⟩

namespace NInf

/-- `Statement:` tape-wise order: `x ≤ y` iff every `true` bit of `x` is a `true` bit of `y`. -/
instance instPartialOrder : PartialOrder NInf where
  le x y := ∀ i, x.1 i = true → y.1 i = true
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 i h := h2 i (h1 i h)
  le_antisymm x y h1 h2 := ext fun i => by
    cases hx : x.1 i <;> cases hy : y.1 i
    · rfl
    · exact absurd (h2 i hy) (by rw [hx]; decide)
    · exact absurd (h1 i hx) (by rw [hy]; decide)
    · rfl

/-- `Statement:` the tape-wise order unfolded. -/
theorem le_def (x y : NInf) : x ≤ y ↔ ∀ i, x.1 i = true → y.1 i = true := Iff.rfl

-- `Statement:` it is the pointwise order of `ℕ → Bool` restricted to `NInf`.
example (x y : NInf) : x ≤ y ↔ ∀ i, x.1 i ≤ y.1 i :=
  forall_congr' fun i => by cases x.1 i <;> cases y.1 i <;> decide

/-- `Statement:` ⊥ of `NInf` is `ofNat 0`. -/
instance instOrderBot : OrderBot NInf where
  bot := ofNat 0
  bot_le _ i h := by simp [ofNat] at h

/-- `Statement:` ⊤ of `NInf` is `infty`. -/
instance instOrderTop : OrderTop NInf where
  top := infty
  le_top _ _ _ := rfl

/-- `Statement:` ⊥ of `NInf` is `ofNat 0`. -/
theorem bot_eq : (⊥ : NInf) = ofNat 0 := rfl

/-- `Statement:` ⊤ of `NInf` is `infty`. -/
theorem top_eq : (⊤ : NInf) = infty := rfl

-- `Statement:` ⊥ of `NInf` is the all-`false` tape and ⊤ of `NInf` the all-`true` tape.
example : (⊥ : NInf).1 = (fun _ => false) ∧ (⊤ : NInf).1 = (fun _ => true) :=
  ⟨funext fun i => by simp [bot_eq, ofNat], rfl⟩

/-- `Statement:` `ofNat m ≤ ofNat n ↔ m ≤ n`; both directions. -/
theorem ofNat_le_iff (m n : ℕ) : ofNat m ≤ ofNat n ↔ m ≤ n := by
  constructor
  · intro h
    rcases Nat.lt_or_ge n m with hc | hc
    · have := h n (by simp [ofNat]; omega)
      simp [ofNat] at this
    · exact hc
  · intro h i hi; simp [ofNat] at hi ⊢; omega

/-- `Statement:` `x ≤ succ x`. -/
theorem le_succ (x : NInf) : x ≤ succ x := fun i h => by
  cases i with
  | zero => rfl
  | succ j => exact x.2 j h

/-- `Statement:` if `succ x ≤ x`, then `x = ∞`. -/
theorem eq_infty_of_succ_le (x : NInf) (h : succ x ≤ x) : x = infty := by
  apply ext
  intro i
  induction i with
  | zero => exact h 0 rfl
  | succ j ih => exact h (j + 1) ih

/-- `Statement:` `succ x = x ↔ x = ∞`; both directions. `Reading:` prior art in
    `ZeroParadox/DieCannotBe.lean` § XXIX. -/
theorem succ_fixed_iff (x : NInf) : succ x = x ↔ x = infty :=
  ⟨fun h => eq_infty_of_succ_le x (le_of_eq h), fun e => e ▸ succ_infty⟩

/-- `Statement:` `∞` is the least upper bound of the finite stages. -/
theorem isLUB_range_ofNat : IsLUB (Set.range ofNat) infty :=
  ⟨fun _ _ => le_top, fun _ hb i _ => hb ⟨i + 1, rfl⟩ i (decide_eq_true (Nat.lt_succ_self i))⟩

/-- `Statement:` `∞` is not a finite stage. -/
theorem infty_not_mem_range_ofNat : infty ∉ Set.range ofNat := fun ⟨n, hn⟩ => ofNat_ne_infty n hn

/-- `Statement:` `ofNat` is a run of `Motion.ofFun succ`, and `∞` occupies `PinnedLimitUnique succ ofNat`. -/
theorem pinnedLimitUnique_succ :
    (Motion.ofFun succ).IsRun ofNat ∧ PinnedLimitUnique succ ofNat infty :=
  ⟨fun n => (succ_ofNat n).symm,
    ⟨isLUB_range_ofNat, infty_not_mem_range_ofNat,
      ⟨succ_infty, fun x hx => ((succ_fixed_iff x).1 hx) ▸ le_rfl⟩,
      fun m n h => (ofNat_le_iff m n).2 h⟩,
    fun x hx => (succ_fixed_iff x).1 hx⟩

/-- `Statement:` anything between `ofNat n` and `ofNat (n + 1)` is one of them. -/
theorem eq_or_eq_of_between (n : ℕ) (c : NInf) (h1 : ofNat n ≤ c) (h2 : c ≤ ofNat (n + 1)) :
    c = ofNat n ∨ c = ofNat (n + 1) := by
  have lo : ∀ i, i < n → c.1 i = true := fun i hi => h1 i (decide_eq_true hi)
  have hi' : ∀ i, n + 1 ≤ i → c.1 i = false := fun i hi => by
    cases hc : c.1 i
    · rfl
    · have := of_decide_eq_true (h2 i hc); omega
  cases hb : c.1 n
  · left; exact ext fun i => by
      show c.1 i = decide (i < n)
      rcases Nat.lt_trichotomy i n with h | h | h
      · rw [lo i h]; exact (decide_eq_true h).symm
      · subst h; rw [hb]; exact (decide_eq_false (Nat.lt_irrefl _)).symm
      · rw [hi' i h]; exact (decide_eq_false (by omega)).symm
  · right; exact ext fun i => by
      show c.1 i = decide (i < n + 1)
      rcases Nat.lt_trichotomy i n with h | h | h
      · rw [lo i h]; exact (decide_eq_true (by omega)).symm
      · subst h; rw [hb]; exact (decide_eq_true (Nat.lt_succ_self _)).symm
      · rw [hi' i h]; exact (decide_eq_false (by omega)).symm

/-- `Statement:` `ofNat (n + 1)` covers `ofNat n`. -/
theorem ofNat_covBy (n : ℕ) : ofNat n ⋖ ofNat (n + 1) := by
  refine ⟨lt_of_le_of_ne ((ofNat_le_iff _ _).2 (by omega)) fun e => ?_, fun c h1 h2 => ?_⟩
  · have := (ofNat_le_iff (n + 1) n).1 (e ▸ le_rfl); omega
  · rcases eq_or_eq_of_between n c h1.le h2.le with e | e
    · exact h1.ne e.symm
    · exact h2.ne e

/-- `Statement:` `EveryStepCovered NInf`, with the witness `succ x` at each non-maximal `x`. -/
theorem everyStepCovered : EveryStepCovered NInf := by
  intro x hx
  have hne : x ≠ infty := fun e => hx (by rw [e]; exact fun _ _ => le_top)
  refine ⟨succ x, lt_of_le_of_ne (le_succ x) fun e => hne (eq_infty_of_succ_le x (e ▸ le_rfl)),
    fun c h1 h2 => ?_⟩
  apply not_not_exists_ofNat x hne
  rintro ⟨k, rfl⟩
  rw [succ_ofNat] at h2
  rcases eq_or_eq_of_between k c h1.le h2.le with e | e
  · exact h1.ne e.symm
  · exact h2.ne e

/-- `Statement:` no point is covered by `∞`. -/
theorem not_covBy_infty (b : NInf) : ¬ b ⋖ infty := by
  intro h
  apply not_not_exists_ofNat b h.lt.ne
  rintro ⟨k, rfl⟩
  exact h.2 (ofNat_covBy k).lt (lt_of_le_of_ne le_top (ofNat_ne_infty _))

/-- `Statement:` `∞` is a successor limit of `NInf` (Mathlib `Order.IsSuccLimit`). -/
theorem isSuccLimit_infty : Order.IsSuccLimit infty :=
  ⟨fun h => ofNat_ne_infty 0 (le_antisymm bot_le (h (bot_le : (⊥ : NInf) ≤ infty))),
    fun b => not_covBy_infty b⟩

/-- `Statement:` every finite stage is covered by the next, `BotCovered` and `EveryStepCovered` hold,
    `∞` is a successor limit, and some `e : (NInf → Bool) → NInf` has `p (e p) = true → ∀ x, p x = true`
    for every `p` (witness `eps`, by `eps_spec`). -/
theorem covered_limit_searchable :
    (∀ n : ℕ, ofNat n ⋖ ofNat (n + 1)) ∧ BotCovered NInf ∧ EveryStepCovered NInf ∧
    Order.IsSuccLimit infty ∧
    ∃ e : (NInf → Bool) → NInf, ∀ p : NInf → Bool, p (e p) = true → ∀ x, p x = true :=
  ⟨ofNat_covBy, ⟨ofNat 1, ofNat_covBy 0⟩, everyStepCovered, isSuccLimit_infty, ⟨eps, eps_spec⟩⟩

section
-- [ZP port] Lean 4.35: `WithTop.instPreorder` carries `Classical.choice` (`le_def` by `grind`);
-- `≃o` needs only `≤`, so pin the bare choice-free `WithTop.instLE` here.
attribute [local instance high] WithTop.instLE

/-- `Statement:` any order isomorphism `NInf ≃o WithTop ℕ` gives WLPO. `Reading:` by
    `wlpo_of_discrete_tag` at `D = WithTop ℕ`, whose `DecidableEq` is an instance; `lpo_of_iso`
    below gives LPO. -/
theorem wlpo_of_iso (e : NInf ≃o WithTop ℕ) :
    ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false :=
  wlpo_of_discrete_tag e fun _ => e.injective.eq_iff

/-- `Statement:` any order isomorphism `NInf ≃o WithTop ℕ` sends `ofNat n` to `↑n`. `Reading:` by
    induction on `n`, `eq_or_eq_of_between` at the step. -/
theorem iso_ofNat (e : NInf ≃o WithTop ℕ) (n : ℕ) : e (ofNat n) = WithTop.some n := by
  have some_le : ∀ {a b : ℕ}, (WithTop.some a ≤ WithTop.some b) ↔ a ≤ b := fun {_ _} =>
    ⟨fun h => by change WithTop.LE _ _ at h; cases h with | coe_le_coe h => exact h,
     fun h => WithTop.LE.coe_le_coe h⟩
  have not_top_le : ∀ a : ℕ, ¬ ((⊤ : WithTop ℕ) ≤ WithTop.some a) := fun _ h => by
    change WithTop.LE _ _ at h; cases h
  induction n with
  | zero =>
    have h : e (ofNat 0) ≤ e (e.symm (WithTop.some 0)) :=
      e.le_iff_le.2 (bot_le : (⊥ : NInf) ≤ _)
    rw [e.apply_symm_apply] at h
    cases hy : e (ofNat 0) with
    | top => rw [hy] at h; exact absurd h (not_top_le 0)
    | coe m =>
      rw [hy] at h
      have : m = 0 := Nat.le_zero.1 (some_le.1 h)
      rw [this]
  | succ n ih =>
    have hle : WithTop.some n ≤ e (ofNat (n + 1)) :=
      ih ▸ e.le_iff_le.2 ((ofNat_le_iff _ _).2 (Nat.le_succ n))
    have hne : e (ofNat (n + 1)) ≠ WithTop.some n := fun h => by
      have := ofNat_injective (e.injective (h.trans ih.symm)); omega
    have hge : WithTop.some (n + 1) ≤ e (ofNat (n + 1)) := by
      cases hy : e (ofNat (n + 1)) with
      | top => exact WithTop.LE.le_top _
      | coe m =>
        rw [hy] at hle hne
        have h1 : n ≤ m := some_le.1 hle
        have h2 : m ≠ n := fun h => hne (by rw [h])
        exact some_le.2 (by omega)
    have hex : e (e.symm (WithTop.some (n + 1))) = WithTop.some (n + 1) := e.apply_symm_apply _
    have h2 : e.symm (WithTop.some (n + 1)) ≤ ofNat (n + 1) := e.le_iff_le.1 (by rw [hex]; exact hge)
    have h1 : ofNat n ≤ e.symm (WithTop.some (n + 1)) := e.le_iff_le.1 (by
      rw [ih, hex]; exact some_le.2 (Nat.le_succ n))
    rcases eq_or_eq_of_between n _ h1 h2 with h | h
    · exfalso
      have : WithTop.some (n + 1) = WithTop.some n := by rw [← hex, h, ih]
      have := Option.some.inj this; omega
    · rw [← h, hex]

/-- `Statement:` any order isomorphism `NInf ≃o WithTop ℕ` gives LPO. `Reading:` the tag
    `x ↦ (e x : Option ℕ)` is exact by `iso_ofNat`, so `lpo_of_exactTag` applies; the order is used
    by this route, to force `ofNat n ↦ n`, not by the conclusion: compare Escardó, preprint of JSL
    78(3) (2013), Corollary 3.7, p. 5, where any bijection of `ℕ∞` with `ℕ` already gives LPO. -/
theorem lpo_of_iso (e : NInf ≃o WithTop ℕ) :
    ∀ r : ℕ → Bool, (∃ n, r n = true) ∨ ∀ n, r n = false :=
  lpo_of_exactTag (fun x => (e x : Option ℕ)) fun x n => by
    show e x = WithTop.some n ↔ x = ofNat n
    rw [← iso_ofNat e n]; exact e.injective.eq_iff

/-- `Statement:` any order isomorphism `NInf ≃o WithTop ℕ` decides, as data, each sequence: a `PSum` of
    `∃ n, r n = true` and `∀ n, r n = false`. -/
def lpoData_of_iso (e : NInf ≃o WithTop ℕ) (r : ℕ → Bool) :
    PSum (∃ n, r n = true) (∀ n, r n = false) :=
  have hg : ∀ x n, (e x : Option ℕ) = some n ↔ x = ofNat n := fun x n => by
    show e x = WithTop.some n ↔ x = ofNat n
    rw [← iso_ofNat e n]; exact e.injective.eq_iff
  match hx : (e (det r) : Option ℕ) with
  | some k => .inl (by
      have hd : (det r).1 k = false := by
        rw [(hg _ k).1 hx]; exact decide_eq_false (Nat.lt_irrefl k)
      obtain ⟨j, _, hj⟩ := detSeq_false r k hd
      exact ⟨j, hj⟩)
  | none => .inr ((det_eq_infty_iff r).1
      (eq_infty_of_ne_ofNat _ fun k e' => by rw [(hg _ k).2 e'] at hx; cases hx))

end

-- `Statement:` any injection `NInf → WithTop ℕ` gives WLPO, no order needed. `Reading:` for LPO,
-- `lpo_of_iso` uses the order on its route only (see its docstring).
example (e : NInf → WithTop ℕ) (he : Function.Injective e) :
    ∀ r : ℕ → Bool, (∀ n, r n = false) ∨ ¬ ∀ n, r n = false :=
  wlpo_of_discrete_tag e fun _ => he.eq_iff

/-- `Statement:` `WithTop ℕ → NInf`, `⊤ ↦ ∞` and `n ↦ ofNat n`. -/
def ofWithTop : WithTop ℕ → NInf
  | ⊤ => infty
  | (n : ℕ) => ofNat n

section
-- [ZP port] Lean 4.35: Mathlib's `WithTop` `Preorder` carries `Classical.choice`; scope `ZeroParadox/Order/ChoiceFreeWithTop.lean`'s.
attribute [local instance high] withTopPreorderCF

/-- `Statement:` `ofWithTop` is strictly monotone. -/
theorem ofWithTop_strictMono : StrictMono ofWithTop := by
  intro a b hab
  change WithTop.LT a b at hab
  cases a with
  | top => cases hab
  | coe m =>
    cases b with
    | top => exact lt_of_le_of_ne le_top (ofNat_ne_infty m)
    | coe n =>
      have hmn : m < n := by cases hab with | coe_lt_coe h => exact h
      refine lt_of_le_of_ne ((ofNat_le_iff _ _).2 hmn.le) fun e => ?_
      have := (ofNat_le_iff n m).1 (le_of_eq (show ofNat n = ofNat m from e.symm)); omega

end

section
-- Pin the bare choice-free `WithTop.instLE`, as for `wlpo_of_iso` above.
attribute [local instance high] WithTop.instLE

/-- `Statement:` conversely, a `PSum` decision of `∃ n, r n = true` against `∀ n, r n = false` for every
    `r : ℕ → Bool` gives an order isomorphism `NInf ≃o WithTop ℕ`, inverse to `ofWithTop` (compare
    TypeTopology `Taboos.LPO`, `LPO-gives-ι𝟙-is-equiv`, for the bijection; the order isomorphism is
    the addition here). -/
def isoOfLPOData (D : ∀ r : ℕ → Bool, PSum (∃ n, r n = true) (∀ n, r n = false)) :
    NInf ≃o WithTop ℕ :=
  have some_le : ∀ {a b : ℕ}, (WithTop.some a ≤ WithTop.some b) ↔ a ≤ b := fun {_ _} =>
    ⟨fun h => by change WithTop.LE _ _ at h; cases h with | coe_le_coe h => exact h,
     fun h => WithTop.LE.coe_le_coe h⟩
  have le_iff : ∀ a b : WithTop ℕ, ofWithTop a ≤ ofWithTop b ↔ a ≤ b := fun a b => by
    cases a with
    | top =>
      cases b with
      | top => exact ⟨fun _ => WithTop.LE.le_top _, fun _ => le_rfl⟩
      | coe n =>
        refine ⟨fun h => ?_, fun h => by change WithTop.LE _ _ at h; cases h⟩
        exact absurd (show ofNat n = infty from le_antisymm le_top h) (ofNat_ne_infty n)
    | coe m =>
      cases b with
      | top => exact ⟨fun _ => WithTop.LE.le_top _, fun _ => le_top⟩
      | coe n => exact (ofNat_le_iff m n).trans some_le.symm
  (show WithTop ℕ ≃o NInf from
    { toFun := ofWithTop
      invFun := fun x => match D (fun n => !x.1 n) with
        | .inl h => WithTop.some (Nat.find h)
        | .inr _ => ⊤
      left_inv := fun y => by
        cases y with
        | top =>
          dsimp only
          split
          · rename_i h _
            exfalso; obtain ⟨n, hn⟩ := h; change (!true) = true at hn; cases hn
          · rfl
        | coe m =>
          dsimp only
          split
          · rename_i h _
            have hs := Nat.find_spec h
            change (!decide (Nat.find h < m)) = true at hs
            have h1 : ¬ Nat.find h < m := fun hl => by rw [decide_eq_true hl] at hs; cases hs
            have h2 : Nat.find h ≤ m := Nat.find_min' h (show (!decide (m < m)) = true by
              rw [decide_eq_false (Nat.lt_irrefl m)]; rfl)
            have : Nat.find h = m := by omega
            rw [this]
          · rename_i h _
            exfalso; have := h m; change (!decide (m < m)) = false at this
            rw [decide_eq_false (Nat.lt_irrefl m)] at this; cases this
      right_inv := fun x => by
        dsimp only
        split
        · rename_i h _
          have hk : x.1 (Nat.find h) = false := by
            have := Nat.find_spec h; cases hx : x.1 (Nat.find h) <;> simp_all
          obtain ⟨j, hj, e⟩ := eq_ofNat_of_false x _ hk
          have hjx : (!x.1 j) = true := by rw [e]; simp [ofNat]
          have : Nat.find h ≤ j := Nat.find_min' h hjx
          have hjk : j = Nat.find h := by omega
          show ofNat (Nat.find h) = x
          rw [← hjk, e]
        · rename_i h _
          show infty = x
          exact ext fun i => by
            have := h i; cases hx : x.1 i <;> simp_all [infty]
      map_rel_iff' := fun {a b} => le_iff a b }).symm

end

/-- `Statement:` CONTROL: `NInf ≃o WithTop ℕ` from `Classical.propDecidable`, so the hypothesis of
    `wlpo_of_iso` and `lpo_of_iso` is inhabited classically. -/
noncomputable def orderIsoWithTopClassical : NInf ≃o WithTop ℕ :=
  (StrictMono.orderIsoOfSurjective ofWithTop ofWithTop_strictMono fun x => by
    classical
    by_cases h : ∃ k, x = ofNat k
    · obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩
    · exact ⟨⊤, (eq_infty_of_ne_ofNat x fun k e => h ⟨k, e⟩).symm⟩).symm

end NInf

/-- `Statement:` `WithTop ℕ`, step `· + 1`, stages the coercion: `⊤` occupies
    `PinnedLimitUnique`. `Statement:` INVARIANT: the predicate `PinnedLimitUnique` holds at `NInf`'s `∞`
    (`NInf.pinnedLimitUnique_succ`) and at `WithTop ℕ`'s `⊤`, so it does not separate the two
    carriers; any order isomorphism identifying them gives LPO (`NInf.lpo_of_iso`). -/
theorem pinnedLimitUnique_withTop :
    (Motion.ofFun fun x : WithTop ℕ => x + 1).IsRun (fun n : ℕ => (n : WithTop ℕ)) ∧
    PinnedLimitUnique (fun x : WithTop ℕ => x + 1) (fun n : ℕ => (n : WithTop ℕ)) ⊤ := by
  have fix : ∀ x : WithTop ℕ, x + 1 = x ↔ x = ⊤ := fun x => by
    constructor
    · intro h
      cases x with
      | top => rfl
      | coe n =>
        exfalso
        rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_inj] at h
        exact Nat.succ_ne_self n h
    · rintro rfl; rfl
  refine ⟨fun n => show ((n + 1 : ℕ) : WithTop ℕ) = (n : WithTop ℕ) + 1 by simp,
    ⟨⟨fun _ _ => le_top, fun b hb => ?_⟩, fun ⟨n, hn⟩ => WithTop.coe_ne_top hn,
    ⟨rfl, fun x hx => ((fix x).1 hx) ▸ le_rfl⟩, fun a b h => show (a : WithTop ℕ) ≤ b by exact_mod_cast h⟩,
    fun x hx => (fix x).1 hx⟩
  cases b with
  | top => exact le_rfl
  | coe m =>
    exfalso
    have := hb ⟨m + 1, rfl⟩
    exact absurd (Nat.cast_le.1 this) (by omega)

-- `Statement:` CONTROL: `ℕ` with `Nat.succ` has a run and no occupant (no fixed point).
example : (Motion.ofFun Nat.succ).IsRun id ∧ ∀ c : ℕ, ¬ PinnedLimit Nat.succ id c :=
  ⟨fun _ => rfl, fun c ⟨_, _, ⟨hfix, _⟩, _⟩ => Nat.succ_ne_self c hfix⟩

-- `Statement:` CONTROL: on `Fin 3` with step `![1, 2, 2]`, the run from `0` climbs, and its least
-- upper bound `2` is a fixed point and a stage, so there is no occupant.
example : (Motion.ofFun (![1, 2, 2] : Fin 3 → Fin 3)).IsRun
      (fun n => (![1, 2, 2] : Fin 3 → Fin 3)^[n] 0) ∧
    Monotone (fun n => (![1, 2, 2] : Fin 3 → Fin 3)^[n] 0) ∧
    ∀ c : Fin 3, ¬ PinnedLimit (![1, 2, 2] : Fin 3 → Fin 3)
      (fun n => (![1, 2, 2] : Fin 3 → Fin 3)^[n] 0) c := by
  refine ⟨fun n => show (![1, 2, 2] : Fin 3 → Fin 3)^[n + 1] 0 = _ by
    simp only [Function.iterate_succ_apply'],
    Monotone.monotone_iterate_of_le_map (by decide) (by decide), ?_⟩
  rintro c ⟨hlub, hnot, _⟩
  have h2 : (![1, 2, 2] : Fin 3 → Fin 3)^[2] 0 = 2 := rfl
  have hle : (2 : Fin 3) ≤ c := h2 ▸ hlub.1 ⟨2, rfl⟩
  have hc : c = 2 := le_antisymm (by fin_cases c <;> decide) hle
  exact hnot ⟨2, h2.trans hc.symm⟩

-- `Statement:` CONTROL: on `NInf` with `g = id`, the least fixed point is ⊥ of `NInf`, `ofNat 0`, not
-- the least upper bound `∞` of the stages, so no point occupies `PinnedLimit id NInf.ofNat`.
example : IsLeast {x : NInf | id x = x} (NInf.ofNat 0) ∧
    ∀ c : NInf, ¬ PinnedLimit id NInf.ofNat c := by
  refine ⟨⟨rfl, fun _ _ => bot_le⟩, fun c ⟨hlub, _, ⟨_, hleast⟩, _⟩ => ?_⟩
  have hc : c = NInf.infty := hlub.unique NInf.isLUB_range_ofNat
  have hbot : c ≤ NInf.ofNat 0 := hleast (show id (NInf.ofNat 0) = NInf.ofNat 0 from rfl)
  rw [hc] at hbot
  exact absurd (hbot 0 rfl) (by decide)

/-! ### § XXV. First-occurrence time as a Galois insertion: tapes onto `NInf`, order reversed
`Reading:` Tim's "bend" (2026-11-03): one tape read two ways, as a firing record in `ℕ → Bool`
(pointwise order, Mathlib's `Pi` instance) and as its waiting time `det` in `NInf`. "Time" is his
reading only; nothing here is a claim about physics. The waiting time is the 2-adic depth on `End`
(`endVal_eq_wait`, `ZeroParadox/Valuation/DepthIsWait.lean`) and the step at which `toComp (det w)`
halts (`toComp_det_results_iff`, `toComp_det_results_iff_slotRun`, `ZeroParadox/Information/TapeHalting.lean`). -/

namespace NInf

/-- `Statement:` ⊥ of `NInf` and ⊤ of `NInf` together, as Mathlib's `BoundedOrder`. -/
instance instBoundedOrder : BoundedOrder NInf := { instOrderBot, instOrderTop with }

/-- `Statement:` on `ℕ → Bool`, `r ≤ r'` iff every `true` bit of `r` is a `true` bit of `r'`. -/
theorem tape_le_iff (r r' : ℕ → Bool) : r ≤ r' ↔ ∀ i, r i = true → r' i = true := by
  refine forall_congr' fun i => ?_
  cases r i <;> cases r' i <;> simp

/-- `Statement:` `detSeq r n = true` iff `r k = false` for every `k ≤ n`; both directions. -/
theorem detSeq_eq_true_iff (r : ℕ → Bool) (n : ℕ) :
    detSeq r n = true ↔ ∀ k ≤ n, r k = false := by
  refine ⟨detSeq_true r n, ?_⟩
  induction n with
  | zero => intro h; simp [detSeq, h 0 le_rfl]
  | succ n ih =>
    intro h
    simp [detSeq, ih (fun k hk => h k (by omega)), h (n + 1) le_rfl]

/-- `Statement:` ⊥ of `ℕ → Bool` is below every tape, with axioms `[propext]`. -/
theorem tape_bot_le (r : ℕ → Bool) : (⊥ : ℕ → Bool) ≤ r :=
  (tape_le_iff _ _).2 fun _ h => Bool.noConfusion h

/-- `Statement:` by Mathlib's `bot_le`, axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem mathlib_bot_le_tape (r : ℕ → Bool) : (⊥ : ℕ → Bool) ≤ r := bot_le

/-- `Statement:` `det` is antitone: if every `true` bit of `r` is a `true` bit of `r'`, then
    `det r' ≤ det r`. -/
theorem det_antitone : Antitone det := by
  intro r r' hle
  rw [le_def]; intro i hi
  have hi' := (detSeq_eq_true_iff r' i).1 hi
  show detSeq r i = true
  rw [detSeq_eq_true_iff]
  intro k hk
  cases hr : r k
  · rfl
  · have := (tape_le_iff r r').1 hle k hr; rw [hi' k hk] at this; cases this

/-- `Statement:` `det` sends ⊥ of `ℕ → Bool` to ⊤ of `NInf` and ⊤ of `ℕ → Bool` to ⊥ of `NInf`. -/
theorem det_poles : det ⊥ = ⊤ ∧ det ⊤ = ⊥ := by
  refine ⟨(det_eq_infty_iff _).2 fun _ => rfl, ext fun i => ?_⟩
  cases i <;> simp [det, detSeq] <;> rfl

/-- `Statement:` the bitwise complement of a point of `NInf`, as a tape. -/
def negS (x : NInf) : ℕ → Bool := fun n => !x.1 n

/-- `Statement:` `det (negS x) = x`: `negS` is a section of `det`. -/
theorem det_negS (x : NInf) : det (negS x) = x := ext fun n => by
  show detSeq (negS x) n = x.1 n
  cases hx : x.1 n
  · cases hd : detSeq (negS x) n
    · rfl
    · have := (detSeq_eq_true_iff _ n).1 hd n le_rfl; simp [negS, hx] at this
  · rw [detSeq_eq_true_iff]; intro k hk; simp [negS, true_le x hx k hk]

/-- `Statement:` `negS` is antitone. -/
theorem negS_antitone : Antitone negS := by
  intro x y h
  rw [tape_le_iff]; intro i hi
  cases hx : x.1 i
  · simp [negS, hx]
  · have := h i hx; simp [negS, this] at hi

/-- `Statement:` `x ≤ det r ↔ r ≤ negS x`; both directions. -/
theorem le_det_iff (r : ℕ → Bool) (x : NInf) : x ≤ det r ↔ r ≤ negS x := by
  rw [le_def, tape_le_iff]
  constructor
  · intro h i hr
    cases hx : x.1 i
    · simp [negS, hx]
    · have := (detSeq_eq_true_iff r i).1 (h i hx) i le_rfl; rw [hr] at this; cases this
  · intro h i hx
    show detSeq r i = true
    rw [detSeq_eq_true_iff]; intro k hk
    cases hr : r k
    · rfl
    · have := h k hr; simp [negS, true_le x hx k hk] at this

/-- `Statement:` `det` into the order dual of `NInf` is the lower adjoint of a Galois connection
    (Mathlib `GaloisConnection`) with upper adjoint `negS`. -/
theorem det_gc :
    GaloisConnection (OrderDual.toDual ∘ det) (negS ∘ OrderDual.ofDual) :=
  fun r x => OrderDual.toDual_le.trans (le_det_iff r (OrderDual.ofDual x))

/-- `Statement:` and a Galois insertion (Mathlib `GaloisInsertion`): the upper adjoint `negS` is a
    section of `det`. `Reading:` Tim's "bend" (2026-11-03). -/
def det_gi : GaloisInsertion (OrderDual.toDual ∘ det) (negS ∘ OrderDual.ofDual) :=
  det_gc.toGaloisInsertion fun x => by
    show x ≤ OrderDual.toDual (det (negS (OrderDual.ofDual x)))
    rw [det_negS]; exact le_rfl
-- `Statement:` on 2-adic digit tapes `det` is the 2-adic valuation (`ZeroParadox/Category/IgnoranceSeam.lean` § VIII).

-- `Statement:` `det r` is the bitwise complement of Mathlib's `partialSups r`, on `Bool` the running
-- "or" (has `r` fired by stage `n`), pointwise at every `n`.
example (r : ℕ → Bool) (n : ℕ) : (det r).1 n = !(partialSups r n) := by
  induction n with
  | zero => simp [det, detSeq]
  | succ n ih =>
    have e : partialSups r (n + 1) = (partialSups r n || r (n + 1)) := by
      rw [← Order.succ_eq_add_one, partialSups_succ, Order.succ_eq_add_one]; rfl
    show (detSeq r n && !r (n + 1)) = _
    rw [show detSeq r n = (det r).1 n from rfl, ih, e]
    cases partialSups r n <;> cases r (n + 1) <;> rfl

-- `Statement:` Mathlib's `partialSups.gi`: a Galois insertion of `ℕ → Bool` onto its monotone sequences.
-- Axioms: `det_gi` `[propext, Quot.sound]`; `partialSups.gi` `[propext, Classical.choice, Quot.sound]`.
noncomputable example : GaloisInsertion (partialSups : (ℕ → Bool) → ℕ →o Bool) DFunLike.coe :=
  partialSups.gi

-- `Statement:` `det r` is the first hitting time of `true` in `r`: `ofNat (Nat.find hw)` when `r` fires;
-- when it never fires, `det r = infty` (`det_eq_infty_iff`).
example (r : ℕ → Bool) (hw : ∃ k, r k = true) : det r = ofNat (Nat.find hw) := by
  apply ext; intro i
  show detSeq r i = decide (i < Nat.find hw)
  cases hd : detSeq r i
  · obtain ⟨k, hk, e⟩ := detSeq_false r i hd
    have := Nat.find_min' hw e
    exact (decide_eq_false (by omega)).symm
  · have h := (detSeq_eq_true_iff r i).1 hd
    symm; refine decide_eq_true ?_
    by_contra hc
    have := h (Nat.find hw) (by omega); rw [Nat.find_spec hw] at this; cases this
-- `Statement:` both directions at every `n`: `det_eq_ofNat_iff` (`ZeroParadox/Information/TapeHalting.lean` § II).

-- `Statement:` `det r` satisfies TypeTopology's two `force-decreasing` equations at `β = !r`: `!r 0` at
-- `0`, and `min₂ (β (n + 1)) (force-decreasing β n)` at `n + 1`, with `&&` for `min₂`.
example (r : ℕ → Bool) (n : ℕ) :
    (det r).1 0 = !r 0 ∧ (det r).1 (n + 1) = (!r (n + 1) && (det r).1 n) :=
  ⟨rfl, Bool.and_comm _ _⟩

/-- `Statement:` `det` as a bounded order homomorphism (Mathlib `BoundedOrderHom`) from `ℕ → Bool`
    into the order dual of `NInf`. -/
def detHom : BoundedOrderHom (ℕ → Bool) NInfᵒᵈ where
  toFun r := OrderDual.toDual (det r)
  monotone' := fun _ _ h => det_antitone h
  map_top' := congrArg OrderDual.toDual det_poles.2
  map_bot' := congrArg OrderDual.toDual det_poles.1

/-- `Statement:` no adjoint on the other side: no `g` has `g x ≤ r ↔ det r ≤ x` for all `x`, `r`. -/
theorem no_lower_adjoint : ¬ ∃ g : NInf → ℕ → Bool, ∀ x r, g x ≤ r ↔ det r ≤ x := by
  rintro ⟨g, hg⟩
  have h1 : det (fun n => decide (n = 0)) ≤ ofNat 1 := by
    rw [le_def]; intro i hi
    exact absurd ((detSeq_eq_true_iff _ i).1 hi 0 (Nat.zero_le _)) (by decide)
  have h2 : det (fun n => decide (n = 1)) ≤ ofNat 1 := by
    rw [le_def]; intro i hi
    cases i with
    | zero => rfl
    | succ j => -- [ZP port] Lean 4.35: tape argument named; no longer inferred through `det`
      exact absurd ((detSeq_eq_true_iff (fun n => decide (n = 1)) (j + 1)).1 hi 1 (by omega))
        (by decide)
  have g1 := (tape_le_iff _ _).1 ((hg _ _).2 h1)
  have g2 := (tape_le_iff _ _).1 ((hg _ _).2 h2)
  have hbot : g (ofNat 1) ≤ (fun _ => false) := by
    rw [tape_le_iff]; intro i hi
    have a := g1 i hi; have b := g2 i hi
    simp only [decide_eq_true_eq] at a b; subst a; cases b
  have h3 := (hg _ _).1 hbot
  have e := (det_eq_infty_iff (fun _ : ℕ => false)).2 fun _ => rfl
  rw [e, le_def] at h3
  exact absurd (h3 1 rfl) (by decide)

/-- `Statement:` the tape firing exactly at `n` has waiting time `ofNat n`. -/
theorem det_fire (n : ℕ) : det (fun k => decide (k = n)) = ofNat n := ext fun i => by
  show detSeq _ i = decide (i < n)
  cases hd : detSeq (fun k => decide (k = n)) i
  · obtain ⟨k, hk, e⟩ := detSeq_false _ i hd
    simp only [decide_eq_true_eq] at e; subst e; exact (decide_eq_false (by omega)).symm
  · have := (detSeq_eq_true_iff _ i).1 hd
    symm; refine decide_eq_true ?_; by_contra hc; have := this n (by omega); simp at this

/-- `Statement:` `det` is not injective. -/
theorem det_not_injective : ¬ Function.Injective det := fun h => by
  have e := h ((det_fire 0).trans det_poles.2.symm)
  have := congrFun e 1; simp at this

/-- `Statement:` the tape `true` at `n` iff `x.1 n = false` and (`n = 0` or `x.1 (n - 1) = true`):
    at `ofNat j` the tape firing exactly at `j`, at `infty` the tape that never fires (examples below). -/
def exactS (x : NInf) : ℕ → Bool :=
  fun n => !x.1 n && (match n with | 0 => true | m + 1 => x.1 m)

-- `Statement:` `exactS (ofNat j)` fires exactly at `j`.
example (j : ℕ) : exactS (ofNat j) = fun k => decide (k = j) := by
  funext k
  cases k with
  | zero => cases j <;> simp [exactS, ofNat]
  | succ m =>
    show (!decide (m + 1 < j) && decide (m < j)) = decide (m + 1 = j)
    by_cases h : m + 1 = j
    · subst h; simp
    · rw [decide_eq_false h]; by_cases h2 : m < j
      · rw [decide_eq_true (show m + 1 < j by omega)]; rfl
      · rw [decide_eq_false h2]; simp

-- `Statement:` `exactS infty` is the all-`false` tape.
example : exactS infty = fun _ => false := by
  funext k; cases k <;> rfl

/-- `Statement:` `det (exactS x) = x`: `exactS` is a second section of `det`. -/
theorem det_exactS (x : NInf) : det (exactS x) = x := ext fun n => by
  show detSeq (exactS x) n = x.1 n
  cases hx : x.1 n
  · obtain ⟨j, hj, rfl⟩ := eq_ofNat_of_false x n hx
    cases hd : detSeq (exactS (ofNat j)) n
    · rfl
    · have h := (detSeq_eq_true_iff _ n).1 hd j hj
      cases j with
      | zero => exact absurd h (by decide)
      | succ m =>
        have e1 : (ofNat (m + 1)).1 (m + 1) = false := decide_eq_false (Nat.lt_irrefl _)
        have e2 : (ofNat (m + 1)).1 m = true := decide_eq_true (Nat.lt_succ_self m)
        have h' : exactS (ofNat (m + 1)) (m + 1) = true := by
          show (!(ofNat (m + 1)).1 (m + 1) && (ofNat (m + 1)).1 m) = true
          rw [e1, e2]; rfl
        rw [h] at h'; cases h'
  · rw [detSeq_eq_true_iff]; intro k hk
    cases k with
    | zero => show (!x.1 0 && true) = false; rw [true_le x hx 0 hk]; rfl
    | succ m => show (!x.1 (m + 1) && x.1 m) = false; rw [true_le x hx _ hk]; rfl

/-- `Statement:` `exactS` is neither antitone nor monotone. -/
theorem exactS_not_mono : ¬ Antitone exactS ∧ ¬ Monotone exactS := by
  have h01 : ofNat 0 ≤ ofNat 1 := bot_le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd (h h01 1) (by decide)
  · exact absurd (h h01 0) (by decide)

/-- `Statement:` the tape `n ↦ x.1 n && !x.1 (n + 1)`. -/
def naiveS (x : NInf) : ℕ → Bool := fun n => x.1 n && !x.1 (n + 1)

/-- `Statement:` `naiveS` is not a section of `det`: `det (naiveS (ofNat 0)) = ∞ ≠ ofNat 0`. -/
theorem naiveS_fails : det (naiveS (ofNat 0)) = infty ∧ det (naiveS (ofNat 0)) ≠ ofNat 0 := by
  have h : det (naiveS (ofNat 0)) = infty :=
    (det_eq_infty_iff _).2 fun n => by simp [naiveS, ofNat]
  exact ⟨h, by rw [h]; exact (ofNat_ne_infty 0).symm⟩

/-- `Statement:` CONTROL: the constant map `ofNat 0` is antitone and does not send ⊥ of `ℕ → Bool`
    to ⊤ of `NInf`. -/
theorem const0_fails : Antitone (fun _ : ℕ → Bool => (ofNat 0 : NInf)) ∧
    (fun _ : ℕ → Bool => (ofNat 0 : NInf)) ⊥ ≠ ⊤ :=
  ⟨fun _ _ _ => le_rfl, ofNat_ne_infty 0⟩

/-- `Statement:` CONTROL: the constant map `∞` is antitone and does not send ⊤ of `ℕ → Bool` to ⊥
    of `NInf`. -/
theorem constInf_fails : Antitone (fun _ : ℕ → Bool => (infty : NInf)) ∧
    (fun _ : ℕ → Bool => (infty : NInf)) ⊤ ≠ ⊥ :=
  ⟨fun _ _ _ => le_rfl, fun h => ofNat_ne_infty 0 h.symm⟩

/-- `Statement:` the map reading only bit `0`: `ofNat 0` if it is `true`, else `∞`. -/
def firstBitWait (r : ℕ → Bool) : NInf := cond (r 0) (ofNat 0) infty

/-- `Statement:` CONTROL: `firstBitWait` is antitone, sends ⊥ of `ℕ → Bool` to ⊤ of `NInf` and ⊤ of
    `ℕ → Bool` to ⊥ of `NInf`, and is not `det`. -/
theorem head_also_poles : Antitone firstBitWait ∧ firstBitWait ⊥ = ⊤ ∧
    firstBitWait ⊤ = ⊥ ∧ firstBitWait ≠ det := by
  refine ⟨fun r r' h => ?_, rfl, rfl, fun e => ?_⟩
  · cases h0 : r 0
    · show firstBitWait r' ≤ cond (r 0) (ofNat 0) infty
      rw [h0]; exact le_top
    · have : r' 0 = true := (tape_le_iff r r').1 h 0 h0
      show cond (r' 0) (ofNat 0) infty ≤ _
      rw [this]; exact bot_le
  · have := congrArg (fun f => (f (fun n => decide (n = 1))).1 1) e
    simp [firstBitWait, det, detSeq, infty] at this
    exact absurd this (by decide) -- [ZP port] Lean 4.35: `simp` no longer reduces the `cond`

/-- `Statement:` CONTROL for `det_poles`: no `b : ℕ` is a top of `ℕ`, so no map `(ℕ → Bool) → ℕ` sends
    ⊥ of `ℕ → Bool` to a top, as `det` sends it to ⊤ of `NInf` (example below). -/
theorem nat_no_top (b : ℕ) : ¬ IsTop b := not_isTop b

-- `Statement:` no `f : (ℕ → Bool) → ℕ` sends ⊥ of `ℕ → Bool` to a top of `ℕ`.
example (f : (ℕ → Bool) → ℕ) : ¬ IsTop (f ⊥) := nat_no_top _

/-- `Statement:` CONTROL: no antitone `f : (ℕ → Bool) → ℕ` sends the tape firing exactly at `n` to
    `n` for every `n`. -/
theorem no_nat_wait :
    ¬ ∃ f : (ℕ → Bool) → ℕ, Antitone f ∧ ∀ n, f (fun k => decide (k = n)) = n := by
  rintro ⟨f, hf, hn⟩
  have := hf (tape_bot_le fun k => decide (k = f ⊥ + 1))
  rw [hn] at this; exact Nat.not_succ_le_self _ this

/-- `Statement:` `det` of ⊥ of `ℕ → Bool` occupies `PinnedLimitUnique succ ofNat`
    (`pinnedLimitUnique_succ`, § XXIV). -/
theorem det_bot_pinnedLimitUnique : PinnedLimitUnique succ ofNat (det ⊥) :=
  det_poles.1 ▸ pinnedLimitUnique_succ.2

end NInf

/-! ### § XXVI. Two copies of a motion: pairing, doubling, and the tree
Two pairings of a motion with itself: LOCKSTEP (`prod`, a step moves both coordinates) and
INTERLEAVING (`aprod`, Mathlib `Prod.GameAdd`, a step moves one). Doubling, a fixed pole and
non-degeneracy are three separate premises, combined only on the theorems that use them. Index:
`ZeroParadox/DieCannotBe.lean` § XXXI; carrier controls: `ZeroParadox/Valuation/DoublingAndTree.lean` § IX. -/

namespace Motion

section TwoCopies

variable {α β γ : Type u}

/-- `Statement:` UP on a pair: defined iff both components are defined, value the pair of values. -/
def upPair (p : Part α) (q : Part β) : Part (α × β) :=
  p.bind fun x => q.map fun y => (x, y)

/-- `Statement:` `z ∈ upPair p q` iff `z.1 ∈ p` and `z.2 ∈ q`; both directions. -/
theorem mem_upPair {p : Part α} {q : Part β} {z : α × β} :
    z ∈ upPair p q ↔ z.1 ∈ p ∧ z.2 ∈ q := by
  unfold upPair
  constructor
  · intro h
    obtain ⟨x, hx, hz⟩ := (Part.mem_bind_iff (g := fun x => q.map fun y => (x, y))).1 h
    obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).1 hz
    exact ⟨hx, hy⟩
  · rintro ⟨h1, h2⟩
    exact (Part.mem_bind_iff (g := fun x => q.map fun y => (x, y))).2
      ⟨z.1, h1, (Part.mem_map_iff _).2 ⟨z.2, h2, rfl⟩⟩

/-- `Statement:` `upPair (some a) (some b) = some (a, b)`. -/
theorem upPair_some (a : α) (b : β) : upPair (Part.some a) (Part.some b) = Part.some (a, b) := by
  apply Part.ext; intro z
  rw [mem_upPair, Part.mem_some_iff, Part.mem_some_iff, Part.mem_some_iff]
  exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `Statement:` the LOCKSTEP pairing: UP componentwise, a step moves both coordinates. -/
def prod (M : Motion α) (N : Motion β) : Motion (α × β) where
  up p := upPair (M.up p.1) (N.up p.2)
  up_idem p z h := by
    rw [mem_upPair] at h ⊢
    exact ⟨M.up_idem _ _ h.1, N.up_idem _ _ h.2⟩
  step p q := M.step p.1 q.1 ∧ N.step p.2 q.2

-- Statement: the lockstep pairing's closed sets are distributive (`closed_inf_sup` at `M.prod N`).
example {γ δ : Type} (M : Motion γ) (N : Motion δ) (a b c : (M.prod N).closedSublattice) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := closed_inf_sup (M.prod N) a b c

/-- `Statement:` the INTERLEAVING pairing: UP componentwise, a step moves one coordinate and fixes
    the other (Mathlib `Prod.GameAdd`). -/
def aprod (M : Motion α) (N : Motion β) : Motion (α × β) where
  up p := upPair (M.up p.1) (N.up p.2)
  up_idem p z h := by
    rw [mem_upPair] at h ⊢
    exact ⟨M.up_idem _ _ h.1, N.up_idem _ _ h.2⟩
  step := Prod.GameAdd M.step N.step

/-- `Statement:` the first projection of the lockstep pairing is a lax map. -/
def prodFstLax (M : Motion α) (N : Motion β) : LaxHom (M.prod N) M :=
  ⟨Prod.fst, fun h => h.1, fun _ _ h => (mem_upPair.1 h).1⟩

/-- `Statement:` the second projection of the lockstep pairing is a lax map. -/
def prodSndLax (M : Motion α) (N : Motion β) : LaxHom (M.prod N) N :=
  ⟨Prod.snd, fun h => h.2, fun _ _ h => (mem_upPair.1 h).2⟩

/-- `Statement:` the pairing of two strict maps is a strict map into the lockstep pairing. -/
def pairHom {P : Motion γ} {M : Motion α} {N : Motion β} (φ : Hom P M) (ψ : Hom P N) :
    Hom P (M.prod N) :=
  ⟨fun q => (φ.toFun q, ψ.toFun q), fun h => ⟨φ.map_step h, ψ.map_step h⟩, fun q => by
    show upPair (M.up (φ.toFun q)) (N.up (ψ.toFun q)) = _
    rw [φ.map_up, ψ.map_up]
    apply Part.ext; intro z
    rw [mem_upPair, Part.mem_map_iff, Part.mem_map_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨⟨w, hw, h1⟩, ⟨w', hw', h2⟩⟩
      have : w' = w := Part.mem_unique hw' hw
      subst this
      exact ⟨w', hw, Prod.ext h1 h2⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, ⟨w, hw, rfl⟩⟩⟩

/-- `Statement:` the pairing of two lax maps is a lax map into the lockstep pairing. -/
def pairLax {P : Motion γ} {M : Motion α} {N : Motion β} (φ : LaxHom P M) (ψ : LaxHom P N) :
    LaxHom P (M.prod N) :=
  ⟨fun q => (φ.toFun q, ψ.toFun q), fun h => ⟨φ.map_step h, ψ.map_step h⟩,
    fun x y hy => mem_upPair.2 ⟨φ.map_up x y hy, ψ.map_up x y hy⟩⟩

/-- `Statement:` a map into `α × β` whose two projections are `g₁` and `g₂` is `q ↦ (g₁ q, g₂ q)`. -/
theorem pair_unique (f : γ → α × β) (g₁ : γ → α) (g₂ : γ → β)
    (h1 : Prod.fst ∘ f = g₁) (h2 : Prod.snd ∘ f = g₂) : f = fun q => (g₁ q, g₂ q) := by
  funext q; exact Prod.ext (congrFun h1 q) (congrFun h2 q)

/-- `Statement:` if UP of `N` is total, the first projection of `M.prod N` has `UpStrict`. -/
theorem prod_fst_upStrict (M : Motion α) (N : Motion β) (hN : N.UpTotal) :
    UpStrict (M.prod N) M Prod.fst := fun p => by
  apply Part.ext; intro z
  rw [Part.mem_map_iff]
  constructor
  · intro hz
    exact ⟨(z, (N.up p.2).get (hN p.2)), mem_upPair.2 ⟨hz, Part.get_mem _⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_upPair.1 hw).1

/-- `Statement:` if UP of `N` is total, the first projection of `M.prod N` is a strict map. -/
def prodFstHom (M : Motion α) (N : Motion β) (hN : N.UpTotal) : Hom (M.prod N) M :=
  ⟨Prod.fst, fun h => h.1, prod_fst_upStrict M N hN⟩

/-- `Statement:` a motion on `Bool`: UP sends `true` to `true` and is undefined at `false`; no step. -/
def partBool : Motion Bool where
  up b := cond b (Part.some true) Part.none
  up_idem x y h := by
    cases x
    · exact absurd h (Part.notMem_none _)
    · have : y = true := Part.mem_some_iff.1 h
      subst this; exact Part.mem_some _
  step _ _ := False

/-- `Statement:` CONTROL: the first projection of `partBool.prod partBool` does not have `UpStrict`. -/
theorem prod_fst_not_upStrict : ¬ UpStrict (partBool.prod partBool) partBool Prod.fst := by
  intro h
  have hm : true ∈ Part.map Prod.fst ((partBool.prod partBool).up (true, false)) := by
    rw [← h (true, false)]; exact Part.mem_some true
  obtain ⟨w, hw, -⟩ := (Part.mem_map_iff _).1 hm
  exact Part.notMem_none _ (mem_upPair.1 hw).2

/-- `Statement:` if every point of `N` steps somewhere, the first projection of `M.prod N` has the
    back clause `StepBack` (§ XIX). -/
theorem prod_fst_stepBack (M : Motion α) (N : Motion β) (hN : ∀ b, ∃ b', N.step b b') :
    StepBack (M.prod N) M Prod.fst := fun p c hc => by
  obtain ⟨b', hb'⟩ := hN p.2
  exact ⟨(c, b'), ⟨hc, hb'⟩, rfl⟩

/-- `Statement:` CONTROL: with `M` the one-point motion with a step and `N` the one-point motion
    with no step, the first projection of `M.prod N` is not a coalgebra homomorphism (`coalgHom_iff`,
    § XX). -/
theorem prod_fst_not_coalgHom :
    let M := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)
    let N := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => False)
    ¬ ∃ h : CategoryTheory.Endofunctor.Coalgebra.Hom (M.prod N).toCoalgebra M.toCoalgebra,
      h.f = TypeCat.ofHom Prod.fst := by
  intro M N h
  obtain ⟨-, hb, -⟩ := (coalgHom_iff (M.prod N) M Prod.fst).1 h
  obtain ⟨_, hs, -⟩ := hb ((), ()) () trivial
  exact hs.2

/-- `Statement:` CONTROL: a step of `M.aprod N` whose first coordinate is not a step of `M`. -/
theorem aprod_fst_not_step :
    let M := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => False)
    let N := ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)
    (M.aprod N).step ((), ()) ((), ()) ∧ ¬ M.step ((), ()).1 ((), ()).1 := by
  intro M N
  exact ⟨Prod.GameAdd.snd (a := ()) (b₁ := ()) (b₂ := ()) trivial, fun h => h⟩

/-- `Statement:` an isomorphism of motions: strict maps both ways, mutually inverse. It asks
    nothing of the carriers; `Motion.HomeoIso` and `Motion.LipIso` (`ZeroParadox/DieSameness.lean`)
    extend it with continuity and with Lipschitz bounds. -/
-- [ZP-CUSTOM] equivalent to: an isomorphism in Mathlib's `Endofunctor.Coalgebra` category
-- (`StrictIso.equivCoalgIso`) | reason: named fields, a pair of `Hom`s (§ XIX) inverse on the
-- underlying maps, which `FixedPole`, `StrictIso.rtg_iff`, `tree_of_aDoubling` and
-- `tree_of_aDoubling_pole` read directly.
structure StrictIso (M : Motion α) (N : Motion β) where
  /-- The forward strict map. -/
  hom : Hom M N
  /-- The backward strict map. -/
  inv : Hom N M
  /-- Backward after forward is the identity. -/
  left_inv : ∀ x, inv.toFun (hom.toFun x) = x
  /-- Forward after backward is the identity. -/
  right_inv : ∀ y, hom.toFun (inv.toFun y) = y

/-- `Statement:` the underlying equivalence of carriers. -/
def StrictIso.toEquiv {M : Motion α} {N : Motion β} (e : StrictIso M N) : α ≃ β :=
  ⟨e.hom.toFun, e.inv.toFun, e.left_inv, e.right_inv⟩

section CoalgIso

open CategoryTheory

/-- `Statement:` the forward map of an isomorphism of motions has the back clause `StepBack`. -/
theorem StrictIso.stepBack_hom {M : Motion α} {N : Motion β} (e : StrictIso M N) :
    StepBack M N e.hom.toFun := by
  intro a c hc
  refine ⟨e.inv.toFun c, ?_, e.right_inv c⟩
  have h := e.inv.map_step hc
  rwa [e.left_inv] at h

/-- `Statement:` the backward map of an isomorphism of motions has the back clause `StepBack`. -/
theorem StrictIso.stepBack_inv {M : Motion α} {N : Motion β} (e : StrictIso M N) :
    StepBack N M e.inv.toFun := by
  intro a c hc
  refine ⟨e.hom.toFun c, ?_, e.left_inv c⟩
  have h := e.hom.map_step hc
  rwa [e.right_inv] at h

/-- `Statement:` a strict map with the back clause gives a coalgebra homomorphism (Mathlib
    `Endofunctor.Coalgebra.Hom`) from `M.toCoalgebra` to `N.toCoalgebra` with underlying map
    `φ.toFun`; the right-to-left direction of `coalgHom_iff` (§ XX). -/
def Hom.toCoalgHom {M : Motion α} {N : Motion β} (φ : Hom M N) (hb : StepBack M N φ.toFun) :
    M.toCoalgebra ⟶ N.toCoalgebra :=
  ⟨TypeCat.ofHom φ.toFun, by
    obtain ⟨g, hg⟩ := (coalgHom_iff M N φ.toFun).2 ⟨fun _ _ h => φ.map_step h, hb, φ.map_up⟩
    have := g.h
    rw [hg] at this
    exact this⟩

/-- `Statement:` a coalgebra homomorphism from `M.toCoalgebra` to `N.toCoalgebra` gives a strict
    map with the same underlying map; the left-to-right direction of `coalgHom_iff` (§ XX). -/
def ofCoalgHom {M : Motion α} {N : Motion β} (h : M.toCoalgebra ⟶ N.toCoalgebra) : Hom M N :=
  have k := (coalgHom_iff M N (fun a => h.f a)).1 ⟨h, rfl⟩
  ⟨fun a => h.f a, fun hs => k.1 _ _ hs, k.2.2⟩

/-- `Statement:` the strict map `ofCoalgHom h` has the back clause `StepBack`. -/
theorem ofCoalgHom_stepBack {M : Motion α} {N : Motion β} (h : M.toCoalgebra ⟶ N.toCoalgebra) :
    StepBack M N (ofCoalgHom h).toFun :=
  ((coalgHom_iff M N (fun a => h.f a)).1 ⟨h, rfl⟩).2.1

/-- `Statement:` an isomorphism of motions gives an isomorphism (Mathlib `Iso`) from `M.toCoalgebra`
    to `N.toCoalgebra` in Mathlib's `Endofunctor.Coalgebra` category. -/
def StrictIso.toCoalgIso {M : Motion α} {N : Motion β} (e : StrictIso M N) :
    M.toCoalgebra ≅ N.toCoalgebra where
  hom := e.hom.toCoalgHom e.stepBack_hom
  inv := e.inv.toCoalgHom e.stepBack_inv
  hom_inv_id := by
    ext x
    exact e.left_inv x
  inv_hom_id := by
    ext y
    exact e.right_inv y

/-- `Statement:` the forward map of `e.toCoalgIso` is `e.hom.toFun`, by `rfl`. -/
theorem StrictIso.toCoalgIso_hom_f {M : Motion α} {N : Motion β} (e : StrictIso M N) (x : α) :
    e.toCoalgIso.hom.f x = e.hom.toFun x := rfl

/-- `Statement:` an isomorphism from `M.toCoalgebra` to `N.toCoalgebra` gives an isomorphism of
    motions. -/
def StrictIso.ofCoalgIso {M : Motion α} {N : Motion β} (I : M.toCoalgebra ≅ N.toCoalgebra) :
    StrictIso M N where
  hom := ofCoalgHom I.hom
  inv := ofCoalgHom I.inv
  left_inv x := ConcreteCategory.congr_hom (congrArg Endofunctor.Coalgebra.Hom.f I.hom_inv_id) x
  right_inv y := ConcreteCategory.congr_hom (congrArg Endofunctor.Coalgebra.Hom.f I.inv_hom_id) y

/-- `Statement:` an equivalence (Mathlib `Equiv`) between isomorphisms of motions from `M` to `N` and
    isomorphisms from `M.toCoalgebra` to `N.toCoalgebra`, forward `toCoalgIso`, backward
    `ofCoalgIso`, both round trips by `rfl`. The carriers of `M` and `N` lie in one universe `u`,
    as `toCoalgebra` puts both in one category. -/
def StrictIso.equivCoalgIso {M : Motion α} {N : Motion β} :
    StrictIso M N ≃ (M.toCoalgebra ≅ N.toCoalgebra) where
  toFun := StrictIso.toCoalgIso
  invFun := StrictIso.ofCoalgIso
  left_inv e := by
    obtain ⟨⟨f, _, _⟩, ⟨g, _, _⟩, _, _⟩ := e
    rfl
  right_inv I := by
    obtain ⟨⟨f, _⟩, ⟨g, _⟩, _, _⟩ := I
    rfl

/-- `Statement:` `M` and `N` are isomorphic as motions iff `M.toCoalgebra` and `N.toCoalgebra` are
    isomorphic as coalgebras; both directions. -/
theorem nonempty_strictIso_iff {M : Motion α} {N : Motion β} :
    Nonempty (StrictIso M N) ↔ Nonempty (M.toCoalgebra ≅ N.toCoalgebra) :=
  StrictIso.equivCoalgIso.nonempty_congr

end CoalgIso

/-- `Statement:` PREMISE, lockstep doubling: `M` is isomorphic to `M.prod M`. -/
def Doubling (M : Motion α) : Prop := Nonempty (StrictIso M (M.prod M))

/-- `Statement:` PREMISE, interleaving doubling: `M` is isomorphic to `M.aprod M`. -/
def ADoubling (M : Motion α) : Prop := Nonempty (StrictIso M (M.aprod M))

/-- `Statement:` PREMISE, weak interleaving doubling: a one-to-one strict map `M.aprod M → M`. -/
def ADoublingEmb (M : Motion α) : Prop := ∃ φ : Hom (M.aprod M) M, Function.Injective φ.toFun

/-- `Statement:` PREMISE, a fixed pole of an isomorphism onto a square: `e` sends `r` to `(r, r)`. -/
def FixedPole {M : Motion α} {N : Motion (α × α)} (e : StrictIso M N) (r : α) : Prop :=
  e.hom.toFun r = (r, r)

/-- `Statement:` PREMISE, non-degeneracy at `r`: `r` reaches some `a` that does not reach `r` back,
    the shape of `hback` in `unique_succ_covBy` (§ IV). -/
def NonDegenerateAt (M : Motion α) (r : α) : Prop :=
  ∃ a, Relation.ReflTransGen M.step r a ∧ ¬ Relation.ReflTransGen M.step a r

/-- `Statement:` PREMISE, non-degeneracy: `NonDegenerateAt` at some point. -/
def NonDegenerate (M : Motion α) : Prop := ∃ r, M.NonDegenerateAt r

/-- `Statement:` interleaving doubling gives its weak form; one way. -/
theorem aDoublingEmb_of_aDoubling {M : Motion α} : M.ADoubling → M.ADoublingEmb :=
  fun ⟨e⟩ => ⟨e.inv, fun p q h => by
    have := congrArg e.hom.toFun h; rwa [e.right_inv, e.right_inv] at this⟩

/-- `Statement:` reachability under `Prod.GameAdd R S` is reachability in each coordinate; both
    directions. -/
theorem rtg_gameAdd_iff {R : α → α → Prop} {S : β → β → Prop} {p q : α × β} :
    Relation.ReflTransGen (Prod.GameAdd R S) p q ↔
      Relation.ReflTransGen R p.1 q.1 ∧ Relation.ReflTransGen S p.2 q.2 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl, .refl⟩
    | tail _ hbc ih =>
      rcases Prod.gameAdd_iff.1 hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ih.1.tail h1, h2 ▸ ih.2⟩
      · exact ⟨h2 ▸ ih.1, ih.2.tail h1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    have k1 : Relation.ReflTransGen (Prod.GameAdd R S) (a, b) (a', b) :=
      h1.lift (fun x => (x, b)) (fun _ _ h => Prod.GameAdd.fst h)
    have k2 : Relation.ReflTransGen (Prod.GameAdd R S) (a', b) (a', b') :=
      h2.lift (fun y => (a', y)) (fun _ _ h => Prod.GameAdd.snd h)
    exact k1.trans k2

/-- `Statement:` an isomorphism of motions preserves and reflects reachability; both directions. -/
theorem StrictIso.rtg_iff {M : Motion α} {N : Motion β} (e : StrictIso M N) (x y : α) :
    Relation.ReflTransGen M.step x y ↔
      Relation.ReflTransGen N.step (e.hom.toFun x) (e.hom.toFun y) := by
  constructor
  · exact fun h => h.lift e.hom.toFun (fun _ _ h => e.hom.map_step h)
  · intro h
    have k : Relation.ReflTransGen M.step (e.inv.toFun (e.hom.toFun x)) (e.inv.toFun (e.hom.toFun y)) :=
      h.lift e.inv.toFun (fun _ _ h => e.inv.map_step h)
    rwa [e.left_inv, e.left_inv] at k

section Core
variable (L : α → α → Prop) (hrefl : ∀ x, L x x) (htr : ∀ x y z, L x y → L y z → L x z)
  (j : α × α → α) (hj : ∀ p q, L (j p) (j q) ↔ L p.1 q.1 ∧ L p.2 q.2)
  (r a : α) (hr : L r (j (r, r))) (hra : L r a) (hna : ¬ L a r)

/-- `Statement:` the two cells `j (a, r)` and `j (r, a)`. -/
def sqCell : Bool → α
  | false => j (a, r)
  | true => j (r, a)

/-- `Statement:` the node of a word: `[]` to `r`, `b :: l` to `j (sqCell b, sqWord l)`. -/
def sqWord : List Bool → α
  | [] => r
  | b :: l => j (sqCell j r a b, sqWord l)

include hrefl htr hj hr hra in
/-- `Statement:` `r` lies below each cell. -/
theorem root_le_sqCell (b : Bool) : L r (sqCell j r a b) := by
  cases b
  · exact htr _ _ _ hr ((hj _ _).2 ⟨hra, hrefl r⟩)
  · exact htr _ _ _ hr ((hj _ _).2 ⟨hrefl r, hra⟩)

include hrefl htr hj hr hra in
/-- `Statement:` `r` lies below every node. -/
theorem root_le_sqWord : ∀ l, L r (sqWord j r a l)
  | [] => hrefl r
  | b :: l => htr _ _ _ hr ((hj _ _).2
      ⟨root_le_sqCell L hrefl htr j hj r a hr hra b, root_le_sqWord l⟩)

include hrefl hj hna in
/-- `Statement:` the two cells are incomparable: `L` between cells iff the same cell. -/
theorem sqCell_le_iff (b b' : Bool) : L (sqCell j r a b) (sqCell j r a b') ↔ b = b' := by
  cases b <;> cases b'
  · exact ⟨fun _ => rfl, fun _ => hrefl _⟩
  · exact ⟨fun h => absurd ((hj _ _).1 h).1 hna, fun h => by cases h⟩
  · exact ⟨fun h => absurd ((hj _ _).1 h).2 hna, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => hrefl _⟩

include htr hj hr hna in
/-- `Statement:` no cell lies below `r`. -/
theorem sqCell_not_le_root (b : Bool) : ¬ L (sqCell j r a b) r := fun h => by
  cases b
  · exact hna ((hj (a, r) (r, r)).1 (htr _ _ _ h hr)).1
  · exact hna ((hj (r, a) (r, r)).1 (htr _ _ _ h hr)).2

include hrefl htr hj hr hra hna in
/-- `Statement:` `L (sqWord l) (sqWord l')` iff `l` is a prefix of `l'`; both directions. -/
theorem sqWord_le_iff : ∀ l l' : List Bool, L (sqWord j r a l) (sqWord j r a l') ↔ l <+: l'
  | [], l' => ⟨fun _ => List.nil_prefix, fun _ => root_le_sqWord L hrefl htr j hj r a hr hra l'⟩
  | b :: l, [] => by
    refine ⟨fun h => ?_, fun h => absurd (List.prefix_nil.1 h) (List.cons_ne_nil _ _)⟩
    have h' := (hj (sqCell j r a b, sqWord j r a l) (r, r)).1 (htr _ _ _ h hr)
    exact absurd h'.1 (sqCell_not_le_root L htr j hj r a hr hna b)
  | b :: l, b' :: l' => by
    show L (j _) (j _) ↔ _
    rw [hj, sqCell_le_iff L hrefl j hj r a hna, sqWord_le_iff l l', List.cons_prefix_cons]

include hrefl htr j hj a hr hra hna in
/-- `Statement:` a reflexive transitive `L`, a map `j` with `L (j p) (j q) ↔ L p.1 q.1 ∧ L p.2 q.2`,
    a point `r` with `L r (j (r, r))`, and an `a` with `L r a` and not `L a r`, give a map from
    `Bool` words, `[]` to `r`, along which `L` is the prefix order; one way. -/
theorem tree_of_square :
    ∃ f : List Bool → α, f [] = r ∧ ∀ l l', L (f l) (f l') ↔ l <+: l' :=
  ⟨sqWord j r a, rfl, sqWord_le_iff L hrefl htr j hj r a hr hra hna⟩

end Core

/-- `Statement:` if `e : M ≅ M.aprod M`, `r` reaches `e⁻¹ (r, r)`, and `M` is `NonDegenerateAt r`,
    then reachability carries the prefix order on `Bool` words, `[]` at `r`; one way. -/
theorem tree_of_aDoubling {M : Motion α} (e : StrictIso M (M.aprod M)) (r : α)
    (hr : Relation.ReflTransGen M.step r (e.inv.toFun (r, r))) (hnd : M.NonDegenerateAt r) :
    ∃ f : List Bool → α, f [] = r ∧
      ∀ l l', Relation.ReflTransGen M.step (f l) (f l') ↔ l <+: l' :=
  let ⟨a, hra, hna⟩ := hnd
  tree_of_square (Relation.ReflTransGen M.step) (fun _ => .refl) (fun _ _ _ h1 h2 => h1.trans h2)
    e.inv.toFun (fun p q => by
      rw [e.rtg_iff, e.right_inv, e.right_inv]
      exact rtg_gameAdd_iff) r a hr hra hna

/-- `Statement:` the same with `FixedPole e r` in place of the reachability hypothesis at `r`. -/
theorem tree_of_aDoubling_pole {M : Motion α} (e : StrictIso M (M.aprod M)) (r : α)
    (hp : FixedPole e r) (hnd : M.NonDegenerateAt r) :
    ∃ f : List Bool → α, f [] = r ∧
      ∀ l l', Relation.ReflTransGen M.step (f l) (f l') ↔ l <+: l' := by
  have hp' : e.hom.toFun r = (r, r) := hp
  exact tree_of_aDoubling e r (by rw [← hp', e.left_inv]) hnd

/-- `Statement:` the same when `r` reaches every point and some `a` does not reach `r`. -/
theorem tree_of_aDoubling_root {M : Motion α} (e : StrictIso M (M.aprod M)) (r : α)
    (hroot : ∀ x, Relation.ReflTransGen M.step r x) (a : α)
    (hna : ¬ Relation.ReflTransGen M.step a r) :
    ∃ f : List Bool → α, f [] = r ∧
      ∀ l l', Relation.ReflTransGen M.step (f l) (f l') ↔ l <+: l' :=
  tree_of_aDoubling e r (hroot _) ⟨a, hroot a, hna⟩

/-- `Statement:` the same from a strict map `φ : M.aprod M → M` that also reflects reachability;
    one-to-one is not used. -/
theorem tree_of_aDoublingEmb {M : Motion α} (φ : Hom (M.aprod M) M)
    (hrefl : ∀ p q, Relation.ReflTransGen M.step (φ.toFun p) (φ.toFun q) →
      Relation.ReflTransGen (M.aprod M).step p q) (r : α)
    (hr : Relation.ReflTransGen M.step r (φ.toFun (r, r))) (hnd : M.NonDegenerateAt r) :
    ∃ f : List Bool → α, f [] = r ∧
      ∀ l l', Relation.ReflTransGen M.step (f l) (f l') ↔ l <+: l' :=
  let ⟨a, hra, hna⟩ := hnd
  tree_of_square (Relation.ReflTransGen M.step) (fun _ => .refl) (fun _ _ _ h1 h2 => h1.trans h2)
    φ.toFun (fun p q => ⟨fun h => rtg_gameAdd_iff.1 (hrefl p q h),
      fun h => (rtg_gameAdd_iff.2 h).lift φ.toFun (fun _ _ h => φ.map_step h)⟩)
    r a hr hra hna

end TwoCopies

/-- `Statement:` the one-point motion: UP the identity, every step allowed. -/
def unitMotion : Motion Unit := ofTotal id (fun _ => rfl) (fun _ _ => True)

/-- `Statement:` `unitMotion` is isomorphic to its lockstep square. -/
def unitMotionIsoProd : StrictIso unitMotion (unitMotion.prod unitMotion) where
  hom := ⟨fun _ => ((), ()), fun _ => ⟨trivial, trivial⟩, fun _ => by
    show upPair (Part.some ()) (Part.some ()) = _
    rw [upPair_some]; rfl⟩
  inv := ⟨fun _ => (), fun _ => trivial, fun p => by
    show Part.some () = (upPair (Part.some p.1) (Part.some p.2)).map _
    rw [upPair_some, Part.map_some]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Statement:` `unitMotion` is isomorphic to its interleaving square. -/
def unitMotionIsoAProd : StrictIso unitMotion (unitMotion.aprod unitMotion) where
  hom := ⟨fun _ => ((), ()), fun _ => Prod.GameAdd.fst (a₁ := ()) (a₂ := ()) (b := ()) trivial,
    fun _ => by
      show upPair (Part.some ()) (Part.some ()) = _
      rw [upPair_some]; rfl⟩
  inv := ⟨fun _ => (), fun _ => trivial, fun p => by
    show Part.some () = (upPair (Part.some p.1) (Part.some p.2)).map _
    rw [upPair_some, Part.map_some]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Statement:` CONTROL: `unitMotion` meets `Doubling` and `ADoubling` and is not `NonDegenerate`. -/
theorem unit_doubling_degenerate :
    unitMotion.Doubling ∧ unitMotion.ADoubling ∧ ¬ unitMotion.NonDegenerate :=
  ⟨⟨unitMotionIsoProd⟩, ⟨unitMotionIsoAProd⟩, fun ⟨_, _, _, h⟩ => h .refl⟩

/-- `Statement:` CONTROL: the corner of `unitMotion` does not fire. -/
theorem unitMotion_not_corner : ¬ unitMotion.Corner :=
  fun ⟨_, _, _, _, _, _, h⟩ => h rfl

/-- `Statement:` a motion on `Fin 3`: UP sends `1` to `0` and fixes `0` and `2`; steps `0 → 1` and
    `2 → 1`. -/
def fin3Motion : Motion (Fin 3) :=
  ofTotal (fun x => if x = 1 then 0 else x) (by decide)
    (fun a b => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 1))

/-- `Statement:` no motion on `Fin 3` is isomorphic to any motion on `Fin 3 × Fin 3`. -/
theorem fin3_not_strictIso_square {M : Motion (Fin 3)} {N : Motion (Fin 3 × Fin 3)}
    (e : StrictIso M N) : False := by
  have := Fintype.card_congr e.toEquiv
  simp at this

/-- `Statement:` CONTROL: `fin3Motion` loops, climbs and fires the corner, and meets neither
    `Doubling` nor `ADoubling`. -/
theorem fin3_doubling_control : fin3Motion.Loop ∧ fin3Motion.Climb ∧ fin3Motion.Corner ∧
    ¬ fin3Motion.Doubling ∧ ¬ fin3Motion.ADoubling :=
  ⟨⟨0, 1, Part.mem_some_iff.2 (by decide), Or.inl ⟨rfl, rfl⟩, by decide,
      Part.mem_some_iff.2 (by decide)⟩,
    ⟨2, 1, 0, Part.mem_some_iff.2 (by decide), Or.inr ⟨rfl, rfl⟩, Part.mem_some_iff.2 (by decide),
      by decide, by decide⟩,
    ⟨0, 1, 0, Part.mem_some_iff.2 (by decide), Or.inl ⟨rfl, rfl⟩, Part.mem_some_iff.2 (by decide),
      by decide⟩,
    fun ⟨e⟩ => fin3_not_strictIso_square e, fun ⟨e⟩ => fin3_not_strictIso_square e⟩

/-- `Statement:` on a finite carrier with two distinct points no motion meets `ADoublingEmb`. -/
theorem not_aDoublingEmb_of_finite {α : Type u} [Finite α] [Nontrivial α] (M : Motion α) :
    ¬ M.ADoublingEmb := by
  rintro ⟨φ, hφ⟩
  have h := Nat.card_le_card_of_injective _ hφ
  rw [Nat.card_prod] at h
  have h1 := Finite.one_lt_card (α := α)
  nlinarith

/-- `Statement:` CONTROL: `fin3Motion` does not meet `ADoublingEmb`. -/
theorem fin3_not_aDoublingEmb : ¬ fin3Motion.ADoublingEmb :=
  not_aDoublingEmb_of_finite fin3Motion

/-- `Statement:` `1` has two distinct predecessors in `fin3Motion`, `0` and `2`. -/
theorem fin3Motion_fanIn_one : fin3Motion.FanIn 1 :=
  ⟨0, 2, by decide, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

end Motion

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms Motion
#print axioms Motion.IsLanding
#print axioms Motion.UpTotal
#print axioms Motion.Climb
#print axioms Motion.Loop
#print axioms Motion.HasLanding
#print axioms Motion.OverAtLanding
#print axioms Motion.Corner
#print axioms Motion.OverToUndefined
#print axioms reachPreorder
#print axioms BotCovered
#print axioms BotIntervalTwo
#print axioms EveryStepCovered
#print axioms UniqueBotCover
#print axioms Motion.ofTotal
#print axioms Motion.ofTotal_upTotal
#print axioms Motion.not_overToUndefined_of_upTotal
#print axioms Motion.climb_corner
#print axioms Motion.loop_corner
#print axioms Motion.corner_iff_crossing
#print axioms Motion.corner_iff_loop_or_climb
#print axioms Motion.corner_iff_loop_or_climb_classical
#print axioms Motion.not_not_loop_or_climb_of_corner
#print axioms Motion.corner_overAtLanding
#print axioms Motion.corner_step_moves
#print axioms Motion.climb_three
#print axioms unique_succ_covBy
#print axioms botIntervalTwo_botCovered
#print axioms botCovered_botIntervalTwo
#print axioms botCovered_botIntervalTwo_classical
#print axioms wem_of_botCovered_botIntervalTwo
#print axioms everyStepCovered_botCovered
#print axioms Motion.UpStepInvariant
#print axioms Motion.IsRun
#print axioms Motion.StageClosure
#print axioms Motion.up_run_const
#print axioms Motion.stageClosure_of_run
#print axioms Motion.StageClosure.isLanding_of_mem
#print axioms Motion.StageClosure.not_mem_of_mem
#print axioms Motion.StageClosure.unique
#print axioms Motion.RunsClose
#print axioms Motion.RunClosure
#print axioms Motion.runsClose_of_upStepInvariant
#print axioms Motion.RunClosure.stageClosure
#print axioms Motion.RegisteredComputable
#print axioms Motion.RegisteredDecidable
#print axioms Motion.ofOption
#print axioms Motion.registeredDecidable_of_upTotal
#print axioms Motion.ofOption_registeredDecidable
#print axioms Motion.registeredDecidable_of_registeredComputable
#print axioms Motion.registeredDecidable_of_classical
#print axioms Motion.em_of_registeredDecidable
#print axioms Motion.registeredComputable_of_upTotal
#print axioms Motion.ofOption_registeredComputable
#print axioms Motion.SelectedData
#print axioms Motion.SelectedTotal
#print axioms Motion.selectedData_of_selectedTotal
#print axioms Motion.selectedTotal_of_selectedData
#print axioms Motion.selectedTotal_of_classical
#print axioms Motion.em_of_selectedData
#print axioms Motion.selectedTotal_of_fun
#print axioms Motion.selectedTotal_of_option
#print axioms Motion.NoStepAt
#print axioms Motion.SelfOnlyAt
#print axioms Motion.LeavesAt
#print axioms Motion.OverTrichotomy
#print axioms Motion.overTrichotomy_of_option
#print axioms Motion.corner_leavesAt
#print axioms Motion.FanIn
#print axioms Motion.reverse
#print axioms Motion.reverse_up
#print axioms Motion.reverse_reverse
#print axioms Motion.fanIn_iff_reverse
#print axioms Motion.not_fanIn_of_injective
#print axioms Motion.bijOn_sources_sinks
#print axioms Motion.mem_up_self_of_mem_up
#print axioms Motion.not_selfOnlyAt_and_leavesAt
#print axioms Motion.not_climb_of_upStepInvariant
#print axioms Motion.ofFun
#print axioms Motion.selfOnlyAt_ofFun_iff
#print axioms Motion.leavesAt_ofFun_iff
#print axioms Motion.leavesAt_ofFun_not
#print axioms Motion.ofFixedPoints
#print axioms Motion.isLanding_ofFixedPoints_iff
#print axioms Motion.not_corner_of_fun
#print axioms Motion.not_corner_ofFixedPoints
#print axioms Motion.corner_ofTotal_iff
#print axioms Motion.ofPartialFun
#print axioms Motion.noStepAt_ofPartialFun_iff
#print axioms Motion.selfOnlyAt_ofPartialFun_iff
#print axioms Motion.leavesAt_ofPartialFun_iff
#print axioms Motion.Elbow
#print axioms Motion.corner_elbow_of_over_up_over
#print axioms Motion.corner_elbow_of_up_over_up
#print axioms Motion.elbow_reverse_iff
#print axioms Motion.corner_reverse_iff
#print axioms Motion.UpRaises
#print axioms Motion.UpLowers
#print axioms Motion.StepRaises
#print axioms Motion.StepLowers
#print axioms Motion.Agree
#print axioms Motion.Oppose
#print axioms Motion.upRaises_dual
#print axioms Motion.stepRaises_dual
#print axioms Motion.agree_dual
#print axioms Motion.oppose_dual
#print axioms Motion.upRaises_reverse
#print axioms Motion.upLowers_reverse
#print axioms Motion.stepRaises_reverse
#print axioms Motion.agree_dual_reverse_iff
#print axioms Motion.not_loop_of_agree
#print axioms Motion.selfOnlyAt_of_step_self
#print axioms Motion.eq_of_step_le_of_stepRaises
#print axioms Motion.eq_bot_of_step_to_bot
#print axioms Motion.eq_bot_of_step_from_bot
#print axioms Motion.not_exists_involution_reverses_lt
#print axioms Motion.reverse_ofFun_of_injective
#print axioms Motion.eq_of_step_to_isEmpty
#print axioms Motion.eq_of_step_to_ofFun_iff_iterate
#print axioms Motion.rank_add_one_le_of_transGen
#print axioms Motion.rank_eq_top_of_cycle
#print axioms Motion.eq_of_step_self_of_rank
#print axioms Motion.not_cycle_of_nat_rank
#print axioms Motion.selfOnlyAt_ofFun_lfp
#print axioms Motion.not_monotone_of_forall_leavesAt
#print axioms Motion.semiconj_iff_exists_relHom
#print axioms Motion.isEmpty_relHom_of_step_self
#print axioms Motion.selfOnlyAt_relHom
#print axioms Motion.stepRaises_iff_of_dual
#print axioms Motion.upRaises_iff_of_dual
#print axioms Motion.eq_of_step_from_of_stepLowers
#print axioms Motion.eq_of_step_from_of_stepRaises
#print axioms Motion.UpClosed
#print axioms Motion.StepClosed
#print axioms Motion.restrict
#print axioms Motion.mem_restrict_up
#print axioms Motion.restrict_isLanding_iff
#print axioms Motion.restrict_step_iff
#print axioms Motion.restrict_step_complete
#print axioms Motion.restrictVal
#print axioms Motion.restrictVal_up
#print axioms Motion.restrictInclusion
#print axioms Motion.restrictInclusion_up
#print axioms Motion.upClosed_Ici
#print axioms Motion.stepClosed_Ici
#print axioms Motion.restrict_stepRaises_Ici
#print axioms Motion.subsingleton_of_isEmpty
#print axioms isBot_and_isTop_iff
#print axioms inter_subset_of_mem_lowerBounds_upperBounds
#print axioms eq_of_antitone_involutive_isBot
#print axioms eq_of_antitone_involutive_isTop
#print axioms withBot_bot_isBot_and_isTop_iff
#print axioms withTop_top_isBot_and_isTop_iff
#print axioms botCovered_withBot_iff
#print axioms botCovered_withTop_iff
#print axioms isEmpty_orderBot_and_orderTop
#print axioms Motion.Arrives
#print axioms Motion.reflTransGen_of_arrives
#print axioms Motion.exists_run_eq_of_arrives
#print axioms Motion.arrives_ofFun_iff
#print axioms Motion.iterate_of_reflTransGen_ofFun
#print axioms Motion.arrives_ofFun_iff_reflTransGen
#print axioms Motion.eq_of_reflTransGen_of_noEntry
#print axioms Motion.not_noEntry_of_arrives
#print axioms Motion.noEntry_ofFun_iff_arrives
#print axioms Motion.eq_of_noEntry_of_forall_arrives
#print axioms Motion.acc_of_arrives
#print axioms Motion.arrives_of_acc
#print axioms Motion.arrives_of_forall_run
#print axioms Motion.arrives_iff_forall_run
#print axioms Motion.reach_and_stay_iff
#print axioms Motion.not_arrives_of_stageClosure
#print axioms Motion.reverse_ofFun_subsingleton_iff
#print axioms Motion.reverse_ofFun_total_iff
#print axioms Motion.not_fanIn_ofFun_iff_injective
#print axioms Motion.reverse_ofFun_isFun_iff_bijective
#print axioms Motion.exists_fanIn_ofFun_of_not_injective
#print axioms Motion.not_noEntry_of_fanIn
#print axioms Motion.fanIn_ofFun_of_arrives
#print axioms Motion.eq_of_arrives_ofFun_of_injective
#print axioms Motion.selfOnlyAt_or_step_self_and_leavesAt
#print axioms Motion.not_step_self_and_leavesAt_of_subsingleton
#print axioms Motion.two_successors_of_step_self_and_leavesAt
#print axioms Motion.not_step_self_and_leavesAt_ofFun
#print axioms Motion.eq_of_reflTransGen_of_selfOnlyAt
#print axioms Motion.run_const_of_selfOnlyAt
#print axioms Motion.rank_eq_top_of_reflTransGen_selfOnlyAt
#print axioms Motion.not_acc_of_cycle
#print axioms Motion.acc_of_reflTransGen
#print axioms Motion.not_acc_iff_reaches_cycle
#print axioms Motion.em_of_not_acc_iff_reaches_cycle
#print axioms Motion.acc_of_rank_ne_top
#print axioms Motion.rank_eq_top_of_not_acc
#print axioms Motion.accHeight
#print axioms Motion.accHeight_ne_top_iff
#print axioms Motion.accHeight_drops
#print axioms Motion.forall_rank_eq_top_iff_not_acc
#print axioms Motion.fixed_iff_of_relIso
#print axioms PoleEnds
#print axioms poleEnds_unique
#print axioms poleEnds_of_dual
#print axioms poleEnds_dual
#print axioms poleEnds_dual_cells
#print axioms ends_ne_iff_nontrivial
#print axioms Motion.Closed
#print axioms Motion.closedSublattice
#print axioms Motion.closed_inf_sup
#print axioms Motion.closed_inf_sSup
#print axioms Motion.closed_compl
#print axioms Motion.isCompl_closed
#print axioms Motion.ofFun_involutive_symm
#print axioms Motion.oneWay
#print axioms Motion.oneWay_closed_true
#print axioms Motion.oneWay_not_complemented
#print axioms Motion.oneWay_closed_iff
#print axioms Motion.restrictInclusion_refl
#print axioms Motion.restrictInclusion_trans
#print axioms Motion.instLE
#print axioms Motion.instPartialOrder
#print axioms Motion.leHom
#print axioms Motion.isLanding_iff_of_le
#print axioms Motion.noEntry_anti
#print axioms Motion.noExit_anti
#print axioms Motion.noStepAt_anti
#print axioms Motion.leavesAt_mono
#print axioms Motion.fanIn_mono
#print axioms Motion.corner_mono
#print axioms Motion.climb_mono
#print axioms Motion.reverse_le_iff
#print axioms PoleEndsInhabited
#print axioms poleEndsInhabited_unique
#print axioms poleEndsInhabited_dual
#print axioms poleEndsInhabited_of_end
#print axioms Motion.arrives_of_reflTransGen_of_det
#print axioms Motion.noEntry_iff_noReach
#print axioms Motion.StepCompat
#print axioms Motion.quot
#print axioms Motion.quotHom
#print axioms Motion.quot_step_mk_iff
#print axioms Motion.quot_selfOnlyAt_mk_iff
#print axioms Motion.stepCompat_ofFun
#print axioms Motion.quot_ofFun_step_iff
#print axioms Motion.UpCompat
#print axioms Motion.upCompat_map_eq
#print axioms Motion.quotUp
#print axioms Motion.mem_quotUp_up_mk_iff
#print axioms Motion.isLanding_quotUp_mk_iff
#print axioms Motion.isLanding_quotUp_mk
#print axioms Motion.quotUp_step
#print axioms Motion.upCompat_of_up_eq_some
#print axioms Motion.quotUp_eq_quot
#print axioms Motion.upCompat_ofTotal
#print axioms Motion.em_of_corner_loop_or_climb
#print axioms Motion.em_of_dne_corner
#print axioms Motion.corner_of_not_not_classical
#print axioms everyStepCovered_of_finite
#print axioms botCovered_of_finite
#print axioms Motion.three_of_not_runClose
#print axioms Motion.four_of_not_runClose
#print axioms Motion.em_of_three_of_not_runClose
#print axioms Motion.lpo_of_selectedTotal_nat_boolStep
#print axioms Motion.lpo_of_trichotomy_nat_boolStep
#print axioms Motion.exists_fanIn_bool
#print axioms Motion.mp_of_exists_fanIn_nat
#print axioms Motion.UpLax
#print axioms Motion.UpStrict
#print axioms Motion.StepBack
#print axioms Motion.Hom
#print axioms Motion.LaxHom
#print axioms Motion.upLax_iff_le
#print axioms Motion.upStrict_upLax
#print axioms Motion.upStrict_iff
#print axioms Motion.upStrict_of_upLax_of_upTotal
#print axioms Motion.Hom.toLax
#print axioms Motion.LaxHom.toHomOfUpTotal
#print axioms Motion.Hom.id
#print axioms Motion.Hom.comp
#print axioms Motion.Hom.id_comp
#print axioms Motion.Hom.comp_id
#print axioms Motion.Hom.comp_assoc
#print axioms Motion.LaxHom.id
#print axioms Motion.LaxHom.comp
#print axioms Motion.Hom.toLax_comp
#print axioms Motion.Hom.reverse
#print axioms Motion.Hom.reverse_reverse
#print axioms Motion.Hom.reverse_comp
#print axioms Motion.ofRelHomIdUp
#print axioms Motion.semiconj_iff_exists_hom
#print axioms Motion.stepBack_ofFun
#print axioms Motion.LaxHom.isLanding
#print axioms Motion.LaxHom.hasLanding
#print axioms Motion.LaxHom.overAtLanding
#print axioms Motion.LaxHom.upTotal
#print axioms Motion.LaxHom.corner
#print axioms Motion.LaxHom.loop
#print axioms Motion.LaxHom.climb
#print axioms Motion.LaxHom.elbow
#print axioms Motion.LaxHom.leavesAt
#print axioms Motion.LaxHom.fanIn
#print axioms Motion.LaxHom.noStepAt_of_image
#print axioms Motion.LaxHom.noStepAt
#print axioms Motion.LaxHom.selfOnlyAt
#print axioms Motion.LaxHom.leavesAt_of_image
#print axioms Motion.LaxHom.selfOnlyAt_of_image
#print axioms Motion.LaxHom.arrives
#print axioms Motion.Hom.upTotal_of
#print axioms Motion.Hom.isLanding_of_image
#print axioms Motion.structMap
#print axioms Motion.toCoalgebra
#print axioms Motion.motionEquiv
#print axioms Motion.coalgHom_iff
#print axioms Motion.idem_of_surj
#print axioms Motion.idem_of_inj
#print axioms Motion.Hom.upCompat_ker
#print axioms Motion.Hom.stepCompat_ker
#print axioms Motion.mkHom
#print axioms Motion.mkHom_stepBack
#print axioms Motion.mkHom_surjective
#print axioms Motion.isLanding_ofTotal_iff
#print axioms Motion.upCompat_ker_up
#print axioms Motion.collapse_all_landings
#print axioms Motion.collapseEquiv
#print axioms Motion.collapseEquiv_mk
#print axioms Motion.Hom.upTotal_iff
#print axioms Motion.Hom.hasLanding_iff
#print axioms Motion.LaxHom.noStepAt_iff
#print axioms Motion.Hom.corner_of_image
#print axioms Motion.Hom.climb_of_image
#print axioms Motion.quot_leavesAt_iff
#print axioms Motion.leavesAt_of_quot
#print axioms Motion.stepCompat_ker_of_injective
#print axioms Motion.dom_factor
#print axioms Motion.registeredDecidable_of_factor
#print axioms Motion.upCompat_ker_dom
#print axioms IsWeakPullback
#print axioms PreservesWeakPullbacks
#print axioms PreservesWeakPullbacksElementwise
#print axioms PreservesWeakPullbacks.elementwise
#print axioms PreservesWeakPullbacksElementwise.preserves
#print axioms PreservesWeakPullbacksElementwise.part
#print axioms PreservesWeakPullbacksElementwise.set
#print axioms PreservesWeakPullbacksElementwise.prod
#print axioms PreservesWeakPullbacksElementwise.partSet
#print axioms Motion.IsBisim
#print axioms Motion.isBisim_iff
#print axioms Motion.isBisim_iff_coalgHom
#print axioms Motion.isBisim_eq
#print axioms Motion.isBisim_flip
#print axioms Motion.isBisim_comp
#print axioms Motion.Bisimilar
#print axioms Motion.bisimilar_equivalence
#print axioms Motion.isBisim_bisimilar
#print axioms Motion.isBisim_of_compat
#print axioms Motion.isBisim_ker
#print axioms Motion.isBisim_ker_coalgHom
#print axioms Motion.isBisim_preimage
#print axioms NInf
#print axioms NInf.ofNat
#print axioms NInf.infty
#print axioms NInf.ext
#print axioms NInf.true_le
#print axioms NInf.false_ge
#print axioms NInf.eq_ofNat_of_false
#print axioms NInf.eq_infty_of_ne_ofNat
#print axioms NInf.ofNat_ne_infty
#print axioms NInf.epsSeq
#print axioms NInf.eps
#print axioms NInf.eps_ofNat_val
#print axioms NInf.eps_spec
#print axioms NInf.omniscient
#print axioms NInf.detSeq
#print axioms NInf.det
#print axioms NInf.detSeq_true
#print axioms NInf.detSeq_false
#print axioms NInf.det_eq_infty_iff
#print axioms NInf.bool_bne_eq_false_iff
#print axioms NInf.eq_iff_all_bne_false
#print axioms NInf.ofOption
#print axioms NInf.succ
#print axioms NInf.succ_infty
#print axioms NInf.succ_ofNat
#print axioms NInf.infty_of_succ_eq_infty
#print axioms NInf.exists_ne_infty_eq_false_or
#print axioms NInf.separated
#print axioms NInf.not_not_exists_ofNat
#print axioms NInf.isAt
#print axioms NInf.isAt_iff
#print axioms NInf.hmap
#print axioms NInf.hmap_ofNat_of_true
#print axioms NInf.hmap_ofNat_of_false
#print axioms NInf.hmap_ofNat_ne
#print axioms NInf.hmap_ne_of_ne_infty
#print axioms NInf.exists_hmap_eq
#print axioms Motion.overTrichotomy_ninf_of_isolating
#print axioms Motion.overTrichotomy_ninf_boolStep
#print axioms Motion.selectedTotal_ninf_boolStep
#print axioms Motion.lpo_of_trichotomy_option_boolStep
#print axioms Motion.overTrichotomy_option_boolStep_of_lpo
#print axioms Motion.lpo_of_selectedTotal_option_boolStep
#print axioms NInf.wlpo_of_isolating_infty
#print axioms NInf.isolating_infty_iff
#print axioms NInf.eqOr_of_wlpo
#print axioms NInf.wlpo_of_eqOr_infty
#print axioms NInf.wlpo_iff_eqOr
#print axioms Motion.wlpo_of_selfOnlyAt_infty
#print axioms Motion.wlpo_or_leavesAt_infty
#print axioms WLPOData
#print axioms NInf.decEq_of_wlpoData
#print axioms NInf.wlpoData_of_decEq
#print axioms NInf.decEq_of_wlpo_uc
#print axioms NInf.decEq_classical
#print axioms NInf.decEq_of_isolating_infty
#print axioms NInf.isolating_infty_of_decEq
#print axioms NInf.wlpo_of_tag
#print axioms NInf.toPart
#print axioms NInf.mem_toPart_iff
#print axioms NInf.toPart_injective
#print axioms NInf.toPart_ofOption
#print axioms NInf.lpo_of_exactTag
#print axioms NInf.em_of_partToNInf
#print axioms NInf.toComp
#print axioms NInf.ofComp
#print axioms NInf.ninfEquivComp
#print axioms NInf.toComp_infty
#print axioms NInf.toComp_succ
#print axioms Motion.LoopAt
#print axioms Motion.loop_iff_exists_loopAt
#print axioms LPOData
#print axioms NInf.ofNat_injective
#print axioms NInf.ofOption_injective
#print axioms NInf.density
#print axioms NInf.not_not_mem_range_ofOption
#print axioms NInf.rightInverse_of_leftInverse
#print axioms NInf.leftInverse_iff_rightInverse
#print axioms NInf.lpo_of_rightInverse
#print axioms NInf.lpo_of_leftInverse
#print axioms NInf.surjective_ofOption_iff
#print axioms NInf.ofLPOData
#print axioms NInf.rightInverse_ofLPOData
#print axioms NInf.equivOptionOfLPOData
#print axioms NInf.equivOptionClassical
#print axioms NInf.TaggedOrLimit
#print axioms NInf.toLimit
#print axioms NInf.toLimit_idem
#print axioms NInf.returnStep
#print axioms NInf.returnMotion
#print axioms Motion.loopAt_returnMotion_iff
#print axioms Motion.loopAt_all_iff_rightInverse
#print axioms Motion.loopAt_image_iff_leftInverse
#print axioms Motion.loopAt_image_iff_loopAt_all
#print axioms Motion.lpo_of_loopAt_image
#print axioms NInf.wlpo_of_discrete_tag
#print axioms NInf.RosPart
#print axioms NInf.toRos
#print axioms NInf.lpo_of_toRos_surjective
#print axioms NInf.toRos_surjective_of_lpo
#print axioms NInf.toRos_surjective_iff
#print axioms NInf.AllRosolini
#print axioms NInf.allRosolini_of_em
#print axioms NInf.em_of_allRosolini_lpo
#print axioms NInf.rosIncl_surjective_iff
#print axioms Motion.wem_of_selectedTotal_propStep
#print axioms Motion.em_of_trichotomy_propStep
#print axioms Motion.trichotomy_of_em
#print axioms PinnedLimit
#print axioms PinnedLimitUnique
#print axioms PinnedLimitAbove
#print axioms PinnedLimit.toAbove
#print axioms pinnedLimitAbove_iff_of_bot
#print axioms pinnedLimit_iff_closure_omega
#print axioms not_pinnedLimitAbove_of_finite
#print axioms not_pinnedLimit_of_finite
#print axioms not_pinnedLimitAbove_of_minimal
#print axioms not_pinnedLimit_of_fixed_floor
#print axioms pinnedLimitUnique_transport
#print axioms NInf.instPartialOrder
#print axioms NInf.le_def
#print axioms NInf.instOrderBot
#print axioms NInf.instOrderTop
#print axioms NInf.bot_eq
#print axioms NInf.top_eq
#print axioms NInf.ofNat_le_iff
#print axioms NInf.le_succ
#print axioms NInf.eq_infty_of_succ_le
#print axioms NInf.succ_fixed_iff
#print axioms NInf.isLUB_range_ofNat
#print axioms NInf.infty_not_mem_range_ofNat
#print axioms NInf.pinnedLimitUnique_succ
#print axioms NInf.eq_or_eq_of_between
#print axioms NInf.ofNat_covBy
#print axioms NInf.everyStepCovered
#print axioms NInf.not_covBy_infty
#print axioms NInf.isSuccLimit_infty
#print axioms NInf.covered_limit_searchable
#print axioms NInf.wlpo_of_iso
#print axioms NInf.iso_ofNat
#print axioms NInf.lpo_of_iso
#print axioms NInf.lpoData_of_iso
#print axioms NInf.isoOfLPOData
#print axioms NInf.ofWithTop
#print axioms NInf.ofWithTop_strictMono
#print axioms NInf.orderIsoWithTopClassical
#print axioms pinnedLimitUnique_withTop

#print axioms NInf.instBoundedOrder
#print axioms NInf.tape_le_iff
#print axioms NInf.detSeq_eq_true_iff
#print axioms NInf.tape_bot_le
#print axioms NInf.mathlib_bot_le_tape
#print axioms NInf.det_antitone
#print axioms NInf.det_poles
#print axioms NInf.negS
#print axioms NInf.det_negS
#print axioms NInf.negS_antitone
#print axioms NInf.le_det_iff
#print axioms NInf.det_gc
#print axioms NInf.det_gi
#print axioms NInf.detHom
#print axioms NInf.no_lower_adjoint
#print axioms NInf.det_fire
#print axioms NInf.det_not_injective
#print axioms NInf.exactS
#print axioms NInf.det_exactS
#print axioms NInf.exactS_not_mono
#print axioms NInf.naiveS
#print axioms NInf.naiveS_fails
#print axioms NInf.const0_fails
#print axioms NInf.constInf_fails
#print axioms NInf.firstBitWait
#print axioms NInf.head_also_poles
#print axioms NInf.nat_no_top
#print axioms NInf.no_nat_wait
#print axioms NInf.det_bot_pinnedLimitUnique
#print axioms Motion.upPair
#print axioms Motion.mem_upPair
#print axioms Motion.upPair_some
#print axioms Motion.prod
#print axioms Motion.aprod
#print axioms Motion.prodFstLax
#print axioms Motion.prodSndLax
#print axioms Motion.pairHom
#print axioms Motion.pairLax
#print axioms Motion.pair_unique
#print axioms Motion.prod_fst_upStrict
#print axioms Motion.prodFstHom
#print axioms Motion.partBool
#print axioms Motion.prod_fst_not_upStrict
#print axioms Motion.prod_fst_stepBack
#print axioms Motion.prod_fst_not_coalgHom
#print axioms Motion.aprod_fst_not_step
#print axioms Motion.StrictIso
#print axioms Motion.StrictIso.toEquiv
#print axioms Motion.StrictIso.stepBack_hom
#print axioms Motion.StrictIso.stepBack_inv
#print axioms Motion.Hom.toCoalgHom
#print axioms Motion.ofCoalgHom
#print axioms Motion.ofCoalgHom_stepBack
#print axioms Motion.StrictIso.toCoalgIso
#print axioms Motion.StrictIso.toCoalgIso_hom_f
#print axioms Motion.StrictIso.ofCoalgIso
#print axioms Motion.StrictIso.equivCoalgIso
#print axioms Motion.nonempty_strictIso_iff
#print axioms Motion.Doubling
#print axioms Motion.ADoubling
#print axioms Motion.ADoublingEmb
#print axioms Motion.FixedPole
#print axioms Motion.NonDegenerateAt
#print axioms Motion.NonDegenerate
#print axioms Motion.aDoublingEmb_of_aDoubling
#print axioms Motion.rtg_gameAdd_iff
#print axioms Motion.StrictIso.rtg_iff
#print axioms Motion.sqCell
#print axioms Motion.sqWord
#print axioms Motion.root_le_sqCell
#print axioms Motion.root_le_sqWord
#print axioms Motion.sqCell_le_iff
#print axioms Motion.sqCell_not_le_root
#print axioms Motion.sqWord_le_iff
#print axioms Motion.tree_of_square
#print axioms Motion.tree_of_aDoubling
#print axioms Motion.tree_of_aDoubling_pole
#print axioms Motion.tree_of_aDoubling_root
#print axioms Motion.tree_of_aDoublingEmb
#print axioms Motion.unitMotion
#print axioms Motion.unitMotionIsoProd
#print axioms Motion.unitMotionIsoAProd
#print axioms Motion.unit_doubling_degenerate
#print axioms Motion.unitMotion_not_corner
#print axioms Motion.fin3Motion
#print axioms Motion.fin3_not_strictIso_square
#print axioms Motion.fin3_doubling_control
#print axioms Motion.not_aDoublingEmb_of_finite
#print axioms Motion.fin3_not_aDoublingEmb
#print axioms Motion.fin3Motion_fanIn_one
#print axioms Omniscient
#print axioms Searchable
#print axioms PointwiseSearchable
#print axioms OmniscientAway
#print axioms BoolStepTrichotomy
#print axioms BoolStepSelected
#print axioms boolStepTrichotomy_iff_omniscientAway
#print axioms omniscient_of_omniscientAway
#print axioms omniscient_of_boolStepTrichotomy
#print axioms boolStepTrichotomy_of_omniscient
#print axioms boolStepTrichotomy_of_subsingleton
#print axioms em_of_boolStepTrichotomy_imp_omniscient
#print axioms em_of_omniscient_imp_boolStepTrichotomy
#print axioms boolStepSelected_of_searchable
#print axioms pointwiseSearchable_of_boolStepSelected
#print axioms pointwiseSearchable_iff_omniscient
#print axioms boolStepSelected_empty_not_searchable
#print axioms omniscient_option_iff

end PurityCheck
