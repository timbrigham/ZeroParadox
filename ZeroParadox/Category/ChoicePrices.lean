import ZeroParadox.Category.ChoicePerCarrier
import Mathlib.Data.Set.Function
import Mathlib.Tactic

/-!
# What the choice index's cases cost: a logical principle, a function existence principle, or both

## Engineer's Take

There's obviously math that doesn't require choice at all. It's just when it's required.. this is
exactly what it means. I just honestly feel like if we can truly get all of this organized fully,
we're going to see things that otherwise aren't visible..

---

## Formal Overview (AI-assisted)

Equivalences for cases and rows of `ZeroParadox/Category/ChoiceCannotBe.lean` §§ III and IV, over types in `Type`.
The table, the prior art and what is open: `ZeroParadox/Category/ChoicePrices.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.ChoicePrices

open PerCarrier
open scoped InitialSeg

/-! ## § I. Function existence principles, under their standard names -/

/-- `Statement:` unique choice at every type (functional relation reification, `ucAt_iff_frr`). -/
def UniqueChoice : Prop := ∀ β : Type, UCAt β

/-- `Statement:` functional relation reification on well-ordered domains: a total functional relation whose
domain carries a well-order contains a function. -/
def FRRWellOrdered : Prop :=
  ∀ (α : Type) (r : α → α → Prop) [IsWellOrder α r] (β : Type), FRR α β

/-- `Statement:` relational choice: a total relation contains a total functional relation
(`RelationalChoice_on` in Rocq's `theories/Logic/ChoiceFacts.v`, at every pair of types). -/
def RelationalChoice : Prop :=
  ∀ (α β : Type) (R : α → β → Prop), (∀ a, ∃ b, R a b) →
    ∃ S : α → β → Prop, (∀ a b, S a b → R a b) ∧ ∀ a, ∃! b, S a b

/-- `Statement:` unique choice gives its restriction to well-ordered domains. The converse is not proved here,
and neither is that it fails. -/
theorem frrWellOrdered_of_uniqueChoice (h : UniqueChoice) : FRRWellOrdered :=
  fun α _ _ β => (ucAt_iff_frr β).1 (h β) α

-- Statement: where a price is a conjunction, a hypothesis that is one conjunct leaves the other.
example (P A B : Prop) (h : P ↔ A ∧ B) (a : A) : P ↔ B := h.trans ⟨And.right, fun b => ⟨a, b⟩⟩

/-! ## § II. Case 1: comparability of well-orders -/

/-- `Statement:` any two well-orders on a `Type` are comparable by an initial-segment embedding. -/
def WellOrdersComparable : Prop :=
  ∀ (α β : Type) (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r] [IsWellOrder β s],
    Nonempty (r ≼i s) ∨ Nonempty (s ≼i r)

-- Statement: it is the hypothesis of case 1's reduction, and it holds classically.
example (h : WellOrdersComparable) : ExcludedMiddle := em_of_wellOrder_comparable h
example : WellOrdersComparable := comparable_of_classical

section Graph
variable {α β : Type} (r : α → α → Prop) (R : α → β → Prop)

/-- `Statement:` the graph of `R`, ordered by first coordinate, with a top point `none`. -/
def graphTop : Option {p : α × β // R p.1 p.2} → Option {p : α × β // R p.1 p.2} → Prop
  | some p, some q => r p.1.1 q.1.1
  | some _, none => True
  | none, _ => False

/-- `Statement:` for a well-order `r` and a total functional `R`, `graphTop r R` is a well-order. -/
theorem graphTop_isWellOrder [IsWellOrder α r] (hR : ∀ a, ∃! b, R a b) :
    IsWellOrder (Option {p : α × β // R p.1 p.2}) (graphTop r R) := by
  have hs : ∀ (a : α) (p : {p : α × β // R p.1 p.2}), p.1.1 = a → Acc (graphTop r R) (some p) := by
    intro a
    induction (IsWellOrder.wf : WellFounded r).apply a with
    | intro x _ ih =>
      intro p hp
      refine ⟨_, fun q hq => ?_⟩
      cases q with
      | none => exact hq.elim
      | some q => exact ih q.1.1 (hp ▸ hq) q rfl
  exact
  { wf := ⟨fun x => by
      cases x with
      | some p => exact hs _ p rfl
      | none =>
        refine ⟨_, fun q hq => ?_⟩
        cases q with
        | none => exact hq.elim
        | some q => exact hs _ q rfl⟩
    trichotomous := fun a b hab hba => by
      cases a with
      | none => cases b with
        | none => rfl
        | some q => exact (hba trivial).elim
      | some p => cases b with
        | none => exact (hab trivial).elim
        | some q =>
          have e : p.1.1 = q.1.1 := Std.Trichotomous.trichotomous (r := r) _ _ hab hba
          obtain ⟨⟨i, j⟩, hp⟩ := p
          obtain ⟨⟨i', j'⟩, hq⟩ := q
          cases (show i = i' from e)
          cases (hR i).unique hp hq
          rfl }

variable {r R}

/-- `Statement:` for a well-order `r` and a total functional `R`, no initial-segment embedding of
`graphTop r R` in `r`. -/
theorem graphTop_not_le [IsWellOrder α r] (hR : ∀ a, ∃! b, R a b) (f : graphTop r R ≼i r) : False := by
  have key : ∀ (a : α) (p : {p : α × β // R p.1 p.2}), p.1.1 = a → f (some p) = a := by
    intro a
    induction (IsWellOrder.wf : WellFounded r).apply a with
    | intro x _ ih =>
      rintro p rfl
      refine Std.Trichotomous.trichotomous (r := r) _ _ (fun hlt => ?_) (fun hgt => ?_)
      · obtain ⟨j, hj, -⟩ := hR (f (some p))
        have e := Option.some_inj.1 (f.injective (ih _ hlt ⟨(f (some p), j), hj⟩ rfl))
        have e2 : f (some p) = p.1.1 := congrArg (fun q => q.1.1) e
        exact wf_irrefl _ (e2 ▸ hlt)
      · obtain ⟨q, hq⟩ := f.mem_range_of_rel hgt
        have hlt : graphTop r R q (some p) := f.map_rel_iff.1 (by
          show r (f q) (f (some p)); rw [hq]; exact hgt)
        cases q with
        | none => exact hlt
        | some q =>
          have hlt' : r q.1.1 p.1.1 := hlt
          have e : q.1.1 = p.1.1 := (ih _ hlt q rfl).symm.trans hq
          rw [e] at hlt'
          exact wf_irrefl _ hlt'
  obtain ⟨j, hj, -⟩ := hR (f none)
  cases f.injective (key _ ⟨(f none, j), hj⟩ rfl)

/-- `Statement:` for a well-order `r` and a total functional `R`, an initial-segment embedding of `r` in
`graphTop r R` gives a function contained in `R`. -/
theorem exists_fun_of_le_graphTop [IsWellOrder α r] (hR : ∀ a, ∃! b, R a b) (f : r ≼i graphTop r R) :
    ∃ g : α → β, ∀ a, R a (g a) := by
  have := graphTop_isWellOrder r R hR
  have key : ∀ a, ∃ p : {p : α × β // R p.1 p.2}, f a = some p ∧ p.1.1 = a := by
    intro a
    induction (IsWellOrder.wf : WellFounded r).apply a with
    | intro x _ ih =>
      obtain ⟨j, hj, -⟩ := hR x
      refine ⟨⟨(x, j), hj⟩, ?_, rfl⟩
      refine Std.Trichotomous.trichotomous (r := graphTop r R) _ _ (fun hlt => ?_) (fun hgt => ?_)
      · cases hq : f x with
        | none => rw [hq] at hlt; exact hlt
        | some q =>
          rw [hq] at hlt
          obtain ⟨p', hp', e'⟩ := ih q.1.1 hlt
          have : p' = q := by
            obtain ⟨⟨a, b⟩, hab⟩ := p'
            obtain ⟨⟨c, d⟩, hcd⟩ := q
            cases (show a = c from e')
            cases (hR a).unique hab hcd
            rfl
          have e2 : q.1.1 = x := f.injective (hp'.trans ((congrArg some this).trans hq.symm))
          exact wf_irrefl _ (show r x x from e2 ▸ hlt)
      · obtain ⟨k, hk⟩ := f.mem_range_of_rel hgt
        have hlt : r k x := f.map_rel_iff.1 (by
          show graphTop r R (f k) (f x); rw [hk]; exact hgt)
        obtain ⟨p', hp', e'⟩ := ih k hlt
        have e3 : x = k := by rw [← e', Option.some_inj.1 (hp'.symm.trans hk)]
        rw [← e3] at hlt
        exact wf_irrefl _ hlt
  have hs : ∀ a, (f a).isSome := fun a => by obtain ⟨p, hp, _⟩ := key a; rw [hp]; rfl
  refine ⟨fun a => ((f a).get (hs a)).1.2, fun a => ?_⟩
  obtain ⟨p, hp, e⟩ := key a
  have : (f a).get (hs a) = p := Option.some_injective _ (by rw [Option.some_get]; exact hp)
  show R a ((f a).get (hs a)).1.2
  rw [this]
  have := p.2
  rwa [e] at this

end Graph

/-- `Statement:` comparability of well-orders gives functional relation reification on well-ordered domains. -/
theorem frrWellOrdered_of_comparable (H : WellOrdersComparable) : FRRWellOrdered := fun α r _ _ R hR =>
  haveI := graphTop_isWellOrder r R hR
  (H _ α (graphTop r R) r).elim (fun ⟨f⟩ => (graphTop_not_le hR f).elim)
    fun ⟨f⟩ => exists_fun_of_le_graphTop hR f

section Match
variable {α β : Type} (r : α → α → Prop) (s : β → β → Prop)

/-- `Statement:` every point below `x` is `S`-related to one below `y`, and conversely. -/
def BackForth (S : α → β → Prop) (x : α) (y : β) : Prop :=
  (∀ x', r x' x → ∃ y', s y' y ∧ S x' y') ∧ (∀ y', s y' y → ∃ x', r x' x ∧ S x' y')

/-- `Statement:` `a` and `b` are related by some relation that is `BackForth` at each of its pairs. -/
def SameRank (a : α) (b : β) : Prop :=
  ∃ S : α → β → Prop, S a b ∧ ∀ x y, S x y → BackForth r s S x y

variable {r s}

/-- `Statement:` `SameRank` is `BackForth` at each of its pairs. -/
theorem SameRank.backForth {a : α} {b : β} (h : SameRank r s a b) : BackForth r s (SameRank r s) a b := by
  obtain ⟨S, hab, hS⟩ := h
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := (hS _ _ hab).1 x hx; exact ⟨y, hy, S, hxy, hS⟩
  · obtain ⟨x, hx, hxy⟩ := (hS _ _ hab).2 y hy; exact ⟨x, hx, S, hxy, hS⟩

/-- `Statement:` and it holds at every pair where it is `BackForth`. -/
theorem sameRank_of_backForth {a : α} {b : β} (h : BackForth r s (SameRank r s) a b) :
    SameRank r s a b := by
  have up : ∀ x y, BackForth r s (SameRank r s) x y →
      BackForth r s (fun x y => SameRank r s x y ∨ (x = a ∧ y = b)) x y := fun x y hb =>
    ⟨fun x' hx => (hb.1 x' hx).imp fun _ hh => ⟨hh.1, Or.inl hh.2⟩,
     fun y' hy => (hb.2 y' hy).imp fun _ hh => ⟨hh.1, Or.inl hh.2⟩⟩
  refine ⟨fun x y => SameRank r s x y ∨ (x = a ∧ y = b), Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro x y (hxy | ⟨rfl, rfl⟩)
  · exact up _ _ hxy.backForth
  · exact up _ _ h

/-- `Statement:` `SameRank` is symmetric. -/
theorem SameRank.symm {a : α} {b : β} (h : SameRank r s a b) : SameRank s r b a := by
  obtain ⟨S, hab, hS⟩ := h
  exact ⟨fun y x => S x y, hab, fun y x hxy => ⟨(hS _ _ hxy).2, (hS _ _ hxy).1⟩⟩

/-- `Statement:` between well-orders `SameRank` is functional. -/
theorem SameRank.unique [IsWellOrder α r] [IsWellOrder β s] (a : α) :
    ∀ b b', SameRank r s a b → SameRank r s a b' → b = b' := by
  induction (IsWellOrder.wf : WellFounded r).apply a with
  | intro a _ ih =>
    have no : ∀ b b', SameRank r s a b → SameRank r s a b' → ¬ s b b' := fun b b' h h' hlt => by
      obtain ⟨a1, ha1, h1⟩ := h'.backForth.2 b hlt
      obtain ⟨b1, hb1, h2⟩ := h.backForth.1 a1 ha1
      exact wf_irrefl b ((ih a1 ha1 b1 b h2 h1) ▸ hb1)
    exact fun b b' h h' => Std.Trichotomous.trichotomous (r := s) _ _ (no b b' h h') (no b' b h' h)

/-- `Statement:` between well-orders, a function contained in `SameRank` is an initial-segment embedding. -/
theorem le_of_sameRank_fun [IsWellOrder α r] [IsWellOrder β s] (f : α → β)
    (hf : ∀ a, SameRank r s a (f a)) : Nonempty (r ≼i s) := by
  have inj : ∀ a a' b, SameRank r s a b → SameRank r s a' b → a = a' := fun a a' b h h' =>
    SameRank.unique b a a' h.symm h'.symm
  refine ⟨⟨⟨⟨f, fun a a' e => inj a a' (f a') (e ▸ hf a) (hf a')⟩,
    fun {a a'} => ⟨fun h => ?_, fun h => ?_⟩⟩, fun a b hb => ?_⟩⟩
  · obtain ⟨a1, h1, h2⟩ := (hf a').backForth.2 (f a) h
    exact (inj _ _ _ h2 (hf a)) ▸ h1
  · obtain ⟨b1, h1, h2⟩ := (hf a').backForth.1 a h
    have e : b1 = f a := SameRank.unique a _ _ h2 (hf a)
    show s (f a) (f a')
    rw [← e]; exact h1
  · obtain ⟨a1, _, h2⟩ := (hf a).backForth.2 b hb
    exact ⟨a1, SameRank.unique a1 _ _ (hf a1) h2⟩

/-- `Statement:` under excluded middle a predicate on a well-order that does not hold everywhere has a least failure. -/
theorem exists_least_failure (em : ExcludedMiddle) [IsWellOrder α r] (P : α → Prop) (h : ¬ ∀ a, P a) :
    ∃ a, ¬ P a ∧ ∀ a', r a' a → P a' := by
  rcases em (∃ a, ¬ P a ∧ ∀ a', r a' a → P a') with h1 | h1
  · exact h1
  · refine absurd (fun a => ?_) h
    induction (IsWellOrder.wf : WellFounded r).apply a with
    | intro a _ ih => exact (em (P a)).elim id fun hn => absurd ⟨a, hn, ih⟩ h1

/-- `Statement:` excluded middle alone compares two well-orders by a RELATION: `SameRank` is total on one side
or on the other. -/
theorem sameRank_total_of_em (em : ExcludedMiddle) [IsWellOrder α r] [IsWellOrder β s] :
    (∀ a, ∃ b, SameRank r s a b) ∨ ∀ b, ∃ a, SameRank r s a b := by
  rcases em (∀ a, ∃ b, SameRank r s a b) with h1 | h1
  · exact Or.inl h1
  refine Or.inr ((em _).elim id fun h2 => ?_)
  exfalso
  obtain ⟨a, ha, ha'⟩ := exists_least_failure (r := r) em _ h1
  obtain ⟨b, hb, hb'⟩ := exists_least_failure (r := s) em _ h2
  refine ha ⟨b, sameRank_of_backForth ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨y, hy⟩ := ha' x hx
    refine ⟨y, (em (s y b)).elim id fun n1 => (em (s b y)).elim (fun h3 => ?_) fun n2 => ?_, hy⟩
    · obtain ⟨x', _, h4⟩ := hy.backForth.2 b h3; exact absurd ⟨x', h4⟩ hb
    · exact absurd ⟨x, (Std.Trichotomous.trichotomous (r := s) _ _ n1 n2) ▸ hy⟩ hb
  · obtain ⟨x, hx⟩ := hb' y hy
    refine ⟨x, (em (r x a)).elim id fun n1 => (em (r a x)).elim (fun h3 => ?_) fun n2 => ?_, hx⟩
    · obtain ⟨y', _, h4⟩ := hx.backForth.1 a h3; exact absurd ⟨y', h4⟩ ha
    · exact absurd ⟨y, (Std.Trichotomous.trichotomous (r := r) _ _ n1 n2) ▸ hx⟩ ha

end Match

/-- `Statement:` excluded middle and functional relation reification on well-ordered domains give comparability
of well-orders. -/
theorem comparable_of_em_of_frrWellOrdered (em : ExcludedMiddle) (h : FRRWellOrdered) :
    WellOrdersComparable := by
  intro α β r s _ _
  rcases sameRank_total_of_em (r := r) (s := s) em with h1 | h1
  · obtain ⟨f, hf⟩ := h α r β (SameRank r s) fun a => (h1 a).elim fun b hb =>
      ⟨b, hb, fun b' hb' => SameRank.unique a _ _ hb' hb⟩
    exact Or.inl (le_of_sameRank_fun f hf)
  · obtain ⟨f, hf⟩ := h β s α (SameRank s r) fun b => (h1 b).elim fun a ha =>
      ⟨a, ha.symm, fun a' ha' => SameRank.unique b _ _ ha' ha.symm⟩
    exact Or.inr (le_of_sameRank_fun f hf)

/-- `Statement:` comparability of well-orders iff excluded middle and functional relation reification on
well-ordered domains. -/
theorem comparable_iff : WellOrdersComparable ↔ ExcludedMiddle ∧ FRRWellOrdered :=
  ⟨fun H => ⟨em_of_wellOrder_comparable H, frrWellOrdered_of_comparable H⟩,
   fun h => comparable_of_em_of_frrWellOrdered h.1 h.2⟩

-- Statement: given unique choice at every type, comparability of well-orders is excluded middle.
example (uc : UniqueChoice) : WellOrdersComparable ↔ ExcludedMiddle :=
  comparable_iff.trans ⟨And.left, fun em => ⟨em, frrWellOrdered_of_uniqueChoice uc⟩⟩

-- Statement: "excluded middle gives comparability of well-orders" iff "excluded middle gives functional
-- relation reification on well-ordered domains". Neither side is proved or refuted here.
example : (ExcludedMiddle → WellOrdersComparable) ↔ (ExcludedMiddle → FRRWellOrdered) :=
  ⟨fun h em => (comparable_iff.1 (h em)).2, fun h em => comparable_iff.2 ⟨em, h em⟩⟩

-- Statement: "excluded middle gives unique choice" would give both. The converse is not proved here.
example (h : ExcludedMiddle → UniqueChoice) : ExcludedMiddle → WellOrdersComparable :=
  fun em => comparable_iff.2 ⟨em, frrWellOrdered_of_uniqueChoice (h em)⟩

/-- `Statement:` "`SameRank` is total on one side or on the other", over every two well-orders on a `Type`, iff
excluded middle. -/
theorem sameRank_total_all_iff_em :
    (∀ (α β : Type) (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r] [IsWellOrder β s],
      (∀ a, ∃ b, SameRank r s a b) ∨ ∀ b, ∃ a, SameRank r s a b) ↔ ExcludedMiddle := by
  refine ⟨fun H => comparablePt_iff_em.1 fun α r _ => (comparable_pt_carrier_iff r).2 ?_,
    fun em _ _ _ _ _ _ => sameRank_total_of_em em⟩
  have mn : ∀ a b, SameRank r (@emptyRelation Pt) a b → ∀ x, ¬ r x a := fun a b h x hx =>
    (h.backForth.1 x hx).elim fun _ h1 => h1.1
  rcases H α Pt r emptyRelation with h | h
  · exact Or.inl fun x y => Std.Trichotomous.trichotomous (r := r) x y
      ((h y).elim fun b hb => mn y b hb x) ((h x).elim fun b hb => mn x b hb y)
  · exact Or.inr ((h PUnit.unit).imp fun a ha => mn a _ ha)

/-! ## § III. Case 5: Zermelo choice is relational choice together with unique choice -/

/-- `Statement:` relational choice iff on every `β` some relation has exactly one value inside each inhabited
predicate. -/
theorem relationalChoice_iff_predicates : RelationalChoice ↔
    ∀ β : Type, ∃ C : (β → Prop) → β → Prop, ∀ P : β → Prop, (∃ b, P b) → ∃! b, C P b ∧ P b := by
  constructor
  · intro h β
    obtain ⟨T, hT, hu⟩ := h {P : β → Prop // ∃ b, P b} β (fun P b => P.1 b) fun P => P.2
    refine ⟨fun P b => ∃ hP : ∃ b, P b, T ⟨P, hP⟩ b, fun P hP => ?_⟩
    obtain ⟨b, hb, hb'⟩ := hu ⟨P, hP⟩
    exact ⟨b, ⟨⟨hP, hb⟩, hT _ _ hb⟩, fun y hy => hb' y hy.1.2⟩
  · intro h α β R hR
    obtain ⟨C, hC⟩ := h β
    exact ⟨fun a b => C (R a) b ∧ R a b, fun _ _ h => h.2, fun a => hC (R a) (hR a)⟩

-- Statement: on each `β`, the predicate form is equivalent to the form in which the chosen value is unique among
-- all values of the relation, which at `Bool` is the conclusion of Rocq's `AC_bool_subset_to_bool`.
example (β : Type) :
    (∃ C : (β → Prop) → β → Prop, ∀ P : β → Prop, (∃ b, P b) → ∃! b, C P b ∧ P b) ↔
      ∃ R : (β → Prop) → β → Prop, ∀ P : β → Prop, (∃ b, P b) →
        ∃ b, P b ∧ R P b ∧ ∀ b', R P b' → b = b' :=
  ⟨fun ⟨C, h⟩ => ⟨fun P b => C P b ∧ P b, fun P hP => (h P hP).elim fun b hb hu =>
      ⟨b, hb.2, hb, fun b' h' => (hu b' h').symm⟩⟩,
   fun ⟨R, h⟩ => ⟨R, fun P hP => (h P hP).elim fun b ⟨hP, hR, hu⟩ =>
      ⟨b, ⟨hR, hP⟩, fun b' h' => (hu b' h'.1).symm⟩⟩⟩

/-- `Statement:` `ZermeloAC` iff relational choice and unique choice. -/
theorem zermeloAC_iff_relationalChoice_and_uniqueChoice :
    ZermeloAC ↔ RelationalChoice ∧ UniqueChoice := by
  constructor
  · intro h
    refine ⟨relationalChoice_iff_predicates.2 fun β => ?_, fun β => ucAt_of_zermeloAt (h β)⟩
    obtain ⟨c⟩ := h β
    exact ⟨fun P b => ∃ hP : ∃ b, P b, b = (c P hP).1, fun P hP =>
      ⟨(c P hP).1, ⟨⟨hP, rfl⟩, (c P hP).2⟩, fun y hy => hy.1.elim fun _ e => e⟩⟩
  · rintro ⟨h, hu⟩ β
    obtain ⟨C, hC⟩ := relationalChoice_iff_predicates.1 h β
    obtain ⟨u⟩ := hu β
    exact ⟨fun P hP => ⟨(u _ (hC P hP)).1, (u _ (hC P hP)).2.2⟩⟩

/-- `Statement:` relational choice gives excluded middle. -/
theorem em_of_relationalChoice (h : RelationalChoice) : ExcludedMiddle := by
  intro p
  obtain ⟨C, hC⟩ := relationalChoice_iff_predicates.1 h Bool
  obtain ⟨a, ⟨hCa, ha⟩, -⟩ := hC (fun b => b = true ∨ p) ⟨true, Or.inl rfl⟩
  obtain ⟨b, ⟨hCb, hb⟩, -⟩ := hC (fun b => b = false ∨ p) ⟨false, Or.inl rfl⟩
  rcases ha with ha | hp
  · rcases hb with hb | hp
    · refine Or.inr fun hp => ?_
      have e : (fun b => b = true ∨ p) = (fun b => b = false ∨ p) :=
        funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
      have hC' : C (fun b => b = true ∨ p) b := by rw [e]; exact hCb
      have := (hC (fun b => b = true ∨ p) ⟨true, Or.inl rfl⟩).unique ⟨hCa, Or.inr hp⟩ ⟨hC', Or.inr hp⟩
      rw [ha, hb] at this; cases this
    · exact Or.inl hp
  · exact Or.inl hp

-- Statement: given unique choice at every type, case 5 is relational choice.
example (uc : UniqueChoice) : (∀ (β : Type) (M : Motion β), M.SelectedData) ↔ RelationalChoice :=
  selectedData_all_iff_zermeloAC.trans
    (zermeloAC_iff_relationalChoice_and_uniqueChoice.trans ⟨And.left, fun h => ⟨h, uc⟩⟩)

/-- `Statement:` "every function restricts to a bijection from some subset onto its image", over every pair of
types and every starting set, iff relational choice. -/
theorem exists_subset_bijOn_all_iff_relationalChoice :
    (∀ (α β : Type) (s : Set α) (f : α → β), ∃ s' ⊆ s, Set.BijOn f s' (f '' s)) ↔ RelationalChoice := by
  constructor
  · intro h
    refine relationalChoice_iff_predicates.2 fun β => ?_
    obtain ⟨t, hts, -, hinj, hsurj⟩ := h ((β → Prop) × β) (β → Prop) {p | p.1 p.2} Prod.fst
    refine ⟨fun P b => (P, b) ∈ t, fun P ⟨x, hx⟩ => ?_⟩
    obtain ⟨⟨Q, z⟩, hq, hQP⟩ := hsurj ⟨(P, x), hx, rfl⟩
    cases (show Q = P from hQP)
    exact ⟨z, ⟨hq, hts hq⟩, fun y hy => congrArg Prod.snd (hinj hy.1 hq rfl)⟩
  · intro h α β s f
    obtain ⟨C, hC⟩ := relationalChoice_iff_predicates.1 h α
    let F : β → α → Prop := fun y x => x ∈ s ∧ f x = y
    refine ⟨{x | x ∈ s ∧ C (F (f x)) x}, fun x hx => hx.1, fun x hx => ⟨x, hx.1, rfl⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      have hy2 : C (F (f x)) y := by
        have := hy.2
        rw [← hxy] at this
        exact this
      exact (hC (F (f x)) ⟨x, hx.1, rfl⟩).unique ⟨hx.2, hx.1, rfl⟩ ⟨hy2, hy.1, hxy.symm⟩
    · rintro y ⟨x, hx, hxy⟩
      obtain ⟨z, ⟨hCz, hz⟩, -⟩ := hC (F y) ⟨x, hx, hxy⟩
      refine ⟨z, ⟨hz.1, ?_⟩, hz.2⟩
      show C (F (f z)) z
      rw [show f z = y from hz.2]
      exact hCz

-- Statement: the left side is Mathlib's `Set.exists_subset_bijOn`.
example : ∀ (α β : Type) (s : Set α) (f : α → β), ∃ s' ⊆ s, Set.BijOn f s' (f '' s) :=
  fun _ _ s f => Set.exists_subset_bijOn s f

/-! ## § IV. Converses for two rows of the index's § IV without a number -/

/-- `Statement:` "a corner gives a loop or a climb" on every motion on every type iff excluded middle. -/
theorem corner_loop_or_climb_all_iff_em :
    (∀ (β : Type) (M : Motion β), M.Corner → M.Loop ∨ M.Climb) ↔ ExcludedMiddle :=
  ⟨Motion.em_of_corner_loop_or_climb, fun em _ M hc =>
    (em (M.Loop ∨ M.Climb)).elim id fun h => absurd h (M.not_not_loop_or_climb_of_corner hc)⟩

/-- `Statement:` "if `g` is not one-to-one, some point has fan-in", for every `g : ℕ → ℕ`, iff Markov's
principle. -/
theorem exists_fanIn_nat_iff_mp :
    (∀ g : ℕ → ℕ, ¬ Function.Injective g → ∃ y, (Motion.ofFun g).FanIn y) ↔ MarkovPrinciple := by
  refine ⟨Motion.mp_of_exists_fanIn_nat, fun mp g hg => ?_⟩
  let P : ℕ → Prop := fun n => ∃ a, a < n ∧ ∃ b, b < n ∧ a ≠ b ∧ g a = g b
  have dP : DecidablePred P := fun n =>
    inferInstanceAs (Decidable (∃ a, a < n ∧ ∃ b, b < n ∧ a ≠ b ∧ g a = g b))
  obtain ⟨n, hn⟩ : ∃ n, @decide (P n) (dP n) = true := mp _ fun hn => hg fun a b hab => by
    cases Nat.decEq a b with
    | isTrue e => exact e
    | isFalse hne =>
      exact absurd ⟨a + b + 1, @decide_eq_true (P (a + b + 1)) (dP _)
        ⟨a, by omega, b, by omega, hne, hab⟩⟩ hn
  obtain ⟨a, _, b, _, hne, hab⟩ := @of_decide_eq_true (P n) (dP n) hn
  exact ⟨g a, a, b, hne, rfl, hab⟩

/-- `Statement:` the same, for every self-map of every type, iff excluded middle. -/
theorem exists_fanIn_all_iff_em :
    (∀ (α : Type) (g : α → α), ¬ Function.Injective g → ∃ y, (Motion.ofFun g).FanIn y) ↔
      ExcludedMiddle := by
  constructor
  · intro H
    refine em_of_dne fun q hnn => ?_
    let S : Setoid Bool := ⟨fun a b => a = b ∨ q, fun _ => Or.inl rfl, fun h => h.imp Eq.symm id,
      fun h1 h2 => h1.elim (fun e => e ▸ h2) Or.inr⟩
    let g : (Quotient S × ℕ) ⊕ Bool → (Quotient S × ℕ) ⊕ Bool := fun x => match x with
      | .inl (c, n) => .inl (c, n + 1)
      | .inr b => .inl (Quotient.mk S b, 0)
    have hg : ¬ Function.Injective g := fun hi => hnn fun hq => by
      have : (Sum.inr true : (Quotient S × ℕ) ⊕ Bool) = Sum.inr false := hi (by
        show Sum.inl (Quotient.mk S true, 0) = Sum.inl (Quotient.mk S false, 0)
        rw [Quotient.sound (show S.r true false from Or.inr hq)])
      cases this
    obtain ⟨y, a, b, hab, ha, hb⟩ := H _ g hg
    have e : g a = g b := (show y = g a from ha).symm.trans (show y = g b from hb)
    rcases a with ⟨c, n⟩ | a <;> rcases b with ⟨d, m⟩ | b
    · injection e with e; injection e with e1 e2; injection e2 with e2
      subst e1; subst e2; exact absurd rfl hab
    · injection e with e; injection e with e1 e2; cases e2
    · injection e with e; injection e with e1 e2; cases e2
    · injection e with e; injection e with e1 e2
      rcases Quotient.exact e1 with h | h
      · subst h; exact absurd rfl hab
      · exact h
  · intro em α g hg
    rcases em (∃ y, (Motion.ofFun g).FanIn y) with h | h
    · exact h
    · exact absurd (fun a b hab => (em (a = b)).elim id fun hne =>
        absurd ⟨g b, a, b, hne, hab.symm, rfl⟩ h) hg

/-! ## § V. Case 2 given excluded middle, isomorphisms of `NInf` with `WithTop ℕ`, and types that are not finite -/

-- Statement: given excluded middle, unique choice into `Bool` gives case 2. No converse is proved.
example (em : ExcludedMiddle) (uc : UCAt Bool) : ∀ β : Type, FPF β :=
  uc.elim fun u => (fixedPointFree_all_iff_wem_of_uniqueChoice u).2 (wem_of_excludedMiddle em)

/-- `Statement:` unique choice into `Bool` restricted to one question on decided tapes: on the tapes `r` for
which "`r` is `true` somewhere" is decided, some function to `Bool` is the answer. -/
def DecidedSearchChoice : Prop :=
  ∃ f : {r : ℕ → Bool // (∃ n, r n = true) ∨ ∀ n, r n = false} → Bool,
    ∀ r, f r = true ↔ ∃ n, r.1 n = true

/-- `Statement:` unique choice into `Bool` gives `DecidedSearchChoice`. -/
theorem decidedSearchChoice_of_uniqueChoice : UCAt Bool → DecidedSearchChoice := fun ⟨u⟩ =>
  let d := fun r : {r : ℕ → Bool // (∃ n, r n = true) ∨ ∀ n, r n = false} =>
    dtdOfUCBool u (∃ n, r.1 n = true) (r.2.imp id fun ha ⟨n, hn⟩ => by rw [ha n] at hn; cases hn)
  ⟨fun r => @decide _ (d r), fun r => @decide_eq_true_iff _ (d r)⟩

section
-- The choice-free `≤` on `WithTop ℕ`, as in the statements of `NInf.lpo_of_iso` and `NInf.isoOfLPOData`.
attribute [local instance high] WithTop.instLE

/-- `Statement:` an order isomorphism `NInf ≃o WithTop ℕ` exists iff the limited principle of omniscience and
`DecidedSearchChoice`. -/
theorem nonempty_nInf_iso_iff : Nonempty (NInf ≃o WithTop ℕ) ↔ LPO ∧ DecidedSearchChoice := by
  constructor
  · rintro ⟨e⟩
    refine ⟨NInf.lpo_of_iso e, fun r => match NInf.lpoData_of_iso e r.1 with
      | .inl _ => true
      | .inr _ => false, fun r => ?_⟩
    dsimp only
    split
    · next h _ => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h _ => exact ⟨fun hf => Bool.noConfusion hf, fun ⟨n, hn⟩ => by rw [h n] at hn; cases hn⟩
  · rintro ⟨hl, f, hf⟩
    refine ⟨NInf.isoOfLPOData fun r => match h : f ⟨r, hl r⟩ with
      | true => .inl ((hf _).1 h)
      | false => .inr fun n => ?_⟩
    cases hn : r n
    · rfl
    · exact absurd ((hf ⟨r, hl r⟩).2 ⟨n, hn⟩) (by rw [h]; decide)

-- Statement: given excluded middle the price is `DecidedSearchChoice`; given unique choice into `Bool`, LPO.
example (em : ExcludedMiddle) : Nonempty (NInf ≃o WithTop ℕ) ↔ DecidedSearchChoice :=
  nonempty_nInf_iso_iff.trans ⟨And.right, fun h => ⟨lpo_of_excludedMiddle em, h⟩⟩
example (uc : UCAt Bool) : Nonempty (NInf ≃o WithTop ℕ) ↔ LPO :=
  nonempty_nInf_iso_iff.trans ⟨And.left, fun h => ⟨h, decidedSearchChoice_of_uniqueChoice uc⟩⟩
end

/-- `Statement:` "every type that is not finite has a point" iff excluded middle. -/
theorem nonempty_of_not_finite_all_iff_em : (∀ α : Type, ¬ Finite α → Nonempty α) ↔ ExcludedMiddle := by
  constructor
  · refine fun h => em_of_dne fun p hnn => ?_
    obtain ⟨⟨_, hp⟩⟩ := h {_n : ℕ // p} fun hf => hnn fun hp => by
      cases hf with | @intro n e =>
      obtain ⟨i, j, hij, -, he⟩ :=
        natPigeonhole n (fun i => (e ⟨i, hp⟩).val) fun i _ => (e ⟨i, hp⟩).isLt
      have : i = j := congrArg Subtype.val (e.injective (Fin.ext he))
      omega
    exact hp
  · intro em α hα
    exact (em (Nonempty α)).elim id fun hn => absurd (Finite.intro (α := α) (n := 0)
      ⟨fun a => absurd ⟨a⟩ hn, fun i => i.elim0, fun a => absurd ⟨a⟩ hn, fun i => i.elim0⟩) hα

-- Statement: CONTROL: with "infinite" said as "ℕ maps in one-to-one", a point is there with no hypothesis.
example (α : Type) (h : ∃ f : ℕ → α, Function.Injective f) : Nonempty α := h.elim fun f _ => ⟨f 0⟩

/-! ## § VI. One instance under double negation -/

/-- `Statement:` case 6 at one graph, under `¬¬`. -/
theorem notNot_loopDeadEnds_same {n : ℕ} (A : MemGraph n) :
    ¬¬ MemGraph.Same A.loopDeadEnds MemGraph.omegaLoop := fun h =>
  dn_forall_fin n _ (fun a => not_not_em (HasMember A a)) fun hd =>
    h (loopDeadEnds_same_omegaLoop_of_decidedMember A hd)

/-- `Statement:` case 7 at one step function and one state, under `¬¬`. -/
theorem notNot_machine_trichotomy (σ : Type) (f : σ → Option σ) (s : σ) :
    ¬¬ (f s = none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s) := fun h => by
  cases hf : f s with
  | none => exact h (Or.inl hf)
  | some s' => exact not_not_em (s' = s) fun e => h (e.elim
      (fun e => Or.inr (Or.inl (show f s = some s by rw [hf, e]))) fun e => Or.inr (Or.inr ⟨s', hf, e⟩))

/-- `Statement:` case 8's `exists_startBit_iff` at one tape, under `¬¬`. -/
theorem notNot_startBit (w : ℕ → Bool) : ¬¬ S1 w := fun h =>
  not_not_em (∃ n, w n = true) fun d =>
    h ((startBit_tape_iff w).2 fun hnn => d.elim id fun hn => absurd hn hnn)

/-- `Statement:` case 9 at one motion, sequence and index, under `¬¬`. -/
theorem notNot_three_of_not_runClose (α : Type) (M : Motion α) (s : ℕ → α)
    (hint : ∀ n, ¬ M.IsLanding (s n)) (n : ℕ) (hne : M.up (s n) ≠ M.up (s 0)) :
    ¬¬ ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c := fun h => by
  have hab : s n ≠ s 0 := fun e => hne (e ▸ rfl)
  have nl : ∀ {x y : α}, y ∈ M.up x → ¬ M.IsLanding x → y ≠ x :=
    fun hy hx e => hx (e ▸ M.up_idem _ _ hy)
  have h1 : ¬ (M.up (s n)).Dom := fun h1 => h ⟨s n, s 0, (M.up (s n)).get h1, hab,
    fun e => hint 0 (e ▸ M.up_idem _ _ (Part.get_mem h1)), (nl (Part.get_mem h1) (hint n)).symm⟩
  have h0 : ¬ (M.up (s 0)).Dom := fun h0 => h ⟨s n, s 0, (M.up (s 0)).get h0, hab,
    (nl (Part.get_mem h0) (hint 0)).symm, fun e => hint n (e ▸ M.up_idem _ _ (Part.get_mem h0))⟩
  exact hne ((Part.eq_none_iff'.2 h1).trans (Part.eq_none_iff'.2 h0).symm)

/-- `Statement:` case 10 at one graph, under `¬¬`. -/
theorem notNot_flipLoops_flipLoops {n : ℕ} (A : MemGraph n) : ¬¬ A.flipLoops.flipLoops = A := fun h =>
  dn_forall_fin n _ (fun b => not_not_em (SoleSelf A b)) fun hd =>
    h (flipLoops_flipLoops_of_decidedSoleSelf A hd)

/-- `Statement:` case 11 at one relation on a finite carrier and one point, under `¬¬`. -/
theorem notNot_not_acc_iff_cycle {α : Type} [Finite α] (r : α → α → Prop) (a : α) : ¬¬ S11 r a := fun h =>
  not_not_em (CycleBelow r a) fun d =>
    h ((s11_iff_stable r a).2 fun hnn => d.elim id fun hn => absurd hn hnn)

/-- `Statement:` case 12 at one map and one invariant set, under `¬¬`. -/
theorem notNot_orbit_dichotomy {X : Type} {s : X → X} (hs : Function.Injective s) {p : X}
    (hper : ∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) {S : Set X} (hS : ∀ x ∈ S, s x ∈ S) :
    ¬¬ (S.Subsingleton ∨ S.Infinite) := fun h =>
  not_not_em S.Subsingleton fun d => h ((orbit_dichotomy_iff_decided hs hper hS).2 d)

/-- `Statement:` case 13 at one order and one point, under `¬¬`. -/
theorem notNot_bot_or_top {β : Type} [PartialOrder β] [BoundedOrder β] (h : (⊥ : β) ⋖ ⊤) (x : β) :
    ¬¬ (x = ⊥ ∨ x = ⊤) := fun hn =>
  not_not_em (x = ⊥) fun d => not_not_em (x = ⊤) fun e =>
    hn (d.elim Or.inl fun h1 => e.elim Or.inr fun h2 => absurd ⟨h1, h2⟩ (bot_covBy_top_no_middle h x))

/-- `Statement:` case 3 at `Prop`, under `¬¬`, iff `¬¬` of excluded middle. -/
theorem notNot_cutPiece_prop_iff : ¬¬ CutPiece Prop ↔ ¬¬ ExcludedMiddle :=
  ⟨fun h hn => h fun hc => (cutPiece_prop_iff.1 hc).2 hn,
   fun h hn => h fun em => hn (cutPiece_prop_iff.2 ⟨wem_of_excludedMiddle em, fun k => k em⟩)⟩

/-- `Statement:` case 13's conclusion at `Prop` for all points at once, under `¬¬`, iff `¬¬` of excluded
middle. -/
theorem notNot_two_points_prop_iff : ¬¬ (∀ x : Prop, x = False ∨ x = True) ↔ ¬¬ ExcludedMiddle :=
  not_congr (not_congr
    ⟨fun h p => (h p).elim (fun e => Or.inr fun hp => (e ▸ hp : False)) fun e => Or.inl (e ▸ trivial),
     fun em p => (em p).elim (fun h => Or.inr (eq_true h)) fun h => Or.inl (eq_false h)⟩)

/-- `Statement:` case 4 at one motion on `Prop`, under `¬¬`, iff `¬¬` of the choice fragment. -/
theorem notNot_registeredDecidable_prop_iff :
    ¬¬ (predMotion (fun p : Prop => p)).RegisteredDecidable ↔ ¬¬ ChoiceFragment :=
  not_congr (not_congr ((Iff.rfl : _ ↔ DecAll).trans cf_iff_decAll.symm))

end ZeroParadox.ChoicePrices

section PurityCheck
open ZeroParadox.ChoicePrices

#print axioms UniqueChoice
#print axioms FRRWellOrdered
#print axioms RelationalChoice
#print axioms frrWellOrdered_of_uniqueChoice
#print axioms WellOrdersComparable
#print axioms graphTop
#print axioms graphTop_isWellOrder
#print axioms graphTop_not_le
#print axioms exists_fun_of_le_graphTop
#print axioms frrWellOrdered_of_comparable
#print axioms BackForth
#print axioms SameRank
#print axioms SameRank.backForth
#print axioms sameRank_of_backForth
#print axioms SameRank.symm
#print axioms SameRank.unique
#print axioms le_of_sameRank_fun
#print axioms exists_least_failure
#print axioms sameRank_total_of_em
#print axioms comparable_of_em_of_frrWellOrdered
#print axioms comparable_iff
#print axioms sameRank_total_all_iff_em
#print axioms relationalChoice_iff_predicates
#print axioms zermeloAC_iff_relationalChoice_and_uniqueChoice
#print axioms em_of_relationalChoice
#print axioms exists_subset_bijOn_all_iff_relationalChoice
#print axioms corner_loop_or_climb_all_iff_em
#print axioms exists_fanIn_nat_iff_mp
#print axioms exists_fanIn_all_iff_em
#print axioms DecidedSearchChoice
#print axioms decidedSearchChoice_of_uniqueChoice
#print axioms nonempty_nInf_iso_iff
#print axioms nonempty_of_not_finite_all_iff_em
#print axioms notNot_loopDeadEnds_same
#print axioms notNot_machine_trichotomy
#print axioms notNot_startBit
#print axioms notNot_three_of_not_runClose
#print axioms notNot_flipLoops_flipLoops
#print axioms notNot_not_acc_iff_cycle
#print axioms notNot_orbit_dichotomy
#print axioms notNot_bot_or_top
#print axioms notNot_cutPiece_prop_iff
#print axioms notNot_two_points_prop_iff
#print axioms notNot_registeredDecidable_prop_iff

end PurityCheck
