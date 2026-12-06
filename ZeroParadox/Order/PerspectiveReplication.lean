-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): readings of DA-3-C1 as predicates on a partial order with a least element (cardinal shrink of up-sets; no order-copy of the carrier in an up-set), with finite, ℕ, Ordinal and two infinite-lattice witnesses. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.Snap
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-!
# Position replication: when an up-set holds an order-copy of the whole carrier (DA-3-C1)

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
Two readings of DA-3-C1 as PREDICATES for explicit hypotheses, `AccessShrinks` and
`NoPositionReplicates`; neither holds on every carrier (`not_noPositionReplicates_nat`). Prior art and
carriers: `ZeroParadox/Order/PerspectiveReplication.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Cardinal

/-! ### § I. The predicates -/

/-- `Statement:` every point other than ⊥ of `α` has an up-set of cardinality strictly below `#α`. -/
def AccessShrinks (α : Type*) [PartialOrder α] [OrderBot α] : Prop :=
  ∀ p : α, p ≠ ⊥ → #(Set.Ici p) < #α

/-- `Statement:` no point other than ⊥ of `α` has an up-set admitting an order embedding of `α`. -/
def NoPositionReplicates (α : Type*) [PartialOrder α] [OrderBot α] : Prop :=
  ∀ p : α, p ≠ ⊥ → IsEmpty (α ↪o Set.Ici p)

/-- `Statement:` in ZP-A's induced order (`zpSemilatticeSup`), `da3_accessibleCardinality p` is the
cardinality of `Set.Ici p`. -/
theorem da3_accessibleCardinality_eq_mk_Ici {L : Type*} [ZPSemilattice L] (p : L) :
    da3_accessibleCardinality p = #(@Set.Ici L (zpSemilatticeSup L).toPreorder p) :=
  rfl

/-- `Statement:` one way: `AccessShrinks α` gives `NoPositionReplicates α`. -/
theorem noPositionReplicates_of_accessShrinks {α : Type*} [PartialOrder α] [OrderBot α]
    (h : AccessShrinks α) : NoPositionReplicates α := fun p hp =>
  ⟨fun f => lt_irrefl _ (lt_of_le_of_lt (Cardinal.mk_le_of_injective f.injective) (h p hp))⟩

/-- `Statement:` every finite partial order with a least element satisfies `AccessShrinks`. -/
theorem accessShrinks_of_finite (α : Type*) [PartialOrder α] [OrderBot α] [Finite α] :
    AccessShrinks α := by
  intro p hp
  have hss : Set.Ici p ⊂ (Set.univ : Set α) :=
    Set.ssubset_univ_iff.2 fun h => hp (le_bot_iff.1 (show (⊥ : α) ∈ Set.Ici p by rw [h]; trivial))
  have hlt := Set.Finite.card_lt_card Set.finite_univ hss
  rw [← Cardinal.mk_univ (α := α), ← Nat.cast_card, ← Nat.cast_card (α := (Set.univ : Set α))]
  exact_mod_cast hlt

/-- `Statement:` every finite partial order with a least element satisfies `NoPositionReplicates`. -/
theorem noPositionReplicates_of_finite (α : Type*) [PartialOrder α] [OrderBot α] [Finite α] :
    NoPositionReplicates α :=
  noPositionReplicates_of_accessShrinks (accessShrinks_of_finite α)

/-! ### § II. ℕ and `Ordinal` -/

/-- `Statement:` for every `n : ℕ`, `a ↦ n + a` is an order isomorphism `ℕ ≃o Set.Ici n`. -/
def natIciIso (n : ℕ) : ℕ ≃o Set.Ici n where
  toFun a := ⟨n + a, Nat.le_add_right n a⟩
  invFun x := x.1 - n
  left_inv a := Nat.add_sub_cancel_left n a
  right_inv x := Subtype.ext (Nat.add_sub_cancel' x.2)
  map_rel_iff' := fun {a b} => show n + a ≤ n + b ↔ a ≤ b from Nat.add_le_add_iff_left

/-- `Statement:` ℕ fails `NoPositionReplicates`. -/
theorem not_noPositionReplicates_nat : ¬ NoPositionReplicates ℕ := fun h =>
  (h 1 one_ne_zero).false (natIciIso 1).toOrderEmbedding

/-- `Statement:` ℕ fails `AccessShrinks`. -/
theorem not_accessShrinks_nat : ¬ AccessShrinks ℕ := fun h =>
  not_noPositionReplicates_nat (noPositionReplicates_of_accessShrinks h)

/-- `Statement:` for every ordinal `o`, `a ↦ o + a` is an order isomorphism `Ordinal ≃o Set.Ici o`. -/
noncomputable def ordinalIciIso (o : Ordinal.{u}) : Ordinal.{u} ≃o Set.Ici o where
  toFun a := ⟨o + a, show o ≤ o + a from le_self_add⟩
  invFun x := x.1 - o
  left_inv a := by simp
  right_inv x := Subtype.ext (Ordinal.add_sub_cancel_of_le x.2)
  map_rel_iff' := fun {a b} => show o + a ≤ o + b ↔ a ≤ b from add_le_add_iff_left o

/-- `Statement:` `Ordinal` fails `NoPositionReplicates`. -/
theorem not_noPositionReplicates_ordinal : ¬ NoPositionReplicates Ordinal.{u} := fun h =>
  (h 1 one_ne_zero).false (ordinalIciIso 1).toOrderEmbedding

/-- `Statement:` `Ordinal` fails `AccessShrinks`. -/
theorem not_accessShrinks_ordinal : ¬ AccessShrinks Ordinal.{u} := fun h =>
  not_noPositionReplicates_ordinal (noPositionReplicates_of_accessShrinks h)

/-! ### § III. `MOmega`: `bot`, the atoms `atom n` (`n : ℕ`), `top` -/

/-- `Statement:` the carrier of the lattice `M_ω`: `bot`, one atom per natural number, `top`. -/
inductive MOmega
  | bot
  | atom (n : ℕ)
  | top
  deriving DecidableEq

namespace MOmega

/-- `Statement:` the order on `MOmega`. -/
def le : MOmega → MOmega → Prop
  | bot, _ => True
  | atom _, bot => False
  | atom m, atom n => m = n
  | atom _, top => True
  | top, bot => False
  | top, atom _ => False
  | top, top => True

/-- `Statement:` the join on `MOmega`; two distinct atoms join to `top`. -/
def sup : MOmega → MOmega → MOmega
  | bot, y => y
  | atom m, bot => atom m
  | atom m, atom n => if m = n then atom m else top
  | atom _, top => top
  | top, _ => top

instance : SemilatticeSup MOmega where
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z h1 h2 := by
    rcases x with _ | j | _ <;> rcases y with _ | k | _ <;> rcases z with _ | i | _ <;>
      simp only [le] at h1 h2 ⊢
    all_goals omega
  le_antisymm x y h1 h2 := by
    rcases x with _ | j | _ <;> rcases y with _ | k | _ <;>
      simp only [le, MOmega.atom.injEq] at h1 h2 ⊢
    all_goals omega
  sup := sup
  le_sup_left x y := by
    rcases x with _ | j | _ <;> rcases y with _ | k | _ <;> simp only [sup] <;>
      (try split_ifs) <;> simp_all [le]
  le_sup_right x y := by
    rcases x with _ | j | _ <;> rcases y with _ | k | _ <;> simp only [sup] <;>
      (try split_ifs) <;> simp_all [le]
  sup_le x y z h1 h2 := by
    rcases x with _ | j | _ <;> rcases y with _ | k | _ <;> rcases z with _ | i | _ <;>
      simp only [sup] <;> (try split_ifs) <;> simp only [le] at h1 h2 ⊢ <;> omega

instance : OrderBot MOmega where
  bot := bot
  bot_le x := by cases x <;> trivial

end MOmega

/-- `Statement:` ZP-A's semilattice on `MOmega`: join `⊔`, ⊥ of `MOmega` the point `MOmega.bot`. -/
instance mOmegaZPS : ZPSemilattice MOmega where
  join := (· ⊔ ·)
  bot := ⊥
  join_assoc := sup_assoc
  join_comm := sup_comm
  join_idem := sup_idem
  bot_join := bot_sup_eq

/-- `Statement:` ZP-A's induced order on `MOmega` is the `SemilatticeSup` above. -/
theorem mOmega_zps_eq : zpSemilatticeSup MOmega = (inferInstance : SemilatticeSup MOmega) :=
  SemilatticeSup.ext fun x y => by
    show x ⊔ y = y ↔ x ≤ y
    exact sup_eq_right

/-- `Statement:` `MOmega` is countably infinite: `#MOmega = ℵ₀`. -/
theorem mOmega_mk : #MOmega = ℵ₀ := by
  have hinj : Function.Injective
      (fun x : MOmega => match x with | .bot => 0 | .top => 1 | .atom n => n + 2) := by
    intro x y h; cases x <;> cases y <;> simp_all
  have : Countable MOmega := hinj.countable
  have : Infinite MOmega := Infinite.of_injective MOmega.atom (fun a b h => by cases h; rfl)
  exact Cardinal.mk_eq_aleph0 _

/-- `Statement:` `MOmega` satisfies `AccessShrinks`: each up-set above a point other than ⊥ of
`MOmega` is finite. -/
theorem mOmega_accessShrinks : AccessShrinks MOmega := by
  intro p hp
  rw [mOmega_mk]
  apply Set.Finite.lt_aleph0
  rcases p with _ | n | _
  · exact absurd rfl hp
  · refine (Set.toFinite ({.atom n, .top} : Set MOmega)).subset fun x hx => ?_
    rcases x with _ | k | _
    · exact absurd hx (by simp [Set.mem_Ici, LE.le, MOmega.le])
    · have : n = k := hx
      simp [this]
    · simp
  · refine (Set.finite_singleton MOmega.top).subset fun x hx => ?_
    rcases x with _ | k | _
    · exact absurd hx (by simp [Set.mem_Ici, LE.le, MOmega.le])
    · exact absurd hx (by simp [Set.mem_Ici, LE.le, MOmega.le])
    · rfl

/-- `Statement:` the same in DA-3-D1's vocabulary: for `p ≠ bot` in `MOmega`,
`da3_accessibleCardinality p < #MOmega`. -/
theorem mOmega_da3_lt (p : MOmega) (hp : p ≠ ZPSemilattice.bot) :
    da3_accessibleCardinality p < #MOmega := by
  rw [da3_accessibleCardinality_eq_mk_Ici, mOmega_zps_eq]
  exact mOmega_accessShrinks p hp

/-! ### § IV. `MOmegaStem`: `bot` < `stem` < the atoms < `top` -/

/-- `Statement:` the carrier: `bot`, a point `stem` above it, one atom above `stem` per natural number,
`top`. -/
inductive MOmegaStem
  | bot
  | stem
  | atom (n : ℕ)
  | top
  deriving DecidableEq

namespace MOmegaStem

/-- `Statement:` the order on `MOmegaStem`. -/
def le : MOmegaStem → MOmegaStem → Prop
  | bot, _ => True
  | stem, bot => False
  | stem, _ => True
  | atom _, bot => False
  | atom _, stem => False
  | atom m, atom n => m = n
  | atom _, top => True
  | top, top => True
  | top, _ => False

/-- `Statement:` the join on `MOmegaStem`; two distinct atoms join to `top`. -/
def sup : MOmegaStem → MOmegaStem → MOmegaStem
  | bot, y => y
  | stem, bot => stem
  | stem, stem => stem
  | stem, atom n => atom n
  | stem, top => top
  | atom m, bot => atom m
  | atom m, stem => atom m
  | atom m, atom n => if m = n then atom m else top
  | atom _, top => top
  | top, _ => top

instance : SemilatticeSup MOmegaStem where
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z h1 h2 := by
    rcases x with _ | _ | j | _ <;> rcases y with _ | _ | k | _ <;> rcases z with _ | _ | i | _ <;>
      simp only [le] at h1 h2 ⊢
    all_goals omega
  le_antisymm x y h1 h2 := by
    rcases x with _ | _ | j | _ <;> rcases y with _ | _ | k | _ <;>
      simp only [le, MOmegaStem.atom.injEq] at h1 h2 ⊢
    all_goals omega
  sup := sup
  le_sup_left x y := by
    rcases x with _ | _ | j | _ <;> rcases y with _ | _ | k | _ <;> simp only [sup] <;>
      (try split_ifs) <;> simp_all [le]
  le_sup_right x y := by
    rcases x with _ | _ | j | _ <;> rcases y with _ | _ | k | _ <;> simp only [sup] <;>
      (try split_ifs) <;> simp_all [le]
  sup_le x y z h1 h2 := by
    rcases x with _ | _ | j | _ <;> rcases y with _ | _ | k | _ <;>
      rcases z with _ | _ | i | _ <;> simp only [sup] <;> (try split_ifs) <;>
      simp only [le] at h1 h2 ⊢ <;> omega

instance : OrderBot MOmegaStem where
  bot := bot
  bot_le x := by cases x <;> trivial

/-- `Statement:` the height of a point: 0, 1, 2, 3 for `bot`, `stem`, an atom, `top`. -/
def rank : MOmegaStem → ℕ
  | bot => 0
  | stem => 1
  | atom _ => 2
  | top => 3

/-- `Statement:` `x ≤ y` gives `rank x ≤ rank y`. -/
theorem rank_le_of_le {x y : MOmegaStem} (h : x ≤ y) : rank x ≤ rank y := by
  change le x y at h
  rcases x with _ | _ | j | _ <;> rcases y with _ | _ | k | _ <;>
    simp only [le, rank] at h ⊢
  all_goals omega

/-- `Statement:` `x < y` gives `rank x < rank y`. -/
theorem rank_lt_of_lt {x y : MOmegaStem} (h : x < y) : rank x < rank y := by
  obtain ⟨h1, h2⟩ := h
  change le x y at h1
  change ¬ le y x at h2
  rcases x with _ | _ | j | _ <;> rcases y with _ | _ | k | _ <;>
    simp only [le, rank, not_true_eq_false] at h1 h2 ⊢ <;> omega

end MOmegaStem

/-- `Statement:` ZP-A's semilattice on `MOmegaStem`: join `⊔`, ⊥ of `MOmegaStem` the point
`MOmegaStem.bot`. -/
instance mOmegaStemZPS : ZPSemilattice MOmegaStem where
  join := (· ⊔ ·)
  bot := ⊥
  join_assoc := sup_assoc
  join_comm := sup_comm
  join_idem := sup_idem
  bot_join := bot_sup_eq

/-- `Statement:` ZP-A's induced order on `MOmegaStem` is the `SemilatticeSup` above. -/
theorem mOmegaStem_zps_eq :
    zpSemilatticeSup MOmegaStem = (inferInstance : SemilatticeSup MOmegaStem) :=
  SemilatticeSup.ext fun x y => by
    show x ⊔ y = y ↔ x ≤ y
    exact sup_eq_right

/-- `Statement:` `MOmegaStem` fails `AccessShrinks`: the up-set of `stem` and the carrier both have
cardinality ℵ₀. -/
theorem mOmegaStem_not_accessShrinks : ¬ AccessShrinks MOmegaStem := by
  intro h
  have hlt := h .stem (by intro h; cases h)
  have hinj : Function.Injective
      (fun x : MOmegaStem => match x with
        | .bot => 0 | .stem => 1 | .top => 2 | .atom n => n + 3) := by
    intro x y h; cases x <;> cases y <;> simp_all
  have : Countable MOmegaStem := hinj.countable
  have : Infinite MOmegaStem :=
    Infinite.of_injective MOmegaStem.atom (fun a b h => by cases h; rfl)
  have : Infinite (Set.Ici MOmegaStem.stem) :=
    Infinite.of_injective (fun n => (⟨.atom n, trivial⟩ : Set.Ici MOmegaStem.stem))
      (fun a b h => by have := congrArg Subtype.val h; cases this; rfl)
  rw [Cardinal.mk_eq_aleph0 (Set.Ici MOmegaStem.stem), Cardinal.mk_eq_aleph0 MOmegaStem] at hlt
  exact lt_irrefl _ hlt

/-- `Statement:` `MOmegaStem` satisfies `NoPositionReplicates`: an embedding would carry the chain
`bot` < `stem` < `atom 0` < `top` into an up-set whose points all have `rank` at least 1. -/
theorem mOmegaStem_noPositionReplicates : NoPositionReplicates MOmegaStem := by
  intro p hp
  refine ⟨fun f => ?_⟩
  have c : ∀ {a b : MOmegaStem}, a < b → MOmegaStem.rank (f a) < MOmegaStem.rank (f b) :=
    fun hab => MOmegaStem.rank_lt_of_lt (Subtype.coe_lt_coe.2 (f.lt_iff_lt.2 hab))
  have r1 := c (show MOmegaStem.bot < .stem from ⟨trivial, fun h => h⟩)
  have r2 := c (show MOmegaStem.stem < .atom 0 from ⟨trivial, fun h => h⟩)
  have r3 := c (show MOmegaStem.atom 0 < .top from ⟨trivial, fun h => h⟩)
  have hp1 : 1 ≤ MOmegaStem.rank p := by
    rcases p with _ | _ | _ | _
    · exact absurd rfl hp
    all_goals simp [MOmegaStem.rank]
  have r0 : 1 ≤ MOmegaStem.rank (f .bot) :=
    le_trans hp1 (MOmegaStem.rank_le_of_le (f .bot).2)
  have : MOmegaStem.rank (f .top) ≤ 3 := by
    cases (f .top : MOmegaStem) <;> simp [MOmegaStem.rank]
  omega

/-! ### § V. Controls -/

-- `Statement:` `Unit`, `Bool`, `Fin 3` satisfy both predicates (finite carriers).
example : AccessShrinks Unit ∧ NoPositionReplicates Unit :=
  ⟨accessShrinks_of_finite _, noPositionReplicates_of_finite _⟩
example : AccessShrinks Bool ∧ NoPositionReplicates Bool :=
  ⟨accessShrinks_of_finite _, noPositionReplicates_of_finite _⟩
example : AccessShrinks (Fin 3) ∧ NoPositionReplicates (Fin 3) :=
  ⟨accessShrinks_of_finite _, noPositionReplicates_of_finite _⟩

-- `Statement:` `AccessShrinks` is not determined by cardinality: ℕ and `MOmega` have the same
-- cardinality, and ℕ fails it while `MOmega` satisfies it.
example : #ℕ = #MOmega ∧ ¬ AccessShrinks ℕ ∧ AccessShrinks MOmega :=
  ⟨by rw [mOmega_mk, Cardinal.mk_nat], not_accessShrinks_nat, mOmega_accessShrinks⟩

-- `Statement:` the set-inclusion reading (`t_snap_accessible_proper_subset`) holds on ℕ under `max`
-- with ⊥ of ℕ = 0: the up-set of `1` is a proper subset of the up-set of `0`.
example : letI : ZPSemilattice ℕ := ⟨max, 0, max_assoc, max_comm, max_self, Nat.zero_max⟩
    {x : ℕ | ZPSemilattice.le 1 x} ⊂ {x : ℕ | ZPSemilattice.le ZPSemilattice.bot x} :=
  letI : ZPSemilattice ℕ := ⟨max, 0, max_assoc, max_comm, max_self, Nat.zero_max⟩
  t_snap_accessible_proper_subset (show (0 : ℕ) ≠ 1 from zero_ne_one)

-- `Statement:` the converse of `noPositionReplicates_of_accessShrinks` fails.
example : ¬ (∀ (α : Type) [PartialOrder α] [OrderBot α],
    NoPositionReplicates α → AccessShrinks α) := fun h =>
  mOmegaStem_not_accessShrinks (h MOmegaStem mOmegaStem_noPositionReplicates)

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms AccessShrinks
#print axioms NoPositionReplicates
#print axioms da3_accessibleCardinality_eq_mk_Ici
#print axioms noPositionReplicates_of_accessShrinks
#print axioms accessShrinks_of_finite
#print axioms noPositionReplicates_of_finite
#print axioms natIciIso
#print axioms not_noPositionReplicates_nat
#print axioms not_accessShrinks_nat
#print axioms ordinalIciIso
#print axioms not_noPositionReplicates_ordinal
#print axioms not_accessShrinks_ordinal
#print axioms mOmegaZPS
#print axioms mOmega_zps_eq
#print axioms mOmega_mk
#print axioms mOmega_accessShrinks
#print axioms mOmega_da3_lt
#print axioms MOmegaStem.rank
#print axioms MOmegaStem.rank_le_of_le
#print axioms MOmegaStem.rank_lt_of_lt
#print axioms mOmegaStemZPS
#print axioms mOmegaStem_zps_eq
#print axioms mOmegaStem_not_accessShrinks
#print axioms mOmegaStem_noPositionReplicates

end PurityCheck
