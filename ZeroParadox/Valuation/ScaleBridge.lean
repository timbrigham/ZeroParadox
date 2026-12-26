import ZeroParadox.Valuation.Scale
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic

/-!
# ZPJ — Scale Bridge: AFA Content from Valuation Without ZPSemilattice

## Engineer's Take

This file represents a common ancestor between semilattice and p-adic valuation
on our continuing hunt for the most basic structures to hold the bottom element.

## Overview
`ValBridge` is `ValuationStructure` with `bot` a plain field, since the four axioms never use the join ⊔.
No `ZPSemilattice ℤ_[2]` instance is registered, so no `ValuationStructure` instance on ℤ_[2] is either,
though all four axioms hold there (`ZeroParadox/Valuation/Scale.lean` § V); `instZ2ValBridge` is the
formal ℤ_[2] instance, and `z2_selfMem_singleton` gives 0 as the only fixed point of `x ↦ 2 * x`, NOT
literal `⊥ ∈ ⊥`. Argument, fence and prior art: `ZeroParadox/Valuation/ScaleBridge.md`.
-/

/-! **Membership in `ValBridge` is settled exactly**, by `valBridge_nonempty_iff` (§ VI): a
    carrier admits a `ValBridge` iff it is INFINITE, or is inhabited and trivial. The
    dividing line is infinitude, never inhabitation — `Bool` is inhabited and
    `valBridge_bool_isEmpty` proves it admits none. ℤ_[2] qualifies because it is INFINITE
    (`nonempty_valBridge_of_infinite`), not by any equipping argument. ⚠ For `ZPSemilattice`
    ALONE inhabitation is the line, proved both ways in `ZeroParadox/Order/Lattice.lean`;
    that gauge does NOT transfer to this class. -/

namespace ZeroParadox

open ZeroParadox

/-! ## § I. ValBridge — The Unconstrained Typeclass -/

/-- Same four axioms as ValuationStructure, but `bot` is a plain field.
    No ZPSemilattice required — the join operation ⊔ never appears in any axiom. -/
-- [ZP-CUSTOM] replaces: ValuationStructure (ZeroParadox/Valuation/Scale.lean) | reason: ValuationStructure required [ZPSemilattice L] but the join operation ⊔ never appears in any of its four axioms — the constraint was an encoding artefact. ValBridge carries the same four axioms with bot as a plain field, allowing ℤ_[2] (for which no ZPSemilattice is registered as an instance; one is built inside an `example` of ZeroParadox/Valuation/Scale.lean § V) to be a formal instance. Unifies both tracks under one ancestor.
class ValBridge (L : Type*) where
  bot : L
  scale : L → L
  val : L → ℕ∞
  scale_bot : scale bot = bot
  val_bot : val bot = ⊤
  val_unique : ∀ x : L, val x = ⊤ → x = bot
  val_scale : ∀ x : L, x ≠ bot → val (scale x) = val x + 1

/-! ## § II. Derived Theorems — Same Proofs, No ZPSemilattice -/

variable {L : Type*} [ValBridge L]

/-- val x ≠ ⊤ when x ≠ bot — contrapositive of val_unique. -/
theorem val_finite_free (x : L) (hx : x ≠ ValBridge.bot) : ValBridge.val x ≠ ⊤ :=
  fun h => hx (ValBridge.val_unique x h)

/-- scale x ≠ x for x ≠ bot.
    Proof: val (scale x) = val x + 1 ≠ val x (since val x is finite). -/
theorem scale_ne_fixed_free (x : L) (hx : x ≠ ValBridge.bot) : ValBridge.scale x ≠ x := by
  intro hfp
  have hfin := val_finite_free x hx
  have hval := ValBridge.val_scale x hx
  rw [hfp] at hval
  rcases hv : ValBridge.val x with _ | n
  · exact hfin hv
  · rw [hv] at hval
    change (n : ℕ∞) = (n : ℕ∞) + 1 at hval
    exact absurd hval.symm (by exact_mod_cast Nat.succ_ne_self n)

/-- ValBridge.bot is the unique fixed point of scale. -/
theorem scale_unique_fp_free (x : L) (hfp : ValBridge.scale x = x) : x = ValBridge.bot := by
  by_contra hne
  exact scale_ne_fixed_free x hne hfp

/-- {x | scale x = x} = {bot} — the lattice shadow of AFA uniqueness. Its measured footprint is in
    the purity block below; no purity claim is made here. -/
theorem selfMem_eq_singleton_free :
    {x : L | ValBridge.scale x = x} = ({ValBridge.bot} : Set L) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨fun h => scale_unique_fp_free x h, fun h => h ▸ ValBridge.scale_bot⟩

/-! ## § III. ℤ_[2] Instance — The Formal Bridge -/

/-- ℤ_[2] with scale = ×2 and val = v₂ is a ValBridge.
    bot = 0. All four proved as standalone theorems in ZeroParadox/Valuation/Scale.lean:
    q2Scale_bot, q2Val_bot, q2Val_unique, q2Val_scale.
    This is the formal instance that ZeroParadox/Valuation/Scale.lean did not build,
    because no ZPSemilattice ℤ_[2] is registered as an instance (one is built, unregistered,
    inside the proof of the `example` in ZeroParadox/Valuation/Scale.lean § V) — showing the
    ZPSemilattice constraint was an encoding artefact, not a mathematical requirement.
    ⚠ "not registered", never "not possible": ℤ_[2] is INFINITE, so
    `nonempty_valBridge_of_infinite` (§ VI) gives the instance outright. -/
-- [ZP-CUSTOM] instance: ValBridge ℤ_[2] | reason: no ZPSemilattice ℤ_[2] is registered as an instance — a natural join with 0 as bottom was not located (dated search below) — so no ValuationStructure on ℤ_[2], which requires one, is registered either. One of each is built inside a proof and not registered (the `example` in ZeroParadox/Valuation/Scale.lean § V: some ZPSemilattice ℤ_[2] with 0 as bot carries a ValuationStructure). (A fact about what is REGISTERED, never about what is POSSIBLE. ⚠ Inhabitation is the sole obstruction to ZPSemilattice ALONE, not to this class: valBridge_nonempty_iff (§ VI) settles membership exactly — infinite, or inhabited and trivial — and Bool is inhabited yet admits none. ℤ_[2] qualifies by being INFINITE. Being a ring is not the obstruction either, and ZPSemilattice ℕ exists. What has NOT been located as of 2026-08-30 is a NATURAL join, searched over every registered ZPSemilattice instance in this corpus.) ValBridge's bot-as-plain-field design drops the requirement, which the four axioms never used anyway. All four delegate directly to q2Scale_bot, q2Val_bot, q2Val_unique and q2Val_scale, proved in ZeroParadox/Valuation/Scale.lean.
noncomputable instance instZ2ValBridge : ValBridge ℤ_[2] where
  bot := 0
  scale := (2 * ·)
  val := q2Val
  scale_bot := q2Scale_bot
  val_bot := q2Val_bot
  val_unique := q2Val_unique
  val_scale := q2Val_scale

/-! ## § IV. AFA Content for ℤ_[2] — The Closed Bridge -/

/-- The unique fixed point of ×2 in ℤ_[2] is 0.
    Formal consequence of ValBridge; no sorry, no ZPSemilattice. -/
theorem z2_scale_unique_fp (x : ℤ_[2]) (h : 2 * x = x) : x = 0 :=
  scale_unique_fp_free x h

/-- {x : ℤ_[2] | 2 * x = x} = {0} — AFA self-membership content in ℤ_[2].
    A theorem of ZFC (via Mathlib's p-adic library). No AFA import. -/
theorem z2_selfMem_singleton :
    {x : ℤ_[2] | 2 * x = x} = ({0} : Set ℤ_[2]) :=
  selfMem_eq_singleton_free

/-! ## § V. Unification — ZPSemilattice+ValuationStructure is a ValBridge

    Any type carrying both ZPSemilattice and ValuationStructure satisfies ValBridge.
    Combined with the ℤ_[2] instance above, this makes ValBridge the common ancestor:
    both tracks are now instances of one structure, not parallel analogies.

    Consequence: every ValBridge theorem (scale_unique_fp_free, selfMem_eq_singleton_free,
    etc.) applies uniformly to abstract ZP semilattice types AND to ℤ_[2] — a single
    proof serves both. -/

/-- Any ZPSemilattice with a ValuationStructure is a ValBridge.
    Proof: all four fields come directly from ZPSemilattice.bot and ValuationStructure. -/
instance toValBridge (L : Type*) [ZeroParadox.ZPSemilattice L]
    [ValuationStructure L] : ValBridge L where
  bot := ZeroParadox.ZPSemilattice.bot
  scale := ValuationStructure.scale
  val := ValuationStructure.val
  scale_bot := ValuationStructure.scale_bot
  val_bot := ValuationStructure.val_bot
  val_unique := ValuationStructure.val_unique
  val_scale := ValuationStructure.val_scale

/-- Both tracks produce the same singleton theorem via a single ValBridge proof.
    For any ZPSemilattice L with ValuationStructure: {x | scale x = x} = {bot}. -/
theorem zp_selfMem_singleton (L : Type*) [ZeroParadox.ZPSemilattice L]
    [ValuationStructure L] :
    {x : L | ValuationStructure.scale x = x} =
      ({ZeroParadox.ZPSemilattice.bot} : Set L) :=
  selfMem_eq_singleton_free

/-! ## § VI. NO-GO gauge — what FAILS to be a `ValBridge`

**The membership question is settled exactly** (`valBridge_nonempty_iff`):
`Nonempty (ValBridge α) ↔ Infinite α ∨ (Nonempty α ∧ Subsingleton α)`. ⚠ So `[ValBridge L]`
constrains **cardinality and nothing else** — do not cite membership as evidence that a witness is
non-degenerate. The forcing argument, the non-members, and the prior art: `ZeroParadox/Valuation/ScaleBridge.md`. -/

/-- The scale of a non-bottom point is never the bottom: it would force `val x = ⊤`, and
    `val_unique` then puts `x` at the bottom. -/
theorem scale_ne_bot_free (x : L) (hx : x ≠ ValBridge.bot) :
    ValBridge.scale x ≠ ValBridge.bot := by
  intro h
  have hval := ValBridge.val_scale x hx
  rw [h, ValBridge.val_bot] at hval
  have hx' : ValBridge.val x = ⊤ := by
    rcases WithTop.add_eq_top.mp hval.symm with h1 | h1
    · exact h1
    · exact absurd h1 ENat.one_ne_top
  exact hx (ValBridge.val_unique x hx')

/-- The scale orbit of a non-bottom point never reaches the bottom, and its valuation climbs by
    exactly one at each step. -/
theorem orbit_ne_bot_and_val_free (x : L) (hx : x ≠ ValBridge.bot) (k : ℕ) :
    ValBridge.scale^[k] x ≠ ValBridge.bot ∧
      ValBridge.val (ValBridge.scale^[k] x) = ValBridge.val x + k := by
  induction k with
  | zero => simpa using hx
  | succ n ih =>
      obtain ⟨hne, hv⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨scale_ne_bot_free _ hne, ?_⟩
      rw [ValBridge.val_scale _ hne, hv]
      push_cast
      ring

/-! ### The motion is ONE-WAY on every carrier with more than one point

The scale orbit climbs the valuation, and `scale` is onto only on a one-point carrier
(`scale_surjective_iff`). A point of valuation `0`, where there is one, is outside the image.
⚠ **DIRECTION.** `val bot = ⊤`, so climbing valuation is motion TOWARD the floor: the INBOUND (ν) face.
`c3_irreversible` is about paths into `0` too, but the same holds either way round between any two distinct
points (`disconnectedness_forbids_path`, `ZeroParadox/Valuation/BranchingSnapChain.lean`), so it has no direction. NOT `t_snap_irreversible`, the OUTBOUND (μ) face. Different arrows. -/

/-- **The valuation-`0` layer is not in the image of `scale`.** A point of valuation `0` has no
    scale-predecessor: `bot` maps to itself and carries `⊤`, and any other predecessor would force
    `0 = val y + 1`, which `ℕ∞` refuses. -/
theorem no_scale_predecessor_at_val_zero (x : L) (hx : ValBridge.val x = 0) :
    ∀ y : L, ValBridge.scale y ≠ x := by
  intro y hy
  by_cases hyb : y = ValBridge.bot
  · subst hyb
    rw [ValBridge.scale_bot] at hy
    rw [← hy, ValBridge.val_bot] at hx
    exact absurd hx (by simp)
  · have hv := ValBridge.val_scale y hyb
    rw [hy, hx] at hv
    exact absurd hv.symm (by simp)

/-- `Statement:` given any point of valuation `0`, `scale` is not surjective.
    `Reading:` **INVARIANT** — the one-wayness at the valuation layer. The hypothesis is sufficient,
    not necessary: `scale_surjective_iff`. -/
theorem scale_not_surjective (x : L) (hx : ValBridge.val x = 0) :
    ¬ Function.Surjective (ValBridge.scale (L := L)) := by
  intro hsurj
  obtain ⟨y, hy⟩ := hsurj x
  exact no_scale_predecessor_at_val_zero x hx y hy

/-- `Statement:` `scale` is onto iff the carrier has one point. A least-element argument: off `bot`, a
    point of least valuation has no scale-predecessor. Module form: the `example`
    below, for a module separated in the `I`-adic topology (Mathlib `IsHausdorff`). -/
theorem scale_surjective_iff :
    Function.Surjective (ValBridge.scale (L := L)) ↔ Subsingleton L := by
  refine ⟨fun hs => ?_, fun _ y => ⟨y, Subsingleton.elim _ _⟩⟩
  have h : ∀ x : L, x = ValBridge.bot := fun x => by
    by_contra hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hmin⟩ := (wellFounded_lt (α := ℕ∞)).has_min
      (ValBridge.val '' {y : L | y ≠ ValBridge.bot}) ⟨_, x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := hs y
    have hz : z ≠ ValBridge.bot := fun e => hy (by rw [e, ValBridge.scale_bot])
    refine hmin _ ⟨z, hz, rfl⟩ ?_
    rw [ValBridge.val_scale z hz]
    exact (ENat.lt_add_one_iff (val_finite_free z hz)).2 le_rfl
  exact ⟨fun a b => (h a).trans (h b).symm⟩

-- Statement: a module `M` with `IsHausdorff I M` and `I • M = M` has one point; no finite generation and no
-- condition on `I` is assumed (Mathlib `IsHausdorff.iInf_pow_smul`).
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R) (hs : IsHausdorff I M)
    (h : (I • ⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  have hn : ∀ n : ℕ, (I ^ n • ⊤ : Submodule R M) = ⊤ := fun n => by
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ n ih => rw [pow_succ, Submodule.mul_smul, h, ih]
  have hi := hs.iInf_pow_smul
  simp only [hn, iInf_const] at hi
  exact (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top hi.symm)

-- Statement: CONTROL, on `ℕ∞` with `bot := ⊤` and `scale`, `val` both `x ↦ x + 1`, no point has
-- valuation `0` and `scale` is not onto.
example : ∃ I : ValBridge ℕ∞, (∀ x, I.val x ≠ 0) ∧ ¬ Function.Surjective I.scale := by
  refine ⟨{ bot := ⊤, scale := (· + 1), val := (· + 1), scale_bot := rfl, val_bot := rfl
            val_unique := fun x h => (WithTop.add_eq_top.1 h).resolve_right ENat.one_ne_top
            val_scale := fun _ _ => rfl }, fun x h => by simp at h, fun hs => ?_⟩
  obtain ⟨x, hx⟩ := hs 0
  simp at hx

/-- **The gauge.** A `ValBridge` carrier holding any point other than `bot` is infinite: the scale
    orbit of that point embeds ℕ. -/
theorem valBridge_forces_infinite [Nontrivial L] : Infinite L := by
  obtain ⟨x, hx⟩ := exists_ne (ValBridge.bot : L)
  have hfin : ValBridge.val x ≠ ⊤ := val_finite_free x hx
  refine Infinite.of_injective (fun k : ℕ => ValBridge.scale^[k] x) ?_
  intro j k hjk
  dsimp only at hjk
  have hj := (orbit_ne_bot_and_val_free x hx j).2
  have hk := (orbit_ne_bot_and_val_free x hx k).2
  rw [hjk, hk] at hj
  exact Nat.cast_injective (WithTop.add_left_cancel hfin hj.symm)

/-- The gauge as an emptiness statement: a finite carrier with more than one point admits no
    `ValBridge`, since membership would make it infinite. -/
theorem no_valBridge_of_finite (N : Type*) [Finite N] [Nontrivial N] : IsEmpty (ValBridge N) :=
  ⟨fun I => by
    haveI := I
    haveI := @valBridge_forces_infinite N I _
    exact not_finite N⟩

/-- The smallest concrete non-member: two points, a bottom and one other, and no valuation can
    satisfy the four axioms. -/
theorem valBridge_bool_isEmpty : IsEmpty (ValBridge Bool) := no_valBridge_of_finite Bool

/-- The one-point carrier IS a member, so the gauge above is sharp rather than merely a bound:
    `val_scale` is guarded by `x ≠ bot` and no point of `Unit` clears the guard. -/
@[reducible] def trivialValBridge : ValBridge Unit where
  bot := ()
  scale := id
  val := fun _ => ⊤
  scale_bot := rfl
  val_bot := rfl
  val_unique := fun x _ => Subsingleton.elim x ()
  val_scale := fun x hx => absurd (Subsingleton.elim x ()) hx

/-- `Statement:` on `trivialValBridge`, `scale` IS bijective.
    `Reading:` **INVARIANT** — the one-point side of `scale_surjective_iff`. -/
theorem unit_scale_is_bijective :
    Function.Bijective (@ValBridge.scale Unit trivialValBridge) :=
  Function.bijective_id

/-- The same gauge for `ValuationStructure`, through the `toValBridge` instance of § V — the
    ZPSemilattice-constrained class inherits it with no separate argument. -/
theorem valuationStructure_forces_infinite (M : Type*) [ZeroParadox.ZPSemilattice M]
    [ValuationStructure M] [Nontrivial M] : Infinite M :=
  valBridge_forces_infinite

/-- The converse on the infinite side: **every** infinite carrier admits a `ValBridge`. Place the
    orbit along an ℕ-embedding `e`, take `e 0` as the bottom, give `e (n+1)` valuation `n`, and send
    every other point to valuation `0`; `scale` then steps one rung up the embedding. -/
theorem nonempty_valBridge_of_infinite (α : Type*) [Infinite α] : Nonempty (ValBridge α) := by
  classical
  set e : ℕ ↪ α := Infinite.natEmbedding α with he
  set k : α → ℕ := fun x => if h : ∃ n, e (n + 1) = x then h.choose else 0 with hk
  have hke : ∀ m : ℕ, k (e (m + 1)) = m := by
    intro m
    have h : ∃ n, e (n + 1) = e (m + 1) := ⟨m, rfl⟩
    simp only [hk, dif_pos h]
    have := e.injective h.choose_spec
    omega
  have hne : ∀ m : ℕ, e (m + 1) ≠ e 0 := by
    intro m hcon
    have := e.injective hcon
    omega
  exact ⟨{ bot := e 0
           scale := fun x => if x = e 0 then e 0 else e (k x + 2)
           val := fun x => if x = e 0 then ⊤ else (k x : ℕ∞)
           scale_bot := by simp
           val_bot := by simp
           val_unique := by
             intro x hx
             by_contra hcon
             rw [if_neg hcon] at hx
             exact (ENat.coe_ne_top _) hx
           val_scale := by
             intro x hx
             have hs : (if x = e 0 then e 0 else e (k x + 2)) = e ((k x + 1) + 1) := by
               rw [if_neg hx]
             rw [hs, if_neg (hne _), hke, if_neg hx]
             push_cast
             ring }⟩

/-- The converse on the degenerate side, stated for a general carrier rather than for `Unit`. -/
theorem nonempty_valBridge_of_inhabited_subsingleton (α : Type*) [Nonempty α] [Subsingleton α] :
    Nonempty (ValBridge α) :=
  ⟨{ bot := Classical.arbitrary α
     scale := id
     val := fun _ => ⊤
     scale_bot := rfl
     val_bot := rfl
     val_unique := fun x _ => Subsingleton.elim x _
     val_scale := fun x hx => absurd (Subsingleton.elim x _) hx }⟩

/-- **The characterisation.** `ValBridge` constrains the carrier's cardinality and nothing else:
    the members are exactly the infinite carriers and the inhabited subsingletons. -/
theorem valBridge_nonempty_iff (α : Type*) :
    Nonempty (ValBridge α) ↔ (Infinite α ∨ (Nonempty α ∧ Subsingleton α)) := by
  constructor
  · rintro ⟨I⟩
    haveI := I
    haveI : Nonempty α := ⟨ValBridge.bot⟩
    by_cases hs : Subsingleton α
    · exact Or.inr ⟨inferInstance, hs⟩
    · haveI : Nontrivial α := not_subsingleton_iff_nontrivial.mp hs
      exact Or.inl valBridge_forces_infinite
  · rintro (hi | ⟨hn, hs⟩)
    · haveI := hi; exact nonempty_valBridge_of_infinite α
    · haveI := hn; haveI := hs; exact nonempty_valBridge_of_inhabited_subsingleton α

/-- `Statement:` a `ValBridge` whose `scale` is not injective exists, on `Option (ℕ × Bool)` with
    `none` as `bot`, `val (n, b) = n` and `scale (n, b) = (n + 1, false)`: `(0, true)` and
    `(0, false)` have the same image. So the four axioms do not supply `Function.Injective scale`. -/
theorem valBridge_scale_not_injective :
    ∃ V : ValBridge (Option (ℕ × Bool)), ¬ Function.Injective V.scale := by
  refine ⟨{ bot := none
            scale := fun x => x.map fun nb => (nb.1 + 1, false)
            val := fun x => x.elim ⊤ fun nb => (nb.1 : ℕ∞)
            scale_bot := rfl
            val_bot := rfl
            val_unique := ?_
            val_scale := ?_ }, ?_⟩
  · rintro (_ | ⟨n, b⟩) h
    · rfl
    · exact absurd h (ENat.coe_ne_top n)
  · rintro (_ | ⟨n, b⟩) h
    · exact absurd rfl h
    · exact Nat.cast_succ n
  · intro hinj
    have h := hinj (a₁ := some (0, true)) (a₂ := some (0, false)) rfl
    exact Bool.noConfusion (congrArg (fun x : Option (ℕ × Bool) => x.elim false fun nb => nb.2) h)

/-! ### Witnesses for the claims made about this gauge in prose

    Tier 1 (R-TOLEAN): each fails to COMPILE if the sentence citing it is wrong. Anonymous, so
    they declare nothing and owe no purity entry or SSOT row. Added after five rounds in which
    every prose correction contained the next defect (R-NOCONV: the check changes SHAPE). -/

-- Statement: infinitude ALONE suffices — no property of ℤ_[2] beyond its cardinality is used.
-- (`instZ2ValBridge` above is a separate, sharper witness with the actual 2-adic scale and val.)
example : Nonempty (ValBridge ℤ_[2]) :=
  haveI : Infinite ℤ_[2] := Infinite.of_injective ((↑) : ℕ → ℤ_[2]) Nat.cast_injective
  nonempty_valBridge_of_infinite _

-- Statement: the two-element carrier is excluded. `Nontrivial` is supplied here rather than
-- registered, so this example adds no declaration.
example : IsEmpty (ValBridge OntologicalStates) := by
  haveI : Nontrivial OntologicalStates := ⟨⟨.null, .exist, by decide⟩⟩
  exact no_valBridge_of_finite OntologicalStates

-- Statement: the obstruction TRANSFERS to the stronger class, which is the legal direction
-- across `toValBridge`. This is the on-point form for every prose claim about
-- `ValuationStructure` membership on a finite carrier.
example (M : Type*) [ZPSemilattice M] [Finite M] [Nontrivial M] :
    IsEmpty (ValuationStructure M) :=
  ⟨fun vs => (no_valBridge_of_finite M).elim (@toValBridge M _ vs)⟩

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox

#print axioms scale_ne_fixed_free
#print axioms scale_unique_fp_free
#print axioms selfMem_eq_singleton_free
#print axioms z2_scale_unique_fp
#print axioms z2_selfMem_singleton
#print axioms toValBridge
#print axioms zp_selfMem_singleton

-- § VI, the NO-GO gauge.
#print axioms scale_ne_bot_free
#print axioms orbit_ne_bot_and_val_free
#print axioms no_scale_predecessor_at_val_zero
#print axioms scale_not_surjective
#print axioms scale_surjective_iff
#print axioms valBridge_forces_infinite
#print axioms no_valBridge_of_finite
#print axioms valBridge_bool_isEmpty
#print axioms trivialValBridge
#print axioms unit_scale_is_bijective
#print axioms valuationStructure_forces_infinite
#print axioms nonempty_valBridge_of_infinite
#print axioms nonempty_valBridge_of_inhabited_subsingleton
#print axioms valBridge_nonempty_iff
#print axioms valBridge_scale_not_injective

end PurityCheck
