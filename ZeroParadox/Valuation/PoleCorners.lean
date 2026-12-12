-- EXPERIMENTAL (branch scaffolding): bottom-as-boundary pivot, worked through from the ground up; mostly re-derivation of existing framework results, kept for transparency. Curated/load-bearing results are indexed in ZeroParadox/BottomCannotBe.lean and classified in ZeroParadox/MANIFEST.md.
import ZeroParadox.Die
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# The four corners: 0 and ∞ have exactly four representations to each other

## Engineer's Take

All four of those conditions should be met by one shape, and I wanted to know whether anything holds them
all. These are the only four cases for representing these items to each other, so it is a complete set. You
can transition from any one of the points to any other, and that encodes both mu and nu. We also know
exactly which direction we cannot make that transition on, and why, and that forbidden direction is the very
shape we keep hitting, the very definition of the snap.

This came as I tried to pin down whether the four ways zero and infinity meet form a closed and complete set.
Sometimes it helps to work through this from the ground up. Much of what is here re-derives results the
framework already has, and that is fine. The movement of the thought process itself was what I needed.

---

## Formal Overview (AI-assisted)

The pole is the two-element type `Pole = {zero, infty}`; its reading: `ZeroParadox/Valuation/PoleCorners.md`.
A *representation of the poles to each other* is an endofunction `Pole → Pole`: where each
pole is sent. There are **exactly four** (`card_representations : Fintype.card (Pole → Pole) = 4`), and the
four named corners **exhaust** them (`four_corners_exhaustive`):

* `cornerZero`  — both poles to `0`  : the **zero pole**;
* `cornerInfty` — both poles to `∞`  : the **infinity pole**;
* `cornerId`    — each pole to itself : `0` and `∞` **concurrently**, unchanged;
* `swap`        — `0 ↔ ∞`            : the **inversion**, one after the other.

So the four conditions — zero pole, infinity pole, concurrent, inversion — are a **complete set**: they
exhaust the endofunctions of the pole-pair, proved by finite exhaustion. The `swap` is the finite shadow of
the Riemann-sphere inversion `rInv` (`swap_involutive` = the ℤ/2 symmetry, i.e. `rInv_involutive`;
`swap_swaps` = `rInv_swaps`).

**Honest scope.** The completeness is *elementary once the model is fixed* — there are `2² = 4` endofunctions
of a two-element set. The content is the identification of those four endofunctions with the four
pole-representations; the counting itself is `decide`. This does not prove that "endofunctions of the pole"
is the *only* reasonable model of "representation" — it proves that, under that model, the set is exactly
these four.

## Structure
- § I   `Pole` and the four named corners.
- § II  Completeness: exactly four, and the four exhaust them.
- § III The inversion as the ℤ/2 symmetry (finite shadow of `rInv`).
-/

namespace ZeroParadox

/-! ### § I. The pole and its four representations -/

-- [ZP port] Lean 4.35: Mathlib's `Fintype` deriving handler needs the pre-4.35 defeq transparency.
set_option backward.isDefEq.respectTransparency false in
/-- The pole carrier: the two-element type `{0, ∞}`, the two points inversion exchanges. -/
inductive Pole where
  | zero
  | infty
deriving DecidableEq, Fintype, Repr

namespace Pole

/-- Representation 1 — the **zero pole**: both poles collapse to `0`. -/
def cornerZero : Pole → Pole := fun _ => zero

/-- Representation 2 — the **infinity pole**: both poles collapse to `∞`. -/
def cornerInfty : Pole → Pole := fun _ => infty

/-- Representation 3 — **concurrent**: each pole stays itself; `0` and `∞` coexist, unchanged. -/
def cornerId : Pole → Pole := id

/-- Representation 4 — the **inversion** (one after the other): `0 ↔ ∞`. -/
def swap : Pole → Pole
  | zero => infty
  | infty => zero

/-! ### § II. Completeness — exactly four, and they exhaust the representations -/

/-- **Exactly four representations.** The endofunctions of the pole-pair number exactly four (`2² = 4`). -/
theorem card_representations : Fintype.card (Pole → Pole) = 4 := by decide

/-- **Completeness — the four corners exhaust the representations.** Every endofunction of the pole-pair is
one of the four: the zero pole, the infinity pole, the concurrent identity, or the inversion. The four
conditions are a complete set. -/
theorem four_corners_exhaustive (f : Pole → Pole) :
    f = cornerZero ∨ f = cornerInfty ∨ f = cornerId ∨ f = swap := by
  cases hz : f zero <;> cases hi : f infty
  · exact Or.inl (funext fun x => by cases x <;> simp [cornerZero, hz, hi])
  · exact Or.inr (Or.inr (Or.inl (funext fun x => by cases x <;> simp [cornerId, hz, hi])))
  · exact Or.inr (Or.inr (Or.inr (funext fun x => by cases x <;> simp [swap, hz, hi])))
  · exact Or.inr (Or.inl (funext fun x => by cases x <;> simp [cornerInfty, hz, hi]))

/-- The four corners are pairwise distinct — four genuinely different representations. -/
theorem four_corners_distinct :
    cornerZero ≠ cornerInfty ∧ cornerZero ≠ cornerId ∧ cornerZero ≠ swap ∧
      cornerInfty ≠ cornerId ∧ cornerInfty ≠ swap ∧ cornerId ≠ swap :=
  ⟨fun h => Pole.noConfusion (congrFun h zero), fun h => Pole.noConfusion (congrFun h infty),
    fun h => Pole.noConfusion (congrFun h zero), fun h => Pole.noConfusion (congrFun h zero),
    fun h => Pole.noConfusion (congrFun h infty), fun h => Pole.noConfusion (congrFun h zero)⟩

/-! ### § III. The inversion as the ℤ/2 symmetry (finite shadow of `rInv`) -/

/-- The inversion is an involution — the ℤ/2 symmetry; the finite shadow of `rInv_involutive`. -/
theorem swap_involutive : Function.Involutive swap := by
  intro x; cases x <;> rfl

/-- The inversion swaps the two poles — the finite shadow of `rInv_swaps` (`0 ↔ ∞`). -/
theorem swap_swaps : swap zero = infty ∧ swap infty = zero := ⟨rfl, rfl⟩

/-! ### § IV. The reversibility split — the symmetries reverse, the collapses do not

The two **symmetries** (`cornerId`, `swap`) are bijections. The two **collapses** (`cornerZero`,
`cornerInfty`) are **not injective**: a collapse to a pole is a legal motion, and it cannot be undone.
`Reading:` `t_snap_irreversible` is a different one-way fact: in a ZP semilattice no join from a state
above ⊥ of that semilattice returns to ⊥, so there the fall itself is unavailable. Under `poleView`
(`zero` least) the collapse to `zero` is a fall (`corner_polarity`), the opposite arrow, as
`ZeroParadox/Valuation/ScaleBridge.lean` § VI sorts them; under `poleViewSwap` it is a rise
(`pole_polarity_swap`), the snap's direction. Non-injectivity holds in both views. -/

/-- The concurrent corner is **reversible**: `cornerId` is a bijection. -/
theorem cornerId_bijective : Function.Bijective cornerId := by
  unfold cornerId; exact Function.bijective_id

/-- The inversion corner is **reversible**: `swap` is a bijection (an involution). -/
theorem swap_bijective : Function.Bijective swap := swap_involutive.bijective

/-- The zero corner is **irreversible**: `cornerZero` collapses both poles to `0`, so it is not injective —
the origin is forgotten, no inverse exists; the collapse cannot be undone. -/
theorem cornerZero_not_injective : ¬ Function.Injective cornerZero := by
  intro h
  exact absurd (@h zero infty rfl) (by decide)

/-- The infinity corner is **irreversible**: `cornerInfty` collapses both poles to `∞`, not injective. -/
theorem cornerInfty_not_injective : ¬ Function.Injective cornerInfty := by
  intro h
  exact absurd (@h zero infty rfl) (by decide)

/-- **The reversibility split.** Of the four corners, the two symmetries (`cornerId`, `swap`) are bijections
— reversible; the two collapses (`cornerZero`, `cornerInfty`) are not injective — a collapse to a pole
cannot be undone. Not the fact `t_snap_irreversible` states (§ IV). -/
theorem reversibility_split :
    Function.Bijective cornerId ∧ Function.Bijective swap ∧
      ¬ Function.Injective cornerZero ∧ ¬ Function.Injective cornerInfty :=
  ⟨cornerId_bijective, swap_bijective, cornerZero_not_injective, cornerInfty_not_injective⟩

/-! ### § V. The corners as die motions (`ZeroParadox/Die.lean`)

The two trap sets of a motion are written out: "no entry from elsewhere" is `∀ a, step a y → a = y`,
"no exit elsewhere" is `∀ b, step y b → b = y`. -/

open Motion

/-- `Statement:` in `ofFun cornerZero`: `zero` steps to itself only, `infty` steps elsewhere; a step
    into `zero` starts elsewhere, every step into `infty` starts at `infty`; every step out of `zero`
    ends at `zero`, a step out of `infty` ends elsewhere; `zero` has fan-in, `infty` does not; every
    point arrives at `zero`; a point arrives at `infty` iff it is `infty`; `cornerZero` is not
    one-to-one. -/
theorem cornerZero_cells :
    (ofFun cornerZero).SelfOnlyAt zero ∧ (ofFun cornerZero).LeavesAt infty ∧
    ¬ (∀ a, (ofFun cornerZero).step a zero → a = zero) ∧
    (∀ a, (ofFun cornerZero).step a infty → a = infty) ∧
    (∀ b, (ofFun cornerZero).step zero b → b = zero) ∧
    ¬ (∀ b, (ofFun cornerZero).step infty b → b = infty) ∧
    (ofFun cornerZero).FanIn zero ∧ ¬ (ofFun cornerZero).FanIn infty ∧
    (∀ x, (ofFun cornerZero).Arrives zero x) ∧
    (∀ x, (ofFun cornerZero).Arrives infty x ↔ x = infty) ∧
    ¬ Function.Injective cornerZero := by
  refine ⟨(selfOnlyAt_ofFun_iff _ _).2 rfl, (leavesAt_ofFun_iff _ _).2 (by intro h; cases h),
    fun h => absurd (h infty rfl) (by intro h; cases h),
    fun a (h : infty = zero) => (by cases h), fun b (h : b = zero) => h,
    fun h => absurd (h zero rfl) (by intro h; cases h),
    ⟨zero, infty, (by intro h; cases h), rfl, rfl⟩, ?_,
    fun x => (arrives_ofFun_iff _ _ _).2 ⟨1, rfl⟩, fun x => ?_, cornerZero_not_injective⟩
  · rintro ⟨a, b, hab, (ha : infty = zero), hb⟩
    cases ha
  · rw [arrives_ofFun_iff]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, h⟩⟩
    cases n with
    | zero => exact hn
    | succ n =>
      rw [Function.iterate_succ_apply'] at hn
      cases (hn : zero = infty)

/-- `Statement:` the same cells for `ofFun cornerInfty`, with `zero` and `infty` exchanged. -/
theorem cornerInfty_cells :
    (ofFun cornerInfty).SelfOnlyAt infty ∧ (ofFun cornerInfty).LeavesAt zero ∧
    ¬ (∀ a, (ofFun cornerInfty).step a infty → a = infty) ∧
    (∀ a, (ofFun cornerInfty).step a zero → a = zero) ∧
    (∀ b, (ofFun cornerInfty).step infty b → b = infty) ∧
    ¬ (∀ b, (ofFun cornerInfty).step zero b → b = zero) ∧
    (ofFun cornerInfty).FanIn infty ∧ ¬ (ofFun cornerInfty).FanIn zero ∧
    (∀ x, (ofFun cornerInfty).Arrives infty x) ∧
    (∀ x, (ofFun cornerInfty).Arrives zero x ↔ x = zero) ∧
    ¬ Function.Injective cornerInfty := by
  refine ⟨(selfOnlyAt_ofFun_iff _ _).2 rfl, (leavesAt_ofFun_iff _ _).2 (by intro h; cases h),
    fun h => absurd (h zero rfl) (by intro h; cases h),
    fun a (h : zero = infty) => (by cases h), fun b (h : b = infty) => h,
    fun h => absurd (h infty rfl) (by intro h; cases h),
    ⟨zero, infty, (by intro h; cases h), rfl, rfl⟩, ?_,
    fun x => (arrives_ofFun_iff _ _ _).2 ⟨1, rfl⟩, fun x => ?_, cornerInfty_not_injective⟩
  · rintro ⟨a, b, hab, (ha : zero = infty), hb⟩
    cases ha
  · rw [arrives_ofFun_iff]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, h⟩⟩
    cases n with
    | zero => exact hn
    | succ n =>
      rw [Function.iterate_succ_apply'] at hn
      cases (hn : infty = zero)

/-- `Statement:` in `ofFun cornerId` every point steps to itself only, is in both trap sets, and has
    no fan-in; `x` arrives at `y` iff `x = y`; `cornerId` is one-to-one. -/
theorem cornerId_cells :
    (∀ y, (ofFun cornerId).SelfOnlyAt y) ∧ (∀ y a, (ofFun cornerId).step a y → a = y) ∧
    (∀ y b, (ofFun cornerId).step y b → b = y) ∧ (∀ y, ¬ (ofFun cornerId).FanIn y) ∧
    (∀ x y, (ofFun cornerId).Arrives y x ↔ x = y) ∧ Function.Injective cornerId := by
  refine ⟨fun y => (selfOnlyAt_ofFun_iff _ _).2 rfl, fun y a (h : y = a) => h.symm,
    fun y b (h : b = y) => h,
    fun y => not_fanIn_of_injective cornerId cornerId_bijective.1 (fun _ _ => Iff.rfl) y,
    fun x y => ?_, cornerId_bijective.1⟩
  rw [arrives_ofFun_iff]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, h⟩⟩
  rwa [show cornerId = id from rfl, Function.iterate_id] at hn

/-- `Statement:` in `ofFun swap` every point steps elsewhere, neither trap set has a member, no point
    has fan-in, and every point arrives at every point; `swap` is one-to-one. -/
theorem swap_cells :
    (∀ y, (ofFun swap).LeavesAt y) ∧ (∀ y, ¬ ∀ a, (ofFun swap).step a y → a = y) ∧
    (∀ y, ¬ ∀ b, (ofFun swap).step y b → b = y) ∧ (∀ y, ¬ (ofFun swap).FanIn y) ∧
    (∀ x y, (ofFun swap).Arrives y x) ∧ Function.Injective swap := by
  refine ⟨fun y => (leavesAt_ofFun_iff _ _).2 (by cases y <;> intro h <;> cases h),
    fun y h => ?_, fun y h => ?_,
    fun y => not_fanIn_of_injective swap swap_bijective.1 (fun _ _ => Iff.rfl) y,
    fun x y => (arrives_ofFun_iff _ _ _).2 ?_, swap_bijective.1⟩
  · cases y
    · exact absurd (h infty rfl) (by intro h; cases h)
    · exact absurd (h zero rfl) (by intro h; cases h)
  · cases y
    · exact absurd (h infty rfl) (by intro h; cases h)
    · exact absurd (h zero rfl) (by intro h; cases h)
  · cases x <;> cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- `Statement:` for `f g : Pole → Pole`, if `ofFun f` and `ofFun g` have the same points stepping to
    themselves only, then `f = g`. -/
theorem eq_of_selfOnlyAt_iff (f g : Pole → Pole)
    (h : ∀ y, (ofFun f).SelfOnlyAt y ↔ (ofFun g).SelfOnlyAt y) : f = g := by
  simp only [selfOnlyAt_ofFun_iff] at h
  funext y
  have hy := h y
  cases y <;> cases hf : f _ <;> cases hg : g _ <;> simp_all

/-- `Statement:` the set of points stepping to themselves only names the corner: `{zero}` gives
    `cornerZero`, `{infty}` gives `cornerInfty`, every point gives `cornerId`, no point gives `swap`. -/
theorem corner_of_selfOnlyAt (f : Pole → Pole) :
    ((∀ y, (ofFun f).SelfOnlyAt y ↔ y = zero) → f = cornerZero) ∧
    ((∀ y, (ofFun f).SelfOnlyAt y ↔ y = infty) → f = cornerInfty) ∧
    ((∀ y, (ofFun f).SelfOnlyAt y) → f = cornerId) ∧
    ((∀ y, ¬ (ofFun f).SelfOnlyAt y) → f = swap) := by
  refine ⟨fun h => eq_of_selfOnlyAt_iff _ _ fun y => (h y).trans ?_,
    fun h => eq_of_selfOnlyAt_iff _ _ fun y => (h y).trans ?_,
    fun h => eq_of_selfOnlyAt_iff _ _ fun y => iff_of_true (h y) ((selfOnlyAt_ofFun_iff _ _).2 rfl),
    fun h => eq_of_selfOnlyAt_iff _ _ fun y => iff_of_false (h y) ?_⟩
  · rw [selfOnlyAt_ofFun_iff]; cases y <;> simp [cornerZero]
  · rw [selfOnlyAt_ofFun_iff]; cases y <;> simp [cornerInfty]
  · rw [selfOnlyAt_ofFun_iff]; cases y <;> simp [swap]

/-- `Statement:` conjugating by `swap` exchanges `cornerZero` and `cornerInfty` and keeps `cornerId`
    and `swap`. -/
theorem swap_conj :
    swap ∘ cornerZero ∘ swap = cornerInfty ∧ swap ∘ cornerInfty ∘ swap = cornerZero ∧
    swap ∘ cornerId ∘ swap = cornerId ∧ swap ∘ swap ∘ swap = swap :=
  ⟨funext fun x => by cases x <;> rfl, funext fun x => by cases x <;> rfl,
    funext fun x => by cases x <;> rfl, funext fun x => by cases x <;> rfl⟩

/-- `Statement:` `swap` is a relation isomorphism (Mathlib `RelIso`) from the steps of
    `ofFun cornerZero` to the steps of `ofFun cornerInfty`. `Reading:` an EXCHANGE witness: the two
    collapse targets `zero` and `infty` are distinct points carried onto each other, as `rInv_swaps`
    exchanges 0 and ∞ on the sphere; not the coincidence witness. -/
def zeroInftyIso : (ofFun cornerZero).step ≃r (ofFun cornerInfty).step where
  toEquiv := ⟨swap, swap, swap_involutive.leftInverse, swap_involutive.rightInverse⟩
  map_rel_iff' := by
    intro a b
    show swap b = cornerInfty (swap a) ↔ b = cornerZero a
    cases a <;> cases b <;> simp [swap, cornerInfty, cornerZero]

/-- `Statement:` no relation isomorphism from the steps of `ofFun cornerId` to those of `ofFun swap`. -/
theorem not_iso_id_swap : IsEmpty ((ofFun cornerId).step ≃r (ofFun swap).step) :=
  ⟨fun e => by
    have h := (fixed_iff_of_relIso e zero).1 rfl
    generalize e zero = q at h
    cases q <;> simp [swap] at h⟩

/-- `Statement:` no relation isomorphism from the steps of `ofFun swap` to those of
    `ofFun cornerZero`. -/
theorem not_iso_swap_zero : IsEmpty ((ofFun swap).step ≃r (ofFun cornerZero).step) :=
  ⟨fun e => by
    have h := (fixed_iff_of_relIso e.symm zero).1 rfl
    generalize e.symm zero = q at h
    cases q <;> simp [swap] at h⟩

/-- `Statement:` no relation isomorphism from the steps of `ofFun cornerId` to those of
    `ofFun cornerZero`. -/
theorem not_iso_id_zero : IsEmpty ((ofFun cornerId).step ≃r (ofFun cornerZero).step) :=
  ⟨fun e => by
    have h0 := (fixed_iff_of_relIso e zero).1 rfl
    have h1 := (fixed_iff_of_relIso e infty).1 rfl
    have : zero = infty := e.injective (h0.symm.trans h1)
    cases this⟩

/-- `Statement:` up to relation isomorphism of the steps, the motions `ofFun f` for `f : Pole → Pole`
    fall in three classes, represented by `cornerId`, `swap` and `cornerZero`; `cornerInfty` is in
    the class of `cornerZero`; the three representatives are pairwise not isomorphic. `Reading:`
    EXCHANGE, as `zeroInftyIso`: the two collapses differ only in which point is named the target. -/
theorem three_classes :
    Nonempty ((ofFun cornerInfty).step ≃r (ofFun cornerZero).step) ∧
    IsEmpty ((ofFun cornerId).step ≃r (ofFun swap).step) ∧
    IsEmpty ((ofFun swap).step ≃r (ofFun cornerZero).step) ∧
    IsEmpty ((ofFun cornerId).step ≃r (ofFun cornerZero).step) ∧
    ∀ f : Pole → Pole, Nonempty ((ofFun f).step ≃r (ofFun cornerId).step) ∨
      Nonempty ((ofFun f).step ≃r (ofFun swap).step) ∨
      Nonempty ((ofFun f).step ≃r (ofFun cornerZero).step) := by
  refine ⟨⟨zeroInftyIso.symm⟩, not_iso_id_swap, not_iso_swap_zero, not_iso_id_zero, fun f => ?_⟩
  rcases four_corners_exhaustive f with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr ⟨RelIso.refl _⟩)
  · exact Or.inr (Or.inr ⟨zeroInftyIso.symm⟩)
  · exact Or.inl ⟨RelIso.refl _⟩
  · exact Or.inr (Or.inl ⟨RelIso.refl _⟩)

/-- `Statement:` `zero ↦ 0`, `infty ↦ 1`. -/
def poleRank : Pole → ℕ
  | zero => 0
  | infty => 1

/-- `Statement:` the view `zero ≤ infty`: the preorder lifted along `poleRank`. -/
abbrev poleView : Preorder Pole := Preorder.lift poleRank

/-- `Statement:` the view lifted along `poleRank ∘ swap`. -/
abbrev poleViewSwap : Preorder Pole := Preorder.lift (poleRank ∘ swap)

/-- `Statement:` `poleViewSwap` is `poleView` reversed: `x ≤ y` in the first iff `y ≤ x` in the
    second. -/
theorem poleView_swap_dual (x y : Pole) : poleViewSwap.le x y ↔ poleView.le y x := by
  show poleRank (swap x) ≤ poleRank (swap y) ↔ poleRank y ≤ poleRank x
  cases x <;> cases y <;> decide

/-- `Statement:` under `poleView`, OVER of `ofFun cornerZero` lowers and does not raise, OVER of
    `ofFun cornerInfty` raises and does not lower, `ofFun cornerId` does both, `ofFun swap` neither. -/
theorem corner_polarity :
    @StepLowers Pole (ofFun cornerZero) poleView.toLE ∧
    ¬ @StepRaises Pole (ofFun cornerZero) poleView.toLE ∧
    @StepRaises Pole (ofFun cornerInfty) poleView.toLE ∧
    ¬ @StepLowers Pole (ofFun cornerInfty) poleView.toLE ∧
    (@StepRaises Pole (ofFun cornerId) poleView.toLE ∧
      @StepLowers Pole (ofFun cornerId) poleView.toLE) ∧
    (¬ @StepRaises Pole (ofFun swap) poleView.toLE ∧
      ¬ @StepLowers Pole (ofFun swap) poleView.toLE) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro x y rfl; show poleRank zero ≤ poleRank x; cases x <;> decide
  · intro h; exact absurd (h infty zero rfl) (by decide)
  · rintro x y rfl; show poleRank x ≤ poleRank infty; cases x <;> decide
  · intro h; exact absurd (h zero infty rfl) (by decide)
  · intro x y h; show poleRank x ≤ poleRank y; rw [h]; exact Nat.le_refl _
  · intro x y h; show poleRank y ≤ poleRank x; rw [h]; exact Nat.le_refl _
  · intro h; exact absurd (h infty zero rfl) (by decide)
  · intro h; exact absurd (h zero infty rfl) (by decide)

/-- `Statement:` for every motion on `Pole`, OVER raises under `poleViewSwap` iff it lowers under
    `poleView` (`stepRaises_iff_of_dual`). -/
theorem pole_polarity_swap (M : Motion Pole) :
    @StepRaises Pole M poleViewSwap.toLE ↔ @StepLowers Pole M poleView.toLE :=
  stepRaises_iff_of_dual poleView.toLE poleViewSwap.toLE poleView_swap_dual M

/-- `Statement:` under `poleView`, `Pole` is in the both-ends cell of `PoleEnds`, with `zero` least,
    `infty` greatest, and `zero ≠ infty`. -/
theorem poleView_ends :
    @PoleEnds Pole poleView.toLE true true ∧ @IsBot Pole poleView.toLE zero ∧
    @IsTop Pole poleView.toLE infty ∧ zero ≠ infty := by
  have hb : @IsBot Pole poleView.toLE zero := fun y =>
    show poleRank zero ≤ poleRank y by cases y <;> decide
  have ht : @IsTop Pole poleView.toLE infty := fun y =>
    show poleRank y ≤ poleRank infty by cases y <;> decide
  exact ⟨⟨⟨fun _ => rfl, fun _ => ⟨_, hb⟩⟩, ⟨fun _ => rfl, fun _ => ⟨_, ht⟩⟩⟩, hb, ht,
    fun h => by cases h⟩

/-- `Statement:` under `poleViewSwap`, `Pole` is in the both-ends cell, with `infty` least and `zero`
    greatest. -/
theorem poleView_swap_ends :
    @PoleEnds Pole poleViewSwap.toLE true true ∧ @IsBot Pole poleViewSwap.toLE infty ∧
    @IsTop Pole poleViewSwap.toLE zero :=
  ⟨(poleEnds_of_dual poleView.toLE _ poleView_swap_dual true true).2 poleView_ends.1,
    fun y => (poleView_swap_dual _ y).2 (poleView_ends.2.2.1 y),
    fun y => (poleView_swap_dual y _).2 (poleView_ends.2.1 y)⟩

-- The `DecidableEq` binder is kept in the type on purpose: the map to `Pole` cases on `x = a`, and
-- the PurityCheck prints the footprint that binder buys.
set_option linter.unusedDecidableInType false in
/-- `Statement:` if a partial order with decidable equality has a least point `a`, a greatest point
    `b ≠ a`, and every point is `a` or `b`, an equivalence with `Pole` sends `a` to `zero`, `b` to
    `infty`, and preserves and reflects `≤` against `poleView`. -/
theorem two_point_both_ends_is_poleView {α : Type*} [PartialOrder α] [DecidableEq α] {a b : α}
    (ha : IsBot a) (hb : IsTop b) (hab : a ≠ b) (h2 : ∀ x, x = a ∨ x = b) :
    ∃ e : α ≃ Pole, e a = zero ∧ e b = infty ∧ ∀ x y, x ≤ y ↔ poleView.le (e x) (e y) := by
  let f : α → Pole := fun x => if x = a then zero else infty
  let g : Pole → α := fun p => match p with
    | zero => a
    | infty => b
  have hfa : f a = zero := ite_eq_left rfl
  have hfb : f b = infty := ite_eq_right (Ne.symm hab)
  refine ⟨⟨f, g, fun x => ?_, fun p => ?_⟩, hfa, hfb, fun x y => ?_⟩
  · rcases h2 x with rfl | rfl
    · rw [hfa]
    · rw [hfb]
  · cases p
    · exact hfa
    · exact hfb
  · show x ≤ y ↔ poleRank (f x) ≤ poleRank (f y)
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl
    · rw [hfa]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · rw [hfa, hfb]; exact ⟨fun _ => by decide, fun _ => ha _⟩
    · rw [hfa, hfb]
      exact ⟨fun h => absurd (le_antisymm (hb _) h) hab, fun h => absurd h (by decide)⟩
    · rw [hfb]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-! ### § VI. Negation on the double-negation layer

`dnegLayer P` places `¬¬P` at `zero` and `¬¬¬P` at `infty`, the two regular elements over `P`
(`dnegNucleus_isClosed_iff`, `ZeroParadox/Category/DoubleNegationNucleus.lean`); the layer is the
image of the double-negation modality `dnegNucleus`. -/

/-- `Statement:` `zero ↦ ¬¬P`, `infty ↦ ¬¬¬P`. -/
def dnegLayer (P : Prop) : Pole → Prop
  | zero => ¬¬P
  | infty => ¬¬¬P

/-- `Statement:` the negation of `dnegLayer P q` is equivalent to `dnegLayer P (swap q)`.
    `Reading:` on the two-element regular layer ONLY. Off it, negation on `Prop` is an involution only
    given excluded middle (`em_iff_all_props_regular`; constructively `P ↦ ¬¬P` is one-way, `dnegNucleus`); this is `swap`'s shape at a different level, never an
    identity, as `ZeroParadox/Computability/Occurrence.lean` § IV-c fences `flipPoles`. -/
theorem not_dnegLayer_iff (P : Prop) (q : Pole) : ¬ dnegLayer P q ↔ dnegLayer P (swap q) := by
  cases q
  · exact Iff.rfl
  · exact ⟨fun h hn => h (fun hnn => hnn hn), fun h hnnn => hnnn h⟩

/-- `Statement:` `dnegLayer P` is one-to-one (`¬¬P ≠ ¬¬¬P`, by `iff_not_self`), and `¬¬P` and `¬¬¬P`
    do not both hold. `Reading:` EXCHANGE, as `zeroInftyIso`: `not_dnegLayer_iff` carries two
    distinct propositions onto each other; not a coincidence witness. -/
theorem dnegLayer_injective_exclusive (P : Prop) :
    Function.Injective (dnegLayer P) ∧ ¬ (dnegLayer P zero ∧ dnegLayer P infty) := by
  refine ⟨fun a b h => ?_, fun ⟨h2, h3⟩ => h3 h2⟩
  cases a <;> cases b
  · rfl
  · exact absurd (iff_of_eq (h : (¬¬P) = ¬(¬¬P))) iff_not_self
  · exact absurd (iff_of_eq (h.symm : (¬¬P) = ¬(¬¬P))) iff_not_self
  · rfl

/-- `Statement:` for `f : Pole → Pole`, the negation of `dnegLayer P (f (swap q))` is equivalent to
    `dnegLayer P ((swap ∘ f ∘ swap) q)`: conjugating a map of the layer by negation is conjugating
    the corner by `swap` (`swap_conj`). -/
theorem not_dnegLayer_conj (P : Prop) (f : Pole → Pole) (q : Pole) :
    ¬ dnegLayer P (f (swap q)) ↔ dnegLayer P ((swap ∘ f ∘ swap) q) :=
  not_dnegLayer_iff P (f (swap q))

-- Statement: conjugated by negation, the collapse onto `¬¬P` (`cornerZero`) is the collapse onto
-- `¬¬¬P` (`cornerInfty`).
example (P : Prop) (q : Pole) :
    ¬ dnegLayer P (cornerZero (swap q)) ↔ dnegLayer P (cornerInfty q) := by
  rw [not_dnegLayer_conj, swap_conj.1]

/-- `Statement:` on the layer, negation applied twice is equivalent to the identity. -/
theorem not_not_dnegLayer_iff (P : Prop) (q : Pole) : ¬¬ dnegLayer P q ↔ dnegLayer P q :=
  (not_congr (not_dnegLayer_iff P q)).trans
    ((not_dnegLayer_iff P (swap q)).trans (by rw [swap_involutive q]))

-- Statement: negation is an order-reversing Galois connection of `Prop` with itself, from Mathlib's
-- Heyting-algebra `le_compl_comm` (no named `GaloisConnection` for it located by `exact?`, 2026-11-12).
example : GaloisConnection (OrderDual.toDual ∘ Not) (Not ∘ OrderDual.ofDual : Propᵒᵈ → Prop) :=
  fun a b => le_compl_comm (a := OrderDual.ofDual b) (b := a)

-- Statement: its `l_u_l_eq_l` is `¬¬¬a = ¬a` (Mathlib `compl_compl_compl`). Reading: the layer's two
-- points `¬¬P`, `¬¬¬P` lie in the image of this self-polarity's round trip `¬¬`.
example (a : Prop) : (¬¬¬a) = ¬a :=
  congrArg OrderDual.ofDual (GaloisConnection.l_u_l_eq_l
    (fun a b => le_compl_comm (a := OrderDual.ofDual b) (b := a) :
      GaloisConnection (OrderDual.toDual ∘ Not) (Not ∘ OrderDual.ofDual : Propᵒᵈ → Prop)) a)

-- Reading: off the layer, the way back `¬¬P → P` is `Decidable.of_not_not` for a decided `P`, and
-- for every `P` it is excluded middle (`em_iff_all_props_regular`, `em_iff_dnegNucleus_trivial`,
-- `ZeroParadox/Category/ExcludedMiddleBridge.lean`; scoped to `Prop`).

/-! ### § VII. Order direction and reversibility decide the corner -/

/-- `Statement:` a bijection of `Pole` monotone for `poleView` is `cornerId`. -/
theorem eq_cornerId_of_monotone_bijective (f : Pole → Pole) (hb : Function.Bijective f)
    (hm : @Monotone Pole Pole poleView poleView f) : f = cornerId := by
  rcases four_corners_exhaustive f with rfl | rfl | rfl | rfl
  · exact absurd hb.1 cornerZero_not_injective
  · exact absurd hb.1 cornerInfty_not_injective
  · rfl
  · exact absurd (hm (a := zero) (b := infty) (by decide)) (by decide)

/-- `Statement:` a bijection of `Pole` antitone for `poleView` is `swap`. -/
theorem eq_swap_of_antitone_bijective (f : Pole → Pole) (hb : Function.Bijective f)
    (ha : @Antitone Pole Pole poleView poleView f) : f = swap := by
  rcases four_corners_exhaustive f with rfl | rfl | rfl | rfl
  · exact absurd hb.1 cornerZero_not_injective
  · exact absurd hb.1 cornerInfty_not_injective
  · exact absurd (ha (a := zero) (b := infty) (by decide)) (by decide)
  · rfl

-- Statement: the converses: `cornerId` is monotone and `swap` antitone for `poleView`.
example : @Monotone Pole Pole poleView poleView cornerId ∧
    @Antitone Pole Pole poleView poleView swap :=
  ⟨fun _ _ h => h, fun x y h => by cases x <;> cases y <;> first | exact h | decide⟩

-- Statement: CONTROL: `cornerZero` and `cornerInfty` are both monotone AND antitone, so direction
-- alone does not decide the corner; bijectivity is load-bearing (`reversibility_split`).
example : @Monotone Pole Pole poleView poleView cornerZero ∧
    @Antitone Pole Pole poleView poleView cornerZero ∧
    @Monotone Pole Pole poleView poleView cornerInfty ∧
    @Antitone Pole Pole poleView poleView cornerInfty :=
  ⟨fun _ _ _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _,
    fun _ _ _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩

-- Reading: a case of the rigidity of well-ordered chains (finite ones are well-ordered), Mathlib
-- `OrderIso.unique_of_wellFoundedLT` and `OrderIso.subsingleton_of_wellFoundedLT'`; here for the
-- non-instance order `poleView`, as bijective plus a direction, with the CONTROL above pricing bijectivity.

-- Reading: an order-reversing map undone on its closed part (Mathlib `Concept.swapEquiv`, from
-- `gc_upperPolar_lowerPolar`, `Mathlib/Order/Concept.lean`) has `swap`'s shape at another level, never
-- an identity. `NInf.det_gi` (`ZeroParadox/Die.lean` § XXV) holds in both charts: between `ℕ → Bool`
-- and `NInf` a CARRIER change; on the two poles of each, `swap`'s shape.

end Pole

/-! ### § VIII. The four corners as the Belnap–Dunn values

`BelnapFour`, its support pair `toBoolPair` (told true, told false), the knowledge order `klLE`, the
truth order `trLE` and the negation `neg` follow `BelnapFour` in google-deepmind/formal-papers,
`PaperLib/Order/Lattice/BelnapBilattice.lean` at commit `73c76b4`. A corner's value is its pair
(`zero` fixed, `infty` fixed). -/

-- [ZP port] Lean 4.35: Mathlib's `Fintype` deriving handler needs the pre-4.35 defeq transparency.
set_option backward.isDefEq.respectTransparency false in
/-- `Statement:` the four Belnap–Dunn values: `f` told false only, `n` neither, `b` both, `t` true
    only. -/
inductive BelnapFour where
  | f
  | n
  | b
  | t
deriving DecidableEq, Fintype, Repr

namespace BelnapFour

/-- `Statement:` the support pair (told true, told false). -/
def toBoolPair : BelnapFour → Bool × Bool
  | f => (false, true)
  | n => (false, false)
  | b => (true, true)
  | t => (true, false)

/-- `Statement:` the knowledge order: both supports grow. -/
def klLE (x y : BelnapFour) : Prop :=
  ((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair x).2 → (toBoolPair y).2)

/-- `Statement:` the truth order: told-true grows, told-false shrinks. -/
def trLE (x y : BelnapFour) : Prop :=
  ((toBoolPair x).1 → (toBoolPair y).1) ∧ ((toBoolPair y).2 → (toBoolPair x).2)

instance : DecidableRel klLE := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidableRel trLE := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `Statement:` negation: exchanges `t` and `f`, fixes `b` and `n`. -/
def neg : BelnapFour → BelnapFour
  | f => t
  | n => n
  | b => b
  | t => f

/-- `Statement:` `neg x = x` iff `x` is `b` or `n`. -/
theorem neg_fixed_iff (x : BelnapFour) : neg x = x ↔ x = b ∨ x = n := by cases x <;> decide

/-- `Statement:` `n` is least and `b` greatest in the knowledge order. -/
theorem klLE_extremes (x : BelnapFour) : klLE n x ∧ klLE x b := by cases x <;> decide

/-- `Statement:` negation preserves and reflects the knowledge order. -/
theorem klLE_neg_iff (x y : BelnapFour) : klLE (neg x) (neg y) ↔ klLE x y := by
  cases x <;> cases y <;> decide

/-- `Statement:` negation reverses the truth order. -/
theorem trLE_neg_iff (x y : BelnapFour) : trLE (neg x) (neg y) ↔ trLE y x := by
  cases x <;> cases y <;> decide

end BelnapFour

namespace Pole

/-- `Statement:` a self-map of `Pole` to the value whose support pair is (`zero` fixed, `infty`
    fixed). -/
def toBelnap (g : Pole → Pole) : BelnapFour :=
  match decide (g zero = zero), decide (g infty = infty) with
  | true, false => .t
  | true, true => .b
  | false, false => .n
  | false, true => .f

/-- `Statement:` `cornerZero ↦ t`, `cornerInfty ↦ f`, `cornerId ↦ b`, `swap ↦ n`. -/
theorem toBelnap_corners :
    toBelnap cornerZero = .t ∧ toBelnap cornerInfty = .f ∧ toBelnap cornerId = .b ∧
      toBelnap swap = .n := ⟨rfl, rfl, rfl, rfl⟩

/-- `Statement:` the support pair of `toBelnap g` is (`g zero = zero`, `g infty = infty`), decided. -/
theorem toBoolPair_toBelnap (g : Pole → Pole) :
    (toBelnap g).toBoolPair = (decide (g zero = zero), decide (g infty = infty)) := by
  rcases four_corners_exhaustive g with rfl | rfl | rfl | rfl <;> rfl

/-- `Statement:` `t ↦ cornerZero`, `f ↦ cornerInfty`, `b ↦ cornerId`, `n ↦ swap`. -/
def ofBelnap : BelnapFour → Pole → Pole
  | .t => cornerZero
  | .f => cornerInfty
  | .b => cornerId
  | .n => swap

/-- `Statement:` `toBelnap` is an equivalence with inverse `ofBelnap`. -/
def belnapEquiv : (Pole → Pole) ≃ BelnapFour where
  toFun := toBelnap
  invFun := ofBelnap
  left_inv g := by rcases four_corners_exhaustive g with rfl | rfl | rfl | rfl <;> rfl
  right_inv x := by cases x <;> rfl

/-- `Statement:` `klLE (toBelnap g) (toBelnap h)` iff every point `g` fixes, `h` fixes. -/
theorem klLE_toBelnap_iff (g h : Pole → Pole) :
    BelnapFour.klLE (toBelnap g) (toBelnap h) ↔ ∀ p, g p = p → h p = p := by
  have e : (∀ p, g p = p → h p = p) ↔
      (g zero = zero → h zero = zero) ∧ (g infty = infty → h infty = infty) :=
    ⟨fun H => ⟨H zero, H infty⟩, fun H p => by cases p; exacts [H.1, H.2]⟩
  rw [e]
  rcases four_corners_exhaustive g with rfl | rfl | rfl | rfl <;>
    rcases four_corners_exhaustive h with rfl | rfl | rfl | rfl <;> decide

-- Reading (cited, not claimed): a value as the subset of {1, 0} a formula is related to is Dunn's
-- two-valued semantics, Omori and Wansing, "40 years of FDE: An Introductory Overview", Studia Logica
-- 105 (2017) 1021-1049, § 2.1, Def. 3 and Remark 5, p. 1023 (Dunn, Philosophical Studies 29 (1976),
-- as cited there; for FDE itself p. 1021 cites Belnap and Dunn together, [6,7,10]); `klLE` is
-- inclusion of those subsets, here of the sets of fixed points, with 1 for `zero` fixed and 0 for
-- `infty` fixed (`toBoolPair_toBelnap`).

/-- `Statement:` `trLE (toBelnap g) (toBelnap h)` iff `g` fixing `zero` gives `h` fixing it and `h`
    fixing `infty` gives `g` fixing it. -/
theorem trLE_toBelnap_iff (g h : Pole → Pole) :
    BelnapFour.trLE (toBelnap g) (toBelnap h) ↔
      (g zero = zero → h zero = zero) ∧ (h infty = infty → g infty = infty) := by
  rcases four_corners_exhaustive g with rfl | rfl | rfl | rfl <;>
    rcases four_corners_exhaustive h with rfl | rfl | rfl | rfl <;> decide

/-- `Statement:` conjugating by `swap` is negation: `toBelnap (swap ∘ g ∘ swap) = neg (toBelnap g)`. -/
theorem toBelnap_swap_conj (g : Pole → Pole) :
    toBelnap (swap ∘ g ∘ swap) = BelnapFour.neg (toBelnap g) := by
  rcases four_corners_exhaustive g with rfl | rfl | rfl | rfl <;> rfl

/-- `Statement:` every `Prop`-valued predicate on `Pole` is the fixed-point predicate of some corner
    iff excluded middle holds. -/
theorem fixedSet_surj_iff_em :
    (∀ P : Pole → Prop, ∃ g : Pole → Pole, ∀ p, P p ↔ g p = p) ↔ ∀ Q : Prop, Q ∨ ¬ Q := by
  constructor
  · intro h Q
    obtain ⟨g, hg⟩ := h fun p => match p with
      | zero => Q
      | infty => False
    have hz := hg zero
    by_cases hq : g zero = zero
    · exact Or.inl (hz.2 hq)
    · exact Or.inr fun q => hq (hz.1 q)
  · intro em P
    rcases em (P zero) with h0 | h0 <;> rcases em (P infty) with h1 | h1
    · exact ⟨cornerId, fun p => by
        cases p
        exacts [⟨fun _ => rfl, fun _ => h0⟩, ⟨fun _ => rfl, fun _ => h1⟩]⟩
    · exact ⟨cornerZero, fun p => by
        cases p
        exacts [⟨fun _ => rfl, fun _ => h0⟩, ⟨fun h => absurd h h1, fun h => nomatch h⟩]⟩
    · exact ⟨cornerInfty, fun p => by
        cases p
        exacts [⟨fun h => absurd h h0, fun h => nomatch h⟩, ⟨fun _ => rfl, fun _ => h1⟩]⟩
    · exact ⟨swap, fun p => by
        cases p
        exacts [⟨fun h => absurd h h0, fun h => nomatch h⟩, ⟨fun h => absurd h h1, fun h => nomatch h⟩]⟩

-- Statement: `trLE` is reflexive, transitive and antisymmetric, with `f` least and `t` greatest.
-- Reading (cited, not claimed): formal counterpart `BelnapFour.instDistribLattice` (`le := trLE`) and
-- `BelnapFour.instBoundedOrder` of google-deepmind/formal-papers
-- (`PaperLib/Order/Lattice/BelnapBilattice.lean`, commit `73c76b4`).
example : (∀ x, BelnapFour.trLE x x) ∧
    (∀ x y z, BelnapFour.trLE x y → BelnapFour.trLE y z → BelnapFour.trLE x z) ∧
    (∀ x y, BelnapFour.trLE x y → BelnapFour.trLE y x → x = y) ∧
    (∀ x, BelnapFour.trLE .f x ∧ BelnapFour.trLE x .t) := by decide

-- Statement: negation moves `f` and `t` and fixes `n` and `b`. Reading: `trLE_neg_iff` reverses the
-- truth order; read as the partial order of the `example` above, a fixed end would leave one point
-- (`eq_of_antitone_involutive_isBot`, `ZeroParadox/Die.lean` § XV). `klLE_neg_iff` keeps the knowledge
-- order, whose ends it fixes.
example : BelnapFour.neg .f ≠ .f ∧ BelnapFour.neg .t ≠ .t ∧
    BelnapFour.neg .n = .n ∧ BelnapFour.neg .b = .b := by decide

end Pole

-- The `DecidableEq` binder is kept on purpose: it decides `g a = a` with no axioms.
set_option linter.unusedDecidableInType false in
/-- `Statement:` the forward direction of `Pole.fixedSet_surj_iff_em` on any inhabited type with
    decidable equality: if every `Prop`-valued predicate is some self-map's fixed-point predicate,
    excluded middle holds. -/
theorem fixedSet_surj_imp_em {α : Type*} [DecidableEq α] [Nonempty α] :
    (∀ P : α → Prop, ∃ g : α → α, ∀ p, P p ↔ g p = p) → ∀ Q : Prop, Q ∨ ¬ Q := by
  intro h Q
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨g, hg⟩ := h fun _ => Q
  exact if hq : g a = a then Or.inl ((hg a).2 hq) else Or.inr fun q => hq ((hg a).1 q)

-- Reading (cited, not claimed): the same argument as Constable and Moczydlowski, "Extracting Programs
-- from Constructive HOL Proofs via IZF Set-Theoretic Semantics", LMCS 4(3:5) (2008), arXiv:0806.1281,
-- Lemma 3.1 ("If P(1) = 2, then for any φ, φ or ¬φ"): the proof shape and the conclusion are shared,
-- the hypotheses are not. Theirs assumes every subset of 1 is 0 or 1; ours, on an inhabited type with
-- decidable equality, that every predicate is some self-map's fixed-point set, which fails on `Unit`
-- (the control below).

-- Statement: CONTROL: on `Unit` the hypothesis fails: `fun _ => False` is no fixed-point set.
example : ¬ ∀ P : Unit → Prop, ∃ g : Unit → Unit, ∀ p, P p ↔ g p = p := fun h => by
  obtain ⟨g, hg⟩ := h fun _ => False
  exact (hg ()).2 rfl

-- Statement: CONTROL: on `Empty` the hypothesis holds vacuously.
-- Reading: so `Nonempty` is needed for the axiom-free proof: `Classical.em` proves it without, and an axiom-free proof would give excluded middle on `Empty`.
example : ∀ P : Empty → Prop, ∃ g : Empty → Empty, ∀ p, P p ↔ g p = p :=
  fun _ => ⟨id, fun p => p.elim⟩

end ZeroParadox

section PurityCheck
open ZeroParadox.Pole
#print axioms card_representations
#print axioms four_corners_exhaustive
#print axioms four_corners_distinct
#print axioms swap_involutive
#print axioms reversibility_split
#print axioms cornerZero_cells
#print axioms cornerInfty_cells
#print axioms cornerId_cells
#print axioms swap_cells
#print axioms eq_of_selfOnlyAt_iff
#print axioms corner_of_selfOnlyAt
#print axioms swap_conj
#print axioms zeroInftyIso
#print axioms not_iso_id_swap
#print axioms not_iso_swap_zero
#print axioms not_iso_id_zero
#print axioms three_classes
#print axioms poleRank
#print axioms poleView
#print axioms poleViewSwap
#print axioms poleView_swap_dual
#print axioms corner_polarity
#print axioms pole_polarity_swap
#print axioms poleView_ends
#print axioms poleView_swap_ends
#print axioms two_point_both_ends_is_poleView
#print axioms dnegLayer
#print axioms not_dnegLayer_iff
#print axioms dnegLayer_injective_exclusive
#print axioms not_dnegLayer_conj
#print axioms not_not_dnegLayer_iff
#print axioms eq_cornerId_of_monotone_bijective
#print axioms eq_swap_of_antitone_bijective
#print axioms ZeroParadox.BelnapFour
#print axioms ZeroParadox.BelnapFour.toBoolPair
#print axioms ZeroParadox.BelnapFour.klLE
#print axioms ZeroParadox.BelnapFour.trLE
#print axioms ZeroParadox.BelnapFour.neg
#print axioms ZeroParadox.BelnapFour.neg_fixed_iff
#print axioms ZeroParadox.BelnapFour.klLE_extremes
#print axioms ZeroParadox.BelnapFour.klLE_neg_iff
#print axioms ZeroParadox.BelnapFour.trLE_neg_iff
#print axioms toBelnap
#print axioms toBelnap_corners
#print axioms toBoolPair_toBelnap
#print axioms ofBelnap
#print axioms belnapEquiv
#print axioms klLE_toBelnap_iff
#print axioms trLE_toBelnap_iff
#print axioms toBelnap_swap_conj
#print axioms fixedSet_surj_iff_em
#print axioms ZeroParadox.fixedSet_surj_imp_em
end PurityCheck
