import ZeroParadox.Algebra.Wheel
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic

/-!
# The Wheel of Fractions `⊙_S A` (Carlström 2001:11, pp. 4-5; semirings, p. 22)

## Engineer's Take

A ZP-J wheel sub-file. See the Engineer's Take in `ZeroParadox/Algebra/Wheel.lean`.

---

## Formal Overview
`⊙_S A = (A × A) / ≡_S`, giving `/0 = ∞` and `0·/0 = ⊥`, with `∞ ≠ ⊥` when `0 ∉ S` — the wheel, not the meadow,
with the infinite element /0 and the absorbing element 0·/0 kept apart. **Status: complete**, `sorry`-free, every `Wheel` axiom; `instWheel` and
`inf_ne_bot` are `Classical.choice`-free (`[propext, Quot.sound]`). Construction and argument: `ZeroParadox/Algebra/WheelFrac.md`.
-/

namespace ZeroParadox

open ZeroParadox

set_option maxHeartbeats 400000

variable {A : Type*} [CommSemiring A] (S : Submonoid A)

/-- The wheel-of-fractions relation `≡_S` on `A × A`. -/
def rel (p q : A × A) : Prop :=
  ∃ s ∈ S, ∃ s' ∈ S, s * p.1 = s' * q.1 ∧ s * p.2 = s' * q.2

/-- `≡_S` is an equivalence relation (Carlström p.10; refl uses `1 ∈ S`, trans uses closure of `S`). -/
def srel : Setoid (A × A) where
  r := rel S
  iseqv := {
    refl := fun p => ⟨1, S.one_mem, 1, S.one_mem, rfl, rfl⟩
    symm := fun ⟨s, hs, s', hs', h1, h2⟩ => ⟨s', hs', s, hs, h1.symm, h2.symm⟩
    trans := fun ⟨s, hs, s', hs', a1, a2⟩ ⟨t, ht, t', ht', b1, b2⟩ =>
      ⟨t * s, S.mul_mem ht hs, t' * s', S.mul_mem ht' hs',
        by rw [mul_assoc, a1, mul_left_comm, b1, mul_left_comm, mul_assoc],
        by rw [mul_assoc, a2, mul_left_comm, b2, mul_left_comm, mul_assoc]⟩
  }

/-- The wheel of fractions `⊙_S A = (A × A) / ≡_S`. -/
abbrev WheelFrac := Quotient (srel S)

/-- Class of a pair `[x, y]`. -/
def mk (p : A × A) : WheelFrac S := Quotient.mk (srel S) p

/-- Addition: `[x,y] + [x',y'] = [x·y' + x'·y, y·y']`. -/
def waddF : WheelFrac S → WheelFrac S → WheelFrac S :=
  Quotient.lift₂ (fun p q => mk S (p.1 * q.2 + q.1 * p.2, p.2 * q.2)) (by
    rintro p q p' q' ⟨s, hs, s', hs', hp1, hp2⟩ ⟨t, ht, t', ht', hq1, hq2⟩
    refine Quotient.sound ⟨s * t, S.mul_mem hs ht, s' * t', S.mul_mem hs' ht', ?_, ?_⟩
    · calc (s * t) * (p.1 * q.2 + q.1 * p.2)
          = (s * p.1) * (t * q.2) + (t * q.1) * (s * p.2) := by ring
        _ = (s' * p'.1) * (t' * q'.2) + (t' * q'.1) * (s' * p'.2) := by rw [hp1, hp2, hq1, hq2]
        _ = (s' * t') * (p'.1 * q'.2 + q'.1 * p'.2) := by ring
    · calc (s * t) * (p.2 * q.2) = (s * p.2) * (t * q.2) := by ring
        _ = (s' * p'.2) * (t' * q'.2) := by rw [hp2, hq2]
        _ = (s' * t') * (p'.2 * q'.2) := by ring)

/-- Multiplication: `[x,y]·[x',y'] = [x·x', y·y']`. -/
def wmulF : WheelFrac S → WheelFrac S → WheelFrac S :=
  Quotient.lift₂ (fun p q => mk S (p.1 * q.1, p.2 * q.2)) (by
    rintro p q p' q' ⟨s, hs, s', hs', hp1, hp2⟩ ⟨t, ht, t', ht', hq1, hq2⟩
    refine Quotient.sound ⟨s * t, S.mul_mem hs ht, s' * t', S.mul_mem hs' ht', ?_, ?_⟩
    · calc (s * t) * (p.1 * q.1) = (s * p.1) * (t * q.1) := by ring
        _ = (s' * p'.1) * (t' * q'.1) := by rw [hp1, hq1]
        _ = (s' * t') * (p'.1 * q'.1) := by ring
    · calc (s * t) * (p.2 * q.2) = (s * p.2) * (t * q.2) := by ring
        _ = (s' * p'.2) * (t' * q'.2) := by rw [hp2, hq2]
        _ = (s' * t') * (p'.2 * q'.2) := by ring)

/-- Reciprocal / involution: `/[x,y] = [y,x]`. -/
def winvF : WheelFrac S → WheelFrac S :=
  Quotient.lift (fun p => mk S (p.2, p.1)) (by
    rintro p p' ⟨s, hs, s', hs', hp1, hp2⟩
    exact Quotient.sound ⟨s, hs, s', hs', hp2, hp1⟩)

/-- **Main result:** `⊙_S A` is a wheel (Carlström 2001:11, Def 1.1, pp. 4-5). Every axiom of the
    ZP `Wheel` typeclass proved (Carlström's eight axioms, two commutative-monoid axioms unbundled). -/
instance instWheel : Wheel (WheelFrac S) where
  wadd := waddF S
  wmul := wmulF S
  winv := winvF S
  wzero := mk S (0, 1)
  wone := mk S (1, 1)
  wadd_assoc := by
    intro x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wadd_comm := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wadd_zero := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wmul_assoc := by
    intro x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wmul_comm := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wmul_one := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  winv_winv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => rfl  -- `/(/[x,y]) = [x,y]` holds definitionally (swap twice)
  winv_wmul := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => rfl  -- `/(x·y) = /x · /y` holds definitionally (both reduce to `[bd, ac]`)
  weak_distrib := by
    intro x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wheel_id := by
    intro x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wzero_mul_wzero := by
    apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wadd_zeromul_mul := by
    intro x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  winv_add_zeromul := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring
  wadd_zeroinv_absorb := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a => apply Quotient.sound; refine ⟨1, S.one_mem, 1, S.one_mem, ?_, ?_⟩ <;> ring

/-- `Statement:` in `⊙_S A`, the infinity element `/0` and the absorbing element `0·/0` are
    distinct iff `0 ∉ S`: the wheel (not meadow) behaviour, `∞ ≠ ⊥ₗ`. -/
theorem inf_ne_bot : (0 : A) ∉ S ↔ wheelInf (W := WheelFrac S) ≠ wheelBot := by
  refine ⟨fun h0 h => ?_, fun h h0 => h (Quotient.sound ⟨0, h0, 0, h0, by simp, by simp⟩)⟩
  obtain ⟨s, hs, s', hs', e1, _⟩ := Quotient.exact h
  have hs0 : s = 0 := by simpa using e1
  exact h0 (hs0 ▸ hs)

/-! ## § The involutive fork, and why it does NOT unify with the ordered μ/ν fork

`fixed_pole_forces_collapse` below witnesses the involutive-fork-with-a-fixed-pole row of the wall
taxonomy (`ZeroParadox/Settheory/Wall.md`): **if the involution fixes the pole, the two poles
coincide.** ⚠ That is a much SMALLER statement than Carlström Prop. 4.4 off the same antecedent — do
not present the collapse as a framework finding. Why the two forks are different species, the prior art and the standard names: `ZeroParadox/Algebra/WheelFrac.md`. -/

/-- An **involutive fork**: an involution `dual` together with two poles it swaps. The wheel / Riemann
    fork (`z ↦ 1/z` swapping `0 ↔ ∞`) is the motivating instance.

    ⚠ **Name collision — "fork" now carries three unrelated senses.** Mathlib's
    `CategoryTheory.Limits.Fork` is an equalizer diagram; the framework's own μ/ν *fixed-point* fork
    (`ZeroParadox/Settheory/FixedPointFork.lean`) is a third. Nothing here is an instance of either.
    The full name `InvolutiveFork` is load-bearing — do not shorten it to `Fork` at any use site, and
    read "the categorical machinery" in the § above as *categorical* in the loose sense, not as a
    reference to `Limits.Fork`. -/
structure InvolutiveFork (α : Type*) where
  dual : α → α
  dual_invol : Function.Involutive dual
  pole₀ : α
  pole₁ : α
  swap : dual pole₀ = pole₁

namespace InvolutiveFork

variable {α : Type*} (F : InvolutiveFork α)

/-- The fork is **collapsed** when its two poles coincide (the diagonal point). -/
def Collapsed : Prop := F.pole₀ = F.pole₁

/-- **Collapse criterion.** The poles coincide iff `pole₀` is a fixed point of the involution.
    Parallel to the ordered fork's `fork_collapse_iff` — but honestly shallower: this proof is
    `eq_comm` after the swap, where the ordered collapse is Knaster–Tarski-deep. -/
theorem collapsed_iff_fixed : F.Collapsed ↔ F.dual F.pole₀ = F.pole₀ := by
  unfold Collapsed
  rw [F.swap]
  exact eq_comm

end InvolutiveFork

/-- **The wheel is an involutive fork.** `Statement:` **INVERSION** — the involution `winv`
    (`z ↦ 1/z`) *exchanges* the poles `0` and `∞ = /0` (`wheelInf`), and is an involution. Both halves
    are in the definition below: `swap := rfl` gives `winv wzero = wheelInf`, and `dual_invol` is
    `Wheel.winv_winv` (W7). This is the 0↔∞ exchange, not a coincidence of two readings at one
    object — contrast `epsilon0_min_eq_max`. Reuses the ZP-custom `Wheel` class plus native
    `Function.Involutive`. -/
def wheelFork (W : Type*) [Wheel W] : InvolutiveFork W where
  dual := Wheel.winv
  dual_invol := Wheel.winv_winv
  pole₀ := Wheel.wzero
  pole₁ := wheelInf
  swap := rfl

/-- In the wheel of fractions the fork poles `0` and `∞` are distinct iff `0 ∉ S` — the same
    condition as `inf_ne_bot`, but for the `{0, ∞}` involution 2-cycle (`inf_ne_bot` is the
    *different* `{∞, ⊥}` pair). Choice-free, mirroring `inf_ne_bot`'s proof. -/
theorem wheelFrac_fork_open :
    (0 : A) ∉ S ↔ (Wheel.wzero : WheelFrac S) ≠ (wheelInf : WheelFrac S) := by
  refine ⟨fun h0 h => ?_, fun h h0 => h (Quotient.sound ⟨0, h0, 0, h0, by simp, by simp⟩)⟩
  obtain ⟨s, hs, s', hs', e1, _⟩ := Quotient.exact h
  have hs'0 : s' = 0 := by simpa using e1.symm
  exact h0 (hs'0 ▸ hs')

/-- Restated through the abstraction: the wheel-of-fractions `InvolutiveFork` is NOT collapsed iff
    `0 ∉ S`, so `Collapsed` is not a property every `InvolutiveFork` has: for `0 ∉ S` this instance is
    open, choice-free. `InvolutiveFork α` itself is inhabited on every inhabited `α` and on no empty one
    (the two `example`s after this theorem). -/
theorem wheelFork_not_collapsed :
    (0 : A) ∉ S ↔ ¬ (wheelFork (WheelFrac S)).Collapsed :=
  wheelFrac_fork_open S

-- Statement: every inhabited type carries an `InvolutiveFork` (the identity, both poles at one point).
example {α : Type*} (a : α) : InvolutiveFork α :=
  ⟨id, fun _ => rfl, a, a, rfl⟩

-- Statement: control, no empty type carries one.
example {α : Type*} [IsEmpty α] : IsEmpty (InvolutiveFork α) :=
  ⟨fun F => IsEmpty.false F.pole₀⟩

/-- **The obstruction, Lean-witnessed.** An involutive fork whose pole is a FIXED point of the
    involution — the ordered-fork condition — is necessarily COLLAPSED. Hence the involutive and
    ordered forks coincide only at the diagonal point: they are different species. This is the
    no-go witness for that condition-set: hypothesis *the pole is fixed by the involution*,
    conclusion *the poles coincide*. ⚠ It proves **no** universal negative about typeclasses —
    "no non-vacuous unifier exists" quantifies over all possible typeclasses and is not a Lean
    statement at all. -/
theorem fixed_pole_forces_collapse {α : Type*} (F : InvolutiveFork α)
    (h : F.dual F.pole₀ = F.pole₀) : F.Collapsed :=
  F.collapsed_iff_fixed.mpr h

/-- **The COLLAPSED side is inhabited, by Mathlib's own `inv_zero`.** `Statement:` every
    `GroupWithZero` carries an `InvolutiveFork` with `dual = Inv.inv` and `pole₀ = 0`, and it is
    `Collapsed`. `dual`/`pole₀` are PINNED, or an identity involution satisfies it and it witnesses
    nothing. Why it matters and the meadow reading: `ZeroParadox/Algebra/WheelFrac.md`. -/
example (G : Type*) [GroupWithZero G] :
    ∃ F : InvolutiveFork G, F.dual = Inv.inv ∧ F.pole₀ = 0 ∧ F.Collapsed :=
  ⟨{ dual := Inv.inv, dual_invol := inv_inv, pole₀ := 0, pole₁ := (0 : G)⁻¹, swap := rfl },
    rfl, rfl, (InvolutiveFork.collapsed_iff_fixed _).mpr inv_zero⟩

/-! ## § The common meadow `ℚ_a`, beside the wheel

Bergstra & Ponse, *Division by Zero in Common Meadows*, arXiv:1406.6878v4 (cited below as BP): §2.1
(p. 4) defines `ℚ_a` with `|ℚ_a| = |ℚ| ∪ {â}`, where *"Application of any function to the additional
value returns that same value"*; Table 2 (p. 5) gives axioms (13) `0⁻¹ = a` and (14) `x + a = a`;
Prop. 2.2.1 (pp. 5-6) derives (e13) `(x⁻¹)⁻¹ = x + 0·x⁻¹`, (e14) `x·a = a` and (e16) `a⁻¹ = a`. The
carrier here is `Option ℚ`, ℚ with one adjoined point, `none` the additional value `a`. Bergstra &
Tucker, *The Wheel of Rational Numbers as an Abstract Data Type*, WADT 2020, LNCS 12669, §1 (pp. 13-14)
set common meadows beside the wheel. ⚠ `ℚ_a` under its own inverse is not a wheel (`cm_not_involutive`),
and nothing here relates the two structures (BP §4, p. 14: *"we have not yet found a structural connection"*). -/

section CommonMeadow

/-- Inverse on `ℚ_a`: `a ↦ a`, `0 ↦ a`, `q ↦ q⁻¹` otherwise. -/
def cmInv : Option ℚ → Option ℚ
  | none => none
  | some q => if q = 0 then none else some q⁻¹

/-- Addition on `ℚ_a`: rational addition, and `a` whenever either argument is `a`. -/
def cmAdd : Option ℚ → Option ℚ → Option ℚ
  | some p, some q => some (p + q)
  | _, _ => none

/-- Multiplication on `ℚ_a`: rational multiplication, and `a` whenever either argument is `a`. -/
def cmMul : Option ℚ → Option ℚ → Option ℚ
  | some p, some q => some (p * q)
  | _, _ => none

/-- `Statement:` BP axiom (13), Table 2 p. 5, on this model: `0⁻¹ = a`. -/
theorem cm_inv_zero : cmInv (some 0) = none := by simp [cmInv]

/-- `Statement:` BP axiom (14), Table 2 p. 5, on this model: `x + a = a`. -/
theorem cm_add_a (x : Option ℚ) : cmAdd x none = none := by cases x <;> rfl

/-- `Statement:` BP (e14), Prop. 2.2.1 p. 6, on this model: `x · a = a`. -/
theorem cm_mul_a (x : Option ℚ) : cmMul x none = none := by cases x <;> rfl

/-- `Statement:` BP (e16), Prop. 2.2.1 p. 6, on this model: `a⁻¹ = a`. -/
theorem cm_inv_a : cmInv none = none := rfl

/-- `Statement:` BP (e13), Prop. 2.2.1 p. 5, on this model: `(x⁻¹)⁻¹ = x + 0·x⁻¹`. -/
theorem cm_inv_inv (x : Option ℚ) : cmInv (cmInv x) = cmAdd x (cmMul (some 0) (cmInv x)) := by
  rcases x with _ | q
  · rfl
  · by_cases hq : q = 0
    · subst hq; simp [cmInv, cmAdd, cmMul]
    · simp [cmInv, cmAdd, cmMul, hq]

/-- `Statement:` under `Motion.ofFun cmInv`, `a` steps only to itself. -/
theorem cm_a_selfOnly : (Motion.ofFun cmInv).SelfOnlyAt none :=
  (Motion.selfOnlyAt_ofFun_iff _ _).2 rfl

/-- `Statement:` under `Motion.ofFun cmInv`, `0` steps to `a` and `a` does not step to `0`.
    `Reading:` a one-way arrow, where the wheel's inversion exchanges `0` and `∞`. -/
theorem cm_zero_one_way : (Motion.ofFun cmInv).step (some 0) none ∧
    ¬ (Motion.ofFun cmInv).step none (some 0) := by
  refine ⟨by simp [Motion.ofFun, Motion.ofTotal, cmInv], ?_⟩
  simp [Motion.ofFun, Motion.ofTotal, cmInv]

/-- `Statement:` `cmInv` is not an involution: `(0⁻¹)⁻¹ = a ≠ 0` (BP §1, p. 2). -/
theorem cm_not_involutive : cmInv (cmInv (some 0)) ≠ some 0 := by simp [cmInv]

/-- `Statement:` exactly two points step into `a` under `cmInv`: `a` itself and `0`. -/
theorem cm_preimage_a (x : Option ℚ) : cmInv x = none ↔ x = none ∨ x = some 0 := by
  rcases x with _ | q
  · simp [cmInv]
  · by_cases hq : q = 0 <;> simp [cmInv, hq]

/-- `Statement:` with OVER `x → x + z` for some `z` (`cmAdd`), `a` steps only to itself and every
    point steps to `a`. -/
theorem cm_a_absorbs :
    (Motion.ofTotal (id : Option ℚ → Option ℚ) (fun _ => rfl)
      (fun x y => ∃ z, y = cmAdd x z)).SelfOnlyAt none ∧
    ∀ x : Option ℚ, (Motion.ofTotal (id : Option ℚ → Option ℚ) (fun _ => rfl)
      (fun x y => ∃ z, y = cmAdd x z)).step x none := by
  refine ⟨⟨⟨none, rfl⟩, fun b ⟨z, hz⟩ => by rw [hz]; cases z <;> rfl⟩, fun x => ⟨none, ?_⟩⟩
  cases x <;> rfl

-- Statement: one adjoined point, two shapes. On `Option ℚ` (`none` the adjoined point), the inversion
-- exchanging `0` and `none` is an involution, and `cmInv` (`0 ↦ none`, `none ↦ none`) is not.
example : (∀ x : Option ℚ,
      (fun y : Option ℚ => match y with | none => some 0 | some q => if q = 0 then none else some q⁻¹)
        ((fun y : Option ℚ => match y with | none => some 0 | some q => if q = 0 then none else some q⁻¹) x)
        = x) ∧
    ¬ ∀ x : Option ℚ, cmInv (cmInv x) = x :=
  ⟨fun x => by
    rcases x with _ | q
    · simp
    · by_cases hq : q = 0
      · subst hq; simp
      · simp [hq],
   fun h => cm_not_involutive (h _)⟩

-- Statement: no adjoined point, two shapes. On ℚ, Mathlib's `x⁻¹` (`0⁻¹ = 0`) is an involution, and
-- `0⁻¹ = 1` (the one-based inverse) is not; the value `1` it gives `0` does not absorb addition,
-- where `cmInv`'s `none` does (`cm_add_a`).
example : Function.Involutive (fun q : ℚ => q⁻¹) ∧
    ¬ Function.Involutive (fun q : ℚ => if q = 0 then (1 : ℚ) else q⁻¹) ∧
    (1 : ℚ) + 1 ≠ 1 :=
  ⟨inv_inv, fun h => by have := h 0; simp at this, by norm_num⟩

end CommonMeadow

/-! ## § Three distinct points in a non-trivial wheel

Carlström 2001:11, Prop. 4.4 (PDF p. 27, printed p. 25): *"If any two of the elements 0, 1, /0 and
0/0 are equal in a wheel H, then H is trivial."* The statement below is three of its six pairs, those
not involving `1`; the Lean proofs are ours, and every route passes through `0·/0 = 0`.
`ZeroParadox/Algebra/Wheel.lean` § V carries the `/0 = 0·/0` and `/0 = 0` legs as anonymous examples. -/

section WheelDistinct

variable {W : Type*} [Wheel W]

/-- `Statement:` in any wheel, `0·/0 = 0` makes every two elements equal (W14 then W3). -/
theorem wheel_trivial_of_bot_eq_zero (h : (wheelBot : W) = Wheel.wzero) : ∀ x y : W, x = y := by
  have hz : ∀ x : W, x = Wheel.wzero := by
    intro x
    have h14 : Wheel.wadd x (wheelBot (W := W)) = wheelBot := Wheel.wadd_zeroinv_absorb x
    rw [h, Wheel.wadd_zero] at h14
    exact h14
  intro x y; rw [hz x, hz y]

/-- `Statement:` in a wheel with two distinct elements, `0`, `/0` and `0·/0` are pairwise distinct. -/
theorem wheel_three_distinct (hnt : ∃ x y : W, x ≠ y) :
    (wheelInf : W) ≠ Wheel.wzero ∧ (wheelBot : W) ≠ Wheel.wzero ∧ (wheelInf : W) ≠ wheelBot := by
  obtain ⟨x, y, hxy⟩ := hnt
  have hb : Wheel.winv (wheelBot (W := W)) = wheelBot := by
    show Wheel.winv (Wheel.wmul (Wheel.wzero : W) (Wheel.winv Wheel.wzero))
        = Wheel.wmul (Wheel.wzero : W) (Wheel.winv Wheel.wzero)
    rw [Wheel.winv_wmul, Wheel.winv_winv, Wheel.wmul_comm]
  refine ⟨fun h => hxy ?_, fun h => hxy (wheel_trivial_of_bot_eq_zero h x y), fun h => hxy ?_⟩
  · refine wheel_trivial_of_bot_eq_zero ?_ x y
    show Wheel.wmul (Wheel.wzero : W) (Wheel.winv Wheel.wzero) = Wheel.wzero
    have h' : Wheel.winv (Wheel.wzero : W) = Wheel.wzero := h
    rw [h', Wheel.wzero_mul_wzero]
  · refine wheel_trivial_of_bot_eq_zero ?_ x y
    have hc := congrArg Wheel.winv h
    rw [hb, winv_wheelInf] at hc
    exact hc.symm

-- Statement: control, the concrete wheel `ZPWheelElem` is non-trivial, so the theorem bites there.
example : (wheelInf : ZPWheelElem) ≠ Wheel.wzero ∧ (wheelBot : ZPWheelElem) ≠ Wheel.wzero ∧
    (wheelInf : ZPWheelElem) ≠ wheelBot :=
  wheel_three_distinct ⟨.inf, .bot, zpw_inf_ne_bot⟩

end WheelDistinct

/-! ## Purity check -/

section PurityCheck
#print axioms instWheel
#print axioms inf_ne_bot
#print axioms InvolutiveFork.collapsed_iff_fixed
#print axioms wheelFrac_fork_open
#print axioms wheelFork_not_collapsed
#print axioms fixed_pole_forces_collapse
-- `cmAdd`, `cmMul` and the declarations through them report `Classical.choice`; at the pinned
-- Mathlib `#print axioms Rat.add` and `#print axioms Rat.mul` report it too, and `cmInv` does not.
#print axioms cmInv
#print axioms cmAdd
#print axioms cmMul
#print axioms cm_inv_zero
#print axioms cm_add_a
#print axioms cm_mul_a
#print axioms cm_inv_a
#print axioms cm_inv_inv
#print axioms cm_a_selfOnly
#print axioms cm_zero_one_way
#print axioms cm_not_involutive
#print axioms cm_preimage_a
#print axioms cm_a_absorbs
#print axioms wheel_trivial_of_bot_eq_zero
#print axioms wheel_three_distinct
end PurityCheck

end ZeroParadox
