-- one additive group `G` with one extra point, two ways: an absorbing point (the error value of a common meadow) or a new additive identity (`WithZero G`). The relation "`y = x + z` for some `z`" of the first is the converse of that of the second, under the bijection that exchanges the extra points and fixes `G`; for nontrivial `G` no injective map matches them unreversed. With both points adjoined, exchanging them reverses the relation.
import ZeroParadox.Algebra.TwoZeros

/-!
# An absorbing point and a new identity: converse reachability

## Engineer's Take

A companion to `ZeroParadox/Algebra/TwoZeros.lean`. See the Engineer's Take there.

---

## Formal Overview (AI-assisted)

Each relation, turned round, is Green's preorder of a Clifford semigroup. The relations are converse; the additions are not
isomorphic for nontrivial `G`. Credits: `AdjoinedConverse.md`.
-/

set_option maxHeartbeats 400000

open ZeroParadox.TwoZeros

namespace ZeroParadox.AdjoinedConverse

variable {G : Type*}

/-! ## § I. The two relations -/

/-- `Statement:` addition on `G` with an absorbing point `none`. -/
def errAdd [Add G] : Option G → Option G → Option G
  | some p, some q => some (p + q)
  | _, _ => none

/-- `Statement:` the motion on `Option G` whose step from `x` goes to every `errAdd x z`. -/
def errStep (G : Type*) [Add G] : Motion (Option G) :=
  Motion.ofTotal id (fun _ => rfl) (fun x y => ∃ z, y = errAdd x z)

/-- `Statement:` the motion on `WithZero G` whose step from `x` goes to every `x + z`, the new zero
    allowed as `z` (`addAny` of `TwoZeros.lean` allows only `z` in `G`). -/
def zeroStep (G : Type*) [Add G] : Motion (WithZero G) :=
  Motion.ofTotal id (fun _ => rfl) (fun x y => ∃ z, y = x + z)

/-- `Statement:` with the absorbing point, `x` steps to `y` iff `x = none` gives `y = none`. -/
theorem errStep_iff [AddGroup G] (x y : Option G) : (errStep G).step x y ↔ (x = none → y = none) := by
  constructor
  · rintro ⟨z, rfl⟩ rfl; rfl
  · intro h
    rcases x with _ | a
    · exact ⟨none, h rfl⟩
    · rcases y with _ | b
      · exact ⟨none, rfl⟩
      · exact ⟨some (-a + b), by simp [errAdd]⟩

/-- `Statement:` with the new zero, `x` steps to `y` iff `y = 0` gives `x = 0`, `0` the new zero. -/
theorem zeroStep_iff [AddGroup G] (x y : WithZero G) : (zeroStep G).step x y ↔ (y = 0 → x = 0) := by
  constructor
  · rintro ⟨z, h⟩ rfl
    exact ((add_eq_zero_iff _ _).1 h.symm).1
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => exact ⟨y, (zero_add y).symm⟩
    | coe a =>
      induction y using WithZero.recZeroCoe with
      | zero => exact absurd (h rfl) WithZero.coe_ne_zero
      | coe b => exact ⟨((-a + b : G) : WithZero G), by rw [withZero_coe_add, add_neg_cancel_left]⟩

/-! ## § II. Converse, and only converse -/

/-- `Statement:` the bijection taking the absorbing point to the new zero and fixing `G`. -/
def swapPoint : Option G ≃ WithZero G := Equiv.refl _

/-- `Statement:` INVERSION: `y` steps to `x` with the absorbing point iff `x` steps to `y` with the new
    zero, points matched by `swapPoint`. -/
theorem errStep_converse [AddGroup G] (x y : Option G) :
    (errStep G).step y x ↔ (zeroStep G).step (swapPoint x) (swapPoint y) :=
  (errStep_iff y x).trans (zeroStep_iff (swapPoint x) (swapPoint y)).symm

/-- `Statement:` for nontrivial `G` no injective map, so no bijection, matches the two relations without the
    reversal. -/
theorem no_unreversed_match [AddGroup G] [Nontrivial G] (e : Option G → WithZero G)
    (he : Function.Injective e) :
    ¬ ∀ x y : Option G, (errStep G).step x y ↔ (zeroStep G).step (e x) (e y) := fun h => by
  have k : ∀ c : G, e (some c) = 0 := fun c => by
    have hn : e (some c) ≠ 0 → False := fun hn => Option.some_ne_none c
      ((errStep_iff _ _).1 ((h _ _).2 ((zeroStep_iff (e none) (e (some c))).2 fun h0 => absurd h0 hn)) rfl)
    generalize e (some c) = w at hn
    induction w using WithZero.recZeroCoe with
    | zero => rfl
    | coe g => exact (hn WithZero.coe_ne_zero).elim
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab (Option.some.inj (he ((k a).trans (k b).symm)))

-- Statement: CONTROL: it is the relation that is reversed, not the addition: for nontrivial `G` no
-- bijection carries one addition to the other.
example [AddGroup G] [Nontrivial G] (e : Option G ≃ WithZero G) :
    ¬ ∀ x y : Option G, e (errAdd x y) = e x + e y := fun h => by
  have k : ∀ w : WithZero G, e none = e none + w := fun w => by
    have := h none (e.symm w)
    rwa [e.apply_symm_apply] at this
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  generalize e none = u at k
  induction u using WithZero.recZeroCoe with
  | zero => exact WithZero.coe_ne_zero ((k (a : WithZero G)).trans (zero_add _)).symm
  | coe c => exact ha (left_eq_add.1 (WithZero.coe_inj.1 (k (a : WithZero G))))

/-! ## § III. Both points at once -/

/-- `Statement:` addition on `WithZero G` with an absorbing point `none`. -/
def bothAdd [Add G] : Option (WithZero G) → Option (WithZero G) → Option (WithZero G) := errAdd

/-- `Statement:` the motion whose step from `x` goes to every `bothAdd x z`. -/
def bothStep (G : Type*) [Add G] : Motion (Option (WithZero G)) := errStep (WithZero G)

/-- `Statement:` `x` steps to `y` iff the absorbing point is not left and the new zero is not entered. -/
theorem bothStep_iff [AddGroup G] (x y : Option (WithZero G)) :
    (bothStep G).step x y ↔ (x = none → y = none) ∧ (y = some 0 → x = some 0) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨by rintro rfl; rfl, fun h => ?_⟩
    rcases x with _ | x <;> rcases z with _ | z <;> simp only [errAdd, reduceCtorEq] at h
    rw [((add_eq_zero_iff _ _).1 (Option.some_inj.1 h)).1]
  · rintro ⟨h1, h2⟩
    rcases x with _ | x
    · exact ⟨none, h1 rfl⟩
    · rcases y with _ | y
      · exact ⟨none, rfl⟩
      · obtain ⟨z, hz⟩ := (zeroStep_iff x y).2 fun h => Option.some_inj.1 (h2 (congrArg some h))
        exact ⟨some z, congrArg some hz⟩

/-- `Statement:` exchange the new zero and the absorbing point, and fix `G`. -/
def exchange : Option (WithZero G) → Option (WithZero G)
  | none => some 0
  | some x => WithZero.recZeroCoe none (fun a => some (a : WithZero G)) x

/-- `Statement:` the exchange is an involution. -/
theorem exchange_involutive : Function.Involutive (exchange (G := G)) := by
  rintro (_ | x)
  · rfl
  · induction x using WithZero.recZeroCoe <;> rfl

/-- `Statement:` INVERSION: with both points adjoined, the exchange reverses the relation. -/
theorem bothStep_exchange [AddGroup G] (x y : Option (WithZero G)) :
    (bothStep G).step y x ↔ (bothStep G).step (exchange x) (exchange y) := by
  have a : ∀ z : Option (WithZero G), exchange z = none ↔ z = some 0 := fun z =>
    ⟨fun h => by rw [← exchange_involutive z, h]; rfl, fun h => by rw [h]; rfl⟩
  have b : ∀ z : Option (WithZero G), exchange z = some 0 ↔ z = none := fun z =>
    ⟨fun h => by rw [← exchange_involutive z, h]; rfl, fun h => by rw [h]; rfl⟩
  rw [bothStep_iff, bothStep_iff, a, a, b, b]
  exact and_comm

end ZeroParadox.AdjoinedConverse

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.AdjoinedConverse
#print axioms errAdd
#print axioms errStep
#print axioms zeroStep
#print axioms errStep_iff
#print axioms zeroStep_iff
#print axioms swapPoint
#print axioms errStep_converse
#print axioms no_unreversed_match
#print axioms bothAdd
#print axioms bothStep
#print axioms bothStep_iff
#print axioms exchange
#print axioms exchange_involutive
#print axioms bothStep_exchange
end PurityCheck
