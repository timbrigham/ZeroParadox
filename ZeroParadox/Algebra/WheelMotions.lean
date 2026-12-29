-- three maps on the wheel of fractions of a commutative ring at its nonzero elements: add one, times `c`, reciprocal. `0·/0` is the only element fixed by both add one and the reciprocal, and for `c ≠ 0` none of the three sends another element to it. What a test for zero costs: "every fixed point of add one is `/0` or `0·/0`" holds iff every element is zero or not, and "wherever `x + x` and `2x` differ, `x = /0`" iff equality with zero is stable. No `Classical.choice`.
import ZeroParadox.Algebra.WheelFrac

/-!
# Add one, times c and the reciprocal on the wheel of fractions

## Engineer's Take

A ZP-J wheel sub-file. See the Engineer's Take in `ZeroParadox/Algebra/Wheel.lean`.

---

## Formal Overview (AI-assisted)

`S` is the nonzero elements of `K` (`hS`); `hc`: a nonzero factor cancels; `hr`: a square is zero only at zero.
With excluded middle both sides of each equivalence of § III hold: see the PurityCheck and `WheelMotions.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.WheelMotions

variable {K : Type*} [CommRing K] {S : Submonoid K}

/-! ## § I. The maps, and which classes are `/0` and `0·/0` -/

/-- `Statement:` `x ↦ x + 1`. -/
def addOne (x : WheelFrac S) : WheelFrac S := Wheel.wadd x Wheel.wone

/-- `Statement:` `x ↦ x · c`. -/
def scale (c : K) (x : WheelFrac S) : WheelFrac S := Wheel.wmul x (mk S (c, 1))

/-- `Statement:` `[a, b] + 1 = [a + b, b]`. -/
theorem addOne_mk (a b : K) : addOne (mk S (a, b)) = mk S (a + b, b) := by
  show mk S (a * 1 + 1 * b, b * 1) = _
  rw [mul_one, one_mul, mul_one]

/-- `Statement:` `[a, b] · c = [a * c, b]`. -/
theorem scale_mk (c a b : K) : scale c (mk S (a, b)) = mk S (a * c, b) := by
  show mk S (a * c, b * 1) = _
  rw [mul_one]

/-- `Statement:` `[a, b] = 0·/0` iff `a = 0` and `b = 0`. -/
theorem mk_eq_bot_iff (hS : ∀ a, a ∈ S ↔ a ≠ 0) (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0) (a b : K) :
    mk S (a, b) = wheelBot ↔ a = 0 ∧ b = 0 := by
  have e : (wheelBot : WheelFrac S) = mk S (0, 0) := by
    show mk S (0 * 1, 1 * 0) = _
    rw [zero_mul, mul_zero]
  rw [e]
  constructor
  · intro h
    obtain ⟨s, hs, t, _, h1, h2⟩ := Quotient.exact h
    exact ⟨hc _ _ ((hS s).1 hs) (h1.trans (mul_zero t)), hc _ _ ((hS s).1 hs) (h2.trans (mul_zero t))⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `Statement:` `[a, b] = /0` iff `a ≠ 0` and `b = 0`. -/
theorem mk_eq_inf_iff (hS : ∀ a, a ∈ S ↔ a ≠ 0) (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0) (a b : K) :
    mk S (a, b) = wheelInf ↔ a ≠ 0 ∧ b = 0 := by
  show mk S (a, b) = mk S (1, 0) ↔ _
  constructor
  · intro h
    obtain ⟨s, hs, t, ht, h1, h2⟩ := Quotient.exact h
    replace h1 : s * a = t * 1 := h1
    exact ⟨fun h0 => (hS t).1 ht (by rw [← mul_one t, ← h1, h0, mul_zero]),
      hc _ _ ((hS s).1 hs) (h2.trans (mul_zero t))⟩
  · rintro ⟨ha, rfl⟩
    exact Quotient.sound ⟨1, S.one_mem, a, (hS a).2 ha, (one_mul a).trans (mul_one a).symm,
      (mul_zero _).trans (mul_zero _).symm⟩

/-! ## § II. `0·/0`, with no test for zero -/

/-- `Statement:` if add one fixes `[a, b]`, then `b = 0`. -/
theorem den_eq_zero (hS : ∀ a, a ∈ S ↔ a ≠ 0) (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0)
    (hr : ∀ b : K, b * b = 0 → b = 0) {a b : K} (h : addOne (mk S (a, b)) = mk S (a, b)) : b = 0 := by
  rw [addOne_mk] at h
  obtain ⟨s, hs, t, _, h1, h2⟩ := Quotient.exact h
  replace h1 : s * (a + b) = t * a := h1
  replace h2 : s * b = t * b := h2
  have e : s * (b * b) = 0 := by
    have e1 : s * a * b + s * b * b = t * a * b := by rw [← h1, mul_add, add_mul]
    have e2 : t * a * b = s * a * b := by rw [mul_right_comm, ← h2, mul_right_comm]
    rw [← mul_assoc]; exact left_eq_add.1 (e1.trans e2).symm
  exact hr b (hc _ _ ((hS s).1 hs) e)

/-- `Statement:` `0·/0` is the only element fixed by both add one and the reciprocal. -/
theorem common_fixed_iff (hS : ∀ a, a ∈ S ↔ a ≠ 0) (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0)
    (hr : ∀ b : K, b * b = 0 → b = 0) (x : WheelFrac S) :
    (addOne x = x ∧ Wheel.winv x = x) ↔ x = wheelBot := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨a, b⟩ := p
    change (addOne (mk S (a, b)) = mk S (a, b) ∧ mk S (b, a) = mk S (a, b)) ↔ mk S (a, b) = _
    rw [mk_eq_bot_iff hS hc]
    constructor
    · rintro ⟨h, h'⟩
      have hb := den_eq_zero hS hc hr h
      subst hb
      obtain ⟨s, hs, t, _, _, h2⟩ := Quotient.exact h'
      exact ⟨hc _ _ ((hS s).1 hs) (h2.trans (mul_zero t)), rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨by rw [addOne_mk, add_zero], rfl⟩

/-- `Statement:` for `c ≠ 0`, none of add one, times `c`, reciprocal sends an element other than `0·/0`
    to `0·/0`; each fixes `0·/0`. -/
theorem eq_bot_iff_of_map (hS : ∀ a, a ∈ S ↔ a ≠ 0) (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0)
    {c : K} (h0 : c ≠ 0) (x : WheelFrac S) : (addOne x = wheelBot ↔ x = wheelBot) ∧
      (scale c x = wheelBot ↔ x = wheelBot) ∧ (Wheel.winv x = wheelBot ↔ x = wheelBot) := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨a, b⟩ := p
    change (addOne (mk S (a, b)) = _ ↔ mk S (a, b) = _) ∧ (scale c (mk S (a, b)) = _ ↔ mk S (a, b) = _) ∧
      (mk S (b, a) = _ ↔ mk S (a, b) = _)
    simp only [addOne_mk, scale_mk, mk_eq_bot_iff hS hc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, and_comm⟩
    · rintro ⟨h, rfl⟩; exact ⟨(add_zero a).symm.trans h, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨add_zero _, rfl⟩
    · rintro ⟨h, hb⟩; exact ⟨hc _ _ h0 ((mul_comm c a).trans h), hb⟩
    · rintro ⟨rfl, hb⟩; exact ⟨zero_mul _, hb⟩

-- Statement: CONTROL, `c ≠ 0` is used: times `0` sends `/0` to `0·/0`, for every `S`.
example : scale 0 (wheelInf : WheelFrac S) = wheelBot := by
  show mk S (1 * 0, 0 * 1) = mk S (0 * 1, 1 * 0)
  simp

-- Statement: CONTROL, addition of two elements: `/0 + /0 = 0·/0`, for every `S`.
example : Wheel.wadd (wheelInf : WheelFrac S) wheelInf = wheelBot := by
  show mk S (1 * 0 + 1 * 0, 0 * 0) = mk S (0 * 1, 1 * 0)
  simp

/-! ## § III. What a test for zero costs -/

/-- `Statement:` add one fixes `/0` and `0·/0`, for every `S`. -/
theorem addOne_inf_bot : addOne (wheelInf : WheelFrac S) = wheelInf ∧
    addOne (wheelBot : WheelFrac S) = wheelBot := by
  refine ⟨?_, ?_⟩
  · change addOne (mk S (1, 0)) = mk S (1, 0); rw [addOne_mk, add_zero]
  · change addOne (mk S (0 * 1, 1 * 0)) = mk S (0 * 1, 1 * 0); rw [addOne_mk, mul_zero, add_zero]

/-- `Statement:` every fixed point of add one is `/0` or `0·/0`, iff every element of `K` is `0` or not
    (`K` is discrete). -/
theorem addOne_fixed_iff_discrete (hS : ∀ a, a ∈ S ↔ a ≠ 0) (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0)
    (hr : ∀ b : K, b * b = 0 → b = 0) :
    (∀ x : WheelFrac S, addOne x = x → x = wheelInf ∨ x = wheelBot) ↔ ∀ a : K, a = 0 ∨ a ≠ 0 := by
  constructor
  · intro H a
    rcases H (mk S (a, 0)) (by rw [addOne_mk, add_zero]) with h | h
    · exact .inr ((mk_eq_inf_iff hS hc _ _).1 h).1
    · exact .inl ((mk_eq_bot_iff hS hc _ _).1 h).1
  · intro H x
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨a, b⟩ := p
      intro h
      have hb : b = 0 := den_eq_zero hS hc hr h
      exact (H a).elim (fun ha => .inr ((mk_eq_bot_iff hS hc _ _).2 ⟨ha, hb⟩))
        fun ha => .inl ((mk_eq_inf_iff hS hc _ _).2 ⟨ha, hb⟩)

/-- `Statement:` if `1 + 1 ≠ 0`, then `x + x` and `x · (1 + 1)` differ at `/0`. -/
theorem double_inf_ne (hS : ∀ a, a ∈ S ↔ a ≠ 0) (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0)
    (h2 : (1 + 1 : K) ≠ 0) :
    Wheel.wadd (wheelInf : WheelFrac S) wheelInf ≠ scale (1 + 1) wheelInf := by
  change mk S (1 * 0 + 1 * 0, 0 * 0) ≠ scale (1 + 1) (mk S (1, 0))
  rw [scale_mk, (mk_eq_bot_iff hS hc _ _).2 ⟨by rw [mul_zero, add_zero], mul_zero 0⟩]
  exact fun h => h2 (by rw [← one_mul (1 + 1 : K)]; exact ((mk_eq_bot_iff hS hc _ _).1 h.symm).1)

/-- `Statement:` let `1 + 1 ≠ 0`. Wherever `x + x` and `x · (1 + 1)` differ, `x = /0`; this holds iff
    `¬¬ b = 0` gives `b = 0` for every `b` of `K` (equality on `K` is stable). -/
theorem double_differ_iff_stable (hS : ∀ a, a ∈ S ↔ a ≠ 0)
    (hc : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0) (h2 : (1 + 1 : K) ≠ 0) :
    (∀ x : WheelFrac S, Wheel.wadd x x ≠ scale (1 + 1) x → x = wheelInf) ↔
      ∀ b : K, ¬¬ b = 0 → b = 0 := by
  constructor
  · intro H b hb
    refine ((mk_eq_inf_iff hS hc 1 b).1 (H (mk S (1, b)) fun h => hb fun h0 => ?_)).2
    subst h0
    exact double_inf_ne hS hc h2 h
  · intro H x
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨a, b⟩ := p
      change mk S (a * b + a * b, b * b) ≠ scale (1 + 1) (mk S (a, b)) → mk S (a, b) = _
      rw [scale_mk]
      intro h
      have hb : b = 0 := H b fun hb => h (Quotient.sound ⟨1, S.one_mem, b, (hS b).2 hb, by
        show 1 * (a * b + a * b) = b * (a * (1 + 1))
        rw [one_mul, mul_add, mul_one, mul_add, mul_comm b a], one_mul _⟩)
      subst hb
      refine (mk_eq_inf_iff hS hc _ _).2 ⟨fun ha => h ?_, rfl⟩
      subst ha
      rw [zero_mul, zero_mul, add_zero]

-- Statement: CONTROL, `1 + 1 ≠ 0` is used: if `1 + 1 = 0`, the two agree at `/0`.
example (h2 : (1 + 1 : K) = 0) :
    Wheel.wadd (wheelInf : WheelFrac S) wheelInf = scale (1 + 1) wheelInf := by
  change mk S (1 * 0 + 1 * 0, 0 * 0) = scale (1 + 1) (mk S (1, 0))
  rw [scale_mk, h2]; simp

-- Statement: the hypotheses can be met: a nontrivial commutative ring in which `a * b = 0` gives `a = 0`
-- or `b = 0` has such an `S`, and satisfies `hc` and `hr`.
example (R : Type*) [CommRing R] [NoZeroDivisors R] [Nontrivial R] :
    (∃ T : Submonoid R, ∀ a, a ∈ T ↔ a ≠ 0) ∧ (∀ a b : R, a ≠ 0 → a * b = 0 → b = 0) ∧
      ∀ b : R, b * b = 0 → b = 0 :=
  ⟨⟨{ carrier := {a | a ≠ 0}, one_mem' := one_ne_zero, mul_mem' := mul_ne_zero }, fun _ => Iff.rfl⟩,
    fun _ _ h h' => (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero h').resolve_left h,
    fun _ h => (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero h).elim id id⟩

end ZeroParadox.WheelMotions

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.WheelMotions
#print axioms addOne
#print axioms scale
#print axioms addOne_mk
#print axioms scale_mk
#print axioms mk_eq_bot_iff
#print axioms mk_eq_inf_iff
#print axioms den_eq_zero
#print axioms common_fixed_iff
#print axioms eq_bot_iff_of_map
#print axioms addOne_inf_bot
#print axioms addOne_fixed_iff_discrete
#print axioms double_inf_ne
#print axioms double_differ_iff_stable
end PurityCheck
