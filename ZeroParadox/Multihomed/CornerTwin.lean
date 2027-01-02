-- the three swaps of the corners `0`, `1`, `∞`: in every field the three-point role they define has two instances, the corners and the harmonic points `1/2`, `2`, `-1`, when `2 ≠ 0` and `3 ≠ 0`, and one otherwise; closure under two of the swaps is enough to test for an instance, and under one iff the field has only `0` and `1`; over `ℚ` a relabeling exchanging the two is a strict isomorphism of the die motion of the swaps; for the one-map motions of doubling, squaring and the majority vote, no strict isomorphism sends `0` to a harmonic point; credits in `CornerTwin.md`.
import ZeroParadox.Die
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# The corners of the line and their twin

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

The role "three points kept by the three corner swaps" and its instances, and the die motion of the swaps. Scope,
sources, search: `CornerTwin.md`.
-/

set_option maxHeartbeats 400000

open scoped OnePoint

namespace ZeroParadox.CornerTwin

/-- `Statement:` decidable equality on `OnePoint K`, from `Option K`. -/
abbrev decEqOnePoint {K : Type*} [DecidableEq K] : DecidableEq (OnePoint K) :=
  inferInstanceAs (DecidableEq (Option K))
attribute [local instance] decEqOnePoint

/-! ## § I. The corner role, over any field -/

section Field
variable {K : Type*} [Field K] [DecidableEq K]

/-- `Statement:` the swap of `0` and `1` on the projective line (the line with `∞` added): `x ↦ 1 - x`, fixing `∞`. -/
def s01 : OnePoint K → OnePoint K
  | ∞ => ∞
  | OnePoint.some x => OnePoint.some (1 - x)
/-- `Statement:` the swap of `0` and `∞`: `x ↦ x⁻¹` off `0`. -/
def s0i : OnePoint K → OnePoint K
  | ∞ => OnePoint.some 0
  | OnePoint.some x => if x = 0 then ∞ else OnePoint.some x⁻¹
/-- `Statement:` the swap of `1` and `∞`: `x ↦ x / (x - 1)` off `1`. -/
def s1i : OnePoint K → OnePoint K
  | ∞ => OnePoint.some 1
  | OnePoint.some x => if x = 1 then ∞ else OnePoint.some (x / (x - 1))

/-- `Statement:` the corners `∞`, `0`, `1`. -/
def corners : Finset (OnePoint K) := {(∞ : OnePoint K), OnePoint.some 0, OnePoint.some 1}
/-- `Statement:` the harmonic points `1/2`, `2`, `-1`. -/
def trio : Finset (OnePoint K) := {OnePoint.some 2⁻¹, OnePoint.some 2, OnePoint.some (-1)}

/-- `Statement:` the corner role: three points, carried into themselves by the three swaps, each swap fixing one of them. -/
structure Instance (S : Finset (OnePoint K)) : Prop where
  three : S.card = 3
  c01 : ∀ y ∈ S, s01 y ∈ S
  c0i : ∀ y ∈ S, s0i y ∈ S
  c1i : ∀ y ∈ S, s1i y ∈ S
  r01 : ∃ y ∈ S, s01 y = y
  r0i : ∃ y ∈ S, s0i y = y
  r1i : ∃ y ∈ S, s1i y = y

/-- `Statement:` the corners are three points in every field. -/
theorem card_corners : (corners : Finset (OnePoint K)).card = 3 := by
  rw [corners, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [OnePoint.infty_ne_coe]

/-- `Statement:` the corners fill the role in every field. -/
theorem corners_instance : Instance (corners : Finset (OnePoint K)) := by
  refine ⟨card_corners, ?_, ?_, ?_, ⟨∞, by simp [corners], rfl⟩,
    ⟨OnePoint.some 1, by simp [corners], by simp [s0i]⟩,
    ⟨OnePoint.some 0, by simp [corners], by simp [s1i]⟩⟩ <;>
  · intro y hy
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [corners, s01, s0i, s1i]

/-- `Statement:` an instance containing a corner is the corners. -/
theorem corner_closure {S : Finset (OnePoint K)} (h : Instance S) {y : OnePoint K} (hy : y ∈ S)
    (hc : y ∈ corners) : S = corners := by
  have sub : corners ⊆ S := by
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · have a := h.c0i _ hy
      have b := h.c1i _ hy
      intro z hz
      simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hy
      · exact a
      · exact b
    · have a : (∞ : OnePoint K) ∈ S := by simpa [s0i] using h.c0i _ hy
      have b : OnePoint.some (1 : K) ∈ S := by simpa [s01] using h.c01 _ hy
      intro z hz
      simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact a
      · exact hy
      · exact b
    · have a : OnePoint.some (0 : K) ∈ S := by simpa [s01] using h.c01 _ hy
      have b : (∞ : OnePoint K) ∈ S := by simpa [s1i] using h.c1i _ hy
      intro z hz
      simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact b
      · exact a
      · exact hy
  symm
  exact Finset.eq_of_subset_of_card_le sub (by rw [h.three, card_corners])

omit [DecidableEq K] in
/-- `Statement:` a point the swap of `0` and `1` fixes is `∞`, or `1/2` with `2 ≠ 0`. -/
theorem fix01 (y : OnePoint K) (h : s01 y = y) :
    y = ∞ ∨ ((2 : K) ≠ 0 ∧ y = OnePoint.some 2⁻¹) := by
  induction y using OnePoint.rec with
  | infty => left; rfl
  | coe x =>
    right
    have e : 1 - x = x := OnePoint.coe_eq_coe.1 h
    have h2 : (2 : K) * x = 1 := by linear_combination -e
    have h20 : (2 : K) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; exact zero_ne_one h2
    exact ⟨h20, OnePoint.coe_eq_coe.2 (eq_inv_of_mul_eq_one_right h2)⟩

/-- `Statement:` when `2 ≠ 0`, an instance containing `1/2` contains the harmonic points. -/
theorem half_closure {S : Finset (OnePoint K)} (h2 : (2 : K) ≠ 0) (h : Instance S)
    (hy : OnePoint.some 2⁻¹ ∈ S) : trio ⊆ S := by
  have k : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have n1 : (2 : K)⁻¹ ≠ 1 := by
    intro e; rw [e, mul_one] at k; exact one_ne_zero (by linear_combination k)
  have a : OnePoint.some (2 : K) ∈ S := by
    have := h.c0i _ hy
    simpa [s0i, h2] using this
  have b : OnePoint.some (-1 : K) ∈ S := by
    have := h.c1i _ hy
    have e1 : (2 : K)⁻¹ - 1 = -(2⁻¹) := by linear_combination k
    have e2 : (2 : K)⁻¹ / ((2 : K)⁻¹ - 1) = -1 := by
      rw [e1, div_neg, div_self (inv_ne_zero h2)]
    simp only [s1i, ite_eq_right n1, e2] at this
    exact this
  intro z hz
  simp only [trio, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact hy
  · exact a
  · exact b

/-- `Statement:` an instance is the corners, or `2 ≠ 0` and it contains the harmonic points. -/
theorem classify {S : Finset (OnePoint K)} (h : Instance S) :
    S = corners ∨ ((2 : K) ≠ 0 ∧ trio ⊆ S) := by
  obtain ⟨a, ha, fa⟩ := h.r01
  rcases fix01 a fa with rfl | ⟨h2, rfl⟩
  · left; exact corner_closure h ha (by simp [corners])
  · right; exact ⟨h2, half_closure h2 h ha⟩

/-- `Statement:` when `2 ≠ 0` and `3 ≠ 0`, the harmonic points are three points. -/
theorem card_trio (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (trio : Finset (OnePoint K)).card = 3 := by
  have k : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have n1 : (2 : K)⁻¹ ≠ 2 := by
    intro e; rw [e] at k; exact h3 (by linear_combination k)
  have n2 : (2 : K)⁻¹ ≠ -1 := by
    intro e; rw [e] at k; exact h3 (by linear_combination -k)
  have n3 : (2 : K) ≠ -1 := fun e => h3 (by linear_combination e)
  rw [trio, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton, OnePoint.coe_eq_coe]; exact n3
  · simp only [Finset.mem_insert, Finset.mem_singleton, OnePoint.coe_eq_coe, not_or]; exact ⟨n1, n2⟩

/-- `Statement:` when `2 ≠ 0` and `3 ≠ 0`, the harmonic points fill the role. -/
theorem trio_instance (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Instance (trio : Finset (OnePoint K)) := by
  have k : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have n1 : (2 : K)⁻¹ ≠ 1 := by
    intro e; rw [e, mul_one] at k; exact one_ne_zero (by linear_combination k)
  have n21 : (2 : K) ≠ 1 := fun e => one_ne_zero (by linear_combination e)
  have nm : (-1 : K) ≠ 1 := fun e => h2 (by linear_combination -e)
  have nm0 : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have e01 : (1 : K) - 2⁻¹ = 2⁻¹ := by linear_combination -k
  have e1i : (2 : K)⁻¹ / ((2 : K)⁻¹ - 1) = -1 := by
    rw [show (2 : K)⁻¹ - 1 = -(2⁻¹) by linear_combination k, div_neg, div_self (inv_ne_zero h2)]
  have e2i : (2 : K) / (2 - 1) = 2 := by norm_num
  have e3i : (-1 : K) / (-1 - 1) = 2⁻¹ := by
    rw [show (-1 : K) - 1 = -2 by ring, neg_div_neg_eq, one_div]
  refine ⟨card_trio h2 h3, ?_, ?_, ?_, ⟨OnePoint.some 2⁻¹, by simp [trio], ?_⟩,
    ⟨OnePoint.some (-1), by simp [trio], ?_⟩, ⟨OnePoint.some 2, by simp [trio], ?_⟩⟩
  · intro y hy
    simp only [trio, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · simp only [s01, e01]; simp [trio]
    · simp only [s01, show (1 : K) - 2 = -1 by ring]; simp [trio]
    · simp only [s01, show (1 : K) - -1 = 2 by ring]; simp [trio]
  · intro y hy
    simp only [trio, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · simp only [s0i, ite_eq_right (inv_ne_zero h2), inv_inv]; simp [trio]
    · simp only [s0i, ite_eq_right h2]; simp [trio]
    · simp only [s0i, ite_eq_right nm0, inv_neg, inv_one]; simp [trio]
  · intro y hy
    simp only [trio, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · simp only [s1i, ite_eq_right n1, e1i]; simp [trio]
    · simp only [s1i, ite_eq_right n21, e2i]; simp [trio]
    · simp only [s1i, ite_eq_right nm, e3i]; simp [trio]
  · simp only [s01, e01]
  · simp only [s0i, ite_eq_right nm0, inv_neg, inv_one]
  · simp only [s1i, ite_eq_right n21, e2i]

/-- `Statement:` when `2 ≠ 0` and `3 ≠ 0`, the instances are exactly the corners and the harmonic points. -/
theorem exactly_two (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (S : Finset (OnePoint K)) :
    Instance S ↔ S = corners ∨ S = trio := by
  constructor
  · intro h
    rcases classify h with e | ⟨_, sub⟩
    · exact Or.inl e
    · right; symm
      exact Finset.eq_of_subset_of_card_le sub (by rw [h.three, card_trio h2 h3])
  · rintro (rfl | rfl)
    · exact corners_instance
    · exact trio_instance h2 h3

/-- `Statement:` when `2 = 0`, the only instance is the corners. -/
theorem exactly_one_char_two (h2 : (2 : K) = 0) (S : Finset (OnePoint K)) :
    Instance S ↔ S = corners := by
  constructor
  · intro h
    rcases classify h with e | ⟨h2', _⟩
    · exact e
    · exact absurd h2 h2'
  · rintro rfl; exact corners_instance



omit [Field K] [DecidableEq K] in
/-- `Statement:` four different members of a finite set give it at least four elements. -/
theorem four_le {S : Finset (OnePoint K)} {p q r s : OnePoint K} (hp : p ∈ S) (hq : q ∈ S)
    (hr : r ∈ S) (hs : s ∈ S) (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s)
    (rs : r ≠ s) : 4 ≤ S.card := by
  classical
  have sub : ({p, q, r, s} : Finset (OnePoint K)) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have c : ({p, q, r, s} : Finset (OnePoint K)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using rs
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨qr, qs⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨pq, pr, ps⟩
  rw [← c]; exact Finset.card_le_card sub

/-- `Statement:` when `3 = 0`, the only instance is the corners. -/
theorem exactly_one_char_three (h3 : (3 : K) = 0) (S : Finset (OnePoint K)) :
    Instance S ↔ S = corners := by
  have h2 : (2 : K) ≠ 0 := fun e => one_ne_zero (by linear_combination h3 - e)
  have n21 : (2 : K) ≠ 1 := fun e => one_ne_zero (by linear_combination e)
  have inv2 : (2 : K)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by linear_combination h3)
  have m12 : (-1 : K) = 2 := by linear_combination -h3
  constructor
  · intro h
    rcases classify h with e | ⟨_, sub⟩
    · exact e
    exfalso
    have two_mem : OnePoint.some (2 : K) ∈ S := sub (by simp [trio])
    have nc2 : OnePoint.some (2 : K) ∉ (corners : Finset (OnePoint K)) := by
      simp only [corners, Finset.mem_insert, Finset.mem_singleton, OnePoint.coe_eq_coe, not_or]
      exact ⟨OnePoint.coe_ne_infty _, h2, n21⟩
    obtain ⟨y, hyS, hy2⟩ := Finset.exists_mem_ne (by rw [h.three]; norm_num) (OnePoint.some (2 : K))
    by_cases yc : y ∈ (corners : Finset (OnePoint K))
    · exact nc2 ((corner_closure h hyS yc) ▸ two_mem)
    induction y using OnePoint.rec with
    | infty => exact yc (by simp [corners])
    | coe x =>
      have x0 : x ≠ 0 := fun e => yc (by simp [corners, e])
      have x1 : x ≠ 1 := fun e => yc (by simp [corners, e])
      have x2 : x ≠ 2 := fun e => hy2 (by rw [e])
      have ha : OnePoint.some (1 - x) ∈ S := h.c01 _ hyS
      have hb : OnePoint.some x⁻¹ ∈ S := by simpa [s0i, x0] using h.c0i _ hyS
      have a_y : OnePoint.some (1 - x) ≠ OnePoint.some x := by
        rw [Ne, OnePoint.coe_eq_coe]; intro e; apply x2
        rw [← inv2]; exact eq_inv_of_mul_eq_one_right (by linear_combination -e)
      have a_2 : OnePoint.some (1 - x) ≠ OnePoint.some (2 : K) := by
        rw [Ne, OnePoint.coe_eq_coe]; intro e; apply x2; rw [← m12]; linear_combination -e
      have b_y : OnePoint.some x⁻¹ ≠ OnePoint.some x := by
        rw [Ne, OnePoint.coe_eq_coe]; intro e
        have k : x * x = 1 := by
          calc x * x = x * x⁻¹ := by rw [e]
            _ = 1 := mul_inv_cancel₀ x0
        have : (x - 1) * (x + 1) = 0 := by linear_combination k
        rcases mul_eq_zero.1 this with e1 | e1
        · exact x1 (by linear_combination e1)
        · exact x2 (by rw [← m12]; linear_combination e1)
      have b_2 : OnePoint.some x⁻¹ ≠ OnePoint.some (2 : K) := by
        rw [Ne, OnePoint.coe_eq_coe]; intro e; apply x2
        rw [← inv2, ← e, inv_inv]
      have y_2 : OnePoint.some x ≠ OnePoint.some (2 : K) := hy2
      by_cases ab : OnePoint.some (1 - x) = OnePoint.some x⁻¹
      · have e : 1 - x = x⁻¹ := OnePoint.coe_eq_coe.1 ab
        have k : (1 - x) * x = 1 := by rw [e]; exact inv_mul_cancel₀ x0
        have sq : (x + 1) ^ 2 = 0 := by linear_combination -k + x * h3
        have : x + 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 sq
        exact x2 (by rw [← m12]; linear_combination this)
      · have := four_le two_mem hyS ha hb y_2.symm a_2.symm b_2.symm a_y.symm b_y.symm ab
        rw [h.three] at this; norm_num at this
  · rintro rfl; exact corners_instance

omit [Field K] [DecidableEq K] in
/-- `Statement:` a map carrying a finite set of odd size into itself, and undoing itself on that set, fixes a point of it, on any type; from `Equiv.Perm.exists_fixed_point_of_prime` at `p = 2`, `n = 1`, applied to the restriction to the set. -/
theorem exists_fixed_of_odd_card {α : Type*} {S : Finset α} {s : α → α}
    (hodd : Odd S.card) (hc : ∀ y ∈ S, s y ∈ S) (hs : ∀ y ∈ S, s (s y) = y) :
    ∃ y ∈ S, s y = y := by
  have hi : Function.Involutive (fun x : {x // x ∈ S} => (⟨s x.1, hc _ x.2⟩ : {x // x ∈ S})) :=
    fun x => Subtype.ext (hs x.1 x.2)
  have h2 : hi.toPerm ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    exact Equiv.ext hi
  obtain ⟨⟨y, hy⟩, e⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1)
    (by rw [Fintype.card_coe]; exact fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)) h2
  exact ⟨y, hy, congrArg Subtype.val e⟩

omit [DecidableEq K] in
/-- `Statement:` the swap of `0` and `1` is an involution. -/
theorem s01_involutive : Function.Involutive (s01 : OnePoint K → OnePoint K) := by
  intro y
  induction y using OnePoint.rec with
  | infty => rfl
  | coe x => simp [s01]

/-- `Statement:` the swap of `0` and `∞` is an involution. -/
theorem s0i_involutive : Function.Involutive (s0i : OnePoint K → OnePoint K) := by
  intro y
  induction y using OnePoint.rec with
  | infty => simp [s0i]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [s0i]
    · simp [s0i, hx]

/-- `Statement:` the swap of `1` and `∞` is an involution. -/
theorem s1i_involutive : Function.Involutive (s1i : OnePoint K → OnePoint K) := by
  intro y
  induction y using OnePoint.rec with
  | infty => simp [s1i]
  | coe x =>
    by_cases hx : x = 1
    · subst hx; simp [s1i]
    · have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
      have h2 : x / (x - 1) ≠ 1 := by
        rw [Ne, div_eq_one_iff_eq h1]; intro e; exact one_ne_zero (by linear_combination e)
      simp only [s1i, hx, h2, ite_false, OnePoint.coe_eq_coe]
      field_simp
      ring

/-- `Statement:` a set is an instance exactly when it has three points and each of the three swaps carries it into itself, in every field. -/
theorem instance_iff_closed (S : Finset (OnePoint K)) :
    Instance S ↔ S.card = 3 ∧ (∀ y ∈ S, s01 y ∈ S) ∧ (∀ y ∈ S, s0i y ∈ S) ∧ (∀ y ∈ S, s1i y ∈ S) := by
  refine ⟨fun h => ⟨h.three, h.c01, h.c0i, h.c1i⟩, fun ⟨h3, h1, h2, h4⟩ => ?_⟩
  have hodd : Odd S.card := by rw [h3]; decide
  exact ⟨h3, h1, h2, h4, exists_fixed_of_odd_card hodd h1 fun y _ => s01_involutive y,
    exists_fixed_of_odd_card hodd h2 fun y _ => s0i_involutive y,
    exists_fixed_of_odd_card hodd h4 fun y _ => s1i_involutive y⟩

/-- `Statement:` the third swap is made of the other two, in every field: `s1i` is `s0i`, then `s01`, then `s0i`. -/
theorem s1i_eq (y : OnePoint K) : s1i y = s0i (s01 (s0i y)) := by
  induction y using OnePoint.rec with
  | infty => simp [s1i, s0i, s01]
  | coe x =>
    by_cases h0 : x = 0
    · subst h0; simp [s1i, s0i, s01]
    · by_cases h1 : x = 1
      · subst h1; simp [s1i, s0i, s01]
      · have d : x - 1 ≠ 0 := sub_ne_zero.2 h1
        have e : 1 - x⁻¹ = (x - 1) / x := by field_simp
        have n : (x - 1) / x ≠ 0 := div_ne_zero d h0
        simp [s1i, s0i, s01, h0, h1, e, n]

/-- `Statement:` a map of the projective line to itself, of any kind, commutes with the three swaps exactly when it commutes with `s01` and `s0i`. -/
theorem commutes_iff_two (f : OnePoint K → OnePoint K) :
    ((∀ y, f (s01 y) = s01 (f y)) ∧ (∀ y, f (s0i y) = s0i (f y)) ∧ (∀ y, f (s1i y) = s1i (f y))) ↔
      (∀ y, f (s01 y) = s01 (f y)) ∧ (∀ y, f (s0i y) = s0i (f y)) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun y => by rw [s1i_eq, h.2, h.1, h.2, ← s1i_eq]⟩⟩

/-- `Statement:` a set is an instance exactly when it has three points and `s01` and `s0i` carry it into itself, in every field. -/
theorem instance_iff_closed_two (S : Finset (OnePoint K)) :
    Instance S ↔ S.card = 3 ∧ (∀ y ∈ S, s01 y ∈ S) ∧ (∀ y ∈ S, s0i y ∈ S) := by
  rw [instance_iff_closed]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun y hy => by
    rw [s1i_eq]; exact h.2.2 _ (h.2.1 _ (h.2.2 _ hy))⟩⟩

/-- `Statement:` for any involution `s` of the line, Möbius or not, exchanging two corners and fixing a corner, "every set of three points that `s` carries into itself is an `Instance`" holds iff `0` and `1` are the only elements of `K`. -/
theorem closed_one_iff {s : OnePoint K → OnePoint K} (hs : Function.Involutive s) {a b c : OnePoint K}
    (ha : a ∈ corners) (hb : b ∈ corners) (hc : c ∈ corners) (hab : a ≠ b) (sa : s a = b) (sc : s c = c) :
    (∀ S : Finset (OnePoint K), S.card = 3 → (∀ y ∈ S, s y ∈ S) → Instance S) ↔ ∀ x : K, x = 0 ∨ x = 1 := by
  have sb : s b = a := by rw [← sa, hs]
  constructor
  · intro h x
    by_contra hx
    rw [not_or] at hx
    have hxc : OnePoint.some x ∉ (corners : Finset (OnePoint K)) := by simp [corners, hx.1, hx.2]
    have ne : ∀ {z}, z ∈ (corners : Finset (OnePoint K)) → z ≠ OnePoint.some x := fun hz e => hxc (e ▸ hz)
    by_cases hf : s (OnePoint.some x) = OnePoint.some x
    · have i := h {a, b, OnePoint.some x}
        (Finset.card_eq_three.2 ⟨_, _, _, hab, ne ha, ne hb, rfl⟩) (by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> simp [sa, sb, hf])
      exact hxc (corner_closure i (y := a) (by simp) ha ▸ by simp)
    · have hcs : c ≠ s (OnePoint.some x) := fun e => ne hc (by rw [← sc, e, hs])
      have i := h {c, OnePoint.some x, s (OnePoint.some x)}
        (Finset.card_eq_three.2 ⟨_, _, _, ne hc, hcs, Ne.symm hf, rfl⟩) (by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · simp [sc]
          · simp
          · simp [hs (OnePoint.some x)])
      exact hxc (corner_closure i (y := c) (by simp) hc ▸ by simp)
  · intro h S h3 _
    have sub : S ⊆ corners := by
      intro y _
      induction y using OnePoint.rec with
      | infty => simp [corners]
      | coe x => rcases h x with rfl | rfl <;> simp [corners]
    rw [Finset.eq_of_subset_of_card_le sub (by rw [h3, card_corners])]
    exact corners_instance

/-- `Statement:` `s01` alone is enough iff `0` and `1` are the only elements of `K`. -/
theorem closed_s01_iff :
    (∀ S : Finset (OnePoint K), S.card = 3 → (∀ y ∈ S, s01 y ∈ S) → Instance S) ↔ ∀ x : K, x = 0 ∨ x = 1 :=
  closed_one_iff s01_involutive (a := OnePoint.some 0) (b := OnePoint.some 1) (c := ∞)
    (by simp [corners]) (by simp [corners]) (by simp [corners]) (by simp) (by simp [s01]) rfl
/-- `Statement:` `s0i` alone is enough iff `0` and `1` are the only elements of `K`. -/
theorem closed_s0i_iff :
    (∀ S : Finset (OnePoint K), S.card = 3 → (∀ y ∈ S, s0i y ∈ S) → Instance S) ↔ ∀ x : K, x = 0 ∨ x = 1 :=
  closed_one_iff s0i_involutive (a := ∞) (b := OnePoint.some 0) (c := OnePoint.some 1)
    (by simp [corners]) (by simp [corners]) (by simp [corners]) (OnePoint.infty_ne_coe _) rfl (by simp [s0i])
/-- `Statement:` `s1i` alone is enough iff `0` and `1` are the only elements of `K`. -/
theorem closed_s1i_iff :
    (∀ S : Finset (OnePoint K), S.card = 3 → (∀ y ∈ S, s1i y ∈ S) → Instance S) ↔ ∀ x : K, x = 0 ∨ x = 1 :=
  closed_one_iff s1i_involutive (a := ∞) (b := OnePoint.some 1) (c := OnePoint.some 0)
    (by simp [corners]) (by simp [corners]) (by simp [corners]) (OnePoint.infty_ne_coe _) rfl (by simp [s1i])

end Field

/-! ## § II. The smallest fields, and controls -/

section Small

/-- `Statement:` 3 is prime, as a `Fact`. -/
theorem fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
attribute [local instance] fact3


/-- `Statement:` in `ZMod 2` the only instance is the corners. -/
theorem zmod2_one (S : Finset (OnePoint (ZMod 2))) : Instance S ↔ S = corners :=
  exactly_one_char_two (by decide) S

/-- `Statement:` in `ZMod 3` the only instance is the corners. -/
theorem zmod3_one (S : Finset (OnePoint (ZMod 3))) : Instance S ↔ S = corners := by
  constructor
  · intro h
    rcases classify h with e | ⟨_, sub⟩
    · exact e
    · exfalso
      have h2S : OnePoint.some (2 : ZMod 3) ∈ S := sub (by simp [trio])
      obtain ⟨y, hyS, hy2⟩ := Finset.exists_mem_ne (by rw [h.three]; norm_num) (OnePoint.some (2 : ZMod 3))
      have not_corner : OnePoint.some (2 : ZMod 3) ∉ (corners : Finset (OnePoint (ZMod 3))) := by
        simp only [corners, Finset.mem_insert, Finset.mem_singleton, OnePoint.coe_eq_coe, not_or]
        exact ⟨OnePoint.coe_ne_infty _, by decide, by decide⟩
      have yc : y ∈ (corners : Finset (OnePoint (ZMod 3))) := by
        induction y using OnePoint.rec with
        | infty => simp [corners]
        | coe x =>
          have all3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
          have hx := all3 x
          rcases hx with rfl | rfl | rfl
          · simp [corners]
          · simp [corners]
          · exact absurd rfl hy2
      exact not_corner ((corner_closure h hyS yc) ▸ h2S)
  · rintro rfl; exact corners_instance

/-- `Statement:` over `ℚ`, the instances are exactly `corners` and `trio`. -/
example (S : Finset (OnePoint ℚ)) : Instance S ↔ S = corners ∨ S = trio :=
  exactly_two (by norm_num) (by norm_num) S

/-! NO-GO gauge for `Instance`: `control` is a set of three points that fails it. -/

/-- `Statement:` CONTROL: `∞`, `2`, `-1` are not an instance: `s0i` sends `∞` to `0`. -/
theorem control : ¬ Instance ({∞, OnePoint.some 2, OnePoint.some (-1)} : Finset (OnePoint ℚ)) := by
  intro h
  have := h.c0i ∞ (by simp)
  rw [show s0i (∞ : OnePoint ℚ) = OnePoint.some 0 from rfl] at this
  simp only [Finset.mem_insert, Finset.mem_singleton, OnePoint.coe_eq_coe] at this
  rcases this with h | h | h
  · exact OnePoint.coe_ne_infty _ h
  · norm_num at h
  · norm_num at h

/-- `Statement:` the three points of `control` are each fixed by one swap: `s01` fixes `∞`, `s0i` fixes `-1`, `s1i` fixes `2`. -/
example : s01 (∞ : OnePoint ℚ) = ∞ ∧ s0i (OnePoint.some (-1 : ℚ)) = OnePoint.some (-1) ∧
    s1i (OnePoint.some (2 : ℚ)) = OnePoint.some 2 := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [s0i, s1i]

/-- `Statement:` CONTROL for `exists_fixed_of_odd_card` without odd size: closure under an involution need not give a fixed point.
Over `ℚ`, the two-point set `{0, 1}` is carried into itself by `s01`, and `s01` fixes neither point. -/
example : (∀ y ∈ ({OnePoint.some 0, OnePoint.some 1} : Finset (OnePoint ℚ)), s01 y ∈
      ({OnePoint.some 0, OnePoint.some 1} : Finset (OnePoint ℚ))) ∧
    ¬ ∃ y ∈ ({OnePoint.some 0, OnePoint.some 1} : Finset (OnePoint ℚ)), s01 y = y := by
  constructor
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [s01]
  · rintro ⟨y, hy, e⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [s01] at e

/-- `Statement:` the hypothesis of `exists_fixed_of_odd_card`, undoing itself on the set, is strictly weaker than being an involution: the
constant map `0` undoes itself on `{0}` and is not an involution of `ℕ`. -/
example : (∀ y ∈ ({0} : Finset ℕ), (fun _ : ℕ => 0) ((fun _ : ℕ => 0) y) = y) ∧
    ¬ Function.Involutive (fun _ : ℕ => 0) :=
  ⟨by simp, fun h => by simpa using h 1⟩

/-- `Statement:` CONTROL for `instance_iff_closed_two`: closure under `s01` alone is not enough. Over `ℚ`, the set of `control` has three
points, is carried into itself by `s01`, and is not an instance. -/
example : ({∞, OnePoint.some 2, OnePoint.some (-1)} : Finset (OnePoint ℚ)).card = 3 ∧
    (∀ y ∈ ({∞, OnePoint.some 2, OnePoint.some (-1)} : Finset (OnePoint ℚ)),
      s01 y ∈ ({∞, OnePoint.some 2, OnePoint.some (-1)} : Finset (OnePoint ℚ))) ∧
    ¬ Instance ({∞, OnePoint.some 2, OnePoint.some (-1)} : Finset (OnePoint ℚ)) := by
  refine ⟨?_, ?_, control⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [OnePoint.infty_ne_coe]
    norm_num
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num [s01]

/-- `Statement:` CONTROL for `instance_iff_closed_two`: closure under `s0i` alone is not enough. Over `ℚ`, `{∞, 0, -1}` has three points, is
carried into itself by `s0i`, and is not an instance. -/
example : ({∞, OnePoint.some 0, OnePoint.some (-1)} : Finset (OnePoint ℚ)).card = 3 ∧
    (∀ y ∈ ({∞, OnePoint.some 0, OnePoint.some (-1)} : Finset (OnePoint ℚ)),
      s0i y ∈ ({∞, OnePoint.some 0, OnePoint.some (-1)} : Finset (OnePoint ℚ))) ∧
    ¬ Instance ({∞, OnePoint.some 0, OnePoint.some (-1)} : Finset (OnePoint ℚ)) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [OnePoint.infty_ne_coe]
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num [s0i]
  · have := h.c01 (OnePoint.some 0) (by simp)
    norm_num [s01] at this

/-- `Statement:` in `ZMod 2` one swap is enough: `closed_s01_iff` applies. -/
example (S : Finset (OnePoint (ZMod 2))) (h3 : S.card = 3) (h : ∀ y ∈ S, s01 y ∈ S) : Instance S :=
  closed_s01_iff.2 (by decide) S h3 h

/-- `Statement:` CONTROL for `closed_s01_iff` without three points: in `ZMod 2` the empty set is carried into itself by `s01` and is not an instance. -/
example : (∀ y ∈ (∅ : Finset (OnePoint (ZMod 2))), s01 y ∈ (∅ : Finset (OnePoint (ZMod 2)))) ∧
    ¬ Instance (∅ : Finset (OnePoint (ZMod 2))) :=
  ⟨by simp, fun h => by simpa using h.three⟩

/-- `Statement:` CONTROL: in `ZMod 3` no swap alone is enough. -/
example : (∃ S : Finset (OnePoint (ZMod 3)), S.card = 3 ∧ (∀ y ∈ S, s01 y ∈ S) ∧ ¬ Instance S) ∧
    (∃ S : Finset (OnePoint (ZMod 3)), S.card = 3 ∧ (∀ y ∈ S, s0i y ∈ S) ∧ ¬ Instance S) ∧
    ∃ S : Finset (OnePoint (ZMod 3)), S.card = 3 ∧ (∀ y ∈ S, s1i y ∈ S) ∧ ¬ Instance S := by
  have n : ¬ ∀ x : ZMod 3, x = 0 ∨ x = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simpa using mt closed_s01_iff.1 n
  · simpa using mt closed_s0i_iff.1 n
  · simpa using mt closed_s1i_iff.1 n

/-- `Statement:` CONTROL for `closed_one_iff` without the fixed corner: over `ZMod 3` an involution of the line exchanging `∞` and `0` satisfies the first condition, and the second fails. It exchanges `1` and `2` as well, so it fixes no point and carries no set of three points into itself. -/
example : ∃ s : OnePoint (ZMod 3) → OnePoint (ZMod 3), Function.Involutive s ∧ s ∞ = OnePoint.some 0 ∧
    (∀ S : Finset (OnePoint (ZMod 3)), S.card = 3 → (∀ y ∈ S, s y ∈ S) → Instance S) ∧
      ¬ ∀ x : ZMod 3, x = 0 ∨ x = 1 := by
  let s : OnePoint (ZMod 3) → OnePoint (ZMod 3) :=
    fun | ∞ => OnePoint.some 0 | OnePoint.some x => if x = 0 then ∞ else OnePoint.some (-x)
  have inv : Function.Involutive s := by
    intro y
    induction y using OnePoint.rec with
    | infty => simp [s]
    | coe x => by_cases hx : x = 0 <;> simp [s, hx]
  refine ⟨s, inv, rfl, fun S h3 h => ?_, by decide⟩
  exfalso
  obtain ⟨y, -, hy⟩ := exists_fixed_of_odd_card (by rw [h3]; decide) h fun y _ => inv y
  induction y using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ hy
  | coe x =>
    by_cases hx : x = 0
    · simp [s, hx] at hy
    · simp only [s, hx, ite_false, OnePoint.coe_eq_coe] at hy
      revert x; decide

/-- `Statement:` CONTROL for `closed_one_iff` without the involution: over `ZMod 3` a map of the line sending `0` to `1` and fixing `∞` satisfies the first condition, and the second fails. It sends `1` to `∞` and `2` to `0`, so the only set of three points it carries into itself is the corners. -/
example : ∃ s : OnePoint (ZMod 3) → OnePoint (ZMod 3), s (OnePoint.some 0) = OnePoint.some 1 ∧ s ∞ = ∞ ∧
    (∀ S : Finset (OnePoint (ZMod 3)), S.card = 3 → (∀ y ∈ S, s y ∈ S) → Instance S) ∧
      ¬ ∀ x : ZMod 3, x = 0 ∨ x = 1 := by
  refine ⟨fun | ∞ => ∞ | OnePoint.some x => if x = 1 then ∞ else OnePoint.some (x + 1), rfl, rfl,
    fun S h3 h => ?_, by decide⟩
  have i2 : OnePoint.some (2 : ZMod 3) ∈ S → OnePoint.some (0 : ZMod 3) ∈ S := fun m => h _ m
  have i0 : OnePoint.some (0 : ZMod 3) ∈ S → OnePoint.some (1 : ZMod 3) ∈ S := fun m => h _ m
  have i1 : OnePoint.some (1 : ZMod 3) ∈ S → (∞ : OnePoint (ZMod 3)) ∈ S := fun m => h _ m
  have n2 : OnePoint.some (2 : ZMod 3) ∉ S := fun m => by
    have := four_le (i1 (i0 (i2 m))) (i2 m) (i0 (i2 m)) m (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _)
      (OnePoint.infty_ne_coe _) (by rw [Ne, OnePoint.coe_eq_coe]; decide) (by rw [Ne, OnePoint.coe_eq_coe]; decide)
      (by rw [Ne, OnePoint.coe_eq_coe]; decide)
    omega
  have sub : S ⊆ corners := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => simp [corners]
    | coe x =>
      have all3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
      rcases all3 x with rfl | rfl | rfl
      · simp [corners]
      · simp [corners]
      · exact absurd hy n2
  rw [Finset.eq_of_subset_of_card_le sub (by rw [h3, card_corners])]
  exact corners_instance

open Classical in
/-- `Statement:` CONTROL: `2 = 0` in place of "only `0` and `1`" is not enough: in the field with four elements, `s01` alone is not. -/
example : (2 : GaloisField 2 2) = 0 ∧
    ∃ S : Finset (OnePoint (GaloisField 2 2)), S.card = 3 ∧ (∀ y ∈ S, s01 y ∈ S) ∧ ¬ Instance S := by
  refine ⟨by exact_mod_cast CharP.cast_eq_zero (GaloisField 2 2) 2, ?_⟩
  have n : ¬ ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 := fun h => by
    have hc : Nat.card (GaloisField 2 2) = 4 := by rw [GaloisField.card 2 2 (by norm_num)]; norm_num
    have : (Set.univ : Set (GaloisField 2 2)) ⊆ {0, 1} := fun x _ => h x
    have := Set.ncard_le_ncard this
    rw [Set.ncard_univ, hc, Set.ncard_pair zero_ne_one] at this
    omega
  simpa using mt closed_s01_iff.1 n

/-! Positive examples, not controls. -/

/-- `Statement:` the Lean sets `corners` and `trio` differ in every field: `∞` is in `corners` and not in `trio`. `trio` is
written with `2⁻¹`, `2` and `-1`; `card_trio` gives it three elements when `2 ≠ 0` and `3 ≠ 0`, and this `example` claims no
size for it otherwise. -/
example {K : Type*} [Field K] [DecidableEq K] : (corners : Finset (OnePoint K)) ≠ trio := fun h => by
  have : (∞ : OnePoint K) ∈ (trio : Finset (OnePoint K)) := h ▸ (by simp [corners])
  simp [trio] at this

open Classical in
/-- `Statement:` over `ℝ`, the instances are exactly `corners` and `trio`. -/
example (S : Finset (OnePoint ℝ)) : Instance S ↔ S = corners ∨ S = trio :=
  exactly_two (by norm_num) (by norm_num) S

/-- `Statement:` over `ZMod p`, for every prime `p ≥ 5`, the instances are exactly `corners` and `trio`. -/
example (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (S : Finset (OnePoint (ZMod p))) :
    Instance S ↔ S = corners ∨ S = trio := by
  refine exactly_two ?_ ?_ S
  · intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)
  · intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)

open Classical in
/-- `Statement:` `exactly_one_char_three` applies to the field with nine elements. -/
example (S : Finset (OnePoint (GaloisField 3 2))) : Instance S ↔ S = corners :=
  exactly_one_char_three (by exact_mod_cast CharP.cast_eq_zero (GaloisField 3 2) 3) S

/-- `Statement:` that field has nine elements. -/
example : Nat.card (GaloisField 3 2) = 9 := by rw [GaloisField.card 3 2 (by norm_num)]; norm_num

end Small

/-! ## § III. The swaps as one die motion on the fractions -/

section Die

/-- `Statement:` the line with `∞` added, over `ℚ`. -/
abbrev QLine := OnePoint ℚ

/-- `Statement:` a step applies one of the three swaps. -/
def swapStep (a b : QLine) : Prop := b = s01 a ∨ b = s0i a ∨ b = s1i a
/-- `Statement:` the die motion on `QLine`: landing is the identity, and a step applies one of the three swaps. -/
def swapMotion : Motion QLine := Motion.ofTotal id (fun _ => rfl) swapStep
/-- `Statement:` the relabeling `x ↦ (x - 2) / (2x - 1)`. -/
def hSwap : QLine → QLine
  | ∞ => OnePoint.some (1 / 2)
  | OnePoint.some x => if 2 * x - 1 = 0 then ∞ else OnePoint.some ((x - 2) / (2 * x - 1))

/-- `Statement:` over `ℚ`, `x = 1 - x` only at `1/2`. -/
theorem rest01 (x : ℚ) : x = 1 - x ↔ x = 1 / 2 := ⟨fun h => by linarith, fun h => by subst h; norm_num⟩
/-- `Statement:` over `ℚ`, off `0`, `x = x⁻¹` only at `1` and `-1`. -/
theorem rest0i {x : ℚ} (h0 : x ≠ 0) : x = x⁻¹ ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have e : x * x = 1 := by
      calc x * x = x * x⁻¹ := by rw [← h]
        _ = 1 := mul_inv_cancel₀ h0
    have : (x - 1) * (x + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num
/-- `Statement:` over `ℚ`, off `1`, `x = x / (x - 1)` only at `0` and `2`. -/
theorem rest1i {x : ℚ} (h1 : x ≠ 1) : x = x / (x - 1) ↔ x = 0 ∨ x = 2 := by
  have d : x - 1 ≠ 0 := sub_ne_zero.2 h1
  constructor
  · intro h
    rw [eq_div_iff d] at h
    have : x * (x - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h2 | h2
    · left; exact h2
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- `Statement:` the corners and the harmonic points. -/
def Special (y : QLine) : Prop := y = ∞ ∨ y = OnePoint.some 0 ∨ y = OnePoint.some 1 ∨
  y = OnePoint.some (1 / 2) ∨ y = OnePoint.some 2 ∨ y = OnePoint.some (-1)

/-- `Statement:` a point steps to itself exactly when it is a corner or a harmonic point. -/
theorem self_iff (y : QLine) : swapMotion.step y y ↔ Special y := by
  show swapStep y y ↔ Special y
  induction y using OnePoint.rec with
  | infty => simp [swapStep, s01, Special]
  | coe x =>
    by_cases h0 : x = 0
    · subst h0
      refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr (Or.inr ?_)⟩
      show OnePoint.some 0 = s1i (OnePoint.some 0)
      simp [s1i]
    by_cases h1 : x = 1
    · subst h1
      refine ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => Or.inr (Or.inl ?_)⟩
      show OnePoint.some 1 = s0i (OnePoint.some 1)
      simp [s0i]
    have e1 : s01 (OnePoint.some x) = OnePoint.some (1 - x) := rfl
    have e2 : s0i (OnePoint.some x) = OnePoint.some x⁻¹ := by simp [s0i, h0]
    have e3 : s1i (OnePoint.some x) = OnePoint.some (x / (x - 1)) := by simp [s1i, h1]
    have c : ∀ a b : ℚ, (OnePoint.some a : QLine) = OnePoint.some b ↔ a = b := fun a b => OnePoint.coe_eq_coe
    have ci : ∀ a : ℚ, (OnePoint.some a : QLine) ≠ ∞ := fun a => OnePoint.coe_ne_infty a
    simp only [swapStep, Special, e1, e2, e3, c, rest01, rest0i h0, rest1i h1]
    constructor
    · rintro (h | (h | h) | (h | h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact absurd h h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact absurd h h0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rintro (h | h | h | h | h | h)
      · exact absurd h (ci x)
      · exact absurd h h0
      · exact absurd h h1
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (Or.inr h))

/-- `Statement:` every point also steps to another point. -/
theorem leaves (y : QLine) : swapMotion.LeavesAt y := by
  induction y using OnePoint.rec with
  | infty => exact ⟨OnePoint.some 0, Or.inr (Or.inl rfl), OnePoint.coe_ne_infty 0⟩
  | coe x =>
    by_cases hx : x = 1 / 2
    · subst hx
      refine ⟨OnePoint.some 2, Or.inr (Or.inl ?_), ?_⟩
      · show OnePoint.some 2 = s0i (OnePoint.some (1 / 2))
        simp [s0i]
      · rw [Ne, OnePoint.coe_eq_coe]; norm_num
    · refine ⟨OnePoint.some (1 - x), Or.inl rfl, ?_⟩
      rw [Ne, OnePoint.coe_eq_coe]; intro h; exact hx (by linarith)

/-- `Statement:` `hSwap` undoes itself. -/
theorem hSwap_hSwap (y : QLine) : hSwap (hSwap y) = y := by
  induction y using OnePoint.rec with
  | infty => norm_num [hSwap]
  | coe x =>
    by_cases hx : 2 * x - 1 = 0
    · have : x = 1 / 2 := by linarith
      subst this; norm_num [hSwap]
    · have e1 : (x - 2) / (2 * x - 1) - 2 = (-3 * x) / (2 * x - 1) := by
        rw [eq_div_iff hx, sub_mul, div_mul_cancel₀ _ hx]; ring
      have e2 : 2 * ((x - 2) / (2 * x - 1)) - 1 = (-3) / (2 * x - 1) := by
        rw [eq_div_iff hx, sub_mul, mul_assoc, div_mul_cancel₀ _ hx]; ring
      have hq : 2 * ((x - 2) / (2 * x - 1)) - 1 ≠ 0 := by
        rw [e2]; exact div_ne_zero (by norm_num) hx
      simp only [hSwap, ite_eq_right hx, ite_eq_right hq, OnePoint.coe_eq_coe]
      rw [e1, e2, div_div_div_cancel_right₀ hx]
      ring

/-- `Statement:` `hSwap` commutes with the swap of `0` and `1`. -/
theorem hSwap_s01 (y : QLine) : hSwap (s01 y) = s01 (hSwap y) := by
  induction y using OnePoint.rec with
  | infty => norm_num [hSwap, s01]
  | coe x =>
    by_cases hx : 2 * x - 1 = 0
    · have : x = 1 / 2 := by linarith
      subst this; norm_num [hSwap, s01]
    · have h' : 2 * (1 - x) - 1 ≠ 0 := fun e => hx (by linarith)
      simp only [hSwap, s01, ite_eq_right hx, ite_eq_right h', OnePoint.coe_eq_coe]
      rw [one_sub_div hx, div_eq_div_iff h' hx]
      ring

/-- `Statement:` `hSwap` commutes with the swap of `0` and `∞`. -/
theorem hSwap_s0i (y : QLine) : hSwap (s0i y) = s0i (hSwap y) := by
  induction y using OnePoint.rec with
  | infty => norm_num [hSwap, s0i]
  | coe x =>
    by_cases h0 : x = 0
    · subst h0; norm_num [hSwap, s0i]
    by_cases hh : 2 * x - 1 = 0
    · have : x = 1 / 2 := by linarith
      subst this; norm_num [hSwap, s0i]
    by_cases h2 : x = 2
    · subst h2; norm_num [hSwap, s0i]
    have hA : 2 * x⁻¹ - 1 ≠ 0 := by
      intro e; apply h2
      have : x⁻¹ = 1 / 2 := by linarith
      rw [← inv_inv x, this]; norm_num
    have hB : (x - 2) / (2 * x - 1) ≠ 0 := div_ne_zero (sub_ne_zero.2 h2) hh
    simp only [hSwap, s0i, ite_eq_right h0, ite_eq_right hh, ite_eq_right hA, ite_eq_right hB, OnePoint.coe_eq_coe]
    have : x - 2 ≠ 0 := sub_ne_zero.2 h2
    field_simp
    ring

/-- `Statement:` `hSwap` commutes with the swap of `1` and `∞`. -/
theorem hSwap_s1i (y : QLine) : hSwap (s1i y) = s1i (hSwap y) := by
  induction y using OnePoint.rec with
  | infty => norm_num [hSwap, s1i]
  | coe x =>
    by_cases h1 : x = 1
    · subst h1; norm_num [hSwap, s1i]
    by_cases hh : 2 * x - 1 = 0
    · have : x = 1 / 2 := by linarith
      subst this; norm_num [hSwap, s1i]
    by_cases hm : x = -1
    · subst hm; norm_num [hSwap, s1i]
    have d : x - 1 ≠ 0 := sub_ne_zero.2 h1
    have n4 : x + 1 ≠ 0 := fun e => hm (by linarith)
    have n5 : (x - 2) - (2 * x - 1) ≠ 0 := fun e => hm (by linarith)
    have e3 : x / (x - 1) - 2 = (x - 2 * (x - 1)) / (x - 1) := by
      rw [eq_div_iff d, sub_mul, div_mul_cancel₀ _ d]
    have e4 : 2 * (x / (x - 1)) - 1 = (x + 1) / (x - 1) := by
      rw [eq_div_iff d, sub_mul, mul_assoc, div_mul_cancel₀ _ d]; ring
    have e5 : (x - 2) / (2 * x - 1) - 1 = ((x - 2) - (2 * x - 1)) / (2 * x - 1) := by
      rw [eq_div_iff hh, sub_mul, div_mul_cancel₀ _ hh]; ring
    have hA : 2 * (x / (x - 1)) - 1 ≠ 0 := by rw [e4]; exact div_ne_zero n4 d
    have hB : (x - 2) / (2 * x - 1) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hh]; intro e; exact hm (by linarith)
    simp only [hSwap, s1i, ite_eq_right h1, ite_eq_right hh, ite_eq_right hA, ite_eq_right hB, OnePoint.coe_eq_coe]
    rw [e3, e4, e5, div_div_div_cancel_right₀ d, div_div_div_cancel_right₀ hh,
      div_eq_div_iff n4 n5]
    ring

/-- `Statement:` `hSwap` carries steps to steps. -/
theorem hSwap_step {a b : QLine} (h : swapStep a b) : swapStep (hSwap a) (hSwap b) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl (hSwap_s01 a)
  · exact Or.inr (Or.inl (hSwap_s0i a))
  · exact Or.inr (Or.inr (hSwap_s1i a))

/-- `Statement:` `hSwap` as a map of `swapMotion` to itself. -/
def hSwapHom : Motion.Hom swapMotion swapMotion where
  toFun := hSwap
  map_step := fun h => hSwap_step h
  map_up x := by
    show Part.some (hSwap x) = (Part.some x).map hSwap
    rw [Part.map_some]

/-- `Statement:` `hSwap` is a strict isomorphism of `swapMotion` with itself. -/
def hSwapIso : Motion.StrictIso swapMotion swapMotion where
  hom := hSwapHom
  inv := hSwapHom
  left_inv := hSwap_hSwap
  right_inv := hSwap_hSwap

/-- `Statement:` `hSwap` sends `∞`, `0`, `1` to `1/2`, `2`, `-1`. -/
theorem hSwap_corners : hSwap ∞ = OnePoint.some (1 / 2) ∧ hSwap (OnePoint.some 0) = OnePoint.some 2 ∧
    hSwap (OnePoint.some 1) = OnePoint.some (-1) := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [hSwap]

/-- `Statement:` `hSwap` does not fix `0`. -/
example : hSwap (OnePoint.some 0) ≠ OnePoint.some 0 := by
  rw [(hSwap_corners).2.1, Ne, OnePoint.coe_eq_coe]; norm_num

/-- `Statement:` over `ℚ`, the image of `corners` under `hSwap` is `trio`, and the image of `trio` is `corners`. -/
example : (corners : Finset QLine).image hSwap = trio ∧ (trio : Finset QLine).image hSwap = corners := by
  constructor
  · simp only [corners, trio, Finset.image_insert, Finset.image_singleton]
    rw [hSwap_corners.1, hSwap_corners.2.1, hSwap_corners.2.2, one_div]
  · simp only [corners, trio, Finset.image_insert, Finset.image_singleton]
    have a : hSwap (OnePoint.some (2⁻¹ : ℚ)) = ∞ := by norm_num [hSwap]
    have b : hSwap (OnePoint.some (2 : ℚ)) = OnePoint.some 0 := by norm_num [hSwap]
    have c : hSwap (OnePoint.some (-1 : ℚ)) = OnePoint.some 1 := by norm_num [hSwap]
    rw [a, b, c]


/-- `Statement:` when `hSwap` commutes with `g`, it is a map of `ofFun g` to itself. -/
def twinHom (g : QLine → QLine) (hc : ∀ y, hSwap (g y) = g (hSwap y)) : Motion.Hom (Motion.ofFun g) (Motion.ofFun g) where
  toFun := hSwap
  map_step := fun {a b} hab => by
    show hSwap b = g (hSwap a)
    rw [show b = g a from hab, hc]
  map_up x := by
    show Part.some (hSwap x) = (Part.some x).map hSwap
    rw [Part.map_some]

/-- `Statement:` `Motion.semiconj_iff_exists_hom` at `g`, `g`, `hSwap`: `hSwap` is a map of `ofFun g` to itself iff it commutes with `g`. -/
theorem twin_iff (g : QLine → QLine) :
    (∃ h : Motion.Hom (Motion.ofFun g) (Motion.ofFun g), h.toFun = hSwap) ↔ ∀ y, hSwap (g y) = g (hSwap y) :=
  (Motion.semiconj_iff_exists_hom g g hSwap).symm

/-- `Statement:` and then a strict isomorphism, since `hSwap` undoes itself. -/
def twinIso (g : QLine → QLine) (hc : ∀ y, hSwap (g y) = g (hSwap y)) :
    Motion.StrictIso (Motion.ofFun g) (Motion.ofFun g) where
  hom := twinHom g hc
  inv := twinHom g hc
  left_inv := hSwap_hSwap
  right_inv := hSwap_hSwap

/-- `Statement:` the turn `x ↦ 1 / (1 - x)`. -/
def turn : QLine → QLine := fun y => s0i (s01 y)
/-- `Statement:` `hSwap` commutes with the turn. -/
theorem turn_twin (y : QLine) : hSwap (turn y) = turn (hSwap y) := by
  simp only [turn]; rw [hSwap_s0i, hSwap_s01]

/-- `Statement:` a strict isomorphism of `ofFun g` carries a point `g` fixes to one it fixes; any `Motion.Hom` does, by `map_step` (the `example` below). -/
theorem rest_to_rest {g : QLine → QLine} (f : Motion.StrictIso (Motion.ofFun g) (Motion.ofFun g))
    {a : QLine} (ha : g a = a) : g (f.hom.toFun a) = f.hom.toFun a := by
  have := f.hom.map_step (a := a) (b := a) ha.symm
  exact this.symm

/-- `Statement:` the same for any map of motions `f : Motion.Hom (Motion.ofFun g) (Motion.ofFun g)`, on any type. -/
example {α : Type*} {g : α → α} (f : Motion.Hom (Motion.ofFun g) (Motion.ofFun g)) {a : α}
    (ha : g a = a) : g (f.toFun a) = f.toFun a :=
  (f.map_step (a := a) (b := a) ha.symm).symm

/-- `Statement:` and a point with two different predecessors to a point with two: `Motion.LaxHom.fanIn` for a one-to-one map. -/
theorem fanIn_to {g : QLine → QLine} (f : Motion.StrictIso (Motion.ofFun g) (Motion.ofFun g))
    {y : QLine} (h : (Motion.ofFun g).FanIn y) : (Motion.ofFun g).FanIn (f.hom.toFun y) :=
  Motion.LaxHom.fanIn f.hom.toLax (Function.LeftInverse.injective (g := f.inv.toFun) f.left_inv) h

/-- `Statement:` the harmonic points. -/
def Trio (y : QLine) : Prop := y = OnePoint.some (1 / 2) ∨ y = OnePoint.some 2 ∨ y = OnePoint.some (-1)

/-- `Statement:` doubling. -/
def dbl : QLine → QLine
  | ∞ => ∞
  | OnePoint.some x => OnePoint.some (2 * x)
/-- `Statement:` squaring. -/
def sq : QLine → QLine
  | ∞ => ∞
  | OnePoint.some x => OnePoint.some (x ^ 2)
/-- `Statement:` the majority vote of three, `x ↦ 3x² - 2x³`. -/
def vote : QLine → QLine
  | ∞ => ∞
  | OnePoint.some x => OnePoint.some (3 * x ^ 2 - 2 * x ^ 3)

/-- `Statement:` doubling moves every harmonic point. -/
theorem dbl_moves (y : QLine) (hy : Trio y) : dbl y ≠ y := by
  rcases hy with rfl | rfl | rfl <;> simp only [dbl, Ne, OnePoint.coe_eq_coe] <;> norm_num
/-- `Statement:` squaring moves every harmonic point. -/
theorem sq_moves (y : QLine) (hy : Trio y) : sq y ≠ y := by
  rcases hy with rfl | rfl | rfl <;> simp only [sq, Ne, OnePoint.coe_eq_coe] <;> norm_num

/-- `Statement:` no strict isomorphism of the doubling motion sends `0` to a harmonic point. The proof uses one invariant, that a fixed point goes to a fixed point (`rest_to_rest`): doubling fixes `0` and moves each harmonic point. That invariant holds for any map of motions, so the inverse is not used (the `example` after `no_twin_sq`). -/
theorem no_twin_dbl (f : Motion.StrictIso (Motion.ofFun dbl) (Motion.ofFun dbl)) :
    ¬ Trio (f.hom.toFun (OnePoint.some 0)) := fun h =>
  dbl_moves _ h (rest_to_rest f (by simp [dbl]))
/-- `Statement:` no strict isomorphism of the squaring motion sends `0` to a harmonic point, by the same invariant as `no_twin_dbl`. -/
theorem no_twin_sq (f : Motion.StrictIso (Motion.ofFun sq) (Motion.ofFun sq)) :
    ¬ Trio (f.hom.toFun (OnePoint.some 0)) := fun h =>
  sq_moves _ h (rest_to_rest f (by simp [sq]))

/-- `Statement:` the conclusions of `no_twin_dbl` and `no_twin_sq` hold for any map of motions, one-to-one or not. -/
example : (∀ f : Motion.Hom (Motion.ofFun dbl) (Motion.ofFun dbl), ¬ Trio (f.toFun (OnePoint.some 0))) ∧
    (∀ f : Motion.Hom (Motion.ofFun sq) (Motion.ofFun sq), ¬ Trio (f.toFun (OnePoint.some 0))) :=
  ⟨fun f h => dbl_moves _ h (f.map_step (a := OnePoint.some 0) (b := OnePoint.some 0)
      (show dbl (OnePoint.some (0 : ℚ)) = OnePoint.some 0 by simp [dbl]).symm).symm,
   fun f h => sq_moves _ h (f.map_step (a := OnePoint.some 0) (b := OnePoint.some 0)
      (show sq (OnePoint.some (0 : ℚ)) = OnePoint.some 0 by simp [sq]).symm).symm⟩

/-- `Statement:` the vote fixes `1/2`. -/
theorem vote_half : vote (OnePoint.some (1 / 2)) = OnePoint.some (1 / 2) := by
  simp only [vote, OnePoint.coe_eq_coe]; norm_num
/-- `Statement:` under the vote, `0` and `3/2` both step to `0`. -/
theorem vote_fanIn_zero : (Motion.ofFun vote).FanIn (OnePoint.some 0) := by
  refine ⟨OnePoint.some 0, OnePoint.some (3 / 2), ?_, ?_, ?_⟩
  · rw [Ne, OnePoint.coe_eq_coe]; norm_num
  · show OnePoint.some 0 = vote (OnePoint.some 0); simp [vote]
  · show OnePoint.some 0 = vote (OnePoint.some (3 / 2)); simp only [vote, OnePoint.coe_eq_coe]; norm_num
/-- `Statement:` under the vote, only `1/2` steps to `1/2` among the points of `QLine`. -/
theorem vote_pre_half (a : QLine) (h : (Motion.ofFun vote).step a (OnePoint.some (1 / 2))) :
    a = OnePoint.some (1 / 2) := by
  induction a using OnePoint.rec with
  | infty => exact absurd h (OnePoint.coe_ne_infty _)
  | coe x =>
    have h' : (1 / 2 : ℚ) = 3 * x ^ 2 - 2 * x ^ 3 := OnePoint.coe_eq_coe.1 h
    have hf : (2 * x - 1) * (2 * x ^ 2 - 2 * x - 1) = 0 := by linear_combination 2 * h'
    rcases mul_eq_zero.1 hf with h1 | h1
    · rw [OnePoint.coe_eq_coe]; linarith
    · exfalso
      have hs : IsSquare ((3 : ℕ) : ℚ) := ⟨2 * x - 1, by push_cast; linear_combination -2 * h1⟩
      exact Nat.prime_three.not_isSquare (Rat.isSquare_natCast_iff.1 hs)
/-- `Statement:` so `1/2` has no two different predecessors under the vote. -/
theorem vote_no_fanIn_half : ¬ (Motion.ofFun vote).FanIn (OnePoint.some (1 / 2)) := by
  rintro ⟨a, b, hab, ha, hb⟩
  exact hab ((vote_pre_half a ha).trans (vote_pre_half b hb).symm)
/-- `Statement:` the vote moves `2` and `-1`. -/
theorem vote_moves (y : QLine) (hy : y = OnePoint.some 2 ∨ y = OnePoint.some (-1)) : vote y ≠ y := by
  rcases hy with rfl | rfl <;> simp only [vote, Ne, OnePoint.coe_eq_coe] <;> norm_num
/-- `Statement:` no strict isomorphism of the vote motion sends `0` to a harmonic point. For `2` and `-1` the proof uses fixed points (`rest_to_rest`); the vote fixes `1/2`, so for `1/2` it uses a second invariant, a point with two different predecessors going to such a point (`fanIn_to`), which needs the map one-to-one. A map of motions that is not one-to-one can send `0` to `1/2` (the `example` after this theorem). -/
theorem no_twin_vote (f : Motion.StrictIso (Motion.ofFun vote) (Motion.ofFun vote)) :
    ¬ Trio (f.hom.toFun (OnePoint.some 0)) := by
  rintro (h | h | h)
  · exact vote_no_fanIn_half (h ▸ fanIn_to f vote_fanIn_zero)
  · exact vote_moves _ (Or.inl h) (rest_to_rest f (by simp [vote]))
  · exact vote_moves _ (Or.inr h) (rest_to_rest f (by simp [vote]))

/-- `Statement:` CONTROL for `no_twin_vote`: the constant map at `1/2` is a map of the vote motion, and it sends `0` to a
harmonic point. -/
example : ∃ f : Motion.Hom (Motion.ofFun vote) (Motion.ofFun vote), Trio (f.toFun (OnePoint.some 0)) :=
  ⟨⟨fun _ => OnePoint.some (1 / 2), fun {_ _} _ => by
      show (OnePoint.some (1 / 2) : QLine) = vote (OnePoint.some (1 / 2))
      exact vote_half.symm, fun _ => rfl⟩, Or.inl rfl⟩


/-- `Statement:` a second relabeling, `x ↦ (x + 1) / (2x - 1)`. -/
def kSwap : QLine → QLine
  | ∞ => OnePoint.some (1 / 2)
  | OnePoint.some x => if 2 * x - 1 = 0 then ∞ else OnePoint.some ((x + 1) / (2 * x - 1))
/-- `Statement:` the map `x ↦ (2x + 1) / (2x)`. -/
def halfStep : QLine → QLine
  | ∞ => OnePoint.some 1
  | OnePoint.some x => if x = 0 then ∞ else OnePoint.some ((2 * x + 1) / (2 * x))

/-- `Statement:` `kSwap` sends `∞`, `0`, `1` to `1/2`, `-1`, `2`. -/
theorem kSwap_corners : kSwap ∞ = OnePoint.some (1 / 2) ∧ kSwap (OnePoint.some 0) = OnePoint.some (-1) ∧
    kSwap (OnePoint.some 1) = OnePoint.some 2 := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [kSwap]

/-- `Statement:` `kSwap` undoes itself. -/
theorem kSwap_kSwap (y : QLine) : kSwap (kSwap y) = y := by
  induction y using OnePoint.rec with
  | infty => norm_num [kSwap]
  | coe x =>
    by_cases hx : 2 * x - 1 = 0
    · have : x = 1 / 2 := by linarith
      subst this; norm_num [kSwap]
    · have e1 : (x + 1) / (2 * x - 1) + 1 = (3 * x) / (2 * x - 1) := by
        rw [eq_div_iff hx, add_mul, div_mul_cancel₀ _ hx]; ring
      have e2 : 2 * ((x + 1) / (2 * x - 1)) - 1 = 3 / (2 * x - 1) := by
        rw [eq_div_iff hx, sub_mul, mul_assoc, div_mul_cancel₀ _ hx]; ring
      have hq : 2 * ((x + 1) / (2 * x - 1)) - 1 ≠ 0 := by
        rw [e2]; exact div_ne_zero (by norm_num) hx
      simp only [kSwap, ite_eq_right hx, ite_eq_right hq, OnePoint.coe_eq_coe]
      rw [e1, e2, div_div_div_cancel_right₀ hx]
      ring

/-- `Statement:` `kSwap` commutes with `halfStep`. -/
theorem kSwap_halfStep (y : QLine) : kSwap (halfStep y) = halfStep (kSwap y) := by
  induction y using OnePoint.rec with
  | infty => norm_num [kSwap, halfStep]
  | coe x =>
    by_cases h0 : x = 0
    · subst h0; norm_num [kSwap, halfStep]
    by_cases hh : 2 * x - 1 = 0
    · have : x = 1 / 2 := by linarith
      subst this; norm_num [kSwap, halfStep]
    by_cases hm : x = -1
    · subst hm; norm_num [kSwap, halfStep]
    have d0 : 2 * x ≠ 0 := mul_ne_zero two_ne_zero h0
    have n2 : 2 * x + 2 ≠ 0 := fun e => hm (by linarith)
    have e1 : (2 * x + 1) / (2 * x) + 1 = (4 * x + 1) / (2 * x) := by
      rw [eq_div_iff d0, add_mul, div_mul_cancel₀ _ d0]; ring
    have e2 : 2 * ((2 * x + 1) / (2 * x)) - 1 = (2 * x + 2) / (2 * x) := by
      rw [eq_div_iff d0, sub_mul, mul_assoc, div_mul_cancel₀ _ d0]; ring
    have e3 : 2 * ((x + 1) / (2 * x - 1)) + 1 = (4 * x + 1) / (2 * x - 1) := by
      rw [eq_div_iff hh, add_mul, mul_assoc, div_mul_cancel₀ _ hh]; ring
    have e4 : 2 * ((x + 1) / (2 * x - 1)) = (2 * x + 2) / (2 * x - 1) := by
      rw [eq_div_iff hh, mul_assoc, div_mul_cancel₀ _ hh]; ring
    have hA : 2 * ((2 * x + 1) / (2 * x)) - 1 ≠ 0 := by rw [e2]; exact div_ne_zero n2 d0
    have hB : (x + 1) / (2 * x - 1) ≠ 0 := div_ne_zero (fun e => hm (by linarith)) hh
    simp only [kSwap, halfStep, ite_eq_right h0, ite_eq_right hh, ite_eq_right hA, ite_eq_right hB, OnePoint.coe_eq_coe]
    rw [e1, e2, e3, e4, div_div_div_cancel_right₀ d0, div_div_div_cancel_right₀ hh]

/-- `Statement:` `kSwap` as a map of `ofFun halfStep` to itself. -/
def kSwapHom : Motion.Hom (Motion.ofFun halfStep) (Motion.ofFun halfStep) where
  toFun := kSwap
  map_step := fun {a b} hab => by
    show kSwap b = halfStep (kSwap a)
    rw [show b = halfStep a from hab, kSwap_halfStep]
  map_up x := by
    show Part.some (kSwap x) = (Part.some x).map kSwap
    rw [Part.map_some]
/-- `Statement:` `kSwap` is a strict isomorphism of `ofFun halfStep` with itself. -/
def kSwapIso : Motion.StrictIso (Motion.ofFun halfStep) (Motion.ofFun halfStep) where
  hom := kSwapHom
  inv := kSwapHom
  left_inv := kSwap_kSwap
  right_inv := kSwap_kSwap

/-- `Statement:` `hSwap` and `halfStep` do not commute at `0`. -/
theorem hSwap_halfStep_differ : hSwap (halfStep (OnePoint.some 0)) ≠ halfStep (hSwap (OnePoint.some 0)) := by
  simp only [hSwap, halfStep]; norm_num [OnePoint.coe_eq_coe]
/-- `Statement:` so `hSwap` is not a map of `ofFun halfStep` to itself. -/
theorem no_hSwap_twin_halfStep : ¬ ∃ h : Motion.Hom (Motion.ofFun halfStep) (Motion.ofFun halfStep), h.toFun = hSwap :=
  fun h => hSwap_halfStep_differ ((twin_iff halfStep).1 h _)

/-- `Statement:` the swap of `1` and `∞` fixes `0` and `2` and commutes with `hSwap`. -/
theorem s1i_rests_and_twins : s1i (OnePoint.some (0 : ℚ)) = OnePoint.some 0 ∧
    s1i (OnePoint.some (2 : ℚ)) = OnePoint.some 2 ∧ ∀ y, hSwap (s1i y) = s1i (hSwap y) := by
  refine ⟨?_, ?_, hSwap_s1i⟩ <;> norm_num [s1i]

/-- `Statement:` the strict isomorphism `twinIso s1i hSwap_s1i` of the motion of `s1i` sends `0` to `2`. -/
example : (twinIso s1i hSwap_s1i).hom.toFun (OnePoint.some (0 : ℚ)) = OnePoint.some 2 :=
  hSwap_corners.2.1

end Die

end ZeroParadox.CornerTwin

section PurityCheck
open ZeroParadox.CornerTwin
#print axioms decEqOnePoint
#print axioms s01
#print axioms s0i
#print axioms s1i
#print axioms corners
#print axioms trio
#print axioms card_corners
#print axioms corners_instance
#print axioms corner_closure
#print axioms fix01
#print axioms half_closure
#print axioms classify
#print axioms card_trio
#print axioms trio_instance
#print axioms exactly_two
#print axioms exactly_one_char_two
#print axioms four_le
#print axioms exactly_one_char_three
#print axioms exists_fixed_of_odd_card
#print axioms s01_involutive
#print axioms s0i_involutive
#print axioms s1i_involutive
#print axioms instance_iff_closed
#print axioms s1i_eq
#print axioms commutes_iff_two
#print axioms instance_iff_closed_two
#print axioms closed_one_iff
#print axioms closed_s01_iff
#print axioms closed_s0i_iff
#print axioms closed_s1i_iff
#print axioms fact3
#print axioms zmod2_one
#print axioms zmod3_one
#print axioms ZeroParadox.CornerTwin.control
#print axioms QLine
#print axioms swapStep
#print axioms swapMotion
#print axioms hSwap
#print axioms rest01
#print axioms rest0i
#print axioms rest1i
#print axioms Special
#print axioms self_iff
#print axioms leaves
#print axioms hSwap_hSwap
#print axioms hSwap_s01
#print axioms hSwap_s0i
#print axioms hSwap_s1i
#print axioms hSwap_step
#print axioms hSwapHom
#print axioms hSwapIso
#print axioms hSwap_corners
#print axioms twinHom
#print axioms twin_iff
#print axioms twinIso
#print axioms turn
#print axioms turn_twin
#print axioms rest_to_rest
#print axioms fanIn_to
#print axioms Trio
#print axioms dbl
#print axioms ZeroParadox.CornerTwin.sq
#print axioms vote
#print axioms dbl_moves
#print axioms sq_moves
#print axioms no_twin_dbl
#print axioms no_twin_sq
#print axioms vote_half
#print axioms vote_fanIn_zero
#print axioms vote_pre_half
#print axioms vote_no_fanIn_half
#print axioms vote_moves
#print axioms no_twin_vote
#print axioms kSwap
#print axioms halfStep
#print axioms kSwap_corners
#print axioms kSwap_kSwap
#print axioms kSwap_halfStep
#print axioms kSwapHom
#print axioms kSwapIso
#print axioms hSwap_halfStep_differ
#print axioms no_hSwap_twin_halfStep
#print axioms s1i_rests_and_twins
end PurityCheck
