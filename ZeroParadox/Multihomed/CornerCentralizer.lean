-- the centralizer of the three corner swaps `s01`, `s0i`, `s1i` of `CornerTwin`, in two readings: inside the group of maps of the projective line they generate, only the identity commutes with all three; among all Möbius maps over a field with `3 ≠ 0`, exactly the identity and the half-turn `x ↦ (x - 2) / (2x - 1)` do, and over `ℚ` the half-turn is `hSwap`; the half-turn is the identity iff `2 = 0`, and lies outside the group when `2 ≠ 0`; the group's members other than the identity sorted into the swaps and the turn `x ↦ 1 / (1 - x)` with its inverse, by trace, determinant, discriminant and fixed points; controls; credits in `CornerCentralizer.md`.
import ZeroParadox.Multihomed.CornerTwin
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Analysis.Complex.Order
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# The centralizer of the corner swaps

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

The maps commuting with the three corner swaps, inside their group and among Möbius maps
(`OnePoint.instGLAction`), and the non-identity maps of that group sorted by trace and determinant. Scope, sources, search: `CornerCentralizer.md`.
-/

set_option maxHeartbeats 400000

open scoped OnePoint
open OnePoint

namespace ZeroParadox.CornerCentralizer

open ZeroParadox.CornerTwin

attribute [local instance] ZeroParadox.CornerTwin.decEqOnePoint

/-! ## § I. The swaps as Möbius maps, over any field -/

section Field
variable {K : Type*} [Field K] [DecidableEq K]

/-- `Statement:` the matrix `[[-1, 1], [0, 1]]` in `GL (Fin 2) K`. -/
def mob01 : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two_of])
/-- `Statement:` the matrix `[[0, 1], [1, 0]]` in `GL (Fin 2) K`. -/
def mob0i : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two_of])
/-- `Statement:` the matrix `[[1, 0], [1, -1]]` in `GL (Fin 2) K`. -/
def mob1i : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two_of])

/-- `Statement:` `mob01` acts on `OnePoint K` as `s01`. -/
theorem mob01_smul (y : OnePoint K) : (mob01 : GL (Fin 2) K) • y = s01 y := by
  induction y using OnePoint.rec with
  | infty => rw [smul_infty_eq_ite]; simp [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, s01]
  | coe x =>
    rw [smul_some_eq_ite]
    simp [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, s01]
    ring
/-- `Statement:` `mob0i` acts on `OnePoint K` as `s0i`. -/
theorem mob0i_smul (y : OnePoint K) : (mob0i : GL (Fin 2) K) • y = s0i y := by
  induction y using OnePoint.rec with
  | infty => rw [smul_infty_eq_ite]; simp [mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, s0i]
  | coe x =>
    rw [smul_some_eq_ite]
    by_cases hx : x = 0 <;> simp [mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, s0i, hx]
/-- `Statement:` `mob1i` acts on `OnePoint K` as `s1i`. -/
theorem mob1i_smul (y : OnePoint K) : (mob1i : GL (Fin 2) K) • y = s1i y := by
  induction y using OnePoint.rec with
  | infty => rw [smul_infty_eq_ite]; simp [mob1i, Matrix.GeneralLinearGroup.mkOfDetNeZero, s1i]
  | coe x =>
    rw [smul_some_eq_ite]
    have e1 : (mob1i : GL (Fin 2) K) 1 0 * x + (mob1i : GL (Fin 2) K) 1 1 = x - 1 := by
      simp [mob1i, Matrix.GeneralLinearGroup.mkOfDetNeZero]; ring
    have e2 : (mob1i : GL (Fin 2) K) 0 0 * x + (mob1i : GL (Fin 2) K) 0 1 = x := by
      simp [mob1i, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    rw [e1, e2]
    by_cases hx : x = 1
    · simp [s1i, hx]
    · have hx' : x - 1 ≠ 0 := sub_ne_zero.2 hx
      simp [s1i, hx, hx']

/-! ## § II. Two matrices act alike iff one is a multiple of the other -/

/-- `Statement:` if every entry of `M` is `t` times the entry of `N`, then `M` and `N` act alike. -/
theorem smul_eq_of_entries {M N : GL (Fin 2) K} {t : K} (h : ∀ i j, M i j = t * N i j)
    (y : OnePoint K) : M • y = N • y := by
  have ht : t ≠ 0 := by
    rintro rfl
    have hd := M.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp [h] at hd
  induction y using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite, smul_infty_eq_ite, h 1 0, h 0 0]
    by_cases hc : N 1 0 = 0
    · simp [hc]
    · simp [hc, ht, mul_div_mul_left]
  | coe x =>
    rw [smul_some_eq_ite, smul_some_eq_ite, h 0 0, h 0 1, h 1 0, h 1 1]
    have e1 : t * N 1 0 * x + t * N 1 1 = t * (N 1 0 * x + N 1 1) := by ring
    have e2 : t * N 0 0 * x + t * N 0 1 = t * (N 0 0 * x + N 0 1) := by ring
    rw [e1, e2]
    by_cases hd : N 1 0 * x + N 1 1 = 0
    · simp [hd]
    · simp [hd, ht, mul_div_mul_left]

/-- `Statement:` a matrix acting as the identity is diagonal with equal diagonal entries. -/
theorem entries_of_smul_eq_self {P : GL (Fin 2) K} (h : ∀ y : OnePoint K, P • y = y) :
    P 1 0 = 0 ∧ P 0 1 = 0 ∧ P 1 1 = P 0 0 := by
  have hinf := h ∞
  rw [smul_infty_eq_self_iff] at hinf
  have hdet := P.det_ne_zero
  rw [Matrix.det_fin_two, hinf] at hdet
  have h11 : P 1 1 ≠ 0 := fun e => hdet (by rw [e]; ring)
  have h0 := h ((0 : K) : OnePoint K)
  rw [smul_some_eq_ite] at h0
  simp only [hinf, mul_zero, zero_add, h11, ↓reduceIte, OnePoint.coe_eq_coe] at h0
  have hb : P 0 1 = 0 := by
    have := (div_eq_zero_iff.1 h0).resolve_right h11
    exact this
  have h1 := h ((1 : K) : OnePoint K)
  rw [smul_some_eq_ite] at h1
  simp only [hinf, hb, mul_one, add_zero, zero_add, h11, ↓reduceIte, OnePoint.coe_eq_coe] at h1
  exact ⟨hinf, hb, ((div_eq_one_iff_eq h11).1 h1).symm⟩

/-- `Statement:` if `M` and `N` act alike, then every entry of `M` is one `t` times the entry of `N`. -/
theorem entries_of_smul_eq {M N : GL (Fin 2) K} (h : ∀ y : OnePoint K, M • y = N • y) :
    ∃ t : K, ∀ i j, M i j = t * N i j := by
  obtain ⟨P, hPdef⟩ : ∃ P : GL (Fin 2) K, P = N⁻¹ * M := ⟨_, rfl⟩
  have hP : ∀ y : OnePoint K, P • y = y := fun y => by rw [hPdef, mul_smul, h, inv_smul_smul]
  obtain ⟨a, b, c⟩ := entries_of_smul_eq_self hP
  have hM : M = N * P := by rw [hPdef]; group
  subst hM
  refine ⟨P 0 0, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, a, b, c] <;> ring

/-! ## § III. OUTSIDE: the Möbius maps commuting with the swaps -/

/-- `Statement:` over any field, a Möbius map commuting with `s01` and `s0i` has a matrix
`[[a, 0], [0, a]]` or `[[a, -2a], [2a, -a]]`. -/
theorem centralizer_entries (g : GL (Fin 2) K) (h01 : ∀ y : OnePoint K, g • s01 y = s01 (g • y))
    (h0i : ∀ y : OnePoint K, g • s0i y = s0i (g • y)) :
    (g 1 0 = 0 ∧ g 0 1 = 0 ∧ g 1 1 = g 0 0) ∨
      (g 1 0 = 2 * g 0 0 ∧ g 0 1 = -2 * g 0 0 ∧ g 1 1 = -g 0 0) := by
  have c01 : ∀ y : OnePoint K, (g * mob01) • y = (mob01 * g) • y := fun y => by
    rw [mul_smul, mul_smul, mob01_smul, mob01_smul, h01]
  have c0i : ∀ y : OnePoint K, (g * mob0i) • y = (mob0i * g) • y := fun y => by
    rw [mul_smul, mul_smul, mob0i_smul, mob0i_smul, h0i]
  obtain ⟨t, ht⟩ := entries_of_smul_eq c01
  obtain ⟨u, hu⟩ := entries_of_smul_eq c0i
  have hdet := g.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  have E1 : -g 0 0 = t * (g 1 0 - g 0 0) := by
    have := ht 0 0
    simp [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  have E2 : g 0 0 + g 0 1 = t * (g 1 1 - g 0 1) := by
    have := ht 0 1
    simp [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  have E3 : -g 1 0 = t * g 1 0 := by
    have := ht 1 0
    simp [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  have E4 : g 1 0 + g 1 1 = t * g 1 1 := by
    have := ht 1 1
    simp [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  have F1 : g 0 1 = u * g 1 0 := by
    have := hu 0 0
    simp [mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  have F2 : g 0 0 = u * g 1 1 := by
    have := hu 0 1
    simp [mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  have F3 : g 1 1 = u * g 0 0 := by
    have := hu 1 0
    simp [mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  have F4 : g 1 0 = u * g 0 1 := by
    have := hu 1 1
    simp [mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  have hu2 : u ^ 2 = 1 := by
    by_contra hne
    have hne' : u ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hne
    have ha : a = 0 := (mul_eq_zero.1 (by linear_combination -F2 - u * F3 :
      (u ^ 2 - 1) * a = 0)).resolve_left hne'
    have hd : d = 0 := (mul_eq_zero.1 (by linear_combination -F3 - u * F2 :
      (u ^ 2 - 1) * d = 0)).resolve_left hne'
    have hb : b = 0 := (mul_eq_zero.1 (by linear_combination -F1 - u * F4 :
      (u ^ 2 - 1) * b = 0)).resolve_left hne'
    exact hdet (by rw [ha, hd, hb]; ring)
  have hu' : (u - 1) * (u + 1) = 0 := by linear_combination hu2
  rcases mul_eq_zero.1 hu' with h1 | h1
  · have hu1 : u = 1 := by linear_combination h1
    subst hu1
    by_cases hc : c = 0
    · exact Or.inl ⟨hc, by linear_combination F1 + hc, by linear_combination -F2⟩
    · exfalso
      have htm : t = -1 := by
        have hct : c * (t + 1) = 0 := by linear_combination -E3
        linear_combination (mul_eq_zero.1 hct).resolve_left hc
      subst htm
      exact hc (by linear_combination E1 + E2 + F2)
  · have hu1 : u = -1 := by linear_combination h1
    subst hu1
    by_cases hc : c = 0
    · left
      have hb : b = 0 := by linear_combination F1 - hc
      have ha : a ≠ 0 := fun ha0 => hdet (by linear_combination d * ha0 - c * hb)
      have htm : t = -1 := by
        have hat : a * (t + 1) = 0 := by linear_combination E2 - (1 + t) * hb + t * F3
        linear_combination (mul_eq_zero.1 hat).resolve_left ha
      subst htm
      have hd0 : d ≠ 0 := fun hd => ha (by linear_combination F2 - hd)
      have h2 : (2 : K) = 0 :=
        (mul_eq_zero.1 (by linear_combination E4 - hc : d * 2 = 0)).resolve_left hd0
      exact ⟨hc, hb, by linear_combination F3 - a * h2⟩
    · right
      have htm : t = -1 := by
        have hct : c * (t + 1) = 0 := by linear_combination -E3
        linear_combination (mul_eq_zero.1 hct).resolve_left hc
      subst htm
      exact ⟨by linear_combination E1, by linear_combination F1 - E1, by linear_combination F3⟩

/-- `Statement:` when `3 ≠ 0`, the matrix `[[1, -2], [2, -1]]` (determinant `3`) in `GL (Fin 2) K`. -/
def halfTurn (h3 : (3 : K) ≠ 0) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -2; 2, -1]
    (by rw [Matrix.det_fin_two_of]; convert h3 using 1; ring)

/-- `Statement:` `halfTurn` commutes with `s01`. -/
theorem halfTurn_s01 (h3 : (3 : K) ≠ 0) (y : OnePoint K) :
    halfTurn h3 • s01 y = s01 (halfTurn h3 • y) := by
  have e : ∀ i j, (halfTurn h3 * (mob01 : GL (Fin 2) K)) i j =
      (-1) * ((mob01 : GL (Fin 2) K) * halfTurn h3) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [halfTurn, mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  rw [← mob01_smul, ← mob01_smul, ← mul_smul, ← mul_smul, smul_eq_of_entries e]
/-- `Statement:` `halfTurn` commutes with `s0i`. -/
theorem halfTurn_s0i (h3 : (3 : K) ≠ 0) (y : OnePoint K) :
    halfTurn h3 • s0i y = s0i (halfTurn h3 • y) := by
  have e : ∀ i j, (halfTurn h3 * (mob0i : GL (Fin 2) K)) i j =
      (-1) * ((mob0i : GL (Fin 2) K) * halfTurn h3) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [halfTurn, mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
  rw [← mob0i_smul, ← mob0i_smul, ← mul_smul, ← mul_smul, smul_eq_of_entries e]
/-- `Statement:` `halfTurn` commutes with `s1i`. -/
theorem halfTurn_s1i (h3 : (3 : K) ≠ 0) (y : OnePoint K) :
    halfTurn h3 • s1i y = s1i (halfTurn h3 • y) := by
  have e : ∀ i j, (halfTurn h3 * (mob1i : GL (Fin 2) K)) i j =
      (-1) * ((mob1i : GL (Fin 2) K) * halfTurn h3) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [halfTurn, mob1i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  rw [← mob1i_smul, ← mob1i_smul, ← mul_smul, ← mul_smul, smul_eq_of_entries e]

/-- `Statement:` OUTSIDE, over a field with `3 ≠ 0`: a Möbius map commutes with `s01`, `s0i` and
`s1i` iff it acts as the identity or as `halfTurn`. -/
theorem centralizer_iff (h3 : (3 : K) ≠ 0) (g : GL (Fin 2) K) :
    ((∀ y : OnePoint K, g • s01 y = s01 (g • y)) ∧ (∀ y : OnePoint K, g • s0i y = s0i (g • y)) ∧
      (∀ y : OnePoint K, g • s1i y = s1i (g • y))) ↔
      ((∀ y : OnePoint K, g • y = y) ∨ (∀ y : OnePoint K, g • y = halfTurn h3 • y)) := by
  constructor
  · rintro ⟨h01, h0i, -⟩
    rcases centralizer_entries g h01 h0i with ⟨c, b, d⟩ | ⟨c, b, d⟩
    · left
      intro y
      have e : ∀ i j, g i j = g 0 0 * (1 : GL (Fin 2) K) i j := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [c, b, d]
      rw [smul_eq_of_entries e y, one_smul]
    · right
      intro y
      have e : ∀ i j, g i j = g 0 0 * (halfTurn h3) i j := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, c, b, d] <;> ring
      exact smul_eq_of_entries e y
  · rintro (hid | hh)
    · exact ⟨fun y => by rw [hid, hid], fun y => by rw [hid, hid], fun y => by rw [hid, hid]⟩
    · exact ⟨fun y => by rw [hh, hh]; exact halfTurn_s01 h3 y,
        fun y => by rw [hh, hh]; exact halfTurn_s0i h3 y,
        fun y => by rw [hh, hh]; exact halfTurn_s1i h3 y⟩

/-- `Statement:` the same with two swaps in place of three: commuting with `s01` and `s0i` is enough. -/
theorem centralizer_iff_two (h3 : (3 : K) ≠ 0) (g : GL (Fin 2) K) :
    ((∀ y : OnePoint K, g • s01 y = s01 (g • y)) ∧ (∀ y : OnePoint K, g • s0i y = s0i (g • y))) ↔
      ((∀ y : OnePoint K, g • y = y) ∨ (∀ y : OnePoint K, g • y = halfTurn h3 • y)) :=
  (commutes_iff_two (fun y => g • y)).symm.trans (centralizer_iff h3 g)

/-- `Statement:` over a field with `3 = 0`: a Möbius map commutes with `s01`, `s0i` and `s1i` iff it
acts as the identity. -/
theorem centralizer_iff_char_three (h3 : (3 : K) = 0) (g : GL (Fin 2) K) :
    ((∀ y : OnePoint K, g • s01 y = s01 (g • y)) ∧ (∀ y : OnePoint K, g • s0i y = s0i (g • y)) ∧
      (∀ y : OnePoint K, g • s1i y = s1i (g • y))) ↔ (∀ y : OnePoint K, g • y = y) := by
  constructor
  · rintro ⟨h01, h0i, -⟩
    rcases centralizer_entries g h01 h0i with ⟨c, b, d⟩ | ⟨c, b, d⟩
    · intro y
      have e : ∀ i j, g i j = g 0 0 * (1 : GL (Fin 2) K) i j := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [c, b, d]
      rw [smul_eq_of_entries e y, one_smul]
    · exfalso
      have hdet := g.det_ne_zero
      rw [Matrix.det_fin_two, c, b, d] at hdet
      exact hdet (by linear_combination (g 0 0) ^ 2 * h3)
  · intro hid
    exact ⟨fun y => by rw [hid, hid], fun y => by rw [hid, hid], fun y => by rw [hid, hid]⟩

/-- `Statement:` when `2 ≠ 0` and `3 ≠ 0`, `halfTurn` sends `∞` to `1/2` and so is not the identity. -/
theorem halfTurn_infty (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    halfTurn h3 • (∞ : OnePoint K) = (((2 : K)⁻¹ : K) : OnePoint K) := by
  rw [smul_infty_eq_ite]
  simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, h2]

/-- `Statement:` when `3 ≠ 0`, `halfTurn` acts as the identity iff `2 = 0`. -/
theorem halfTurn_trivial_iff (h3 : (3 : K) ≠ 0) :
    (∀ y : OnePoint K, halfTurn h3 • y = y) ↔ (2 : K) = 0 := by
  constructor
  · intro h
    by_contra h2
    have e := (halfTurn_infty h2 h3).symm.trans (h ∞)
    exact OnePoint.coe_ne_infty _ e
  · intro h2 y
    have hm : (-1 : K) = 1 := by linear_combination -h2
    have e : ∀ i j, (halfTurn h3 : GL (Fin 2) K) i j = 1 * (1 : GL (Fin 2) K) i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, h2, hm]
    rw [smul_eq_of_entries e y, one_smul]

/-- `Statement:` when `3 ≠ 0`, `halfTurn` undoes itself. -/
theorem halfTurn_halfTurn (h3 : (3 : K) ≠ 0) (y : OnePoint K) : halfTurn h3 • (halfTurn h3 • y) = y := by
  have e : ∀ i j, (halfTurn h3 * halfTurn h3 : GL (Fin 2) K) i j = (-3) * (1 : GL (Fin 2) K) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  rw [← mul_smul, smul_eq_of_entries e y, one_smul]

/-- `Statement:` a Möbius map commuting with `s01`, `s0i` and `s1i` and not acting as the identity
exists iff `2 ≠ 0` and `3 ≠ 0`. -/
theorem centralizer_nontrivial_iff :
    (∃ g : GL (Fin 2) K, ((∀ y : OnePoint K, g • s01 y = s01 (g • y)) ∧
      (∀ y : OnePoint K, g • s0i y = s0i (g • y)) ∧ (∀ y : OnePoint K, g • s1i y = s1i (g • y))) ∧
      ¬ ∀ y : OnePoint K, g • y = y) ↔ (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 := by
  constructor
  · rintro ⟨g, hc, hn⟩
    by_cases h3 : (3 : K) = 0
    · exact absurd ((centralizer_iff_char_three h3 g).1 hc) hn
    · refine ⟨fun h2 => ?_, h3⟩
      rcases (centralizer_iff h3 g).1 hc with hid | hh
      · exact hn hid
      · exact hn fun y => by rw [hh]; exact (halfTurn_trivial_iff h3).2 h2 y
  · rintro ⟨h2, h3⟩
    exact ⟨halfTurn h3, (centralizer_iff h3 _).2 (Or.inr fun _ => rfl),
      fun h => h2 ((halfTurn_trivial_iff h3).1 h)⟩

/-! ## § IV. INSIDE: the group the swaps generate -/

/-- `Statement:` `s01` as a permutation of `OnePoint K`, through `mob01`. -/
def perm01 : Equiv.Perm (OnePoint K) := MulAction.toPerm (mob01 : GL (Fin 2) K)
/-- `Statement:` `s0i` as a permutation of `OnePoint K`, through `mob0i`. -/
def perm0i : Equiv.Perm (OnePoint K) := MulAction.toPerm (mob0i : GL (Fin 2) K)
/-- `Statement:` `s1i` as a permutation of `OnePoint K`, through `mob1i`. -/
def perm1i : Equiv.Perm (OnePoint K) := MulAction.toPerm (mob1i : GL (Fin 2) K)

/-- `Statement:` the subgroup of the permutations of `OnePoint K` generated by the three swaps. -/
def anharmonic (K : Type*) [Field K] [DecidableEq K] : Subgroup (Equiv.Perm (OnePoint K)) :=
  Subgroup.closure {perm01, perm0i, perm1i}

/-- `Statement:` every member of `anharmonic K` acts as a Möbius map. -/
theorem anharmonic_mob {g : Equiv.Perm (OnePoint K)} (hg : g ∈ anharmonic K) :
    ∃ M : GL (Fin 2) K, ∀ y, g y = M • y := by
  have hle : anharmonic K ≤ (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)).range := by
    rw [anharmonic, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact ⟨mob01, rfl⟩
    · exact ⟨mob0i, rfl⟩
    · exact ⟨mob1i, rfl⟩
  obtain ⟨M, hM⟩ := hle hg
  exact ⟨M, fun y => by rw [← hM]; rfl⟩

/-- `Statement:` every member of `anharmonic K` keeps the corners, both ways. -/
theorem anharmonic_corners {g : Equiv.Perm (OnePoint K)} (hg : g ∈ anharmonic K) (y : OnePoint K) :
    y ∈ (corners : Finset (OnePoint K)) ↔ g y ∈ (corners : Finset (OnePoint K)) := by
  have gen : ∀ (s : OnePoint K → OnePoint K), (∀ y, s (s y) = y) →
      (∀ y ∈ (corners : Finset (OnePoint K)), s y ∈ corners) →
      ∀ y, y ∈ (corners : Finset (OnePoint K)) ↔ s y ∈ corners := fun s inv fwd y =>
    ⟨fwd y, fun h => by have := fwd _ h; rwa [inv] at this⟩
  have f01 : ∀ y ∈ (corners : Finset (OnePoint K)), s01 y ∈ corners := by
    intro y hy
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [corners, s01]
  have f0i : ∀ y ∈ (corners : Finset (OnePoint K)), s0i y ∈ corners := by
    intro y hy
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [corners, s0i]
  have f1i : ∀ y ∈ (corners : Finset (OnePoint K)), s1i y ∈ corners := by
    intro y hy
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [corners, s1i]
  have hg' : g ∈ Subgroup.closure ({perm01, perm0i, perm1i} : Set (Equiv.Perm (OnePoint K))) := hg
  clear hg
  revert y
  induction hg' using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · intro y; simpa [perm01, mob01_smul] using gen s01 s01_involutive f01 y
    · intro y; simpa [perm0i, mob0i_smul] using gen s0i s0i_involutive f0i y
    · intro y; simpa [perm1i, mob1i_smul] using gen s1i s1i_involutive f1i y
  | one => intro y; rfl
  | mul x z _ _ ihx ihz => intro y; exact (ihz y).trans (ihx (z y))
  | inv x _ ih =>
    intro y
    have := ih (x⁻¹ y)
    rw [show x (x⁻¹ y) = y by simp] at this
    exact this.symm

/-- `Statement:` INSIDE, over any field: a member of `anharmonic K` commuting with `s01` and `s0i` is
the identity. -/
theorem inside (g : Equiv.Perm (OnePoint K)) (hg : g ∈ anharmonic K) (h01 : Commute g perm01)
    (h0i : Commute g perm0i) : g = 1 := by
  obtain ⟨M, hM⟩ := anharmonic_mob hg
  have h01' : ∀ y : OnePoint K, M • s01 y = s01 (M • y) := fun y => by
    have e := congrArg (fun p : Equiv.Perm (OnePoint K) => p y) h01.eq
    simp only [Equiv.Perm.mul_apply] at e
    rw [hM, hM] at e
    simpa [perm01, mob01_smul] using e
  have h0i' : ∀ y : OnePoint K, M • s0i y = s0i (M • y) := fun y => by
    have e := congrArg (fun p : Equiv.Perm (OnePoint K) => p y) h0i.eq
    simp only [Equiv.Perm.mul_apply] at e
    rw [hM, hM] at e
    simpa [perm0i, mob0i_smul] using e
  have one_of : M 1 0 = 0 → M 0 1 = 0 → M 1 1 = M 0 0 → g = 1 := fun c b d => by
    have e : ∀ i j, M i j = M 0 0 * (1 : GL (Fin 2) K) i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [c, b, d]
    ext y
    rw [hM, Equiv.Perm.one_apply, smul_eq_of_entries e y, one_smul]
  rcases centralizer_entries M h01' h0i' with ⟨c, b, d⟩ | ⟨c, b, d⟩
  · exact one_of c b d
  · by_cases h2 : (2 : K) = 0
    · exact one_of (by linear_combination c + M 0 0 * h2) (by linear_combination b - M 0 0 * h2)
        (by linear_combination d - M 0 0 * h2)
    · exfalso
      have hdet := M.det_ne_zero
      rw [Matrix.det_fin_two, b, c, d] at hdet
      have ha : M 0 0 ≠ 0 := fun ha0 => hdet (by rw [ha0]; ring)
      have hc : M 1 0 ≠ 0 := by rw [c]; exact mul_ne_zero h2 ha
      have hinf := (anharmonic_corners hg ∞).1 (by simp [corners])
      rw [hM, smul_infty_eq_ite] at hinf
      simp only [hc, ↓reduceIte] at hinf
      have e : M 0 0 / M 1 0 = 2⁻¹ := by rw [c]; field_simp
      rw [e] at hinf
      have h21 : (2 : K) = 1 := by simpa [corners, h2] using hinf
      exact one_ne_zero (α := K) (by linear_combination h21)

/-- `Statement:` so the centre of `anharmonic K` is trivial, over any field. -/
theorem center_anharmonic : Subgroup.center (anharmonic K) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [Subgroup.mem_center_iff] at hx
  have m01 : perm01 ∈ anharmonic K := Subgroup.subset_closure (Set.mem_insert _ _)
  have m0i : perm0i ∈ anharmonic K :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have c01 : Commute x.1 perm01 := (congrArg Subtype.val (hx ⟨perm01, m01⟩)).symm
  have c0i : Commute x.1 perm0i := (congrArg Subtype.val (hx ⟨perm0i, m0i⟩)).symm
  exact Subtype.ext (inside x.1 x.2 c01 c0i)

/-- `Statement:` when `2 ≠ 0` and `3 ≠ 0`, `halfTurn` is not in `anharmonic K`. -/
theorem halfTurn_not_mem (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    MulAction.toPerm (halfTurn h3) ∉ anharmonic K := by
  intro hm
  have hinf := (anharmonic_corners hm ∞).1 (by simp [corners])
  rw [MulAction.toPerm_apply, halfTurn_infty h2 h3] at hinf
  have h21 : (2 : K) = 1 := by simpa [corners, h2] using hinf
  exact one_ne_zero (α := K) (by linear_combination h21)

end Field

/-- `Statement:` the centre of `DihedralGroup 3` is trivial. `Reading:` a Mathlib fact to set beside
`center_anharmonic`; no isomorphism between `anharmonic K` and `DihedralGroup 3` is built here. -/
example : Subgroup.center (DihedralGroup 3) = ⊥ :=
  DihedralGroup.center_eq_bot_of_odd_ne_one ⟨1, rfl⟩ (by decide)

open Classical in
/-- `Statement:` OUTSIDE over `ℂ`: `centralizer_iff` at `K = ℂ`. -/
example (g : GL (Fin 2) ℂ) :
    ((∀ y : OnePoint ℂ, g • s01 y = s01 (g • y)) ∧ (∀ y : OnePoint ℂ, g • s0i y = s0i (g • y)) ∧
      (∀ y : OnePoint ℂ, g • s1i y = s1i (g • y))) ↔
      ((∀ y : OnePoint ℂ, g • y = y) ∨
        (∀ y : OnePoint ℂ, g • y = halfTurn (by norm_num : (3 : ℂ) ≠ 0) • y)) :=
  centralizer_iff _ g

/-! ## § V. Over `ℚ` -/

section Rat

/-- `Statement:` over `ℚ`, `halfTurn` acts as `hSwap`. -/
theorem halfTurn_eq_hSwap (y : QLine) : halfTurn (K := ℚ) (by norm_num) • y = hSwap y := by
  induction y using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite]
    norm_num [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, hSwap]
  | coe x =>
    rw [smul_some_eq_ite]
    have e1 : (halfTurn (K := ℚ) (by norm_num) : GL (Fin 2) ℚ) 1 0 * x +
        (halfTurn (K := ℚ) (by norm_num) : GL (Fin 2) ℚ) 1 1 = 2 * x - 1 := by
      simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero]; ring
    have e2 : (halfTurn (K := ℚ) (by norm_num) : GL (Fin 2) ℚ) 0 0 * x +
        (halfTurn (K := ℚ) (by norm_num) : GL (Fin 2) ℚ) 0 1 = x - 2 := by
      simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero]; ring
    rw [e1, e2]
    by_cases hx : 2 * x - 1 = 0 <;> simp [hSwap, hx]

/-- `Statement:` OUTSIDE over `ℚ`: a Möbius map commutes with `s01`, `s0i` and `s1i` iff it acts as
the identity or as `hSwap`. -/
theorem centralizer_rat (g : GL (Fin 2) ℚ) :
    ((∀ y : QLine, g • s01 y = s01 (g • y)) ∧ (∀ y : QLine, g • s0i y = s0i (g • y)) ∧
      (∀ y : QLine, g • s1i y = s1i (g • y))) ↔ ((∀ y : QLine, g • y = y) ∨ (∀ y : QLine, g • y = hSwap y)) := by
  rw [centralizer_iff (by norm_num) g]
  simp only [halfTurn_eq_hSwap]

/-- `Statement:` over `ℚ`, no member of `anharmonic ℚ` acts as `hSwap`. -/
theorem hSwap_not_mem : ∀ g ∈ anharmonic ℚ, ⇑g ≠ hSwap := by
  intro g hg heq
  apply halfTurn_not_mem (K := ℚ) (by norm_num) (by norm_num)
  have e : g = MulAction.toPerm (halfTurn (K := ℚ) (by norm_num)) := by
    ext y
    rw [heq, MulAction.toPerm_apply, halfTurn_eq_hSwap]
  rwa [← e]

/-! Controls. -/

/-- `Statement:` `Special` is decidable, entry by entry. -/
instance decSpecial : DecidablePred Special := fun y => by unfold Special; infer_instance

/-- `Statement:` `hSwap` on the corners and harmonic points (`Special`), the identity elsewhere. -/
def patch (y : QLine) : QLine := if Special y then hSwap y else y

/-- `Statement:` CONTROL: `patch` commutes with `s01`, `s0i` and `s1i`. -/
theorem patch_commutes : (∀ y, patch (s01 y) = s01 (patch y)) ∧ (∀ y, patch (s0i y) = s0i (patch y)) ∧
    (∀ y, patch (s1i y) = s1i (patch y)) := by
  have gen : ∀ s : QLine → QLine, (∀ y, s (s y) = y) → (∀ y, Special y → Special (s y)) →
      (∀ y, hSwap (s y) = s (hSwap y)) → ∀ y, patch (s y) = s (patch y) := by
    intro s inv fwd comm y
    by_cases hy : Special y
    · simp only [patch, hy, fwd y hy, ↓reduceIte, comm]
    · have hsy : ¬ Special (s y) := fun h => hy (by simpa [inv] using fwd _ h)
      simp only [patch, hy, hsy, ↓reduceIte]
  refine ⟨gen s01 s01_involutive ?_ hSwap_s01, gen s0i s0i_involutive ?_ hSwap_s0i, gen s1i s1i_involutive ?_ hSwap_s1i⟩ <;>
  · intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Special, s01, s0i, s1i]

/-- `Statement:` CONTROL: `patch` undoes itself, so it is a permutation of `QLine`. -/
example : Function.Involutive patch := by
  have fwd : ∀ y, Special y → Special (hSwap y) := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Special, hSwap]
  intro y
  by_cases hy : Special y
  · simp only [patch, hy, fwd y hy, ↓reduceIte, hSwap_hSwap]
  · simp only [patch, hy, ↓reduceIte]

/-- `Statement:` CONTROL: `patch` is not a Möbius map. -/
theorem patch_not_mob : ¬ ∃ g : GL (Fin 2) ℚ, ∀ y, g • y = patch y := by
  rintro ⟨g, hg⟩
  have fix : ∀ q : ℚ, ¬ Special (q : QLine) →
      g 0 0 * q + g 0 1 = q * (g 1 0 * q + g 1 1) := by
    intro q hq
    have h := hg (q : QLine)
    rw [smul_some_eq_ite] at h
    simp only [patch, hq, ↓reduceIte] at h
    by_cases hd : g 1 0 * q + g 1 1 = 0
    · simp [hd] at h
    · simp only [hd, ↓reduceIte, OnePoint.coe_eq_coe] at h
      rw [div_eq_iff hd] at h
      exact h
  have n3 := fix 3 (by norm_num [Special])
  have n4 := fix 4 (by norm_num [Special])
  have n5 := fix 5 (by norm_num [Special])
  have hc : g 1 0 ≠ 0 := by
    intro hc
    have h := hg ∞
    have hs : Special (∞ : QLine) := Or.inl rfl
    simp only [patch, hs, ↓reduceIte, hSwap_corners.1] at h
    rw [smul_infty_eq_ite] at h
    simp [hc] at h
  exact hc (by linear_combination (-1 / 2 : ℚ) * n3 + n4 - (1 / 2 : ℚ) * n5)

/-- `Statement:` CONTROL: `mob01` commutes with `s01` and not with `s0i`. -/
theorem mob01_control : (∀ y : QLine, (mob01 : GL (Fin 2) ℚ) • s01 y = s01 ((mob01 : GL (Fin 2) ℚ) • y)) ∧
    ¬ ∀ y : QLine, (mob01 : GL (Fin 2) ℚ) • s0i y = s0i ((mob01 : GL (Fin 2) ℚ) • y) := by
  refine ⟨fun y => by rw [mob01_smul, mob01_smul], fun h => ?_⟩
  have h0 := h (OnePoint.some 0)
  rw [mob01_smul, mob01_smul] at h0
  simp [s01, s0i] at h0

/-- `Statement:` CONTROL: over `ℚ`, the matrix of `mob01` has neither form of `centralizer_entries`. -/
example : ¬ ((mob01 : GL (Fin 2) ℚ) 1 0 = 0 ∧ (mob01 : GL (Fin 2) ℚ) 0 1 = 0 ∧
      (mob01 : GL (Fin 2) ℚ) 1 1 = (mob01 : GL (Fin 2) ℚ) 0 0) ∧
    ¬ ((mob01 : GL (Fin 2) ℚ) 1 0 = 2 * (mob01 : GL (Fin 2) ℚ) 0 0 ∧
      (mob01 : GL (Fin 2) ℚ) 0 1 = -2 * (mob01 : GL (Fin 2) ℚ) 0 0 ∧
      (mob01 : GL (Fin 2) ℚ) 1 1 = -(mob01 : GL (Fin 2) ℚ) 0 0) := by
  constructor <;> rintro ⟨-, h, -⟩ <;> norm_num [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero] at h

end Rat

/-! ## § VI. The turn, and the members of `anharmonic K` -/

section Turn
attribute [local instance] fact3
variable {K : Type*} [Field K] [DecidableEq K]

/-- `Statement:` the matrix `[[0, 1], [-1, 1]]` in `GL (Fin 2) K`; it acts as the turn `x ↦ 1 / (1 - x)` (`mobTurn_coe`). -/
def mobTurn : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 1] (by simp [Matrix.det_fin_two_of])

/-- `Statement:` the turn is `s01`, then `s0i`. -/
theorem mobTurn_smul (y : OnePoint K) : (mobTurn : GL (Fin 2) K) • y = s0i (s01 y) := by
  have e : ∀ i j, (mobTurn : GL (Fin 2) K) i j = 1 * (mob0i * mob01 : GL (Fin 2) K) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mobTurn, mob0i, mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [smul_eq_of_entries e, mul_smul, mob01_smul, mob0i_smul]
/-- `Statement:` its inverse is `s0i`, then `s01`. -/
theorem mobTurn_inv_smul (y : OnePoint K) : (mobTurn : GL (Fin 2) K)⁻¹ • y = s01 (s0i y) := by
  rw [inv_smul_eq_iff, mobTurn_smul, s01_involutive, s0i_involutive]
/-- `Statement:` off `1`, the turn is `x ↦ 1 / (1 - x)`. -/
theorem mobTurn_coe {x : K} (hx : x ≠ 1) :
    (mobTurn : GL (Fin 2) K) • (x : OnePoint K) = ((1 / (1 - x) : K) : OnePoint K) := by
  rw [mobTurn_smul]; simp [s01, s0i, sub_ne_zero.2 (Ne.symm hx)]
/-- `Statement:` off `0`, its inverse is `x ↦ (x - 1) / x`. -/
theorem mobTurn_inv_coe {x : K} (hx : x ≠ 0) :
    (mobTurn : GL (Fin 2) K)⁻¹ • (x : OnePoint K) = (((x - 1) / x : K) : OnePoint K) := by
  rw [mobTurn_inv_smul]; simp [s01, s0i, hx]; field_simp
/-- `Statement:` the turn cycles the corners: `∞` to `0` to `1` to `∞`. -/
theorem mobTurn_corners : (mobTurn : GL (Fin 2) K) • (∞ : OnePoint K) = ((0 : K) : OnePoint K) ∧
    (mobTurn : GL (Fin 2) K) • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
    (mobTurn : GL (Fin 2) K) • ((1 : K) : OnePoint K) = ∞ := by
  simp only [mobTurn_smul]; simp [s01, s0i]
/-- `Statement:` the third iterate of the turn is the identity. -/
theorem mobTurn_iterate_three : (fun y : OnePoint K => (mobTurn : GL (Fin 2) K) • y)^[3] = id := by
  funext y
  have e : ∀ i j, (mobTurn * (mobTurn * mobTurn) : GL (Fin 2) K) i j = (-1) * (1 : GL (Fin 2) K) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mobTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, ← mul_smul]
  rw [smul_eq_of_entries e, one_smul]
/-- `Statement:` CONTROL: in every field the first and the second iterate of the turn are not the identity. -/
example : (fun y : OnePoint K => (mobTurn : GL (Fin 2) K) • y) ≠ id ∧
    (fun y : OnePoint K => (mobTurn : GL (Fin 2) K) • y)^[2] ≠ id := by
  obtain ⟨a, b, -⟩ := mobTurn_corners (K := K)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [a] using congrFun h ∞
  · simpa [a, b] using congrFun h ∞
/-- `Statement:` over `ℚ`, the turn is `CornerTwin.turn`. -/
example (y : QLine) : (mobTurn : GL (Fin 2) ℚ) • y = turn y := mobTurn_smul y

/-- `Statement:` `M` acts as one of the three swaps. -/
def ActsAsSwap (M : GL (Fin 2) K) : Prop :=
  (∀ y : OnePoint K, M • y = s01 y) ∨ (∀ y : OnePoint K, M • y = s0i y) ∨ (∀ y : OnePoint K, M • y = s1i y)
/-- `Statement:` `M` acts as the turn or as its inverse. -/
def ActsAsTurn (M : GL (Fin 2) K) : Prop :=
  (∀ y : OnePoint K, M • y = (mobTurn : GL (Fin 2) K) • y) ∨
    (∀ y : OnePoint K, M • y = (mobTurn : GL (Fin 2) K)⁻¹ • y)

/-- `Statement:` the turn as a permutation of `OnePoint K`. -/
def permTurn : Equiv.Perm (OnePoint K) := MulAction.toPerm (mobTurn : GL (Fin 2) K)

/-- `Statement:` over any field, the members of `anharmonic K` are the identity, the three swaps, the turn and its inverse. -/
theorem mem_anharmonic_iff (g : Equiv.Perm (OnePoint K)) : g ∈ anharmonic K ↔
    g = 1 ∨ g = perm01 ∨ g = perm0i ∨ g = perm1i ∨ g = permTurn ∨ g = permTurn⁻¹ := by
  have m01 : perm01 ∈ anharmonic K := Subgroup.subset_closure (by simp)
  have m0i : perm0i ∈ anharmonic K := Subgroup.subset_closure (by simp)
  have m1i : perm1i ∈ anharmonic K := Subgroup.subset_closure (by simp)
  have pp : (perm01 : Equiv.Perm (OnePoint K)) * perm01 = 1 :=
    Equiv.ext fun y => by simp [perm01, mob01_smul, s01_involutive y]
  have qq : (perm0i : Equiv.Perm (OnePoint K)) * perm0i = 1 :=
    Equiv.ext fun y => by simp [perm0i, mob0i_smul, s0i_involutive y]
  have rq : (perm1i : Equiv.Perm (OnePoint K)) = perm0i * (perm01 * perm0i) :=
    Equiv.ext fun y => by simp [perm1i, perm01, perm0i, mob1i_smul, mob01_smul, mob0i_smul, s1i_eq]
  have tq : (permTurn : Equiv.Perm (OnePoint K)) = perm0i * perm01 :=
    Equiv.ext fun y => by simp [permTurn, perm01, perm0i, mobTurn_smul, mob01_smul, mob0i_smul]
  have ti : (permTurn : Equiv.Perm (OnePoint K))⁻¹ = perm01 * perm0i := by
    rw [tq, mul_inv_rev, inv_eq_of_mul_eq_one_left pp, inv_eq_of_mul_eq_one_left qq]
  have t3 : (permTurn : Equiv.Perm (OnePoint K)) * (permTurn * permTurn) = 1 :=
    Equiv.ext fun y => congrFun (mobTurn_iterate_three (K := K)) y
  have braid : (perm01 : Equiv.Perm (OnePoint K)) * (perm0i * perm01) = perm0i * (perm01 * perm0i) := by
    have h : (permTurn : Equiv.Perm (OnePoint K)) * permTurn = permTurn⁻¹ := (inv_eq_of_mul_eq_one_right t3).symm
    rw [ti, tq] at h
    calc (perm01 : Equiv.Perm (OnePoint K)) * (perm0i * perm01) = (perm01 * perm0i) * perm01 := by group
      _ = perm0i * perm01 * (perm0i * perm01) * perm01 := by rw [h]
      _ = perm0i * (perm01 * perm0i) * (perm01 * perm01) := by group
      _ = _ := by rw [pp, mul_one]
  have pc : ∀ a : Equiv.Perm (OnePoint K), perm01 * (perm01 * a) = a := fun a => by rw [← mul_assoc, pp, one_mul]
  have qc : ∀ a : Equiv.Perm (OnePoint K), perm0i * (perm0i * a) = a := fun a => by rw [← mul_assoc, qq, one_mul]
  constructor
  · intro hg
    rw [ti, tq, rq]
    have lp : ∀ y : Equiv.Perm (OnePoint K), (y = 1 ∨ y = perm01 ∨ y = perm0i ∨ y = perm0i * (perm01 * perm0i) ∨
        y = perm0i * perm01 ∨ y = perm01 * perm0i) → (perm01 * y = 1 ∨ perm01 * y = perm01 ∨ perm01 * y = perm0i ∨
        perm01 * y = perm0i * (perm01 * perm0i) ∨ perm01 * y = perm0i * perm01 ∨ perm01 * y = perm01 * perm0i) := by
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      · simp [pp]
      · simp
      · simp [← braid, pc]
      · simp [braid]
      · simp [pc]
    have lq : ∀ y : Equiv.Perm (OnePoint K), (y = 1 ∨ y = perm01 ∨ y = perm0i ∨ y = perm0i * (perm01 * perm0i) ∨
        y = perm0i * perm01 ∨ y = perm01 * perm0i) → (perm0i * y = 1 ∨ perm0i * y = perm01 ∨ perm0i * y = perm0i ∨
        perm0i * y = perm0i * (perm01 * perm0i) ∨ perm0i * y = perm0i * perm01 ∨ perm0i * y = perm01 * perm0i) := by
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      · simp
      · simp [qq]
      · simp [qc]
      · simp [qc]
      · simp
    have gen : ∀ x ∈ ({perm01, perm0i, perm1i} : Set (Equiv.Perm (OnePoint K))), ∀ y : Equiv.Perm (OnePoint K),
        (y = 1 ∨ y = perm01 ∨ y = perm0i ∨ y = perm0i * (perm01 * perm0i) ∨ y = perm0i * perm01 ∨ y = perm01 * perm0i) →
        (x * y = 1 ∨ x * y = perm01 ∨ x * y = perm0i ∨ x * y = perm0i * (perm01 * perm0i) ∨ x * y = perm0i * perm01 ∨
          x * y = perm01 * perm0i) := by
      rintro x (rfl | rfl | rfl) y hy
      · exact lp y hy
      · exact lq y hy
      · rw [rq, mul_assoc, mul_assoc]; exact lq _ (lp _ (lq y hy))
    have inv : ∀ x ∈ ({perm01, perm0i, perm1i} : Set (Equiv.Perm (OnePoint K))), x⁻¹ = x := by
      rintro x (rfl | rfl | rfl)
      · exact inv_eq_of_mul_eq_one_left pp
      · exact inv_eq_of_mul_eq_one_left qq
      · refine inv_eq_of_mul_eq_one_left ?_
        rw [rq, mul_assoc, mul_assoc, qc, pc, qq]
    rw [anharmonic] at hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact Or.inl rfl
    | mul_left x hx y _ ih => exact gen x hx y ih
    | inv_mul_cancel x hx y _ ih => rw [inv x hx]; exact gen x hx y ih
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact m01
    · exact m0i
    · exact m1i
    · rw [tq]; exact mul_mem m0i m01
    · rw [ti]; exact mul_mem m01 m0i

/-- `Statement:` the sort: a matrix acting as a member `g` of `anharmonic K` acts as a swap, as the turn or as its inverse iff `g` is not the identity. -/
theorem anharmonic_sort {g : Equiv.Perm (OnePoint K)} (hg : g ∈ anharmonic K) {M : GL (Fin 2) K}
    (hM : ∀ y, g y = M • y) : g ≠ 1 ↔ ActsAsSwap M ∨ ActsAsTurn M := by
  constructor
  · intro h1
    rcases (mem_anharmonic_iff g).1 hg with h | rfl | rfl | rfl | rfl | rfl
    · exact absurd h h1
    · exact Or.inl (Or.inl fun y => by rw [← hM, ← mob01_smul]; rfl)
    · exact Or.inl (Or.inr (Or.inl fun y => by rw [← hM, ← mob0i_smul]; rfl))
    · exact Or.inl (Or.inr (Or.inr fun y => by rw [← hM, ← mob1i_smul]; rfl))
    · exact Or.inr (Or.inl fun y => by rw [← hM]; rfl)
    · exact Or.inr (Or.inr fun y => by rw [← hM]; rfl)
  · rintro h rfl
    have hM' : ∀ y : OnePoint K, M • y = y := fun y => (hM y).symm
    rcases h with (h | h | h) | h | h
    · simpa [hM', s01] using h ((0 : K) : OnePoint K)
    · simpa [hM', s0i] using h (∞ : OnePoint K)
    · simpa [hM', s1i] using h (∞ : OnePoint K)
    · simpa [hM', mobTurn_corners.1] using h (∞ : OnePoint K)
    · simpa [hM', mobTurn_inv_smul, s01, s0i] using h (∞ : OnePoint K)

/-! ## § VII. Trace, determinant, discriminant -/

/-- `Statement:` two matrices that act alike: for one `t ≠ 0`, the trace is multiplied by `t`, the determinant and the discriminant by `t ^ 2`. -/
theorem invariants_of_smul_eq {M N : GL (Fin 2) K} (h : ∀ y : OnePoint K, M • y = N • y) :
    ∃ t : K, t ≠ 0 ∧ M.val.trace = t * N.val.trace ∧ M.val.det = t ^ 2 * N.val.det ∧
      M.val.discr = t ^ 2 * N.val.discr := by
  obtain ⟨t, ht⟩ := entries_of_smul_eq h
  have hd : M.val.det = t ^ 2 * N.val.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, ht, ht, ht, ht]; ring
  have htr : M.val.trace = t * N.val.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ht, ht]; ring
  refine ⟨t, ?_, htr, hd, ?_⟩
  · rintro rfl; exact M.det_ne_zero (by rw [hd]; ring)
  · rw [Matrix.discr_fin_two, Matrix.discr_fin_two, htr, hd]; ring

/-- `Statement:` over any field, a matrix acting as a swap has trace `0`, and discriminant `4 t ^ 2` with `t ≠ 0`. -/
theorem swap_trace_discr {M : GL (Fin 2) K} (h : ActsAsSwap M) :
    M.val.trace = 0 ∧ ∃ t : K, t ≠ 0 ∧ M.val.discr = 4 * t ^ 2 := by
  have key : ∀ N : GL (Fin 2) K, (∀ y : OnePoint K, M • y = N • y) → N.val.trace = 0 → N.val.det = -1 →
      M.val.trace = 0 ∧ ∃ t : K, t ≠ 0 ∧ M.val.discr = 4 * t ^ 2 := fun N e tr d => by
    obtain ⟨t, t0, a, -, c⟩ := invariants_of_smul_eq e
    exact ⟨by rw [a, tr, mul_zero], t, t0, by rw [c, Matrix.discr_fin_two, tr, d]; ring⟩
  rcases h with h | h | h
  · refine key mob01 (fun y => by rw [h, mob01_smul]) ?_ ?_ <;>
      simp [mob01, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]
  · refine key mob0i (fun y => by rw [h, mob0i_smul]) ?_ ?_ <;>
      simp [mob0i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]
  · refine key mob1i (fun y => by rw [h, mob1i_smul]) ?_ ?_ <;>
      simp [mob1i, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- `Statement:` over any field, a matrix acting as the turn or its inverse has trace squared equal to determinant, and discriminant `-3 t ^ 2` with `t ≠ 0`. -/
theorem turn_trace_discr {M : GL (Fin 2) K} (h : ActsAsTurn M) :
    M.val.trace ^ 2 = M.val.det ∧ ∃ t : K, t ≠ 0 ∧ M.val.discr = -3 * t ^ 2 := by
  have key : ∀ N : GL (Fin 2) K, (∀ y : OnePoint K, M • y = N • y) → N.val.trace = 1 → N.val.det = 1 →
      M.val.trace ^ 2 = M.val.det ∧ ∃ t : K, t ≠ 0 ∧ M.val.discr = -3 * t ^ 2 := fun N e tr d => by
    obtain ⟨t, t0, a, b, c⟩ := invariants_of_smul_eq e
    exact ⟨by rw [a, b, tr, d]; ring, t, t0, by rw [c, Matrix.discr_fin_two, tr, d]; ring⟩
  rcases h with h | h
  · refine key mobTurn h ?_ ?_ <;>
      simp [mobTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]
  · refine key mobTurn⁻¹ h ?_ ?_ <;>
      simp [mobTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two,
        Matrix.inv_def, Matrix.adjugate_fin_two]

/-- `Statement:` over any field, among the matrices acting as a member of `anharmonic K` other than the identity, trace `0` marks the swaps, and trace squared equal to determinant marks the turn and its inverse. -/
theorem sort_by_trace {g : Equiv.Perm (OnePoint K)} (hg : g ∈ anharmonic K) (h1 : g ≠ 1) {M : GL (Fin 2) K}
    (hM : ∀ y, g y = M • y) :
    (ActsAsSwap M ↔ M.val.trace = 0) ∧ (ActsAsTurn M ↔ M.val.trace ^ 2 = M.val.det) := by
  have no : ¬ (M.val.trace = 0 ∧ M.val.trace ^ 2 = M.val.det) := fun ⟨a, b⟩ =>
    M.det_ne_zero (by rw [← b, a]; ring)
  have s := (anharmonic_sort hg hM).1 h1
  exact ⟨⟨fun h => (swap_trace_discr h).1, fun h => s.resolve_right fun t => no ⟨h, (turn_trace_discr t).1⟩⟩,
    ⟨fun h => (turn_trace_discr h).1, fun h => s.resolve_left fun t => no ⟨(swap_trace_discr t).1, h⟩⟩⟩

/-- `Statement:` CONTROL for `sort_by_trace` without `g ≠ 1`: when `2 = 0` the identity matrix has trace `0`, and when `3 = 0` its trace squared is its determinant. -/
example : ((2 : K) = 0 → (1 : GL (Fin 2) K).val.trace = 0) ∧
    ((3 : K) = 0 → (1 : GL (Fin 2) K).val.trace ^ 2 = (1 : GL (Fin 2) K).val.det) := by
  refine ⟨fun h => by simpa [Matrix.trace_fin_two, one_add_one_eq_two] using h, fun h => ?_⟩
  simp only [Units.val_one, Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.det_one]
  linear_combination h

/-- `Statement:` when `3 ≠ 0`, a matrix acting as `halfTurn` has trace `0`, as a swap does, and discriminant `-3 t ^ 2`, as the turn does, with `t ≠ 0` when `2 ≠ 0`. -/
theorem halfTurn_trace_discr (h3 : (3 : K) ≠ 0) {M : GL (Fin 2) K}
    (h : ∀ y : OnePoint K, M • y = halfTurn h3 • y) :
    M.val.trace = 0 ∧ ∃ t : K, ((2 : K) ≠ 0 → t ≠ 0) ∧ M.val.discr = -3 * t ^ 2 := by
  have tr : (halfTurn h3).val.trace = 0 := by
    simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]
  have d : (halfTurn h3).val.det = 3 := by
    simp [halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]; ring
  obtain ⟨t, t0, a, -, c⟩ := invariants_of_smul_eq h
  exact ⟨by rw [a, tr, mul_zero], 2 * t, fun h2 => mul_ne_zero h2 t0,
    by rw [c, Matrix.discr_fin_two, tr, d]; ring⟩

/-- `Statement:` CONTROL for `sort_by_trace` without membership in `anharmonic K`: when `2 ≠ 0` and `3 ≠ 0`, `halfTurn` has trace `0` and does not act as a swap. -/
theorem halfTurn_not_swap (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (halfTurn h3).val.trace = 0 ∧ ¬ ActsAsSwap (halfTurn h3) := by
  refine ⟨(halfTurn_trace_discr h3 fun _ => rfl).1, fun h => ?_⟩
  have h21 : (2 : K) ≠ 1 := fun e => one_ne_zero (α := K) (by linear_combination e)
  rcases h with h | h | h <;> have := h ∞ <;> rw [halfTurn_infty h2 h3] at this <;>
    simp [s01, s0i, s1i, h2, h21] at this

/-- `Statement:` CONTROL for the turn: over `ℚ`, `[[0, 2], [-1/2, 1]]` has trace squared equal to determinant and acts neither as the turn nor as its inverse. -/
example : ∃ M : GL (Fin 2) ℚ, M.val.trace ^ 2 = M.val.det ∧ ¬ ActsAsTurn M := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 2; -1/2, 1] (by norm_num [Matrix.det_fin_two_of]), ?_, ?_⟩
  · norm_num [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]
  · rintro (h | h) <;> have := h ((0 : ℚ) : OnePoint ℚ) <;> rw [smul_some_eq_ite] at this
    · rw [mobTurn_corners.2.1] at this
      norm_num [Matrix.GeneralLinearGroup.mkOfDetNeZero] at this
    · rw [mobTurn_inv_smul] at this
      norm_num [Matrix.GeneralLinearGroup.mkOfDetNeZero, s01, s0i] at this

/-- `Statement:` a matrix acting as a swap is `Matrix.IsParabolic` iff `2 = 0`. -/
theorem swap_isParabolic_iff {M : GL (Fin 2) K} (h : ActsAsSwap M) : M.IsParabolic ↔ (2 : K) = 0 := by
  obtain ⟨-, t, t0, d⟩ := swap_trace_discr h
  constructor
  · rintro ⟨-, h0⟩
    have : (2 : K) ^ 2 * t ^ 2 = 0 := by rw [← h0, d]; ring
    simpa [t0] using this
  · intro h2
    refine ⟨?_, by rw [d]; linear_combination 2 * t ^ 2 * h2⟩
    rintro ⟨a, ha⟩
    have hid : ∀ y : OnePoint K, M • y = y := fun y => by
      have e : ∀ i j, M i j = a * (1 : GL (Fin 2) K) i j := by
        intro i j; rw [← ha]; fin_cases i <;> fin_cases j <;> simp
      rw [smul_eq_of_entries e y, one_smul]
    exact ((anharmonic_sort (one_mem _) fun y => (hid y).symm).2 (Or.inl h)) rfl
/-- `Statement:` a matrix acting as the turn or its inverse is `Matrix.IsParabolic` iff `3 = 0`. -/
theorem turn_isParabolic_iff {M : GL (Fin 2) K} (h : ActsAsTurn M) : M.IsParabolic ↔ (3 : K) = 0 := by
  obtain ⟨-, t, t0, d⟩ := turn_trace_discr h
  constructor
  · rintro ⟨-, h0⟩
    have : (3 : K) * t ^ 2 = 0 := by linear_combination -h0 + d
    simpa [t0] using this
  · intro h3
    refine ⟨?_, by rw [d]; linear_combination -t ^ 2 * h3⟩
    rintro ⟨a, ha⟩
    have hid : ∀ y : OnePoint K, M • y = y := fun y => by
      have e : ∀ i j, M i j = a * (1 : GL (Fin 2) K) i j := by
        intro i j; rw [← ha]; fin_cases i <;> fin_cases j <;> simp
      rw [smul_eq_of_entries e y, one_smul]
    exact ((anharmonic_sort (one_mem _) fun y => (hid y).symm).2 (Or.inr h)) rfl

/-! ## § VIII. Fixed points -/

omit [DecidableEq K] in
/-- `Statement:` the points `s01` fixes: `∞` and `1/2` when `2 ≠ 0`, only `∞` when `2 = 0`. -/
theorem fixedPoints_s01 : ((2 : K) ≠ 0 →
      Function.fixedPoints (s01 : OnePoint K → OnePoint K) = {∞, (((2 : K)⁻¹ : K) : OnePoint K)}) ∧
    ((2 : K) = 0 → Function.fixedPoints (s01 : OnePoint K → OnePoint K) = {∞}) := by
  refine ⟨fun h2 => Set.ext fun y => ⟨fun h => ?_, ?_⟩, fun h2 => Set.ext fun y => ⟨fun h => ?_, ?_⟩⟩
  · rcases fix01 y h with h | h
    · exact Or.inl h
    · exact Or.inr h.2
  · rintro (rfl | rfl)
    · rfl
    · show s01 _ = _
      simp only [s01, OnePoint.coe_eq_coe]; field_simp; ring
  · exact (fix01 y h).resolve_right fun h => h.1 h2
  · rintro rfl; rfl
/-- `Statement:` the points `s0i` fixes are `1` and `-1`, over any field. -/
theorem fixedPoints_s0i :
    Function.fixedPoints (s0i : OnePoint K → OnePoint K) = {((1 : K) : OnePoint K), ((-1 : K) : OnePoint K)} := by
  ext y
  show s0i y = y ↔ _
  induction y using OnePoint.rec with
  | infty => simp [s0i]
  | coe x =>
    by_cases h0 : x = 0
    · subst h0; simp [s0i, eq_comm (a := (0 : K))]
    · simp only [s0i, h0, ite_false, OnePoint.coe_eq_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← mul_eq_one_iff_inv_eq₀ h0, mul_self_eq_one_iff]
/-- `Statement:` the points `s1i` fixes are `0` and `2`, over any field. -/
theorem fixedPoints_s1i :
    Function.fixedPoints (s1i : OnePoint K → OnePoint K) = {((0 : K) : OnePoint K), ((2 : K) : OnePoint K)} := by
  ext y
  show s1i y = y ↔ _
  induction y using OnePoint.rec with
  | infty => simp [s1i]
  | coe x =>
    by_cases h1 : x = 1
    · subst h1
      have : (1 : K) ≠ 2 := fun e => one_ne_zero (α := K) (by linear_combination -e)
      simp [s1i, this]
    · have d : x - 1 ≠ 0 := sub_ne_zero.2 h1
      simp only [s1i, h1, ite_false, OnePoint.coe_eq_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [div_eq_iff d, ← sub_eq_zero (b := (2 : K)), ← mul_eq_zero]
      constructor <;> intro h <;> linear_combination -h

/-- `Statement:` a matrix acting as a swap fixes exactly two points when `2 ≠ 0`, and exactly one when `2 = 0`. -/
theorem swap_ncard_fixedBy {M : GL (Fin 2) K} (h : ActsAsSwap M) :
    ((2 : K) ≠ 0 → (MulAction.fixedBy (OnePoint K) M).ncard = 2) ∧
      ((2 : K) = 0 → (MulAction.fixedBy (OnePoint K) M).ncard = 1) := by
  have e : ∀ s : OnePoint K → OnePoint K, (∀ y, M • y = s y) →
      MulAction.fixedBy (OnePoint K) M = Function.fixedPoints s := fun s hs => by
    ext y; rw [MulAction.mem_fixedBy, hs]; rfl
  rcases h with h | h | h <;> rw [e _ h]
  · exact ⟨fun h2 => by rw [fixedPoints_s01.1 h2, Set.ncard_pair (OnePoint.infty_ne_coe _)],
      fun h2 => by rw [fixedPoints_s01.2 h2, Set.ncard_singleton]⟩
  · rw [fixedPoints_s0i]
    refine ⟨fun h2 => Set.ncard_pair ?_, fun h2 => ?_⟩
    · rw [Ne, OnePoint.coe_eq_coe]; intro e; exact h2 (by linear_combination e)
    · rw [show (-1 : K) = 1 by linear_combination -h2, Set.pair_eq_singleton, Set.ncard_singleton]
  · rw [fixedPoints_s1i]
    refine ⟨fun h2 => Set.ncard_pair ?_, fun h2 => ?_⟩
    · rw [Ne, OnePoint.coe_eq_coe]; exact Ne.symm h2
    · rw [h2, Set.pair_eq_singleton, Set.ncard_singleton]

/-- `Statement:` over any field, a point is fixed by the turn iff it is some `x` in `K` with `x ^ 2 - x + 1 = 0`. -/
theorem mobTurn_fixed_iff (y : OnePoint K) :
    (mobTurn : GL (Fin 2) K) • y = y ↔ ∃ x : K, y = (x : OnePoint K) ∧ x ^ 2 - x + 1 = 0 := by
  induction y using OnePoint.rec with
  | infty => rw [mobTurn_corners.1]; simp
  | coe x =>
    rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
    have e : (mobTurn : GL (Fin 2) K).fixpointPolynomial.aeval x = -(x ^ 2 - x + 1) := by
      simp [Matrix.GeneralLinearGroup.fixpointPolynomial, mobTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero]; ring
    simp only [e, neg_eq_zero, OnePoint.coe_eq_coe, exists_eq_left']
/-- `Statement:` every matrix acting as the turn or its inverse fixes the same points as `mobTurn`. -/
theorem turn_fixedBy {M : GL (Fin 2) K} (h : ActsAsTurn M) :
    MulAction.fixedBy (OnePoint K) M = MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K) := by
  ext y
  rw [MulAction.mem_fixedBy, MulAction.mem_fixedBy]
  rcases h with h | h <;> rw [h]
  rw [inv_smul_eq_iff, eq_comm]

/-- `Statement:` when `2 ≠ 0` and `r * r = -3`, the turn fixes exactly `(1 + r) / 2` and `(1 - r) / 2`. -/
theorem mobTurn_fixedBy_of_sq (h2 : (2 : K) ≠ 0) {r : K} (hr : r * r = -3) :
    MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K) =
      {(((1 + r) / 2 : K) : OnePoint K), (((1 - r) / 2 : K) : OnePoint K)} := by
  ext y
  rw [MulAction.mem_fixedBy, mobTurn_fixed_iff]
  constructor
  · rintro ⟨x, rfl, hx⟩
    have : (2 * x - (1 + r)) * (2 * x - (1 - r)) = 0 := by linear_combination 4 * hx - hr
    rcases mul_eq_zero.1 this with e | e
    · left; rw [OnePoint.coe_eq_coe, eq_div_iff h2]; linear_combination e
    · right; rw [Set.mem_singleton_iff, OnePoint.coe_eq_coe, eq_div_iff h2]; linear_combination e
  · rintro (rfl | rfl) <;> refine ⟨_, rfl, ?_⟩ <;> field_simp <;> linear_combination hr
/-- `Statement:` over a field with `2 ≠ 0`, the turn fixes a point iff `-3` is a square. -/
theorem mobTurn_fixes_iff (h2 : (2 : K) ≠ 0) :
    (∃ y : OnePoint K, (mobTurn : GL (Fin 2) K) • y = y) ↔ IsSquare (-3 : K) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, -, hx⟩ := (mobTurn_fixed_iff y).1 hy
    exact ⟨2 * x - 1, by linear_combination -4 * hx⟩
  · rintro ⟨r, hr⟩
    refine ⟨(((1 + r) / 2 : K) : OnePoint K), ?_⟩
    rw [← MulAction.mem_fixedBy, mobTurn_fixedBy_of_sq h2 hr.symm]; exact Or.inl rfl
/-- `Statement:` when `2 ≠ 0`, `3 ≠ 0` and `-3` is a square, the turn fixes exactly two points. -/
theorem mobTurn_ncard_fixedBy (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hs : IsSquare (-3 : K)) :
    (MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K)).ncard = 2 := by
  obtain ⟨r, hr⟩ := hs
  rw [mobTurn_fixedBy_of_sq h2 hr.symm, Set.ncard_pair]
  rw [Ne, OnePoint.coe_eq_coe, div_left_inj' h2]
  intro e
  have r0 : r = 0 := (mul_eq_zero.1 (by linear_combination e : (2 : K) * r = 0)).resolve_left h2
  exact h3 (by rw [r0] at hr; linear_combination -hr)
/-- `Statement:` when `3 = 0`, the turn fixes exactly one point, `-1`. -/
theorem mobTurn_fixedBy_char_three (h3 : (3 : K) = 0) :
    MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K) = {((-1 : K) : OnePoint K)} := by
  ext y
  rw [MulAction.mem_fixedBy, mobTurn_fixed_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl, hx⟩
    have : (x + 1) ^ 2 = 0 := by linear_combination hx + x * h3
    rw [OnePoint.coe_eq_coe]; linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · rintro rfl; exact ⟨-1, rfl, by linear_combination h3⟩
/-- `Statement:` over a field with `3 ≠ 0`, `2 = 0` included, the turn fixes a point iff `K` has a primitive cube root of unity. -/
theorem mobTurn_fixes_iff_primitiveRoot (h3 : (3 : K) ≠ 0) :
    (∃ y : OnePoint K, (mobTurn : GL (Fin 2) K) • y = y) ↔ ∃ z : K, IsPrimitiveRoot z 3 := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, -, hx⟩ := (mobTurn_fixed_iff y).1 hy
    refine ⟨-x, ?_⟩
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime (by linear_combination -(x + 1) * hx) fun e => h3 ?_
    have : x = -1 := by linear_combination -e
    rw [this] at hx; linear_combination hx
  · rintro ⟨z, hz⟩
    refine ⟨((-z : K) : OnePoint K), (mobTurn_fixed_iff _).2 ⟨_, rfl, ?_⟩⟩
    have h1 : z - 1 ≠ 0 := sub_ne_zero.2 (hz.ne_one (by norm_num))
    exact (mul_eq_zero.1 (by linear_combination hz.pow_eq_one : (z - 1) * ((-z) ^ 2 - (-z) + 1) = 0)).resolve_left h1

/-- `Statement:` for a primitive cube root of unity `z`, `2 = 0` included, the turn fixes exactly two points, `-z` and `1 + z`. -/
theorem mobTurn_fixedBy_of_primitiveRoot {z : K} (hz : IsPrimitiveRoot z 3) :
    MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K) = {((-z : K) : OnePoint K), ((1 + z : K) : OnePoint K)} ∧
      (MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K)).ncard = 2 := by
  have h1 : z - 1 ≠ 0 := sub_ne_zero.2 (hz.ne_one (by norm_num))
  have q : z ^ 2 + z + 1 = 0 :=
    (mul_eq_zero.1 (by linear_combination hz.pow_eq_one : (z - 1) * (z ^ 2 + z + 1) = 0)).resolve_left h1
  have e : MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K) =
      {((-z : K) : OnePoint K), ((1 + z : K) : OnePoint K)} := by
    ext y
    rw [MulAction.mem_fixedBy, mobTurn_fixed_iff]
    constructor
    · rintro ⟨x, rfl, hx⟩
      rcases mul_eq_zero.1 (by linear_combination hx - q : (x + z) * (x - (1 + z)) = 0) with e | e
      · left; rw [OnePoint.coe_eq_coe]; linear_combination e
      · right; rw [Set.mem_singleton_iff, OnePoint.coe_eq_coe]; linear_combination e
    · rintro (rfl | rfl)
      · exact ⟨_, rfl, by linear_combination q⟩
      · exact ⟨_, rfl, by linear_combination q⟩
  refine ⟨e, ?_⟩
  rw [e, Set.ncard_pair]
  rw [Ne, OnePoint.coe_eq_coe]
  intro d
  have h3 : (3 : K) = 0 := by linear_combination 4 * q + (1 + 2 * z) * d
  have : (z - 1) ^ 3 = 0 := by linear_combination hz.pow_eq_one - (z ^ 2 - z) * h3
  exact h1 (pow_eq_zero_iff (by norm_num) |>.1 this)

/-- `Statement:` CONTROL for `mobTurn_fixes_iff` without `2 ≠ 0`: in `ZMod 2`, `-3` is a square and the turn fixes no point. -/
example : IsSquare (-3 : ZMod 2) ∧ ¬ ∃ y : OnePoint (ZMod 2), (mobTurn : GL (Fin 2) (ZMod 2)) • y = y := by
  refine ⟨⟨1, by decide⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, -, hx⟩ := (mobTurn_fixed_iff y).1 hy
  revert x; decide
/-- `Statement:` CONTROL for `mobTurn_fixes_iff_primitiveRoot` without `3 ≠ 0`: in `ZMod 3` the turn fixes a point and there is no primitive cube root of unity. -/
example : (∃ y : OnePoint (ZMod 3), (mobTurn : GL (Fin 2) (ZMod 3)) • y = y) ∧ ¬ ∃ z : ZMod 3, IsPrimitiveRoot z 3 := by
  refine ⟨⟨_, (mobTurn_fixed_iff _).2 ⟨-1, rfl, by decide⟩⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h : ∀ z : ZMod 3, z ^ 3 = 1 → z = 1 := by decide
  exact hz.ne_one (by norm_num) (h z hz.pow_eq_one)
/-- `Statement:` in the field with four elements, where `2 = 0` too, the turn fixes a point. -/
example [DecidableEq (GaloisField 2 2)] : (2 : GaloisField 2 2) = 0 ∧
    ∃ y : OnePoint (GaloisField 2 2), (mobTurn : GL (Fin 2) (GaloisField 2 2)) • y = y := by
  have h2 : (2 : GaloisField 2 2) = 0 := by exact_mod_cast CharP.cast_eq_zero (GaloisField 2 2) 2
  have hc : Nat.card (GaloisField 2 2) = 4 := by rw [GaloisField.card 2 2 (by norm_num)]; norm_num
  refine ⟨h2, ?_⟩
  obtain ⟨x, h0, h1⟩ : ∃ x : GaloisField 2 2, x ≠ 0 ∧ x ≠ 1 := by
    by_contra h
    push Not at h
    have := Set.ncard_le_ncard (fun x _ => by by_cases h0 : x = 0 <;> simp [h0, h x] :
      (Set.univ : Set (GaloisField 2 2)) ⊆ {0, 1})
    rw [Set.ncard_univ, hc, Set.ncard_pair zero_ne_one] at this
    omega
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hp : x ^ 4 = x := by
    have := FiniteField.pow_card x
    rwa [← Nat.card_eq_fintype_card, hc] at this
  refine ⟨(x : OnePoint _), (mobTurn_fixed_iff _).2 ⟨x, rfl, ?_⟩⟩
  have : x * (x - 1) * (x ^ 2 - x + 1) = 0 := by linear_combination hp - (x ^ 3 - x ^ 2) * h2
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h0 (sub_ne_zero.2 h1))

/-- `Statement:` when `3 ≠ 0`, `halfTurn` and the turn fix the same points iff `2 ≠ 0`. -/
theorem halfTurn_fixedBy_iff (h3 : (3 : K) ≠ 0) :
    MulAction.fixedBy (OnePoint K) (halfTurn h3) = MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K) ↔
      (2 : K) ≠ 0 := by
  constructor
  · intro h h2
    have : (∞ : OnePoint K) ∈ MulAction.fixedBy (OnePoint K) (mobTurn : GL (Fin 2) K) :=
      h ▸ (halfTurn_trivial_iff h3).2 h2 ∞
    rw [MulAction.mem_fixedBy, mobTurn_corners.1] at this
    exact OnePoint.coe_ne_infty _ this
  · intro h2
    ext y
    rw [MulAction.mem_fixedBy, MulAction.mem_fixedBy, mobTurn_fixed_iff]
    induction y using OnePoint.rec with
    | infty => rw [halfTurn_infty h2 h3]; simp
    | coe x =>
      rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
      have e : (halfTurn h3).fixpointPolynomial.aeval x = 2 * (x ^ 2 - x + 1) := by
        simp [Matrix.GeneralLinearGroup.fixpointPolynomial, halfTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero]; ring
      simp only [e, mul_eq_zero, h2, false_or, OnePoint.coe_eq_coe, exists_eq_left']

/-- `Statement:` CONTROL for `3 ≠ 0`: when `3 = 0` the matrix of `halfTurn` has determinant `0`, so it is no Möbius map. -/
example (h3 : (3 : K) = 0) : (!![1, -2; 2, -1] : Matrix (Fin 2) (Fin 2) K).det = 0 := by
  rw [Matrix.det_fin_two_of]; linear_combination h3

end Turn

/-! ## § IX. Over an ordered field -/

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `Statement:` over a linearly ordered field, every matrix acting as a swap is hyperbolic in Mathlib's sense: its discriminant is positive. -/
theorem swap_isHyperbolic {M : GL (Fin 2) K} (h : ActsAsSwap M) : M.IsHyperbolic := by
  obtain ⟨-, t, t0, d⟩ := swap_trace_discr h
  show 0 < M.val.discr
  rw [d]; positivity
/-- `Statement:` over a linearly ordered field, every matrix acting as the turn or its inverse is elliptic in Mathlib's sense: its discriminant is negative. -/
theorem turn_isElliptic {M : GL (Fin 2) K} (h : ActsAsTurn M) : M.IsElliptic := by
  obtain ⟨-, t, t0, d⟩ := turn_trace_discr h
  show M.val.discr < 0
  have : 0 < t ^ 2 := by positivity
  rw [d]; linarith
/-- `Statement:` over a linearly ordered field, every matrix acting as `halfTurn` has trace `0`, as the swaps do, and is elliptic, as the turn is. -/
theorem halfTurn_isElliptic {M : GL (Fin 2) K} (h : ∀ y : OnePoint K, M • y = halfTurn (three_ne_zero' K) • y) :
    M.val.trace = 0 ∧ M.IsElliptic := by
  obtain ⟨tr, t, t0, d⟩ := halfTurn_trace_discr _ h
  refine ⟨tr, ?_⟩
  show M.val.discr < 0
  have := t0 two_ne_zero
  have : 0 < t ^ 2 := by positivity
  rw [d]; linarith
/-- `Statement:` CONTROL: the identity matrix acts neither as a swap nor as the turn or its inverse, and is neither hyperbolic nor elliptic. -/
example : ¬ (ActsAsSwap (1 : GL (Fin 2) K) ∨ ActsAsTurn (1 : GL (Fin 2) K)) ∧
    ¬ (1 : GL (Fin 2) K).IsHyperbolic ∧ ¬ (1 : GL (Fin 2) K).IsElliptic := by
  have : (1 : GL (Fin 2) K).val.discr = 0 := by
    rw [Matrix.discr_fin_two]; simp; norm_num
  exact ⟨fun h => (anharmonic_sort (one_mem _) fun y => (one_smul _ y).symm).2 h rfl,
    fun h => (ne_of_gt h) this, fun h => (ne_of_lt h) this⟩

end Ordered

open scoped ComplexOrder in
open Classical in
/-- `Statement:` CONTROL for the linear order: over `ℂ` with Mathlib's partial order `ComplexOrder`, `mobTurn` is elliptic and a matrix acting as the turn is hyperbolic. -/
example : (mobTurn : GL (Fin 2) ℂ).IsElliptic ∧ ∃ M : GL (Fin 2) ℂ, ActsAsTurn M ∧ M.IsHyperbolic := by
  constructor
  · show Matrix.discr _ < 0
    rw [Matrix.discr_fin_two]
    simp [mobTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, Complex.I; -Complex.I, Complex.I]
      (by simp [Matrix.det_fin_two_of]), Or.inl (smul_eq_of_entries (t := Complex.I) fun i j => ?_), ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [mobTurn, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · show 0 < Matrix.discr _
      rw [Matrix.discr_fin_two]
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two]

/-! ## § X. The norm of `trace ^ 2 / det` -/

/-- `Statement:` over any field, `trace ^ 2 / det` is `0` on every matrix acting as a swap and `1` on every matrix acting as the turn or its inverse. -/
theorem trace_sq_div_det {K : Type*} [Field K] [DecidableEq K] (M : GL (Fin 2) K) :
    (ActsAsSwap M → M.val.trace ^ 2 / M.val.det = 0) ∧ (ActsAsTurn M → M.val.trace ^ 2 / M.val.det = 1) :=
  ⟨fun h => by rw [(swap_trace_discr h).1]; simp,
    fun h => by rw [(turn_trace_discr h).1]; exact div_self M.det_ne_zero⟩
/-- `Statement:` over every normed field, `‖trace ^ 2 / det‖ ≤ 1` for every matrix acting as one of the five maps. -/
theorem norm_trace_sq_div_det_le {K : Type*} [NormedField K] [DecidableEq K] {M : GL (Fin 2) K}
    (h : ActsAsSwap M ∨ ActsAsTurn M) : ‖M.val.trace ^ 2 / M.val.det‖ ≤ 1 := by
  rcases h with h | h
  · rw [(trace_sq_div_det M).1 h]; simp
  · rw [(trace_sq_div_det M).2 h]; simp
/-- `Statement:` CONTROL: over `ℝ` the identity matrix is outside the bound, with the value `4`. -/
example : ‖(1 : GL (Fin 2) ℝ).val.trace ^ 2 / (1 : GL (Fin 2) ℝ).val.det‖ = 4 := by
  norm_num [Matrix.trace_fin_two]

section Padic

open Classical in
/-- `Statement:` over `ℚ_[2]`, the matrix `[[2, 0], [0, 1]]`, acting as `x ↦ 2 x`, is outside the bound: the norm is `2`. -/
theorem double_norm_trace_sq_div_det : ∃ M : GL (Fin 2) ℚ_[2],
    (∀ x : ℚ_[2], M • (x : OnePoint ℚ_[2]) = ((2 * x : ℚ_[2]) : OnePoint ℚ_[2])) ∧
      ‖M.val.trace ^ 2 / M.val.det‖ = 2 := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp [Matrix.det_fin_two_of]), fun x => ?_, ?_⟩
  · rw [smul_some_eq_ite]; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  · have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
      have := (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).2 (by norm_num); exact_mod_cast this
    have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by have := Padic.norm_p (p := 2); exact_mod_cast this
    have e : (2 : ℚ_[2]) + 1 = 3 := by norm_num
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two, Matrix.det_fin_two, e, h3, h2]

/-- `Statement:` `-3` is not a square in `ℚ_[2]`: modulo 8 it is `5`, and no square is. -/
theorem neg_three_not_isSquare_q2 : ¬ IsSquare (-3 : ℚ_[2]) := by
  rintro ⟨x, hx⟩
  have h3 : ‖(-3 : ℚ_[2])‖ = 1 := by
    rw [norm_neg]
    have := (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).2 (by norm_num); exact_mod_cast this
  have hn : ‖x‖ ≤ 1 := by
    rw [hx, norm_mul] at h3
    nlinarith [norm_nonneg x]
  obtain ⟨z, rfl⟩ : ∃ z : ℤ_[2], (z : ℚ_[2]) = x := ⟨⟨x, hn⟩, rfl⟩
  have hz : (-3 : ℤ_[2]) = z * z := PadicInt.ext (by
    rw [PadicInt.coe_mul, PadicInt.coe_neg, show ((3 : ℤ_[2]) : ℚ_[2]) = 3 from rfl]; exact hx)
  have h8 := congrArg (PadicInt.toZModPow (p := 2) 3) hz
  rw [map_mul, map_neg, map_ofNat] at h8
  generalize PadicInt.toZModPow (p := 2) 3 z = a at h8
  revert a; decide
open Classical in
/-- `Statement:` over `ℚ_[2]` the number of fixed points separates what the bound does not: a matrix acting as a swap fixes two points, and one acting as the turn or its inverse fixes none. -/
theorem q2_fixed_separates (M : GL (Fin 2) ℚ_[2]) :
    (ActsAsSwap M → (MulAction.fixedBy (OnePoint ℚ_[2]) M).ncard = 2) ∧
      (ActsAsTurn M → MulAction.fixedBy (OnePoint ℚ_[2]) M = ∅) := by
  refine ⟨fun h => (swap_ncard_fixedBy h).1 two_ne_zero, fun h => ?_⟩
  rw [turn_fixedBy h, Set.eq_empty_iff_forall_notMem]
  exact fun y hy => neg_three_not_isSquare_q2 ((mobTurn_fixes_iff two_ne_zero).1 ⟨y, hy⟩)

/-- `Statement:` 7 is prime, as a `Fact`. -/
theorem fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
attribute [local instance] fact7

open Classical in
/-- `Statement:` CONTROL: over `ℚ_[7]` the number of fixed points does not separate them: `-3` is a square there (`hensels_lemma`, from `2`), and the turn fixes two points, as many as a swap fixes (`swap_ncard_fixedBy`). -/
theorem q7_fixed_not_separates : IsSquare (-3 : ℚ_[7]) ∧
    (MulAction.fixedBy (OnePoint ℚ_[7]) (mobTurn : GL (Fin 2) ℚ_[7])).ncard = 2 := by
  have hs : IsSquare (-3 : ℚ_[7]) := by
    let F : Polynomial ℤ := Polynomial.X ^ 2 + 3
    have h7 : ‖(7 : ℤ_[7])‖ = 7⁻¹ := by
      have := PadicInt.norm_p (p := 7); exact_mod_cast this
    have h4 : ‖(4 : ℤ_[7])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
      have : ‖((4 : ℤ) : ℤ_[7])‖ < 1 := by exact_mod_cast h
      rw [PadicInt.norm_int_lt_one_iff_dvd] at this
      norm_num at this
    have ha : Polynomial.aeval (2 : ℤ_[7]) F = 7 := by simp [F, map_ofNat]; norm_num
    have hd : Polynomial.aeval (2 : ℤ_[7]) (Polynomial.derivative F) = 4 := by
      simp [F, map_ofNat]; norm_num
    obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := 2) (by rw [ha, hd, h7, h4]; norm_num)
    refine ⟨(z : ℚ_[7]), ?_⟩
    have h0 : z ^ 2 + 3 = 0 := by simpa [F, map_ofNat] using hz
    have h' : ((z ^ 2 + 3 : ℤ_[7]) : ℚ_[7]) = 0 := by rw [h0]; simp
    rw [PadicInt.coe_add, PadicInt.coe_pow, show ((3 : ℤ_[7]) : ℚ_[7]) = 3 from rfl] at h'
    linear_combination -h'
  exact ⟨hs, mobTurn_ncard_fixedBy two_ne_zero three_ne_zero hs⟩

end Padic

end ZeroParadox.CornerCentralizer

section PurityCheck
open ZeroParadox.CornerCentralizer
#print axioms mob01
#print axioms mob0i
#print axioms mob1i
#print axioms mob01_smul
#print axioms mob0i_smul
#print axioms mob1i_smul
#print axioms smul_eq_of_entries
#print axioms entries_of_smul_eq_self
#print axioms entries_of_smul_eq
#print axioms centralizer_entries
#print axioms halfTurn
#print axioms halfTurn_s01
#print axioms halfTurn_s0i
#print axioms halfTurn_s1i
#print axioms centralizer_iff
#print axioms centralizer_iff_two
#print axioms centralizer_iff_char_three
#print axioms halfTurn_infty
#print axioms halfTurn_trivial_iff
#print axioms halfTurn_halfTurn
#print axioms centralizer_nontrivial_iff
#print axioms perm01
#print axioms perm0i
#print axioms perm1i
#print axioms anharmonic
#print axioms anharmonic_mob
#print axioms anharmonic_corners
#print axioms inside
#print axioms center_anharmonic
#print axioms halfTurn_not_mem
#print axioms halfTurn_eq_hSwap
#print axioms centralizer_rat
#print axioms hSwap_not_mem
#print axioms decSpecial
#print axioms patch
#print axioms patch_commutes
#print axioms patch_not_mob
#print axioms mob01_control
#print axioms mobTurn
#print axioms mobTurn_smul
#print axioms mobTurn_inv_smul
#print axioms mobTurn_coe
#print axioms mobTurn_inv_coe
#print axioms mobTurn_corners
#print axioms mobTurn_iterate_three
#print axioms ActsAsSwap
#print axioms ActsAsTurn
#print axioms permTurn
#print axioms mem_anharmonic_iff
#print axioms anharmonic_sort
#print axioms invariants_of_smul_eq
#print axioms swap_trace_discr
#print axioms turn_trace_discr
#print axioms sort_by_trace
#print axioms halfTurn_trace_discr
#print axioms halfTurn_not_swap
#print axioms swap_isParabolic_iff
#print axioms turn_isParabolic_iff
#print axioms fixedPoints_s01
#print axioms fixedPoints_s0i
#print axioms fixedPoints_s1i
#print axioms swap_ncard_fixedBy
#print axioms mobTurn_fixed_iff
#print axioms turn_fixedBy
#print axioms mobTurn_fixedBy_of_sq
#print axioms mobTurn_fixes_iff
#print axioms mobTurn_ncard_fixedBy
#print axioms mobTurn_fixedBy_char_three
#print axioms mobTurn_fixes_iff_primitiveRoot
#print axioms mobTurn_fixedBy_of_primitiveRoot
#print axioms halfTurn_fixedBy_iff
#print axioms swap_isHyperbolic
#print axioms turn_isElliptic
#print axioms halfTurn_isElliptic
#print axioms trace_sq_div_det
#print axioms norm_trace_sq_div_det_le
#print axioms double_norm_trace_sq_div_det
#print axioms neg_three_not_isSquare_q2
#print axioms q2_fixed_separates
#print axioms fact7
#print axioms q7_fixed_not_separates
end PurityCheck
