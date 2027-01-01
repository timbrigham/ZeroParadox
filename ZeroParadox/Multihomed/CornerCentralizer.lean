-- the centralizer of the three corner swaps `s01`, `s0i`, `s1i` of `CornerTwin`, in two readings: inside the group of maps of the projective line they generate, only the identity commutes with all three; among all Möbius maps over a field with `3 ≠ 0`, exactly the identity and the half-turn `x ↦ (x - 2) / (2x - 1)` do, and over `ℚ` the half-turn is `hSwap`; the half-turn is the identity iff `2 = 0`, and lies outside the group when `2 ≠ 0`; controls; credits in `CornerCentralizer.md`.
import ZeroParadox.Multihomed.CornerTwin
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.GroupTheory.SpecificGroups.Dihedral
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
(`OnePoint.instGLAction`). Scope, sources, search: `CornerCentralizer.md`.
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
end PurityCheck
