import ZeroParadox.Valuation.RiemannSphere
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Two dyadic solenoids in the 3-sphere, exchanged by one flip that reverses the motion

## Engineer's Take

I've believed that zero and infinity were related by an inversion operator, something that flips it. Inside out will convert one into the other. Even though they're not the same object, the action itself changes it.

---
## Formal Overview (AI-assisted)
On the unit sphere of `ℂ²`, `F = R * G` for two involutions: `R` swaps the coordinates, `G` is
`(a, b) ↦ (-a - 2c b² / ‖b‖, b)` divided by the norm. § I two flips; § II cores; § III `one_flip`;
§ IV `pull_is_solenoid` and `push_is_solenoid`; § V the Hopf map, `hopf_flipR`; § VI `F_not_smooth`.
Credits and what is not proved: `ZeroParadox/Multihomed/TwoSolenoids.md`.
-/

set_option maxHeartbeats 400000

open Set Filter Topology

namespace ZeroParadox.TwoSolenoids

/-! ### § I. Two flips -/

section Perm
variable {X : Type*} (R g : Equiv.Perm X)

/-- `Statement:` one flip conjugates the composite of two flips to its inverse. Same statement in a
    division monoid: `TauCeti.conj_mul_eq_inv_of_mul_self_eq_one`. -/
theorem flip_reverses (hR : R * R = 1) (hg : g * g = 1) : R * (R * g) * R = (R * g)⁻¹ := by
  have h1 : R⁻¹ = R := inv_eq_of_mul_eq_one_left hR
  have h2 : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg
  rw [mul_inv_rev, h1, h2, ← mul_assoc, hR, one_mul]

/-- `Statement:` the flip carries `n` steps of the composite to `n` steps of its inverse. -/
theorem flip_pow (hR : R * R = 1) (hg : g * g = 1) (n : ℕ) (x : X) :
    R (((R * g) ^ n) x) = (((R * g)⁻¹) ^ n) (R x) := by
  have h : SemiconjBy R (R * g) (R * g)⁻¹ := by
    have := flip_reverses R g hR hg
    show R * (R * g) = (R * g)⁻¹ * R
    rw [← this, mul_assoc _ R R, hR, mul_one]
  have := congrArg (fun e : Equiv.Perm X => e x) (h.pow_right n).eq
  simpa using this

/-- `Statement:` what is left of `N` after every number of steps of `f`. -/
def core (f : Equiv.Perm X) (N : Set X) : Set X := ⋂ n : ℕ, (f ^ n) '' N

/-- `Statement:` the flip carries the core of `N` for `f` onto the core of `R '' N` for `f⁻¹`. -/
theorem flip_core (hR : R * R = 1) (hg : g * g = 1) (N : Set X) :
    R '' core (R * g) N = core (R * g)⁻¹ (R '' N) := by
  unfold core
  rw [image_iInter R.bijective]
  refine iInter_congr fun n => ?_
  rw [image_image, image_image]
  exact image_congr fun x _ => flip_pow R g hR hg n x

end Perm

/-! ### § II. Attracting and repelling cores -/

section Top
variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- `Statement:` a set `f` maps into itself is kept by every power of `f`. -/
theorem pow_mem {f : Equiv.Perm X} {N : Set X} (h : f '' N ⊆ N) (n : ℕ) :
    ∀ x ∈ N, (f ^ n) x ∈ N := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h (mem_image_of_mem f (ih x hx))

omit [TopologicalSpace X] in
/-- `Statement:` the images of such a set under powers of `f` decrease. -/
theorem image_pow_antitone {f : Equiv.Perm X} {N : Set X} (h : f '' N ⊆ N) :
    Antitone fun n : ℕ => (f ^ n) '' N := by
  refine antitone_nat_of_succ_le fun n => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, h (mem_image_of_mem f hx), by rw [pow_succ, Equiv.Perm.mul_apply]⟩

/-- `Statement:` in a Hausdorff space, let continuous `f` map compact `N` into itself, and let `N` and `M`
    cover the space. Then every point off the core of `M` for `f⁻¹` ends up in every open set around the
    core of `N` for `f`. -/
theorem runs_to_core [T2Space X] {f : Equiv.Perm X} (hf : Continuous f) {N M : Set X}
    (hN : IsCompact N) (hcov : N ∪ M = univ) (h : f '' N ⊆ N) {x : X}
    (hx : x ∉ core f⁻¹ M) {U : Set X} (hU : IsOpen U) (hKU : core f N ⊆ U) :
    ∀ᶠ n : ℕ in atTop, (f ^ n) x ∈ U := by
  have hc : ∀ n : ℕ, Continuous (f ^ n : Equiv.Perm X) := by
    intro n
    induction n with
    | zero => exact continuous_id
    | succ n ih => rw [pow_succ']; exact hf.comp ih
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (f ^ m) x ∈ N := by
    simp only [core, mem_iInter, not_forall] at hx
    obtain ⟨m, hm⟩ := hx
    refine ⟨m, ?_⟩
    rcases (hcov ▸ mem_univ ((f ^ m) x) : (f ^ m) x ∈ N ∪ M) with h1 | h1
    · exact h1
    · exact absurd ⟨_, h1, by rw [inv_pow]; exact (f ^ m).symm_apply_apply x⟩ hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (f ^ k) '' N ⊆ U :=
    exists_subset_nhds_of_isCompact (V := fun k : ℕ => (f ^ k) '' N)
      (image_pow_antitone h).directed_ge (fun k => hN.image (hc k))
      (hU.mem_nhdsSet.2 hKU)
  filter_upwards [eventually_ge_atTop (k + m)] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine hk ⟨(f ^ j) ((f ^ m) x), pow_mem h j _ hm, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add]
  congr 2
  omega

omit [TopologicalSpace X] in
/-- `Statement:` the two cores are disjoint when `f` carries `N` off `M`. -/
theorem cores_disjoint {f : Equiv.Perm X} {N M : Set X} (h : Disjoint (f '' N) M) :
    Disjoint (core f N) (core f⁻¹ M) := by
  refine h.mono ?_ ?_
  · have := iInter_subset (fun n : ℕ => (f ^ n) '' N) 1
    rwa [pow_one] at this
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_iInter.1 hy 0
    simpa using hz

/-- `Statement:` in a Hausdorff space, the core of a nonempty compact set that a continuous `f` maps into
    itself is nonempty. -/
theorem core_nonempty [T2Space X] {f : Equiv.Perm X} (hf : Continuous f) {N : Set X}
    (hN : IsCompact N) (hne : N.Nonempty) (h : f '' N ⊆ N) : (core f N).Nonempty := by
  have hc : ∀ n : ℕ, Continuous (f ^ n : Equiv.Perm X) := by
    intro n
    induction n with
    | zero => exact continuous_id
    | succ n ih => rw [pow_succ']; exact hf.comp ih
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (image_pow_antitone h).directed_ge (fun n => hne.image _) (fun n => hN.image (hc n))
    (fun n => (hN.image (hc n)).isClosed)

end Top

/-! ### § III. The two flips on the sphere -/

section Model

/-- `Statement:` the unit sphere of `ℂ²` with its Euclidean norm, a round 3-sphere. -/
abbrev Sph := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- `Statement:` the first coordinate. -/
def za (p : Sph) : ℂ := p.1 0

/-- `Statement:` the second coordinate. -/
def zb (p : Sph) : ℂ := p.1 1

/-- `Statement:` the squared norms of the coordinates add to 1. -/
theorem sph_sq (p : Sph) : ‖za p‖ ^ 2 + ‖zb p‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq p.1
  rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_two, one_pow] at h
  exact h.symm

/-- `Statement:` the point of the sphere with given coordinates. -/
def mkS (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : Sph :=
  ⟨!₂[a, b], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, one_pow]
    exact h⟩

/-- `Statement:` two points with equal coordinates are equal. -/
theorem sph_ext {p q : Sph} (ha : za p = za q) (hb : zb p = zb q) : p = q :=
  Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 ⟨ha, hb⟩))

/-- `Statement:` the first coordinate is continuous. -/
@[fun_prop] theorem continuous_za : Continuous za := by unfold za; fun_prop

/-- `Statement:` the second coordinate is continuous. -/
@[fun_prop] theorem continuous_zb : Continuous zb := by unfold zb; fun_prop

/-- `Statement:` a map into the sphere is continuous when its coordinates are. -/
theorem continuous_mkS {Y : Type*} [TopologicalSpace Y] {f g : Y → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ y, ‖f y‖ ^ 2 + ‖g y‖ ^ 2 = 1) :
    Continuous fun y => mkS (f y) (g y) (h y) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi (Fin.forall_fin_two.2 ⟨hf, hg⟩))) _

/-- `Statement:` the flip `(a, b) ↦ (b, a)`. -/
def flipR (p : Sph) : Sph := mkS (zb p) (za p) (by rw [add_comm]; exact sph_sq p)

/-- `Statement:` `flipR` is an involution. -/
theorem flipR_flipR (p : Sph) : flipR (flipR p) = p := sph_ext rfl rfl

/-- `Statement:` `flipR` is continuous. -/
theorem continuous_flipR : Continuous flipR := continuous_mkS continuous_zb continuous_za _

/-- `Statement:` `flipR` preserves distance. -/
theorem isometry_flipR : Isometry flipR := by
  refine Isometry.of_dist_eq fun p q => ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, add_comm]
  rfl

/-- `Statement:` `b² / ‖b‖`, the winding map: the angle doubled, the norm kept. -/
noncomputable def dbl (b : ℂ) : ℂ := b ^ 2 / (‖b‖ : ℂ)

/-- `Statement:` `dbl` keeps the norm. -/
theorem norm_dbl (b : ℂ) : ‖dbl b‖ = ‖b‖ := by
  rw [dbl, norm_div, norm_pow, Complex.norm_real, norm_norm, sq, mul_self_div_self]

/-- `Statement:` `dbl` is continuous, at 0 included. -/
@[fun_prop] theorem continuous_dbl : Continuous dbl := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases h : a = 0
  · subst h
    rw [ContinuousAt, show dbl 0 = 0 by simp [dbl], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_dbl]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact_mod_cast norm_ne_zero_iff.2 h

/-- `Statement:` `dbl` commutes with division by a positive real. -/
theorem dbl_div (b : ℂ) {m : ℝ} (hm : 0 < m) : dbl (b / (m : ℂ)) = dbl b / (m : ℂ) := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [dbl, dbl, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
  by_cases h : b = 0
  · simp [h]
  · have : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    push_cast; field_simp

/-- `Statement:` the Euclidean norm of a pair. -/
noncomputable def scl (a b : ℂ) : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)

/-- `Statement:` the square of `scl`. -/
theorem scl_sq (a b : ℂ) : scl a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- `Statement:` `scl` is positive off the origin. -/
theorem scl_pos {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < scl a b := by
  refine Real.sqrt_pos.2 ?_
  rcases h with h | h
  · have := norm_pos_iff.2 h; positivity
  · have := norm_pos_iff.2 h; positivity

variable (c : ℝ)

/-- `Statement:` the sheared first coordinate `-a - 2c b² / ‖b‖`. -/
noncomputable def shear (a b : ℂ) : ℂ := -a - 2 * (c : ℂ) * dbl b

/-- `Statement:` the sheared pair is not the origin. -/
theorem shear_ne (p : Sph) : shear c (za p) (zb p) ≠ 0 ∨ zb p ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have h3 : za p = 0 := by simpa [shear, dbl, h2] using h1
  have := sph_sq p
  simp [h2, h3] at this

/-- `Statement:` the norm of the sheared pair. -/
noncomputable def len (p : Sph) : ℝ := scl (shear c (za p) (zb p)) (zb p)

/-- `Statement:` that norm is positive. -/
theorem len_pos (p : Sph) : 0 < len c p := scl_pos (shear_ne c p)

/-- `Statement:` the flip `(a, b) ↦ (-a - 2c b² / ‖b‖, b)`, divided by the norm. -/
noncomputable def flipG (p : Sph) : Sph :=
  mkS (shear c (za p) (zb p) / (len c p : ℂ)) (zb p / (len c p : ℂ)) (by
    have hm := len_pos c p
    have h2 : len c p ^ 2 = _ := scl_sq (shear c (za p) (zb p)) (zb p)
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
    rw [div_pow, div_pow, ← add_div, ← h2, div_self (by positivity)])

/-- `Statement:` the first coordinate of `flipG`. -/
theorem za_flipG (p : Sph) : za (flipG c p) = shear c (za p) (zb p) / (len c p : ℂ) := rfl

/-- `Statement:` the second coordinate of `flipG`. -/
theorem zb_flipG (p : Sph) : zb (flipG c p) = zb p / (len c p : ℂ) := rfl

/-- `Statement:` `flipG` is an involution. -/
theorem flipG_flipG (p : Sph) : flipG c (flipG c p) = p := by
  have hm := len_pos c p
  have hmc : (len c p : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs : shear c (za (flipG c p)) (zb (flipG c p)) = za p / (len c p : ℂ) := by
    rw [za_flipG, zb_flipG, shear, dbl_div _ hm, shear]; field_simp; ring
  have hk : len c (flipG c p) = 1 / len c p := by
    rw [len, hs, zb_flipG, scl]
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
    rw [div_pow, div_pow, ← add_div, sph_sq, ← one_div_pow, Real.sqrt_sq (by positivity)]
  refine sph_ext ?_ ?_
  · rw [za_flipG, hs, hk]; push_cast; field_simp
  · rw [zb_flipG, hk, zb_flipG]; push_cast; field_simp

/-- `Statement:` `flipG` is continuous. -/
theorem continuous_flipG : Continuous (flipG c) := by
  have hs : Continuous fun p : Sph => shear c (za p) (zb p) := by unfold shear; fun_prop
  have hm : Continuous fun p : Sph => (len c p : ℂ) := by
    unfold len scl; fun_prop
  have h0 : ∀ p : Sph, (len c p : ℂ) ≠ 0 := fun p => by exact_mod_cast (len_pos c p).ne'
  exact continuous_mkS (hs.div hm h0) (continuous_zb.div hm h0) _

/-- `Statement:` `flipR` as a permutation. -/
def R : Equiv.Perm Sph := ⟨flipR, flipR, flipR_flipR, flipR_flipR⟩

/-- `Statement:` `flipG` as a permutation. -/
noncomputable def G : Equiv.Perm Sph := ⟨flipG c, flipG c, flipG_flipG c, flipG_flipG c⟩

/-- `Statement:` `R` squares to the identity. -/
theorem R_sq : R * R = 1 := Equiv.ext flipR_flipR

/-- `Statement:` `G` squares to the identity. -/
theorem G_sq : G c * G c = 1 := Equiv.ext (flipG_flipG c)

/-- `Statement:` the motion: `G`, then `R`. -/
noncomputable def F : Equiv.Perm Sph := R * G c

/-- `Statement:` the first coordinate of `F`. -/
theorem za_F (p : Sph) : za (F c p) = zb p / (len c p : ℂ) := rfl

/-- `Statement:` the second coordinate of `F`. -/
theorem zb_F (p : Sph) : zb (F c p) = shear c (za p) (zb p) / (len c p : ℂ) := rfl

/-- `Statement:` `F` is continuous. -/
theorem continuous_F : Continuous (F c) := continuous_flipR.comp (continuous_flipG c)

/-- `Statement:` the solid ring `‖a‖ ≤ ‖b‖`. -/
def inner : Set Sph := {p | ‖za p‖ ≤ ‖zb p‖}

/-- `Statement:` the solid ring `‖b‖ ≤ ‖a‖`. -/
def outer : Set Sph := {p | ‖zb p‖ ≤ ‖za p‖}

/-- `Statement:` `R` carries one ring onto the other. -/
theorem R_image_inner : R '' inner = outer := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro hq
    exact ⟨flipR q, hq, flipR_flipR q⟩

/-- `Statement:` the two rings cover the sphere. -/
theorem cover : inner ∪ outer = univ :=
  eq_univ_of_forall fun p => le_total ‖za p‖ ‖zb p‖

/-- `Statement:` the inner ring is compact. -/
theorem compact_inner : IsCompact inner :=
  (isClosed_le (by fun_prop) (by fun_prop)).isCompact

/-- `Statement:` the inner ring has a point. -/
theorem inner_nonempty : inner.Nonempty :=
  ⟨mkS 0 1 (by simp), show ‖(0 : ℂ)‖ ≤ ‖(1 : ℂ)‖ by simp⟩

/-- `Statement:` on the inner ring the second coordinate is not 0. -/
theorem b_ne {p : Sph} (hp : p ∈ inner) : zb p ≠ 0 := fun h => by
  have h1 : ‖za p‖ = 0 := le_antisymm (by simpa [inner, h] using hp) (norm_nonneg _)
  have := sph_sq p
  simp [h, h1] at this

/-- `Statement:` for `1 < c`, `F` carries the inner ring off the outer one. -/
theorem F_inner (hc : 1 < c) : Disjoint (F c '' inner) outer := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hq
  have hm := len_pos c p
  have hb : 0 < ‖zb p‖ := norm_pos_iff.2 (b_ne hp)
  change ‖za p‖ ≤ ‖zb p‖ at hp
  change ‖zb (F c p)‖ ≤ ‖za (F c p)‖ at hq
  rw [za_F, zb_F, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le,
    div_le_div_iff_of_pos_right hm] at hq
  have tri : 2 * c * ‖zb p‖ ≤ ‖shear c (za p) (zb p)‖ + ‖za p‖ := by
    have h1 : 2 * (c : ℂ) * dbl (zb p) = -(shear c (za p) (zb p) + za p) := by
      unfold shear; ring
    have h2 : ‖2 * (c : ℂ) * dbl (zb p)‖ = 2 * c * ‖zb p‖ := by
      rw [norm_mul, norm_mul, norm_dbl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      norm_num
    rw [← h2, h1, norm_neg]
    exact norm_add_le _ _
  nlinarith

/-- `Statement:` for `1 < c`, `F` carries the inner ring into itself. -/
theorem F_inner_sub (hc : 1 < c) : F c '' inner ⊆ inner := fun p hp =>
  ((cover ▸ mem_univ p : p ∈ inner ∪ outer)).resolve_right
    (Set.disjoint_left.1 (F_inner c hc) hp)

/-- `Statement:` the pulling set, the core of the inner ring for `F`. -/
noncomputable def pull : Set Sph := core (F c) inner

/-- `Statement:` the pushing set, the core of the outer ring for `F⁻¹`. -/
noncomputable def push : Set Sph := core (F c)⁻¹ outer

/-- `Statement:` for `1 < c`, `R` conjugates `F` to `F⁻¹` and carries the pulling set onto the pushing set; the
    pulling set is nonempty and the two are disjoint; every point off the pushing set ends up in every open set around
    the pulling set. -/
theorem one_flip (hc : 1 < c) :
    R * F c * R = (F c)⁻¹ ∧ R '' pull c = push c ∧ (pull c).Nonempty ∧
    Disjoint (pull c) (push c) ∧
    ∀ x ∉ push c, ∀ U, IsOpen U → pull c ⊆ U → ∀ᶠ n : ℕ in atTop, (F c ^ n) x ∈ U := by
  refine ⟨flip_reverses R (G c) R_sq (G_sq c), ?_, ?_, cores_disjoint (F_inner c hc), ?_⟩
  · rw [pull, push, ← R_image_inner]; exact flip_core R (G c) R_sq (G_sq c) inner
  · exact core_nonempty (continuous_F c) compact_inner inner_nonempty (F_inner_sub c hc)
  · intro x hx U hU hs
    exact runs_to_core (continuous_F c) compact_inner cover (F_inner_sub c hc) hx hU hs

end Model

/-! ### § IV. The cores are dyadic solenoids -/

section Solenoid

variable {c : ℝ}

/-- `Statement:` the disk coordinate `a ‖b‖ / b²` on the inner ring. -/
noncomputable def U (p : Sph) : ℂ := za p / dbl (zb p)

/-- `Statement:` the direction of `b`, with value 1 at `b = 0`. -/
noncomputable def phase (p : Sph) : Circle :=
  if h : zb p = 0 then 1 else ⟨zb p / (‖zb p‖ : ℂ), by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [norm_ne_zero_iff.2 h]⟩

/-- `Statement:` where `b ≠ 0`, the direction of `b` as a complex number. -/
theorem coe_phase {p : Sph} (h : zb p ≠ 0) : (phase p : ℂ) = zb p / (‖zb p‖ : ℂ) := by
  simp [phase, h]

/-- `Statement:` `dbl` vanishes only at 0. -/
theorem dbl_ne {b : ℂ} (h : b ≠ 0) : dbl b ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_dbl]; exact norm_ne_zero_iff.2 h)

/-- `Statement:` on the inner ring the disk coordinate has norm at most 1. -/
theorem U_le {p : Sph} (hp : p ∈ inner) : ‖U p‖ ≤ 1 := by
  rw [U, norm_div, norm_dbl]
  exact (div_le_one (norm_pos_iff.2 (b_ne hp))).2 hp

/-- `Statement:` the argument of `U p + 2c`. -/
noncomputable def eps (c : ℝ) (p : Sph) : ℝ := (U p + 2 * (c : ℂ)).arg

/-- `Statement:` for `2 ≤ c` and `‖u‖ ≤ 1`, `u + 2c` has real part at least 3. -/
theorem re_ge (hc : 2 ≤ c) {u : ℂ} (hu : ‖u‖ ≤ 1) : 3 ≤ (u + 2 * (c : ℂ)).re := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm u).trans hu)).1
  have h2 : (u + 2 * (c : ℂ)).re = u.re + 2 * c := by simp
  rw [h2]; linarith

/-- `Statement:` for `2 ≤ c` and `‖u‖ ≤ 1`, `u + 2c` has norm at least 3. -/
theorem norm_ge (hc : 2 ≤ c) {u : ℂ} (hu : ‖u‖ ≤ 1) : 3 ≤ ‖u + 2 * (c : ℂ)‖ :=
  (re_ge hc hu).trans (Complex.re_le_norm _)

/-- `Statement:` where `b ≠ 0`, the shear in the disk coordinate. -/
theorem shear_eq {p : Sph} (h : zb p ≠ 0) :
    shear c (za p) (zb p) = dbl (zb p) * -(U p + 2 * (c : ℂ)) := by
  have := dbl_ne h
  rw [shear, U]; field_simp; ring

/-- `Statement:` for `2 ≤ c`, on the inner ring: the disk coordinate after one step. -/
theorem U_F (hc : 2 ≤ c) {p : Sph} (hp : p ∈ inner) :
    U (F c p) = ((phase p : ℂ)⁻¹) ^ 3 *
      ((‖U p + 2 * (c : ℂ)‖ : ℂ) / (U p + 2 * (c : ℂ)) ^ 2) := by
  have hw := b_ne hp
  have hx : U p + 2 * (c : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith [norm_ge hc (U_le hp)])
  have hm := len_pos c p
  have hmc : (len c p : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr : (‖zb p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  have hxr : (‖U p + 2 * (c : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  have hn : ‖shear c (za p) (zb p)‖ = ‖zb p‖ * ‖U p + 2 * (c : ℂ)‖ := by
    rw [shear_eq hw, norm_mul, norm_dbl, norm_neg]
  rw [show U (F c p) = za (F c p) / dbl (zb (F c p)) from rfl, za_F, zb_F, dbl_div _ hm, dbl, hn,
    shear_eq hw, coe_phase hw, dbl]
  push_cast
  generalize (‖U p + 2 * (c : ℂ)‖ : ℂ) = y at *
  generalize U p + 2 * (c : ℂ) = x at *
  field_simp

/-- `Statement:` for `2 ≤ c`, on the inner ring: the direction after one step, doubled, and turned by `π + eps`. -/
theorem phase_F (hc : 2 ≤ c) (hF : F c '' inner ⊆ inner) {p : Sph} (hp : p ∈ inner) :
    phase (F c p) = Circle.exp (Real.pi + eps c p) * phase p ^ 2 := by
  have hw := b_ne hp
  have hx : U p + 2 * (c : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith [norm_ge hc (U_le hp)])
  have hm := len_pos c p
  have hmc : (len c p : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr : (‖zb p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  have hxr : (‖U p + 2 * (c : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  have hd : U p + 2 * (c : ℂ) = (‖U p + 2 * (c : ℂ)‖ : ℂ) * Complex.exp (eps c p * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I _).symm
  have hn : ‖shear c (za p) (zb p)‖ = ‖zb p‖ * ‖U p + 2 * (c : ℂ)‖ := by
    rw [shear_eq hw, norm_mul, norm_dbl, norm_neg]
  have hF' := b_ne (hF (mem_image_of_mem _ hp))
  apply Circle.ext
  rw [coe_phase hF', zb_F, norm_div, hn, Complex.norm_real, Real.norm_of_nonneg hm.le, shear_eq hw,
    dbl, Circle.coe_mul, Circle.coe_pow, Circle.coe_exp, coe_phase hw]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  generalize Complex.exp (eps c p * Complex.I) = y at *
  generalize (‖U p + 2 * (c : ℂ)‖ : ℂ) = n at *
  rw [hd]
  field_simp

/-- `Statement:` on the inner ring the disk coordinate and the direction determine the point. -/
theorem inner_ext {p q : Sph} (hp : p ∈ inner) (hq : q ∈ inner) (hU : U p = U q)
    (hf : phase p = phase q) : p = q := by
  have hwp := b_ne hp
  have hwq := b_ne hq
  have key : ∀ {p : Sph}, zb p ≠ 0 → ‖zb p‖ ^ 2 * (‖U p‖ ^ 2 + 1) = 1 := by
    intro p h
    have h0 : ‖zb p‖ ≠ 0 := norm_ne_zero_iff.2 h
    have := sph_sq p
    rw [U, norm_div, norm_dbl]
    field_simp
    linarith
  have h2 : ‖zb p‖ ^ 2 = ‖zb q‖ ^ 2 := by
    have h1 := key hwp
    rw [hU] at h1
    exact mul_right_cancel₀ (by positivity : (‖U q‖ ^ 2 + 1) ≠ 0) (h1.trans (key hwq).symm)
  have hn : ‖zb p‖ = ‖zb q‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hw : zb p = zb q := by
    have := congrArg (fun z : Circle => (z : ℂ)) hf
    simp only [coe_phase hwp, coe_phase hwq, hn] at this
    exact (div_left_inj' (by exact_mod_cast norm_ne_zero_iff.2 hwq)).1 this
  refine sph_ext ?_ hw
  rw [U, U, hw] at hU
  exact (div_left_inj' (dbl_ne hwq)).1 hU

/-! ### The corrected angle -/

/-- `Statement:` the sum of `eps` at the point and at every later step, halved once more at each step. -/
noncomputable def corr (c : ℝ) (p : Sph) : ℝ := ∑' k : ℕ, eps c ((F c ^ k) p) / 2 ^ (k + 1)

/-- `Statement:` the halves of `a` sum to `a`. -/
theorem hasSum_half (a : ℝ) : HasSum (fun k : ℕ => a / 2 ^ (k + 1)) a := by
  have := hasSum_geometric_two' a
  refine this.congr_fun ?_ |> fun h => h
  intro k; rw [pow_succ]; field_simp

/-- `Statement:` each term of `corr` is at most `π / 2 ^ (k + 1)`. -/
theorem term_le (p : Sph) (k : ℕ) :
    ‖eps c ((F c ^ k) p) / 2 ^ (k + 1)‖ ≤ Real.pi / 2 ^ (k + 1) := by
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_two]
  gcongr
  exact Complex.abs_arg_le_pi _

/-- `Statement:` the series of `corr` converges. -/
theorem corr_summable (p : Sph) : Summable fun k : ℕ => eps c ((F c ^ k) p) / 2 ^ (k + 1) :=
  Summable.of_norm_bounded (hasSum_half Real.pi).summable (term_le p)

/-- `Statement:` `corr` is at most `π` in absolute value. -/
theorem corr_le (p : Sph) : |corr c p| ≤ Real.pi :=
  tsum_of_norm_bounded (hasSum_half Real.pi) (term_le p)

/-- `Statement:` twice `corr` is `eps` at the point plus `corr` one step on. -/
theorem two_corr (p : Sph) : 2 * corr c p = eps c p + corr c (F c p) := by
  rw [corr, (corr_summable p).tsum_eq_zero_add, mul_add, corr, ← tsum_mul_left]
  congr 1
  · rw [pow_zero, Equiv.Perm.one_apply]; ring
  · refine tsum_congr fun k => ?_
    rw [pow_succ (F c) k, Equiv.Perm.mul_apply]
    field_simp
    ring

/-- `Statement:` the corrected angle. -/
noncomputable def ang (c : ℝ) (p : Sph) : Circle := Circle.exp (Real.pi + corr c p) * phase p

/-- `Statement:` for `2 ≤ c`, `F` squares the corrected angle on the whole inner ring. -/
theorem ang_F (hc : 2 ≤ c) {p : Sph} (hp : p ∈ inner) : ang c (F c p) = ang c p ^ 2 := by
  rw [ang, ang, phase_F hc (F_inner_sub c (by linarith)) hp, mul_pow, ← mul_assoc,
    ← Circle.exp_add, sq (Circle.exp _), ← Circle.exp_add]
  congr 2
  linarith [two_corr (c := c) p]

/-- `Statement:` powers of `F` are continuous. -/
theorem cont_pow (n : ℕ) : Continuous (F c ^ n : Equiv.Perm Sph) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => rw [pow_succ']; exact (continuous_F c).comp ih

/-- `Statement:` the disk coordinate is continuous on the inner ring. -/
theorem cont_U : ContinuousOn U inner :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hp => dbl_ne (b_ne hp)

/-- `Statement:` the direction is continuous on the inner ring. -/
theorem cont_phase : ContinuousOn phase inner := by
  have hi : Topology.IsInducing (fun z : Circle => (z : ℂ)) := Topology.IsInducing.subtypeVal
  rw [hi.continuousOn_iff]
  refine ContinuousOn.congr (f := fun p : Sph => zb p / (‖zb p‖ : ℂ)) ?_
    fun p hp => coe_phase (b_ne hp)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  exact_mod_cast norm_ne_zero_iff.2 (b_ne hp)

/-- `Statement:` for `2 ≤ c`, `eps` is continuous on the inner ring. -/
theorem cont_eps (hc : 2 ≤ c) : ContinuousOn (eps c) inner := by
  intro p hp
  have h : U p + 2 * (c : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by linarith [re_ge hc (U_le hp)])
  have hu : ContinuousWithinAt (fun p => U p + 2 * (c : ℂ)) inner p :=
    (cont_U p hp).add continuousWithinAt_const
  exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg h) hu

/-- `Statement:` for `2 ≤ c`, `corr` is continuous on the inner ring. -/
theorem cont_corr (hc : 2 ≤ c) : ContinuousOn (corr c) inner := by
  refine continuousOn_tsum (fun k => ?_) (hasSum_half Real.pi).summable fun k p _ => term_le p k
  exact ((cont_eps hc).comp (cont_pow k).continuousOn
    fun p hp => pow_mem (F_inner_sub c (by linarith)) k p hp).div_const _

/-- `Statement:` for `2 ≤ c`, the corrected angle is continuous on the inner ring. -/
theorem cont_ang (hc : 2 ≤ c) : ContinuousOn (ang c) inner :=
  (Circle.exp.continuous.comp_continuousOn (continuousOn_const.add (cont_corr hc))).mul cont_phase

/-! ### Every angle occurs -/

/-- `Statement:` the center circle `a = 0` of the inner ring. -/
noncomputable def slice (t : ℝ) : Sph := mkS 0 (Circle.exp t : ℂ) (by simp)

/-- `Statement:` the center circle lies in the inner ring. -/
theorem slice_mem (t : ℝ) : slice t ∈ inner :=
  show ‖(0 : ℂ)‖ ≤ ‖(Circle.exp t : ℂ)‖ by simp

/-- `Statement:` the center circle is a continuous curve. -/
theorem cont_slice : Continuous slice :=
  continuous_mkS continuous_const (continuous_subtype_val.comp Circle.exp.continuous) _

/-- `Statement:` the direction along the center circle. -/
theorem phase_slice (t : ℝ) : phase (slice t) = Circle.exp t := by
  apply Circle.ext
  rw [coe_phase (b_ne (slice_mem t)), show zb (slice t) = (Circle.exp t : ℂ) from rfl]
  simp

/-- `Statement:` for `2 ≤ c`, every corrected angle occurs on the inner ring. -/
theorem ang_surj (hc : 2 ≤ c) (z : Circle) : ∃ p ∈ inner, ang c p = z := by
  have hcont : Continuous fun t => t + corr c (slice t) :=
    continuous_id.add ((cont_corr hc).comp_continuous cont_slice slice_mem)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  have hi := intermediate_value_Icc
    (show s - 3 * Real.pi ≤ s + 3 * Real.pi by linarith [Real.pi_pos]) hcont.continuousOn
  have hl := abs_le.1 (corr_le (c := c) (slice (s - 3 * Real.pi)))
  have hu := abs_le.1 (corr_le (c := c) (slice (s + 3 * Real.pi)))
  obtain ⟨t, _, ht⟩ := hi (show s - Real.pi ∈ _ from
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  refine ⟨slice t, slice_mem t, ?_⟩
  rw [ang, phase_slice, ← Circle.exp_add, ← hs]
  congr 1
  simp only at ht
  linarith

/-! ### The pulling set is invariant -/

/-- `Statement:` the pulling set lies in the inner ring. -/
theorem pull_sub : pull c ⊆ inner := fun p hp => by
  obtain ⟨z, hz, rfl⟩ := mem_iInter.1 hp 0
  simpa using hz

/-- `Statement:` for `2 ≤ c`, `F` preserves the pulling set. -/
theorem F_mem (hc : 2 ≤ c) {p : Sph} (hp : p ∈ pull c) : F c p ∈ pull c := by
  refine mem_iInter.2 fun n => ?_
  cases n with
  | zero => exact ⟨F c p, F_inner_sub c (by linarith) (mem_image_of_mem _ (pull_sub hp)), rfl⟩
  | succ n =>
    obtain ⟨z, hz, h⟩ := mem_iInter.1 hp n
    exact ⟨z, hz, by rw [pow_succ', Equiv.Perm.mul_apply, h]⟩

/-- `Statement:` `F⁻¹` preserves the pulling set. -/
theorem Finv_mem {p : Sph} (hp : p ∈ pull c) : (F c)⁻¹ p ∈ pull c := by
  refine mem_iInter.2 fun n => ?_
  obtain ⟨z, hz, h⟩ := mem_iInter.1 hp (n + 1)
  refine ⟨z, hz, ?_⟩
  rw [← h, pow_succ', Equiv.Perm.mul_apply]
  exact ((F c).symm_apply_apply _).symm

/-- `Statement:` powers of `F⁻¹` preserve the pulling set. -/
theorem Finv_pow_mem {p : Sph} (hp : p ∈ pull c) (n : ℕ) : ((F c)⁻¹ ^ n) p ∈ pull c := by
  induction n with
  | zero => simpa using hp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact Finv_mem ih

/-- `Statement:` `F` undoes `F⁻¹`. -/
theorem F_Finv (p : Sph) : F c ((F c)⁻¹ p) = p := (F c).apply_symm_apply p

/-- `Statement:` `F⁻¹` undoes `F`. -/
theorem Finv_F (p : Sph) : (F c)⁻¹ (F c p) = p := (F c).symm_apply_apply p

/-! ### Equal codes force equal points -/

/-- `Statement:` two points of the pulling set with the same corrected angle at every past time. -/
def Twin (c : ℝ) (p q : Sph) : Prop :=
  p ∈ pull c ∧ q ∈ pull c ∧ ∀ n : ℕ, ang c (((F c)⁻¹ ^ n) p) = ang c (((F c)⁻¹ ^ n) q)

/-- `Statement:` twins stay twins one step back. -/
theorem Twin.back {p q : Sph} (h : Twin c p q) : Twin c ((F c)⁻¹ p) ((F c)⁻¹ q) :=
  ⟨Finv_mem h.1, Finv_mem h.2.1, fun n => by
    simpa only [pow_succ, Equiv.Perm.mul_apply] using h.2.2 (n + 1)⟩

/-- `Statement:` for `2 ≤ c`, twins stay twins one step on. -/
theorem Twin.fwd (hc : 2 ≤ c) {p q : Sph} (h : Twin c p q) : Twin c (F c p) (F c q) := by
  refine ⟨F_mem hc h.1, F_mem hc h.2.1, fun n => ?_⟩
  cases n with
  | zero =>
    have := h.2.2 0
    simp only [pow_zero, Equiv.Perm.one_apply] at this ⊢
    rw [ang_F hc (pull_sub h.1), ang_F hc (pull_sub h.2.1), this]
  | succ n =>
    simpa only [pow_succ, Equiv.Perm.mul_apply, Finv_F] using h.2.2 n

/-- `Statement:` for `2 ≤ c`, twins stay twins `n` steps on. -/
theorem Twin.fwd_pow (hc : 2 ≤ c) {p q : Sph} (h : Twin c p q) (n : ℕ) :
    Twin c ((F c ^ n) p) ((F c ^ n) q) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact ih.fwd hc

/-- `Statement:` where the real part is at least 3, the argument is Lipschitz with constant 1/3. -/
theorem arg_lip {x y : ℂ} (hx : 3 ≤ x.re) (hy : 3 ≤ y.re) :
    |x.arg - y.arg| ≤ 1 / 3 * ‖x - y‖ := by
  have hconv : Convex ℝ {z : ℂ | 3 ≤ z.re} := convex_halfSpace_re_ge 3
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := Complex.log)
    (f' := fun z => z⁻¹) (C := 1 / 3)
    (fun z (hz : 3 ≤ z.re) =>
      (Complex.hasDerivAt_log (Or.inl (by linarith))).hasDerivWithinAt)
    (fun z (hz : 3 ≤ z.re) => by
      rw [norm_inv, one_div]
      exact inv_anti₀ (by norm_num) (hz.trans (Complex.re_le_norm z))) hy hx
  refine le_trans ?_ h
  have := Complex.abs_im_le_norm (Complex.log x - Complex.log y)
  simpa [Complex.log_im] using this

/-- `Statement:` where the norm is at least 3, `‖x‖ / x²` is Lipschitz with constant 1/3. -/
theorem frac_lip {x y : ℂ} (hx : 3 ≤ ‖x‖) (hy : 3 ≤ ‖y‖) :
    ‖(‖x‖ : ℂ) / x ^ 2 - (‖y‖ : ℂ) / y ^ 2‖ ≤ 1 / 3 * ‖x - y‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : (‖x‖ : ℂ) / x ^ 2 - (‖y‖ : ℂ) / y ^ 2 =
      ((‖x‖ - ‖y‖ : ℝ) : ℂ) / x ^ 2 + (‖y‖ : ℂ) * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2) := by
    push_cast; field_simp; ring
  have h1 : ‖((‖x‖ - ‖y‖ : ℝ) : ℂ) / x ^ 2‖ ≤ ‖x - y‖ / 9 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    · exact abs_norm_sub_norm_le x y
    · nlinarith
  have h2 : ‖(‖y‖ : ℂ) * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2)‖ ≤ ‖x - y‖ * (2 / 9) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, norm_norm,
      norm_sub_rev y x, div_le_iff₀ (by positivity)]
    have h3 : ‖y + x‖ ≤ ‖y‖ + ‖x‖ := norm_add_le _ _
    have h4 : 9 * (‖y‖ + ‖x‖) ≤ 2 * (‖x‖ ^ 2 * ‖y‖) := by
      have a1 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)
      have a2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx)) (sub_nonneg.2 hy)
      nlinarith [sq_nonneg (‖x‖ - 3)]
    have h5 : ‖y‖ * ‖y + x‖ ≤ 2 / 9 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by nlinarith [norm_nonneg y]
    nlinarith [norm_nonneg (x - y)]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- `Statement:` the circle exponential is Lipschitz with constant 1. -/
theorem exp_lip (s t : ℝ) : ‖(Circle.exp s : ℂ) - Circle.exp t‖ ≤ |s - t| := by
  have e : (Circle.exp s : ℂ) - Circle.exp t =
      Circle.exp t * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · simp
  rw [e, norm_mul, Circle.norm_coe, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- `Statement:` for `2 ≤ c`, if the disk coordinates of any two twins are within `d`, their directions are
    within `d / 3`. -/
theorem Twin.phase_le (hc : 2 ≤ c) {d : ℝ}
    (hd : ∀ p q, Twin c p q → ‖U p - U q‖ ≤ d) {p q : Sph} (h : Twin c p q) :
    ‖(phase p : ℂ) - phase q‖ ≤ d / 3 := by
  have hS : |corr c q - corr c p| ≤ d / 3 := by
    rw [corr, corr, ← (corr_summable q).tsum_sub (corr_summable p)]
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (hasSum_half (d / 3)) fun k => ?_
    have ht := h.fwd_pow hc k
    rw [← sub_div, norm_div, norm_pow, Real.norm_two, Real.norm_eq_abs, abs_sub_comm]
    gcongr
    have h1 := arg_lip (re_ge hc (U_le (pull_sub ht.1))) (re_ge hc (U_le (pull_sub ht.2.1)))
    rw [add_sub_add_right_eq_sub] at h1
    have := hd _ _ ht
    exact h1.trans (by linarith)
  have hp : ∀ r : Sph, phase r = Circle.exp (-(Real.pi + corr c r)) * ang c r := fun r => by
    rw [ang, ← mul_assoc, ← Circle.exp_add]; simp
  have h0 : ang c p = ang c q := by simpa using h.2.2 0
  rw [hp p, hp q, h0, Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
  refine (exp_lip _ _).trans (le_trans (le_of_eq ?_) hS)
  congr 1; ring

/-- `Statement:` for `2 ≤ c`, if the disk coordinates of any two twins are within `d`, they are within
    `2d / 3`. -/
theorem Twin.contract (hc : 2 ≤ c) {d : ℝ}
    (hd : ∀ p q, Twin c p q → ‖U p - U q‖ ≤ d) {p q : Sph} (h : Twin c p q) :
    ‖U p - U q‖ ≤ 2 / 3 * d := by
  obtain ⟨p', q', h', rfl, rfl⟩ : ∃ p' q', Twin c p' q' ∧ F c p' = p ∧ F c q' = q :=
    ⟨_, _, h.back, F_Finv p, F_Finv q⟩
  have ip := pull_sub h'.1
  have iq := pull_sub h'.2.1
  have np := norm_ge hc (U_le ip)
  have nq := norm_ge hc (U_le iq)
  rw [U_F hc ip, U_F hc iq]
  have hph := h'.phase_le hc hd
  have h1 := frac_lip np nq
  rw [add_sub_add_right_eq_sub] at h1
  have h2 := hd _ _ h'
  set x := U p' + 2 * (c : ℂ)
  set y := U q' + 2 * (c : ℂ)
  set A := (‖x‖ : ℂ) / x ^ 2
  set B := (‖y‖ : ℂ) / y ^ 2
  have hB : ‖B‖ ≤ 1 / 3 := by
    simp only [B, norm_div, norm_pow, Complex.norm_real, norm_norm]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : ‖((phase p' : ℂ)⁻¹) ^ 3 - ((phase q' : ℂ)⁻¹) ^ 3‖ ≤ d := by
    rw [← Circle.coe_inv, ← Circle.coe_inv]
    set s := (phase p')⁻¹ with hs
    set t := (phase q')⁻¹ with ht
    have hst : ‖(s : ℂ) - t‖ ≤ d / 3 := by
      rw [hs, ht, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, ← map_sub, Complex.norm_conj]
      exact hph
    have e : (s : ℂ) ^ 3 - (t : ℂ) ^ 3 = (s - t) * (s ^ 2 + s * t + t ^ 2) := by ring
    have hq : ‖(s : ℂ) ^ 2 + s * t + t ^ 2‖ ≤ 3 := by
      refine (norm_add₃_le).trans ?_
      simp only [norm_mul, norm_pow, Circle.norm_coe]; norm_num
    rw [e, norm_mul]
    nlinarith [norm_nonneg ((s : ℂ) - t), norm_nonneg ((s : ℂ) ^ 2 + s * t + t ^ 2)]
  have e : ((phase p' : ℂ)⁻¹) ^ 3 * A - ((phase q' : ℂ)⁻¹) ^ 3 * B =
      ((phase p' : ℂ)⁻¹) ^ 3 * (A - B) +
        (((phase p' : ℂ)⁻¹) ^ 3 - ((phase q' : ℂ)⁻¹) ^ 3) * B := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow, one_mul]
  nlinarith [norm_nonneg B, norm_nonneg (((phase p' : ℂ)⁻¹) ^ 3 - ((phase q' : ℂ)⁻¹) ^ 3)]

/-- `Statement:` for `2 ≤ c`, twins are equal. -/
theorem Twin.eq (hc : 2 ≤ c) {p q : Sph} (h : Twin c p q) : p = q := by
  have hn : ∀ n : ℕ, ∀ p q, Twin c p q → ‖U p - U q‖ ≤ (2 / 3) ^ n * 2 := by
    intro n
    induction n with
    | zero =>
      intro p q h
      have h1 := norm_sub_le (U p) (U q)
      have h2 := U_le (pull_sub h.1)
      have h3 := U_le (pull_sub h.2.1)
      linarith
    | succ n ih =>
      intro p q h
      refine (h.contract hc ih).trans (le_of_eq ?_)
      ring
  have hz : ∀ p q, Twin c p q → ‖U p - U q‖ ≤ 0 := fun p q h => by
    have ht : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * 2) atTop (𝓝 (0 * 2)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2
    rw [zero_mul] at ht
    exact ge_of_tendsto' ht fun n => hn n p q h
  have hu : U p = U q := sub_eq_zero.1 (norm_le_zero_iff.1 (hz p q h))
  have hf := h.phase_le hc hz
  rw [zero_div] at hf
  exact inner_ext (pull_sub h.1) (pull_sub h.2.1) hu
    (Circle.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hf)))

/-! ### The dyadic solenoid -/

/-- `Statement:` the dyadic solenoid: sequences on the circle, each term the square of the next. -/
abbrev Dyadic := {x : ℕ → Circle // ∀ n, x (n + 1) ^ 2 = x n}

/-- `Statement:` for `2 ≤ c`, the corrected angle at every past time. -/
noncomputable def code (hc : 2 ≤ c) (p : pull c) : Dyadic :=
  ⟨fun n => ang c (((F c)⁻¹ ^ n) p), fun n => by
    have h := pull_sub (Finv_pow_mem p.2 (n + 1))
    rw [← ang_F hc h, pow_succ', Equiv.Perm.mul_apply, F_Finv]⟩

/-- `Statement:` the pulling set is compact. -/
theorem compact_pull : IsCompact (pull c) := by
  have h : ∀ n : ℕ, IsClosed ((F c ^ n : Equiv.Perm Sph) '' inner) := fun n =>
    (compact_inner.image (cont_pow n)).isClosed
  exact (isClosed_iInter h).isCompact

/-- `Statement:` `F⁻¹` is continuous. -/
theorem cont_Finv : Continuous ((F c)⁻¹ : Equiv.Perm Sph) := by
  rw [show (F c)⁻¹ = R * F c * R from (flip_reverses R (G c) R_sq (G_sq c)).symm]
  exact continuous_flipR.comp ((continuous_F c).comp continuous_flipR)

/-- `Statement:` powers of `F⁻¹` are continuous. -/
theorem cont_Finv_pow (n : ℕ) : Continuous ((F c)⁻¹ ^ n : Equiv.Perm Sph) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => rw [pow_succ']; exact cont_Finv.comp ih

/-- `Statement:` for `2 ≤ c`, `code` is continuous. -/
theorem cont_code (hc : 2 ≤ c) : Continuous (code hc) := by
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  exact (cont_ang hc).comp_continuous ((cont_Finv_pow n).comp continuous_subtype_val)
    fun p => pull_sub (Finv_pow_mem p.2 n)

/-- `Statement:` for `2 ≤ c`, `code` is injective. -/
theorem code_inj (hc : 2 ≤ c) : Function.Injective (code hc) := fun p q h =>
  Subtype.ext (Twin.eq hc ⟨p.2, q.2, fun n => congrFun (congrArg Subtype.val h) n⟩)

/-- `Statement:` for `2 ≤ c`, `code` is surjective. -/
theorem code_surj (hc : 2 ≤ c) : Function.Surjective (code hc) := by
  intro x
  have hF := F_inner_sub c (show 1 < c by linarith)
  let K : ℕ → Set Sph := fun n => inner ∩ ang c ⁻¹' {x.1 n}
  have hK : ∀ n, IsCompact (K n) := fun n =>
    ((cont_ang hc).preimage_isClosed_of_isClosed compact_inner.isClosed isClosed_singleton).isCompact
  let A : ℕ → Set Sph := fun n => (F c ^ n : Equiv.Perm Sph) '' K n
  have hA : ∀ n, IsCompact (A n) := fun n => (hK n).image (cont_pow n)
  have hne : ∀ n, (A n).Nonempty := fun n => by
    obtain ⟨p, hp, h⟩ := ang_surj hc (x.1 n)
    exact ⟨_, mem_image_of_mem _ ⟨hp, h⟩⟩
  have hanti : ∀ n, A (n + 1) ⊆ A n := by
    rintro n _ ⟨p, ⟨hp, h⟩, rfl⟩
    refine ⟨F c p, ⟨hF (mem_image_of_mem _ hp), ?_⟩, by rw [pow_succ, Equiv.Perm.mul_apply]⟩
    show ang c (F c p) = x.1 n
    rw [ang_F hc hp, show ang c p = x.1 (n + 1) from h, x.2 n]
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hanti hne
    (hA 0) fun n => (hA n).isClosed
  rw [mem_iInter] at hy
  refine ⟨⟨y, mem_iInter.2 fun n => ?_⟩, Subtype.ext (funext fun n => ?_)⟩
  · obtain ⟨p, hp, h⟩ := hy n
    exact ⟨p, hp.1, h⟩
  · obtain ⟨p, hp, h⟩ := hy n
    show ang c (((F c)⁻¹ ^ n) y) = x.1 n
    rw [← h, inv_pow, show ((F c ^ n)⁻¹ : Equiv.Perm Sph) ((F c ^ n) p) = p from
      (F c ^ n).symm_apply_apply p]
    exact hp.2

/-- `Statement:` for `2 ≤ c`, the pulling set is homeomorphic to the dyadic solenoid. -/
noncomputable def pullHomeo (hc : 2 ≤ c) : pull c ≃ₜ Dyadic :=
  haveI : CompactSpace (pull c) := isCompact_iff_compactSpace.1 compact_pull
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (code hc) ⟨code_inj hc, code_surj hc⟩) (cont_code hc)

/-- `Statement:` for `2 ≤ c` the pulling set is homeomorphic to the dyadic solenoid, `F` acting there as
    squaring, which is the shift that adds a new first term. -/
theorem pull_is_solenoid (hc : 2 ≤ c) :
    ∃ e : pull c ≃ₜ Dyadic, ∀ (p : pull c) (n : ℕ),
      (e ⟨F c p, F_mem hc p.2⟩).1 n = (e p).1 n ^ 2 ∧
      (e ⟨F c p, F_mem hc p.2⟩).1 (n + 1) = (e p).1 n := by
  refine ⟨pullHomeo hc, fun p n => ?_⟩
  have h2 : ∀ n, (pullHomeo hc ⟨F c p, F_mem hc p.2⟩).1 (n + 1) = (pullHomeo hc p).1 n := by
    intro n
    show ang c (((F c)⁻¹ ^ (n + 1)) (F c p)) = ang c (((F c)⁻¹ ^ n) p)
    rw [pow_succ, Equiv.Perm.mul_apply, Finv_F]
  refine ⟨?_, h2 n⟩
  rw [← h2 n]
  exact ((pullHomeo hc ⟨F c p, F_mem hc p.2⟩).2 n).symm

/-- `Statement:` `F⁻¹` is `F` seen through the flip. -/
theorem R_Finv (p : Sph) : R ((F c)⁻¹ p) = F c (R p) := by
  rw [show (F c)⁻¹ = R * F c * R from (flip_reverses R (G c) R_sq (G_sq c)).symm]
  exact flipR_flipR _

/-- `Statement:` for `2 ≤ c`, the flip carries the pushing set into the pulling set. -/
theorem R_mem (hc : 2 ≤ c) {p : Sph} (hp : p ∈ push c) : R p ∈ pull c := by
  rw [← (one_flip c (by linarith)).2.1] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rwa [show R (R q) = q from flipR_flipR q]

/-- `Statement:` for `2 ≤ c`, `F⁻¹` preserves the pushing set. -/
theorem Finv_mem_push (hc : 2 ≤ c) {p : Sph} (hp : p ∈ push c) : (F c)⁻¹ p ∈ push c := by
  rw [← (one_flip c (by linarith)).2.1]
  exact ⟨R ((F c)⁻¹ p), by rw [R_Finv]; exact F_mem hc (R_mem hc hp), flipR_flipR _⟩

/-- `Statement:` for `2 ≤ c` the pushing set is homeomorphic to the dyadic solenoid, `F⁻¹` acting
    there as squaring, which is the shift that adds a new first term. -/
theorem push_is_solenoid (hc : 2 ≤ c) :
    ∃ e : push c ≃ₜ Dyadic, ∀ (p : push c) (n : ℕ),
      (e ⟨(F c)⁻¹ p, Finv_mem_push hc p.2⟩).1 n = (e p).1 n ^ 2 ∧
      (e ⟨(F c)⁻¹ p, Finv_mem_push hc p.2⟩).1 (n + 1) = (e p).1 n := by
  obtain ⟨e, he⟩ := pull_is_solenoid hc
  have back : ∀ p : pull c, R p ∈ push c := fun p => by
    rw [← (one_flip c (by linarith)).2.1]; exact mem_image_of_mem _ p.2
  let r : push c ≃ₜ pull c :=
    { toFun := fun p => ⟨R p, R_mem hc p.2⟩
      invFun := fun p => ⟨R p, back p⟩
      left_inv := fun p => Subtype.ext (flipR_flipR p)
      right_inv := fun p => Subtype.ext (flipR_flipR p)
      continuous_toFun := (continuous_flipR.comp continuous_subtype_val).subtype_mk fun p => R_mem hc p.2
      continuous_invFun := (continuous_flipR.comp continuous_subtype_val).subtype_mk back }
  refine ⟨r.trans e, fun p n => ?_⟩
  have h : r ⟨(F c)⁻¹ p, Finv_mem_push hc p.2⟩ = ⟨F c (r p), F_mem hc (r p).2⟩ :=
    Subtype.ext (R_Finv (p : Sph))
  simp only [Homeomorph.trans_apply, h]
  exact he (r p) n

end Solenoid

/-! ### § V. The projection to the Riemann sphere -/

section Hopf

open scoped OnePoint

/-- `Statement:` the Hopf map `(a, b) ↦ a / b`, with value `∞` at `b = 0`. -/
noncomputable def hopf (p : Sph) : OnePoint ℂ :=
  if zb p = 0 then ∞ else OnePoint.some (za p / zb p)

/-- `Statement:` on the 3-sphere the two coordinates are not both 0. -/
theorem za_ne_of_zb {p : Sph} (h : zb p = 0) : za p ≠ 0 := fun h' => by
  have := sph_sq p
  simp [h, h'] at this

/-- `Statement:` the swap `R` covers the inversion `onePointInv`, `z ↦ 1/z`. -/
theorem hopf_flipR (p : Sph) : hopf (flipR p) = onePointInv (hopf p) := by
  have e1 : zb (flipR p) = za p := rfl
  have e2 : za (flipR p) = zb p := rfl
  unfold hopf
  rw [e1, e2]
  by_cases hb : zb p = 0
  · simp [hb, za_ne_of_zb hb]
  · by_cases ha : za p = 0
    · simp [ha, hb]
    · simp [onePointInv, ha, hb, inv_div]

/-- `Statement:` the Hopf map is continuous. -/
theorem continuous_hopf : Continuous hopf := by
  have key : ∀ p : Sph, zb p ≠ 0 → ContinuousAt hopf p := by
    intro p hp
    have h1 : ContinuousAt (fun q : Sph => (OnePoint.some (za q / zb q) : OnePoint ℂ)) p :=
      OnePoint.continuous_coe.continuousAt.comp
        (continuous_za.continuousAt.div continuous_zb.continuousAt hp)
    refine h1.congr ?_
    filter_upwards [continuous_zb.continuousAt.eventually_ne hp] with q hq
    simp [hopf, hq]
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : zb p = 0
  · have h2 : hopf = fun q => onePointInv (hopf (flipR q)) := by
      funext q
      rw [← hopf_flipR, flipR_flipR]
    rw [h2]
    exact (continuous_onePointInv.continuousAt).comp
      ((key (flipR p) (za_ne_of_zb hp)).comp continuous_flipR.continuousAt)
  · exact key p hp

/-- `Statement:` the ring `‖a‖ ≤ ‖b‖` is the preimage of the closed unit disk around 0. -/
theorem mem_inner_iff_hopf (p : Sph) :
    p ∈ inner ↔ ∃ z : ℂ, ‖z‖ ≤ 1 ∧ hopf p = OnePoint.some z := by
  constructor
  · intro hp
    have hb := b_ne hp
    refine ⟨za p / zb p, ?_, by simp [hopf, hb]⟩
    rw [norm_div]
    exact div_le_one_of_le₀ hp (norm_nonneg _)
  · rintro ⟨z, hz, h⟩
    by_cases hb : zb p = 0
    · simp [hopf, hb] at h
    · simp only [hopf, hb, ite_false] at h
      have h' := OnePoint.coe_injective h
      rw [← h', norm_div, div_le_one (norm_pos_iff.2 hb)] at hz
      exact hz

/-- `Statement:` the ring `‖b‖ ≤ ‖a‖` is the preimage of the inverted disk, the one around `∞`. -/
theorem mem_outer_iff_hopf (p : Sph) :
    p ∈ outer ↔ ∃ z : ℂ, ‖z‖ ≤ 1 ∧ onePointInv (hopf p) = OnePoint.some z := by
  rw [← hopf_flipR]
  exact mem_inner_iff_hopf (flipR p)

/-- `Statement:` two points have the same image iff one unit complex number carries both coordinates of
    the first to those of the second. -/
theorem hopf_eq_iff (p q : Sph) :
    hopf p = hopf q ↔ ∃ u : Circle, za q = u * za p ∧ zb q = u * zb p := by
  constructor
  · intro h
    by_cases hp : zb p = 0
    · have hq : zb q = 0 := by
        by_contra hq
        simp [hopf, hp, hq] at h
      have np : ‖za p‖ = 1 := by
        have := sph_sq p
        rw [hp, norm_zero] at this
        nlinarith [norm_nonneg (za p)]
      have nq : ‖za q‖ = 1 := by
        have := sph_sq q
        rw [hq, norm_zero] at this
        nlinarith [norm_nonneg (za q)]
      refine ⟨⟨za q / za p, by simp [Submonoid.unitSphere, np, nq]⟩, ?_, by simp [hp, hq]⟩
      exact (div_mul_cancel₀ _ (za_ne_of_zb hp)).symm
    · have hq : zb q ≠ 0 := by
        intro hq
        simp [hopf, hp, hq] at h
      simp only [hopf, hp, hq, ite_false] at h
      have h' := OnePoint.coe_injective h
      have e : za q = zb q / zb p * za p := by
        field_simp at h' ⊢
        linear_combination -h'
      have hn : ‖zb q / zb p‖ = 1 := by
        have s1 := sph_sq p
        have s2 := sph_sq q
        have t : ‖zb q / zb p‖ ^ 2 = 1 := by
          have b2 : ‖zb q‖ = ‖zb q / zb p‖ * ‖zb p‖ := by
            rw [← norm_mul, div_mul_cancel₀ _ hp]
          rw [e, norm_mul, b2] at s2
          nlinarith
        nlinarith [norm_nonneg (zb q / zb p)]
      exact ⟨⟨zb q / zb p, by simpa [Submonoid.unitSphere] using hn⟩, e,
        (div_mul_cancel₀ _ hp).symm⟩
  · rintro ⟨u, h1, h2⟩
    have hu : (u : ℂ) ≠ 0 := u.coe_ne_zero
    by_cases hp : zb p = 0
    · simp [hopf, h2, hp]
    · simp [hopf, h1, h2, hp, mul_div_mul_left _ _ hu]

/-- `Statement:` for `c ≠ 0` no map of the Riemann sphere is covered by `F`. -/
theorem F_not_descend {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ g : OnePoint ℂ → OnePoint ℂ, ∀ p, hopf (F c p) = g (hopf p) := by
  rintro ⟨g, hg⟩
  let p : Sph := mkS 0 1 (by simp)
  let q : Sph := mkS 0 (-1) (by simp)
  have hpq : hopf p = hopf q := (hopf_eq_iff p q).2 ⟨-1, by
    change (0 : ℂ) = _ * 0; simp, by change (-1 : ℂ) = _ * 1; simp⟩
  have h : hopf (F c p) = hopf (F c q) := by rw [hg, hg, hpq]
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have val : ∀ r : Sph, za r = 0 → dbl (zb r) = 1 →
      hopf (F c r) = OnePoint.some (zb r / (-(2 * (c : ℂ)))) := by
    intro r h0 h1
    have hm : (len c r : ℂ) ≠ 0 := by exact_mod_cast (len_pos c r).ne'
    have hs : shear c (za r) (zb r) = -(2 * (c : ℂ)) := by simp [shear, h0, h1]
    have hz : zb (F c r) ≠ 0 := by
      rw [zb_F, hs]
      exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hcc)) hm
    rw [hopf, ite_eq_right hz, za_F, zb_F, hs, div_div_div_cancel_right₀ hm]
  rw [val p rfl (by change dbl 1 = 1; simp [dbl]), val q rfl (by change dbl (-1) = 1; simp [dbl])] at h
  have h' := OnePoint.coe_injective h
  change (1 : ℂ) / _ = (-1) / _ at h'
  field_simp at h'
  norm_num at h'

end Hopf

/-! ### § VI. The motion is not smooth -/

/-- `Statement:` for `c ≠ 0` some smooth curve on the sphere has an image under `F c` with no derivative
    at 0, so `F c` is not a smooth map. -/
theorem F_not_smooth {c : ℝ} (hc : c ≠ 0) :
    ∃ γ : ℝ → Sph, ContDiff ℝ ⊤ (fun t => (za (γ t), zb (γ t))) ∧
      ¬ DifferentiableAt ℝ (fun t => (za (F c (γ t)), zb (F c (γ t)))) 0 := by
  obtain ⟨w, hw, hw2⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 2 = Complex.I := by
    refine ⟨Complex.exp ((Real.pi / 4 : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have hs : ∀ t : ℝ, ‖((Real.sin t : ℝ) : ℂ) * w‖ ^ 2 = Real.sin t ^ 2 := fun t => by
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let γ : ℝ → Sph := fun t => mkS ((Real.cos t : ℝ) : ℂ) (((Real.sin t : ℝ) : ℂ) * w) (by
    rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact Real.cos_sq_add_sin_sq t)
  refine ⟨γ, (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).prodMk
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const), fun h => ?_⟩
  have hd : ∀ t, dbl (zb (γ t)) = ((|Real.sin t| : ℝ) : ℂ) * Complex.I := by
    intro t
    change dbl (((Real.sin t : ℝ) : ℂ) * w) = _
    rw [dbl, mul_pow, hw2, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases h0 : Real.sin t = 0
    · simp [h0]
    · have h' : ((|Real.sin t| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 h0
      rw [div_eq_iff h', show ((Real.sin t : ℝ) : ℂ) ^ 2 = ((|Real.sin t| : ℝ) : ℂ) ^ 2 by
        norm_cast; exact (sq_abs _).symm]
      ring
  let L : ℝ → ℝ := fun t => Real.sqrt (Real.cos t ^ 2 + (4 * c ^ 2 + 1) * Real.sin t ^ 2)
  have hsh : ∀ t, shear c (za (γ t)) (zb (γ t)) =
      ((-Real.cos t : ℝ) : ℂ) + ((-(2 * c * |Real.sin t|) : ℝ) : ℂ) * Complex.I := fun t => by
    rw [shear, hd, show za (γ t) = ((Real.cos t : ℝ) : ℂ) from rfl]; push_cast; ring
  have hL : ∀ t, len c (γ t) = L t := fun t => by
    have hn : ‖shear c (za (γ t)) (zb (γ t))‖ ^ 2 = Real.cos t ^ 2 + 4 * c ^ 2 * Real.sin t ^ 2 := by
      rw [hsh, Complex.sq_norm, Complex.normSq_add_mul_I, neg_sq, neg_sq, mul_pow, sq_abs]; ring
    rw [len, scl, hn, show ‖zb (γ t)‖ ^ 2 = Real.sin t ^ 2 from hs t]
    simp only [L]; congr 1; ring
  have hLd : DifferentiableAt ℝ L 0 := by
    refine DifferentiableAt.sqrt (by fun_prop) ?_
    simp
  have him : ∀ t, (zb (F c (γ t))).im * L t = -(2 * c * |Real.sin t|) := fun t => by
    have hl : L t ≠ 0 := by rw [← hL]; exact (len_pos c _).ne'
    rw [zb_F, hL, Complex.div_ofReal_im, div_mul_cancel₀ _ hl, hsh]; simp
  have h2 : DifferentiableAt ℝ (fun t : ℝ => |Real.sin t|) (Real.arcsin 0) := by
    rw [Real.arcsin_zero]
    refine (((Complex.imCLM.differentiableAt.comp (0 : ℝ) h.snd).mul hLd).const_mul
      (-(2 * c))⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show |Real.sin t| = (-(2 * c))⁻¹ * ((zb (F c (γ t))).im * L t)
    rw [him]; field_simp
  have h4 := h2.comp (0 : ℝ) (Real.hasDerivAt_arcsin (by norm_num) (by norm_num)).differentiableAt
  refine not_differentiableAt_abs_zero (h4.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with t ht
  show |t| = |Real.sin (Real.arcsin t)|
  rw [Real.sin_arcsin ht.1 ht.2]

section PurityCheck

#print axioms Dyadic
#print axioms F
#print axioms G
#print axioms R
#print axioms Sph
#print axioms Twin
#print axioms U
#print axioms ang
#print axioms code
#print axioms core
#print axioms corr
#print axioms dbl
#print axioms eps
#print axioms flipG
#print axioms flipR
#print axioms hopf
#print axioms inner
#print axioms len
#print axioms mkS
#print axioms outer
#print axioms phase
#print axioms pull
#print axioms pullHomeo
#print axioms push
#print axioms scl
#print axioms shear
#print axioms slice
#print axioms za
#print axioms zb
#print axioms flip_reverses
#print axioms flip_pow
#print axioms flip_core
#print axioms pow_mem
#print axioms image_pow_antitone
#print axioms runs_to_core
#print axioms cores_disjoint
#print axioms core_nonempty
#print axioms sph_sq
#print axioms sph_ext
#print axioms continuous_za
#print axioms continuous_zb
#print axioms continuous_mkS
#print axioms flipR_flipR
#print axioms continuous_flipR
#print axioms isometry_flipR
#print axioms norm_dbl
#print axioms continuous_dbl
#print axioms dbl_div
#print axioms scl_sq
#print axioms scl_pos
#print axioms shear_ne
#print axioms len_pos
#print axioms za_flipG
#print axioms zb_flipG
#print axioms flipG_flipG
#print axioms continuous_flipG
#print axioms R_sq
#print axioms G_sq
#print axioms za_F
#print axioms zb_F
#print axioms continuous_F
#print axioms R_image_inner
#print axioms cover
#print axioms compact_inner
#print axioms inner_nonempty
#print axioms b_ne
#print axioms F_inner
#print axioms F_inner_sub
#print axioms one_flip
#print axioms coe_phase
#print axioms dbl_ne
#print axioms U_le
#print axioms re_ge
#print axioms norm_ge
#print axioms shear_eq
#print axioms U_F
#print axioms phase_F
#print axioms inner_ext
#print axioms hasSum_half
#print axioms term_le
#print axioms corr_summable
#print axioms corr_le
#print axioms two_corr
#print axioms ang_F
#print axioms cont_pow
#print axioms cont_U
#print axioms cont_phase
#print axioms cont_eps
#print axioms cont_corr
#print axioms cont_ang
#print axioms slice_mem
#print axioms cont_slice
#print axioms phase_slice
#print axioms ang_surj
#print axioms pull_sub
#print axioms F_mem
#print axioms Finv_mem
#print axioms Finv_pow_mem
#print axioms F_Finv
#print axioms Finv_F
#print axioms Twin.back
#print axioms Twin.fwd
#print axioms Twin.fwd_pow
#print axioms arg_lip
#print axioms frac_lip
#print axioms exp_lip
#print axioms Twin.phase_le
#print axioms Twin.contract
#print axioms Twin.eq
#print axioms compact_pull
#print axioms cont_Finv
#print axioms cont_Finv_pow
#print axioms cont_code
#print axioms code_inj
#print axioms code_surj
#print axioms pull_is_solenoid
#print axioms R_Finv
#print axioms R_mem
#print axioms Finv_mem_push
#print axioms push_is_solenoid
#print axioms za_ne_of_zb
#print axioms hopf_flipR
#print axioms continuous_hopf
#print axioms mem_inner_iff_hopf
#print axioms mem_outer_iff_hopf
#print axioms hopf_eq_iff
#print axioms F_not_descend
#print axioms F_not_smooth

end PurityCheck

end ZeroParadox.TwoSolenoids
