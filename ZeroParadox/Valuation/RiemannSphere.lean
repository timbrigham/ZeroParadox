import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.NumberTheory.Padics.ProperSpace
import ZeroParadox.Die
import ZeroParadox.Algebra.WheelFrac
import ZeroParadox.Valuation.SnapDichotomy
import ZeroParadox.Order.WellFoundedObstruct
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# The p-adic Riemann sphere: inversion swaps the floor 0 and its antipode ∞

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

This file builds the **topological Riemann sphere over ℚ₂** — the one-point compactification
`OnePoint ℚ_[2]` — and the inversion map on it: `∞ ↦ 0`, `0 ↦ ∞`, and `x ↦ x⁻¹` otherwise. The central
result `rInvHomeo` is that this map is a **homeomorphism** of the sphere, and `rInv_swaps` is that it
**swaps the floor `0` with the point at infinity `∞`** (the 0=∞ antipodality, made literal).

Mathlib's field inversion uses `0⁻¹ = 0` and is *discontinuous at 0* (`example`s after `rInv_swaps`,
beside `Sphere` and a wheel); adjoining `∞` and sending `0 ↦ ∞` *repairs* that discontinuity.
The real work is the two continuity proofs at the special points (as `x → 0`, `x⁻¹ → ∞`; symmetrically at
`∞`), which go through `OnePoint`'s neighborhood-of-∞ API (`nhds_infty_eq`, the cocompact filter) and the
fact that `ℚ_[2]` is a `ProperSpace` (closed balls compact, so leaving every compact ⟺ norm → ∞).

**Honest scope.** This is a TOPOLOGICAL homeomorphism — the p-adic Riemann sphere, the framework's
originating intuition (0 and ∞ antipodal under `z ↦ 1/z`). It is a standalone result. It is **NOT** the
cross-construction "inversion = passing to Cᵒᵖ" unification, which is not built (no common type; the
abstract ⊥↔⊤ swap is already Mathlib's `compl_bot`/`compl_top`; the prior-art record in
`ZeroParadox/BottomCannotBe.lean` § INVERSION). Do not read this as that.

## Structure
- § 0 and opening: `onePointInv` (proper normed fields), `rInv`, `rInvHomeo`, `rInv_swaps` — the 0↔∞ swap.
- § V–VI `rScale`, `rInv_conj_rScale`, `rScale_valuation` — pole-fixing scalings, a valuation coordinate.
- § VII–VIII `sNorm`, `rInvRelIso`, `unitDouble_reach_iff` — the norm preorder; unit and doubling moves.
- § IX `upV`, `downV`, `upClosure`, `rInv_conj_upV` — rounding the valuation to a landing; the flip.
-/

namespace ZeroParadox

open OnePoint Filter Topology
-- ℚ_[2] has no `DecidableEq` (it is a completion), so the `0 ↦ ∞` case split in `rInv` needs a classical
-- decidability instance. Provided locally (rather than `open Classical`, which the linter discourages).
-- This is a topological result, not the choice-free core; the purity check notes the footprint.
attribute [local instance] Classical.propDecidable

/-! ### § 0. Inversion on the one-point compactification of any proper normed field

No Mathlib analog located as of 2026-11-04, searched as follows: grep of the pinned Mathlib
`Topology/Compactification/OnePoint/` (its `ProjectiveLine.lean` TODO, to make `equivProjectivization`
a homeomorphism for `K = ℝ`, is not this map); `exact?` on "a continuous self-map of `OnePoint ℝ`
sending `0 ↦ ∞`, `∞ ↦ 0`, `x ↦ x⁻¹` otherwise" (no result); one LeanExplore query (nearest hits
`Homeomorph.onePointCongr`, `OnePoint.continuous_map`, which fix `∞`). Algebraically `onePointInv` is
the swap-matrix case of Mathlib's `OnePoint.instGLAction`. Prior art: TauCeti's `OnePoint.invChart` (c85f4fbf,
2026-10-03), `OnePoint.instContinuousConstSMul` (1e5cb7e8, 2026-10-23); Forster, as cited there, not retrieved.
This section adds an elementary Mathlib-only proof; credits in `ZeroParadox/Valuation/RiemannSphere.md`. -/

section General

variable {K : Type*} [NormedField K]

/-- `Statement:` inversion on `OnePoint K`: `∞ ↦ 0`, `0 ↦ ∞`, and `x ↦ x⁻¹` on the nonzero points. -/
noncomputable def onePointInv : OnePoint K → OnePoint K
  | (∞ : OnePoint K) => OnePoint.some 0
  | OnePoint.some x => if x = 0 then (∞ : OnePoint K) else OnePoint.some x⁻¹

/-- `Statement:` `onePointInv ∞ = 0`. -/
@[simp] theorem onePointInv_infty : onePointInv (∞ : OnePoint K) = OnePoint.some 0 := rfl

/-- `Statement:` `onePointInv 0 = ∞`. -/
@[simp] theorem onePointInv_zero : onePointInv (OnePoint.some (0 : K)) = ∞ := by
  simp only [onePointInv, if_pos]

/-- `Statement:` on a nonzero point `x`, `onePointInv x = x⁻¹`. -/
theorem onePointInv_coe_ne {x : K} (hx : x ≠ 0) :
    onePointInv (OnePoint.some x) = OnePoint.some x⁻¹ := by
  simp only [onePointInv, if_neg hx]

/-- `Statement:` `onePointInv` is its own inverse. -/
theorem onePointInv_involutive : Function.Involutive (onePointInv (K := K)) := by
  intro s
  induction s using OnePoint.rec with
  | infty => simp
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp
    · rw [onePointInv_coe_ne hx, onePointInv_coe_ne (inv_ne_zero hx), inv_inv]

/-- `Statement:` over a proper normed field, `onePointInv` is continuous. At `0` the image leaves
    every compact set (`tendsto_inv₀_nhdsNE_zero`, with `Metric.cobounded_eq_cocompact`, which is where
    `ProperSpace` is consumed); at `∞` it tends to `0` (`tendsto_inv₀_cobounded`). -/
theorem continuous_onePointInv [ProperSpace K] : Continuous (onePointInv (K := K)) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · -- At ∞: as x leaves every compact, x⁻¹ → 0.
    rw [onePointInv_infty, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have hcong : (fun x : K => (OnePoint.some x⁻¹ : OnePoint K)) =ᶠ[Bornology.cobounded K]
        (fun x : K => onePointInv (OnePoint.some x)) := by
      filter_upwards [Bornology.isBounded_def.mp (Bornology.isBounded_singleton (x := (0 : K)))]
        with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      rw [onePointInv_coe_ne hx0]
    exact ((OnePoint.continuous_coe.tendsto _).comp tendsto_inv₀_cobounded).congr' hcong
  · rw [continuous_iff_continuousAt]
    intro a
    by_cases ha : a = 0
    · -- At 0: the image tends to ∞ on the punctured neighborhood and equals ∞ at 0.
      subst ha
      show Tendsto (fun x : K => onePointInv (OnePoint.some x)) (𝓝 0)
        (𝓝 (onePointInv (OnePoint.some (0 : K))))
      rw [onePointInv_zero]
      have hpunct : Tendsto (fun x : K => onePointInv (OnePoint.some x)) (𝓝[≠] 0)
          (𝓝 (∞ : OnePoint K)) := by
        have hcong : (fun x : K => (OnePoint.some x⁻¹ : OnePoint K)) =ᶠ[𝓝[≠] 0]
            (fun x : K => onePointInv (OnePoint.some x)) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [onePointInv_coe_ne hx]
        have hto : Tendsto (Inv.inv : K → K) (𝓝[≠] 0) (Filter.coclosedCompact K) := by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_inv₀_nhdsNE_zero
        exact (OnePoint.tendsto_coe_infty.comp hto).congr' hcong
      have hpure : Tendsto (fun x : K => onePointInv (OnePoint.some x)) (pure (0 : K))
          (𝓝 (∞ : OnePoint K)) := by
        rw [Filter.tendsto_pure_left]
        intro s hs
        simpa using mem_of_mem_nhds hs
      rw [← nhdsNE_sup_pure (0 : K)]
      exact hpunct.sup hpure
    · -- Away from 0: the map agrees with `x ↦ x⁻¹` near `a` (`continuousAt_inv₀`).
      have hcong : (fun x : K => (OnePoint.some x⁻¹ : OnePoint K)) =ᶠ[𝓝 a]
          (fun x : K => onePointInv (OnePoint.some x)) := by
        filter_upwards [compl_singleton_mem_nhds ha] with x hx
        have hx0 : x ≠ 0 := by simpa using hx
        rw [onePointInv_coe_ne hx0]
      exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ ha)).congr hcong

/-- `Statement:` over a proper normed field, `onePointInv` as a homeomorphism of `OnePoint K`. -/
noncomputable def onePointInvHomeo [ProperSpace K] : OnePoint K ≃ₜ OnePoint K where
  toFun := onePointInv
  invFun := onePointInv
  left_inv := onePointInv_involutive
  right_inv := onePointInv_involutive
  continuous_toFun := continuous_onePointInv
  continuous_invFun := continuous_onePointInv

/-- `Statement:` over a proper normed field, `onePointInvHomeo` sends `0` to `∞` and `∞` to `0`. -/
theorem onePointInv_swaps [ProperSpace K] :
    onePointInvHomeo (OnePoint.some (0 : K)) = ∞ ∧
      onePointInvHomeo (∞ : OnePoint K) = OnePoint.some 0 :=
  ⟨onePointInv_zero, onePointInv_infty⟩

end General

/-- The 2-adic Riemann sphere: the one-point compactification of ℚ₂. -/
abbrev Sphere : Type := OnePoint ℚ_[2]

/-- Riemann-sphere inversion: `∞ ↦ 0`, `0 ↦ ∞`, and `x ↦ x⁻¹` on the nonzero affine points. -/
noncomputable def rInv : Sphere → Sphere
  | (∞ : Sphere) => OnePoint.some (0 : ℚ_[2])
  | OnePoint.some x => if x = 0 then (∞ : Sphere) else OnePoint.some (x⁻¹ : ℚ_[2])

@[simp] theorem rInv_infty : rInv ∞ = OnePoint.some (0 : ℚ_[2]) := rfl

@[simp] theorem rInv_zero : rInv (OnePoint.some (0 : ℚ_[2])) = ∞ := by
  simp only [rInv, if_pos]

theorem rInv_coe_ne {x : ℚ_[2]} (hx : x ≠ 0) :
    rInv (OnePoint.some x) = OnePoint.some (x⁻¹ : ℚ_[2]) := by
  simp only [rInv, if_neg hx]

/-- `Statement:` `rInv` is `onePointInv` at `K = ℚ_[2]`. -/
theorem rInv_eq_onePointInv : rInv = (onePointInv : Sphere → Sphere) := by
  funext s
  induction s using OnePoint.rec with
  | infty => rfl
  | coe x => rfl

/-- Inversion is its own inverse: `rInv (rInv s) = s`. -/
theorem rInv_involutive : Function.Involutive rInv := by
  intro s
  induction s using OnePoint.rec with
  | infty => simp [rInv]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [rInv]
    · rw [rInv_coe_ne hx, rInv_coe_ne (inv_ne_zero hx), inv_inv]

/-- Inversion is continuous on the sphere: the ℚ₂ instance of `continuous_onePointInv`
    (`ProperSpace ℚ_[2]`), through `rInv_eq_onePointInv`. -/
theorem continuous_rInv : Continuous rInv := by
  rw [rInv_eq_onePointInv]
  exact continuous_onePointInv

/-- The p-adic Riemann-sphere inversion as a homeomorphism (a continuous involution is its own continuous
    inverse). -/
noncomputable def rInvHomeo : Sphere ≃ₜ Sphere where
  toFun := rInv
  invFun := rInv
  left_inv := rInv_involutive
  right_inv := rInv_involutive
  continuous_toFun := continuous_rInv
  continuous_invFun := continuous_rInv

/-- **The 0=∞ antipodality, literal:** the Riemann-sphere homeomorphism swaps the floor `0` and the point
    at infinity `∞`. -/
theorem rInv_swaps :
    rInvHomeo (OnePoint.some (0 : ℚ_[2])) = ∞ ∧ rInvHomeo ∞ = OnePoint.some (0 : ℚ_[2]) :=
  ⟨rInv_zero, rInv_infty⟩

-- Statement: Mathlib's field inversion on `ℚ_[2]` is not continuous at `0`
-- (`NormedField.continuousAt_inv` at `x = 0`).
example : ¬ ContinuousAt (Inv.inv : ℚ_[2] → ℚ_[2]) 0 :=
  fun h => NormedField.continuousAt_inv.mp h rfl

-- Statement: `(0 : ℚ_[2])⁻¹ = 0` (Mathlib's junk value); `rInv` sends `0` of `ℚ_[2]` to `∞` of `Sphere`
-- (`rInv_zero`); and in the wheel of fractions over `ℚ_[2]` at its nonzero elements
-- (`nonZeroDivisors ℚ_[2]`), the wheel's `1/0`, that is `1·/0`, is `wheelInf`, `2/0` is the same class,
-- and `wheelInf` differs from `Wheel.wzero` (`wheelFrac_fork_open`) and from `wheelBot`
-- (`inf_ne_bot`).
-- Reading: CARRIER — "what is 1/0" has three answers in three carriers: `0` in the field `ℚ_[2]`, `∞`
-- of `Sphere`, and `wheelInf` in `WheelFrac`. `wheelBot` (`0·/0`) answers `0/0`, not `1/0`; the wheel
-- has it and `Sphere` has no such element.
example :
    (0 : ℚ_[2])⁻¹ = 0 ∧ rInv (OnePoint.some (0 : ℚ_[2])) = ∞ ∧
    Wheel.wmul Wheel.wone (Wheel.winv Wheel.wzero) = (wheelInf : WheelFrac (nonZeroDivisors ℚ_[2])) ∧
    mk (nonZeroDivisors ℚ_[2]) (2, 0) = wheelInf ∧
    (wheelInf : WheelFrac (nonZeroDivisors ℚ_[2])) ≠ Wheel.wzero ∧
    (wheelInf : WheelFrac (nonZeroDivisors ℚ_[2])) ≠ wheelBot := by
  refine ⟨inv_zero, rInv_zero, by rw [Wheel.wmul_comm, Wheel.wmul_one]; rfl, ?_,
    ((wheelFrac_fork_open _).1 zero_notMem_nonZeroDivisors).symm,
    (inf_ne_bot _).1 zero_notMem_nonZeroDivisors⟩
  refine Quotient.sound ⟨1, one_mem _, 2, mem_nonZeroDivisors_of_ne_zero (by norm_num), ?_, ?_⟩
  · show (1 : ℚ_[2]) * 2 = 2 * 1; ring
  · show (1 : ℚ_[2]) * 0 = 2 * 0; ring

-- Statement: control, at the trivial submonoid `⊥` of `ℚ_[2]`, `2/0` and `1/0` (`wheelInf`) stay
-- distinct classes.
example : mk (⊥ : Submonoid ℚ_[2]) (2, 0) ≠ wheelInf := by
  intro h
  obtain ⟨s, hs, s', hs', e1, _⟩ := Quotient.exact h
  rw [Submonoid.mem_bot] at hs hs'
  subst hs; subst hs'
  have : (1 : ℚ_[2]) * 2 = 1 * 1 := e1
  norm_num at this

/-- `Statement:` inversion on `OnePoint ℝ` (`∞ ↦ 0`, `0 ↦ ∞`, `x ↦ x⁻¹` otherwise) is continuous: the
    ℝ instance of `continuous_onePointInv`. -/
theorem continuous_onePointInv_real : Continuous (onePointInv : OnePoint ℝ → OnePoint ℝ) :=
  continuous_onePointInv

/-- `Statement:` the homeomorphism `onePointInvHomeo` of `OnePoint ℝ` sends `0` to `∞` and `∞` to `0`:
    the ℝ instance of `onePointInv_swaps`, beside `rInv_swaps` for ℚ₂. -/
theorem onePointInv_swaps_real :
    onePointInvHomeo (OnePoint.some (0 : ℝ)) = ∞ ∧
      onePointInvHomeo (∞ : OnePoint ℝ) = OnePoint.some 0 :=
  onePointInv_swaps

-- Statement: Mathlib's field inversion on `ℝ` is not continuous at `0`, as on `ℚ_[2]` above.
example : ¬ ContinuousAt (Inv.inv : ℝ → ℝ) 0 :=
  fun h => NormedField.continuousAt_inv.mp h rfl

-- Statement: control, inversion on `OnePoint ℚ_[2]` and on `OnePoint ℝ` is continuous
-- (`continuous_rInv`, `continuous_onePointInv_real`; both swap `0` and `∞`: `rInv_swaps`,
-- `onePointInv_swaps_real`), `ℚ_[2]` is totally disconnected (`padic_snaps`) and `ℝ` is not
-- (`real_no_snap`).
-- Reading: CARRIER — the pole exchange holds in both carriers; total disconnectedness separates them.
example :
    (Continuous rInv ∧ Continuous (onePointInv : OnePoint ℝ → OnePoint ℝ)) ∧
    TotallyDisconnectedSpace ℚ_[2] ∧ ¬ TotallyDisconnectedSpace ℝ :=
  ⟨⟨continuous_rInv, continuous_onePointInv_real⟩, padic_snaps 2, real_no_snap⟩

/-- `Statement:` over any normed field `K`, a property `P` of points of `OnePoint K` with
    `P (onePointInv z) ↔ P z` for every `z` holds at `0` iff it holds at `∞`. -/
theorem onePointInv_invariant_poles_iff {K : Type*} [NormedField K] (P : OnePoint K → Prop)
    (hP : ∀ z, P (onePointInv z) ↔ P z) : P (OnePoint.some 0) ↔ P ∞ := by
  have h := hP (OnePoint.some 0)
  rw [onePointInv_zero] at h
  exact h.symm

/-- `Statement:` `0` of `ℚ_[2]` and `∞` are distinct points of `Sphere`, `rInvHomeo` exchanges them, and
    an `rInvHomeo`-invariant property `P` holds at `0` iff at `∞`.
    `Reading:` **INVERSION** — distinct, exchanged, never identified; not a witness for the coincidence
    `⊥ = 0 = ∞` (`ZeroParadox/BottomCannotBe.lean`). In swap-invariant vocabulary they are indiscernible,
    so naming one `0` is a chart's choice: M. Black, "The Identity of Indiscernibles", Mind 61 (1952)
    153–164, p. 156, "every quality and relational characteristic of the one would also be a property
    of the other". -/
theorem rInv_invariant_poles_iff (P : Sphere → Prop) (hP : ∀ z, P (rInvHomeo z) ↔ P z) :
    (OnePoint.some (0 : ℚ_[2]) : Sphere) ≠ ∞ ∧
      rInvHomeo (OnePoint.some (0 : ℚ_[2])) = ∞ ∧ rInvHomeo ∞ = OnePoint.some (0 : ℚ_[2]) ∧
      (P (OnePoint.some (0 : ℚ_[2])) ↔ P ∞) := by
  refine ⟨OnePoint.coe_ne_infty 0, rInv_swaps.1, rInv_swaps.2, ?_⟩
  have h := hP (OnePoint.some 0)
  rw [rInv_swaps.1] at h
  exact h.symm

-- Statement: the ℝ instance of `onePointInv_invariant_poles_iff`.
example (P : OnePoint ℝ → Prop) (hP : ∀ z, P (onePointInv z) ↔ P z) :
    P (OnePoint.some 0) ↔ P ∞ :=
  onePointInv_invariant_poles_iff P hP

-- Statement: control, `z = 0` is not invariant under `rInvHomeo` and separates `0` of `ℚ_[2]` from `∞`.
example :
    (¬ ∀ z : Sphere, (rInvHomeo z = OnePoint.some 0 ↔ z = OnePoint.some 0)) ∧
    ¬ ((OnePoint.some (0 : ℚ_[2]) : Sphere) = OnePoint.some 0 ↔ (∞ : Sphere) = OnePoint.some 0) :=
  ⟨fun h => OnePoint.coe_ne_infty (0 : ℚ_[2]) ((h ∞).mp rInv_swaps.2).symm,
   fun h => OnePoint.coe_ne_infty (0 : ℚ_[2]) (h.mp rfl).symm⟩

/-! ### § V. The maps that FIX the pole-pair, and why that makes it an AXIS

`rInv` **exchanges** `0` and `∞`. The scalings `x ↦ 2 ^ n * x` hold both still and translate along the
pole-pair additively in `n`, which is what makes it an *axis* rather than a bare pair.

⭐ **PRIOR ART — these declarations INSTANTIATE `OnePoint.instGLAction`, they do not extend it.** The
three `example`s closing this section are the identification, elaborated rather than asserted. The
topology has prior art too (TauCeti's `OnePoint.instContinuousConstSMul` covers these scalings); this
file adds an elementary Mathlib-only proof and the ℚ₂ application. Prior art, the loxodromic vocabulary
and the stabiliser fence: `ZeroParadox/Valuation/RiemannSphere.md`, beside this file. -/


/-- Scaling by `2 ^ n` on the sphere: `∞ ↦ ∞` and `x ↦ 2 ^ n * x`. -/
noncomputable def rScale (n : ℤ) : Sphere → Sphere
  | (∞ : Sphere) => (∞ : Sphere)
  | OnePoint.some x => OnePoint.some ((2 : ℚ_[2]) ^ n * x)

@[simp] theorem rScale_infty (n : ℤ) : rScale n ∞ = ∞ := rfl

@[simp] theorem rScale_coe (n : ℤ) (x : ℚ_[2]) :
    rScale n (OnePoint.some x) = OnePoint.some ((2 : ℚ_[2]) ^ n * x) := rfl

/-- `Statement:` every `rScale n` sends `0` to `0` and `∞` to `∞`.
    `Reading:` **INVARIANT** — the pole-pair is fixed POINTWISE, not merely setwise, which is what
    separates an axis from the bare pair that `rInv_swaps` exchanges. -/
theorem rScale_fixes_poles (n : ℤ) :
    rScale n (OnePoint.some (0 : ℚ_[2])) = OnePoint.some (0 : ℚ_[2]) ∧ rScale n ∞ = ∞ :=
  ⟨by simp, rfl⟩

/-- `Statement:` scaling by ANY nonzero `u` fixes `0` and `∞` pointwise, not just by a power of `2`.
    `Reading:` **INVARIANT** — the NO-GO gauge for § V: a whole `ℚ₂ˣ`-indexed family of pole-fixing
    maps, of which `rScale` is one cyclic subgroup. ⚠ An INCLUSION, not an identification — that the
    stabiliser IS the diagonal torus is not proved here. -/
theorem stabiliser_is_bigger (u : ℚ_[2]) (hu : u ≠ 0) :
    (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ u hu)) (OnePoint.some (0 : ℚ_[2]))
        = OnePoint.some (0 : ℚ_[2]) ∧
    (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ u hu)) (∞ : Sphere) = ∞ :=
  ⟨by simp, rfl⟩

/-- **The parameter is additive.** The scalings compose by adding `n`, so `n` is a translation
    coordinate along the `0`–`∞` axis rather than a label attached to it. ⚠ The content is
    `2 ^ (m + n) = 2 ^ m * 2 ^ n` — that `n ↦ 2 ^ n` is a homomorphism `ℤ → ℚ₂ˣ`, so the family is
    the INFINITE CYCLIC `2 ^ ℤ`. It is not a "one-parameter subgroup": that is archimedean-Lie
    vocabulary and `ℚ₂ˣ` is totally disconnected. -/
theorem rScale_add (m n : ℤ) (z : Sphere) : rScale m (rScale n z) = rScale (m + n) z := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => simp [zpow_add₀ h2, mul_assoc]

/-- **The swap reverses the translation:** conjugating a scaling by the pole-exchanging inversion
    negates its parameter. This is the one statement that needs BOTH maps, and it is why they belong
    in one file: `rInv` is not merely another self-map of the sphere, it acts on the translations. -/
theorem rInv_conj_rScale (n : ℤ) (z : Sphere) :
    rInv (rScale n (rInv z)) = rScale (-n) z := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
      by_cases hx : x = 0
      · subst hx; simp
      · have hz : (2 : ℚ_[2]) ^ n * x⁻¹ ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ h2) (inv_ne_zero hx)
        rw [rInv_coe_ne hx, rScale_coe, rInv_coe_ne hz, rScale_coe, mul_inv, inv_inv,
          ← zpow_neg]

/-- `rScale` IS the Mathlib action of `diag(2 ^ n, 1)`. Anonymous: it declares nothing and owes no
    purity entry, and it stops compiling if the identification ever fails. -/
example (n : ℤ) (z : Sphere) :
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℚ_[2]) ^ n, 0; 0, 1]
      (by simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq]
          exact zpow_ne_zero _ (by norm_num))) • z = rScale n z := by
  induction z using OnePoint.rec with
  | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, rScale]
  | coe x =>
      rw [OnePoint.smul_some_eq_ite]
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, rScale]

/-- `rInv` IS the Mathlib action of the Weyl element, `0 ↦ ∞` branch included. -/
example (z : Sphere) :
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ_[2]), 1; 1, 0]
      (by simp [Matrix.det_fin_two_of])) • z = rInv z := by
  induction z using OnePoint.rec with
  | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, rInv]
  | coe x =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases hx : x = 0
      · subst hx; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, rInv]
      · rw [rInv_coe_ne hx]
        simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hx, one_div]

-- Statement: for any nonzero `u`, multiplication by `u` (as in `stabiliser_is_bigger`) IS the Mathlib
-- action of `diag(u, 1)`.
example (u : ℚ_[2]) (hu : u ≠ 0) (z : Sphere) :
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![u, 0; 0, 1]
      (by simpa [Matrix.det_fin_two_of] using hu)) • z =
      (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ u hu)) z := by
  induction z using OnePoint.rec with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe x => rw [OnePoint.smul_some_eq_ite]; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-! ### § VI. The parameter is a COORDINATE, and the scalings are a group action

`rScale_add` makes the parameter additive under composition. This section is why that parameter is a
*coordinate on the carrier* rather than a label on the maps: it moves the 2-adic valuation one for
one. ⚠ `Padic.valuation` is the NEGATIVE logarithm of the norm (`Padic.norm_eq_zpow_neg_valuation`:
`‖x‖ = p ^ (-x.valuation)`), so valuation rises exactly as the norm falls.

Mathlib supplies the arithmetic; the axiom-footprint fence is in
`ZeroParadox/Valuation/RiemannSphere.md`. -/

/-- **The scaling shifts the valuation by exactly `n`** — what makes `n` a coordinate read off the
    carrier rather than a label on the map. The choice-free twin on ℕ is `v2_scale_nat`
    (`ZeroParadox/Valuation/PricedPadicInterface.lean`); the axiom-footprint fence and the unguarded
    `Padic.addValuation` variant are in `ZeroParadox/Valuation/RiemannSphere.md`. -/
theorem rScale_valuation (n : ℤ) {x : ℚ_[2]} (hx : x ≠ 0) :
    ((2 : ℚ_[2]) ^ n * x).valuation = n + x.valuation := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  rw [Padic.valuation_mul (zpow_ne_zero _ h2) hx, Padic.valuation_zpow]
  norm_num

/-- `rScale 0` is the identity. With `rScale_add` this makes the scalings a genuine `ℤ`-indexed
    group action on the sphere rather than a mere family of maps. -/
theorem rScale_zero : rScale 0 = id := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => simp

/-- The scaling as a homeomorphism, mirroring `rInvHomeo`. Continuity is inherited through
    `onePointCongr`; unlike `rInv` no work is needed at `∞`, which it never receives a finite point at. -/
noncomputable def rScaleHomeo (n : ℤ) : Sphere ≃ₜ Sphere :=
  Homeomorph.onePointCongr (Homeomorph.mulLeft₀ ((2 : ℚ_[2]) ^ n) (zpow_ne_zero _ (by norm_num)))

theorem rScaleHomeo_apply (n : ℤ) (z : Sphere) : rScaleHomeo n z = rScale n z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => rfl

theorem continuous_rScale (n : ℤ) : Continuous (rScale n) := by
  have h : ⇑(rScaleHomeo n) = rScale n := funext (rScaleHomeo_apply n)
  exact h ▸ (rScaleHomeo n).continuous

/-! ### § VII. A norm view of the sphere, and `rInv` as the change to the reversed view -/

/-- `Statement:` the extended norm on the sphere: `‖x‖₊` at `x`, and ⊤ of `ℝ≥0∞` at `∞`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Mathlib's extended norm `‖·‖ₑ` is defined on normed
-- types, and `OnePoint ℚ_[2]` carries no norm; the dated search is in `LEAN_CUSTOM_REGISTRY.md`.
noncomputable def sNorm : Sphere → ENNReal
  | (∞ : Sphere) => ⊤
  | OnePoint.some x => (‖x‖₊ : ENNReal)

/-- `Statement:` `sNorm (rInv s) = (sNorm s)⁻¹` at every point of the sphere, `0` and `∞` included. -/
theorem sNorm_rInv (s : Sphere) : sNorm (rInv s) = (sNorm s)⁻¹ := by
  induction s using OnePoint.rec with
  | infty => simp [sNorm, rInv_infty]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [sNorm, rInv_zero]
    · rw [rInv_coe_ne hx]
      simp only [sNorm, nnnorm_inv]
      rw [ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr hx)]

/-- `Statement:` `rInv` reverses the preorder lifted along `sNorm`. -/
theorem rInv_reverses (a b : Sphere) : sNorm (rInv a) ≤ sNorm (rInv b) ↔ sNorm b ≤ sNorm a := by
  rw [sNorm_rInv, sNorm_rInv, ENNReal.inv_le_inv]

/-- `Statement:` `rInvHomeo` as a Mathlib `RelIso` from the preorder lifted along `sNorm` to its
    reverse. -/
noncomputable def rInvRelIso :
    (fun a b : Sphere => sNorm a ≤ sNorm b) ≃r (fun a b : Sphere => sNorm b ≤ sNorm a) where
  toEquiv := rInvHomeo.toEquiv
  map_rel_iff' := by
    intro a b
    show sNorm (rInv b) ≤ sNorm (rInv a) ↔ sNorm a ≤ sNorm b
    exact rInv_reverses b a

/-- `Statement:` in the preorder lifted along `sNorm`, `0` is least and `∞` greatest; `0 ≠ ∞`; and
    `rInv` exchanges them. -/
theorem sphere_exchange :
    @IsBot Sphere (Preorder.lift sNorm).toLE (OnePoint.some 0) ∧
    @IsTop Sphere (Preorder.lift sNorm).toLE ∞ ∧
    (OnePoint.some (0 : ℚ_[2]) : Sphere) ≠ ∞ ∧
    rInv (OnePoint.some 0) = ∞ ∧ rInv ∞ = OnePoint.some 0 :=
  ⟨fun s => by show sNorm (OnePoint.some 0) ≤ sNorm s; simp [sNorm],
   fun s => by show sNorm s ≤ sNorm ∞; simp [sNorm],
   OnePoint.coe_ne_infty 0, rInv_zero, rInv_infty⟩

/-- `Statement:` for every motion on the sphere (`ZeroParadox/Die.lean`), OVER raises in the preorder
    lifted along `sNorm ∘ rInv` iff it lowers in the preorder lifted along `sNorm`. -/
theorem sphere_polarity_swap (M : Motion Sphere) :
    @Motion.StepRaises Sphere M (Preorder.lift (sNorm ∘ rInv)).toLE ↔
      @Motion.StepLowers Sphere M (Preorder.lift sNorm).toLE :=
  Motion.stepRaises_iff_of_dual (Preorder.lift sNorm).toLE (Preorder.lift (sNorm ∘ rInv)).toLE
    (fun x y => rInv_reverses x y) M

/-! ### § VIII. Sideways, and up by valuation: unit multiplication and doubling on ℚ₂

`Reading:` **CARRIER** — on nonzero points the mutually reachable classes of `unitDoubleStep` are the
valuation shells (`unitDouble_mutual_iff`), ordered one way by valuation (`unitDouble_reach_iff`);
every move fixes `0` of `ℚ_[2]`, its own one-point class (`unitDouble_zero_own_class`). Doubling raises
valuation and halves the norm: down toward `0` of `ℚ_[2]` in the `sNorm` preorder (§ VII).

Standard frame, on nonzero points only: the value group `ℚ_[2]ˣ / ℤ_[2]ˣ`. Reaching `y` from `x` is
`[y] ≤ [x]` in Mathlib's `ValuationRing.ValueGroup` (OPPOSITE) and `[y] ≥ [x]` in Stacks 00ID (`y / x`
from `ℤ_[2]`, SAME). At `0` of `ℚ_[2]` the orders part. `example`s after `unitDouble_zero_own_class`. -/

/-- `Statement:` one move multiplies by a unit (norm `1`) or by `2`. -/
def unitDoubleStep (x y : ℚ_[2]) : Prop := (∃ u : ℚ_[2], ‖u‖ = 1 ∧ y = u * x) ∨ y = 2 * x

/-- `Statement:` a point of `ℚ_[2]` of norm `1` has valuation `0`. -/
private theorem valuation_eq_zero_of_norm_eq_one {u : ℚ_[2]} (hu : ‖u‖ = 1) : u.valuation = 0 := by
  have h1 := (Padic.norm_le_one_iff_val_nonneg u).1 hu.le
  have h2 := (Padic.norm_le_one_iff_val_nonneg u⁻¹).1 (by rw [norm_inv, hu, inv_one])
  rw [Padic.valuation_inv] at h2; omega

/-- `Statement:` from a nonzero `x`, every point reachable by `unitDoubleStep` is nonzero and has
    valuation at least `x.valuation`. -/
theorem unitDouble_reach_mono {x y : ℚ_[2]} (hx : x ≠ 0)
    (h : Relation.ReflTransGen unitDoubleStep x y) : y ≠ 0 ∧ x.valuation ≤ y.valuation := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hv2 : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2); exact_mod_cast this
  induction h with
  | refl => exact ⟨hx, le_rfl⟩
  | tail _ hm ih =>
    obtain ⟨hb, hv⟩ := ih
    rcases hm with ⟨u, hu, rfl⟩ | rfl
    · have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      refine ⟨mul_ne_zero hu0 hb, ?_⟩
      rw [Padic.valuation_mul hu0 hb, valuation_eq_zero_of_norm_eq_one hu]; omega
    · refine ⟨mul_ne_zero h2 hb, ?_⟩
      rw [Padic.valuation_mul h2 hb, hv2]; omega

/-- `Statement:` on nonzero points, `y` is reachable from `x` iff `x.valuation ≤ y.valuation`. -/
theorem unitDouble_reach_iff {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    Relation.ReflTransGen unitDoubleStep x y ↔ x.valuation ≤ y.valuation := by
  refine ⟨fun h => (unitDouble_reach_mono hx h).2, fun h => ?_⟩
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hv2 : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2); exact_mod_cast this
  have hdbl : ∀ n : ℕ, Relation.ReflTransGen unitDoubleStep x (2 ^ n * x) := by
    intro n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail (Or.inr (by rw [pow_succ]; ring))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y.valuation = x.valuation + n :=
    ⟨(y.valuation - x.valuation).toNat, by omega⟩
  set u := y / (2 ^ n * x) with hu_def
  have hd : (2 : ℚ_[2]) ^ n * x ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) hx
  have huv : u.valuation = 0 := by
    rw [hu_def, div_eq_mul_inv, Padic.valuation_mul hy (inv_ne_zero hd), Padic.valuation_inv,
      Padic.valuation_mul (pow_ne_zero _ h2) hx, Padic.valuation_pow, hv2, hn]; ring
  have hu0 : u ≠ 0 := div_ne_zero hy hd
  have hun : ‖u‖ = 1 := by rw [Padic.norm_eq_zpow_neg_valuation hu0, huv]; simp
  exact (hdbl n).tail (Or.inl ⟨u, hun, by rw [hu_def, div_mul_cancel₀ _ hd]⟩)

/-- `Statement:` two nonzero points reach each other iff they have the same valuation. -/
theorem unitDouble_mutual_iff {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    (Relation.ReflTransGen unitDoubleStep x y ∧ Relation.ReflTransGen unitDoubleStep y x) ↔
      x.valuation = y.valuation := by
  rw [unitDouble_reach_iff hx hy, unitDouble_reach_iff hy hx]; omega

/-- `Statement:` no nonzero point reaches `0` of `ℚ_[2]`, and `0` reaches only itself. -/
theorem unitDouble_zero_own_class (x : ℚ_[2]) :
    (x ≠ 0 → ¬ Relation.ReflTransGen unitDoubleStep x 0) ∧
      (Relation.ReflTransGen unitDoubleStep 0 x → x = 0) := by
  refine ⟨fun hx h => (unitDouble_reach_mono hx h).1 rfl, fun h => ?_⟩
  induction h with
  | refl => rfl
  | tail _ hm ih =>
    subst ih
    rcases hm with ⟨u, _, rfl⟩ | rfl <;> simp

-- Statement: on nonzero points `x` reaches `y` iff `‖y / x‖ ≤ 1`, i.e. `y ∈ x · ℤ_[2]`.
example {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    Relation.ReflTransGen unitDoubleStep x y ↔ ‖y / x‖ ≤ 1 := by
  rw [unitDouble_reach_iff hx hy, Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
    Padic.valuation_mul hy (inv_ne_zero hx), Padic.valuation_inv]; omega

-- Statement: on nonzero points `x` reaches `y` iff `[y] ≤ [x]` in Mathlib's
-- `ValuationRing.ValueGroup ℤ_[2] ℚ_[2]`: Mathlib's order runs opposite to reachability. Its unit
-- orbits are the cells of `unitDouble_mutual_iff`.
example {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    Relation.ReflTransGen unitDoubleStep x y ↔
      @LE.le (ValuationRing.ValueGroup ℤ_[2] ℚ_[2]) _ (Quotient.mk'' y) (Quotient.mk'' x) := by
  show _ ↔ ∃ c : ℤ_[2], c • x = y
  rw [unitDouble_reach_iff hx hy]
  constructor
  · intro h
    have hn : ‖y / x‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
        Padic.valuation_mul hy (inv_ne_zero hx), Padic.valuation_inv]; omega
    exact ⟨Padic.lift (y / x) hn, by rw [Algebra.smul_def]; simp [div_mul_cancel₀ y hx]⟩
  · rintro ⟨c, rfl⟩
    rw [Algebra.smul_def] at hy ⊢
    have hc : (algebraMap ℤ_[2] ℚ_[2] c) ≠ 0 := left_ne_zero_of_mul hy
    have hc1 : ‖algebraMap ℤ_[2] ℚ_[2] c‖ ≤ 1 := c.2
    rw [Padic.valuation_mul hc hx]
    have := (Padic.norm_le_one_iff_val_nonneg _).1 hc1
    omega

-- Statement: control, at `0` of `ℚ_[2]` the orders part: `1` divides `0` in `ℤ_[2]` and `0 / 1` is a
-- 2-adic integer, yet `1` does not reach `0`: divisibility puts `0` on top, reachability in its own
-- class (`unitDouble_zero_own_class`).
example :
    (1 : ℤ_[2]) ∣ 0 ∧ ‖(0 : ℚ_[2]) / 1‖ ≤ 1 ∧ ¬ Relation.ReflTransGen unitDoubleStep 1 0 :=
  ⟨dvd_zero 1, by simp, (unitDouble_zero_own_class 1).1 one_ne_zero⟩

-- Statement: control, `x = 0`: `‖1 / 0‖ ≤ 1` yet `0 ∤ 1` in `ℤ_[2]`, and `0` does not reach `1`. The
-- first conjunct holds only by Mathlib's junk value `1 / 0 = 0` in `ℚ_[2]` (`div_zero`); `rInv` on
-- `Sphere` sends `0` to `∞` instead (`rInv_zero`).
example :
    ‖(1 : ℚ_[2]) / 0‖ ≤ 1 ∧ ¬ (0 : ℤ_[2]) ∣ 1 ∧ ¬ Relation.ReflTransGen unitDoubleStep 0 1 :=
  ⟨by simp, by rw [zero_dvd_iff]; exact one_ne_zero,
   fun h => one_ne_zero ((unitDouble_zero_own_class 1).2 h)⟩

/-- `Statement:` on nonzero points, `x` reaches `y` iff `y⁻¹` reaches `x⁻¹`.
    `Reading:` **INVERSION** — reachability is the valuation order (`unitDouble_reach_iff`) and field
    inversion negates valuation, so it reverses the order, as any valuation-negating map would. On
    nonzero points field inversion agrees with `rInv` (`rInv_coe_ne`); compare `rInv_conj_rScale`. -/
theorem unitDouble_reach_inv {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    Relation.ReflTransGen unitDoubleStep x y ↔ Relation.ReflTransGen unitDoubleStep y⁻¹ x⁻¹ := by
  rw [unitDouble_reach_iff hx hy, unitDouble_reach_iff (inv_ne_zero hy) (inv_ne_zero hx),
    Padic.valuation_inv, Padic.valuation_inv]
  omega

-- Statement: control, with the unit leg alone, nonzero `x` reaches nonzero `y` iff they have equal
-- valuation; compare `unitDouble_reach_iff`, where the doubling leg adds the climb between shells.
example {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    Relation.ReflTransGen (fun a b : ℚ_[2] => ∃ u : ℚ_[2], ‖u‖ = 1 ∧ b = u * a) x y ↔
      x.valuation = y.valuation := by
  constructor
  · intro h
    suffices ∀ z, Relation.ReflTransGen (fun a b : ℚ_[2] => ∃ u : ℚ_[2], ‖u‖ = 1 ∧ b = u * a) x z →
        z ≠ 0 ∧ z.valuation = x.valuation from (this y h).2.symm
    intro z hz
    induction hz with
    | refl => exact ⟨hx, rfl⟩
    | tail _ hm ih =>
      obtain ⟨hb, hv⟩ := ih
      obtain ⟨u, hu, rfl⟩ := hm
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      refine ⟨mul_ne_zero hu0 hb, ?_⟩
      rw [Padic.valuation_mul hu0 hb, valuation_eq_zero_of_norm_eq_one hu]; omega
  · intro h
    have hd : y / x ≠ 0 := div_ne_zero hy hx
    have hv : (y / x).valuation = 0 := by
      rw [div_eq_mul_inv, Padic.valuation_mul hy (inv_ne_zero hx), Padic.valuation_inv]; omega
    exact Relation.ReflTransGen.single
      ⟨y / x, by rw [Padic.norm_eq_zpow_neg_valuation hd, hv]; simp, (div_mul_cancel₀ y hx).symm⟩

/-! #### The mirror: the unit ball against its image under inversion -/

-- Statement: level 0, for nonzero `x`, `x` and `x⁻¹` both have valuation `≥ 0` iff `x.valuation = 0`.
-- The proof does not consume `x ≠ 0`; at `0` of `ℚ_[2]` it would hold only by `Padic.valuation 0 = 0`.
example {x : ℚ_[2]} (_hx : x ≠ 0) :
    (0 ≤ x.valuation ∧ 0 ≤ (x⁻¹).valuation) ↔ x.valuation = 0 := by
  rw [Padic.valuation_inv]; omega

-- Statement: control, for nonzero `x`, moving the ball to level `k > 0` without moving the inversion
-- empties the overlap. The proof does not consume `x ≠ 0`, for the reason above.
example (k : ℤ) (hk : 0 < k) {x : ℚ_[2]} (_hx : x ≠ 0) :
    ¬ (k ≤ x.valuation ∧ k ≤ (x⁻¹).valuation) := by
  rw [Padic.valuation_inv]; omega

-- Statement: control, at level `k < 0` the same overlap holds both `2 ^ k` and `1`, two valuations.
example (k : ℤ) (hk : k < 0) :
    (k ≤ ((2 : ℚ_[2]) ^ k).valuation ∧ k ≤ (((2 : ℚ_[2]) ^ k)⁻¹).valuation) ∧
    (k ≤ (1 : ℚ_[2]).valuation ∧ k ≤ ((1 : ℚ_[2])⁻¹).valuation) := by
  have h := rScale_valuation k (one_ne_zero : (1 : ℚ_[2]) ≠ 0)
  rw [mul_one] at h
  rw [Padic.valuation_inv, Padic.valuation_inv, h]
  simp; omega

-- Statement: moving the ball AND conjugating the inversion by `2 ^ k`, the overlap on nonzero points
-- is exactly the valuation-`k` shell.
example (k : ℤ) {x : ℚ_[2]} (hx : x ≠ 0) :
    (k ≤ x.valuation ∧ k ≤ ((2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ (-k) * x)⁻¹).valuation) ↔
      x.valuation = k := by
  have h2k : (2 : ℚ_[2]) ^ (-k) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [rScale_valuation k (inv_ne_zero (mul_ne_zero h2k hx)), Padic.valuation_inv,
    rScale_valuation (-k) hx]
  omega

/-! ### § IX. Rounding to landings: UP, DOWN, and the flip

Order: the reverse of § VII's `sNorm` preorder, `0` of `ℚ_[2]` on top and `∞` of `Sphere` at the
bottom (on nonzero points, higher valuation higher); along `sNorm` itself up and down exchange.
`upClosure` is UP as a `ClosureOperator` there. Cell width `2`: the landings, UP's fixed points, are
`0` of `ℚ_[2]`, `∞` of `Sphere` and nonzero points of even valuation (`example` after `downV`).

Standard frame: on valuations UP is ceiling and DOWN floor onto the even integers (`example`s after
`downV`); the integer content of `rInv_conj_upV` is ⌈−a⌉ = −⌊a⌋ (`Int.ceil_neg`, `example` there). -/

/-- `Statement:` UP: `∞ ↦ ∞` and `x ↦ 2 ^ (v mod 2) * x`, with `v` the valuation of `x`. -/
noncomputable def upV : Sphere → Sphere
  | (∞ : Sphere) => ∞
  | OnePoint.some x => OnePoint.some ((2 : ℚ_[2]) ^ (x.valuation % 2) * x)

/-- `Statement:` DOWN: `∞ ↦ ∞` and `x ↦ 2 ^ (-(v mod 2)) * x`, with `v` the valuation of `x`. -/
noncomputable def downV : Sphere → Sphere
  | (∞ : Sphere) => ∞
  | OnePoint.some x => OnePoint.some ((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x)

-- Statement: the fixed points of UP are exactly `∞` of `Sphere`, `0` of `ℚ_[2]`, and the nonzero
-- points of even valuation.
example (z : Sphere) : upV z = z ↔
    z = ∞ ∨ z = OnePoint.some 0 ∨ ∃ x : ℚ_[2], x ≠ 0 ∧ x.valuation % 2 = 0 ∧ z = OnePoint.some x := by
  induction z using OnePoint.rec with
  | infty => simp [upV]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [upV]
    · constructor
      · intro h
        refine Or.inr (Or.inr ⟨x, hx, ?_, rfl⟩)
        have h' : (2 : ℚ_[2]) ^ (x.valuation % 2) * x = x := OnePoint.coe_injective h
        have := congrArg Padic.valuation h'
        rw [rScale_valuation _ hx] at this; omega
      · rintro (h | h | ⟨y, -, hv, h⟩)
        · exact absurd h (OnePoint.coe_ne_infty x)
        · exact absurd (OnePoint.coe_injective h) hx
        · obtain rfl := OnePoint.coe_injective h
          show OnePoint.some ((2 : ℚ_[2]) ^ (x.valuation % 2) * x) = _
          rw [hv, zpow_zero, one_mul]

-- Statement: on nonzero `x`, UP sends the valuation `v` to `2 * ⌈v / 2⌉`, the ceiling onto the even
-- integers.
example {x : ℚ_[2]} (hx : x ≠ 0) :
    ((2 : ℚ_[2]) ^ (x.valuation % 2) * x).valuation = 2 * ⌈(x.valuation : ℚ) / 2⌉ := by
  rw [rScale_valuation _ hx]
  have := Rat.ceil_intCast_div_natCast x.valuation 2
  push_cast at this
  rw [this]; omega

-- Statement: on nonzero `x`, DOWN sends the valuation `v` to `2 * ⌊v / 2⌋`, the floor onto the even
-- integers.
example {x : ℚ_[2]} (hx : x ≠ 0) :
    ((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x).valuation = 2 * ⌊(x.valuation : ℚ) / 2⌋ := by
  rw [rScale_valuation _ hx]
  have := Rat.floor_intCast_div_natCast x.valuation 2
  push_cast at this
  rw [this]; omega

-- Statement: for every integer `v`, `2 * ⌈-v / 2⌉ = -(2 * ⌊v / 2⌋)`: rounding up after negating is
-- rounding down then negating, the valuation form of `rInv_conj_upV`.
example (v : ℤ) : 2 * ⌈-(v : ℚ) / 2⌉ = -(2 * ⌊(v : ℚ) / 2⌋) := by
  rw [neg_div, Int.ceil_neg]; ring

-- Statement: on nonzero `x`, UP lands on an even valuation at or above `v`, and DOWN on one at or below.
example {x : ℚ_[2]} (hx : x ≠ 0) :
    ((2 : ℚ_[2]) ^ (x.valuation % 2) * x).valuation % 2 = 0 ∧
    x.valuation ≤ ((2 : ℚ_[2]) ^ (x.valuation % 2) * x).valuation ∧
    ((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x).valuation % 2 = 0 ∧
    ((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x).valuation ≤ x.valuation := by
  rw [rScale_valuation _ hx, rScale_valuation _ hx]; omega

/-- `Statement:` `rInv (upV (rInv z)) = downV z` at every point of `Sphere`.
    `Reading:` **INVERSION** — conjugating the round-up map by `rInv`, valuation-negating on nonzero
    points and order-reversing on the reverse `sNorm` preorder (§ IX head), gives the round-down map;
    compare `rInv_conj_rScale`. -/
theorem rInv_conj_upV (z : Sphere) : rInv (upV (rInv z)) = downV z := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  induction z using OnePoint.rec with
  | infty => simp [upV, downV]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [upV, downV]
    · have hy : (2 : ℚ_[2]) ^ ((x⁻¹).valuation % 2) * x⁻¹ ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ h2) (inv_ne_zero hx)
      rw [rInv_coe_ne hx]
      show rInv (OnePoint.some ((2 : ℚ_[2]) ^ ((x⁻¹).valuation % 2) * x⁻¹)) =
        OnePoint.some ((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x)
      rw [rInv_coe_ne hy, Padic.valuation_inv, Int.neg_emod_two, mul_inv, inv_inv, ← zpow_neg]

/-- `Statement:` `upV z = downV (rScale 1 z)` at every point of `Sphere`. -/
theorem upV_eq_downV_rScale_one (z : Sphere) : upV z = downV (rScale 1 z) := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [upV, downV]
    · show OnePoint.some ((2 : ℚ_[2]) ^ (x.valuation % 2) * x) =
        OnePoint.some ((2 : ℚ_[2]) ^ (-(((2 : ℚ_[2]) ^ (1 : ℤ) * x).valuation % 2)) *
          ((2 : ℚ_[2]) ^ (1 : ℤ) * x))
      rw [rScale_valuation _ hx, ← mul_assoc, ← zpow_add₀ h2,
        show -(((1 : ℤ) + x.valuation) % 2) + 1 = x.valuation % 2 by omega]

/-- `Statement:` UP fixes every output of DOWN. -/
theorem upV_downV (z : Sphere) : upV (downV z) = downV z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [upV, downV]
    · show OnePoint.some ((2 : ℚ_[2]) ^ (((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x).valuation % 2) *
          ((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x)) =
        OnePoint.some ((2 : ℚ_[2]) ^ (-(x.valuation % 2)) * x)
      rw [rScale_valuation _ hx, show (-(x.valuation % 2) + x.valuation) % 2 = 0 by omega,
        zpow_zero, one_mul]

/-- `Statement:` DOWN fixes every output of UP. -/
theorem downV_upV (z : Sphere) : downV (upV z) = upV z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [upV, downV]
    · show OnePoint.some ((2 : ℚ_[2]) ^ (-(((2 : ℚ_[2]) ^ (x.valuation % 2) * x).valuation % 2)) *
          ((2 : ℚ_[2]) ^ (x.valuation % 2) * x)) =
        OnePoint.some ((2 : ℚ_[2]) ^ (x.valuation % 2) * x)
      rw [rScale_valuation _ hx, show (x.valuation % 2 + x.valuation) % 2 = 0 by omega,
        neg_zero, zpow_zero, one_mul]

/-- `Statement:` on nonzero points, `sNorm x ≤ sNorm y` iff `y.valuation ≤ x.valuation`. -/
theorem sNorm_coe_le_iff {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    sNorm (OnePoint.some x) ≤ sNorm (OnePoint.some y) ↔ y.valuation ≤ x.valuation := by
  show ((‖x‖₊ : NNReal) : ENNReal) ≤ ((‖y‖₊ : NNReal) : ENNReal) ↔ _
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm,
    Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    zpow_le_zpow_iff_right₀ (by norm_num), neg_le_neg_iff]

/-- `Statement:` UP as a Mathlib `ClosureOperator` (monotone, extensive, idempotent) on the reverse
    of § VII's `sNorm` preorder, where `0` of `ℚ_[2]` is top and `∞` of `Sphere` bottom. On
    valuations it is `v ↦ 2 * ⌈v / 2⌉` (the second `example` after `downV`): the closure of the
    ceiling Galois connection (`Int.gc_ceil_coe`), which lands on `ℤ`, rescaled by `2` onto the even
    integers;
    compare the ceiling `ClosureOperator ℝ` in `ZeroParadox/Order/UpAndOver.lean`. That `UpAndOver`
    structure takes `[PartialOrder α]`, and this preorder is not antisymmetric (`1` and `-1` of
    `ℚ_[2]`, the first `example` after this definition), so `upClosure` is not an `UpAndOver` instance as it
    stands.
    `Reading:` **INVERSION** — `rInv` is an order isomorphism to the order dual, and `conjBy` along
    it carries `upClosure` to `downV`, the corpus's kernel form (`keepAboveKernel`, `pruneKernel`):
    the second `example` after this definition. -/
noncomputable def upClosure :
    @ClosureOperator Sphere (Preorder.lift (fun s => OrderDual.toDual (sNorm s))) :=
  letI : Preorder Sphere := Preorder.lift (fun s => OrderDual.toDual (sNorm s))
  { toFun := upV
    monotone' := by
      intro a b hab
      change sNorm b ≤ sNorm a at hab
      change sNorm (upV b) ≤ sNorm (upV a)
      induction a using OnePoint.rec with
      | infty => exact le_top
      | coe x =>
        induction b using OnePoint.rec with
        | infty => exact absurd (top_le_iff.mp hab) (by simp [sNorm])
        | coe y =>
          by_cases hy : y = 0
          · subst hy; simp [upV, sNorm]
          by_cases hx : x = 0
          · subst hx
            exfalso; apply hy
            simpa [sNorm] using hab
          · rw [sNorm_coe_le_iff hy hx] at hab
            show sNorm (OnePoint.some ((2 : ℚ_[2]) ^ (y.valuation % 2) * y)) ≤
              sNorm (OnePoint.some ((2 : ℚ_[2]) ^ (x.valuation % 2) * x))
            rw [sNorm_coe_le_iff (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hy)
              (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hx),
              rScale_valuation _ hx, rScale_valuation _ hy]
            omega
    le_closure' := by
      intro a
      change sNorm (upV a) ≤ sNorm a
      induction a using OnePoint.rec with
      | infty => exact le_rfl
      | coe x =>
        by_cases hx : x = 0
        · subst hx; simp [upV]
        · show sNorm (OnePoint.some ((2 : ℚ_[2]) ^ (x.valuation % 2) * x)) ≤ sNorm (OnePoint.some x)
          rw [sNorm_coe_le_iff (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hx) hx,
            rScale_valuation _ hx]
          omega
    idempotent' := fun a => by
      show upV (upV a) = upV a
      rw [← downV_upV a, upV_downV] }

-- Statement: the reverse `sNorm` preorder is not antisymmetric: `1` and `-1` of `ℚ_[2]` lie below each
-- other and are distinct points of `Sphere`.
example :
    letI : Preorder Sphere := Preorder.lift (fun s => OrderDual.toDual (sNorm s))
    (OnePoint.some (1 : ℚ_[2]) : Sphere) ≤ OnePoint.some (-1) ∧
      (OnePoint.some (-1 : ℚ_[2]) : Sphere) ≤ OnePoint.some 1 ∧
      (OnePoint.some (1 : ℚ_[2]) : Sphere) ≠ OnePoint.some (-1) := by
  letI : Preorder Sphere := Preorder.lift (fun s => OrderDual.toDual (sNorm s))
  refine ⟨?_, ?_, fun h => ?_⟩
  · show sNorm (OnePoint.some (-1)) ≤ sNorm (OnePoint.some 1); simp [sNorm]
  · show sNorm (OnePoint.some 1) ≤ sNorm (OnePoint.some (-1)); simp [sNorm]
  · have h1 : (1 : ℚ_[2]) = -1 := OnePoint.coe_injective h
    have h2 : (2 : ℚ_[2]) = 0 := by linear_combination h1
    exact two_ne_zero h2

-- Statement: on the reverse `sNorm` preorder, `rInv` is an order isomorphism `Sphere ≃o Sphereᵒᵈ`, and
-- `upClosure.conjBy` along it is `downV` at every point of `Sphere`.
example (z : Sphere) :
    letI : Preorder Sphere := Preorder.lift (fun s => OrderDual.toDual (sNorm s))
    ∃ e : Sphere ≃o Sphereᵒᵈ, (∀ s, OrderDual.ofDual (e s) = rInv s) ∧
      OrderDual.ofDual ((upClosure.conjBy e) (OrderDual.toDual z)) = downV z := by
  letI : Preorder Sphere := Preorder.lift (fun s => OrderDual.toDual (sNorm s))
  refine ⟨{ toEquiv := rInvHomeo.toEquiv.trans OrderDual.toDual
            map_rel_iff' := fun {a b} => by
              show sNorm (rInv a) ≤ sNorm (rInv b) ↔ sNorm b ≤ sNorm a
              exact rInv_reverses a b }, fun _ => rfl, ?_⟩
  show rInv (upV (rInv z)) = downV z
  exact rInv_conj_upV z

/-- `Statement:` UP commutes with `rScale 2`, the scaling `x ↦ 2 ^ 2 * x`, a valuation shift of one
    full cell (`rScale_valuation`). -/
theorem upV_rScale_two (z : Sphere) : upV (rScale 2 z) = rScale 2 (upV z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [upV]
    · show OnePoint.some ((2 : ℚ_[2]) ^ (((2 : ℚ_[2]) ^ (2 : ℤ) * x).valuation % 2) *
          ((2 : ℚ_[2]) ^ (2 : ℤ) * x)) =
        OnePoint.some ((2 : ℚ_[2]) ^ (2 : ℤ) * ((2 : ℚ_[2]) ^ (x.valuation % 2) * x))
      rw [rScale_valuation _ hx, show ((2 : ℤ) + x.valuation) % 2 = x.valuation % 2 by omega,
        mul_left_comm]

/-- `Statement:` on every output of UP, one `rScale 1` followed by UP equals `rScale 2`. -/
theorem upV_rScale_one_upV (z : Sphere) : upV (rScale 1 (upV z)) = rScale 2 (upV z) := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [upV]
    · have hy : (2 : ℚ_[2]) ^ (x.valuation % 2) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ h2) hx
      show OnePoint.some ((2 : ℚ_[2]) ^
          (((2 : ℚ_[2]) ^ (1 : ℤ) * ((2 : ℚ_[2]) ^ (x.valuation % 2) * x)).valuation % 2) *
          ((2 : ℚ_[2]) ^ (1 : ℤ) * ((2 : ℚ_[2]) ^ (x.valuation % 2) * x))) =
        OnePoint.some ((2 : ℚ_[2]) ^ (2 : ℤ) * ((2 : ℚ_[2]) ^ (x.valuation % 2) * x))
      rw [rScale_valuation _ hy, rScale_valuation _ hx,
        show ((1 : ℤ) + (x.valuation % 2 + x.valuation)) % 2 = 1 by omega,
        ← mul_assoc, ← zpow_add₀ h2]
      norm_num

-- Statement: control, UP does not commute with `rScale 1`: at `1` of `ℚ_[2]` the two composites
-- differ.
example : upV (rScale 1 (OnePoint.some 1)) ≠ rScale 1 (upV (OnePoint.some 1)) := by
  have hv : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2); exact_mod_cast this
  show OnePoint.some ((2 : ℚ_[2]) ^ (((2 : ℚ_[2]) ^ (1 : ℤ) * 1).valuation % 2) *
      ((2 : ℚ_[2]) ^ (1 : ℤ) * 1)) ≠
    OnePoint.some ((2 : ℚ_[2]) ^ (1 : ℤ) * ((2 : ℚ_[2]) ^ ((1 : ℚ_[2]).valuation % 2) * 1))
  simp only [mul_one, zpow_one, Padic.valuation_one, EuclideanDomain.zero_mod, zpow_zero, hv]
  intro h
  have := OnePoint.coe_injective h
  norm_num at this

-- Statement: control, UP does not commute with `rInv`: at `2` of `ℚ_[2]` the two composites
-- differ.
example : upV (rInv (OnePoint.some 2)) ≠ rInv (upV (OnePoint.some 2)) := by
  have hv : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2); exact_mod_cast this
  have h4 : (2 : ℚ_[2]) ^ ((1 : ℤ) % 2) * 2 ≠ 0 := by norm_num
  rw [rInv_coe_ne (by norm_num)]
  show OnePoint.some ((2 : ℚ_[2]) ^ (((2 : ℚ_[2])⁻¹).valuation % 2) * (2 : ℚ_[2])⁻¹) ≠
    rInv (OnePoint.some ((2 : ℚ_[2]) ^ ((2 : ℚ_[2]).valuation % 2) * 2))
  rw [Padic.valuation_inv, hv, rInv_coe_ne h4]
  intro h
  have := OnePoint.coe_injective h
  norm_num at this

/-- `Statement:` for nonzero `u`, conjugating multiplication by `u` (as in `stabiliser_is_bigger`) by
    `rInv` gives multiplication by `u⁻¹`, at every point of `Sphere`.
    `Reading:` **INVERSION** — the twin of `rInv_conj_rScale` for an arbitrary nonzero factor, units
    of norm `1` included; in § V's Möbius terms (`OnePoint.instGLAction`; § V's `diag(u, 1)` and
    Weyl `example`s), the Weyl element conjugating `diag(u, 1)`. -/
theorem rInv_conj_mulLeft (u : ℚ_[2]) (hu : u ≠ 0) (z : Sphere) :
    rInv ((Homeomorph.onePointCongr (Homeomorph.mulLeft₀ u hu)) (rInv z)) =
      (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu))) z := by
  induction z using OnePoint.rec with
  | infty =>
    rw [rInv_infty]
    show rInv (OnePoint.some (u * 0)) = ∞
    rw [mul_zero, rInv_zero]
  | coe x =>
    by_cases hx : x = 0
    · subst hx
      rw [rInv_zero]
      show rInv ∞ = OnePoint.some (u⁻¹ * 0)
      rw [mul_zero, rInv_infty]
    · rw [rInv_coe_ne hx]
      show rInv (OnePoint.some (u * x⁻¹)) = OnePoint.some (u⁻¹ * x)
      rw [rInv_coe_ne (mul_ne_zero hu (inv_ne_zero hx)), mul_inv, inv_inv]

/-! ### § X. The valuation on the sphere, and `rInv` as its negation

On nonzero points of `ℚ_[2]`, inversion negates the valuation (Mathlib's `Padic.valuation_inv`).
Order-reversing involutions: `ZeroParadox/Order/WellFoundedObstruct.lean`. -/

-- Statement: Mathlib: `(x⁻¹).valuation = -x.valuation` for every `x : ℚ_[2]`.
example (x : ℚ_[2]) : (x⁻¹).valuation = -x.valuation := Padic.valuation_inv x

/-- `Statement:` negation on `ℤ ∪ {±∞}`: `⊥ ↦ ⊤`, `⊤ ↦ ⊥`, `z ↦ -z`. -/
def negE : WithBot (WithTop ℤ) → WithBot (WithTop ℤ)
  | none => Option.some none
  | Option.some none => none
  | Option.some (Option.some z) => Option.some (Option.some (-z))

/-- `Statement:` `negE ⊥ = ⊤`. -/
@[simp] theorem negE_bot : negE ⊥ = ⊤ := rfl
/-- `Statement:` `negE ⊤ = ⊥`. -/
@[simp] theorem negE_top : negE ⊤ = ⊥ := rfl
/-- `Statement:` `negE z = -z` on `ℤ`. -/
@[simp] theorem negE_coe (z : ℤ) :
    negE (((z : WithTop ℤ)) : WithBot (WithTop ℤ)) = (((-z : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) :=
  rfl

/-- `Statement:` `negE` is an involution. -/
theorem negE_involutive : Function.Involutive negE := by
  intro x
  induction x using WithBot.recBotCoe with
  | bot => rfl
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => rfl
    | coe z => rw [negE_coe, negE_coe, neg_neg]

/-- `Statement:` `negE` is antitone. -/
theorem negE_antitone : Antitone negE := by
  intro a b h
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => exact absurd h (by simp)
    | coe b =>
      induction b using WithTop.recTopCoe with
      | top => simp
      | coe b =>
        induction a using WithTop.recTopCoe with
        | top => exact absurd (WithBot.coe_le_coe.1 h) (by simp)
        | coe a =>
          simp only [negE_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] at h ⊢
          omega

/-- `Statement:` `ℤ ∪ {±∞}` is order-isomorphic to its order dual, by `negE`. -/
def negEIso : WithBot (WithTop ℤ) ≃o (WithBot (WithTop ℤ))ᵒᵈ :=
  orderIsoDualOfInvolutive negE negE_antitone negE_involutive

/-- `Statement:` the valuation on the sphere: `∞ ↦ ⊥`, `0 ↦ ⊤`, and `x ↦ x.valuation` on nonzero `x`. -/
noncomputable def sVal : Sphere → WithBot (WithTop ℤ)
  | (∞ : Sphere) => ⊥
  | OnePoint.some x => if x = 0 then ⊤ else (((x.valuation : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ))

/-- `Statement:` `sVal ∞ = ⊥`. -/
@[simp] theorem sVal_infty : sVal ∞ = ⊥ := rfl
/-- `Statement:` `sVal 0 = ⊤`. -/
@[simp] theorem sVal_zero : sVal (OnePoint.some (0 : ℚ_[2])) = ⊤ := by simp [sVal]
/-- `Statement:` `sVal x = x.valuation` for nonzero `x : ℚ_[2]`. -/
theorem sVal_coe_ne {x : ℚ_[2]} (hx : x ≠ 0) :
    sVal (OnePoint.some x) = (((x.valuation : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) := by
  simp [sVal, hx]

/-- `Statement:` `sVal (rInv p) = negE (sVal p)` at every point `p` of the sphere, `0` of `ℚ_[2]`
    and `∞` included. -/
theorem sVal_rInv (p : Sphere) : sVal (rInv p) = negE (sVal p) := by
  induction p using OnePoint.rec with
  | infty => simp [rInv_infty]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; simp [rInv_zero]
    · rw [rInv_coe_ne hx, sVal_coe_ne (inv_ne_zero hx), sVal_coe_ne hx, negE_coe,
        Padic.valuation_inv]

/-- `Statement:` `sVal b ≤ sVal a ↔ sNorm a ≤ sNorm b` at every pair of points of the sphere. -/
theorem sVal_le_iff_sNorm_le (a b : Sphere) : sVal b ≤ sVal a ↔ sNorm a ≤ sNorm b := by
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => simp
    | coe y =>
      simp only [sVal_infty, le_bot_iff, sNorm]
      by_cases hy : y = 0
      · subst hy; simp
      · rw [sVal_coe_ne hy]; simp
  | coe x =>
    induction b using OnePoint.rec with
    | infty => simp [sNorm]
    | coe y =>
      by_cases hx : x = 0
      · subst hx
        simp only [sVal_zero, le_top, true_iff]
        simp [sNorm]
      · by_cases hy : y = 0
        · subst hy
          rw [sVal_zero, sVal_coe_ne hx]
          simp only [top_le_iff, sNorm, nnnorm_zero, ENNReal.coe_zero, nonpos_iff_eq_zero,
            ENNReal.coe_eq_zero, nnnorm_eq_zero, hx, iff_false]
          exact fun h => by simp at h
        · rw [sVal_coe_ne hx, sVal_coe_ne hy, WithBot.coe_le_coe, WithTop.coe_le_coe,
            sNorm_coe_le_iff hx hy]

/-- `Statement:` `rInv` reverses the preorder lifted along `sVal`. -/
theorem rInv_reverses_sVal (a b : Sphere) : sVal (rInv a) ≤ sVal (rInv b) ↔ sVal b ≤ sVal a := by
  rw [sVal_rInv, sVal_rInv]
  exact ⟨fun h => by simpa [negE_involutive _] using negE_antitone h, fun h => negE_antitone h⟩

-- Statement: CONTROL: on `ℚ_[2]` with Mathlib's `ℤ`-valued valuation, `(0⁻¹).valuation =
-- -(0.valuation)` holds, and `0` has the valuation of `1`.
example : ((0 : ℚ_[2])⁻¹).valuation = -(0 : ℚ_[2]).valuation ∧
    (0 : ℚ_[2]).valuation = (1 : ℚ_[2]).valuation := by
  simp

-- Statement: CONTROL: with Mathlib's `WithTop ℤ`-valued `Padic.addValuation`, the same identity holds
-- at `0` of `ℚ_[2]`.
example : Padic.addValuation ((0 : ℚ_[2])⁻¹) = -Padic.addValuation (0 : ℚ_[2]) := by
  simp

/-- `Statement:` for `w : ℚ_[2] → β` into a partial order with `w 0` greatest and some value other
    than `w 0`, no antitone involution `σ` of `β` satisfies `w x⁻¹ = σ (w x)` for every `x`. -/
theorem no_total_mirror_on_field {β : Type*} [PartialOrder β] (w : ℚ_[2] → β)
    (htop : IsTop (w 0)) (hnt : ∃ b, b ≠ w 0) (σ : β → β) (hσ : Antitone σ)
    (hi : Function.Involutive σ) : ¬ ∀ x, w x⁻¹ = σ (w x) := by
  intro h
  have h0 : w 0 = σ (w 0) := by simpa using h 0
  have hbot : IsBot (w 0) := h0 ▸ isBot_of_isTop_involutive hσ hi htop
  obtain ⟨b, hb⟩ := hnt
  exact hb (le_antisymm (htop b) (hbot b))

-- Statement: `sVal` restricted to the points of `ℚ_[2]`, with `σ = negE`, is not mirrored through
-- field inversion.
example : ¬ ∀ x : ℚ_[2], sVal (OnePoint.some x⁻¹) = negE (sVal (OnePoint.some x)) :=
  no_total_mirror_on_field (fun x => sVal (OnePoint.some x)) (by intro b; simp)
    ⟨⊥, by simp⟩ negE negE_antitone negE_involutive

-- Statement: on ℤ_[2] the `q2Val` preorder is the norm preorder reversed, and on the sphere the
-- `sVal` preorder is the `sNorm` preorder reversed.
example : (∀ x y : ℤ_[2], q2Val x ≤ q2Val y ↔ ‖y‖ ≤ ‖x‖) ∧
    (∀ a b : Sphere, sVal b ≤ sVal a ↔ sNorm a ≤ sNorm b) :=
  ⟨q2Val_le_iff_norm_le, sVal_le_iff_sNorm_le⟩

/-! ### § XI. Translation, the parabolic element ("the gap")

`rShift d` is Mathlib's `upperRightHom d = !![1, d; 0, 1]` acting (the `upperRightHom` identification
`example` below); `rLens P` is `rShift (-P)` conjugated by `rInv`. Prior art and the optics vocabulary:
`ZeroParadox/Valuation/RiemannSphere.md`. -/

/-- `Statement:` translation by `d` on the sphere: `∞ ↦ ∞` and `x ↦ x + d`. -/
noncomputable def rShift (d : ℚ_[2]) : Sphere → Sphere
  | (∞ : Sphere) => (∞ : Sphere)
  | OnePoint.some x => OnePoint.some (x + d)

/-- `Statement:` `rShift d ∞ = ∞`. -/
@[simp] theorem rShift_infty (d : ℚ_[2]) : rShift d ∞ = ∞ := rfl

/-- `Statement:` `rShift d x = x + d` at every point `x` of `ℚ_[2]`. -/
@[simp] theorem rShift_coe (d x : ℚ_[2]) :
    rShift d (OnePoint.some x) = OnePoint.some (x + d) := rfl

/-- `Statement:` translations compose by adding: `rShift d (rShift e z) = rShift (e + d) z`. -/
theorem rShift_add (d e : ℚ_[2]) (z : Sphere) : rShift d (rShift e z) = rShift (e + d) z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => simp [add_assoc]

-- Statement: `rShift d` is the Mathlib action of `upperRightHom d = !![1, d; 0, 1]`.
-- Reading: `rShift_add` is `AddChar.map_add_eq_mul` transported along it, as `rScale_add` rests on
-- `zpow_add₀`.
example (d : ℚ_[2]) (z : Sphere) :
    (Matrix.GeneralLinearGroup.upperRightHom d) • z = rShift d z := by
  induction z using OnePoint.rec with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp
  | coe x => rw [OnePoint.smul_some_eq_ite]; simp [add_comm]

/-- `Statement:` for `d ≠ 0`, `∞` is the only fixed point of `rShift d`. -/
theorem rShift_fixed_iff (d : ℚ_[2]) (hd : d ≠ 0) (z : Sphere) : rShift d z = z ↔ z = ∞ := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    constructor
    · intro h
      exact absurd (by simpa using OnePoint.coe_injective h) hd
    · intro h; exact absurd h (OnePoint.coe_ne_infty x)

-- Statement: control, `rShift 0` fixes every point.
example (z : Sphere) : rShift 0 z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => simp

-- Statement: for `d ≠ 0`, `upperRightHom d` is `IsParabolic` and its `parabolicFixedPoint` is `∞`.
example (d : ℚ_[2]) (hd : d ≠ 0) :
    (Matrix.GeneralLinearGroup.upperRightHom d).IsParabolic ∧
    Matrix.GeneralLinearGroup.parabolicFixedPoint (Matrix.GeneralLinearGroup.upperRightHom d) =
      (∞ : OnePoint ℚ_[2]) :=
  ⟨(Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular (by simp)).2
    ⟨by simp, by simpa using hd⟩, by simp [Matrix.GeneralLinearGroup.parabolicFixedPoint]⟩

/-- `Statement:` `rInv ∘ rShift (-P) ∘ rInv`, translation by `-P` conjugated by inversion. -/
noncomputable def rLens (P : ℚ_[2]) (z : Sphere) : Sphere := rInv (rShift (-P) (rInv z))

/-- `Statement:` lens powers add: `rLens P (rLens Q z) = rLens (P + Q) z`. -/
theorem rLens_add (P Q : ℚ_[2]) (z : Sphere) : rLens P (rLens Q z) = rLens (P + Q) z := by
  simp only [rLens, rInv_involutive (rShift (-Q) (rInv z)), rShift_add, neg_add_rev]

-- Statement: with `w` the Weyl element `!![0, 1; 1, 0]`, `rLens P` is the Mathlib action of
-- `w * upperRightHom (-P) * w`, and that matrix is `!![1, 0; -P, 1]`.
example (P : ℚ_[2]) (z : Sphere) :
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ_[2]), 1; 1, 0]
        (by simp [Matrix.det_fin_two_of]) * Matrix.GeneralLinearGroup.upperRightHom (-P) *
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ_[2]), 1; 1, 0]
        (by simp [Matrix.det_fin_two_of])) • z = rLens P z ∧
    ((Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ_[2]), 1; 1, 0]
        (by simp [Matrix.det_fin_two_of]) * Matrix.GeneralLinearGroup.upperRightHom (-P) *
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ_[2]), 1; 1, 0]
        (by simp [Matrix.det_fin_two_of]) : GL (Fin 2) ℚ_[2]) :
      Matrix (Fin 2) (Fin 2) ℚ_[2]) = !![1, 0; -P, 1] := by
  have hW : ∀ y : Sphere, (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ_[2]), 1; 1, 0]
      (by simp [Matrix.det_fin_two_of])) • y = rInv y := by
    intro y
    induction y using OnePoint.rec with
    | infty =>
        rw [OnePoint.smul_infty_eq_ite]
        simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, rInv]
    | coe x =>
        rw [OnePoint.smul_some_eq_ite]
        by_cases hx : x = 0
        · subst hx; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, rInv]
        · rw [rInv_coe_ne hx]
          simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hx, one_div]
  have hU : ∀ y : Sphere, (Matrix.GeneralLinearGroup.upperRightHom (-P)) • y = rShift (-P) y := by
    intro y
    induction y using OnePoint.rec with
    | infty => rw [OnePoint.smul_infty_eq_ite]; simp
    | coe x => rw [OnePoint.smul_some_eq_ite]; simp
  refine ⟨?_, ?_⟩
  · rw [mul_smul, mul_smul, hW, hU, hW]; rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Statement:` for `P ≠ 0`, `0` of `ℚ_[2]` is the only fixed point of `rLens P`. `rShift (-P)` fixes
    `∞` only (`rShift_fixed_iff`); `rInv` exchanges `0` of `ℚ_[2]` and `∞` (`rInv_swaps`), and the two
    are distinct (`OnePoint.coe_ne_infty`). -/
theorem rLens_fixed_iff (P : ℚ_[2]) (hP : P ≠ 0) (z : Sphere) :
    rLens P z = z ↔ z = OnePoint.some 0 := by
  unfold rLens
  constructor
  · intro h
    have h2 : rShift (-P) (rInv z) = rInv z := by
      have := congrArg rInv h; rwa [rInv_involutive] at this
    have h3 := (rShift_fixed_iff (-P) (neg_ne_zero.mpr hP) _).1 h2
    have := congrArg rInv h3; rwa [rInv_involutive, rInv_infty] at this
  · rintro rfl; simp

/-- `Statement:` for `P ≠ 0`, `rLens P ∞ = -P⁻¹`.
    `Reading:` in optics vocabulary, the parallel bundle goes to the focal point. -/
theorem rLens_infty (P : ℚ_[2]) (hP : P ≠ 0) : rLens P ∞ = OnePoint.some (-P⁻¹) := by
  simp only [rLens, rInv_infty, rShift_coe, zero_add]
  rw [rInv_coe_ne (neg_ne_zero.mpr hP), inv_neg]

/-- `Statement:` for `r ≥ 0`, `rShift d` maps the closed ball of radius `r` about `0` of `ℚ_[2]`, as a
    subset of `Sphere`, onto itself iff `‖d‖ ≤ r`. The `ℚ_[2]` form, for any centre and any radius
    `r ≥ 0`: the `example` in `ZeroParadox/Valuation/BallLine.lean` § VI read through Mathlib's
    `vadd_closedBall_zero`; `add_image_ballLine_iff` there is the centre-`0` case at the radii `2 ^ (-n)`. -/
theorem rShift_image_sBall_iff (d : ℚ_[2]) {r : ℝ} (hr : 0 ≤ r) :
    rShift d '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r) =
      OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r ↔ ‖d‖ ≤ r := by
  have hsh : rShift d '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r) =
      OnePoint.some '' Metric.closedBall d r := by
    rw [Set.image_image]
    ext z
    simp only [Set.mem_image, rShift_coe, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x + d, by rwa [dist_eq_norm, add_sub_cancel_right], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y - d, by rwa [dist_eq_norm] at hy, by rw [sub_add_cancel]⟩
  rw [hsh, OnePoint.coe_injective.image_injective.eq_iff]
  constructor
  · intro he
    have hm : d ∈ Metric.closedBall d r := Metric.mem_closedBall_self hr
    rwa [he, Metric.mem_closedBall, dist_zero_right] at hm
  · intro hd
    have hm : d ∈ Metric.closedBall (0 : ℚ_[2]) r := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact (IsUltrametricDist.closedBall_eq_of_mem hm).symm

/-- `Statement:` for `r ≥ 0`, `rLens P` maps the closed ball of radius `r` about `0` of `ℚ_[2]`, as a
    subset of `Sphere`, onto itself iff `‖P‖ * r < 1`. At or above the threshold, `‖P‖ * r ≥ 1` with
    equality included, `P ≠ 0` and the ball holds `P⁻¹`, which `rLens P` sends to `∞`. -/
theorem rLens_image_sBall_iff (P : ℚ_[2]) {r : ℝ} (hr : 0 ≤ r) :
    rLens P '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r) =
      OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r ↔ ‖P‖ * r < 1 := by
  have hid : ∀ z : Sphere, rLens 0 z = z := by
    intro z
    have h0 : ∀ w : Sphere, rShift 0 w = w := by
      intro w
      induction w using OnePoint.rec with
      | infty => rfl
      | coe x => simp
    simp only [rLens, neg_zero, h0, rInv_involutive z]
  have hmaps : ∀ Q : ℚ_[2], ‖Q‖ * r < 1 → ∀ z ∈ OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r,
      rLens Q z ∈ OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r := by
    rintro Q hQ _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨0, Metric.mem_closedBall_self hr, by simp [rLens]⟩
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlt : ‖-Q‖ < ‖x⁻¹‖ := by
        rw [norm_neg, norm_inv, ← one_div, lt_div_iff₀ hxn]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hQ
      have hn : ‖x⁻¹ + -Q‖ = ‖x⁻¹‖ := by
        rw [Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le]
      have hne : x⁻¹ + -Q ≠ 0 := by
        intro h0; rw [h0, norm_zero, norm_inv] at hn
        exact (inv_pos.mpr hxn).ne' hn.symm
      refine ⟨(x⁻¹ + -Q)⁻¹, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_inv, hn, norm_inv, inv_inv]; exact hx
      · simp only [rLens, rInv_coe_ne hx0, rShift_coe, rInv_coe_ne hne]
  constructor
  · intro he
    by_contra hge
    push Not at hge
    have hP : P ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_mul] at hge; linarith
    have hPn : 0 < ‖P‖ := norm_pos_iff.mpr hP
    have hmem : OnePoint.some P⁻¹ ∈ OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r := by
      refine ⟨P⁻¹, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv, inv_le_iff_one_le_mul₀' hPn]
      exact hge
    have hin : rLens P (OnePoint.some P⁻¹) ∈ OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r :=
      he ▸ Set.mem_image_of_mem _ hmem
    have hinf : rLens P (OnePoint.some P⁻¹) = ∞ := by
      simp [rLens, rInv_coe_ne (inv_ne_zero hP)]
    rw [hinf] at hin
    obtain ⟨y, _, hy⟩ := hin
    exact OnePoint.coe_ne_infty y hy
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩; exact hmaps P h z hz
    · intro z hz
      refine ⟨rLens (-P) z, hmaps (-P) (by rwa [norm_neg]) z hz, ?_⟩
      rw [rLens_add, add_neg_cancel, hid]

/-- `Statement:` for `r ≥ 0`, `rLens P` maps the `rInv`-image of the closed ball of radius `r` about
    `0` of `ℚ_[2]` (for `r > 0`, `∞` with the points of norm at least `r⁻¹`; for `r = 0`, the single
    point `∞`) onto itself iff `‖P‖ ≤ r`; it is
    `rShift_image_sBall_iff` conjugated by `rInv`. -/
theorem rLens_image_capInfty_iff (P : ℚ_[2]) {r : ℝ} (hr : 0 ≤ r) :
    rLens P '' (rInv '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r)) =
      rInv '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r) ↔ ‖P‖ ≤ r := by
  have himg : rLens P '' (rInv '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r)) =
      rInv '' (rShift (-P) '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r)) := by
    simp only [Set.image_image]
    congr 1; funext z; simp only [rLens]; rw [rInv_involutive (OnePoint.some z)]
  rw [himg, rInv_involutive.injective.image_injective.eq_iff, rShift_image_sBall_iff _ hr, norm_neg]

/-- `Statement:` for `r ≥ 0`, `rShift d` maps the `rInv`-image of the closed ball of radius `r` about
    `0` of `ℚ_[2]` onto itself iff `‖d‖ * r < 1`; it is `rLens_image_sBall_iff` conjugated by `rInv`. -/
theorem rShift_image_capInfty_iff (d : ℚ_[2]) {r : ℝ} (hr : 0 ≤ r) :
    rShift d '' (rInv '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r)) =
      rInv '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r) ↔ ‖d‖ * r < 1 := by
  have himg : rShift d '' (rInv '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r)) =
      rInv '' (rLens (-d) '' (OnePoint.some '' Metric.closedBall (0 : ℚ_[2]) r)) := by
    simp only [Set.image_image]; congr 1; funext z
    simp only [rLens, neg_neg]; rw [rInv_involutive (rShift d (rInv (OnePoint.some z)))]
  rw [himg, rInv_involutive.injective.image_injective.eq_iff, rLens_image_sBall_iff _ hr, norm_neg]

-- Statement: control, on `ℝ` the lens of power `P ≠ 0` at finite points, `x ↦ x / (1 - P * x)`,
-- sends some point of each closed ball about `0` of radius `r > 0` to `∞` (a zero denominator) or
-- out of the ball, so it maps no such ball onto itself.
example (P r : ℝ) (hP : P ≠ 0) (hr : 0 < r) :
    ∃ x : ℝ, |x| ≤ r ∧ (1 - P * x = 0 ∨ r < |x / (1 - P * x)|) := by
  by_cases hbig : 1 ≤ |P| * r
  · refine ⟨P⁻¹, ?_, Or.inl (by field_simp; ring)⟩
    rw [abs_inv, inv_le_iff_one_le_mul₀' (abs_pos.mpr hP)]; exact hbig
  · push Not at hbig
    rcases lt_or_gt_of_ne hP with hneg | hpos
    · refine ⟨-r, by rw [abs_neg, abs_of_pos hr], Or.inr ?_⟩
      have hPabs : |P| = -P := abs_of_neg hneg
      have hd : 0 < 1 - P * -r := by nlinarith
      have hd1 : 1 - P * -r < 1 := by nlinarith
      rw [abs_div, abs_neg, abs_of_pos hr, abs_of_pos hd, lt_div_iff₀ hd]
      nlinarith
    · refine ⟨r, by rw [abs_of_pos hr], Or.inr ?_⟩
      have hPabs : |P| = P := abs_of_pos hpos
      have hd : 0 < 1 - P * r := by nlinarith
      have hd1 : 1 - P * r < 1 := by nlinarith
      rw [abs_div, abs_of_pos hr, abs_of_pos hd, lt_div_iff₀ hd]
      nlinarith

/-- `Statement:` the orbit of `0` of `ℚ_[2]` under `rShift 1` does not tend to `∞`: it is the
    naturals, inside the closed unit ball (`Padic.norm_int_le_one`).
    `Reading:` CARRIER — on `ℝ` it does, in both time directions (the `example` below). The orbit is
    the odometer's (`denseRange_odometer_orbit`, `ZeroParadox/Valuation/PadicErgodic.lean`). -/
theorem q2_shift_orbit_not_to_infty :
    ¬ Tendsto (fun n : ℕ => (rShift 1)^[n] (OnePoint.some (0 : ℚ_[2]))) atTop
      (𝓝 (∞ : Sphere)) := by
  have hit : ∀ n : ℕ, (rShift 1)^[n] (OnePoint.some (0 : ℚ_[2])) = OnePoint.some (n : ℚ_[2]) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp
  intro h
  simp only [hit] at h
  have h' : Tendsto (fun n : ℕ => (n : ℚ_[2])) atTop (coclosedCompact ℚ_[2]) := by
    rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]; exact h
  have hmem : (Metric.closedBall (0 : ℚ_[2]) 1)ᶜ ∈ coclosedCompact ℚ_[2] :=
    hasBasis_coclosedCompact.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 1⟩
  obtain ⟨n, hn⟩ := (h'.eventually hmem).exists
  apply hn
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa using Padic.norm_int_le_one (p := 2) (n : ℤ)

-- Statement: control, on `OnePoint ℝ` the orbit of `0` under `x ↦ x + 1`, and under `x ↦ x - 1`,
-- tends to `∞`.
example :
    Tendsto (fun n : ℕ => (OnePoint.map (· + (1 : ℝ)))^[n] (OnePoint.some (0 : ℝ))) atTop
      (𝓝 (∞ : OnePoint ℝ)) ∧
    Tendsto (fun n : ℕ => (OnePoint.map (· + (-1 : ℝ)))^[n] (OnePoint.some (0 : ℝ))) atTop
      (𝓝 (∞ : OnePoint ℝ)) := by
  have hit : ∀ (d : ℝ) (n : ℕ),
      (OnePoint.map (· + d))^[n] (OnePoint.some (0 : ℝ)) = OnePoint.some ((n : ℝ) * d) := by
    intro d n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, OnePoint.map_some]
      push_cast; ring_nf
  refine ⟨?_, ?_⟩
  · simp only [hit, mul_one]
    have : Tendsto (fun n : ℕ => (n : ℝ)) atTop (coclosedCompact ℝ) := by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]
      exact tendsto_natCast_atTop_atTop.mono_right le_sup_right
    exact OnePoint.tendsto_coe_infty.comp this
  · simp only [hit, mul_neg_one]
    have : Tendsto (fun n : ℕ => -(n : ℝ)) atTop (coclosedCompact ℝ) := by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]
      exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_right le_sup_left
    exact OnePoint.tendsto_coe_infty.comp this

/-- `Statement:` for every `d` and every `x` of `ℚ_[2]`, the orbit of `x` under `rShift d` does not
    tend to `∞`: it stays in the closed ball of radius `max ‖x‖ ‖d‖` (the `example` below). -/
theorem q2_shift_orbit_bounded_not_to_infty (d x : ℚ_[2]) :
    ¬ Tendsto (fun n : ℕ => (rShift d)^[n] (OnePoint.some x)) atTop (𝓝 (∞ : Sphere)) := by
  have hit : ∀ n : ℕ, (rShift d)^[n] (OnePoint.some x) = OnePoint.some (x + n * d) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp; ring
  intro h
  simp only [hit] at h
  have h' : Tendsto (fun n : ℕ => x + (n : ℚ_[2]) * d) atTop (coclosedCompact ℚ_[2]) := by
    rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]; exact h
  have hmem : (Metric.closedBall (0 : ℚ_[2]) (max ‖x‖ ‖d‖))ᶜ ∈ coclosedCompact ℚ_[2] :=
    hasBasis_coclosedCompact.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  obtain ⟨n, hn⟩ := (h'.eventually hmem).exists
  apply hn
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖(n : ℚ_[2]) * d‖ ≤ ‖d‖ := by
    rw [norm_mul]
    have := Padic.norm_int_le_one (p := 2) (n : ℤ)
    simp only [Int.cast_natCast] at this
    nlinarith [norm_nonneg d]
  calc ‖x + (n : ℚ_[2]) * d‖ ≤ max ‖x‖ ‖(n : ℚ_[2]) * d‖ := Padic.nonarchimedean _ _
    _ ≤ max ‖x‖ ‖d‖ := max_le_max le_rfl h1

-- Statement: the `n`-th point of the orbit of `x` under `rShift d` is a point of `ℚ_[2]` of norm at
-- most `max ‖x‖ ‖d‖` (`Padic.nonarchimedean`, `Padic.norm_int_le_one`).
-- Reading: prior-art credit, not elaborated in this corpus: for an ultrametric seminormed additive
-- group, Mathlib's `IsUltrametricDist.norm_add_le_max` and `IsUltrametricDist.norm_nsmul_le` compose
-- to `‖x + n • d‖ ≤ max ‖x‖ ‖d‖` (`ZeroParadox/Valuation/RiemannSphere.md`).
example (d x : ℚ_[2]) (n : ℕ) : ∃ y : ℚ_[2], (rShift d)^[n] (OnePoint.some x) = OnePoint.some y ∧
    ‖y‖ ≤ max ‖x‖ ‖d‖ := by
  have hit : (rShift d)^[n] (OnePoint.some x) = OnePoint.some (x + n * d) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp; ring
  have h1 : ‖(n : ℚ_[2]) * d‖ ≤ ‖d‖ := by
    rw [norm_mul]
    have := Padic.norm_int_le_one (p := 2) (n : ℤ)
    simp only [Int.cast_natCast] at this
    nlinarith [norm_nonneg d]
  exact ⟨x + n * d, hit, (Padic.nonarchimedean _ _).trans (max_le_max le_rfl h1)⟩

/-- `Statement:` along the steps `2 ^ k`, the orbit of `0` of `ℚ_[2]` under `rShift 1` tends to `0`
    of `ℚ_[2]`: `(rShift 1)^[2 ^ k] 0 = 2 ^ k`, and `‖2‖ < 1`. -/
theorem q2_shift_orbit_pow_two_tendsto_zero :
    Tendsto (fun k : ℕ => (rShift 1)^[2 ^ k] (OnePoint.some (0 : ℚ_[2]))) atTop
      (𝓝 (OnePoint.some 0)) := by
  have hit : ∀ n : ℕ, (rShift 1)^[n] (OnePoint.some (0 : ℚ_[2])) = OnePoint.some (n : ℚ_[2]) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp
  simp only [hit]
  apply (OnePoint.continuous_coe).continuousAt.tendsto.comp
  have : Tendsto (fun k : ℕ => (2 : ℚ_[2]) ^ k) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    exact_mod_cast Padic.norm_p_lt_one (p := 2)
  simpa using this

/-- `Statement:` for every `d` and every `x` of `ℚ_[2]`, along the steps `2 ^ k` the orbit of `x` under
    `rShift d` tends to `x`: `(rShift d)^[2 ^ k] x = x + 2 ^ k * d`, and `‖2‖ < 1`. -/
theorem q2_shift_orbit_pow_two_tendsto_start (d x : ℚ_[2]) :
    Tendsto (fun k : ℕ => (rShift d)^[2 ^ k] (OnePoint.some x)) atTop (𝓝 (OnePoint.some x)) := by
  have hit : ∀ n : ℕ, (rShift d)^[n] (OnePoint.some x) = OnePoint.some (x + n * d) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp; ring
  simp only [hit]
  apply (OnePoint.continuous_coe).continuousAt.tendsto.comp
  have h2 : Tendsto (fun k : ℕ => (2 : ℚ_[2]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by exact_mod_cast Padic.norm_p_lt_one (p := 2))
  have : Tendsto (fun k : ℕ => x + (2 : ℚ_[2]) ^ k * d) atTop (𝓝 (x + 0 * d)) :=
    tendsto_const_nhds.add (h2.mul tendsto_const_nhds)
  simpa using this

-- Statement: control, on `ℝ` a nonzero translation moves every closed ball about `0` of radius
-- `r ≥ 0`. On `ℚ_[2]`,
-- `x ↦ x + d` maps the closed ball of radius `2 ^ (-n)` about `0` onto itself iff `d` lies in it
-- (`add_image_ballLine_iff`, `ZeroParadox/Valuation/BallLine.lean` § VI; the tree form,
-- `ZeroParadox/Valuation/BallTree.lean` § XVI), and any radius `r ≥ 0`, read inside `Sphere`, is `rShift_image_sBall_iff`.
example (d r : ℝ) (hd : d ≠ 0) (hr : 0 ≤ r) :
    (fun x : ℝ => x + d) '' Metric.closedBall 0 r ≠ Metric.closedBall 0 r := by
  have h : (fun x : ℝ => x + d) '' Metric.closedBall 0 r = Metric.closedBall d r := by
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, Real.dist_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro h; exact ⟨y - d, by simpa using h, by ring⟩
  rw [h, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  intro he
  rw [Set.Icc_eq_Icc_iff (by linarith)] at he
  exact hd (by linarith [he.1])

-- Statement: over any field, a matrix with `c ≠ 0` is translation · diagonal · Weyl · translation, and
-- with `c = 0`, `d ≠ 0`, translation · diagonal (the Bruhat decomposition, in Möbius form).
example {K : Type*} [Field K] (a b c d : K) (hc : c ≠ 0) :
    !![a, b; c, d] = !![1, a / c; 0, 1] * !![(b * c - a * d) / c, 0; 0, c] * !![0, 1; 1, 0] *
      !![1, d / c; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  ring

example {K : Type*} [Field K] (a b d : K) (hd : d ≠ 0) :
    !![a, b; 0, d] = !![1, b / d; 0, 1] * !![a, 0; 0, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hd]

-- Statement: over any field, for `t ≠ 0`, upper unipotent · lower unipotent · upper unipotent is
-- `!![0, t; -t⁻¹, 0]`: the SL₂ relation `w(t) = x(t) y(-t⁻¹) x(t)`. The Möbius formula of
-- `!![0, t; -t⁻¹, 0]`, `x ↦ -t² · x⁻¹`, is the one `ffSys_coe` proves for `ffSys t`.
example {K : Type*} [Field K] (t : K) (ht : t ≠ 0) :
    !![1, t; 0, 1] * !![1, 0; -t⁻¹, 1] * !![1, t; 0, 1] = !![0, t; -t⁻¹, (0 : K)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht] <;> field_simp <;>
    ring

/-- `Statement:` the composite `rShift f ∘ rLens f⁻¹ ∘ rShift f`. -/
noncomputable def ffSys (f : ℚ_[2]) (z : Sphere) : Sphere := rShift f (rLens f⁻¹ (rShift f z))

/-- `Statement:` for `f ≠ 0`, `ffSys f` sends `0` of `ℚ_[2]` to `∞` and `∞` to `0`. -/
theorem ffSys_swaps (f : ℚ_[2]) (hf : f ≠ 0) :
    ffSys f (OnePoint.some 0) = ∞ ∧ ffSys f ∞ = OnePoint.some 0 := by
  constructor
  · simp only [ffSys, rLens, rShift_coe, zero_add]
    rw [rInv_coe_ne hf]
    simp
  · simp only [ffSys, rShift_infty]
    rw [rLens_infty _ (inv_ne_zero hf)]
    simp

/-- `Statement:` for `f ≠ 0` and nonzero `x`, `ffSys f x = -f² · x⁻¹`. -/
theorem ffSys_coe (f : ℚ_[2]) (hf : f ≠ 0) (x : ℚ_[2]) (hx : x ≠ 0) :
    ffSys f (OnePoint.some x) = OnePoint.some (-(f ^ 2) * x⁻¹) := by
  simp only [ffSys, rLens, rShift_coe]
  by_cases hxf : x + f = 0
  · have hx' : x = -f := by linear_combination hxf
    rw [hxf, rInv_zero, rShift_infty, rInv_infty, rShift_coe, hx']
    congr 1; field_simp; ring
  · rw [rInv_coe_ne hxf, rShift_coe]
    have hne : (x + f)⁻¹ + -f⁻¹ ≠ 0 := by
      intro h
      apply hx
      field_simp at h
      linear_combination -h
    rw [rInv_coe_ne hne, rShift_coe]
    congr 1
    field_simp
    rw [show f + -(x + f) = -x by ring]
    field_simp
    try ring

-- Statement: control, `ffSys 1` is not `rInv`: they differ at `1`.
example : ffSys 1 (OnePoint.some 1) ≠ rInv (OnePoint.some 1) := by
  rw [ffSys_coe 1 one_ne_zero 1 one_ne_zero, rInv_coe_ne one_ne_zero]
  intro h
  have := OnePoint.coe_injective h
  norm_num at this

/-- `Statement:` no `g` in `GL (Fin 2) ℚ_[2]` of determinant `1` acts on the sphere as `rScale 1`.
    The proof reduces to `2 * (c * c) = 1` in `ℚ_[2]`, ruled out by valuation parity: the obstruction
    is that `2` is not a square in `ℚ_[2]`. Over `ℝ` it is, and the determinant-one
    `diag(√2, √2⁻¹)` acts on `OnePoint ℝ` as `x ↦ 2 * x` (the `ℝ` control `example` beside it). -/
theorem no_det_one_rScale_one :
    ¬ ∃ g : GL (Fin 2) ℚ_[2], (g : Matrix (Fin 2) (Fin 2) ℚ_[2]).det = 1 ∧
      ∀ z : Sphere, g • z = rScale 1 z := by
  rintro ⟨g, hdet, hg⟩
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.1 (hg ∞)
  have h0 := hg (OnePoint.some 0)
  rw [OnePoint.smul_some_eq_ite] at h0
  simp only [h10, zero_add, mul_zero, rScale_coe] at h0
  by_cases h11 : (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 1 = 0
  · rw [ite_eq_left h11] at h0; exact OnePoint.coe_ne_infty _ h0.symm
  rw [ite_eq_right h11] at h0
  have h01 : (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0 1 = 0 := by
    have := OnePoint.coe_injective h0
    simpa [h11] using this
  have h1 := hg (OnePoint.some 1)
  rw [OnePoint.smul_some_eq_ite] at h1
  simp only [h10, h01, zero_add, mul_one, add_zero, rScale_coe, ite_eq_right h11] at h1
  have h1' : (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0 0 = 2 * (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 1 := by
    have := OnePoint.coe_injective h1
    rw [zpow_one, div_eq_iff h11] at this
    exact this
  rw [Matrix.det_fin_two, h10, h01, h1'] at hdet
  have hprod : (2 : ℚ_[2]) * ((g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 1 *
      (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 1) = 1 := by linear_combination hdet
  have hv := congrArg Padic.valuation hprod
  rw [Padic.valuation_mul two_ne_zero (mul_ne_zero h11 h11), Padic.valuation_mul h11 h11,
    Padic.valuation_one] at hv
  have hv2 : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2); exact_mod_cast this
  omega

-- Statement: control, over `ℝ` the determinant-one `diag(√2, √2⁻¹)` acts on `OnePoint ℝ` as
-- `x ↦ 2 * x`.
example : ∃ g : GL (Fin 2) ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
    ∀ z : OnePoint ℝ, g • z = OnePoint.map (2 * ·) z := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![Real.sqrt 2, 0; 0, (Real.sqrt 2)⁻¹]
    (by simp [Matrix.det_fin_two_of, h]), by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.det_fin_two_of, h], fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe x =>
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, h]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]; ring

/-- `Statement:` control, `diag(2, 2⁻¹)`, of determinant `1`, acts on the sphere as `rScale 2`. -/
theorem det_one_rScale_two :
    ∃ g : GL (Fin 2) ℚ_[2], (g : Matrix (Fin 2) (Fin 2) ℚ_[2]).det = 1 ∧
      ∀ z : Sphere, g • z = rScale 2 z := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℚ_[2]), 0; 0, 2⁻¹]
    (by simp [Matrix.det_fin_two_of]), by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.det_fin_two_of], fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe x =>
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring

/-- `Statement:` for nonzero `x` with `v(x) < v(d)`, `v(x + d) = v(x)`: a point farther from `0` of
    `ℚ_[2]` than the translation length keeps its valuation. The norm form is Mathlib's
    `Padic.add_eq_max_of_ne`. -/
theorem shift_val_far {x d : ℚ_[2]} (hx : x ≠ 0) (h : x.valuation < d.valuation) :
    (x + d).valuation = x.valuation := by
  have hneg : ∀ y : ℚ_[2], (-y).valuation = y.valuation := fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · rw [neg_eq_neg_one_mul, Padic.valuation_mul (by norm_num) hy]
      have : ((-1 : ℚ_[2])).valuation = 0 := by
        have h2 := Padic.valuation_mul (p := 2) (x := -1) (y := -1) (by norm_num) (by norm_num)
        norm_num at h2; omega
      omega
  have hxd : x + d ≠ 0 := by
    intro h0
    have : d = -x := by linear_combination h0
    rw [this, hneg] at h; exact lt_irrefl _ h
  have h1 := Padic.le_valuation_add hxd
  have h2 := Padic.le_valuation_add (x := x + d) (y := -d) (by simpa using hx)
  rw [add_neg_cancel_right, hneg] at h2
  omega

/-- `Statement:` for nonzero `d` with `v(d) < v(x)`, `v(x + d) = v(d)`: a point nearer to `0` of
    `ℚ_[2]` than the translation length lands on the shell of `d`. -/
theorem shift_val_near {x d : ℚ_[2]} (hd : d ≠ 0) (h : d.valuation < x.valuation) :
    (x + d).valuation = d.valuation := by
  rw [add_comm]; exact shift_val_far hd h

/-- `Statement:` no `F : ℤ → ℤ → ℤ` has `v(x + d) = F (v x) (v d)` for all nonzero `x`, `d`, `x + d`:
    `1 + 1` and `1 + 3` have input valuations `(0, 0)` and outputs `1` and `2`. Compare
    `rScale_valuation`, where `v' = n + v`. -/
theorem shift_val_not_function :
    ¬ ∃ F : ℤ → ℤ → ℤ, ∀ x d : ℚ_[2], x ≠ 0 → d ≠ 0 → x + d ≠ 0 →
      (x + d).valuation = F x.valuation d.valuation := by
  rintro ⟨F, hF⟩
  have h4 : padicValNat 2 4 = 2 := by
    have := padicValNat.prime_pow (p := 2) 2; simpa using this
  have h3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have e1 := hF 1 1 one_ne_zero one_ne_zero (by norm_num)
  have e2 := hF 1 3 one_ne_zero (by norm_num) (by norm_num)
  norm_num at e1 e2
  rw [h4, h3] at e2
  push_cast at e2
  omega

end ZeroParadox

/-! ## Axiom Purity Check (enable per theorem once proved) -/
section PurityCheck
open ZeroParadox
-- § 0: inversion on the one-point compactification of a proper normed field, and its ℝ instances.
#print axioms onePointInv
#print axioms onePointInv_infty
#print axioms onePointInv_zero
#print axioms onePointInv_coe_ne
#print axioms onePointInv_involutive
#print axioms continuous_onePointInv
#print axioms onePointInvHomeo
#print axioms onePointInv_swaps
#print axioms rInv_eq_onePointInv
#print axioms continuous_onePointInv_real
#print axioms onePointInv_swaps_real
#print axioms rInv_involutive
#print axioms continuous_rInv
#print axioms rInv_swaps
#print axioms onePointInv_invariant_poles_iff
#print axioms rInv_invariant_poles_iff
-- § V: the pole-FIXING maps. `rScale_add` is the infinite-cyclic property; `rInv_conj_rScale` is the
-- only statement here that consumes both maps at once; `stabiliser_is_bigger` is the NO-GO gauge.
#print axioms rScale
#print axioms rScale_infty
#print axioms rScale_coe
#print axioms rScale_fixes_poles
#print axioms stabiliser_is_bigger
#print axioms rScale_add
#print axioms rInv_conj_rScale
-- § VI: the parameter as a COORDINATE, and the action packaged.
#print axioms rScale_valuation
#print axioms rScale_zero
#print axioms rScaleHomeo
#print axioms rScaleHomeo_apply
#print axioms continuous_rScale
-- § VII: the norm view and its reversal.
#print axioms sNorm
#print axioms sNorm_rInv
#print axioms rInv_reverses
#print axioms rInvRelIso
#print axioms sphere_exchange
#print axioms sphere_polarity_swap
-- § VIII: sideways (unit) and up by valuation (doubling) on ℚ₂.
#print axioms unitDoubleStep
#print axioms valuation_eq_zero_of_norm_eq_one
#print axioms unitDouble_reach_mono
#print axioms unitDouble_reach_iff
#print axioms unitDouble_mutual_iff
#print axioms unitDouble_zero_own_class
#print axioms unitDouble_reach_inv
-- § IX: rounding the valuation to a landing, and the flip between UP and DOWN.
#print axioms upV
#print axioms downV
#print axioms rInv_conj_upV
#print axioms upV_eq_downV_rScale_one
#print axioms upV_downV
#print axioms downV_upV
#print axioms sNorm_coe_le_iff
#print axioms upClosure
#print axioms upV_rScale_two
#print axioms upV_rScale_one_upV
#print axioms rInv_conj_mulLeft
-- § X: the valuation on the sphere and its negation.
#print axioms negE
#print axioms negE_bot
#print axioms negE_top
#print axioms negE_coe
#print axioms negE_involutive
#print axioms negE_antitone
#print axioms negEIso
#print axioms sVal
#print axioms sVal_infty
#print axioms sVal_zero
#print axioms sVal_coe_ne
#print axioms sVal_rInv
#print axioms sVal_le_iff_sNorm_le
#print axioms rInv_reverses_sVal
#print axioms no_total_mirror_on_field
-- § XI: translation ("the gap"), its conjugate by inversion ("the lens"), and translation against the valuation.
#print axioms rShift
#print axioms rShift_infty
#print axioms rShift_coe
#print axioms rShift_add
#print axioms rShift_fixed_iff
#print axioms rLens
#print axioms rLens_add
#print axioms rLens_fixed_iff
#print axioms rLens_infty
#print axioms rShift_image_sBall_iff
#print axioms rLens_image_sBall_iff
#print axioms rLens_image_capInfty_iff
#print axioms rShift_image_capInfty_iff
#print axioms q2_shift_orbit_not_to_infty
#print axioms q2_shift_orbit_bounded_not_to_infty
#print axioms q2_shift_orbit_pow_two_tendsto_zero
#print axioms q2_shift_orbit_pow_two_tendsto_start
#print axioms ffSys
#print axioms ffSys_swaps
#print axioms ffSys_coe
#print axioms no_det_one_rScale_one
#print axioms det_one_rScale_two
#print axioms shift_val_far
#print axioms shift_val_near
#print axioms shift_val_not_function
end PurityCheck
