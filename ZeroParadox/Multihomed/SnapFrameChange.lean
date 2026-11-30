-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the valuation-frame realization of the POLE EXCHANGE (the snap-as-instance reading is ZP-Q's conjecture, not established here - see the declaration docstring) — P8's tower encoding sends the ω-tower (climbing to ε₀) to ℤ_[2]'s 0, least under the 2-adic norm preorder and greatest under the valuation preorder (z2_two_views): its stage-encodings converge to 0 in the encoding chart (reading that floor as a NEW bottom ⊥ₙ₊₁ is C-DA2, a commitment no theorem here carries), while the SAME encodings, viewed through the Riemann-sphere frame-change rInv (0↔∞), diverge to the antipode ∞. rInv is the passage between the two charts. (The encodings converge to ℤ_[2]'s 0; ε₀, the ordinal sup of the stages, has no encoding and no equation with that 0 (different carriers), and in Ordinal ε₀ ≠ ⊥ of Ordinal, epsilon0_ne_bot.) Conjectural synthesis at the operator/space level; the abstract cross-domain "snap = frame-change" stays open. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Ordinal.P8
import ZeroParadox.Valuation.RiemannSphere
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# The tower limit's two chart-readings: ⊥ and ∞ are two charts, swapped by `rInv`

Experimental probe in the bottom-diagram campaign — not a finalized layer; results are indexed in ZeroParadox/MANIFEST.md.

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

The formal overview and every fence live in the ride-along `SnapFrameChange.md`; each result is
stated once more at its own declaration below.
-/

namespace ZeroParadox

open Filter Topology OnePoint

/-! ## § I — The tower under the frame-change tends to `∞` -/

/-- **The tower, viewed through the frame-change, rises to `∞`.** P8's tower encodings converge to the
    2-adic floor `0`; pushed into the Riemann sphere `OnePoint ℚ₂` and viewed through the inversion
    `rInv` (which sends `0 ↦ ∞`), the *same* tower tends to `∞`. The dual chart to
    `cnf_encode_tower_tendsto_zero`. -/
theorem snap_frameflip_tower_tendsto_infty :
    Tendsto (fun k => rInv (OnePoint.some (((cnf_encode (towerOrd k)) : ℤ_[2]) : ℚ_[2])))
      atTop (𝓝 (∞ : Sphere)) := by
  -- P8: the tower encodings converge to the 2-adic floor 0.
  have h0 : Tendsto (fun k => cnf_encode (towerOrd k)) atTop (𝓝 (0 : ℤ_[2])) :=
    cnf_encode_tower_tendsto_zero
  -- Push into ℚ₂ (the coercion ℤ₂ → ℚ₂ is continuous).
  have hq : Tendsto (fun k => (((cnf_encode (towerOrd k)) : ℤ_[2]) : ℚ_[2]))
      atTop (𝓝 (0 : ℚ_[2])) := by
    have hc : Continuous (fun z : ℤ_[2] => (z : ℚ_[2])) := continuous_subtype_val
    simpa [Function.comp_def] using (hc.tendsto (0 : ℤ_[2])).comp h0
  -- Push into the sphere `OnePoint ℚ₂`.
  have hs : Tendsto (fun k => OnePoint.some (((cnf_encode (towerOrd k)) : ℤ_[2]) : ℚ_[2]))
      atTop (𝓝 (OnePoint.some (0 : ℚ_[2]))) :=
    (OnePoint.continuous_coe.tendsto (0 : ℚ_[2])).comp hq
  -- Apply the frame-change `rInv`, continuous, with `rInv 0 = ∞`.
  have hr := (continuous_rInv.tendsto (OnePoint.some (0 : ℚ_[2]))).comp hs
  rwa [rInv_zero] at hr

/-! ## § II — The two charts, bundled -/

/-- **The two chart-readings of the tower's limit (valuation frame).**

    ⚠ **NAME CORRECTION (Tim, 2026-07-30). The handle `snap_is_frameflip` is retained per the CC-2 /
    MC-1 convention — do not rename, the cross-references are live — but it OVERCLAIMS and the statement
    is the authority. THE SNAP DOES NOT APPEAR IN THIS STATEMENT.** There is no `c₀ → c₁`, no `bot ⋖ a`,
    no `⊥ → ε₀` here.

    `Statement:` **INVERSION** — a three-part conjunction about ONE sequence — the ω-tower's encodings converge to `0` in
    the encoding chart; the SAME encodings diverge to `∞` under `rInv`; and `rInv` exchanges the two poles.
    So: one object, two chart-readings, and a chart map swapping them.

    `Reading:` the frame change is the INVERSION face of the pole: `rInv` exchanges two distinct points of
    the sphere, `0` and `∞` (`rInv_swaps`). The coincidence face, one point read as both, has its own
    witness (`infinitude_forces_infinite_complexity`) and is not supplied here. The SNAP is a separate
    statement: one covering step off the zero face (`bot ⋖ a`, `HasFirstStep`, AX-B1, a precondition), not
    a chart change. Merging the two is what
    the layer's older framing did, and it is what produced the standing puzzle that a frame flip is an
    involution (reversible) while the snap is one-way. That mismatch is what an identification would have to
    resolve; ZP-Q holds it open rather than settling it either way.
    `Statement:` **CARRIER** — the encodings converge to ℤ_[2]'s `0`; they do not realize ε₀ there, and
    ε₀ ≠ ⊥ of `Ordinal` (`epsilon0_ne_bot`). -/
theorem snap_is_frameflip :
    Tendsto (fun k => cnf_encode (towerOrd k)) atTop (𝓝 (0 : ℤ_[2]))
      ∧ Tendsto (fun k => rInv (OnePoint.some (((cnf_encode (towerOrd k)) : ℤ_[2]) : ℚ_[2])))
          atTop (𝓝 (∞ : Sphere))
      ∧ (rInv (OnePoint.some (0 : ℚ_[2])) = ∞ ∧ rInv (∞ : Sphere) = OnePoint.some (0 : ℚ_[2])) :=
  ⟨cnf_encode_tower_tendsto_zero, snap_frameflip_tower_tendsto_infty, ⟨rInv_zero, rInv_infty⟩⟩

/-! ## § III — The snap as a map, against an involution -/

-- Statement: in any ZPSemilattice, for `a` other than ⊥ of the carrier, `x ↦ join x a` is not injective (⊥ of the carrier and `a` both go to `a`), so it is not an involution and equals no involution of the carrier.
open ZPSemilattice in
example {L : Type*} [ZPSemilattice L] (a : L) (ha : a ≠ bot) :
    ¬ Function.Injective (fun x => join x a) ∧ ¬ Function.Involutive (fun x => join x a) ∧
      ∀ φ : L → L, Function.Involutive φ → (fun x => join x a) ≠ φ := by
  have hni : ¬ Function.Injective (fun x => join x a) := fun h =>
    ha (h (show join a a = join bot a by rw [join_idem, bot_join]))
  exact ⟨hni, fun h => hni h.injective, fun φ hφ he => hni (he ▸ hφ.injective)⟩

-- Statement: on `MachinePhase`, the swap `c₀ ↔ c₁` is an involution sending ⊥ of `MachinePhase` (`c₀`) to `c₁`, and `x ↦ join x c₁` is not that swap.
open ZPSemilattice in
example :
    let swap : MachinePhase → MachinePhase := fun
      | .initial => .running
      | .running => .initial
    Function.Involutive swap ∧ swap c₀ = c₁ ∧ (fun x => join x c₁) ≠ swap := by
  intro swap
  refine ⟨fun x => by cases x <;> rfl, rfl, fun h => ?_⟩
  exact absurd (congrFun h c₁) (by decide)

-- Statement: CONTROL, on `Bool` with join `||` and ⊥ of the ZPSemilattice `false`: `not` is an involution, antitone in `Bool`'s order, sending ⊥ of `Bool` to `true`, and no `z` has `join true z = false` (`t_snap_irreversible`).
open ZPSemilattice in
example :
    letI : ZPSemilattice Bool :=
      ⟨(· || ·), false, Bool.or_assoc, Bool.or_comm, Bool.or_self, Bool.false_or⟩
    (Function.Involutive not ∧ Antitone not ∧ not (⊥ : Bool) = true) ∧
      ¬ ∃ z : Bool, join true z = false :=
  ⟨⟨fun b => by cases b <;> rfl, fun a b h => by cases a <;> cases b <;> simp_all, rfl⟩,
    @t_snap_irreversible Bool
      ⟨(· || ·), false, Bool.or_assoc, Bool.or_comm, Bool.or_self, Bool.false_or⟩
      false true rfl (by decide)⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms snap_frameflip_tower_tendsto_infty
#print axioms snap_is_frameflip
end PurityCheck
