import ZeroParadox.Multihomed.Boundary
import ZeroParadox.Settheory.Coalgebra
import ZeroParadox.Category.WellFoundedCoalgebra

/-!
# ZPJ — The snap-boundary, QPF bridge (best-effort; Rung C-QPF)

## Engineer's Take

This file is a shortcut, a quick representation of the ν versus μ relationship. Mathlib at current does
not currently provide complete Taylor machinery, so we're representing the same premise to the best of
our abilities using indexes. Please take this as an open invitation to expand both the Zero Paradox
project as well as Mathlib as a whole.

---
**PROBE.** The snap ⊥→ε₀ as the crossing of the well-foundedness boundary, in two registers, bundled by `snap_boundary_two_registers` below. **NOT the full Taylor statement** — registers, citations and which theorem carries which direction: `ZeroParadox/Multihomed/BoundaryBridge.md`.
Not located in the pinned Mathlib as of 2026-08-12 (environment sweep over names and types):
Pataraia's fixed-point theorem — proved in this corpus with no axioms, `pataraia_least_prefixedPoint`
(`ZeroParadox/Order/PataraiaChoiceFree.lean`) — and the General Recursion Theorem itself. The **next-time
operator is built** in this corpus — `ZeroParadox/Category/NextTimeCategorical.lean` (`nextTimeCat`); read it before re-deriving one.
-/

namespace ZeroParadox

open ZeroParadox ZPSemilattice ZeroParadox ZeroParadox ZeroParadox

set_option maxHeartbeats 400000

/-- **Best-effort snap-boundary witness (C-QPF).** The snap crosses the well-foundedness boundary,
    witnessed in two registers: the relation/carrier level (`snap_crossing` — floor the sole
    non-accessible point, every post-snap state accessible) and the categorical μ/ν level
    (`categorical_fork_strict` — initial algebra empty, final coalgebra inhabited; the self-referential
    element lives in ν, not μ). The *depth* results — AMM Thm 7.2's ⇒ and its § 8 converse — are not
    used by this theorem; for polynomial functors both are proved in
    `ZeroParadox/Category/WellFoundedCoalgebra.lean` §§ VI-VII (`isRecursiveCoalg_iff`) and applied to
    `Phase` in the next section (`phase_not_recursive`). Registers: `ZeroParadox/Multihomed/BoundaryBridge.md`. -/
theorem snap_boundary_two_registers {L : Type*} [ZPSemilattice L] [AbstractSelfApp L] :
    ((¬ WellFounded (floorRel (L := L)))
        ∧ (¬ Acc phaseRel Phase.floor ∧ ∀ o : Ordinal, Acc phaseRel (Phase.up o)))
      ∧ (IsEmpty (QPF.Fix idPF_Coalgebra.Obj) ∧ Nonempty (QPF.Cofix idPF_Coalgebra.Obj)) :=
  ⟨⟨floor_not_wellFounded, snap_crossing⟩, categorical_fork_strict⟩

/-! ## The boundary model `Phase` as a polynomial-functor coalgebra

`phaseCoalg`'s child relation is `phaseRel`, so `isRecursiveCoalg_iff` and `wfPart_eq_acc`
(`ZeroParadox/Category/WellFoundedCoalgebra.lean`) apply to it. The floor here is `Phase.floor`, the
boundary model's floor, not ⊥ of `Ordinal`. -/

/-- The polynomial functor of `Phase`: `Phase.floor` has one child, `Phase.up o` one per `a < o`. -/
def phasePF : PFunctor.{1, 1} :=
  ⟨Phase, fun x => match x with
    | Phase.floor => PUnit
    | Phase.up o => {a : Ordinal.{0} // a < o}⟩

/-- The coalgebra of `Phase`: `Phase.floor`'s child is itself; `Phase.up o`'s children are the
`Phase.up a`, `a < o`. -/
def phaseCoalg : Phase → phasePF.Obj Phase
  | Phase.floor => ⟨Phase.floor, fun _ => Phase.floor⟩
  | Phase.up o => ⟨Phase.up o, fun a => Phase.up a.1⟩

/-- `Statement:` the child relation of `phaseCoalg` is `phaseRel`. -/
theorem childRel_phase_eq : childRel phaseCoalg = phaseRel := by
  funext y x
  apply propext
  cases x with
  | floor =>
    cases y with
    | floor => exact ⟨fun _ => trivial, fun _ => ⟨PUnit.unit, rfl⟩⟩
    | up a => exact ⟨fun ⟨_, h⟩ => Phase.noConfusion h, fun h => h.elim⟩
  | up o =>
    cases y with
    | floor => exact ⟨fun ⟨_, h⟩ => Phase.noConfusion h, fun h => h.elim⟩
    | up a =>
      constructor
      · rintro ⟨⟨c, hc⟩, h⟩
        cases h
        exact hc
      · intro h; exact ⟨⟨a, h⟩, rfl⟩

/-- `Statement:` the well-founded part of `phaseCoalg` is every point except `Phase.floor`. -/
theorem phase_wfPart : wfPart phaseCoalg = {x | x ≠ Phase.floor} := by
  rw [wfPart_eq_acc, childRel_phase_eq]
  ext x
  cases x with
  | floor => exact ⟨fun h => absurd h snap_crossing.1, fun h => absurd rfl h⟩
  | up o => exact ⟨fun _ => fun h => Phase.noConfusion h, fun _ => snap_crossing.2 o⟩

/-- `Statement:` `phaseCoalg` is not a recursive coalgebra. -/
theorem phase_not_recursive : ¬ IsRecursiveCoalg phaseCoalg := fun h =>
  phase_not_wellFounded (childRel_phase_eq ▸
    (isWellFoundedCoalg_iff_wellFounded _).1 (isWellFoundedCoalg_of_isRecursiveCoalg _ h))

/-- The polynomial functor of the ascent alone: `o` has one child per `a < o`. -/
def ascentPF : PFunctor.{1, 1} := ⟨Ordinal.{0}, fun o => {a : Ordinal.{0} // a < o}⟩

/-- The ascent coalgebra on `Ordinal`: the children of `o` are the `a < o`. -/
def ascentCoalg : Ordinal.{0} → ascentPF.Obj Ordinal.{0} := fun o => ⟨o, fun a => a.1⟩

/-- `Statement:` the ascent coalgebra `ascentCoalg` is recursive. -/
theorem ascent_recursive : IsRecursiveCoalg ascentCoalg := by
  apply isRecursiveCoalg_of_isWellFoundedCoalg
  rw [isWellFoundedCoalg_iff_wellFounded]
  refine Subrelation.wf (fun {y x} h => ?_) Ordinal.lt_wf
  obtain ⟨⟨a, ha⟩, rfl⟩ := h
  exact ha

end ZeroParadox

section PurityCheck
open ZeroParadox
#print axioms snap_boundary_two_registers
#print axioms phasePF
#print axioms phaseCoalg
#print axioms childRel_phase_eq
#print axioms phase_wfPart
#print axioms phase_not_recursive
#print axioms ascentPF
#print axioms ascentCoalg
#print axioms ascent_recursive
end PurityCheck
