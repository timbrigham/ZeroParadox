# ComputationCannotBe — ride-along documentation

Ride-along for `ZeroParadox/Computability/ComputationCannotBe.lean`.

## Formal Overview (AI-assisted)

An index of what this corpus proves, and what it assumes, about computation: Kleene's second
recursion theorem and its fixed points, the undecidability of halting, Rice's theorem, self-printing
codes, and halting read as occurrence. It keeps the line between what is proved and what is
committed. In the framework's terms it is the **computational face**, a `*CannotBe.lean` index
beside `ZeroParadox/BottomCannotBe.lean`, `ZeroParadox/Order/SnapCannotBe.lean`,
`ZeroParadox/Ordinal/Epsilon0CannotBe.lean`, `ZeroParadox/Category/ChoiceCannotBe.lean` and
`ZeroParadox/DieCannotBe.lean`, which index the bottom, the snap, ε₀, the framework's relationship
to `Classical.choice`, and the die's premises.

Its `#check` lines state no new results: each names an already-proven declaration in its home file,
so the `import`s recompile those files and the index cannot point at a dead or renamed result. Its
three anonymous `example`s are controls and create no declarations. The first two each falsify one
reading: that meeting `IsComputationalQuine` pins self-reference (every constant code meets it), and
that being a Quine atom makes something move (c₀ is one while a state sequence at c₀ never steps).
The third supports a CARRIER scope: `MachinePhase`, a finite carrier, admits no `SelfCopyRef` map.

## The honest status of a `#check`-only line

The `#check` **lines** cannot overclaim — they create no declarations. The `--` **glosses
beside them can.** So this file is built under the standing convention:

* **`Statement:`** — an accurate restatement of what the declaration proves.
* **`Reading:`** — the framework's interpretation, explicitly NOT a claim about the theorem.

No gloss is anything else, and each gloss sits ABOVE the `#check` it describes. Where a `Reading:` is
load-bearing, the commitment carrying it is named.

## The commitments the glosses name

* **`KleeneStructure`** — its identity reading (that `botCode` is the computational face of ⊥ of `L`) is
  retired; for whether ⊥ of `L` actually executes, see the DA-1 row of `CLAIMS.md`. The field `botCode_is_quine` supplies
  only a periodicity condition, which constant codes meet.
* **The self-loop commitment** — whether ⊥ of a `ZPSemilattice`, read as a configuration, self-loops: the
  `Reading:` above `loop_unfolds_to_infinity` in `ZeroParadox/Computability/ComputationCannotBe.lean`.
* **The self-copy commitment** — that ⊥ of a `ZPSemilattice` on an infinite carrier performs a self-copy
  map: the `Reading:` above `infinite_iff_exists_selfCopyRef`; `ZeroParadox/Computability/SelfCopyReference.lean` § IV.
* **The tape commitment** — the ⊥-role reading of a disjunctive tape: the `Reading:` above
  `disjunctive_not_periodic`; `ZeroParadox/Information/Disjunctive.lean` § VI.

## Occurrence, which the glosses also name

Not one of the commitments above. For whether the snap occurs, see the DA-1 row of `CLAIMS.md`. The `.lean` glosses' term "the occurrence commitment" names it. T-SNAP holds with nothing moving
(`tsnap_holds_but_nothing_moves`). In the computational face the framework reads occurrence as
halting (`occurs_iff_halts`); that identification is a modelling choice, not a theorem.

## Staying and departing, chart by chart

Execution chart, where halting (`f s = none`) is one way of staying:

- Under any step function: `stays_iff_extremal`, `departs_iff_steps_onward`
  (`ZeroParadox/Computability/ExecutionPoles.lean` § I).
- At `MachinePhase`, the step function a free argument: `machinePhase_exec_poles` (§ II).
- At `Ordinal` under one `log ω` step: `logStep_stays_iff`, the staying configurations are 0 of
  `Ordinal` and the epsilon numbers, looping in place (`ZeroParadox/Computability/LogStepPoles.lean`).

Halting chart, the tape's waiting computation `toComp (det w)`:

- For almost every tape at dial zero, `toComp (det w)` never terminates:
  `toComp_det_never_halts_ae_zero` (§ III). `Reading:` INVERSION on the halted face — in this chart
  halting is the step off ⊥ of `ℕ → Bool` (the all-false tape) and never halting is the stay, while
  in the execution chart halting is a stay.
