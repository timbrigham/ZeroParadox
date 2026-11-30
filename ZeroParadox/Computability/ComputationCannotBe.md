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
  retired; whether ⊥ of `L` actually executes is the execution chart's question; the DA-1 row of `CLAIMS.md` gives that chart's reading, DA-1's precondition, beside the slot chart's theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER. The field `botCode_is_quine` supplies
  only a periodicity condition, which constant codes meet.
* **The self-loop commitment** — whether ⊥ of a `ZPSemilattice`, read as a configuration, self-loops: the
  `Reading:` above `loop_unfolds_to_infinity` in `ZeroParadox/Computability/ComputationCannotBe.lean`.
* **The self-copy commitment** — that ⊥ of a `ZPSemilattice` on an infinite carrier performs a self-copy
  map: the `Reading:` above `infinite_iff_exists_selfCopyRef`; `ZeroParadox/Computability/SelfCopyReference.lean` § IV.
* **The tape commitment** — the ⊥-role reading of a disjunctive tape: the `Reading:` above
  `disjunctive_not_periodic`; `ZeroParadox/Information/Disjunctive.lean` § VI.

## Occurrence, which the glosses also name

Not one of the commitments above: whether the snap occurs is stated in the DA-1 row of `CLAIMS.md`, in the execution chart as DA-1's precondition and in the slot chart as theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER. The `.lean` glosses' term "the occurrence commitment" names it. T-SNAP holds with nothing moving
(`tsnap_holds_but_nothing_moves`). In the computational face the framework reads occurrence as
halting (`occurs_iff_halts`); that identification is a modelling choice, not a theorem.
