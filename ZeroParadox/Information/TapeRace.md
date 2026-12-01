# The join of two tapes is the race of their runs: prior art, directions and fences

Ride-along for `ZeroParadox/Information/TapeRace.lean`. Before it, the order facts
(`endVal_antitone`, `endVal_gc`, `ZeroParadox/Valuation/DepthIsWait.lean`) and the halting facts
(`toComp_det_results_iff`, `endVal_results_iff`, `ZeroParadox/Information/TapeHalting.lean`) were
separate theorems; no statement put the join of tapes and an operation on their runs side by side.

## What the file states

- `ninfMin` is the pointwise `&&` on `NInf`; `ninfMin_le_left`, `ninfMin_le_right` and `le_ninfMin`
  make it the greatest lower bound.
- `det_sup`: the first hitting time of `r ⊔ r'` (fire where either fires) is `ninfMin` of the two.
- `toComp_ninfMin`: running `ninfMin x y` is Mathlib's `toComp x <|> toComp y`, `Computation.orElse`,
  whose docstring reads "the first one that gives a result". Proved by `Computation.eq_of_bisim`
  with `ret_orElse`, `orElse_pure` and `orElse_think`.
- `one_tape_width_depth`: on `End`, the order on tapes reverses depth, the join has the minimum
  depth, its run is the `<|>` of the two runs, depth is the halting step, and infinite depth is the
  run that never halts.

## Directions

- Join of tapes, minimum of hitting times and `<|>` of runs: equalities, both directions.
- Meet of tapes and maximum of hitting times: NOT equal. `meet_not_max` exhibits two tapes that each
  halt and whose meet, ⊥ of `ℕ → Bool`, never does. `det` preserves joins as the lower adjoint of a
  Galois connection into the order dual; lower adjoints preserve joins, not meets.

## Prior art

- Probability: the hitting time of a union of sets is the minimum of the hitting times, located by the
  2026-11-30 probe as arXiv:2307.03618, Prop. 4.1.
- Formal: `raceᵈ : Delayed A m → Delayed A n → Delayed A (min m n)` in clayrat/guarded-cm,
  `src/Guarded/Partial/Delayed.agda` (guarded cubical Agda, finite indices, no tape side), located by
  GitHub code search on 2026-11-30.
- Not located as of 2026-11-30, searched as follows: a corpus grep for `<|>`, `orElse`,
  `Computation.parallel`, `race` and `det_sup`; Mathlib for a `Computation.length` or `Results` lemma
  about `orElse`; LeanExplore.

## Fences

- Nothing here concerns "almost every" tape; that is `toComp_det_halts_ae`.
- `Classical.choice` appears in `endVal_sup`, `one_tape_width_depth` and the control
  `race_is_join_not_meet`; every other statement carries at most `[propext, Quot.sound]`.
