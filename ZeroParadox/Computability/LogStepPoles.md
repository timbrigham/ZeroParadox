# One `log ω` step in the execution chart: directions, prior art and fences

Ride-along for `ZeroParadox/Computability/LogStepPoles.lean`. It reads one step of `Ordinal.log ω`
through `ZeroParadox/Computability/ExecutionPoles.lean` § I, using the fixed points and basins of
`ZeroParadox/Ordinal/CnfLogFibres.lean` § V.

## What the file states

- `logStep α := some (log ω α)`, a total step function `Ordinal → Option Ordinal`.
- `logStep_stays_iff` and `logStep_departs_iff`: through `stays_iff_extremal` and
  `departs_iff_steps_onward`, the staying configurations (absorbing states) are 0 of `Ordinal` and
  the epsilon numbers (`log_fixed_iff`), and every other ordinal departs. `logStep` never halts, so
  its staying face is looping in place (the `example` after them).
- `reaches_some_iff`: under a total step `some ∘ g`, `Reaches a b` is `∃ n, g^[n] a = b`. Footprint
  `[propext, Quot.sound]`, no choice.
- `logStep_reaches_iff`: for a staying `e` and `α ≥ e`, `α` reaches `e` exactly when
  `α < nfp (ω^·) (succ e)`, the basin of attraction `basin_iff` in `Reaches` form. At the floor 0,
  ⊥ of `Ordinal`, the bound is ε₀; at the floor ε₀, ⊥ of `Set.Ici ε₀`, it is ε₁
  (`ZeroParadox/Ordinal/CnfLogFibres.lean` § V).
- `logStep'` returns `none` at 0. `logStep'_stays_iff`: the staying set is unchanged. At 0 of
  `Ordinal` `logStep'` halts and `logStep` loops (the last `example`), so which staying face 0
  shows is a choice of representation, Mathlib's `log ω 0 = 0`; the epsilon numbers loop under both.

## Directions

- `logStep_stays_iff`, `logStep_departs_iff`, `reaches_some_iff`, `logStep_reaches_iff` and
  `logStep'_stays_iff` are both directions. `logStep_reaches_iff` needs `e ≤ α`.
- Under a function every configuration has one successor; many pre-steps
  (`log_fibre_infinite`) is non-injectivity, not non-determinism.

## Prior art

- `reaches_some_iff` is the total special case of `reflTransGen_iff_iterStep` in
  DiagonaLean/DiagonaLean@a1ff4575 (`DiagonaLean/Foundations/Computability/Reaches.lean`), stated
  for a partial step through `Option.bind` iterates; source read, not run. Adjacent, from code-search
  snippets only: `reaches_of_iterate_eq_some` in facebookresearch/atlas-lean@4b4f49a4, a private
  `reaches_iff_exists_iterate` in google-deepmind/cryptids@bcd402e3, and `transGen_iff_exists_iterate`
  in linglib-community/linglib@094d2b14. An iterate form of `Reaches` in the pinned Mathlib was not
  located as of 2026-12-01, searched as follows: the declaration list of
  `Mathlib/Computability/StateTransition.lean`, a grep of `Mathlib` for `ReflTransGen` beside `^[`,
  and `exact?` on `reaches_some_iff` (no proof found).

## Fences

- Only `reaches_some_iff` is choice-free; every other footprint is `[propext, Classical.choice,
  Quot.sound]`, inherited from Mathlib's `Ordinal`.
- `CnfLogFibres` does not import `ExecutionPoles`; this file joins them.
