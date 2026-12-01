# The rounded 2-adic norm is minus the valuation: prior art, directions and fences

Ride-along for `ZeroParadox/Information/RoundedNorm.lean`. `log2WithBot`
(`ZeroParadox/Information/Dial.lean`) rounds a positive real down to its base-2 logarithm,
`Int.log 2`, and sends everything else to ⊥ of `WithBot ℤ`.

## What the file states, and its neighbour in `Dial.lean`

- `ZeroParadox/Information/Dial.lean` § XV states the NONZERO points: `z2_log2_norm` and
  `q2_log2_norm` (`Int.log 2 ‖x‖` is minus the valuation), `log2_e2_toDual_coe`.
- This file states the TOTAL form. `negENat` sends ⊤ of `ℕ∞` to ⊥ of `WithBot ℤ` and `n` to `-n`;
  `log2WithBot_norm_eq` gives `log2WithBot ‖x‖ = negENat (q2Val x)` for every `x : ℤ_[2]`, 0 of ℤ_[2]
  included, where both sides are ⊥ of `WithBot ℤ`. The proof goes through `normN2_eq_e2_q2Val` and
  `log2WithBot_e2`.
- `range_log2WithBot_norm`: the values over ℤ_[2] are exactly `Iic 0` in `WithBot ℤ`.
- `log2_norm_eq_log_mulValuation`: the same on nonzero points of ℚ_[2] in Mathlib's multiplicative
  framing, from `Padic.norm_eq_zpow_log_mulValuation`.
- On the 2-adic norm image `N2`, the rounding is strictly monotone (`log2WithBot_strictMono_N2`), and
  at every nonzero point `2 ^ Int.log 2 y = y` and `Int.log 2 y = Int.clog 2 y` (`n2_rung_slot`).

## Directions

- `log2WithBot_norm_eq` is an equation, both directions.
- `n2_rung_slot` says rounding down and then raising 2 to the result returns the input exactly at
  every point of `N2` other than ⊥ of `N2` (0 of `ℝ≥0`); at ⊥ of `N2` it does not, since a power of 2
  is never 0. Each statement has its own control on ℝ: `real_rung_slot_fails` (at 3 / 2) kills both
  equations of `n2_rung_slot`, and `real_log2WithBot_not_injective` (1 against 3 / 2) shows
  `log2WithBot` is not injective on the positive reals, the control for `log2WithBot_strictMono_N2`.

## Prior art

- Textbook form: `|x|_p = p ^ (-v_p x)`, with `v_p 0 = ∞`.
- Mathlib: `Padic.norm_eq_zpow_log_mulValuation`, `PadicInt.norm_eq_zpow_neg_valuation`,
  `Int.log_zpow`, `Int.clog_zpow`, `Int.zpowLogGi`.
- A Mathlib lemma stating `Int.log p ‖x‖ = -valuation x` was not located as of 2026-11-30, searched
  as follows: grep of the pinned Mathlib `Padics` and `Data/Int/Log.lean`; GitHub code search for
  `"Int.log" padicNorm` and `"Int.log" valuation PadicInt` in Lean; theoremsearch, three phrasings,
  one formal; LeanExplore.

## Fences

- Nothing here touches the gap count of `ZeroParadox/Information/Dial.lean` §§ XIII and XV.
- Every footprint is `[propext, Classical.choice, Quot.sound]`, and `negENat` already carries it.
