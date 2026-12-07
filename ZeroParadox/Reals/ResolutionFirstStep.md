# A first step in the readout: directions, prior art and fences

Ride-along for `ZeroParadox/Reals/ResolutionFirstStep.lean`. The Lean file holds the declarations, the
Engineer's Take and the per-declaration glosses.

**Experimental probe** in the bottom-diagram mapping campaign, not a finalized layer.

## What the file states

- `carrier_vs_readout`: 0 of `NNReal` has no first step (density, `axb1_fails_everywhere_iff_dense`), and 0
  of ℕ has one, `0 ⋖ 1`.
- Two dyadic readouts into ℕ at resolution `2⁻ⁿ`: `obsCeil n x = ⌈x · 2ⁿ⌉₊` and `obsFloor n x = ⌊x · 2ⁿ⌋₊`.
  - Ceiling: monotone (`obsCeil_mono`), onto ℕ (`obsCeil_surjective`), 0 exactly at 0
    (`obsCeil_eq_zero_iff`), and 1 exactly on the band `0 < x`, `x · 2ⁿ ≤ 1` (`obsCeil_eq_one_iff`).
  - Floor: 0 exactly on the band `x · 2ⁿ < 1` (`obsFloor_eq_zero_iff`).
- Refinement: `x ≤ obsCeil n x / 2ⁿ < x + 1/2ⁿ` (`obsCeil_close`), and the tick `1/2ⁿ` tends to 0
  (`tick_tendsto_zero`).
- On the dial (`ZeroParadox/Information/Dial.lean` § IV): under `natZPSemilattice`
  (`ZeroParadox/Multihomed/CategoricalBridge.lean`, join `max`, bottom 0), ZP-A's induced order on ℕ is
  the usual one (`natZP_le_iff`), ⊥ of ℕ has a first step (`nat_botHasFirstStep`), and so the
  `trials p hp` mass of `stepOff` is 0 at `p = 0` and 1 at every `0 < p ≤ 1` (`readout_stepOff_mass`).
  `carrier_readout_stepOff_mass` pairs it with mass 0 at every `p` on `NNReal`. That is the same fact as
  the third conjunct of `two_charts_snap` (`ZeroParadox/Givens.lean`), proved here directly from
  `stepOff_of_not_firstStep`.

## Directions

- The readouts are maps from `NNReal` to ℕ, and nothing maps back. The first step is a theorem about the
  readout's carrier ℕ. It is not a theorem about `NNReal`, where `carrier_vs_readout` denies one.
- Rounding up and rounding down treat ⊥ differently. Under ceiling the reading 0 has a single preimage,
  0 of `NNReal`, and every departure from 0 reads as at least one tick. Under floor a whole band of
  departures reads 0.
- `obsCeil_close` with `tick_tendsto_zero` runs the other way: as the resolution refines, the readings
  over `2ⁿ` converge to `x`, and the tick that carried the first step shrinks to 0.

`Reading:` coarsening makes the first step appear at the readout's tick, and refining dissolves it. These
are two directions of one family of readouts, and no limit object is built. Physics carries an analogous
picture of discreteness that lives in the measuring scale rather than in the object measured. The file
proves only the order and measure facts above, and it does not model a physical measurement.

## Prior art

Searched 2026-12-07, as follows. Our corpus: grep over `ZeroParadox/` for rounding, quantization and dyadic
approximation. `ZeroParadox/Category/RoundingDie.lean` runs floor, ceiling and nearest rounding of ℝ onto ℤ
as die UP legs, and `ZeroParadox/Valuation/RiemannSphere.lean` § IX rounds valuations. Neither reads a
carrier into ℕ at a resolution, and neither connects a readout to `stepOff`. Pinned Mathlib supplies every
rounding fact used (`Nat.ceil_eq_zero`, `Nat.ceil_eq_iff`, `Nat.floor_eq_zero`, `Nat.ceil_lt_add_one`,
`Nat.le_ceil`) and `tendsto_pow_atTop_nhds_zero_of_lt_one`. The individual facts are standard. What is
put together here is the pairing of the readout with the dial. A combined statement of this shape was not
located as of 2026-12-07 under the corpus and Mathlib searches above. GitHub code search was not run for
this file.

## Fences

- One resolution family only, dyadic `2⁻ⁿ` on `NNReal`. Other carriers and the 2-adic readout
  (`toZModPow`) are not treated.
- `natZPSemilattice` and `natZPSemilattice_zpi` (`ZeroParadox/Valuation/SemilatticeInstance.lean`) are
  both instances on ℕ. Every statement here names `natZPSemilattice` explicitly.
- `#print axioms`: `natZP_le_iff` prints `[propext]` and `nat_botHasFirstStep` prints
  `[propext, Quot.sound]`. Every other declaration prints `[propext, Classical.choice, Quot.sound]`. Its
  source is not traced here. The statements mention `NNReal` with Mathlib's floor and ceiling, or `trials`.
