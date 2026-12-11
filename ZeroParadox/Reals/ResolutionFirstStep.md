# A first step in the readout: directions, prior art and fences

Ride-along for `ZeroParadox/Reals/ResolutionFirstStep.lean`. The Lean file holds the declarations, the
Engineer's Take and the per-declaration glosses.

**Experimental probe** in the bottom-diagram mapping campaign, not a finalized layer.

## What the file states

- `carrier_vs_readout`: 0 of `NNReal` has no first step (`NNReal` is densely ordered,
  `axb1_fails_everywhere_iff_dense`), and 0 of ℕ has one, `0 ⋖ 1`.
- Two dyadic quantizers into ℕ at resolution `2⁻ⁿ` (the "readouts", in ZP shorthand):
  `obsCeil n x = ⌈x · 2ⁿ⌉₊` and `obsFloor n x = ⌊x · 2ⁿ⌋₊`.
  - Ceiling: monotone (`obsCeil_mono`), onto ℕ (`obsCeil_surjective`), 0 exactly at 0
    (`obsCeil_eq_zero_iff`), and 1 exactly on the band `0 < x`, `x · 2ⁿ ≤ 1` (`obsCeil_eq_one_iff`).
  - Floor: 0 exactly on the band `x · 2ⁿ < 1` (`obsFloor_eq_zero_iff`).
- Refinement: `x ≤ obsCeil n x / 2ⁿ < x + 1/2ⁿ` (`obsCeil_close`), and the tick `1/2ⁿ` tends to 0
  (`tick_tendsto_zero`).
- On the dial (`ZeroParadox/Information/Dial.lean` § IV): under `natZPSemilattice`
  (`ZeroParadox/Multihomed/CategoricalBridge.lean`, join `max`, least element 0), ZP-A's induced order on ℕ
  is the usual one (`natZP_le_iff`), and ⊥ of ℕ has a first step (`nat_botHasFirstStep`). So the
  `trials p hp` mass of `stepOff` is 0 at `p = 0` and 1 at every `0 < p ≤ 1` (`readout_stepOff_mass`).
  `carrier_readout_stepOff_mass` pairs it with mass 0 at every `p` on `NNReal`. That is the same fact as
  the third conjunct of `two_charts_snap` (`ZeroParadox/Givens.lean`), proved here directly from
  `stepOff_of_not_firstStep`.

## Directions

- The readouts are maps from `NNReal` to ℕ. A map back exists: `k ↦ k / 2ⁿ` is a right inverse of
  `obsCeil n` (it is the witness in the proof of `obsCeil_surjective`). It does not carry the first step
  back, because `NNReal` has no cover above 0 (`carrier_vs_readout`). The first step is a theorem about the
  readout's carrier ℕ, not about `NNReal`.
- Rounding up and rounding down treat 0 of `NNReal` differently. Under ceiling the reading 0 has a single
  preimage, 0 of `NNReal`, and every departure from 0 reads as at least one tick. Under floor a whole band
  of departures reads 0.
- `obsCeil_close` with `tick_tendsto_zero` runs the other way: as the resolution refines, the tick shrinks
  to 0 in `NNReal` units. The readings over `2ⁿ` then converge to `x` by squeezing. That convergence is not
  stated as a declaration here.

`Reading:` coarsening makes the first step appear at the readout's tick. Refining shrinks the tick, in
`NNReal` units, to 0. At every resolution the readout's carrier ℕ keeps its first step, and no limit
object is built.

## Prior art

Searched 2026-12-07, as follows.

- Our corpus: grep over `ZeroParadox/` for rounding, quantization and dyadic approximation.
  - `ZeroParadox/Category/RoundingDie.lean` runs floor, ceiling and nearest rounding of ℝ onto ℤ as die
    UP legs.
  - `ZeroParadox/Valuation/RiemannSphere.lean` § IX rounds valuations.
  - Neither reads a carrier into ℕ at a resolution, and neither connects a readout to `stepOff`.
- Pinned Mathlib supplies the rounding and limit facts used: `Nat.ceil_mono`, `Nat.ceil_eq_zero`,
  `Nat.ceil_natCast`, `Nat.ceil_eq_iff`, `Nat.floor_eq_zero`, `Nat.le_ceil`, `Nat.ceil_lt_add_one` and
  `tendsto_pow_atTop_nhds_zero_of_lt_one`. The individual facts are standard.
- The prior-art gate of 2026-12-07 searched further:
  - theoremsearch: three phrasings, on the ceiling being 0 exactly at 0, on quantization making a dense
    set discrete, and on a monotone surjection onto ℕ creating a covering pair;
  - LeanExplore: two phrasings;
  - the Reservoir package index, query `quantization`;
  - GitHub code search, 2026-12-07: in Lean, `"Nat.ceil" "2 ^ n" NNReal resolution` (26 hits) and
    `CovBy quantization ceil` (1 hit); in Agda, Coq and Isabelle, no hits. GitHub returned each of
    these result lists as complete (`incomplete_results: false`); that says the index answered in
    full, not that no formalization exists outside what the queries match.
- Adjacent, not governing: `ProbabilityTheory.dyadicFloorEuc` in `google-deepmind/formal-papers` at
  d081ab71, `PaperLib/Probability/StochasticProcess/MeasurableField.lean`, rounds each coordinate of a
  point of Euclidean space down at resolution `2⁻ⁿ`. It does not pair the rounding with a first step or
  with `stepOff`.

What is put together here is the pairing of the readout with the dial. A combined statement of this shape
was not located as of 2026-12-07 in any of those searches.

## Fences

- One resolution family only, dyadic `2⁻ⁿ` on `NNReal`. Other carriers and the 2-adic readout
  (`toZModPow`) are not treated.
- `natZPSemilattice` (`ZeroParadox/Multihomed/CategoricalBridge.lean`) and `natZPSemilattice_zpi`
  (`ZeroParadox/Valuation/SemilatticeInstance.lean`) are both instances on ℕ. Every statement here about ℕ's ZP-A structure names `natZPSemilattice`
  explicitly.
- `#print axioms`:
  - `natZP_le_iff` prints `[propext]`;
  - `nat_botHasFirstStep` prints `[propext, Quot.sound]`;
  - every other declaration prints `[propext, Classical.choice, Quot.sound]`.

  Where `Classical.choice` enters was not traced.
