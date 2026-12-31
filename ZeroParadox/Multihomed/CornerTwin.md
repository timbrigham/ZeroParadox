# CornerTwin: the corners of the line and their twin

Ride-along companion to `ZeroParadox/Multihomed/CornerTwin.lean`. On the line with `∞` added, over a field `K`, three maps each exchange two of
the corners `0`, `1`, `∞` and keep the third: `s01`, `s0i`, `s1i`. The question: which sets of three points the three maps carry into
themselves, with each map holding one of the three points still (`Instance`). Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLVIII.

## What is proved

| `K` | Instances |
|---|---|
| `2 ≠ 0` and `3 ≠ 0` (`ℚ`, `ℝ`, `ZMod p` for primes `p ≥ 5`) | exactly two: the corners, and `1/2`, `2`, `-1` (`exactly_two`) |
| `2 = 0` | only the corners (`exactly_one_char_two`) |
| `3 = 0` | only the corners (`exactly_one_char_three`) |

- § I. `s01` holds still only `∞`, and `1/2` when `2 ≠ 0` (`fix01`), so an instance holds `∞` or `1/2`. An instance holding a corner is the
  corners (`corner_closure`); one holding `1/2` contains `2` and `-1` (`half_closure`). When `3 = 0`, `1/2`, `2` and `-1` are one point, and no
  instance holds it (`exactly_one_char_three`).
- § II. `ZMod 2` and `ZMod 3` (`zmod2_one`, `zmod3_one`); the field with nine elements, where `3 = 0`, is a control below.
- § III. Over `ℚ`, the die motion `swapMotion`: landing changes nothing, and a step applies one of the three maps. A point steps to itself
  exactly at the corners and at `1/2`, `2`, `-1` (`self_iff`), and every point also steps to another point (`leaves`). The map `hSwap`,
  `x ↦ (x - 2) / (2x - 1)`, undoes itself (`hSwap_hSwap`), commutes with each of the three maps, and is a strict isomorphism of
  `swapMotion` with itself (`hSwapIso`). It sends `∞`, `0`, `1` to `1/2`, `2`, `-1` (`hSwap_corners`).
- § III, the motion of one map `g`. `hSwap` is a map of `Motion.ofFun g` to itself iff it commutes with `g` (`twin_iff`); it commutes with
  the turn `x ↦ 1 / (1 - x)` (`turn_twin`). A strict isomorphism of `Motion.ofFun g` carries a point `g` holds still to one it holds still
  (`rest_to_rest`), and a point with two different predecessors to one with two (`fanIn_to`). For doubling, squaring and the majority vote
  `x ↦ 3x² - 2x³`, no strict isomorphism sends `0` to `1/2`, `2` or `-1` (`no_twin_dbl`, `no_twin_sq`, `no_twin_vote`). The vote holds `1/2`
  still, so there the second test is used: `0` and `3/2` both step to `0` (`vote_fanIn_zero`), and `1/2` is the only point of `QLine` that
  steps to `1/2` (`vote_pre_half`).

`Statement:` CARRIER. The count depends on the field: two instances over `ℚ` (`exactly_two`), one over `ZMod 3` (`zmod3_one`).

`Statement:` INVARIANT. `hSwap` undoes itself, so reversing it changes nothing: its inverse is itself (`hSwap_hSwap`).

## Controls

- `∞`, `2`, `-1`: each map holds one of them still, and they are not an instance, because `s0i` sends `∞` to `0` (`control`).
- Holding a corner still does not by itself break the exchange: `s1i` holds `0` and `2` still and commutes with `hSwap` (`s1i_rests_and_twins`).
- A second relabeling, `kSwap`, `x ↦ (x + 1) / (2x - 1)`, sends `∞`, `0`, `1` to `1/2`, `-1`, `2` (`kSwap_corners`). It is a strict
  isomorphism of `Motion.ofFun halfStep` with itself, `halfStep` being `x ↦ (2x + 1) / (2x)` (`kSwapIso`), and `hSwap` is not a map of that motion to
  itself (`no_hSwap_twin_halfStep`).
- The hypotheses of `exactly_two` hold over `ℚ`, and `exactly_one_char_three` applies to `GaloisField 3 2`, which has nine elements (the `example`s in § II).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- Which other maps of the line commute with all three maps.
- Any statement of § III over a field other than `ℚ`.

## Sources

Searched 2026-12-31. A null result says nothing about what exists.

- Over `ℂ`, in Lean: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit `e40841e3`,
  `PaperLib/AlgebraicTopology/Sphere/ThricePuncturedSphere/Symmetry.lean`: the six maps permuting `0`, `1`, `∞` as an action of the
  symmetric group on three letters (`anharmonicHom`), the harmonic points `1/2`, `2`, `-1` (`IsHarmonic`), and the points with
  `z² - z + 1 = 0` (`IsEquianharmonic`). Its declarations were read; it was not built.
- G. Ottaviani, "Some Classical Invariants, from Harmonic Quadruples to Triangle Groups", arXiv:2603.03413, Proposition 1.1: the six values of
  a cross-ratio form one orbit, and `{-1, 2, 1/2}` is taken as the definition of a harmonic quadruple.
- The six maps are called the anharmonic group: [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) at commit `38ecd6e1`,
  `TauCeti/Topology/Compactification/OnePoint/CrossRatio/Basic.lean`, and
  [shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology) at commit `32410dd4`,
  `LowDimensionalTopology/Geometry/Mobius/CrossRatio/AnharmonicGroup.lean`. Only search fragments of these two files were read.

Not located as of 2026-12-31: the count over every field, with the cases `2 = 0` and `3 = 0`; a map commuting with all three maps; § III.
Searched as follows: our corpus; the pinned Mathlib; theoremsearch, informal and formal phrasings; GitHub code search; pinned public
repositories; Metamath's `set.mm` and `iset.mm`; Reservoir; LeanExplore, on a local copy; local papers; the open web; and the references
of arXiv:2603.03413.
