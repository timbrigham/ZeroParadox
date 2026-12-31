# CornerTwin: the corners of the line and their twin

Ride-along companion to `ZeroParadox/Multihomed/CornerTwin.lean`. On the projective line over a field `K` (the line with a point `∞`
added), three maps each exchange two of the corners `0`, `1`, `∞` and fix the third: `s01`, `s0i`, `s1i`. The group they generate is the
anharmonic group (Sources). The question: which sets of three points the three maps carry into themselves, with each map fixing one of the
three points (`Instance`). The answer pairs the corners with the harmonic points `1/2`, `2`, `-1`, called here their twin. Curated results
are indexed in `ZeroParadox/DieCannotBe.lean` § XLVIII.

## What is proved

| `K` | Instances |
|---|---|
| `2 ≠ 0` and `3 ≠ 0` (`ℚ`, `ℝ`, `ZMod p` for primes `p ≥ 5`) | exactly two: the corners, and the harmonic points (`exactly_two`) |
| `2 = 0` | only the corners (`exactly_one_char_two`) |
| `3 = 0` | only the corners (`exactly_one_char_three`) |

- § I. Every point `s01` fixes is `∞`, or `1/2` with `2 ≠ 0` (`fix01`), so an instance contains `∞` or `1/2` (`classify`). An instance
  containing a corner is the corners (`corner_closure`); when `2 ≠ 0`, one containing `1/2` contains `2` and `-1` (`half_closure`). When
  `3 = 0`, `1/2`, `2` and `-1` are one point, and no instance contains it (`exactly_one_char_three`).
- § II. `ZMod 2` and `ZMod 3` (`zmod2_one`, `zmod3_one`). The `example`s there: the hypotheses of `exactly_two` hold over `ℚ`, over `ℝ`, and
  over `ZMod p` for every prime `p ≥ 5`; the corners and the harmonic points are different sets in every field; and
  `exactly_one_char_three` applies to `GaloisField 3 2`, which has nine elements.
- § III. A die motion (`Motion`, `ZeroParadox/Die.lean`) is a set of states with a step relation, saying which states a state can move to,
  and a landing operation, a partial map sending a state to where it settles and leaving a settled state where it is. Over `ℚ`, `swapMotion` is the die motion whose landing is the identity and whose
  step applies one of the three maps. A point steps to itself exactly at the corners and at the harmonic points (`self_iff`), and every point
  also steps to another point (`leaves`). The map `hSwap`, `x ↦ (x - 2) / (2x - 1)`, is its own inverse (`hSwap_hSwap`), commutes with each
  of the three maps (`hSwap_s01`, `hSwap_s0i`, `hSwap_s1i`), and is a strict isomorphism of `swapMotion` with itself (`hSwapIso`).
- § III, the motion of one map `g`. `hSwap` is a map of `Motion.ofFun g` to itself iff it commutes with `g` (`twin_iff`, an instance of
  `Motion.semiconj_iff_exists_hom`); it commutes with the turn `x ↦ 1 / (1 - x)` (`turn_twin`). A strict isomorphism of `Motion.ofFun g`
  carries a point `g` fixes to one it fixes (`rest_to_rest`), and a point with two different predecessors to one with two (`fanIn_to`). For
  doubling, squaring and the majority vote `x ↦ 3x² - 2x³`, no strict isomorphism sends `0` to `1/2`, `2` or `-1` (`no_twin_dbl`,
  `no_twin_sq`, `no_twin_vote`). The vote fixes `1/2`, so there the second test is used: `0` and `3/2` both step to `0`
  (`vote_fanIn_zero`), and `1/2` is the only point of `QLine` that steps to `1/2` (`vote_pre_half`).

`Reading:` CARRIER. The count depends on the field: two instances over `ℚ` (`exactly_two`), one over `ZMod 3` (`zmod3_one`).

`Statement:` INVARIANT. `hSwap` is its own inverse, so running it backwards is running it forwards (`hSwap_hSwap`).

`Statement:` INVERSION. `hSwap` exchanges the two instances over `ℚ`: it sends `∞`, `0`, `1` to `1/2`, `2`, `-1` (`hSwap_corners`), and,
being its own inverse, sends them back.

## Controls

- `∞`, `2`, `-1`: each map fixes one of them (the `example` after `control`), and they are not an instance, because `s0i` sends `∞` to `0`
  (`control`).
- Fixing a corner does not by itself break the exchange: `s1i` fixes `0` and `2` and commutes with `hSwap` (`s1i_rests_and_twins`).
- A second relabeling, `kSwap`, `x ↦ (x + 1) / (2x - 1)`, sends `∞`, `0`, `1` to `1/2`, `-1`, `2` (`kSwap_corners`). It is a strict
  isomorphism of `Motion.ofFun halfStep` with itself, `halfStep` being `x ↦ (2x + 1) / (2x)` (`kSwapIso`), and `hSwap` is not a map of that
  motion to itself (`no_hSwap_twin_halfStep`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- Which other maps of the projective line commute with all three maps.
- `swapMotion`, `hSwap` and the three obstructions over a field other than `ℚ`. `twin_iff`, `rest_to_rest` and `fanIn_to` do not use the
  field: their general forms are `Motion.semiconj_iff_exists_hom` and `Motion.LaxHom.fanIn` in `ZeroParadox/Die.lean`, and, for
  `rest_to_rest`, the `example` after it.

## Sources

Searched 2026-12-31. A null result says nothing about what exists.

The classification is an instance of the classical orbit structure of the anharmonic group, not the other way round. What this file adds is
a Lean proof in every characteristic, `2 = 0` and `3 = 0` included; the packaging as the role `Instance`; and § III.

- A. W. Bluher, "Explicit Artin maps into PGL2", Expositiones Mathematicae 40(1) (2022), arXiv:1906.08944, § 8, the paragraph before Lemma
  8.1. For the group generated by `x ↦ 1 - 1/x` and `x ↦ 1/x` acting on the projective line over an algebraic closure, it lists the short
  orbits in every characteristic: `{∞, 1, 0}`, `{-1, 2, 1/2}` and `{-ω, -ω²}` with `ω² + ω + 1 = 0` when the characteristic is not 2 or 3;
  `{∞, 0, 1}` and `{-ω, -ω²}` when it is 2; `{∞, 0, 1}` and `{-1}` when it is 3. A paper proof.
- In Lean, over any field: [AxiomMath/RamanujanPetersson](https://github.com/AxiomMath/RamanujanPetersson) at commit `a5392344`,
  `RamanujanPetersson/EllipticCurve/Supersingular/LegendreJ.lean`, on `K` with `0` and `1` removed: the orbit of a point under the
  anharmonic group (`legendreOrbit`); the orbit of `-1`, of `2` and of `1/2` is `{-1, 2, 1/2}` when `2 ≠ 0` (`legendreOrbit_neg_one`,
  `legendreOrbit_two`, `legendreOrbit_two_inv`), with three elements when also `3 ≠ 0` (`card_neg_one_two_inv`); and, when `2 ≠ 0` and
  `3 ≠ 0`, the size of an orbit times an automorphism index is 6 (`card_orbit_mul_jAutIndex`). Read at that commit; not built.
- In Lean, over any field: [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) at commit `38ecd6e1`,
  `TauCeti/Topology/Compactification/OnePoint/CrossRatio/Basic.lean`, on the projective line `OnePoint K`: the cross ratio, and the action
  of the transpositions of four points on it through `t ↦ 1 - t`, `t ↦ t / (t - 1)` and `t ↦ t⁻¹`, which it calls the anharmonic group
  (`crossRatio_swap_first_second` and its five companions). Read at that commit; not built.
- In Lean, over `ℂ`: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit `e40841e3`,
  `PaperLib/AlgebraicTopology/Sphere/ThricePuncturedSphere/Symmetry.lean`: an action of the symmetric group on three letters on `ℂ` with
  `0` and `1` removed, one Möbius map for each permutation of the punctures `0`, `1`, `∞` (`anharmonicHom`), the harmonic points `1/2`,
  `2`, `-1` (`IsHarmonic`), and the points with `z² - z + 1 = 0` (`IsEquianharmonic`). Its declarations were read; it was not built.
- G. Ottaviani, "Some Classical Invariants, from Harmonic Quadruples to Triangle Groups", arXiv:2603.03413, Proposition 1.1: after
  permuting four distinct points, their cross-ratio takes six distinct values unless it lies in `{-1, 2, 1/2}`, which can be taken as the
  definition of a harmonic quadruple, or in `{e^(iπ/3), e^(-iπ/3)}`, the equianharmonic case.
- The name anharmonic group is also used in
  [shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology) at commit `32410dd4`,
  `LowDimensionalTopology/Geometry/Mobius/CrossRatio/AnharmonicGroup.lean`. Only search fragments of this file were read.

Not located as of 2026-12-31: a source naming a map that commutes with all three maps; the material of § III. Searched as follows: our
corpus; the pinned Mathlib; theoremsearch, informal and formal phrasings; GitHub code search; pinned public repositories; Metamath's
`set.mm` and `iset.mm`; Reservoir; LeanExplore, on a local copy; local papers; the open web; and the references of arXiv:2603.03413.
