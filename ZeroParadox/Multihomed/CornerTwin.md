# CornerTwin: the corners of the line and their twin

Ride-along companion to `ZeroParadox/Multihomed/CornerTwin.lean`. On the projective line over a field `K` (the line with a point `∞`
added), three maps each exchange two of the corners `0`, `1`, `∞` and fix the third: `s01`, `s0i`, `s1i`. TauCeti and RamanujanPetersson
call the group they generate the anharmonic group, and Bluher calls it the dihedral group of order 6 (Sources). The question: which sets of
three points the three maps carry into themselves, with each map fixing one of the three points (`Instance`). When `2 ≠ 0` and `3 ≠ 0` there
are two such sets, the corners and the harmonic points `1/2`, `2`, `-1`, called here their twin (`exactly_two`); when `2 = 0` or `3 = 0`
the corners are the only one (`exactly_one_char_two`, `exactly_one_char_three`). The maps `x ↦ 1 - x` and `x ↦ 1 / x` are
enough to test a set of three points in every field (`instance_iff_closed_two`); one of the three is enough iff `0` and `1` are the
only elements of `K` (`closed_s01_iff`, `closed_s0i_iff`,
`closed_s1i_iff`). Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLVIII.

## What is proved

| `K` | Instances |
|---|---|
| `2 ≠ 0` and `3 ≠ 0` (`ℚ`, `ℝ`, `ZMod p` for primes `p ≥ 5`) | exactly two: the corners, and the harmonic points (`exactly_two`) |
| `2 = 0` | only the corners (`exactly_one_char_two`) |
| `3 = 0` | only the corners (`exactly_one_char_three`) |

- § I. Every point `s01` fixes is `∞`, or `1/2` with `2 ≠ 0` (`fix01`), so an instance contains `∞` or `1/2` (`classify`). An instance
  containing a corner is the corners (`corner_closure`); when `2 ≠ 0`, one containing `1/2` contains `2` and `-1` (`half_closure`). When
  `3 = 0`, `1/2`, `2` and `-1` are one point, and no instance contains it (`exactly_one_char_three`). The three fixed-point fields of
  `Instance` follow from the three-point and closure fields (`instance_iff_closed`, through `Equiv.Perm.exists_fixed_point_of_prime` in the
  pinned Mathlib), and for the two-point set `{0, 1}` over `ℚ` closure under `s01` holds and `s01` fixes neither point (the CONTROL `example` in § II).
  Two swaps are enough: `s1i` is `s0i`, then `s01`, then `s0i` (`s1i_eq`), so a set of three points that `s01` and `s0i` carry into
  itself is an instance (`instance_iff_closed_two`), and any map commuting with those two commutes with the third (`commutes_iff_two`).
  One swap is enough iff `0` and `1` are the only elements of `K`: for each of the three, "every set of three points that the swap
  carries into itself is an instance" holds iff every `x` in `K` is `0` or `1` (`closed_s01_iff`, `closed_s0i_iff`, `closed_s1i_iff`).
  All three are cases of `closed_one_iff`, for any involution of the line, Möbius or not, that exchanges two corners and fixes a corner. If `K` has a third
  element `x`, a failing set is the two exchanged corners with `x` when the swap fixes `x`, and the fixed corner with `x` and its image when
  it does not. So over `ℚ` no swap alone is enough; two CONTROL `example`s in § II give sets for `s01` and for `s0i`.
- § II. `ZMod 2` and `ZMod 3` (`zmod2_one`, `zmod3_one`). The `example`s there: the instances are exactly `corners` and `trio` over `ℚ`, over
  `ℝ`, and over `ZMod p` for every prime `p ≥ 5`; the Lean sets `corners` and `trio` differ in every field, since `∞` is in one and not the
  other (`trio` is written with `2⁻¹`, `2`, `-1`, three points when `2 ≠ 0` and `3 ≠ 0` by `card_trio`); and
  `exactly_one_char_three` applies to `GaloisField 3 2`, which has nine elements.
- § III. A die motion (`Motion`, `ZeroParadox/Die.lean`) is a set of states with a step relation, saying which states a state can move to,
  and a landing operation, a partial map sending a state to where it settles and leaving a settled state where it is. Over `ℚ`,
  `swapMotion` is the die motion whose landing is the identity and whose step applies one of the three maps. A point steps to itself exactly at the corners and at the harmonic points (`self_iff`), and every point
  also steps to another point (`leaves`). The map `hSwap`, `x ↦ (x - 2) / (2x - 1)`, is its own inverse (`hSwap_hSwap`), commutes with each
  of the three maps (`hSwap_s01`, `hSwap_s0i`, `hSwap_s1i`), and is a strict isomorphism of `swapMotion` with itself (`hSwapIso`).
- § III, the motion of one map `g`. `hSwap` is a map of `Motion.ofFun g` to itself iff it commutes with `g` (`twin_iff`, an instance of
  `Motion.semiconj_iff_exists_hom`); it commutes with the turn `x ↦ 1 / (1 - x)` (`turn_twin`). A strict isomorphism of `Motion.ofFun g`
  carries a point `g` fixes to one it fixes (`rest_to_rest`), and a point with two different predecessors to one with two (`fanIn_to`). For
  doubling, squaring and the majority vote `x ↦ 3x² - 2x³`, no strict isomorphism sends `0` to `1/2`, `2` or `-1` (`no_twin_dbl`,
  `no_twin_sq`, `no_twin_vote`). For doubling and squaring the first test is enough: `0` is fixed and each of the three points moves. That
  test holds for any map of the motion, one-to-one or not, so the conclusion does too (the `example` after `no_twin_sq`). The vote fixes
  `1/2`, so there the second test is used, and it needs the map one-to-one: `0` and `3/2` both step to `0` (`vote_fanIn_zero`), and `1/2`
  is the only point of `QLine` that steps to `1/2` (`vote_pre_half`). A map of the vote motion that is not one-to-one can send `0` to a
  harmonic point: the constant map at `1/2` does (the CONTROL `example` after `no_twin_vote`).

`Statement:` CARRIER. The count depends on the field: two instances over `ℚ` (the § II `example` that the instances over `ℚ` are exactly
`corners` and `trio`, and the § II `example` that these two sets differ in every field), one over `ZMod 3` (`zmod3_one`).

`Statement:` INVARIANT. `hSwap` is its own inverse, so running it backwards is running it forwards (`hSwap_hSwap`).

`Statement:` INVERSION. `hSwap` exchanges the two instances over `ℚ`: the image of `corners` under it is `trio`, and the image of `trio` is
`corners` (the `example` on `Finset.image` after `hSwap_corners`).

## Controls

- `∞`, `2`, `-1`: each map fixes one of them (the `example` after `control`), and they are not an instance, because `s0i` sends `∞` to `0`
  (`control`).
- Fixing a corner does not by itself break the exchange: `s1i` fixes `0` and `2` and commutes with `hSwap` (`s1i_rests_and_twins`), and the
  strict isomorphism `twinIso s1i hSwap_s1i` of the motion of `s1i` sends `0` to `2` (the `example` after `s1i_rests_and_twins`).
- A second relabeling, `kSwap`, `x ↦ (x + 1) / (2x - 1)`, sends `∞`, `0`, `1` to `1/2`, `-1`, `2` (`kSwap_corners`). It is a strict
  isomorphism of `Motion.ofFun halfStep` with itself, `halfStep` being `x ↦ (2x + 1) / (2x)` (`kSwapIso`), and `hSwap` is not a map of that
  motion to itself (`no_hSwap_twin_halfStep`).
- One swap (§ II). In `ZMod 2`, `s01` is enough (the `example` applying `closed_s01_iff`). The CONTROL `example`s beside it:
  - without three points it fails: in `ZMod 2` the empty set is carried into itself and is not an instance;
  - in `ZMod 3` none of the three swaps alone is enough;
  - `2 = 0` is not the condition: in the field with four elements (`GaloisField 2 2`), `s01` alone is not enough;
  - `closed_one_iff` without the fixed corner: over `ZMod 3`, the involution exchanging `∞` with `0` and `1` with `2` carries no set of
    three points into itself, so the first condition holds and the second fails;
  - `closed_one_iff` without the involution: over `ZMod 3`, the map fixing `∞` and sending `0` to `1`, `1` to `∞` and `2` to `0` carries no
    set of three points into itself but the corners, with the same outcome.

Which Möbius maps commute with all three maps is proved in `ZeroParadox/Multihomed/CornerCentralizer.lean`: the identity and `hSwap`
over `ℚ` (`centralizer_rat`), and inside the group the swaps generate, the identity alone (`center_anharmonic`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- Which maps of the projective line, of any kind, commute with all three maps. Among Möbius maps the answer is proved in
  `ZeroParadox/Multihomed/CornerCentralizer.lean` (Controls, above). Over `ℚ`, some maps that are not Möbius maps also commute with all
  three (`patch_commutes`, `patch_not_mob` in the same file), and no classification of them is proved.
- `swapMotion` and the three obstructions over a field other than `ℚ`. The formula of `hSwap` is given over any field with `3 ≠ 0` by
  `halfTurn` in `ZeroParadox/Multihomed/CornerCentralizer.lean`; over `ℚ` the two are equal (`halfTurn_eq_hSwap`). `twin_iff`,
  `rest_to_rest` and `fanIn_to` do not use the field: their general forms are `Motion.semiconj_iff_exists_hom` and `Motion.LaxHom.fanIn`
  in `ZeroParadox/Die.lean`, and, for `rest_to_rest`, the `example` after it.

## Sources

Searched 2026-12-31, and 2027-01-01 for the one-swap test. A null result says nothing about what exists.

The classification is an instance of the classical orbit structure of the anharmonic group, not the other way round. In Lean,
RamanujanPetersson's `LegendreJ.lean` (below) has the orbit `{-1, 2, 1/2}` over any field with `2 ≠ 0`; that file, read whole, has no
classification of the three-point sets the group carries into themselves, and so in particular none in the cases `2 = 0` or `3 = 0`.
Not located as of 2026-12-31: a Lean proof of that classification, with the cases `2 = 0` and `3 = 0`. Searched as follows: our corpus; the
local papers library; the pinned public repositories; theoremsearch; GitHub code search for Lean, Coq, Isabelle and
Agda; LeanExplore, on a local copy with data of 2026-07-14; GigaLean, by fragments of declaration names, on its index built 2026-12-30;
the open web; and RamanujanPetersson and TauCeti, read at the commits below.

- A. W. Bluher, "Explicit Artin maps into PGL2", Expositiones Mathematicae 40(1) (2022), arXiv:1906.08944, § 8, the paragraph before Lemma
  8.1. For the group generated by `x ↦ 1 - 1/x` and `x ↦ 1/x`, which § 8 calls the dihedral group of order 6, acting on the projective line
  over an algebraic closure, it lists the short
  orbits in every characteristic: `{∞, 1, 0}`, `{-1, 2, 1/2}` and `{-ω, -ω²}` with `ω² + ω + 1 = 0` when the characteristic is not 2 or 3;
  `{∞, 0, 1}` and `{-ω, -ω²}` when it is 2; `{∞, 0, 1}` and `{-1}` when it is 3. A paper proof.
- In Lean, over any field: [AxiomMath/RamanujanPetersson](https://github.com/AxiomMath/RamanujanPetersson) at commit `a5392344`,
  `RamanujanPetersson/EllipticCurve/Supersingular/LegendreJ.lean`, on `K` itself, without `∞`: `legendreOrbit l`, defined for every `l`
  in `K`, is the six-term set `{l, 1 - l, l⁻¹, (1 - l)⁻¹, l / (l - 1), (l - 1) / l}`, which the file calls the orbit of `l` under the
  anharmonic group; the orbit of `-1`, of `2` and of `1/2` is `{-1, 2, 1/2}` when `2 ≠ 0` (`legendreOrbit_neg_one`, `legendreOrbit_two`,
  `legendreOrbit_two_inv`), with three elements when also `3 ≠ 0` (`card_neg_one_two_inv`); and, when `2 ≠ 0`, `3 ≠ 0` and `l` is neither
  `0` nor `1`, the size of the orbit of `l` times an automorphism index is 6 (`card_orbit_mul_jAutIndex`). Closure under two of the maps
  is the hypothesis of `legendreOrbit_filter`: from it, when `2 ≠ 0`, a finite set without `0` and `1` that `l ↦ 1 - l` and `l ↦ l⁻¹` carry
  into itself contains the orbit of each of its points. Read at that commit; not built.
- In Lean, over any field: [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) at commit `38ecd6e1`,
  `TauCeti/Topology/Compactification/OnePoint/CrossRatio/Basic.lean`, on the projective line `OnePoint K`: the cross ratio, and the action
  of the transpositions of four points on it through `t ↦ 1 - t`, `t ↦ t / (t - 1)` and `t ↦ t⁻¹`, which it calls the anharmonic group
  (`crossRatio_swap_first_second` and its five companions). Read at that commit; not built.
- In Lean, the identity behind `s1i_eq`: TauCeti at commit `0670fb52`, `TauCeti/AlgebraicGeometry/ModularCurve/LegendreLine.lean`, over
  any commutative ring, on the coordinate ring of the Legendre line, where `l` and `l - 1` are invertible. `l ↦ 1 - l` and `l ↦ 1 / l`
  composed as first, second, first and as second, first, second give the same map (`oneSubAut_mul_invAut_mul_oneSubAut`), which its
  docstring gives as `l ↦ l / (l - 1)`, and the group the two generate consists of the six substitutions (`mem_anharmonicGroup_iff`).
  Read at that commit; not built. `s1i_eq` is the second form on the whole projective line over a field, with the corners included. At the
  same commit, `TauCeti/AlgebraicTopology/ThricePuncturedSphere/Anharmonic.lean` has it over `ℂ` without `0` and `1`, with `z ↦ 1 / z`
  as the composite of the other two (`mob01_mob1Inf_mob01`, `mob1Inf_mob01_mob1Inf`).
- In Lean, the same identity over any field without `0` and `1`: [nickgou-nuke/info-geometry-lean](https://github.com/nickgou-nuke/info-geometry-lean)
  at commit `73513a3e`, `lean/InfoGeometry/Geometry/AnharmonicField.lean`: `z ↦ 1 - z` and `z ↦ z⁻¹` composed as first, second, first and as
  second, first, second agree (`exchange_inversion_exchange`), and the third transposition is `z ↦ z / (z - 1)`
  (`axisAction_swap_zero_one_val`). Read at that commit; not built.
- In Lean, over `ℂ`: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit `e40841e3`,
  `PaperLib/AlgebraicTopology/Sphere/ThricePuncturedSphere/Symmetry.lean`: an action of the symmetric group on three letters on `ℂ` with
  `0` and `1` removed, one Möbius map for each permutation of the punctures `0`, `1`, `∞` (`anharmonicHom`), the harmonic points `1/2`,
  `2`, `-1` (`IsHarmonic`), and the points with `z² - z + 1 = 0` (`IsEquianharmonic`); the orbit of a point has three elements exactly
  when the point is harmonic (`card_orbit_eq_three_iff`). Its declarations were read; it was not built.
- G. Ottaviani, "Some Classical Invariants, from Harmonic Quadruples to Triangle Groups", arXiv:2603.03413, Proposition 1.1: after
  permuting four distinct points, their cross-ratio takes six distinct values unless it lies in `{-1, 2, 1/2}`, which can be taken as the
  definition of a harmonic quadruple, or in `{e^(iπ/3), e^(-iπ/3)}`, the equianharmonic case.
- The name anharmonic group is also used in
  [shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology) at commit `32410dd4`,
  `LowDimensionalTopology/Geometry/Mobius/CrossRatio/AnharmonicGroup.lean`, over `ℂ`: the Möbius maps carrying `{0, 1, ∞}` to itself
  form a group isomorphic to the permutations of three letters (`zeroOneInftyEquivPermThree`). Read at that commit; not built.

The one-swap test (`closed_one_iff` and its three cases) is elementary. Three related facts are known; the proof here uses none of them:

- PGL2 of any field is sharply 3-transitive on the projective line. In Lean: TauCeti at commit `0670fb52`,
  `TauCeti/Topology/Compactification/OnePoint/MultipleTransitivity.lean`, on `OnePoint K` (`instIsMultiplyPretransitivePGL`,
  `instIsCancelSMulPGL`). It has no statement on sets carried into themselves by one involution. Read at that commit; not built.
- An involution that carries a set of three points into itself and moves one of them fixes another. In Lean, for an involution of any type:
  [73is37backwards/loose-ends](https://github.com/73is37backwards/loose-ends) at commit `edc51f50`,
  `problems/erdos_0835/lean/involution.lean`, `invariant_triple`. No field or projective line there. Read at that commit; not built.
- Over the field with `q` elements, `q` odd: P. J. Cameron, G. R. Omidi and B. Tayfeh-Rezaie, "3-Designs from PGL(2,q)", Electronic Journal
  of Combinatorics 13 (2006), #R50, count the `k`-element sets that a subgroup of PGL2 carries into itself from the sizes of its orbits (§ 6,
  PDF p. 9); Lemma 7 (PDF p. 6) gives the number of points fixed by a cyclic subgroup of order dividing `q - 1` or `q + 1`. They do not
  state the one-swap test.

Not located as of 2027-01-01: the statement that one swap is enough iff the field has only the elements `0` and `1`. Searched as follows:
our corpus; the pinned Mathlib, by text and with `exact?`; the local papers library; theoremsearch, informal and formal phrasings; GitHub
code search for Lean, Rocq, Isabelle and Agda; the pinned public repositories; GigaLean, by fragments of declaration names; Metamath's
`set.mm` and `iset.mm`; Reservoir, by package name and description; LeanExplore, on a local copy with data of 2026-07-14; and the open web.
Archive searches of outside repositories were not run.

A map that semiconjugates `g` to itself carries points `g` fixes to points it fixes: in the pinned Mathlib this is
`Function.IsFixedPt.map`, and here, for maps of the motion of `g`, it is `rest_to_rest` and the `example` after it. When the map is
one-to-one it also carries a point with two different predecessors to such a point: proved here for strict isomorphisms as `fanIn_to`,
from `Motion.LaxHom.fanIn`.
Not located as of 2026-12-31: a source naming a map that commutes with all three maps, in these coordinates (for a group conjugate to
this one over a separable closure when `2 ≠ 0` and `3 ≠ 0`, Beauville names one: `ZeroParadox/Multihomed/CornerCentralizer.md`); the die-motion packaging of § III, that is `swapMotion`, `hSwapIso`,
the `no_twin_*` obstructions, and `kSwap` with `halfStep`. Searched as follows: our corpus; the pinned Mathlib; theoremsearch, informal
and formal phrasings; GitHub code search; pinned public repositories; Metamath's `set.mm` and `iset.mm`; Reservoir; LeanExplore, on a
local copy; GigaLean, by fragments of declaration names; local papers; the open web; and the references of arXiv:2603.03413.
On `ℂ` with `0` and `1` removed, the formal-papers file `Symmetry.lean` above, at commit `e40841e3`, proves that `z ↦ 1 - z`,
`z ↦ z / (z - 1)` and `z ↦ 1 / z` each fix exactly one point, `1/2`, `2` and `-1` respectively (`swap_zero_one_smul_eq_self_iff`,
`swap_one_two_smul_eq_self_iff`, `swap_zero_two_smul_eq_self_iff`).
