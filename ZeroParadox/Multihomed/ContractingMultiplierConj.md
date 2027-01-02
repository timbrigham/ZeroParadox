# ContractingMultiplierConj: contracting and expanding multipliers on `ℚ_[p]` up to topological conjugacy

Ride-along companion to `ZeroParadox/Multihomed/ContractingMultiplierConj.lean`: a formal proof of known results of
A. Jenkins and S. Spallone (2010). The "if" half is their Proposition 7.1 for one prime, without its growth exponent; the
"only if" half is contained in their statement about classes, for germs at 0 (Sources).
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XXXVIII.

## What is proved

Let `c`, `d` be nonzero in `ℚ_[p]`, `‖c‖ < 1`. Some homeomorphism `e` of `ℚ_[p]` has `e (c x) = d (e x)` for every `x` iff
`‖d‖ < 1` (`contraction_conj_iff`). The same condition decides conjugacy by a local homeomorphism at `0` of `ℚ_[p]`
(`germ_contraction_conj_iff`), the relation Jenkins and Spallone use. Neither `c ≠ 0` nor `d ≠ 0` can be dropped, in either form (an `example`).
For `1 < ‖c‖` and any `d`, the condition is `1 < ‖d‖`, on `ℚ_[p]` (`expansion_conj_iff`) and for germs
(`germ_expansion_conj_iff`).

- § I. The unit shell `ℤ_[p]ˣ` is homeomorphic to any positive number of disjoint copies of itself
  (`units_homeo_fin_prod`). It is finitely many copies of `ℤ_[p]` (cosets of the units congruent to 1 mod `p`,
  `padicInt_homeo_oneModPow`), and `ℤ_[p]` is one unit shell and a copy of `ℤ_[p]` (`units_sum_padicInt_homeo`).
- § II. Untwisting: on `ℤ × X`, a homeomorphism `T` of `X` applied while the integer moves up by one can be removed by a
  change of coordinates, `T ^ n` at `n` (`exists_untwist`).
- § III. For `c = p ^ (k + 1) * u`, the shells `0 … k` are one fundamental domain, matched with one shell by § I; `u` is
  removed by § II (`exists_homeo_prime_mul`). For the "only if" half it suffices that the relation holds
  near 0 and that the map is continuous at 0 and takes values other than its value at 0 arbitrarily near 0
  (`norm_lt_one_of_semiconj`, for a map between two normed spaces, over two normed fields if need be; for `1 < ‖c‖`, an `example`).
- § IV. On `OnePoint ℚ_[p]`, for `‖c‖ ≠ 1`, `×c` and `×d` are conjugate iff `‖d‖ ≠ 1` (`scaleConj_iff_of_norm_ne_one`).
  At `p = 2` the "if" half is `scaleConj_of_norm_ne_one` of `ZeroParadox/Multihomed/TwoAdicBend.lean` (an `example`).
  Over any normed field `K`, a homeomorphism of `OnePoint K` sending a point of `K` to `∞` makes the closed balls of `K` compact
  (`properSpace_of_homeo_zero_infty`); so where they are not all compact, every homeomorphism fixes `∞` (an `example`)
  and no expanding multiplier is conjugate to a contracting one
  (`not_scaleConj_of_not_properSpace`); there conjugate multipliers have norm below 1 together, and above 1 together (an `example`).
- § IV, north-south dynamics, on `OnePoint K` for any normed field `K` and `c ≠ 0`. `‖c‖ < 1` iff every late power of `×c` carries
  the complement of any given neighbourhood of `∞` into any given neighbourhood of `0` of `K`, and at the same exponent that of
  `×c⁻¹` carries the complement of the second into the first (`scale_north_south_iff`). `1 < ‖c‖` iff the same holds with `0` of
  `K` and `∞` exchanged (`scale_south_north_iff`). One exponent serves both inclusions, each being the other read through the
  inverse (`scale_mapsTo_iff_inv`). For `c ≠ 1` the fixed points are exactly `0` of `K` and `∞` (`scale_isFixedPt_iff`,
  `ZeroParadox/Multihomed/TwoAdicBend.lean`). Beside norm 1 and adding one: `ZeroParadox/Multihomed/ThreeMotions.md`.
- § V. `p = 5`: `×5` and `×10` are conjugate on `ℚ_[5]`, though 2 has order 4 mod 5 (an `example`).

`Statement:` two carriers, two counts. On `ℚ_[p]` contractions and expansions are two classes (the `example` after
`expansion_conj_iff`); on `OnePoint ℚ_[p]` they are one (`scaleConj_padic_of_norm_ne_one`). There `onePointInvHomeo`, the
map `z ↦ z⁻¹` exchanging `0` of `ℚ_[p]` and `∞`, carries `×c` to `×c⁻¹` (`lm_onePointInv_conj_scale`,
`ZeroParadox/Multihomed/LimitMotion.lean`).

`Reading:` with the shell fixed (norm 1), off the roots of unity, the order mod `p` decides (`conj_iff`,
`ZeroParadox/Multihomed/UnitMultiplierConj.lean`), not the unit itself: `×2` and `×3` are conjugate at
`p = 5`, on `ℚ_[5]` (by `conj_iff`) and on `OnePoint ℚ_[5]` (an `example` there).
With the shell moving, turning is a choice of coordinates.

## Controls

- `×2` and `×4` are not conjugate on `ℚ_[5]`; `×(5 * 2)` and `×(5 * 4)` are (the last `example` of § V).
- Untwisting needs the integer to move: with it held fixed, `(n, x) ↦ (n, x)` and `(n, x) ↦ (n, T x)` are conjugate only
  for `T` the identity (the `example` after `exists_untwist`).
- A multiplier of norm 1 is conjugate to none of another norm, on `OnePoint K` for `K` any normed field
  (`norm_eq_one_iff_of_scaleConj`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Two primes, and the growth exponent

Both are in `ZeroParadox/Multihomed/TwoPrimes.lean`: multipliers on `ℚ_[p]` and `ℚ_[q]` for two primes, and how fast a conjugacy shrinks near 0.

## To follow up

- `exponent_iff_one_prime` (`ZeroParadox/Multihomed/TwoPrimes.lean`) and one exponent in a paper do not agree, as of 2027-01-01, and the difference
  is not resolved. The exponent is in Proposition 7.1 of Jenkins and Spallone (Sources), p. 26. For a homeomorphism `h` from `ℚ_{p_1}` to `ℚ_{p_2}`
  that carries multiplication by `π_1` to multiplication by `π_2`, both contracting, it says that `h` and `C > 0` may be chosen with
  `|h(x)| ≤ C |x| ^ (ord π_1 / ord π_2)`, and that "This exponent cannot be improved." For one prime we find `ord π_2 / ord π_1`, the same quotient the
  other way up, for every such `h`. At `π_1 = p²` and `π_2 = p` the printed exponent is 2, and no such `h` satisfies that bound near 0
  (`exponent_control_sq`). For two primes ours is `(ord π_2 log p_2) / (ord π_1 log p_1)` (`exponent_iff_two`, `log_norm_div_log_norm`). At `π_1 = 3`
  on `ℚ_3` and `π_2 = 2` on `ℚ_2` the printed exponent is 1, and no such `h` satisfies that bound near 0 (`exponent_control_three_two`). The norm and
  `ord` are the usual ones in both (their pp. 5-6). The existence of `h`, the first part of their proposition, agrees with ours. Of the exponent
  their proof says that it "is straightforward", and prints no calculation, so there is none to compare with ours. Read for this note: pp. 1-7 and
  26-29 of v1, the one version in the arXiv listing. We have not located a journal version or a correction. We have not raised this with the authors.

## Sources

- The theorem. A. Jenkins and S. Spallone, "Lipeomorphic equivalence for p-adic analytic functions: a comparison between
  complex and p-adic dynamics", arXiv:1011.2451v1 (2010).
  - The "if" half: Proposition 7.1, p. 26, quoted in `ZeroParadox/Multihomed/TwoAdicBend.md`, Prior art. It gives a
    conjugating homeomorphism for two contracting multipliers and allows two different primes. Their proof takes both
    fundamental domains to be Cantor sets, so homeomorphic; here the shell is split explicitly, for one prime. They note
    that the expanding case can be deduced from it.
  - The "only if" half: p. 1 says, for analytic germs at 0 under conjugacy by a homeomorphic germ, that the contracting
    maps form one equivalence class and the expanding maps form one. The opening of § 7, p. 26, says that any two
    contracting, and any two expanding, multiplier maps are equivalent.
- On `OnePoint ℚ_[p]`. J. Epperlein and T. Meyerovitch, "Iterated Minkowski sums, horoballs and north-south dynamics",
  arXiv:2009.09221v2 (2020), p. 18. Definition 6.1: a homeomorphism of a compact metric space has north-south dynamics if it
  has exactly two fixed points, one the limit of every forward orbit except that of the other, and the other the limit of
  every backward orbit except that of the first. Proposition 6.2, with a proof: on the Cantor space there is one such
  homeomorphism up to topological conjugacy. They credit it to G. Levitt, "Homéomorphismes dynamiquement simples de
  l'ensemble de Cantor", L'Enseignement Mathématique 44 (1998), 279–289, not opened here.
  `Reading:` a multiplier of norm other than 1 on `OnePoint ℚ_[p]` is an instance. This is a remark of this page, not a
  sentence of theirs. In Lean here: the two fixed points and the limits, for `‖c‖ < 1` (the two `example`s after `scale_south_north_iff`); for `1 < ‖c‖` they are read
  through `×c⁻¹`, with the two points exchanged. Not
  in Lean here: that `OnePoint ℚ_[p]` is a Cantor space.
- North-south dynamics (`scale_north_south_iff`). A. Lonjou, P. Przytycki and C. Urech, "Finitely generated subgroups of algebraic
  elements of plane Cremona groups are bounded", arXiv:2307.01334v2 (2024), p. 11. Definition 4.8 is the uniform form, for a
  homeomorphism of a Hausdorff space and disjoint open sets around two fixed points: some power carries the complement of one set
  into the other, and its inverse the complement of the second into the first. The sentence before it states this, without a proof, for
  `z ↦ λ z` on the projective line over a field with a norm in which `λ` has norm other than 1. For such a field `K`, `OnePoint K`
  is that line, as a topological space, when the closed balls of `K` are compact, and otherwise is a different space, not Hausdorff.
  The converse, from the dynamics to the norm, is Mathlib's `tendsto_pow_atTop_nhds_zero_iff_norm_lt_one` read at the point 1.
- North-south dynamics over a complete non-Archimedean field `k`: R. Dujardin and C. Favre, "Degenerations of SL(2, C)
  representations and Lyapunov exponents", arXiv:1803.07324v1 (2018); `k` is fixed on p. 11. Proposition 2.2, p. 12: an element of PGL(2, `k`)
  other than the identity has `|tr| > 1`, with an attracting and a repelling fixed point, every other point of the Berkovich
  line tending to the attracting one, or `|tr| ≤ 1`, with a fixed point in the hyperbolic space. Proposition 2.7, p. 14: every element
  carries the complement of one closed ball into another. Lemma 2.9, p. 14, for SL(2, `k`): in the first case
  the two balls are disjoint. Lemma 2.10, p. 15, which they call "a kind of converse" to Lemma 2.9: such an inclusion, for two disjoint
  balls of radius below 1, gives the first case. The statements here are for multipliers only, on `OnePoint K`, `K` any normed field.
- The same in Lean, for the maps `x ↦ exp(t) x`, `0 < t`, on `OnePoint ℝ`, all late powers:
  [competemath/tengoku](https://github.com/competemath/tengoku) at commit `f36978f2651c18f2313d570cf9e6c8172171f38f`,
  `Tengoku/SingularityCompleteLean/Singularity/DilationNorthSouth.lean`; the definition (`UniformNorthSouth`) and the step from one
  inclusion to its inverse (`inverse_pingPong_inclusion`) are in `NorthSouthPingPong.lean` beside it. Both were read, not built.
- `properSpace_of_homeo_zero_infty` rests on a standard fact: the one-point compactification of `X` is Hausdorff iff `X` is Hausdorff
  and weakly locally compact. In Lean: `TopologyByExample.t2Space_onePoint_iff`,
  [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) at commit `7cac3279e727b3fe1b80432a33a603dfe6aea214`,
  `LeanPool/TopologyByExample/Operators/OnePoint.lean`, read, not built. The hypothesis here is one homeomorphism moving a
  point of `K` to `∞`.
- Multipliers of equal norm other than 1: Bastos, Caprio and Messaoudi, Theorem 26, p. 14, in the same Prior art section.
- The twist `u ^ v(z) * z` at `p = 2`: `dTwist` of `ZeroParadox/Multihomed/TwoAdicBend.lean`. § II is that device over any
  space `X`.
- The Cantor set route in Lean: `PadicInt.nonempty_homeomorph_cantor` (`ℤ_[p]` is homeomorphic to `ℕ → Bool`),
  TauCetiProject/TauCeti at commit `0670fb52`, `TauCeti/NumberTheory/Padics/PadicInt/CantorSpace.lean`; at the same commit,
  `IsOpen.nonempty_homeomorph_cantor`, `TauCeti/Topology/Instances/CantorSpace/Copies.lean`, for nonempty compact open
  subsets of a wider class of spaces. Both were read, not built.

## Search

Not located as of 2026-12-26: a formal proof of Proposition 7.1 or of its one-prime case. Searched as follows: this corpus;
the pinned Mathlib, with `exact?`; local papers; theoremsearch, informal and formal phrasings; GitHub code search for Lean,
Rocq, Agda and Isabelle; pinned public repositories, the set.mm database of Metamath among them; Reservoir; the open web.
LeanExplore gave no answer. A null result says nothing about what exists.

For two primes, a later search is in `ZeroParadox/Multihomed/TwoPrimes.md`.
