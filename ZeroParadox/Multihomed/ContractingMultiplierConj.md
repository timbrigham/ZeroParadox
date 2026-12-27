# ContractingMultiplierConj: contracting and expanding multipliers on `ℚ_[p]` up to topological conjugacy

Ride-along companion to `ZeroParadox/Multihomed/ContractingMultiplierConj.lean`: a formal proof of known results of
A. Jenkins and S. Spallone (2010). The "if" half is their Proposition 7.1 for one prime, without its growth exponent; the
"only if" half is contained in their statement about classes, for germs at 0 (Sources).
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XXXVIII.

## What is proved

Let `c`, `d` be nonzero in `ℚ_[p]`, `‖c‖ < 1`. Some homeomorphism `e` of `ℚ_[p]` has `e (c x) = d (e x)` for every `x` iff
`‖d‖ < 1` (`contraction_conj_iff`). The same condition decides conjugacy by a local homeomorphism at `0` of `ℚ_[p]`
(`germ_contraction_conj_iff`), the relation Jenkins and Spallone use.

- § I. The unit shell `ℤ_[p]ˣ` is homeomorphic to any positive number of disjoint copies of itself
  (`units_homeo_fin_prod`). It is finitely many copies of `ℤ_[p]` (cosets of the units congruent to 1 mod `p`,
  `padicInt_homeo_oneModPow`), and `ℤ_[p]` is one unit shell and a copy of `ℤ_[p]` (`units_sum_padicInt_homeo`).
- § II. Untwisting: on `ℤ × X`, a homeomorphism `T` of `X` applied while the integer moves up by one can be removed by a
  change of coordinates, `T ^ n` at `n` (`exists_untwist`).
- § III. For `c = p ^ (k + 1) * u`, the shells `0 … k` are one fundamental domain, matched with one shell by § I; `u` is
  removed by § II (`exists_homeo_prime_mul`). For the "only if" half it suffices that the relation holds
  near 0 and that the map is continuous at 0 and takes values other than its value at 0 arbitrarily near 0
  (`norm_lt_one_of_semiconj`). Expanding multipliers: `expansion_conj_iff`, and for germs `germ_expansion_conj_iff`.
- § IV. On `OnePoint ℚ_[p]`, for `‖c‖ ≠ 1`, `×c` and `×d` are conjugate iff `‖d‖ ≠ 1` (`scaleConj_iff_of_norm_ne_one`).
  At `p = 2` the "if" half is `scaleConj_of_norm_ne_one` of `ZeroParadox/Multihomed/TwoAdicBend.lean` (an `example`).
- § V. `p = 5`: `×5` and `×10` are conjugate on `ℚ_[5]`, though 2 has order 4 mod 5 (an `example`).

`Statement:` two carriers, two counts. On `ℚ_[p]` contractions and expansions are two classes (the `example` after
`expansion_conj_iff`); on `OnePoint ℚ_[p]` they are one (`scaleConj_padic_of_norm_ne_one`). There `onePointInvHomeo`, the
map `z ↦ z⁻¹` exchanging `0` of `ℚ_[p]` and `∞`, carries `×c` to `×c⁻¹` (`lm_onePointInv_conj_scale`,
`ZeroParadox/Multihomed/LimitMotion.lean`).

`Reading:` with the shell fixed (norm 1), off the roots of unity, the order mod `p` decides (`conj_iff`,
`ZeroParadox/Multihomed/UnitMultiplierConj.lean`), not the unit itself: 2 and 3 are conjugate at `p = 5`.
With the shell moving, turning is a choice of coordinates.

## Controls

- `×2` and `×4` are not conjugate on `ℚ_[5]`; `×(5 * 2)` and `×(5 * 4)` are (the last `example` of § V).
- Untwisting needs the integer to move: with it held fixed, `(n, x) ↦ (n, x)` and `(n, x) ↦ (n, T x)` are conjugate only
  for `T` the identity (the `example` after `exists_untwist`).
- A multiplier of norm 1 is conjugate to none of another norm, on `OnePoint K` for `K` any nontrivially normed field
  (`norm_eq_one_iff_of_scaleConj`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- Two different primes: Proposition 7.1 gives a homeomorphism from `ℚ_{p_1}` to `ℚ_{p_2}`.
- The growth bound `|h(x)| ≤ C |x| ^ (ord π_1 / ord π_2)` of Proposition 7.1, and the optimality of its exponent.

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
  sentence of theirs, and is not proved in Lean here.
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
