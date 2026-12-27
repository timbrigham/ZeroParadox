# ContractingMultiplierConj: contracting and expanding multipliers on `ℚ_[p]` up to topological conjugacy

Ride-along companion to `ZeroParadox/Multihomed/ContractingMultiplierConj.lean`: a formal proof of a known result, the
one-prime case of A. Jenkins and S. Spallone (2010), Proposition 7.1, without its growth exponent.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XXXVIII.

## What is proved

Let `c`, `d` be nonzero in `ℚ_[p]`, `‖c‖ < 1`. Some homeomorphism `e` of `ℚ_[p]` has `e (c x) = d (e x)` for every `x` iff
`‖d‖ < 1` (`contraction_conj_iff`).

- § I. The unit shell `ℤ_[p]ˣ` is homeomorphic to any positive number of disjoint copies of itself
  (`units_homeo_fin_prod`). It is finitely many copies of `ℤ_[p]` (cosets of the units congruent to 1 mod `p`,
  `padicInt_homeo_oneModPow`), and `ℤ_[p]` is one unit shell and a copy of `ℤ_[p]` (`units_sum_padicInt_homeo`).
- § II. Untwisting: on `ℤ × X`, a homeomorphism `T` of `X` applied while the integer moves up by one can be removed by a
  change of coordinates, `T ^ n` at `n` (`exists_untwist`).
- § III. For `c = p ^ (k + 1) * u`, the shells `0 … k` are one fundamental domain, matched with one shell by § I; `u` is
  removed by § II (`exists_homeo_prime_mul`). The "only if" half needs a map onto and continuous at 0 only
  (`norm_lt_one_of_semiconj`). Expanding multipliers: `expansion_conj_iff`.
- § IV. On `OnePoint ℚ_[p]`, for `‖c‖ ≠ 1`, `×c` and `×d` are conjugate iff `‖d‖ ≠ 1` (`scaleConj_iff_of_norm_ne_one`).
  At `p = 2` the "if" half is `scaleConj_of_norm_ne_one` of `ZeroParadox/Multihomed/TwoAdicBend.lean` (an `example`).
- § V. `p = 5`: `×5` and `×10` are conjugate on `ℚ_[5]`, though 2 has order 4 mod 5 (an `example`).

`Statement:` two carriers, two counts. On `ℚ_[p]` contractions and expansions are two classes (the `example` after
`expansion_conj_iff`); on `OnePoint ℚ_[p]` they are one, joined by `z ↦ z⁻¹`, which exchanges `0` of `ℚ_[p]` and `∞`.

`Reading:` with the shell fixed (norm 1), turning counts: off the roots of unity, the order mod `p` decides (`conj_iff`,
`ZeroParadox/Multihomed/UnitMultiplierConj.lean`). With the shell moving, turning is a choice of coordinates.

## Controls

- `×2` and `×4` are not conjugate on `ℚ_[5]`; `×(5 * 2)` and `×(5 * 4)` are (the last `example` of § V).
- Untwisting needs the integer to move: with it held fixed, `(n, x) ↦ (n, x)` and `(n, x) ↦ (n, T x)` are conjugate only
  for `T` the identity (the `example` after `exists_untwist`).
- A multiplier of norm 1 is conjugate to none of another norm, on `OnePoint K` for `K` a nontrivially normed field with
  compact closed balls (`norm_eq_one_iff_of_scaleConj`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- Two different primes: Proposition 7.1 gives a homeomorphism from `ℚ_{p_1}` to `ℚ_{p_2}`.
- The growth bound `|h(x)| ≤ C |x| ^ (ord π_1 / ord π_2)` of Proposition 7.1, and the optimality of its exponent.

## Sources

- The theorem. A. Jenkins and S. Spallone, "Lipeomorphic equivalence for p-adic analytic functions: a comparison between
  complex and p-adic dynamics", arXiv:1011.2451v1 (2010), Proposition 7.1, p. 26, quoted in
  `ZeroParadox/Multihomed/TwoAdicBend.md`, Prior art. It allows two different primes. Their proof takes both fundamental
  domains to be Cantor sets, so homeomorphic; here the shell is split explicitly, for one prime. The expanding case is
  noted there as a consequence.
- Multipliers of equal norm: Bastos, Caprio and Messaoudi, Theorem 26, in the same Prior art section.
- The twist `u ^ v(z) * z` at `p = 2`: `dTwist` of `ZeroParadox/Multihomed/TwoAdicBend.lean`. § II is that device over any
  space `X`.
- The Cantor set route in Lean: `PadicInt.nonempty_homeomorph_cantor` (`ℤ_[p]` is homeomorphic to `ℕ → Bool`),
  TauCetiProject/TauCeti at commit `0670fb52`, `TauCeti/NumberTheory/Padics/PadicInt/CantorSpace.lean`; its statement was
  read, and it was not built.

## Search

Not located as of 2026-12-26: a formal proof of Proposition 7.1 or of its one-prime case. Searched as follows: this corpus;
the pinned Mathlib (`exact?` on the "if" half, on the "only if" lemma, on four steps of § I and on untwisting);
theoremsearch, three phrasings, one formal; GitHub code search, Lean only; pinned public repositories and local papers.
LeanExplore gave no answer. Rocq, Agda and Isabelle were searched only in the pinned repositories. A null result says nothing
about what exists.
