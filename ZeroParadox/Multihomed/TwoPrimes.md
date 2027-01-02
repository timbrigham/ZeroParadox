# TwoPrimes: multipliers on `ℚ_[p]` and `ℚ_[q]` up to topological conjugacy

Ride-along companion to `ZeroParadox/Multihomed/TwoPrimes.lean`. Let `c` be in `ℚ_[p]` and `d` in `ℚ_[q]`, for two primes that may be equal. Multiplication
by `c` and multiplication by `d` are conjugate when some homeomorphism `e` from `ℚ_[p]` to `ℚ_[q]` has `e (c x) = d (e x)` for every `x`. Which pairs are
conjugate depends on the norm of `c`.

| `c` | `×c` and `×d` are conjugate iff | Lean |
|---|---|---|
| `0 < ‖c‖ < 1`, with `d ≠ 0` | `‖d‖ < 1` | `contraction_conj_iff_two` |
| `1 < ‖c‖` | `1 < ‖d‖` | `expansion_conj_iff_two` |
| `‖c‖ = 1`, with `p ≠ q` | `c` has finite order and `d` has the same order | `norm_one_conj_iff_two` |

For one prime, norm 1 is a different question: `conj_iff`, in `ZeroParadox/Multihomed/UnitMultiplierConj.lean`, for units that are not roots of unity.

The "if" half of the first row is a known result of A. Jenkins and S. Spallone, and they state, as a remark, that no two multipliers of norm 1 and infinite
order over different primes are conjugate (Sources).

## What is proved

- § I. `ℤ_[p]` is homeomorphic to `ℕ → Bool` (`padicInt_homeo_cantor`), and so is its group of units (`units_homeo_cantor`). The first map writes an element
  by its base `p` digits, and the digits by a prefix code; the second splits the units into the finitely many cosets of those congruent to 1 mod `p`.
- § II. `ℚ_[p]` and `ℚ_[q]` are homeomorphic (`padic_homeo`), by `p ^ n * u ↦ q ^ n * φ u` for a homeomorphism `φ` of the units, and `0 ↦ 0`.
- § III. The first two rows of the table. That map carries `×p` to `×q` (`exists_homeo_prime_prime`), and the one-prime result of
  `ZeroParadox/Multihomed/ContractingMultiplierConj.lean` does the rest.
- § IV. The third row. If `×a` and `×b` are conjugate for units `a`, `b` and `p ≠ q`, both have `(p - 1) * (q - 1)`-th power `1`
  (`pow_eq_one_of_conj`). Conversely, units of the same finite order give conjugate maps, for `p = q` too (`exists_homeo_of_orderOf_eq_two`);
  `×(-1)` and `×(-1)` are an instance (`neg_one_conj`).
- § V. How fast a conjugacy shrinks. Let `0 < ‖c‖ < 1` and `d ≠ 0`, and let `e` be any conjugating homeomorphism. Then `‖e x‖ ≤ C ‖x‖ ^ b` holds near `0`
  for some `C` iff `b ≤ log ‖d‖ / log ‖c‖` (`exponent_iff_two`). With `ord` the valuation, that number is `(ord d * log q) / (ord c * log p)`
  (`log_norm_div_log_norm`), and for one prime it is `ord d / ord c` (`exponent_iff_one_prime`). More generally, let `h` be a
  continuous map between two normed spaces, over two fields that may differ, with `h (c x) = d (h x)` for every `x`, and `0` only at `0`. If the closed
  balls of the first space are compact, `‖h x‖` lies between two positive multiples of `‖x‖ ^ (log ‖d‖ / log ‖c‖)` for every `x ≠ 0`
  (`exists_two_sided_bound`).

`Statement:` CARRIER. Any two nonzero multipliers of norm below 1 are conjugate, whatever their primes. Two multipliers of norm 1 over different primes are
conjugate only when both are roots of unity of the same order.

## Controls

Those without a name are `example`s beside the theorem they test.

- `c` and `d` nonzero, for the first row: if exactly one of them is `0` there is no conjugacy.
- `p ≠ q`, for the third row: at `p = q = 5`, `2` has norm 1 and infinite order, and `×2` is conjugate to itself.
- `‖c‖ = 1`, for the third row: `×p` and `×q` are conjugate, and `p` has infinite order.
- Finite order, for the third row: `2` in `ℚ_[5]` and `2` in `ℚ_[3]` both have `orderOf` equal to `0`, Lean's value for infinite order, and are not conjugate.
- The same order, for the third row: for `p ≠ q`, `×1` and `×(-1)` are not conjugate.
- Vanishing only at `0`, for § V: the zero map satisfies the bound for every `b`.
- `‖c‖ < 1`, for § V: at `c = d = 1` the quotient is `0` in Lean, and the identity satisfies the bound with `b = 1`.
- Which valuation is on top: from `×p²` to `×p`, no conjugacy satisfies the bound with exponent `2` (`exponent_control_sq`).
- The logarithms of the primes: from `×3` on `ℚ_[3]` to `×2` on `ℚ_[2]`, no conjugacy satisfies the bound with exponent `1`
  (`exponent_control_three_two`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## First unjustified step without the hypotheses

- `norm_one_conj_iff_two` without `p ≠ q`: the step that writes `1` as a combination of `p ^ n` and `q ^ n`.
- `exponent_iff_two` without `‖c‖ < 1`: the step that takes `e` to be `0` only at `0` (`conj_eq_zero_iff`). At `c = d = 1`, `x ↦ x + 1` is a conjugating
  homeomorphism and is not `0` at `0`.
- `exists_two_sided_bound` without compact closed balls: the step that takes a least and a greatest value on a shell.

## Not proved here

- The "only if" half of the third row near `0`: whether two multipliers of norm 1 over different primes, conjugate by a homeomorphism between
  neighbourhoods of `0` only, must have the same finite order. The maps here are homeomorphisms of the whole fields.
- Whether a conjugacy can be Lipschitz away from `0`. § V is about the point `0` only. For `p ≠ q` no homeomorphism between the whole fields is
  bi-Lipschitz, by a theorem of D. Cooper (Sources).

## To follow up

- The exponent of § V and the one printed by Jenkins and Spallone: the section of the same name in `ZeroParadox/Multihomed/ContractingMultiplierConj.md`.
- The third row and a remark of Jenkins and Spallone, p. 29 (quoted in Sources), as of 2027-01-01. The remark says that indifferent and nontrivial
  multiplier maps over two different primes are not locally homeomorphic: no homeomorphism between invariant neighbourhoods of `0` carries one to the
  other. "Nontrivial" is not defined there.
  - If it means "not a root of unity", the remark and the third row agree. The remark covers neighbourhoods of `0`, and every complete
    extension of `ℚ_p` (Definition 3.1, p. 6), which the third row does not; it leaves out roots of unity, which the third row settles.
  - If it means "not the identity", the two agree except for two roots of unity of the same order above 1, where they do not:
    we find that `×(-1)` on `ℚ_[p]` and `×(-1)` on `ℚ_[q]` are conjugate by a homeomorphism of the whole fields that takes `0` to `0`, for any two
    primes (`neg_one_conj`).
  - Three passages bear on the word. P. 1 calls a multiplier of norm 1 that is not a root of unity "indifferent irrational", a term the remark does not use.
    P. 3 introduces an orbit count `N(a)` for "`a` indifferent", and Definition 7.3, p. 27, defines it only for `a` not a root of unity.
    Proposition 8.3, which follows the remark, leaves out only the identity.

  Which is meant is not resolved. The remark is given without a separate proof. Read for this note: pp. 1-7 and 26-29 of v1. We have not located a
  correction. We have not raised this with the authors.

## Sources

Searched 2027-01-01. A null result says nothing about what exists.

- A. Jenkins and S. Spallone, "Lipeomorphic equivalence for p-adic analytic functions: a comparison between complex and p-adic dynamics",
  arXiv:1011.2451v1 (2010).
  - Contractions: Proposition 7.1, p. 26, for two primes, the "if" half. Their proof takes a homeomorphism between two fundamental domains, each
    homeomorphic to the Cantor set, and extends it by the two multipliers. They note that the expanding case can be deduced.
  - Norm 1, one field: the opening of § 7, p. 26, says that for a primitive `k`-th root of unity `a`, the maps of `a` and `a'` are equivalent iff `a'` is
    also a primitive `k`-th root of unity. The relation there is conjugacy by a homeomorphic germ at `0`.
  - Two different primes, § 8, p. 28. Corollary 8.2: two maps of their family `f_{m,a}`, `m ≥ 2`, tangent to the identity, over two different primes
    have no conjugacy near `0`. It rests on Lemma 8.1, about a bijection of any metric space whose `k p ^ n`-th and `k q ^ n`-th iterates tend to the
    identity as `n` grows, uniformly in the point and in the integer `k`: it is the identity.
    The proof of `pow_eq_one_of_conj` uses the idea of Lemma 8.1, applied to powers of the multipliers.
  - Two different primes, norm 1: a remark on p. 29, "It similarly follows from Lemma 8.1 that indifferent (and nontrivial) multiplier maps `L_{a_i}`
    on different `p_i`-adic fields are not locally homeomorphic." For two multipliers of infinite order the third row agrees with
    it; for the others, see To follow up. Proposition 8.3, p. 29, extends Corollary 8.2 to
    `f_i(x) = x + O(x^2)`, `f_i` not the identity. After the proof of Proposition 7.1, p. 26,
    they say that homeomorphisms exist "between contracting maps defined on different p-adic fields" and that this is "special to this case".
- The Cantor set. A. Bendikov and P. Krupski, arXiv:1308.4883v2: Proposition 2.1 (p. 5) characterises it among topological spaces, and Example 2.6 (p. 7)
  says that `ℚ_p` is homeomorphic to the Cantor set minus a point. So any two of these fields are homeomorphic, as Jenkins and Spallone say on p. 28.
- Maps of finite order on a Cantor set in the plane: S. Afton, D. Calegari, L. Chen and R. A. Lyman, arXiv:2002.09760v3, Theorem 7 (p. 4). For a Cantor set
  `K`, the elements of order `n ≥ 2` in the mapping class group of the plane minus `K` form `2φ(n)` conjugacy classes, told apart by a rotation number and
  by whether one point of `K` is fixed or none. Related to the third row; it does not state it.
- The exponent, over the real numbers: A. Nolte, arXiv:2402.16584v1, Lemma 4.2 (p. 15). A homeomorphism `φ` between two curves, with `φ(g p) = h φ(p)` for
  diagonalizable `g` and `h`, and under further conditions on the curves, their tangents and `φ`, is not Hölder at any exponent above a quotient: on top,
  for `h`, the gap between the logarithms of the absolute values of the two largest eigenvalues, and below, the same gap for `g`. § V has the same order, with `d` on top.
- In Lean, `ℤ_[p]`, and the nonempty compact open subsets of a wider class of spaces: [TauCeti](https://github.com/TauCetiProject/TauCeti) at commit `0670fb52`,
  `TauCeti/NumberTheory/Padics/PadicInt/CantorSpace.lean`, `PadicInt.nonempty_homeomorph_cantor`, and
  `TauCeti/Topology/Instances/CantorSpace/Copies.lean`, `IsOpen.nonempty_homeomorph_cantor`. Read at that commit; not built. The proof here was written
  separately.
- Bi-Lipschitz maps: Cooper's theorem, as quoted by A. Eskin, D. Fisher and K. Whyte, arXiv:math/0607207v3, Theorem 7.5 (p. 39): `ℚ_p` and `ℚ_q` are
  bi-Lipschitz equivalent iff `p` and `q` are powers of one integer. Cooper's own text was not opened.
- In Lean, locally compact spaces such as `ℚ_[p]`: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit
  `e40841e3`, `PaperLib/Topology/Instances/PuncturedCantor.lean`, `nonempty_homeomorph_punctured_cantorSet_iff`; and
  `PaperLib/Topology/MetricSpace/MichonTree/CantorSpace.lean`: `PadicInt.instIsCantorSpace` and `IsCantorSpace.nonempty_homeomorph_nat_bool`, which
  together give the first statement of § I, and `Padic.instIsLocalCantorSpace`, for `ℚ_[p]`. Read, not built.

Not located as of 2027-01-01, in print and for two different primes:

- the "only if" half of the first row, apart from the sentence of Jenkins and Spallone, p. 26, quoted above;
- the "if" half of the third row;
- the "only if" half of the third row when `c` or `d` has finite order, which the remark on p. 29 states, for multipliers other than `1`, only if
  "nontrivial" there means "not the identity";
- the exponent of § V.

A formal proof of any row of the table for two primes was not located either (same date, same search).

Searched as follows: our corpus; the pinned Mathlib, by text and with `exact?`; the local papers library; theoremsearch, informal and formal phrasings; GitHub
code search for Lean, Rocq, Isabelle and Agda; the pinned public repositories; GigaLean, by fragments of declaration names; Metamath's `set.mm`;
Reservoir, by package name and description; LeanExplore, on a local copy with data of 2026-07-14; the open web; and, for Jenkins and Spallone, the arXiv
listing, Crossref, OpenAlex and Semantic Scholar.
