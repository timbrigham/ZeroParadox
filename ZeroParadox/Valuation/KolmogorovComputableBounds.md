# Computable maps and Kolmogorov complexity: uses of the invariance bound

Directions, controls, footprints and prior art for `ZeroParadox/Valuation/KolmogorovComputableBounds.lean`.
The Lean file holds the declarations and the per-declaration glosses. `K` is plain Kolmogorov complexity
(`Kolmogorov.plainK`, kolmogorov-complexity-lean, pinned at `7e711168`), `U` an optimal decompressor
(`isOptimalConditional`), `encode` the `Encodable` code of a carrier.

## The bound being used

For a computable `g : ℕ → BitString`, `K(g n) ≤ K(n) + c` (`plainK_code_le_plainKNat`,
`ZeroParadox/Valuation/KolmogorovValuation.lean` § VIII). The implication runs from "`g` is computable" to
"the output costs no more than the input, up to a constant". The table names each use and its instances;
the lower side rests on the library's bound on computable lower bounds instead.

| Use | Declaration | Hypotheses | Conclusion |
|---|---|---|---|
| forward, along a chain | `computable_chain_ratio_not_one` | `g` computable, `n ≤ \|g n\|`, `U` optimal | `K(g n) / \|g n\|` does not tend to `1` |
| instance | `two_pow_ratio_not_one` | `U` optimal | the same for `g n = Nat.bits (2 ^ n)` |
| contrapositive | `MLRandom_prefix_not_computable` | `w` Martin-Löf random for the fair coin, `U` optimal | the ratio along `n ↦ cantorPrefix w n` tends to `1`, and that map is not computable |
| forward, any countable carrier | `plainK_code_le_encode` | `[Primcodable α]`, `g` computable, `U` optimal | `K(g a) ≤ K(encode a) + c` |
| reverse fails | `not_encode_le_code_of_injective` | `[Encodable α]`, an injective `e : ℕ → α` on which `g` is constant, `U` optimal | no `c` has `K(encode a) ≤ K(g a) + c` for all `a` |
| instance on `Comb` | `comb_kolmogorov_one_way` | `U` optimal | both rows above for `x ↦ encENat (combCx x)` on `Comb` |
| lower side | `not_cx_le_plainKNat` | an `InfinitudeFloor ℕ` with `n ↦ (cx n).toNat` computable, `U` optimal | no `c` has `(cx n).toNat ≤ K(n) + c` for all `n` |
| instance | `v2_not_le_plainKNat` | `U` optimal | the same for the 2-adic valuation `v2` |

Statement: `computable_chain_ratio_not_one` is proved along the subsequence `n = 2 ^ k`, where
`K(g (2 ^ k)) ≤ K(2 ^ k) + c ≤ k + 1 + c0 + c` (`plainK_le_length`) while `|g (2 ^ k)| ≥ 2 ^ k`.

Statement: `MLRandom_prefix_not_computable` takes the limit from `brudno_fair_of_MLRandom`
(`ZeroParadox/Information/BrudnoBridge.lean`) and the non-computability from
`computable_chain_ratio_not_one`, since `|cantorPrefix w n| = n`.

Statement: `not_cx_le_plainKNat` applies the library's `not_computable_unbounded_lowerBound` to
`n ↦ (cx n).toNat - c`, which is unbounded by `cx_toNat_unbounded` (the members' `cx` values strictly
increase, `cx_member_strictMono`, and are finite, `member_cx_lt_top`).

See the R-BRIDGE row of `CLAIMS.md` ("the K-ratio route", refuted by `Sₙ = 2ⁿ`). Beside it,
`two_pow_ratio_not_one` states that `(plainK U (Nat.bits (2 ^ n))).toNat / |Nat.bits (2 ^ n)|` does not
tend to `1`, and `computable_chain_ratio_not_one` the same for every computable chain with `n ≤ |g n|`.
Whether this ratio is the row's K-ratio is not settled here; the row is not restated.

## Controls

- Computability in `computable_chain_ratio_not_one`: the prefix map of a fair `MLRandom` tape has ratio
  tending to `1` (`MLRandom_prefix_not_computable`), so dropping the hypothesis breaks the conclusion.
- Computability in `plainK_code_le_encode`: an `example` at `α = ℕ` obtains a choice-built
  `g : ℕ → BitString` breaking the bound, from `exists_code_not_le_plainKNat`.
- The constant fibre in `not_encode_le_code_of_injective`: an `example` at `α = ℕ`, `g = Nat.bits`
  (injective) has the reverse bound with `c = 0`.
- `comb_kolmogorov_one_way` concerns an `InfinitudeFloor Comb`: `combFloor.cx = combCx` by `rfl`.
- Unboundedness in `not_cx_le_plainKNat`: an `example` shows the constant map `_ ↦ 0` is computable and
  satisfies the bound with `c = 0`, and that no `InfinitudeFloor ℕ` has `(cx n).toNat = 0` for all `n`.
- The hypothesis `n ≤ |g n|` in `computable_chain_ratio_not_one` has no control built here: a computable
  chain of bounded length whose ratio tends to `1` was not constructed. That is the first step not
  justified by a built object.

## Footprints (2026-12-01, `#print axioms`)

`combEquiv`: no axioms. Every other declaration, `combPrimcodable` included:
`[propext, Classical.choice, Quot.sound]`. Where the choice enters is not traced here.

## Prior art (2026-12-01)

No novelty is claimed: `computable_chain_ratio_not_one`, `MLRandom_prefix_not_computable`,
`plainK_code_le_encode`, `not_encode_le_code_of_injective` and `not_cx_le_plainKNat`, with their instances,
are corollaries of standard facts, formalized over kolmogorov-complexity-lean.

- Textbook homes, read in the PDF: A. Shen, V. A. Uspensky and N. Vereshchagin,
  *Kolmogorov Complexity and Algorithmic Randomness* (AMS, 2017). Theorem 3 (p. 5): for every algorithm `A`
  some `c` has `C(A(x)) ≤ C(x) + c` wherever `A(x)` is defined, the bound that the forward rows above,
  their instances and the contrapositive all use.
  Theorem 6 (p. 9): a computable, not necessarily total, function `k` with `k(x) ≤ C(x)` wherever defined
  is bounded; `not_cx_le_plainKNat` is its instance at `(cx n).toNat - c`. The same text (§ 3.4, p. 67) says
  "We know already that an ML-random sequence is not computable"; `MLRandom_prefix_not_computable` reaches
  the prefix-map form of that through the complexity-per-bit limit (SUV Problem 238, as cited in
  `ZeroParadox/Information/BrudnoBridge.lean`).
- Statement text only, through theoremsearch, PDFs not retrieved: M. Ferbus-Zanda and S. Grigorieff,
  "Is randomness native to computer science?", arXiv 0801.0289, Theorem 6 (a computable lower bound of
  `K_U` on a computable set is bounded) and Theorem 25 (a sequence is computable iff
  `K(a_0 … a_n | n) = O(1)`, iff `|K(a_0 … a_n) − K(n)| ≤ O(1)`, and, as retrieved, iff
  `|K(a_0 … a_n) − log n| ≤ O(1)`). That last condition is not used here. Read with plain `K` it fails
  for the all-false sequence: the `example` after `const_prefix_within_const`
  (`ZeroParadox/Information/EnsembleTape.lean` § II) states that sequence computable and its prefix of
  length `n = 2 ^ k` within one constant of `K(k)`, where `log n = k`, and `K(k)` is at most the bit
  length of `k` plus a constant (the library's `plainK_le_length`), so not within a constant of `k`. Whether the extraction or the
  source is at fault was not checked, since the PDF was not read. The
  same authors, arXiv 0801.0354, Theorem 17, and arXiv 1010.3201, Theorem 2.1 (no unbounded partial
  recursive lower bound of `K`).
- kolmogorov-complexity-lean, read at the pin: `not_computable_unbounded_lowerBound` and
  `not_computable_plainKNat` (`KolmogorovMathlib/Complexity/Uncomputability.lean`), `plainK_map_le`
  (`KolmogorovMathlib/Complexity/Properties.lean`), used and not re-declared. Adjacent:
  `computable_iff_condK_prefix_bounded` (`KolmogorovMathlib/Complexity/InfiniteSequences/MonotoneComparison.lean`)
  and `computable_iff_KA_prefixes_bounded` (`KolmogorovMathlib/MonotoneComplexity/APrioriComplexity.lean`),
  characterizations of a computable `w : ℕ → Bool` by bounded complexity of its prefixes; this file states
  non-computability of the prefix map, not of `w`.
- Our corpus: grep of `ZeroParadox/` for each declaration name, `ratio_not`, `not_computable_unbounded`,
  `Primcodable` and `not computable`: no prior statement of these results located as of 2026-12-01.
- `exact?` on three shapes (`computable_chain_ratio_not_one`'s statement; `plainK_code_le_encode`'s at a
  `Primcodable` type; `not_cx_le_plainKNat`'s for a computable unbounded `f : ℕ → ℕ`): no result. A null is
  about the probe.
- GitHub code search: `"lower bound" Kolmogorov computable unbounded extension:lean` (59,
  `incomplete_results: false`, first page read). Leads, snippets only, not read at a commit:
  cslib-community/cslib-frontier `CslibFrontier/Computability/Kolmogorov/Uncomputability.lean` lists
  `exists_complexity_universal_comp_le` (`K(f x) ≤ K(x) + O(1)` for computable `f`),
  `exists_complexity_universal_lt_of_computable` (no computable unbounded function is a lower bound for
  `K`) and `frequently_complexity_universal_lt_of_computable` (a computable unbounded function exceeds `K`
  infinitely often), the closest formal neighbours of `not_cx_le_plainKNat` and of the forward bound; facebookresearch/atlas-lean
  `CSLibExtTest/Computability/Kolmogorov/SemicomputableTests.lean` (a test that `|x| / 2 ≤ K x` fails
  somewhere). `"Kolmogorov complexity prefix \"not computable\" random sequence" extension:lean` (5,
  `incomplete_results: false`): kolmogorov-complexity-lean's `not_computable_of_isMisesChurchRandom`, in its
  module documentation at `fceb9439`, not at the pin. `Kolmogorov complexity computable sequence
  extension:agda` (0, `incomplete_results: false`); `Kolmogorov complexity Lemma Qed extension:v` (8, none a
  computable-map or lower-bound statement in the snippets); `Kolmogorov complexity extension:thy` (1, prose).
  No repository archive was downloaded, so the archive rung is NOT RUN
  and no "none located" is recorded for these repositories.
- Reservoir `kolmogorov`: this library and RemyDegenne/kolmogorov_extension4 (unrelated).
- LeanExplore, two phrasings (no computable unbounded lower bound; prefixes of a computable sequence):
  general `Computable`, `ωSequence` and complexity-class hits only.
- theoremsearch: two informal phrasings ("There is no unbounded computable lower bound for Kolmogorov
  complexity", which returned the Ferbus-Zanda and Grigorieff statements above; "The Kolmogorov complexity
  of the prefixes of a computable sequence grows at most logarithmically, so the complexity per bit tends
  to zero", which returned their Theorem 25) and two with `formality: "formal"`, which returned Mathlib
  computability lemmas only (`Computable.encode_iff`, `Computable.of_eq`).
