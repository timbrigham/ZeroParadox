# Constant-weight codes on the stack tree: sources, prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryCode.lean`. The Lean file holds the declarations, the Engineer's Take
and a `Statement:` per declaration; this file holds the standard framing, the sources, the search record and the
fences.

## Standard framing

- A binary constant-weight code of length `n`, weight `w` and minimum distance `d` is a set of words in `{0,1}^n`,
  each with exactly `w` ones, any two distinct words at Hamming distance at least `d`. `A(n,d,w)` is the largest
  size of such a code. Here a word is `Fin n → Bool`, the distance is Mathlib's `hammingDist`
  (`Mathlib/InformationTheory/Hamming.lean`), and `A(n,d,w)` is `maxConstWeightCode n d w`.
- Lengthening and shortening are the standard constructions; the inequality
  `A(n+1,d,w+1) ≤ A(n,d,w+1) + A(n,d,w)` (`maxConstWeightCode_succ_le`) is the standard first-coordinate split.
- Complement maps a weight-`w` code to a weight-`(n − w)` code at the same distance (`isConstWeightCode_compl`),
  through Mathlib's `hammingDist_comp`.
- `d > 2w` forces at most one word (`card_le_one_of_two_mul_lt`), from `hammingDist x y ≤ weight x + weight y`.

## The stack tree

- Under `List.ofFn`, prepending a letter (`Fin.cons`) is a step of `pushHist Bool`
  (`cons_is_pushHist_step`, through Mathlib's `List.ofFn_cons`; `pushHist` is in
  `ZeroParadox/Order/HistoryReverse.lean`). This one is free of `Classical.choice`.
- Reading: the two first-letter branches of a code (`firstLetterBranch`, `lengthen_firstLetterBranch`) are the
  root's two subtrees in the stack tree, and the recursion on `A` is the size split over them.
- Hamming distance is not the prefix-agreement metric of the history tree: two words with a common first letter
  have a longer common prefix, and the same Hamming distance (`hammingDist_cons_same`).

## Which direction each implication runs

- `isConstWeightCode_lengthen_iff`, `lengthen_firstLetterBranch`: both directions.
- `isConstWeightCode_firstLetterBranch`, `isConstWeightCode_shorten`, `isConstWeightCode_compl`,
  `card_le_one_of_two_mul_lt`: one direction, from a code to the derived code or bound.
- `maxConstWeightCode_succ_le`, `le_maxConstWeightCode_24_10_8`: inequalities.

## Controls

- The lengthening iff is stated with weights `w` and `w + 1`. With weights `w − 1` and `w` and truncated
  subtraction the iff fails at `w = 0` (the first `example` after `isConstWeightCode_lengthen_iff`).
- The cross clause has teeth: `{00}` and `{10}` pass their parts at `d = 3` and `lengthen {00} {10}` fails.
- By `decide`: `A(0,5,0) = 1`, `A(0,5,1) = 0`, `A(3,1,0) = 1`, `A(3,1,3) = 1`, `A(3,0,1) = 3`.

## The record certificate

- Source: W. Echols, arXiv:2608.13906; repository `github.com/williamechols/cwc-seeded-tabu-search`, commit
  `4f0bf18b`, file `codes/24_10_8_39.txt`. Its README states the code certificates in `codes/` are public domain
  under CC0 1.0 (the software is MIT). The 39 lines are copied as data into `echolsData`; nothing from the
  repository was executed.
- `echolsCode_spec`: 39 distinct words, each of weight 8, pairwise Hamming distance at least 10; hence
  `A(24,10,8) ≥ 39` (`le_maxConstWeightCode_24_10_8`). The finite checks are plain `decide` on lists
  (`echolsLists_ofFn`, `echolsLists_count`, `echolsLists_dist`), with no `native_decide`, bridged to Mathlib's
  `hammingDist` by `hammingDist_eq_listHammingDist` and `weight_eq_count`. The file compiles in about 22 s
  including imports. Direct `decide` through Mathlib's `hammingDist` did not finish in over 10 minutes in the
  probe (a measurement of that route in that time, nothing more).
- Not checked here: that 39 improves on Brouwer's table. That is the source's claim.

## Bit-swap tabu search

Rosin, arXiv:2603.00174, defines the bit-swap tabu search the record was found with. Read for this file: the
search code `src/bit_swap_tabu.c` in the Echols repository at the commit above, as text, not run; its header
credits Rosin's CWBC and lists its changes (seeded start, restart limit, retry loop removed).

- Each iteration draws a conflicting pair (distance below `d`) at random, scans swaps of one `1` and one `0`
  inside either word, skips a swap marked tabu unless it beats the best penalty seen (aspiration), and applies the
  swap of least penalty. Tenures are drawn at random from 5 to 15.
- Reading: this is no policy `List β → β` in the sense of `cylResolve`
  (`ZeroParadox/Information/AgreementPoint.lean`). The first unjustified step is reading the tabu rule as one: the
  rule filters candidates; the choice is a minimum over a randomly drawn pair. With every random draw fixed as part
  of the letter or of an input tape, the search is a policy on that larger alphabet. The current code is a
  quotient of the move history: many move histories reach one code, where the history tree has no fan-in
  (`hist_no_fanIn`, `ZeroParadox/Order/HistoryTree.lean`).

## Choice footprint

The prepend step (`cons_is_pushHist_step`), `consEmb`, `complEmb`, `complWord`, `listHammingDist`, `listToWord`
and the `decide` checks on lists are free of `Classical.choice`. Every Finset-level result carries it, inherited
from Mathlib's `Finset` API (`Finset.card_filter`, `Fin.sum_univ_succ`, `Finset.card_union_of_disjoint`,
`hammingDist_comp`). Choice-free rewrites were not attempted.

## Search record (2026-12-09)

- Corpus: grep of `ZeroParadox/` for each new identifier, no hit before this file.
- `exact?` at the pinned Mathlib on the prepend distance formula, prepend with a common letter, the weight of a
  prepended word, the complement distance, and `hammingDist x y ≤ weight x + weight y`: no result. On
  `List.ofFn (Fin.cons a x) = a :: List.ofFn x`: `List.ofFn_cons`, adopted.
- LeanExplore: TauCeti `TauCeti.hammingDist_cons` (module `TauCeti.InformationTheory.Hamming`) has our
  `hammingDist_cons_cons` statement in dependent-type form, with the same proof; `TauCeti.hammingNorm_cons` is the
  weight analogue of `weight_cons` for `hammingNorm`. `TauCeti.weightDistribution_eq_of_constant_weight`
  (`TauCeti.InformationTheory.Coding.Weight.Enumerator`) concerns a set whose nonzero words share one weight (the
  linear-code sense), not constant-weight codes. TauCeti is not a dependency here; the two prepend lemmas are
  reproduced and cited.
- Web search and GitHub code search (`"constant weight" extension:lean`) in the parent survey: no Lean
  formalization of constant-weight code records located, as of 2026-12-09.

Status: standard coding theory over Mathlib's Hamming API, plus one record certified by `decide`. No novelty is
claimed for the coding theory.
