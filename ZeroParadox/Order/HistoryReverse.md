# Reversing the history: prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryReverse.lean`. The Lean file holds the declarations, the Engineer's Take
and a `Statement:` per declaration; this file holds the standard framing, the search record and the fences.

## Standard framing

- The prefix order `<+:` and the suffix order `<:+` on `List β` are Lean core `List.IsPrefix` and `List.IsSuffix`.
  Core `List.reverse_suffix : reverse l₁ <:+ reverse l₂ ↔ l₁ <+: l₂` (`Init/Data/List/Sublist.lean`, read at the
  v4.35.0 toolchain) is the order half of `reversePrefixSuffix`; the inverse half is `List.reverse_reverse`.
- `pushHist β` is the same tree of words with a step that pushes a letter on the left, as on a stack;
  `reverseHistIso` and `reverseTipIso` are strict isomorphisms of motions (`Motion.StrictIso`, `ZeroParadox/Die.lean`).
- `tipMotionIso` relabels letters node by node: at each node it swaps the letter `σ` picks with the letter `σ'`
  picks (`swapL`, which exchanges two letters and is the identity when they are equal, `swapL_self`).
- Not `Motion.reverse` (`ZeroParadox/Die.lean`), which keeps UP and flips the step.

## Which direction each implication runs

- `reversePrefixSuffix`, `reverseTipIso`, `reverseHistIso`, `tipMotionIso`: isomorphisms, both directions.
- `comp_reverse_eq_iff`, `id_upStrict_iff`: both directions.
- `reverse_fill`, `reverse_tip`, `fillL_reverse`, `reverse_stackTip`, `relabel_fill`, `relabel_tip`,
  `relabel_relabel`, `relabel_self`: equalities.

## Choice footprint

Every declaration is free of `Classical.choice` (`#print axioms`, § PurityCheck). `swapL` is written out with
`if` on `[DecidableEq β]` and its lemmas use core `ite_eq_left` and `ite_eq_right`.

## Controls

`List.reverse` is not monotone for the prefix order (`[1] <+: [1, 2]`, and `[1]` is not a prefix of `[2, 1]`).
Over `Bool` with `σ` the last letter: the identity is not `Motion.UpStrict` from `tipMotion σ 3` to `tipMotion (σ ∘
List.reverse) 3`, the tips from `[true, false]` differ, and the relabelling changes the third letter of `[true,
false, false]`. Constant policies, policies of the length alone, and every policy over `Unit` are unchanged by
precomposition with `List.reverse`.

## Readings

- Reading: reversal is an involution (`List.reverse_involutive`) that changes the encoding of a word and negates
  nothing; it is no NOT, on the ruler or in the object.
- Reading: the routes of `σ` and `σ ∘ List.reverse` differ only for an observer holding the letter labels fixed;
  the shape of `map_complement_trials` (`ZeroParadox/Information/EnsembleTape.lean`).
- The empty word, ⊥ of the prefix order and of the suffix order, is fixed by `List.reverse` and by every
  `relabel σ σ'` (the last `example` of the file).

## Search record (2026-12-09)

Corpus: grep of `ZeroParadox/` for each new identifier, no hit before this file. Pinned Mathlib: grep for a
`RelIso`, `OrderIso` or `≃r` involving `reverse`, no hit; the identifier `IsSuffix` occurs 12 times in 5 files
under `Mathlib/` (grep 2026-12-09), none an isomorphism with the prefix order. `exact?` at the pin: `l₁.reverse <:+ l₂.reverse ↔ l₁ <+: l₂` returns `List.reverse_suffix`;
`Function.Involutive List.reverse` returns `List.reverse_involutive`; the existence of an equivalence carrying the
prefix order to the suffix order: no result. Code search (GitHub): `"reverse_suffix" "≃r" extension:lean` (0 hits);
`"reverse_prefix" "IsSuffix" "RelIso" extension:lean` (0); `"prefix" "suffix" "rev" "order isomorphism"
extension:v` (0); `"rev" "prefix" "suffix" "bij_betw" extension:thy` (84, first five read as snippets: HOL
`List.thy` and seL4 list lemmas, none an isomorphism of the two orders); `"reverse" "prefix" "suffix" "≃"
extension:agda` (5, unrelated). Not located as of 2026-12-09, searched as above.

Status: the order isomorphism is core's `List.reverse_suffix` packaged as a relation isomorphism; the motions
are the die's vocabulary on the history tree. No novelty is claimed.
