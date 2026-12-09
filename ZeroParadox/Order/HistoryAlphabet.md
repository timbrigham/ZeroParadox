# The alphabet of the history tree: prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryAlphabet.lean`. The Lean file holds the declarations, the Engineer's Take
and a `Statement:` per declaration; this file holds the standard framing, the search record and the fences.

## Standard framing

- `hist β` is the tree of prefixes over `β` (for finite `β`, the full `|β|`-ary rooted tree: each word has one
  child per letter), as `ZeroParadox/Order/HistoryTree.md` frames it. This file is the remark that its out-degree
  is at most one iff `|β| ≤ 1`.
- `HistFunctional β` is Mathlib `Relator.RightUnique` (`Mathlib/Logic/Relator.lean`, read at the pin) of the step
  of `hist β`, the one-letter extension in the prefix tree; the `example` after the definition proves the two agree.
- The card forms rest on Mathlib `Fintype.one_lt_card_iff_nontrivial`, `Fintype.card_le_one_iff_subsingleton` and
  `not_subsingleton_iff_nontrivial`, over `hist_functional_iff` (`ZeroParadox/Order/HistoryTree.lean` § IV).
- MP-1 is `t0_mp1_least_prime` and `t0_mp1_least_prime_unique` (`ZeroParadox/Valuation/Padic.lean`).

## Which direction each implication runs

- `hist_branches_iff_one_lt_card`, `hist_functional_iff_card_le_one`, `hist_fin_functional_iff`,
  `hist_branches_iff_ontStates_embed`, `hist_branches_iff_embed_of_card_two`,
  `hist_branches_iff_embed_of_equiv_bool`: both directions.
- `hist_branches_of_ne`, `hist_branches_of_embed`: one way, two distinct letters (or an embedding of
  `OntologicalStates`) to branching; `hist_branches_of_bool_embed`, the same from an embedding of any `γ ≃ Bool`.
  `subsingleton_of_isEmpty_ontStates_embed`: one way, no embedding to `Subsingleton β`, under `[DecidableEq β]`.
  `isEmpty_ontStates_embed_of_subsingleton`: one way, the converse, `Subsingleton β` to no embedding.
- `mp1_base_is_branch_threshold`: from MP-1's least prime to branching at that size and not one below.
  `branch_threshold_is_mp1_base`: from the least branching size to MP-1's least prime.
  `branch_threshold_faithful_nonredundant`: from the least branching size to `n = 2`; MP-1 enters neither its
  hypothesis nor its proof.
- `hist_branch_threshold_eq_states`, `hist_branch_threshold_bool`: the least branching size is
  `Fintype.card OntologicalStates`, and is `Fintype.card Bool`.

## Choice footprint

`Classical.choice` enters through the Mathlib card lemmas above, `not_subsingleton_iff_nontrivial` and
`Fintype.card_eq`, and MP-1's own `t0_mp1_least_prime` carries it. Without it: `hist_branches_of_ne`,
`hist_branches_of_embed` (`propext`), `hist_fin_functional_iff`, `hist_branches_of_bool_embed` (`propext`,
`Quot.sound`), `subsingleton_of_isEmpty_ontStates_embed` and `isEmpty_ontStates_embed_of_subsingleton` (no
axioms). So the literal converse, at most one element to no embedding of `OntologicalStates`, is axiom-free. The
direction of `subsingleton_of_isEmpty_ontStates_embed`, no embedding to at most one element, is axiom-free under
`[DecidableEq β]`; without it, the `example` after that theorem proves it classically, through
`hist_branches_iff_ontStates_embed`. `hist_branches_iff_embed_of_card_two`, `hist_branches_iff_embed_of_equiv_bool`
and `hist_branch_threshold_bool` carry `Classical.choice`.

## Controls

`Empty` and `Unit` (single-valued; zero letters leave only the empty word, one letter a single path); `Bool`
(branches); `Fin 3` (branches, and 3 exceeds `Fintype.card OntologicalStates`, failing MP-1's non-redundancy
premise); `Fin 4` (branches, and 4 is not prime).

## Readings

- Reading: both thresholds equal 2 because both reduce to a two-element type; MP-1's prime condition does no work
  for the tree (`Fin 4`), and the branching threshold does not see primality. The embedding form holds for every
  two-element type (`hist_branches_iff_embed_of_card_two`), so it sees `OntologicalStates` only through its count.

The least alphabet size at which the step is not single-valued: `hist_branch_threshold_eq_states`.

## Search record (2026-12-09)

Corpus: grep of `ZeroParadox/Order/` for `MP-1|mp1|OntologicalStates|card_eq_two|one_lt_card`, no hit before this
file; grep of the tree for `HistFunctional|hist_branch|hist_fin_|branch_threshold|mp1_base`, no hit. Pinned Mathlib:
the card lemmas above, used as found, and `Relator.RightUnique`. Code search (GitHub), not located as of
2026-12-09, searched as follows, re-run with `extension:lean`: `"RightUnique" "List" "++ [" extension:lean` (72
hits, `incomplete_results` false; first ten read: determinism lemmas for machines and circuits, none on a prefix
tree's step); `"prefix tree" "Subsingleton" extension:lean` (9 hits, `incomplete_results` false; none on the
out-degree of a prefix tree). The earlier `language:Lean` runs (5 and 2 hits) are superseded.

Status: the card forms are elementary consequences of Mathlib's cardinality lemmas over `hist_functional_iff`; the
embedding forms rest on a pair of distinct elements (`exists_pair_ne`) and, for any two-element `γ`, on
`Fintype.card_eq`. No novelty is claimed.
