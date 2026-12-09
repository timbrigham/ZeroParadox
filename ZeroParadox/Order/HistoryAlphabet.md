# The alphabet of the history tree: prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryAlphabet.lean`. The Lean file holds the declarations, the Engineer's Take
and a `Statement:` per declaration; this file holds the standard framing, the search record and the fences.

## Standard framing

- `HistFunctional β` is Mathlib `Relator.RightUnique` (`Mathlib/Logic/Relator.lean`, read at the pin) of the step
  of `hist β`, the one-letter extension in the prefix tree; the `example` after the definition proves the two agree.
- The card forms rest on Mathlib `Fintype.one_lt_card_iff_nontrivial`, `Fintype.card_le_one_iff_subsingleton` and
  `not_subsingleton_iff_nontrivial`, over `hist_functional_iff` (`ZeroParadox/Order/HistoryTree.lean` § IV).
- MP-1 is `t0_mp1_least_prime` and `t0_mp1_least_prime_unique` (`ZeroParadox/Valuation/Padic.lean`).

## Which direction each implication runs

- `hist_branches_iff_one_lt_card`, `hist_functional_iff_card_le_one`, `hist_fin_functional_iff`,
  `hist_branches_iff_ontStates_embed`: both directions.
- `hist_branches_of_ne`, `hist_branches_of_embed`: one way, two distinct letters (or an embedding of
  `OntologicalStates`) to branching. `subsingleton_of_isEmpty_ontStates_embed`: one way, no embedding to
  `Subsingleton β`, under `[DecidableEq β]`.
- `mp1_base_is_branch_threshold`: from MP-1's least prime to branching at that size and not one below.
  `branch_threshold_is_mp1_base`: from the least branching size to MP-1's least prime.

## Choice footprint

`Classical.choice` enters through the Mathlib card lemmas above and `not_subsingleton_iff_nontrivial`, and MP-1's
own `t0_mp1_least_prime` carries it. Without it: `hist_branches_of_ne`, `hist_branches_of_embed` (`propext`),
`hist_fin_functional_iff` (`propext`, `Quot.sound`), `subsingleton_of_isEmpty_ontStates_embed` (no axioms). The
converse without `[DecidableEq β]` did not compile in the probe (no `Decidable (a = b)`).

## Controls

`Empty` and `Unit` (single-valued; zero letters leave only the empty word, one letter a single path); `Bool`
(branches); `Fin 3` (branches, and 3 exceeds `Fintype.card OntologicalStates`, failing MP-1's non-redundancy
premise); `Fin 4` (branches, and 4 is not prime).

## Readings

- Reading: both thresholds equal 2 because both reduce to `OntologicalStates` having two elements; MP-1's prime
  condition does no work for the tree (`Fin 4`), and the branching threshold does not see primality. The link
  that is structural, not numerical, is the embedding form `hist_branches_iff_ontStates_embed`.
- Reading: the two-state type is the least alphabet that makes the history step a relation rather than a function.

## Search record (2026-12-09)

Corpus: grep of `ZeroParadox/Order/` for `MP-1|mp1|OntologicalStates|card_eq_two|one_lt_card`, no hit before this
file; grep of the tree for `HistFunctional|hist_branch|hist_fin_|branch_threshold|mp1_base`, no hit. Pinned Mathlib:
the card lemmas above, used as found, and `Relator.RightUnique`. Code search (GitHub), not located as of
2026-12-09, searched as follows: `"RightUnique" "List" "++ [" language:Lean` (5 hits, none on a prefix tree's
step); `"prefix tree" "Subsingleton" language:Lean` (2 hits, unrelated).

Status: each statement is an elementary consequence of standard cardinality facts. No novelty is claimed.
