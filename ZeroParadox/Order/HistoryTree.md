# The history tree: prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryTree.lean`. The Lean file holds the declarations, the Engineer's Take
and a `Statement:` per declaration; this file holds the standard framing, the search record and the fences.

## Standard framing

- `hist β` is the **prefix tree** (the free monoid `List β` ordered by prefix, Mathlib `List.IsPrefix`, `<+:`)
  read as a transition system whose transitions are the one-letter extensions. The empty word is ⊥ of the
  prefix order. The one-letter extension is a cover in that order: `prefixHist_append_covBy`
  (`ZeroParadox/Computability/OffsetReader.lean` § V), which also carries the history order on machine runs.
- `hist_length_bisim` and `hist_collapse_bisim` are **functional bisimulations** (Rutten, "Universal
  coalgebra", TCS 249 (2000), p. 13, as `Motion.StepBack` already cites it in `ZeroParadox/Die.lean`).
  Their kernels are bisimulations by `Motion.isBisim_ker`.
- `commonPrefix` is the **longest common prefix**, and `isPrefix_commonPrefix_iff` says it is the greatest
  lower bound (meet) in the prefix order.

## Which direction each implication runs

- `hist_length_bisim`, `hist_collapse_bisim`: forward, steps go to steps; back clause, every step out of an
  image is the image of a step. Both need one letter `b : β` as an argument; for `β = Empty` the back clause
  onto the loop fails (`hist_empty_collapse`).
- `collapse_creates_role`: the source has no point stepping to itself only, the target has one. So the role
  is not reflected along this map. `Motion.LaxHom.selfOnlyAt_of_image` reflects it along a ONE-TO-ONE map with
  the back clause, and the constant map is not one-to-one (the `example` after `collapse_creates_role`).
- `hist_functional_iff`: both directions, single-valued step iff `Subsingleton β`.
- `isPrefix_commonPrefix_iff`, `transGen_hist_iff`, `hist_unit_step_iff`: both directions.
- `no_upper_bound`, `restore_edge_new`, `append_stamp_ne`, `transGen_hist_irrefl`: one way each.

## Controls

`Empty` (one word, no step, collapses to `pointHalt` and not to `pointLoop`); `Unit` (single-valued step,
every two words comparable, `unit_prefix_total`); `Bool` (step not single-valued); the always-true relation
and the constant map `_ ↦ []` as OVER on `List Unit` (`[]` fails, then holds, the role; the constant map is
not a map of `hist Unit`); `bowtieLE` on `Fin 5`, an order where two points have two incomparable maximal
common lower bounds and no meet (`bowtie_no_meet`), so the meet of § VII is a property of the tree.

## Readings

- Reading: the history tree is the unfolding of the one-point loop. Forgetting the letters gives ℕ with
  successor (`hist_length_bisim`, `hist_unit_length_bij`), where no point steps to itself only
  (`succ_no_quine`); the loop needs the step count forgotten as well (`hist_collapse_bisim`).
- Reading: git operations, each as the order-theoretic fact named. Merge base: the meet `commonPrefix`
  (exact in a tree; `bowtieLE` is the shape of two criss-cross merges, where it fails). Fast-forward: the
  join of comparable words (the first `example` of § VIII); a two-parent merge has no place in the tree
  (`no_upper_bound`). Revert: the additive-group `example` of § VI, a new word with an earlier readout.
  Rebase: a common suffix on distinct bases gives distinct words (`List.append_left_inj`), and on one base a
  new stamp gives a new word with the same letters (`append_stamp_ne`). Squash: `List.flatten` onto the
  transitive closure, forth (`flatten_transGen`) and back (`flatten_transGen_back`), not one-to-one, with
  no self-loop (`transGen_hist_irrefl`). Checkout of an ancestor: the cylinder sets of
  `ZeroParadox/Information/AgreementPoint.lean` (`cylinder_parent_child`, `cylinder_children_ne`).
- Reading: what this model does not see. Letters are context-free, so a diff that changes or conflicts on a
  new base, and a revert that conflicts, are outside it.
- Reading: restoring to an earlier state, counted as an edge, lands on a new word (`restore_edge_new`) whose
  readout can equal an earlier one (`dp2_tree`), the shape of `dp2_execution_distinguishability`
  (`ZeroParadox/Order/Snap.lean`).

## Search record (2026-12-08)

Corpus: grep of `ZeroParadox/` for `hist`, `commonPrefix`, `lcp`, `transGen_iff`, `no_upper_bound`,
`unravel`, `unfolding`, `prefix_or_prefix`: the prefix order on histories is in `OffsetReader.lean` § V
(`PrefixHist`, `prefixHist_append_covBy`, the self-loop control there) and on digit streams in
`ZeroParadox/Category/IgnoranceSeam.lean` § VII; no meet and no collapse located.

Pinned Mathlib, Batteries and core under `.lake/packages`: grep for `commonPrefix|longestCommonPrefix`, no
hit. `List.prefix_or_prefix_of_prefix`, `List.append_left_inj` and `List.IsPrefix` are used as found.

Code search (GitHub), read where marked:

| query | finding |
|---|---|
| `"longestCommonPrefix" language:Lean` | benchmark specs (vericoding, verina), no meet lemma |
| `"commonPrefix" "IsPrefix" language:Lean` | linglib, formal-papers-2025, Veribase, below |
| `"def commonPrefix" repo:linglib-community/linglib` | `Linglib/Core/Data/List/Infix.lean`, read whole |
| `"isPrefix_commonPrefix_iff" repo:google-deepmind/formal-papers-2025` | snippet only |
| `"longest_common_prefix" "prefix" language:Isabelle` | HOL `List.thy` `longest_common_prefix` (existence), snippet only |
| `"common_prefix" prefix glb language:Coq` | unrelated |

- **linglib-community/linglib @ f7250d88, `Linglib/Core/Data/List/Infix.lean` (Lean, Apache 2.0, R. Hawkins).**
  `List.commonPrefix` (the same recursion as `commonPrefix` here), `commonPrefix_prefix_left`,
  `commonPrefix_prefix_right`, `prefix_commonPrefix`; its header calls it the meet of the prefix order and
  states that core, Batteries and Mathlib define no longest common prefix of lists. The names here are
  adopted from it; linglib is not a dependency, so the four are restated.
- **google-deepmind/formal-papers-2025, `arxiv/2511.20881/.../WordGaps.lean`**, snippet only:
  `isPrefix_commonPrefix_iff` with the statement used here, through `take` of TauCeti's
  `List.commonPrefixLength`.
- **TauCeti `List.commonPrefixLength`** (LeanExplore, source read): length of the longest common prefix,
  with `le_commonPrefixLength_iff` and `take_commonPrefixLength_eq`; no prefix-order meet statement.

Leads, NOT retrieved: Bruse and Lange, arXiv 2601.19641, Prop. 2 (a graph bisimilar to its unfolding);
Gorazd, arXiv 2303.05673, Lemma 3; Ballus Santacana, arXiv 2505.22931, Thm. 4.3 (meet as greatest common
prefix); Mailler and Marckert, arXiv 1610.09057, Def. 12; Mimram and Di Giusto, "A Categorical Theory of
Patches" (the context-dependent diffs this model leaves out). No graph-unfolding theorem located in Mathlib
as of 2026-12-08 (theoremsearch formal phrasing "bisimulation unfolding tree coinduction", LeanExplore
"unravelling of a Kripke frame into a tree of paths is bisimilar").

Status: the prefix order, its meet and the unfolding of a transition system are standard; formalized meets
predate this file. What this file adds is the statement in the die's `Motion` vocabulary and the collapse
with its controls. No novelty is claimed.
