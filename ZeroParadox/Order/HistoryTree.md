# The history tree: prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryTree.lean` and `ZeroParadox/Order/HistorySplit.lean`. The Lean file holds the declarations, the Engineer's Take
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
- § XI: `tip`, `sq` and the UP of `ffMotion` are **idempotent** maps (`ffMotion`'s is partial); `Motion.UpRaises`
  and `Motion.UpLowers` place each in the prefix order. § XIII: `Motion.FanIn` is **in-degree above one**.
- `ZeroParadox/Order/HistorySplit.lean`: `cutWord` and `padPlay` **split the idempotent** UP of `playMotion σ`
  through `List β`, in the shape of Mathlib `CategoryTheory.IsIdempotentComplete`
  (`Mathlib/CategoryTheory/Idempotents/Basic.lean`, read: `p = e ≫ i` with `i ≫ e = 𝟙`), here with
  `i = padPlay σ`, `e = cutWord` (`cutWord_padPlay`, `padPlay_cutWord`), stated on functions, not in a category.
  `cutWordHom` with `cutWord_stepBack` is a functional bisimulation; `padPlayHom` is a simulation only.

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
- `rebaseHom`, `squashHom`, `cutWordHom`: steps forward, plus the back clause (`rebase_stepBack`,
  `squash_stepBack`, `cutWord_stepBack`). `padPlayHom`: forward only; the back clause fails
  (`padPlay_not_stepBack`). `noFanIn_iff_parent_unique`: both directions, the forward one using `[DecidableEq α]`.
- `cutWord_padPlay` (`cutWord ∘ padPlay σ = id`) and `padPlay_cutWord` (`padPlay σ ∘ cutWord` = UP): equalities.

## Controls

`Empty` (one word, no step, collapses to `pointHalt` and not to `pointLoop`); `Unit` (single-valued step,
every two words comparable, `unit_prefix_total`); `Bool` (step not single-valued); the always-true relation
and the constant map `_ ↦ []` as OVER on `List Unit` (`[]` fails, then holds, the role; the constant map is
not a map of `hist Unit`); `bowtieLE` on `Fin 5`, an order where two points have two incomparable maximal
common lower bounds and no meet (`bowtie_no_meet`), so the meet of § VII is a property of the tree; its strict
part as a step, `bowtieMotion`, has fan-in at `3` and `4` (`bowtie_fanIn`). `rootMotion`, the constant map to
`[]`: idempotent and lowering (`root_upLowers`, `root_not_upRaises`), so idempotence alone does not decide
the direction. `Unit` under `cylResolve`: one play for every policy (`cylResolve_forced_unit`).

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
- Reading (seed, Tim, 2026-12-08: "Six operations? Didn't we have six operations on the die? This sounds
  really close." / "Probe it"): commit is a step; fast-forward (`ffMotion`), moving to the branch end under a
  policy (`tipMotion`) and squash past a depth (`sqMotion`) are UPs; checkout of the root is the constant UP
  (`rootMotion`). Their git content is the direction (`tip_agree` against `sq_not_upRaises` and
  `root_upLowers`), not idempotence. Merge is fan-in (`hist_no_fanIn`). Rebase and squash are maps of motions
  (`rebaseHom`, `squashHom`). The count six matches nothing built here.
- Reading: the history tree is where the policy play from a cut is split: a commit is the cut, and the play
  from it is recovered by `padPlay` (`padPlay_cutWord`).
- First unjustified step, recorded as such: no map between `tipMotion` and `cylResolveMotion` was built. `tip`
  has a finite horizon `N` with no counterpart there, and its `σ` reads the word forward while `cylResolve`'s
  `σ` reads the reversed history. The splitting needs `[Inhabited β]` for the padding letter, and its carrier
  is route × depth with all depths summed, not one `cylResolveMotion` with its free step relation `st`.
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

For § XI–XIII and `HistorySplit.lean` (2026-12-08). Cslib, through LeanExplore with source read: `Cslib.LTS`
(a labelled transition relation `Tr : State → Label → State → Prop`) and `Cslib.LTS.IsBisimulation` (the
two-sided clause on a relation). A `Motion`'s step is an unlabelled `Tr`; a strict map with `Motion.StepBack`
is the functional case of that clause. Cslib is not a dependency; the vocabulary is adopted, not imported.
Code search (GitHub), not located as of 2026-12-08, searched as follows: `"version control" "transition
system" language:Lean` (0 hits); `"idempotent" "split" "bisimulation" language:Lean` (13 hits, none
relevant); `"commit" "history" "LTS" language:Agda` (26, none relevant); `"fast_forward" "merge" "prefix"
language:Coq` (2, unrelated); `"version control" "prefix" "merge" language:Isabelle` (0); `"split idempotent"
"transition system"` (nLab term lists only). Lead, snippet only: `"patch theory" language:Agda` found
Aqissiaq/hpt-experiments, an Agda formalization of Angiuli et al.'s homotopical patch theory, not read.
Leads, NOT retrieved: Montesi, Peressotti and Rademaker, arXiv 2602.15409 (Cslib LTS); Bazerman, arXiv
2107.01542.

Status: the prefix order, its meet and the unfolding of a transition system are standard; formalized meets
predate this file. What this file adds is the statement in the die's `Motion` vocabulary and the collapse
with its controls. No novelty is claimed.
