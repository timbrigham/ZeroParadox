# The history tree: prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryTree.lean` and `ZeroParadox/Order/HistorySplit.lean` (and see `ZeroParadox/Order/HistoryTip.md`, `ZeroParadox/Order/HistoryReverse.md`). The Lean files hold the declarations, the Engineer's Take
and a `Statement:` per declaration; this file holds the standard framing, the search record and the fences.

## Standard framing

- `hist β` is the **prefix tree** (the free monoid `List β` ordered by prefix, Mathlib `List.IsPrefix`, `<+:`)
  read as a transition system whose transitions are the one-letter extensions. The empty word is ⊥ of the
  prefix order. The one-letter extension is a cover in that order: `prefixHist_append_covBy`
  (`ZeroParadox/Computability/OffsetReader.lean` § V), which also carries the history order on machine runs.
- `hist_length_bisim` and `hist_collapse_bisim` are **functional bisimulations** (Rutten, "Universal
  coalgebra", TCS 249 (2000), p. 13, as `Motion.StepBack` already cites it in `ZeroParadox/Die.lean`).
  Their kernels are bisimulations by `Motion.isBisim_ker`.
- **Tree unraveling** (Blackburn and van Benthem, *Modal Logic: A Semantic Perspective*, § 3, p. 12 of the
  copy consulted, a preprint of a handbook chapter, the source `Motion.StepBack` cites in
  `ZeroParadox/Die.lean`): the finite R-sequences from a point, with one-step extension as the successor,
  and "Projection from a sequence to its last element is a bisimulation onto the original M". For
  `β = Unit`, `hist Unit` (step `w ⟶ w ++ [()]`, `hist_unit_eq_ofFun`) is that unraveling of the one-point
  loop, the word of `n` letters standing for the sequence of `n + 1` visits, and the constant map of
  `hist_collapse_bisim` is the last-point projection. For two or more letters `hist β` is not that
  unraveling (its step is not single-valued, `hist_functional_iff`); `hist_collapse_bisim` is then a
  functional bisimulation onto the loop, not the last-point projection of an unraveling.
- `commonPrefix` is the **longest common prefix**, and `isPrefix_commonPrefix_iff` says it is the greatest
  lower bound (meet) in the prefix order. Mathlib `RootedTree` (`Mathlib/Order/SuccPred/Tree.lean`, read at
  the pin) packages a rooted tree as a `SemilatticeInf` "where `inf` is the least common ancestor", with
  `OrderBot` the root, `PredOrder` the parent and `IsPredArchimedean`: there the meet is a field the
  structure assumes; here, for the prefix order on `List β` with `[DecidableEq β]`, it is proved. The same
  contrast is linglib's implementation note (`Linglib/Core/Data/List/Infix.lean`, below): "mathlib's
  `RootedTree` takes its meet as a `SemilatticeInf` instance rather than deriving it". No `RootedTree`
  structure on `List β` is built here.
- § XI: `tip`, `sq` and the UP of `ffMotion` are **idempotent** maps. UP of `ffMotion d` is partial, defined
  exactly on the prefixes of `d`; given a letter it is not total, for every `d` (`ff_not_total`), and over
  `Empty` it is total (the `example` after it). In the prefix order (`Motion.UpRaises`, `Motion.UpLowers`):
  `tip` and the UP of `ffMotion` raise (`tip_agree`, `ff_upRaises`); `sq k` does not raise, over every
  monoid and every `k` (`sq_not_upRaises`), and no theorem here says it lowers; the constant map to `[]`
  lowers (`root_upLowers`). § XIII: `Motion.FanIn` is **in-degree above one**.
- `ZeroParadox/Order/HistorySplit.lean`: `cutWord` and `padPlay` **split the idempotent** UP of `playMotion σ`
  through `List β`, in the shape of Mathlib `CategoryTheory.IsIdempotentComplete`
  (`Mathlib/CategoryTheory/Idempotents/Basic.lean`, read: `p = e ≫ i` with `i ≫ e = 𝟙`), here with
  `i = padPlay σ`, `e = cutWord` (`cutWord_padPlay`, `padPlay_cutWord`), stated on functions, not in a category.
  `cutWordHom` with `cutWord_stepBack` is a functional bisimulation, one-to-one iff `Subsingleton β`
  (`cutWord_injective_iff`). `padPlayHom σ` has the back clause iff `Subsingleton β`, for every `σ`
  (`padPlay_stepBack_iff`): once `β` has two distinct letters it is a simulation only.

## Which direction each implication runs

- `hist_length_bisim`, `hist_collapse_bisim`: forward, steps go to steps; back clause, every step out of an
  image is the image of a step. Both need one letter `b : β` as an argument; for `β = Empty` the back clause
  onto the loop fails (`hist_empty_collapse`).
- `collapse_creates_role`: the source has no point stepping to itself only, the target has one; it is a
  conjunction and names no map. Given a letter the constant map has the back clause (`hist_collapse_bisim`),
  and still the role is not reflected backwards along it: the target has the role and the source does not
  (`collapse_creates_role`). `Motion.LaxHom.selfOnlyAt_of_image` reflects it along a
  ONE-TO-ONE map with the back clause, and on `List Unit` the constant map is not one-to-one (the `example`
  after `collapse_creates_role`).
- `hist_functional_iff`: both directions, single-valued step iff `Subsingleton β`.
- `isPrefix_commonPrefix_iff`, `transGen_hist_iff`, `hist_unit_step_iff`: both directions.
- `no_upper_bound`, `restore_edge_new`, `append_stamp_ne`, `transGen_hist_irrefl`: one way each.
- `rebaseHom`, `squashHom`, `cutWordHom`: steps forward, plus the back clause (`rebase_stepBack`,
  `squash_stepBack`, `cutWord_stepBack`). `padPlayHom σ`: forward; the back clause iff `Subsingleton β`
  (`padPlay_stepBack_iff`, both directions; `padPlay_not_stepBack` is the `Bool` instance with `σ`
  constantly `false`). `cutWord_injective_iff`: both directions. `noFanIn_iff_parent_unique`: both directions, the forward one using `[DecidableEq α]`.
- `cutWord_padPlay` (`cutWord ∘ padPlay σ = id`) and `padPlay_cutWord` (`padPlay σ ∘ cutWord` = UP): equalities.

## Controls

`Empty` (one word, no step, collapses to `pointHalt` and not to `pointLoop`); `Unit` (single-valued step,
every two words comparable, `unit_prefix_total`); `Bool` (step not single-valued); the always-true relation
and the constant map `_ ↦ []` as OVER on `List Unit` (`[]` fails, then holds, the role; the constant map is
not a map of `hist Unit`); `bowtieLE` on `Fin 5`, an order where two points have two incomparable common
lower bounds and no meet (`bowtie_no_meet`), so the meet of § VII is a property of the tree; its strict
part as a step, `bowtieMotion` (the whole ancestry order, `0` stepping to `3`, not only parent links), has
fan-in at `3` and `4` (`bowtie_fanIn`). `rootMotion`, the constant map to
`[]`: idempotent and lowering (`root_upLowers`, `root_not_upRaises`), so idempotence alone does not decide
the direction. `Unit` under `cylResolve`: one play for every policy (`cylResolve_forced_unit`).

## Readings

- Reading: for `β = Unit` the history tree is the unraveling of the one-point loop; for any inhabited `β`
  it collapses onto that loop by a functional bisimulation (`hist_collapse_bisim`), and once `β` has two
  letters the history tree is not an unraveling of the loop. Forgetting the letters gives ℕ with
  successor (`hist_length_bisim`, `hist_unit_length_bij`), where no point steps to itself only
  (`succ_no_quine`); the loop needs the step count forgotten as well (`hist_collapse_bisim`).
- Reading: git operations, each as the order-theoretic fact named. Merge base: the meet `commonPrefix`
  (exact in a tree; `bowtieLE` is the ancestry order of two criss-cross merges, where it fails). Fast-forward: the
  join of comparable words (the first `example` of § VIII); a two-parent merge has no place in the tree
  (`no_upper_bound`). Revert: the additive-group `example` of § VI, a new word with an earlier readout.
  Rebase: a common suffix on distinct bases gives distinct words (`List.append_left_inj`), and on one base a
  new stamp on a nonempty block gives a new word with the same letters (`append_stamp_ne`). Squash: `List.flatten` onto the
  transitive closure, forth (`flatten_transGen`) and back (`flatten_transGen_back`), not one-to-one, with
  no self-loop (`transGen_hist_irrefl`). Checkout of an ancestor: the cylinder sets of
  `ZeroParadox/Information/AgreementPoint.lean` (`cylinder_parent_child`, `cylinder_children_ne`).
- Reading (seed, Tim, 2026-12-08: "Six operations? Didn't we have six operations on the die? This sounds
  really close." / "Probe it"): commit is a step; fast-forward (`ffMotion`), moving to the branch end under a
  policy (`tipMotion`) and squash past a depth (`sqMotion`) are UPs; checkout of the root is the constant UP
  (`rootMotion`). Their git content is the direction (`tip_agree` and `ff_upRaises` raise,
  `sq_not_upRaises` does not, `root_upLowers` lowers), not idempotence. Merge is fan-in (`hist_no_fanIn`). Rebase and squash are maps of motions
  (`rebaseHom`, `squashHom`). The count six matches nothing built here.
- Reading: the history tree is where the policy play from a cut is split: a commit is the cut, and the play
  from it is recovered by `padPlay` (`padPlay_cutWord`).
- Statement: the maps between `tipMotion` and the play are in `ZeroParadox/Order/HistoryTip.lean`: the horizon
  `N` is matched by `deepen`, the reading order by `σ ∘ List.reverse` (`cutWord_deepen`, `cutWordTipHom`,
  `padPlayTipHom`, the last under `[Inhabited β]`; with `σ` on both sides it fails for some `σ`, the `decide`
  control there), and their other end is route × depth (`deepMotion`).
- Reading: a map of motions into or out of one `cylResolveMotion` is not located as of 2026-12-09 (grep of
  `cylResolveMotion` over `ZeroParadox/**/*.lean`).
- Statement: the change of reading order itself is a strict isomorphism of motions, `reverseTipIso`,
  from `tipMotion σ N` to `stackTipMotion (σ ∘ List.reverse) N` (`ZeroParadox/Order/HistoryReverse.lean`).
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
| `"isPrefix_commonPrefix_iff" repo:google-deepmind/formal-papers-2025` | `WordGaps.lean`, read whole |
| `"longest_common_prefix" "prefix" language:Isabelle` | HOL `List.thy` `longest_common_prefix` (existence), snippet only |
| `"common_prefix" prefix glb language:Coq` | unrelated |

- **linglib-community/linglib @ f7250d88, `Linglib/Core/Data/List/Infix.lean` (Lean, Apache 2.0, R. Hawkins).**
  `List.commonPrefix` (the same recursion as `commonPrefix` here), `commonPrefix_prefix_left`,
  `commonPrefix_prefix_right`, `prefix_commonPrefix`; its header calls it the meet of the prefix order and
  states that core, Batteries and Mathlib define no longest common prefix of lists. The names here are
  adopted from it; linglib is not a dependency, so the four are restated.
- **google-deepmind/formal-papers-2025 @ 6ef2753, `arxiv/2511.20881/Papers/arxiv_2511_20881/WordGaps.lean`**,
  read whole: `commonPrefix u v := u.take (u.commonPrefixLength v)` over TauCeti's
  `List.commonPrefixLength`, with `isPrefix_commonPrefix_iff` (the statement used here),
  `commonPrefix_cons_cons` (the recursion of `commonPrefix` here, as a lemma), `commonPrefix_comm` and
  `commonPrefix_append_left`.
- **TauCeti `List.commonPrefixLength`** (LeanExplore, source read): length of the longest common prefix,
  with `le_commonPrefixLength_iff` and `take_commonPrefixLength_eq`; no prefix-order meet statement.
- **TauCeti `RelationalConfiguration.unravelTreeRel`** (LeanExplore, module
  `TauCeti.ModelTheory.RelationalConfiguration.UnravelTree`, source read for `unravelTreeRel` and
  `isTreeOrder_unravelTreeRel` only): a tagged tree order on `List ℚ × Option ℕ` for a colouring
  `χ : List ℚ → ℕ`, proved a tree order with least element `([], none)`, the down-set of `(x, none)` being the
  chain of prefixes of `x`. The two declarations read state no bisimulation and no last-point projection;
  `unravelTreeCode` and `exists_perm_of_unravelTreeRel` were not read.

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

Status: the prefix order, its meet and the tree unraveling of a transition system are standard; formalized meets
predate this file. What this file adds is the statement in the die's `Motion` vocabulary and the collapse
with its controls. No novelty is claimed.
