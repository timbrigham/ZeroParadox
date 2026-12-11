# Cylinder sets and plays from a node: prior art, directions and fences

Ride-along for `ZeroParadox/Information/AgreementPoint.lean`. Routes are maps `ℕ → β` for a letter type
`β`; Cantor space `ℕ → Bool` is the case `β = Bool`, where § III is stated. A node at depth `n` is the
cylinder set `PiNat.cylinder x n`, the routes sharing the first `n` letters of `x`.

## What the file states

- `cylinder_next_differs_iff`: there exist two routes in the cylinder set of `x : ℕ → β` at depth `n`
  that differ at position `n` iff `β` is nontrivial.
- `cylinder_next_differs` is the `Bool` case; `cylinder_next_forced` is its control on `ℕ → Unit`.
- `cylinder_agree_and_branch`: in Cantor space, at every `x` and every depth `n`, every route in the
  cylinder set agrees with `x` below `n`, and there exist two of them that differ at `n`. The first half is
  Mathlib's `PiNat.mem_cylinder_iff` and holds for any letter type. The root is depth 0, where Mathlib's
  `PiNat.cylinder_zero` gives all of Cantor space.
- § IV. A policy `σ : List β → β` reads the history so far, most recent letter first (Mathlib's
  `PiNat.res`), and returns the next letter. `cylResolve σ y n` copies `y` below `n` and asks `σ` from `n`
  on. `range_cylResolve`: the plays over all policies from the depth-`n` node of `y` are exactly its
  cylinder set. A route there that follows `σ` from `n` (`FollowsFrom σ n`) is the play
  (`eq_cylResolve_of_followsFrom`). `cylResolveMotion_isLanding_iff`: for fixed `σ` and `n` the map
  `y ↦ cylResolve σ y n` is an idempotent map (in ZP terms the UP leg of a die, `Motion.ofTotal` in
  `ZeroParadox/Die.lean`) whose fixed points, the landings, are the routes following `σ` from `n`, and two routes
  have the same play iff they share the depth-`n` node (`cylResolve_eq_iff`).
- § V. Going one level deeper along the letter `a` and then playing `σ` gives the play of `σ` from the node
  iff `a` is `σ`'s letter there (`cylSquare_iff`); for any other letter the play lands in a sibling
  cylinder set (`cylSquare_off_choice_sibling`). Over all policies, the depth-`n` plays are the union over
  letters of the depth-`n + 1` plays (`range_cylResolve_eq_iUnion`, Mathlib's `PiNat.iUnion_cylinder_update`).
  For nontrivial `β`, policy to play is not injective (`cylResolve_not_injective`), and copying the play
  back is a right inverse only (`cylResolve_copy_not_retraction`). Distinct letters give distinct children
  (`cylinder_children_ne`), each a strict subset of its parent (`cylinder_child_strict`), and the `σ`-child of
  the parent is a right inverse of child to parent only (`cylinder_child_not_section`).
- § VI. `missed_propagates`: if no path begins with the first `n` letters of a depth-`m` word, no path begins
  with the word. The pigeonhole bound beside it is Mathlib's `Fintype.card_le_of_surjective`.

## Directions

- `cylinder_next_differs_iff`, `cylResolve_eq_iff`, `cylResolveMotion_isLanding_iff` and `cylSquare_iff` are
  equivalences.
- Policy to play is a function; play to policy is existence only, witnessed by `w ↦ z w.length`
  (`cylResolve_copy_eq`). `range_cylResolve` is a set equation; for nontrivial `β` the map policy to play
  is not injective (`cylResolve_not_injective`, hypothesis `[Nontrivial β]`): `σ` is read only along its
  own play.
- Child to parent is a function (`cylinder_parent_child`); parent to child needs a letter. For nontrivial `β`
  two maps here are many-to-one: policy to play (`cylResolve_not_injective`, hypothesis `[Nontrivial β]`),
  and child to parent (two distinct letters give distinct children with one parent, `cylinder_children_ne`,
  hypothesis `a ≠ b`).
- `missed_propagates` runs one way, from a depth-`n` word to its depth-`m` extensions.
- Toward the root the routes merge: Mathlib's `PiNat.cylinder_anti` nests the cylinder sets, and in
  the word tree the prefixes of a word form a chain, and a nonempty word has one lower cover
  (`ZeroParadox/Category/IgnoranceSeam.lean` § VII; `btree_down_chain` in
  `ZeroParadox/Valuation/DoublingAndTree.lean`).

## Prior art

- Cylinder sets of a product space are standard; Mathlib: `PiNat.cylinder`, `PiNat.mem_cylinder_iff`,
  `PiNat.cylinder_zero`, `PiNat.cylinder_anti`, `PiNat.iUnion_cylinder_update`.
- `cylinder_next_differs_iff` is the standard fact that the full tree on `β` is perfect, every node a
  splitting node, iff `β` is nontrivial. Closest formal: `Descriptive.Tree.isSacksTree_top`
  (google-deepmind/formal-papers@e40841e, `PaperLib/SetTheory/Descriptive/SacksTree.lean`, source read),
  `[Nontrivial A] → IsSacksTree ⊤`, proved through `exists_pair_ne` as here. What is ours is the converse
  with the `Unit` control and the cylinder-set phrasing.
- § IV is the one-player case of a play in a Gale–Stewart game following a strategy. Closest formal:
  google-deepmind/formal-papers@92f7e90c, `PaperLib/SetTheory/FineStructureDeterminacy/GaleStewart/Basic.lean`
  (source read): `FollowsOne`, `strategicPlay`, uniqueness `eq_strategicPlay_of_followsOne_of_followsTwo`,
  and `eq_playAgainstTwo_of_followsTwo`. The length-indexed witness `fun s ↦ a (s.1.length / 2)` sits in
  the definition `playAgainstTwo`, which `eq_playAgainstTwo_of_followsTwo` uses; `cylResolve_copy_eq` uses
  the one-player form `w ↦ z w.length`. There every play starts at the empty history.
- The policy-free counterpart of `range_cylResolve` is `Cslib.ωSequence.cylinder_eq_prepend_range`
  (leanprover/cslib@573984db, `Cslib/Foundations/Data/OmegaSequence/Topology.lean`, source read, not
  elaborated): `xs.cylinder n = range (xs.take n ++ω ·)`, the cylinder set as the range over tails.
- What is ours is the reading over policies: the plays of all policies from the depth-`n` node are exactly
  its cylinder set. A formal statement of that form was not located as of 2026-12-08, searched as follows:
  theoremsearch and LeanExplore; GitHub code search in Lean, Agda, Coq and Isabelle; the local Reservoir
  index (dated 2026-12-06) for game, ordinal, descriptive and veblen; and grepped source archives of
  Hilbert-beinghappy/lean-descriptive-set-theory@a91633e, iehality/Hydra@fde0d1e and
  leanprover/cslib@573984db. Four repositories that code search surfaced were not grepped:
  facebookresearch/atlas-lean, pazz/2026-bounded-memory-strategies-lean, isabelle-prover/mirror-afp-devel
  and AndrasKovacs/misc-stuff. The textbook literature was not searched to completion.
- Mathlib's `Descriptive.Tree.subAt` is the residual tree at a node, regarded as the new root.

## Corpus neighbours

- The root of the word tree, the empty word, is ⊥ of the prefix order on words, `PrefixHist`'s `OrderBot`
  (`ZeroParadox/Computability/OffsetReader.lean` § V). The two roots, depth 0 of the cylinder sets and the
  empty word, are matched by `tapePrefix_prefix_iff` (`ZeroParadox/Order/DieBranches.lean` § I): the first
  `n` letters of `s` are a prefix of the first `n` of `t` iff `s` and `t` agree below `n`, and
  `tapePrefix s 0` is the empty word.
- For a relation `L` on a type `α` and a map `f : List Bool → α` carrying `L` as the prefix order
  (`L (f l) (f l') ↔ l <+: l'`), a different branch agreeing with a given one to depth `n` is
  `wordBranch_near` (`ZeroParadox/Order/DieBranches.lean`).

## Fences

- `Reading:` the root of the word tree, the empty word, is ⊥ of the prefix order; Tim's name for it is
  "agreement point" (2026-12-07). It is not `ZeroParadox/Information/Dial.lean` § X's "every tape is a local
  bottom", where a route is sent to ⊥ of `ℕ → Bool` by `xorOffset` under the pointwise order.
- `Reading:` (not a theorem, no genetics source read or cited) § VI reads a depth-`n` word as an ancestor
  `n` generations back and a path as one inherited segment; segments are modelled as unsplit.
- Nothing here is stated across carriers.
- Footprints: `cylinder_next_forced`, `missed_propagates`, `cylResolveHist`, `cylResolve`, `FollowsFrom`,
  `res_cylResolve` and `cylResolve_const_false` use no axioms; every other declaration uses at most
  `propext` and `Quot.sound`, with no `Classical.choice`. Stated with `⊂` on `Set`, `cylinder_child_strict`
  prints `Classical.choice`: measured 2026-12-08, the bare `h : s ⊂ t ⊢ s ⊂ t` on `Set ℕ` prints
  `[propext, Classical.choice, Quot.sound]`, so the `⊂` instance carries it and the file states the
  conjunction, which is its definition.
