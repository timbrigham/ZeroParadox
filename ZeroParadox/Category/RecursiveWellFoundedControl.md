# The control for recursive implies well-founded: sources, the corrected functor, prior formalization

Sources, scope and the library search for `ZeroParadox/Category/RecursiveWellFoundedControl.lean`. The Lean
file holds the declarations, the Engineer's Take and the per-declaration glosses.

## Source and what is transcribed

Adámek, Milius, Moss, *On Well-Founded and Recursive Coalgebras*, arXiv:1910.09401v2 (16 Feb 2020):

* p. 5, Ex 2.3(5): the set functor `R X = {(x, y) ∈ X × X : x ≠ y} + {d}`. Here `DistinctPairObj X` is
  `Option {p : X × X // p.1 ≠ p.2}`, with `d` read as `none`.
* p. 12, Ex 3.6: `C = {0, 1}`, `γ(0) = γ(1) = (0, 1)`, recursive, with unique solution the constant map at
  `α(d)`. Here `C` is `ULift Bool`, `0` is `false`, and the coalgebra is `distinctPairCoalg`. AMM cite
  their reference [1] for the example; that reference was not opened.
* p. 35, Ex 8.8: `R` preserves monomorphisms and not inverse images, and `(C, γ)` is not well-founded
  because `∅` is a cartesian subcoalgebra. Built here as `preservesMonomorphisms_distinctPairFunctor`,
  `isRecursiveCoalgCat_distinctPairCoalg`, `not_isWellFoundedCoalgCat_distinctPairCoalg` (the empty
  subobject is a fixed point of next time) and `not_preservesInverseImages_distinctPairFunctor`.
* p. 5, the pullback AMM give after Ex 2.3(5) (`∅`, `{0}`, `{0, 1}`, `{0, 1}`, drawn with `const₁` as the
  bottom edge) is the second-route `example` in § III, which does not use recursion. In Mathlib's
  `IsPullback fst snd f g` convention the same square has `const₁` as the right edge `f` and the mono
  picking `0` as the bottom edge `g`, the edge `PreservesInverseImages` requires to be mono.

### The printed definition of `R f` is ill-typed

As printed, `Rf(x, y) = d` if `f(x) ≠ f(y)`, and `(f(x), f(y))` otherwise. The second case sends a pair to
`(f(x), f(y))` exactly when `f(x) = f(y)`, which is not an element of `R Y`. The two cases are swapped.
The intended functor, which the Lean builds, is `R f (x, y) = (f x, f y)` when `f x ≠ f y` and `d`
otherwise (`distinctPairMap`, with `distinctPairMap_some_of_eq` and `distinctPairMap_some_of_ne` for the
two cases). Ex 3.6's computation (the constant map at `α(d)` is a solution, and any solution identifies
`0` and `1`) and the pullback after Ex 2.3(5) (`R const₁` merges `(0, 1)` with `d`) both require that
reading.

## Hypotheses

The main theorem of `ZeroParadox/Category/RecursiveWellFoundedCat.lean` takes `PreservesInverseImages F`
and the instance `[F.PreservesMonomorphisms]`. This file supplies the instance for `R` and refutes the
predicate, so the control is stated against that theorem's own hypotheses, in its own predicates
`IsRecursiveCoalgCat` and `IsWellFoundedCoalgCat` (`ZeroParadox/Category/NextTimeCategorical.lean`).

## Prior formalization

* **zariuq/MeTTapedia@7d2656ba** (Lean, MIT), `lean/mettapedia/Mettapedia/Coalgebra/InitialFinal/Controls.lean`,
  read whole 2026-11-29: `OffDiagonal`, `offDiagonalFunctor`, `twoPoint`, `twoPoint_recursive`,
  `twoPoint_not_wellFounded` and `offDiagonal_preserves_monomorphisms`. Its docstring credits the
  coalgebra to Adámek, Milius, Moss and Sousa, *Well-pointed coalgebras*, Ex 2.34. It states recursion
  as `IsRecursive` and well-foundedness as the inductive-subset `IsWellFounded` of that development.
* **zariuq/MeTTapedia pull request #1** (open, head `timbrigham/MeTTapedia@a186fdb9`), new file
  `lean/mettapedia/Mettapedia/Coalgebra/InitialFinal/RecursiveWellFounded.lean`, read whole 2026-11-29:
  `offDiagonal_not_preservesInverseImages`, the contrapositive of its `recursive_wellFounded` applied to
  `twoPoint_recursive` and `twoPoint_not_wellFounded`. That pull request is a port of
  `RecursiveWellFoundedCat.lean` into MeTTapedia.

This file was written from AMM's text, not from that code. Differences: `R X` is AMM's coproduct
(`Option` of a subtype) rather than a new inductive type; the predicates are the subobject ones
(`IsWellFoundedCoalgCat`, failure witnessed by the empty subobject as a fixed point of `nextTimeCat`);
and § III carries a second route through AMM's pullback that does not pass through recursion.

## Library search

A formalization of AMM Ex 8.8 other than the MeTTapedia code above: not located as of 2026-11-29,
searched as follows.

* Our corpus: grep of `ZeroParadox/` for `OffDiagonal`, `offDiagonal`, `Ex 8.8`, `Example 3.6`,
  `PreservesInverseImages`: hits only in `RecursiveWellFoundedCat.lean`/`.md` (the gap this file fills)
  and `WellFoundedCoalgebra.md` (a citation of MeTTapedia's `Controls.lean`).
* Pinned Mathlib: grep of `Mathlib/CategoryTheory` for `PreservesInverseImages`, `inverse image`,
  `recursive coalgebra`, `IsRecursive`: 11 hits in 10 files, all inverse images of morphism properties,
  object properties or sieves; none on functors or coalgebras.
* GitHub code search, 2026-11-29 (`mcp__github__search_code`, `perPage` 10, every result
  `incomplete_results: false`): `"recursive" "not well-founded" coalgebra "inverse images"
  extension:lean` 0; `"inverse images" "monomorphisms" recursive extension:lean` 0;
  `twoPoint_not_wellFounded extension:lean` 1 (MeTTapedia `Controls.lean`); `"inverse images" coalgebra
  recursive extension:agda` 0; same with `extension:md agda` 3 (prose, none a formalization);
  `extension:v` 0; `extension:thy` 0. A `repo:timbrigham/MeTTapedia` query for
  `offDiagonal_not_preservesInverseImages` returned 0 with `incomplete_results: true` (fork not indexed);
  the declaration was read from the pull request's head commit instead.
* Adjacent recursive-coalgebra formalizations, located by code search 2026-11-29 (hits read at the
  fragment level, not at a commit): Agda `t-wissmann/Initial-Algebras-Unchained`
  (`src/Coalgebra/Recursive.agda`, recursive coalgebras in a general category; `repo:` query `recursive`
  11 hits) and `um-catlab/cubical-categorical-logic`
  (`Cubical/Categories/Displayed/Instances/FunctorAlgebras/Recursive.agda`); Rocq
  `dcastrop/rocq-hylomorphisms` (`theories/Core/FCoalgebra.v`, a recursive coalgebra is well-founded for
  its child relation, `"recursive coalgebra" well-founded language:Coq` 1 hit). None of these fragments
  states Ex 8.8 or a functor preserving monomorphisms but not inverse images.
* theoremsearch, 2026-11-29: two informal phrasings returned AMM Cor 8.7, Thm 8.6, Thm 8.1, Ex 3.6 and
  Alexandru–Urbat–Wißmann arXiv:2512.10748 Thm 2.8; the `formality: "formal"` phrasing (`recursive
  coalgebra not well-founded counterexample`) returned five unrelated Mathlib declarations.

## Footprints

Every declaration except `DistinctPairObj` is `[propext, Classical.choice, Quot.sound]` (`#print axioms`).
`distinctPairMap` decides `f x = f y` through `Classical.propDecidable`, and every later declaration
depends on `distinctPairMap`; where else choice enters each footprint was not traced. Nothing here is
claimed choice-free.
