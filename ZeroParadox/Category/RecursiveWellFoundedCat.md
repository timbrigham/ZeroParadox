# Recursive implies well-founded in a category with a subobject classifier: sources and scope

Prior art, scope and controls for `ZeroParadox/Category/RecursiveWellFoundedCat.lean`. The Lean file holds
the declarations, the Engineer's Take and the per-declaration glosses.

## Source and what is transcribed

Adámek, Milius, Moss, *On Well-Founded and Recursive Coalgebras*, arXiv:1910.09401v2 (16 Feb 2020),
on disk under `.claude-local/papers/`:

* p. 31, § 8 opening: the converse of the General Recursion Theorem needs `F` to preserve inverse
  images, plus either universally smooth monomorphisms and a pre-fixed point (Thm 8.1), or a
  subobject classifier (Thm 8.6).
* p. 33, Rem 8.5(1): the subobject classifier, pullback square (8.2).
* p. 34, **Thm 8.6 (Taylor)**: "Let F be an endofunctor preserving inverse images on a finitely
  complete category with a subobject classifier. Then every recursive F-coalgebra is well-founded."
  AMM credit it to Taylor, *Towards a unified treatment of induction I*, Rem 3.8 (that preprint not
  retrieved). Taylor states it in *Well-founded coalgebras and recursion* (a preprint; the copy
  consulted carries no publication details), Proposition 111, p. 6, in a topos: a coalgebra obeying the
  recursion scheme for every algebra structure on the subobject classifier
  is well-founded (credited there to Mikkelsen and Osius). The Lean proof uses uniqueness only at
  `classifierAlgebra`, one algebra on the classifier: one instance of Prop 111's hypothesis, which ranges
  over every algebra structure on the classifier and, as stated on p. 6, carries no inverse-image
  hypothesis on the functor; the Lean additionally assumes inverse-image preservation.
  The proof pastes three pullbacks, shows `b̂ = F̂t · F b̂ · α` for any fixed point `b` of next
  time, and concludes `b̂ = îd_A` from recursion. `χ_nextTimeCat_arrow` is that pasting, stated for
  every subobject rather than only fixed points; `isWellFoundedCoalgCat_of_isRecursiveCoalgCat` is
  the conclusion.
* p. 34, Cor 8.7: for every Set functor preserving inverse images, well-founded ⟺ parametrically
  recursive ⟺ recursive. Only the recursive ⇒ well-founded half is new here
  (`isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types`); the polynomial-functor equivalence was
  already `isRecursiveCoalgCat_iff_isWellFoundedCoalgCat` (`ZeroParadox/Category/NextTimeCategorical.lean`).
* p. 35, Ex 8.8: the inverse-image hypothesis cannot be dropped (functor `R` of Ex 2.3(5), the
  recursive coalgebra of Ex 3.6, with `∅` a cartesian subcoalgebra). Built in
  `ZeroParadox/Category/RecursiveWellFoundedControl.lean`.

## Hypotheses, compared with AMM's

AMM assume a finitely complete category. The Lean assumes `[HasPullbacks C]` and a
`Subobject.Classifier C` (Mathlib, `Mathlib/CategoryTheory/Subobject/Classifier/Defs.lean`); a
terminal object comes with the classifier, so this is no stronger than AMM's. `PreservesInverseImages`
asks that `F` send every pullback square whose bottom edge is a monomorphism to a pullback square;
that it implies preservation of monomorphisms is `PreservesInverseImages.preservesMonomorphisms`.
The main theorem also takes the instance `[F.PreservesMonomorphisms]`, because the predicate
`IsWellFoundedCoalgCat` is stated with it; the instance is a `Prop`, so any proof of it serves.

## Library search

A formal statement of AMM Thm 8.6 (recursive ⇒ well-founded, with a subobject classifier or on
`Set`): not located as of 2026-11-29, searched as follows (the 2026-11-28 build-side pass, then the
§ 2-CS code search of `tools/process/prior-art.md`, run 2026-11-29).

* Pinned Mathlib (2026-11-28): grep of `Mathlib/CategoryTheory` for "inverse image" and `PreservesInverseImages`
  (no functor-level class); `HasSubobjectClassifier` instances only for presheaf and sheaf
  categories (`Mathlib/CategoryTheory/Topos/Sheaf.lean`), none for `Type u`.
* theoremsearch (informal and formal phrasings): AMM Thm 8.6, Cor 8.7, Thm 8.12 (Vec_K); Urbat–Wißmann
  arXiv:2507.18539 Prop (well-founded ⇒ recursive, lfp categories); Alexandru–Urbat–Wißmann
  arXiv:2512.10748 Thm 2.8, p. 7 (for `Set^I`: well-founded ⇒ recursive, and with preimage preservation
  recursive ⇒ well-founded), stated on paper as a special case of the recursion theorem of
  Adámek–Milius–Moss, *Initial Algebras and Terminal Coalgebras*, Cambridge Tracts in Theoretical
  Computer Science, CUP 2025 (Cor. 8.5.5, 8.6.9, as AUW cite it; the book was not opened). AUW's Cubical
  Agda formalization covers their main result, every coalgebra for a well-founded functor is recursive,
  and selected case studies; their p. 3 says the results on well-founded coalgebras are not formalized.
  No formal (Lean) statement of Thm 8.6 returned.
* GitHub code search, 2026-11-29 (`mcp__github__search_code`, `perPage` 10; every result
  `incomplete_results: false`):
  * `"recursive coalgebra" well-founded` with `extension:lean -repo:timbrigham/ZeroParadox`: 4
    (3 zariuq/MeTTapedia, 1 GregoryGelfond/zetesis, a table row naming a walk a recursive coalgebra,
    unrelated); `extension:agda` 0; `extension:lagda` 0; `extension:md agda` 2 (prose citations of
    Alexandru–Urbat–Wißmann, no code); `extension:v Lemma` 1 (dcastrop/rocq-hylomorphisms, below);
    `extension:thy` 0. `"recursive coalgebra" extension:lagda` 0; `"recursive coalgebra"
    extension:thy` 0.
  * `"subobject classifier"` with coalgebra terms: `extension:lean` (`recursive coalgebra`) 0;
    `extension:agda` (`coalgebra well-founded`) 0; `extension:md agda` (`coalgebra`) 26, top 10 read,
    none a formalization; `extension:v` (`recursive coalgebra`) 0; `extension:thy` (`recursive
    well-founded`) 0. `Subobject.Classifier Coalgebra extension:lean -repo:timbrigham/ZeroParadox` 1
    (an import list).
  * `"inverse images" recursive well-founded coalgebra`: `extension:lean` 0, `extension:v` 0,
    `extension:thy` 0.
  * Declaration idioms: `IsRecursive IsWellFounded Coalgebra extension:lean` 3 (all MeTTapedia);
    `Recursive WellFounded Coalgebra extension:agda` 0; `recursive coalgebra wellfounded extension:md
    agda` 17 (prose, no development); `recursive coalgebra well_founded Qed extension:v` 6
    (rocq-hylomorphisms, and five CakeML `llist` imports); `Taylor recursive well-founded coalgebra
    extension:agda` 0.
* Known-adjacent repositories, read at a commit:
  * **zariuq/MeTTapedia@7d2656ba** (Lean; head 2026-11-26), `Coalgebra/InitialFinal/`, 5 `.lean`
    files. `repo:` query `IsRecursive IsWellFounded`: 3 files. `Recursive.lean` (read whole
    2026-11-28) has `wellFounded_solution_unique`; `QPFMeet.lean` has `uniform_wellFounded_recursive`
    (well-founded ⇒ recursive for a uniform QPF, the direction OPPOSITE to this file's).
    `Controls.lean` (read whole 2026-11-29) has `twoPoint_recursive`, `twoPoint_not_wellFounded` and
    `offDiagonal_preserves_monomorphisms`: AMM–Milius–Moss–Sousa *Well-pointed coalgebras* Ex 2.34, a
    recursive, not well-founded coalgebra for a mono-preserving functor on `Type u`. That is the
    nearest formalized control to this file's Ex 8.8 control (`ZeroParadox/Category/RecursiveWellFoundedControl.lean`): preserving monomorphisms is not enough
    for recursive ⇒ well-founded. Whether `OffDiagonal` preserves inverse images is not checked here.
    No recursive ⇒ well-founded theorem in these files.
  * **agda/agda-categories@ade267a5** (Agda; head 2026-11-08): `repo:` queries `Recursive Coalgebra` 0,
    `WellFounded Coalgebra` 0.
  * **dcastrop/rocq-hylomorphisms@72d23038** (Rocq), `theories/Core/FCoalgebra.v` read whole:
    `RecP_well_founded : RecP c <-> well_founded (child c)`. There `RecF` is an inductive
    accessibility predicate over container positions, so "recursive" is defined as well-foundedness
    of the child relation and the equivalence is definitional unfolding; it does not state AMM's
    universal-property recursion, a subobject classifier, or inverse images. `repo:` query
    `well_founded RecP`: 2 (that file and `paper/paper.tex`).
  * **um-catlab/cubical-categorical-logic@6477cca7** (Cubical Agda; head 2026-11-19): `repo:` query
    `Recursive coalgebra` 2: `Cubical/Categories/Displayed/Instances/FunctorAlgebras/Recursive.agda`
    (`isRecursiveCoalgebra`, `trivial→recursive`) and `Cubical/Categories/Direct/LocallyContractive.agda`
    (every coalgebra recursive for a locally contractive functor); neither file was read whole.
    `WellFounded` 4, all order-theoretic (`Cubical/Induction/WellFounded/More.agda`,
    `Cubical/Categories/Direct/*`).
  * **t-wissmann/Initial-Algebras-Unchained@9bb8d3e2** (Agda), tree read: 29 `.agda` files under `src/`,
    including `src/Coalgebra/Recursive.agda`, none named for well-foundedness; `repo:` query
    `well-founded` 0. t-wissmann/agda-bats4cats@d8d44bd9: tree read, 22 `.agda` files, none on
    recursive or well-founded coalgebras.
  * **martinescardo/TypeTopology** (Agda, `.lagda`): `repo:` query `recursive coalgebra` 4, all on
    the conatural numbers and the delay monad (final coalgebras), none on recursive ⇒ well-founded.
  * Alexandru–Urbat–Wißmann's Cubical Agda development (arXiv:2512.10748): not located on GitHub as of
    2026-11-29, searched as follows: repository searches `recursive coalgebras agda`, `well-founded
    functors agda` and `intrinsically correct algorithms` returned 0, 0 and 3 unrelated repositories,
    and `user:t-wissmann agda` returned the two repositories above. The paper itself locates it, p. 3:
    arxiv.org/src/2512.10748v3/anc/html/index.html (the arXiv ancillary files),
    git8.cs.fau.de/software/intrinsically-recursive and Zenodo 10.5281/zenodo.19628996. The ancillary
    index was read 2026-11-29 (fetched and summarized, the Agda sources not opened): its modules are
    `InductOn`, `StdLibNatOrderIsCubicalWF`, `Util`, `Plain-Utils`, `ListNonEmptyDecompositions`,
    `AllInhabitants`, `Paper`, `Cubical.Categories.Functor.Algebra`,
    `Cubical.Categories.Functor.RecursiveCoalgebra`, `Cubical.Categories.Functor.Coalgebra`,
    `IntrinsicallyRecursiveCoalgs`, `GCD`, `QuickSort.QuickSort`, `Context-Free-CNF-Grammar` and `CYK`;
    the paper's Thm 3.7 (a well-founded functor makes every coalgebra recursive) is
    `Paper.F-wf⇒F-coalgs-recursive`, and no entry states recursive ⇒ well-founded. NOT RUN: git8
    (2026-11-29, its TLS certificate expired) and the Zenodo record (a docker image). Its Thm 2.8 for
    `Set^I` is the nearest published statement located, stated informally.

## Controls

* `not_isWellFoundedCoalgCat_selfLoop`: for the identity functor, the self-loop `(PUnit, 𝟙)` is not
  well-founded; every subobject is a fixed point of next time, the empty one included.
* The `example` after it: the theorem's contrapositive re-derives that the self-loop is not recursive,
  a second route to the direct two-solution proof in `NextTimeCategorical.lean` § VI.
* AMM Ex 8.8, the control showing the inverse-image hypothesis is load-bearing:
  `not_preservesInverseImages_distinctPairFunctor` (`ZeroParadox/Category/RecursiveWellFoundedControl.lean`). A related
  formalized control exists elsewhere: zariuq/MeTTapedia `twoPoint_not_wellFounded` (Library search,
  above).

## Footprints

Every declaration is `[propext, Classical.choice, Quot.sound]`, including the definition
`PreservesInverseImages`: `IsPullback` and `Subobject` carry `Classical.choice` in their types.
Nothing here is claimed choice-free.
