# The fork schema: sources and prior art

Ride-along for `ZeroParadox/Settheory/ForkSchema.lean`. The Lean file holds the declarations and a
`Statement:` per declaration; this file holds the citations and the prior art. The QPF sibling
`canonicalCmp` is in `ZeroParadox/Category/SeamComparisonMap.lean`.

## Sources

- **Lambek's lemma** (the structure map of an initial algebra is an isomorphism; Mathlib
  `Algebra.Initial.str_isIso`, whose inverse `Algebra.Initial.strInv` builds `initialAsCoalgebra`):
  J. Lambek, *A fixpoint theorem for complete categories*, Math. Z. 103 (1968), 151–161. Bibliographic
  data only; the paper's text was not retrieved.
- **Algebraic compactness, functor form**: M. Barr, *Algebraically compact functors*, J. Pure Appl.
  Algebra 82 (1992), 211–231, doi:10.1016/0022-4049(92)90169-G. Introduction: Barr defines a FUNCTOR to
  be algebraically compact when the canonical arrow from the initial algebra to the terminal coalgebra
  is an isomorphism. `ForkCollapses` is that condition, stated at chosen data.
- **Algebraic compactness, category form**: P. J. Freyd, *Algebraically complete categories*, in
  *Category Theory (Como, 1990)*, Lecture Notes in Math. 1488, Springer (1991), 95–104. Per Barr's
  Introduction, Freyd's term names a CATEGORY in which that arrow is an isomorphism for every
  endofunctor. Freyd's text was not retrieved.

## Prior art in Lean

- **§ II, the initial-algebra half.** zariuq/MeTTapedia at commit
  `7d2656ba3c9502b8049e6f821dc493c6936f4986`, file
  `lean/mettapedia/Mettapedia/GSLT/OpenEnded/ClosureSystems.lean` (first committed 2026-10-20),
  <https://github.com/zariuq/MeTTapedia/blob/7d2656ba3c9502b8049e6f821dc493c6936f4986/lean/mettapedia/Mettapedia/GSLT/OpenEnded/ClosureSystems.lean>,
  declares `lfpAlgebra (T : L →o L) : Endofunctor.Algebra T.monotone.functor`,
  `lfpIsInitial (T : L →o L) : Limits.IsInitial (lfpAlgebra T)` and
  `lfpAlgebra_str_isIso (T : L →o L) : IsIso (lfpAlgebra T).str`. This file's `lfpAlgebra` and
  `lfpIsInitial` are the same construction with the same proof term, over `f.toFunctor`.
- **§ IV, Lambek's lemma for a terminal coalgebra** (`IsTerminalCoalgebra.str_strInv`,
  `IsTerminalCoalgebra.strInv_str`): agda/agda-categories at commit
  `ade267a5a02688fb97ec9d6e03ab6192be94439e`, `src/Categories/Category/Construction/F-Coalgebras.agda`,
  module `CoLambek`, `colambek : A ≅ F₀ A` (`--without-K --safe`), the same statement obtained from
  `Lambek` through `coIsTerminal⇒Initial`. Here it is proved directly from `IsTerminalCoalgebra`.
- **Beside that instance, this file has**: the dual `gfpCoalgebra` / `gfpIsTerminal`; the comparison
  `forkComparison` with `forkCollapses_iff_lfp_eq_gfp` and `forkCollapses_iff_existsUnique_fixed`; and
  the `Classical.choice`-free restatement of § IV.
- A Mathlib map from an initial algebra to a terminal coalgebra: not located as of 2026-11-28, searched
  as follows: lean-explore (two phrasings, at the 2026-11-28 prior-art review) and a grep of the pinned
  Mathlib's `Mathlib/CategoryTheory/Endofunctor/Algebra.lean` for an initial-to-terminal comparison.
