# The fork under duality: sources and prior mechanizations

Ride-along for `ZeroParadox/Settheory/ForkDuality.lean`. The Lean file holds the declarations and a
`Statement:` per declaration; this file holds the citations, the closest prior mechanizations, and what
the file adds beside them.

## Sources

- nLab, "algebraically compact category", Proposition (Freyd): if `C` is algebraically compact, so is
  `Cᵒᵖ`. Freyd, *Algebraically complete categories*, Category Theory (Como, 1990), Lecture Notes in Math.
  1488, Springer (1991), 95–104; Freyd's text was not retrieved, the attribution is nLab's.
- The Cpo-enriched form: Peressotti, *Endofunctors modelling higher-order behaviours*, arXiv:1602.06221,
  Cor 2.5 ("Cpo-algebraically compact" categories).

## Prior mechanizations

- **agda-categories** at commit `ade267a5a02688fb97ec9d6e03ab6192be94439e` (`--without-K --safe`):
  - `src/Categories/Functor/Duality.agda`: `coF-Algebra⇒F-Coalgebra : F-Algebra Fop → F-Coalgebra F`
    and `F-Coalgebra⇒coF-Algebra : F-Coalgebra F → F-Algebra Fop`, with the morphism conversions. These
    are § I's `algebraOpToCoalgebra` and `coalgebraToAlgebraOp`.
  - `src/Categories/Category/Construction/F-Coalgebras.agda`: `coIsTerminal⇒Initial : IsTerminal
    (F-Coalgebras F) T → IsInitial (F-Algebras (Functor.op F)) (F-Coalgebra⇒coF-Algebra T)`, which is
    § I's `isInitialOp`. It is declared `private` there, so it is not part of the library's exported
    interface. Module `CoLambek` derives `colambek : A ≅ F₀ A` for a terminal coalgebra from
    `Lambek` through it.
  - The other direction, `isTerminalOp` (an initial algebra as a terminal `F.op`-coalgebra), was not
    located there as of 2026-11-28, searched as follows: GitHub code search
    `repo:agda/agda-categories IsInitial F-Coalgebras` (2 hits, results complete) at the 2026-11-28
    prior-art review, and a read of the two files above.
- **MeTTapedia**, zariuq/MeTTapedia at commit `7d2656ba3c9502b8049e6f821dc493c6936f4986`,
  `lean/mettapedia/Mettapedia/Coalgebra/InitialFinal/Recursive.lean`:
  `meeting_underlying_eq {A : Algebra F} (hA : Limits.IsInitial A) {T : Coalgebra F}
  (hT : Limits.IsTerminal T) : (hT.from (coalgebraOfInitial hA)).f = (hA.to (algebraOfTerminal hT)).f`,
  for `F : Type u ⥤ Type u`: the coalgebra map out of the initial algebra read as a coalgebra equals the
  algebra map into the terminal coalgebra read as an algebra. That is the `key` step of
  `forkComparisonCF_op`. Read through the GitHub contents API; not elaborated here.

## What this file adds beside them

- Both directions of the transport (`isInitialOp` and `isTerminalOp`), for any category.
- The comparison equation `forkComparisonCF_op`: the `F.op` comparison is the `F` comparison read in
  `Cᵒᵖ`, for any category, over the explicit universal properties of
  `ZeroParadox/Settheory/ForkSchema.lean` § IV, with no `Classical.choice` (the file's purity block).
- Self-duality of collapse, `forkCollapsesCF_op_iff_op` and `forkCollapsesCF_op_iff`.
- The lattice corollary `collapse_dual_iff`, the clamp family, and the controls in § III.
