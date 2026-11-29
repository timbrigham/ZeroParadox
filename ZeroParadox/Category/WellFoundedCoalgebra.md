# Well-founded and recursive coalgebras: prior Lean

Ride-along for `ZeroParadox/Category/WellFoundedCoalgebra.lean` §§ VI–VII. The literature citations
(Adámek–Milius–Moss arXiv:1910.09401v2, Taylor, Jeannin–Kozen–Silva) sit in the section headers; this
file holds the closest prior formalization and what the sections add beside it.

## Prior formalization

zariuq/MeTTapedia at commit `7d2656ba3c9502b8049e6f821dc493c6936f4986`, directory
`lean/mettapedia/Mettapedia/Coalgebra/InitialFinal/`
(<https://github.com/zariuq/MeTTapedia/tree/7d2656ba3c9502b8049e6f821dc493c6936f4986/lean/mettapedia/Mettapedia/Coalgebra/InitialFinal>),
read through the GitHub contents API; not elaborated here.

- `Recursive.lean`: `IsRecursive (V : Coalgebra F) : Prop` (every algebra has exactly one solution,
  AMM Def 3.2, for `F : Type u ⥤ Type u`) and `wellFounded_solution_unique` (uniqueness of solutions
  out of a well-founded coalgebra, every endofunctor of types).
- `QPFMeet.lean`, for a uniform QPF (`hU : QPF.IsUniform`):
  `isWellFounded_iff_accessible : IsWellFounded V ↔ accessible V = Set.univ`,
  `wellFounded_child : IsWellFounded V → WellFounded (child V)`, and
  `uniform_wellFounded_recursive : IsWellFounded V → IsRecursive V`. Its existence half takes a support
  witness with `Classical.choose` (`QPFMeet.lean` lines 206–220 at that commit).
- `Controls.lean`: `twoPoint_recursive` and `twoPoint_not_wellFounded`, a recursive coalgebra that is
  not well-founded, on a two-point carrier for the file's functor `OffDiagonal`.

## What §§ VI–VII add beside it

- § VI (`isWellFoundedCoalg_iff_wellFounded`) and the forward half of § VII
  (`isRecursiveCoalg_of_isWellFoundedCoalg`) are the polynomial-functor case of the uniform-QPF results
  above, measured `[propext, Quot.sound]`.
- The parametric form, `IsParamRecursiveCoalg` and `isParamRecursiveCoalg_of_isWellFoundedCoalg`.
- The converse `isWellFoundedCoalg_of_isRecursiveCoalg` (AMM Thm 8.6, Taylor's argument) and
  `isRecursiveCoalg_iff`.
- In MeTTapedia neither the parametric form nor the converse was located as of 2026-11-28, searched as
  follows: GitHub code search `repo:zariuq/MeTTapedia IsRecursive IsWellFounded` (3 files, results
  complete), and a read of the three files above.

## Axiom footprints of §§ VI–VII

Measured 2026-11-28 by `#print axioms` (the file's `PurityCheck` section); continues the table in the
file's "Axiom Purity Check" block.

```
childRel / IsRecursiveCoalg / IsParamRecursiveCoalg          no axioms
nextTime_acc_childRel / isWellFoundedCoalg_iff_wellFounded   [propext, Quot.sound]      <- § VI, CHOICE-FREE
wfPart_eq_acc                                                [propext, Classical.choice, Quot.sound]  -- via wfPart
isRecursiveCoalg_of_isWellFoundedCoalg                       [propext, Quot.sound]      <- § VII, CHOICE-FREE
isParamRecursiveCoalg_of_isWellFoundedCoalg                  [propext, Quot.sound]
isWellFoundedCoalg_of_isRecursiveCoalg                       [propext, Quot.sound]
isRecursiveCoalg_iff                                         [propext, Quot.sound]
```
