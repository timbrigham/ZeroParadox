# Well-founded and recursive coalgebras: prior statements and prior formalizations

Ride-along for `ZeroParadox/Category/WellFoundedCoalgebra.lean` §§ VI–VII. The Adámek–Milius–Moss
citations (arXiv:1910.09401v2) and Taylor sit in the section headers; this file holds the closest prior
statement, the closest prior formalizations, and what the sections add beside them.

## Closest prior statement

J.-B. Jeannin, D. Kozen, A. Silva, *Well-founded coalgebras, revisited*, Math. Struct. in Comp.
Science, doi:10.1017/S0960129515000481 (author copy read 2026-11-28).

- Functor class (p. 7): multi-sorted polynomial functors on `Set^V`, "with infinite (countable and
  uncountable) product and sum"; Thm 3.3 "generalizes (Adámek et al. 2007) to the non-finitary case".
- Thm 3.3 (pp. 9–10): for an `F`-coalgebra `C` the following are equivalent: (i) `C` is well founded,
  (ii) the induction principle holds, (iii) a unique coalgebra morphism `C → wf R`, (iv) a unique
  coalgebra-algebra morphism into every algebra, (v) a unique PARAMETERIZED coalgebra-algebra morphism
  into every algebra. On paper, that is both directions of `isRecursiveCoalg_iff` and the parametric
  form `isParamRecursiveCoalg_of_isWellFoundedCoalg`, at any arity.
- Their well-foundedness is "all directed E-paths are finite" (p. 8). Their footnote (p. 10): the
  implication (i) ⇒ (ii) "requires the axiom of dependent choice". The Lean does not use their
  definition: it uses AMM's next-time well-foundedness (Def 4.3, `IsWellFoundedCoalg`, § II), proved
  equivalent to accessibility of the child relation (`isWellFoundedCoalg_iff_wellFounded`, § VI) at
  `[propext, Quot.sound]`, without `Classical.choice`.

## Prior formalizations

- **Rocq, containers.** D. Castro Perez, M. Paviotti, M. Vollmer, *Program Optimisations via
  Hylomorphisms for Extraction of Executable Code*, ITP 2025, LIPIcs 352, 32:1–32:20,
  doi:10.4230/LIPIcs.ITP.2025.32 (read pp. 1–11). Polynomial functors are encoded as containers
  (§§ 2.5, 3.1), the counterpart of Lean's `PFunctor`. § 3.4 p. 32:9: `RecF`, an inductive termination
  predicate, and `RCoalg`, a coalgebra with `forall x, RecF c x`. P. 32:10:
  `hylo_uniq (g : Alg F B) (h : RCoalg F A) (f : A ~> B) : f =e hylo g h <-> f =e g \o fmap f \o h`.
  Abstract: the formalisation "is fully axiom-free". Code: dcastrop/rocq-hylomorphisms at commit
  `72d23038d3d04985c2158ba59b8a32928953d1bb`, `theories/Core/FCoalgebra.v` (the paper's supplementary link names
  `dcastrop/coq-hylomorphisms`): `child`, `RecF_Acc : RecF c x <-> Acc (child c) x` and
  `RecP_well_founded : RecP c <-> well_founded (child c)`. Read, not elaborated. So the forward
  direction (terminating ⇒ exactly one solution) and the child-relation accessibility shape are
  formalized there. Alexandru–Urbat–Wißmann, arXiv:2512.10748, cite it ("[14, § 3.4]").
- **Lean, uniform QPFs.** zariuq/MeTTapedia at commit `7d2656ba3c9502b8049e6f821dc493c6936f4986`,
  directory `lean/mettapedia/Mettapedia/Coalgebra/InitialFinal/`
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

## What §§ VI–VII add beside them

The mathematics of §§ VI–VII is on paper in Jeannin–Kozen–Silva Thm 3.3 and AMM. What is added is a
Lean formalization, measured `[propext, Quot.sound]` (table below), of:

- § VI: `isWellFoundedCoalg_iff_wellFounded`, the equivalence of next-time well-foundedness
  (`IsWellFoundedCoalg`, AMM Def 4.3, defined in § II) with accessibility of the child relation. On
  paper this is the `PFunctor` case of MeTTapedia's uniform-QPF `isWellFounded_iff_accessible`
  (`QPFMeet.lean` at the commit above): a polynomial functor is a uniform QPF with `abs` and `repr`
  the identity. The corpus instance `pfunctorQPF` (`ZeroParadox/Computability/NatListRegime.lean`)
  gives `QPF P.Obj`, with no uniformity proof beside it, and the specialization was not elaborated. A
  uniform-QPF instance for univariate `PFunctor` was not located in the pinned Mathlib as of
  2026-11-29, searched as follows: grep of `Mathlib/Data/QPF` for QPF instances, which finds only the
  multivariate `MvPFunctor.instMvQPFObj`. What § VI adds is the statement at `PFunctor` in this
  corpus's Lean, footprint `[propext, Quot.sound]`, measured below. That footprint is not a delta for
  § VI: MeTTapedia's `isWellFounded_iff_accessible`, reconstructed verbatim from that commit on this
  corpus's pinned Mathlib (2026-11-29), also prints `[propext, Quot.sound]`; that measures a
  reconstruction, not their build at their own pin.
- § VII, forward: `isRecursiveCoalg_of_isWellFoundedCoalg`, the Lean counterpart at `PFunctor` of
  Castro Perez–Paviotti–Vollmer's `hylo_uniq`, and the polynomial-functor case of MeTTapedia's
  uniform-QPF `uniform_wellFounded_recursive`.
- § VII, parametric: `IsParamRecursiveCoalg` and `isParamRecursiveCoalg_of_isWellFoundedCoalg` (AMM
  Thm 7.2; JKS Thm 3.3(v)).
- § VII, converse: `isWellFoundedCoalg_of_isRecursiveCoalg` (AMM Thm 8.6, Taylor's argument; JKS Thm
  3.3 (iv) ⇒ (iii) ⇒ (i)) and `isRecursiveCoalg_iff`.

The parametric form and the converse were not located in rocq-hylomorphisms or MeTTapedia as of
2026-11-28, searched as follows:

- rocq-hylomorphisms: GitHub code search `repo:dcastrop/rocq-hylomorphisms RecP` (7 files, results
  complete), where no lemma concludes `RecP` from uniqueness of solutions. `theories/Core/FCoalgebra.v`
  was read whole at `72d23038d3d04985c2158ba59b8a32928953d1bb`. Its `RecP_well_founded` is the accessibility characterization, and its
  `fin_ana_rcoalg` concludes `RecP` from finiteness of the unfolding, not from uniqueness.
- MeTTapedia: GitHub code search `repo:zariuq/MeTTapedia IsRecursive IsWellFounded` (3 files, results
  complete) and a read of the files named above.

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
