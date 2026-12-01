# Prior art and citations for `ZeroParadox/Valuation/ScaleChainComplexity.lean`

Search record for the file, from the prior-art sweep of 2026-11-30. The dependency is
kolmogorov-complexity-lean (AlexeyMilovanov/kolmogorov-complexity-lean), pinned at `7e711168` in
`lake-manifest.json`; every upstream declaration below was read in the pinned package source, and those
whose module is built at the pin were elaborated with `#check` and `#print axioms` in a scratch file outside
the repository.

## Closest prior art, and the relation

| Here | Closest located (kolmogorov-complexity-lean) | Relation |
|---|---|---|
| `condK_two_pow_given_index_le` | `computable_iff_condK_prefix_bounded` (`KolmogorovMathlib/Complexity/InfiniteSequences/MonotoneComparison.lean`; its docstring cites Exercise 48, under the module section header "SUV problem 48"; SUV reference below) | adjacent: an iff whose right side is `∃ c, ∀ n, condK U (seqPrefix w n) (Nat.bits n) ≤ c`, for a Boolean sequence `w`; its computable-implies-bounded direction has the bound shape used here, where the bounded objects are the values `Nat.bits (2 ^ n)`. The proof here is `condK_comp` (`KolmogorovMathlib/Complexity/Properties.lean`) at the map `fun w => Nat.bits (2 ^ decodeBits w)`, evaluated at `Nat.bits n` |
| `plainK_two_pow_unbounded` | `exists_plainKNat_gt` (`KolmogorovMathlib/Complexity/NatComplexity.lean`), with `plainKNat U n := plainK U (Nat.bits n)` | both are `exists_complex_injective` (`KolmogorovMathlib/Complexity/Incompressibility.lean`) along an injection into bit strings: `Nat.bits` upstream, `n ↦ Nat.bits (2 ^ n)` here. One direction holds: `plainK_two_pow_unbounded` implies `exists_plainKNat_gt`, with witness `2 ^ n`; the library statement does not give the converse, since its witness need not be a power of 2 |
| `scaleChain_depth_vs_condK` | none beyond the two rows above; `plainKNat_invariance` (`NatComplexity.lean`) is adjacent | the conjunction is this file's own |

The implication in the second row was checked on 2026-11-30 by a scratch `example` deriving
`∃ n, plainKNat U n > L` from `plainK_two_pow_unbounded U` at `fun n => 2 ^ n`; it compiled.
`computable_iff_condK_prefix_bounded` was read in source only: its module's `.olean` is not built in this
checkout's package build, so it was not elaborated.

SUV is A. Shen, V. A. Uspensky and N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
Mathematical Surveys and Monographs 220, American Mathematical Society, 2017, the background reference
kolmogorov-complexity-lean names, as SUV, in its root module `KolmogorovMathlib.lean`.

## Footprints measured (2026-11-30, `#print axioms`)

| Declaration | Axioms |
|---|---|
| `condK_two_pow_given_index_le`, `plainK_two_pow_unbounded` | `[propext, Classical.choice, Quot.sound]` |
| `exists_plainKNat_gt` | `[propext, Classical.choice, Quot.sound]` |

The footprint gives no reason to prefer either form. This file keeps its own statements because
`scaleChain_depth_vs_condK` needs them at the sequence `2 ^ n`.

## Searches run (2026-11-30)

- GitHub code search: `"Kolmogorov complexity" language:Lean` (70: facebookresearch/atlas-lean,
  cslib-community/cslib-frontier, SamuelSchlesinger/complexitylib-v1; snippets only, each defining plain or
  conditional complexity, none stating a bound for `2 ^ n`); `"Kolmogorov" complexity language:Isabelle`
  (1, a prose comment); `Kolmogorov complexity incompressible language:Coq` (2,
  Horsocrates/theory-of-systems-coq); `Kolmogorov complexity language:Agda` (25, coquand/agda-godel-tree,
  no conditional-given-index statement in the snippets); `Kolmogorov conditional complexity computable
  function bounded constant language:Lean` (9, a vendored copy of the same library);
  `repo:AlexeyMilovanov/kolmogorov-complexity-lean "Nat.bits n"` (213, first page read).
- Reservoir `kolmogorov`: this library and RemyDegenne/kolmogorov_extension4 (unrelated).
- theoremsearch (formal): Mathlib computability only (`Computable.const`, `Nat.Partrec.Code.fixed_point`).
- A statement in any library pairing bounded conditional complexity of `2 ^ n` given `n` with unbounded
  plain complexity: not located as of 2026-11-30, searched as above.
