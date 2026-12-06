# The Weyl commutation relation and the Peres–Mermin square: sources and prior art

Ride-along for `ZeroParadox/State/QubitMerminSquare.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the sources and the prior-art search.

## Standing

Neither result is new. The Peres–Mermin square and the discrete Weyl (Pauli) commutation relation
are standard mathematics and both are already formalized in Lean elsewhere (below). What this file
adds is a real-matrix form stated over the corpus's `pauliZR` and `pauliXR`
(`ZeroParadox/State/QubitSign.lean`, `ZeroParadox/State/QubitCHSH.lean`), with the commutation relation
derived from `walsh_wordTape_levelFlip` (`ZeroParadox/Information/WalshTensor.lean` § E).

## Literature

- N. D. Mermin, "Hidden variables and the two theorems of John Bell", Rev. Mod. Phys. 65, 803–815
  (1993); arXiv:1802.10119. Read, § V: the 3 × 3 array of two-qubit observables whose rows and
  columns are mutually commuting, with the right-hand column multiplying to −1 and every other row
  and column to +1, so that no assignment of values respects all six product identities. Mermin's
  layout puts σ_y in rows 2 and 3 and σ_z σ_z at the corner; the layout here puts Z-type cells in row 2
  and Y ⊗ Y at the corner, which is what makes every cell a real matrix.
- N. D. Mermin, Phys. Rev. Lett. 65, 3373 (1990), and A. Peres, Phys. Lett. A 151, 107 (1990): cited
  for attribution only; not read.
- D. Gottesman, "Stabilizer Codes and Quantum Error Correction", arXiv:quant-ph/9705052, § 3.4,
  eq. (3.23): in the binary formalism two Pauli operators commute exactly when the symplectic inner
  product of their index vectors is 0. `phaseZ_shiftX` is the case of one Z-string and one X-string,
  where that inner product is `|S ∩ T|` mod 2.

## Formal prior art

- vidick/MIPRE-formalization, `MIPRE/Foundations/Introspection/HonestMagicSquare.lean`: `grid`, which at
  `A = X`, `B = Z` is the layout used here, over ℂ; `cells_commute`, `row_product`.
- vidick/MIPRE-formalization, `MIPRE/Foundations/Weyl.lean`: `wX_mul_wZ`, the Weyl relation as complex
  matrices indexed by `n → F` over a finite field of characteristic 2.
- inventor1975/ZTL, `lean/KochenSpecker.lean`: the same layout with integer entries, checked by
  `decide`.
- zblore/csd-lean4, `CsdLean4/Empirical/QM/Contextuality/MerminPeres.lean`: the no-assignment statement
  for integer `±1` grids, with Mermin's layout in complex matrices.
- Horsocrates/theory-of-systems-coq, `src/stdlib/MerminSquare.v` (Coq): nine integers under the six
  product constraints is contradictory, by one ring identity and without using `±1`.

## Search record (2026-12-06)

Each negative is "not located as of 2026-12-06, searched as follows". Corpus: `ZeroParadox/**/*.lean`
and `ZeroParadox/**/*.md` for `Mermin|Peres|Kochen|Specker|contextual|Weyl|Heisenberg|Pauli|commutation`
and for `pauliZR \* pauliXR =|pauliXR \* pauliZR =|= -\(pauliXR`: no square, and the single-qubit
anticommutation only as the `≠` inside `hadamard_conj_pauliZR`. Pinned Mathlib, by name, by relation
vocabulary and on the character side: nearest neighbour `Mathlib/Algebra/Star/CHSH.lean`; neither result
located. GitHub code search for Lean, Coq, Agda and Isabelle: the files above. No Isabelle AFP entry
was located.
