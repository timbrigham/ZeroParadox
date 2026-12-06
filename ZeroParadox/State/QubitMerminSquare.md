# The Weyl commutation relation and the Peres–Mermin square: sources and prior art

Ride-along for `ZeroParadox/State/QubitMerminSquare.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the sources and the prior-art search.

## Standing

Neither result is new. The Peres–Mermin square and the discrete Weyl (Pauli) commutation relation
are standard mathematics and both are already formalized in Lean elsewhere (below). This file adds
two things. First, the square stated over the corpus's `pauliZR` and `pauliXR`
(`ZeroParadox/State/QubitSign.lean`, `ZeroParadox/State/QubitCHSH.lean`); the layout itself is already
formalized elsewhere (vidick, ZTL and cslib-frontier, below). Second, the operator form of the Weyl
relation, `phaseZ_shiftX`, derived from `walsh_wordTape_levelFlip`
(`ZeroParadox/Information/WalshTensor.lean` § E).

## Literature

- N. D. Mermin, "Hidden variables and the two theorems of John Bell", Rev. Mod. Phys. 65, 803–815
  (1993); arXiv:1802.10119. Read, § V: the 3 × 3 array of two-qubit observables whose rows and
  columns are mutually commuting, with the right-hand column multiplying to −1 and every other row
  and column to +1, so that no assignment of values respects all six product identities. The layout
  here is Mermin's with σ_y and σ_z exchanged throughout, rows 2 and 3 and the corner included, which
  is what makes every cell a real matrix.
- N. D. Mermin, Phys. Rev. Lett. 65, 3373 (1990), and A. Peres, Phys. Lett. A 151, 107 (1990): cited
  for attribution only; not read.
- D. Gottesman, "Stabilizer Codes and Quantum Error Correction", arXiv:quant-ph/9705052, § 3.4,
  eq. (3.23): in the binary formalism two Pauli operators commute exactly when the inner product
  (3.23) of their binary vectors is 0. For one Z-string and one X-string that inner product is
  `|S ∩ T|` mod 2; `phaseZ_shiftX` gives the sign `(-1) ^ |S ∩ T|` itself, which refines (3.23)'s
  commute-or-anticommute test.

## Formal prior art

A dated sample, searched 2026-12-06.

- cslib-community/cslib-frontier @46ce707, `CslibFrontier/Computability/PCP/TwoProverGame/MagicSquare.lean`:
  `pauliSquare`, the layout used here up to signs, built from `pauliX` and `pauliZ` alone as complex
  `4 × 4` matrices with rows multiplying to `1` and all three columns to `-1`; `pauliSolution` proves it
  an operator solution of the magic square game, and `exists_not_accepts_magicSquare` is the parity
  obstruction for `Bool` grids.
- robmitchellengineering-hub/pacland @58fc46f, `pacland-proof/PaclandProof/QM/Mermin.lean`: `mermin`,
  Mermin's layout in complex matrices with its row and column products; `mermin_no_value_assignment`,
  no `±1`-valued complex grid with rows `1` and columns `1, 1, -1`.
- 0thernes/pauli-contextuality-lab @0dd4ada, `lean/Evidence/Square.lean`: `square_no_all_win`, every
  `Bool` assignment to the nine cells violates the sign of some row or column, by `decide +kernel`; no
  matrices.
- vidick/MIPRE-formalization, `MIPRE/Foundations/Introspection/HonestMagicSquare.lean`: `grid`, which at
  `A = X`, `B = Z` is the layout used here, over ℂ; `cells_commute`, `row_product`.
- vidick/MIPRE-formalization, `MIPRE/Foundations/Weyl.lean`: `wX_mul_wZ`, the Weyl relation as complex
  matrices indexed by `n → F` over a finite field of characteristic 2.
- inventor1975/ZTL, `lean/KochenSpecker.lean`: the same layout with signed-integer entries, encoded as
  `Nat × Nat` pairs, checked by `decide`.
- zblore/csd-lean4, `CsdLean4/Empirical/QM/Contextuality/MerminPeres.lean`: the no-assignment statement
  for integer `±1` grids, with Mermin's layout in complex matrices.
- Horsocrates/theory-of-systems-coq, `src/stdlib/MerminSquare.v` (Coq): nine integers under the six
  product constraints is contradictory, by `ring`, a `rewrite`, then `lia`, without using `±1`.

## Search record (2026-12-06)

Each negative is "not located as of 2026-12-06, searched as follows". Corpus: `ZeroParadox/**/*.lean`
and `ZeroParadox/**/*.md` for `Mermin|Peres|Kochen|Specker|contextual|Weyl|Heisenberg|Pauli|commutation`
and for `pauliZR \* pauliXR =|pauliXR \* pauliZR =|= -\(pauliXR`: before this file, no square, and the
single-qubit anticommutation only as the `≠` inside `hadamard_conj_pauliZR`. Pinned Mathlib, by name, by relation
vocabulary and on the character side: nearest neighbour `Mathlib/Algebra/Star/CHSH.lean`; neither result
located. GitHub code search for Lean, Coq, Agda and Isabelle: the files above. No Isabelle AFP entry
was located.
