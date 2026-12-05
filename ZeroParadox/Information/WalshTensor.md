# Functions on depth-`n` binary words as a tensor power: prior art, directions and fences

Ride-along for `ZeroParadox/Information/WalshTensor.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the directions of each result, the prior art and the fences.

## What the file states

A depth-`n` word is a function `Fin n → Fin 2`, one letter per level.

- § A. `levelEquiv n` is a linear equivalence between the `n`-fold tensor power of `Fin 2 → ℝ` and the
  real functions on depth-`n` words, built from Mathlib's `PiTensorProduct.ofFinsuppEquiv'`.
  `levelEquiv_tprod`: a pure tensor goes to the product of its factors, letter by letter.
  `levelEquiv_eq_levelEquivB`: the same map is the coordinate map of Mathlib's product basis
  `Basis.piTensorProduct`. `levelEquiv_tprod_single`: the indicator of one word is the image of the pure
  tensor of the level indicators. `levelEquiv_tprod_succ` and `addLevel`: one more level is one more
  tensor factor.
- § B. `walsh_eq_levelEquiv_tprod`: for `S ⊆ range n`, the Walsh product `walsh S` read on a word is the
  image of the pure tensor with the sign vector `levelSign` at the levels in `S` and the constant vector
  `levelOne` elsewhere. `levelHadamard n` applies the 2 × 2 matrix `hadamardPM` at every level;
  `levelHadamard_single_eq_walsh` sends the indicator of the word `p` to `walsh S`, `S` the levels where
  `p` is `1`; `levelHadamard_matrix` gives its entries as `∏ i, hadamardPM (w i) (p i)`, the `n`-fold
  Kronecker power of `hadamardPM` entrywise. This generalises the two-level case
  `hadamardPM_kronecker_eq_walsh` (`ZeroParadox/State/QubitInterference.lean`).
- § C. `depthLevelEquiv`: the vertices of `tree` (`ZeroParadox/Valuation/PadicTree.lean`) at depth `n`
  are the depth-`n` words. `wordResidue n` reads a word as a residue mod `2 ^ n`, letter `i` the digit of
  `2 ^ i` (`finFunctionFinEquiv`), and is a bijection (`wordResidue_bijective`). `padicTape_natCast`:
  on a natural number, `padicTape` reads its binary digits, least significant first, so the digit order
  matches. `walshCell_wordResidue` and `walshCellBasis_wordResidue`: the basis `walshCellBasis n` of
  `ZeroParadox/Information/WalshCoin.lean` § F, read at the residue of a word, is the image of the same
  pure tensor as in § B.

## Directions

Each result in § A to § C is an equation or an equivalence and holds in both directions as stated. The
one-way facts are the controls. Walsh product ⇒ pure tensor (§ B), never the converse:
the Haar-type function in § D (supported on the words starting with `0`, sign on the second letter)
is also a pure tensor, so being a pure tensor does not single out the Walsh products. Walsh products
are indexed by SETS OF LEVELS; Haar-type functions by VERTICES of the tree; both families sit inside the
pure tensors. Not every function is a pure tensor: `bellIndicator_not_pure` (the indicator of
`{00, 11}` at depth 2) is the standard example of a tensor that is not pure. The dimension control: the Cartesian product
of `n` copies of `Fin 2 → ℝ` has dimension `2n` (`finrank_qubit_pi`), the tensor power and the
functions on words `2 ^ n`.

## Fences

- This is a tensor PRODUCT over levels. Nothing is contracted along the edges of the tree, so it is
  not a tensor network.
- The p-adic tensor networks of M. Heydeman, M. Marcolli, I. A. Saberi and B. Stoica, "Tensor networks,
  p-adic fields, and algebraic curves: arithmetic and the AdS₃/CFT₂ correspondence",
  arXiv:1605.07639v2, are an analogy only. In § 3.2 (printed p. 26) that paper says "the tree alone
  cannot define a tensor-network topology in the most naive way (tensors at vertices with indices
  contracted along edges)"; in § 3.3 (printed p. 27) it says "the p = 2 case would require a 3 index
  perfect tensor, but all perfect tensors have an even number of indices by construction". Nothing in
  this file builds a perfect tensor or a holographic code.
- Physics: the file states shared mathematics (tensor powers of a two-dimensional space, the
  Walsh–Hadamard transform). It makes no claim that this explains, or is, any physical system.

## Prior art

- The Walsh–Hadamard transform as the `n`-fold Kronecker (tensor) power of the 2 × 2 Hadamard matrix
  is Sylvester's construction, standard. Mathlib: `Matrix.IsHadamard.kronecker`
  (`Mathlib/LinearAlgebra/Matrix/HadamardMatrix.lean`), and `PiTensorProduct.ofFinsuppEquiv'`
  (`Mathlib/LinearAlgebra/PiTensorProduct/Finsupp.lean`), which `levelEquiv` is built from.
- Located 2026-12-05 by GitHub code search, not read beyond the matched lines:
  google-deepmind/formal-papers, `Matrix.sylvesterZMod2` (`PaperLib/Combinatorics/HadamardMatrix/Basic.lean`);
  NLA-lib/NLAlib, `NLAlib.walshHadamard` (`NLAlib/Matrix/Structured/Walsh.lean`).
