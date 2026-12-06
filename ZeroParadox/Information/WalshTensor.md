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

## Symmetries (§ E)

Two kinds of flip act on depth-`n` words. A LEVEL FLIP (`levelFlip T`) adds `1` to the letters at a set
`T` of levels, the same at every vertex of a level; in standard terms, the translations of the group
`(ZMod 2) ^ n`, whose characters are the Walsh functions (standard, not formalized as such here; the
Walsh product as an `AddChar` of `Fin n → Fin 2` is `walshChar` in `ZeroParadox/Multihomed/WeylTwist.lean`). A VERTEX FLIP (`vertexFlip`, and `vFlip` on
`Vtx` words in `ZeroParadox/Order/DieBranches.lean` § VII) swaps the two subtrees below one vertex of the
binary tree and changes nothing elsewhere.

- Walsh product ⇒ eigenvector of every level flip (`walsh_wordTape_levelFlip`, eigenvalue
  `(-1) ^ |S ∩ T|`). The converse also holds: an eigenvector of every single-level flip is a scalar
  multiple of a Walsh product (`eq_smul_walsh_of_levelFlip_eigen`). The control
  `haar_not_levelFlip0_eigen`: the Haar-type function `haar2` is not an eigenvector of the level-`0`
  flip, though it is a pure tensor (§ D).
- Level flip ⇒ pure tensor of single-level maps (`levelFlip_pullback_eq_map`: `swapLin` at the flipped
  levels, the identity elsewhere). Vertex flips need not be: `vertexFlipAt0_not_map`, a controlled flip,
  since its pullback sends a pure tensor to `bellIndicator` (`vertexFlipAt0_pullback_bell`). `haar2` is an
  eigenvector of the vertex flips at depth `1` (`haar2_vertexFlipAt0`, `haar2_vertexFlip_one`). Vertex flips
  need not commute (`root_vertexFlipAt0_not_comm`); level flips always do (`levelFlip_comm`).
- Vertex flips preserve and reflect the prefix order and adjacency in `tree` (`vFlip_prefix_iff`,
  `vFlip_adj_iff`). The automorphism group of the rooted binary tree is the iterated wreath product of
  `ZMod 2`; Mathlib has `IteratedWreathProduct` (`Mathlib/GroupTheory/RegularWreathProduct.lean`), and
  the file checks only its order at depth `2`. No isomorphism between that group and the vertex flips is
  stated here.
- The root. Automorphism ⇒ fixes the root, in two forms: every graph automorphism of `tree`
  (`treeIso_fixes_root`, `ZeroParadox/Valuation/PadicTree.lean`), and every bijection of the words of
  length at most `n` preserving and reflecting the prefix order (`prefixAut_bounded_fixes_nil`).
  Without assuming a bijection: every prefix-monotone map with `[]` in its range fixes `[]`
  (`prefixMono_fixes_nil`). The range hypothesis cannot be dropped: prepend-`0` preserves and reflects
  the prefix order, is not onto, and moves `[]` (`cons_zero_moves_nil`). So an automorphism that moves
  the root acts on a graph other than `tree`. One is built: `tree` embeds in a `3`-regular tree
  (`BallTree.embedsInThreeRegularTree`, `ZeroParadox/Valuation/BallTree.lean`), on which the graph
  automorphism `z ↦ 2 z` moves the image of the root (`BallTree.scale_moves_root`).
- Flipping every letter sends the residue `r` to `-1 - r` in `ZMod (2 ^ n)` (`wordResidue_flipAll`); its
  infinite-depth counterpart on ℤ_[2] is `padicTape_neg_one_sub` (`ZeroParadox/Order/DieBranches.lean`
  § V). The control: the level-`0` flip alone is not `r ↦ -1 - r`.

## Which bijections act factorwise (§ F)

A map `σ` of depth-`n` words ACTS FACTORWISE (`ActsFactorwise`) when pulling back along it is
`PiTensorProduct.map` of a family of linear maps on `Fin 2 → ℝ`.

- Acts factorwise ⇔ product map (`actsFactorwise_iff_isProductMap`, `σ w i = τ i (w i)`), for every `σ`,
  bijective or not. Bijective product map ⇔ level flip (`isProductMap_bijective_iff`).
- The classification: for a bijection, acts factorwise ⇔ level flip
  (`actsFactorwise_iff_levelFlip_of_bijective`). Its only hypothesis is bijectivity; the tree form,
  for a tree automorphism `IsTreeAut` (`IsTreeAut.actsFactorwise_iff`), is a corollary, and a bijection
  acting factorwise is a tree automorphism (`isTreeAut_of_actsFactorwise_bijective`).
- Controls. Bijectivity is consumed: at every depth `n > 0` the constant map acts factorwise and is
  no level flip (`const_actsFactorwise_not_levelFlip`). Being a bijection is not enough: exchanging the two letters at
  depth `2` does not act factorwise (`levelSwap_not_actsFactorwise`). At depth at most `1` every bijection
  is a level flip (`levelFlip_of_bijective_le_one`), so the first tree automorphism that is not one is at
  depth `2`: `vertexFlipAt0` (`vertexFlipAt0_isTreeAut`, and `vertexFlipAt0_not_map`). Counts: `2 ^ n`
  level flips (`card_levelFlips`); `8` tree automorphisms at depth `2` (`card_treeAut_two`).
- `Reading:` in quantum-computing terms the level flips are the Pauli-X strings and the vertex flips
  below the root are controlled flips; shared mathematics only. A literature lead, not retrieved, so no
  claim about its content is made here: arXiv:2301.07747.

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
- For § E, located 2026-12-05 by GitHub code search and directory listing, not read beyond the matched
  lines: leanprover-community/physlib, `PhyslibAlpha/Mathematics/SpecialFunctions/Walsh.lean`;
  google-deepmind/formal-quantum-computation, `walshChar` (`QuantumComputation/Primitives/Hadamard.lean`);
  google-deepmind/formal-papers, `TreeAut` and `TreeAut.Fin2.odometer`
  (`PaperLib/GroupTheory/GroupAction/RootedTree/SelfSimilar.lean`) and
  `PaperLib/GroupTheory/GroupAction/TruncatedTree.lean`.
