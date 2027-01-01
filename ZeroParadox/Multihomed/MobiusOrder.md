# MobiusOrder: the finite orders of Möbius maps, field by field

Ride-along companion to `ZeroParadox/Multihomed/MobiusOrder.lean`. A Möbius map `x ↦ (ax + b) / (cx + d)` over a field `K` acts on the
projective line, which is `K` with a point `∞` added. Its order is the least positive number of times it must be applied before every point
is back where it started, if there is one. Two questions: how is the order read off a matrix of the map, and which orders occur over a given
field?

The answers, each proved in the Lean file:

| `K` | the orders of Möbius maps that are finite |
|---|---|
| `ℚ` | `1, 2, 3, 4, 6` (`mobiusOrders_rat`) |
| `ℚ_[2]` | `1, 2, 3, 4, 6` (`mobiusOrders_q2`) |
| `ℝ` | every positive `n` (`mobiusOrders_real`) |
| `ℂ` | every positive `n` (`mobiusOrders_complex`) |

The test by trace, the criterion for which orders occur, the list over `ℚ` and the statement in characteristic `p` are known results
(Sources), and no novelty is claimed for them. The list over `ℚ_[2]` follows from the criterion.

## What is proved

Möbius maps are Mathlib's action of `GL (Fin 2) K` on `OnePoint K`, `OnePoint.instGLAction`. `mapOrder M` is the order of the matrix `M` as a
permutation of `OnePoint K`, and it is `0` when no positive power of the map is the identity. `mobiusOrders K` is the set of positive `n` that
are the order of some matrix; such an `n` "occurs" over `K`.

- § I, over any field. A matrix acts as the identity iff it is diagonal with equal diagonal entries (`acts_trivially_iff`). The `k`-th power of
  the map is the identity iff the map is, or a polynomial in the trace and determinant vanishes (`powCoef`, `pow_trivial_iff`).
- § II. In an extension of `K` holding two different eigenvalues `l` and `m` of the matrix, the order of the map is the order of `l / m`
  (`mapOrder_of_ne`). With one repeated eigenvalue, and the map not the identity, the order is the characteristic of `K`, and in
  characteristic `0` it is infinite (`mapOrder_of_eq`).
- § III, over any field, for `n ≥ 2` with `n ≠ 0` in `K`. The order is exactly `n` iff `trace² / det = 2 + z + z⁻¹` for some primitive `n`-th
  root of unity `z` in the algebraic closure (`mapOrder_eq_iff`). The "if" half holds without `n ≠ 0` (`mapOrder_of_primitiveRoot`).
- §§ IV and V. For small orders the value does not depend on the choice of `z`:

  | order | test | fields | Lean |
  |---|---|---|---|
  | 2 | `trace = 0` | `2 ≠ 0` | `mapOrder_two_iff_trace` |
  | 3 | `trace² = det` | `3 ≠ 0` | `mapOrder_three_iff_trace` |
  | 4 | `trace² = 2 det` | `2 ≠ 0` | `mapOrder_four_iff_trace` |
  | 6 | `trace² = 3 det` | `2 ≠ 0` and `3 ≠ 0` | `mapOrder_six_iff_trace` |

  - Over every field, order 2 is `trace = 0` for a map other than the identity (`mapOrder_two_iff`), and order 3 is `trace² = det` for such a
    map (`mapOrder_three_iff`).
  - Over every field, a matrix acting as one of the three corner swaps of `ZeroParadox/Multihomed/CornerCentralizer.lean` has order 2
    (`mapOrder_of_actsAsSwap`), and one acting as the turn `x ↦ 1 / (1 - x)` or its inverse has order 3 (`mapOrder_of_actsAsTurn`).
- § VI, in prime characteristic `p`. A finite order divisible by `p` is `p` itself (`mapOrder_eq_char`). The map `x ↦ x + 1` has order `p`; in
  characteristic `0` it has infinite order (`mapOrder_shift`).
- § VII, over any field, which orders occur.
  - When `n ≠ 0` in `K`, `n` occurs iff `z + z⁻¹` is in `K` for some primitive `n`-th root of unity `z` in the algebraic closure
    (`mem_mobiusOrders_iff`), and equally iff it is for every one (`mem_mobiusOrders_iff_forall`).
  - For `n ≥ 3` and `x = z + z⁻¹` in `K`, the matrix `[[x + 1, -1], [1, 1]]` has order `n` (`mapOrder_sumMat`).
  - In prime characteristic `p`, `p` occurs and no other multiple of `p` does (`char_mem_mobiusOrders`, `not_mem_of_char`).
  - `1`, `2` and `3` occur over every field (`one_mem_mobiusOrders`, `two_mem_mobiusOrders`, `three_mem_mobiusOrders`). When `2 ≠ 0`, `4`
    occurs, and when also `3 ≠ 0`, `6` does (`four_six_mem`).
  - When `2 ≠ 0`, `8` occurs iff `2` is a square in `K` (`eight_mem_iff`). When also `3 ≠ 0`, `12` occurs iff `3` is a square
    (`twelve_mem_iff`).
  - Every divisor of an order that occurs also occurs (`mem_mobiusOrders_of_dvd`), and an order that occurs over `K` occurs over every field
    that `K` maps to (`mobiusOrders_mono`).
- § VIII, the four lists above. Over `ℚ_[2]` the sum `z + z⁻¹` has to be a 2-adic integer (`exists_padicInt_sum`). That rules out every `n > 1`
  prime to `6` (`not_mem_mobiusOrders_q2`), and `8`, `12` and `9`, because `2` and `3` are not squares in `ℤ_[2]` and `x³ - 3x + 1` has no root
  there (`padicInt_no_root_eight`, `padicInt_no_root_twelve`, `padicInt_no_root_nine`). Over `ℚ` nothing more can occur, since `ℚ` maps to
  `ℚ_[2]`.

`Statement:` CARRIER. Which orders occur depends on the field: `1, 2, 3, 4, 6` over `ℚ_[2]` (`mobiusOrders_q2`), every positive `n` over `ℝ`
(`mobiusOrders_real`).

`Statement:` CARRIER. The elements of the field and the maps of its line give different lists. The elements of finite order in `ℚ_[2]`, and
those in `ℝ`, have orders `1` and `2` only (`torsionOrders_q2`, `torsionOrders_real` in `ZeroParadox/Multihomed/TurnOrder.lean`). Counted by
elements the two fields agree, and counted by Möbius maps they do not. Every order of an element is the order of a map
(`torsionOrders_subset`).

`Statement:` INVARIANT. Running a map backwards keeps its order (Mathlib's `orderOf_inv`).

## Controls

Those without a name are `example`s in § X, each named there for the theorem it tests.

- `n ≠ 0` in `K`, for `mapOrder_eq_iff` and `mem_mobiusOrders_iff`: in prime characteristic `p`, `x ↦ x + 1` has order `p`, and there is no
  primitive `p`-th root of unity to match it. For `mem_mobiusOrders_iff_forall`: over `ZMod 3` at `n = 9` the condition on every root holds
  because there are none, and no map has order `9`.
- `n ≥ 2`, for `mapOrder_eq_iff`: over `ℚ`, `x ↦ x + 1` has the value `2 + 1 + 1⁻¹` and does not have order `1`.
- `n ≥ 3`, for `mapOrder_sumMat`: at `n = 2` its matrix has determinant `0`.
- The small orders: when `2 = 0` the identity matrix has trace `0`, and `x ↦ 1/x` satisfies the test for order 4 and has order 2; when `3 = 0`
  the identity matrix satisfies the test for order 3, and `x ↦ 1/x` satisfies the test for order 6 and has order 2; when `2 = 0` the turn
  satisfies the test for order 6 and has order 3.
- `eight_mem_iff` and `twelve_mem_iff`: over `ZMod 2`, `2` and `3` are squares and neither `8` nor `12` occurs; over `ZMod 3`, `3` is a square and
  `12` does not occur.
- Finite order, for `mapOrder_eq_char`: over the rational functions in `X` with coefficients in `ZMod p`, `x ↦ X · x` has infinite order.
- The inclusions can be strict: `5` occurs over `ℝ` and not over `ℚ`, and `3` occurs over `ℝ` and is not the order of a real number.
- The field of the root of unity does not decide whether an order occurs (`gauss_eight_control`). Take `ℚ` with a square root `i` of `-1` adjoined. The map
  `x ↦ i / x` has order 2, and in an extension holding a square root `s` of `i` it fixes exactly `s` and `-s`. There, every primitive eighth root of
  unity generates the same field as `s` and `-s`. No Möbius map over the smaller field has order `8` (`eight_not_mem_gauss`), because `2` is not a
  square in it (`two_not_sq_gauss`). Having the field of the root of unity as the field of two fixed points is therefore not enough for
  the order to occur: the criterion asks for `z + z⁻¹` in `K`.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## First unjustified step without the hypotheses

- `mapOrder_eq_iff` without `n ≠ 0` in `K`: the step that says the two eigenvalues are different. With a repeated one the order is the
  characteristic (`mapOrder_of_eq`), which is `0` in `K`.
- `mapOrder_eq_char` without finite order: the order is recorded as `0`, which every `p` divides.
- `not_mem_mobiusOrders_q2` without "prime to `6`": `3` and `4` occur over `ℚ_[2]`.

## Not proved here

- Which finite groups of Möbius maps occur over these fields. Only the orders of single maps are listed.
- The list for `ℚ_[p]` with `p` other than `2`.
- How many maps, or how many conjugacy classes, have a given order.
- A general count of fixed points by order. The corner swaps and the turn are counted in
  `ZeroParadox/Multihomed/CornerCentralizer.lean`.

## Sources

Searched 2027-01-01. A null result says nothing about what exists.

### The test by trace

- A. W. Bluher, "Explicit Artin maps into PGL2", arXiv:1906.08944, Corollary 12.7 (PDF p. 42), over every finite field: the order of an element
  of PGL2 from `trace² / det`, in every characteristic.
- K. Buzzard and A. Lauder, "A computation of modular forms of weight one and small level", arXiv:1605.05346v1, Lemma 1 (PDF p. 4), over `ℂ`:
  `trace² / det` of a matrix whose class has order `n` is `2 + ζ + ζ⁻¹` for a primitive `n`-th root of unity `ζ`.
- In Lean, over any field, for every `n ≥ 3`: M. Hua,
  [Commutator-IO/GrothendieckArchivesProofs](https://github.com/Commutator-IO/GrothendieckArchivesProofs) at commit `a61c83f5`,
  `Grothendieck/Geometry/Folder85Order.lean`, `exactOrder_iff_of_field`. That file attributes the
  proposition to A. Grothendieck's folder 85, page 29, and adds the hypothesis `n ≠ 0`. With `a = trace² / det - 2` and `a ≠ 2`, `a ≠ -2`, a matrix has order exactly `n` in PGL2 iff `n ≠ 0` in the field
  and `a` is a root of the minimal polynomial over `ℤ` of `2 cos(2π/n)`. `exactOrder_everywhere_iff` is a form over any commutative ring. Read at
  that commit; not built. `mapOrder_eq_iff` states the value through `z + z⁻¹` instead and includes `n = 2`.
- In Lean, the order from eigenvalues, over any commutative ring: TauCeti at commit `0670fb52`,
  `TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/ProjGenLinGroup/OrderOf.lean`, `Matrix.ProjGenLinGroup.orderOf_mk_of_conj_eq_diagonal`: a matrix
  conjugate to a diagonal one has, in PGL2, the order of the ratio of the diagonal entries. Read at that commit; not built.
- Orders 2 and 3 by trace: the Sources of `ZeroParadox/Multihomed/CornerCentralizer.md`.

### Which orders occur

- A. Beauville, "Finite subgroups of PGL2(K)", arXiv:0909.3942v1, Proposition 1.1 (PDF p. 2), for orders prime to the characteristic: the criterion
  that `ζ + ζ⁻¹` is in the field. He calls it classical.
- X. Faber, "Finite p-irregular subgroups of PGL2(k)", La Matematica 2 (2023), arXiv:1112.1999v4, Theorem 7.1 (PDF p. 22): the same criterion for
  cyclic subgroups of order prime to the characteristic. The matrix `[[x + 1, -1], [1, 1]]` of `sumMat` is the one used in both proofs.
- Over `ℚ`. D. Zaitsev, arXiv:2602.06162, Corollary 2.21 (PDF p. 5), lists all the finite subgroups of PGL2(ℚ); the cyclic ones have order at
  most 4, or 6. A. M. Uludag, arXiv:1605.07726, § 4 (PDF p. 5), states that the finite orders there are 2, 3, 4 and 6, crediting a 2004
  paper of G. Dresden that we have not read, and that PGL2(ℝ) has elements of every order.
- Over `ℚ_[2]`, not located as of 2027-01-01: the list of orders, on paper or in a proof assistant. It is a short consequence of the criterion
  above.

### Characteristic `p`

- H. Chu, S.-J. Hu, M. Kang and J. Zhang, "Groups with essential dimension one", arXiv:math/0611917v1, Lemma 2.3 (PDF p. 5), over any field of
  characteristic `p`: a finite order in PGL2 is prime to `p` or equal to `p`.
- In Lean, for odd `p`: [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) at commit `4b4f49a4`,
  `MathlibExt/GroupTheory/DicksonPGL2Wild.lean`, `orderOf_eq_char_of_char_dvd`. Read at that commit; not built.

### How the search was run

Also not located as of 2027-01-01: the example of `gauss_eight_control`; and, in a proof assistant, the criterion for which orders occur over a
general field.

Searched as follows: our corpus; the pinned Mathlib, by text and with `exact?`; the local papers library; theoremsearch, informal and formal
phrasings; GitHub code search for Lean, Rocq, Isabelle and Agda; the pinned public repositories; GigaLean, by fragments of declaration names;
Metamath's `set.mm`; Reservoir, by package name and description; LeanExplore, on a local copy with data of 2026-07-14; the open web; and the
papers citing Bluher, Beauville, Dresden and Faber, by title. Archive searches of outside repositories were not run.
