# MobiusClasses: conjugacy classes of Möbius maps by order

Ride-along companion to `ZeroParadox/Multihomed/MobiusClasses.lean`. A Möbius map `x ↦ (ax + b) / (cx + d)` over a field `K` acts on
`OnePoint K`, which is `K` with a point `∞` added. Two such maps are conjugate when a third Möbius map over `K`, used to relabel the points, turns
one into the other (`isConj_mk_iff_smul`). `classesOfOrder K n` is the set of conjugacy classes whose members have order `n`. An `n` "occurs" over `K`
when some Möbius map over `K` has order exactly `n`; which `n` occur is in `ZeroParadox/Multihomed/MobiusOrder.lean`. This file counts the
classes. `φ` is Euler's totient.

| order `n` | number of classes over `K` | Lean |
|---|---|---|
| `1` | `1` | `card_classesOfOrder_one` |
| `2` | as many as `Kˣ` has classes modulo squares | `classesTwoEquiv` |
| `n > 2`, not the characteristic | `φ(n) / 2` if `n` occurs, `0` if not | `card_classesOfOrder` |
| the characteristic, when it is an odd prime | `1` | `card_classesOfOrder_char` |

Over `ZMod p`, for an odd prime `p`, that settles every order (`card_classesOfOrder_zmod`): one class of order `1`, two of order `2`, one of order
`p`, `φ(n) / 2` for each other divisor `n` of `p - 1` or of `p + 1`, and none of any other order. At `p = 7`, orders `1, 2, 3, 4, 6, 7, 8` have
`1, 2, 1, 1, 1, 1, 2` classes (`card_classesOfOrder_seven`).

No novelty is claimed for any of these counts. Sources says what is published, and for which fields.

## What is proved

`K` is any field unless one is named. The value of a matrix is `trace² / det`, which does not change when the matrix is multiplied by a scalar.

- § I. Conjugacy and order in Mathlib's `PGL(2, K)` are conjugacy and order of the maps on `OnePoint K` (`isConj_mk_iff_smul`, `orderOf_mk`).
- § II. Two matrices that are not scalar are conjugate in `GL (Fin 2) K` iff their traces and their determinants agree
  (`isConj_iff_trace_det`).
- § III. Conjugacy of two maps. `isConj_mk_iff` is the one statement for every pair, the identity included. For two maps other than the identity:
  - If one has nonzero trace: conjugate iff their values agree (`isConj_mk_iff_value`).
  - If both have trace `0`: conjugate iff the ratio of their determinants is a square in `K` (`isConj_mk_iff_isSquare`).
- §§ IV and V, orders `n > 2` with `n ≠ 0` in `K`. The value is a bijection from the classes of order `n` to the elements of `K` of the form
  `2 + z + z⁻¹`, `z` a primitive `n`-th root of unity in the algebraic closure (`bijOn_classValue`). There are `φ(n)` such `z`. Two of them give the
  same element exactly when they are equal or inverse to each other (`add_inv_eq_iff`), which is where the half comes from.
- § V. For every `n > 2` there are finitely many classes (`finite_classesOfOrder`). In odd characteristic `p`, every map of order `p` is conjugate
  to `x ↦ x + 1` (`classesOfOrder_char`).
- § VI, order `2`. The determinant modulo squares is a bijection onto `Kˣ` modulo squares, in every characteristic (`bijOn_classDet`). Over a finite
  field that is two classes in odd characteristic and one in characteristic `2` (`card_classesOfOrder_two_of_odd`,
  `card_classesOfOrder_two_of_even`).
- § VII. The table over `ZMod p`. Over `ℚ_[p]`, for `n > 2`, the count is `φ(n) / 2` when `n` occurs (`card_classesOfOrder_padic`). For `p ≥ 5`
  that is when `n` divides `p - 1` or `p + 1` (`card_classesOfOrder_padic_of_five_le`). For every prime `p` and every `n > 2` not divisible by `p`, the
  counts over `ℚ_[p]` and over `ZMod p` agree (`card_padic_eq_card_zmod`).

`Statement:` CARRIER. The number of classes depends on the field. For order `2` it is one over `ZMod 2`, two over `ZMod 7`, and infinite over `ℚ`
(`card_classesOfOrder_two_zmod_two`, `count_control_two`, `infinite_classesOfOrder_two_rat`).

`Statement:` INVARIANT. Running a map backwards keeps its class: every Möbius map over `K` is conjugate to its inverse (`isConj_mk_inv`). For
matrices this can fail: over `ℚ` there is a matrix in `GL (Fin 2) ℚ` that is not conjugate to its inverse (an `example` in § VIII).

## Controls

Those without a name are `example`s in § VIII, each named there for the theorem it tests.

- Nonzero trace, for `isConj_mk_iff_value`: over `ZMod 3`, `x ↦ 1 / x` and `x ↦ -1 / x` both have value `0` and are not conjugate
  (`value_control_trace`).
- Not the identity, for `isConj_mk_iff_value`: the identity and `x ↦ x + 1` both have value `4` and are not conjugate
  (`value_control_identity`). When `2 ≠ 0` in `K`, both have nonzero trace.
- Trace `0`, for `isConj_mk_iff_isSquare`: over `ℚ`, `x ↦ x / 4` and `x ↦ x / 9`, given by `diag(1, 4)` and `diag(1, 9)`, have determinants with a
  square ratio and are not conjugate (`square_control_trace`).
- `n ≠ 0` in `K`, for the count: over `ZMod 5` there is one class of order `5`, and `φ(5) / 2 = 2` (`count_control_char`).
- `n > 2`, for the count: `φ(1) / 2` and `φ(2) / 2` are `0` in the natural numbers, and over `ZMod 7` there are one class of order `1` and two of
  order `2` (`count_control_two`).
- `n` occurs, for the count: no Möbius map over `ℚ` has order `5`.
- An odd characteristic, for one class of order `p`; and a finite field, for one class of order `2` in characteristic `2`: over the rational functions
  in `X` with coefficients in `ZMod 2`, `x ↦ X / x` and `x ↦ 1 / x` have order `2` and are not conjugate (`ratFunc_control`).
- `n > 2`, for the comparison of `ℚ_[p]` with `ZMod p`: over `ZMod 7` there are two classes of order `2`, and over `ℚ_[7]` the number is not two
  (`padic_two_control`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## First unjustified step without the hypotheses

- `isConj_mk_iff_value` without nonzero trace: the step that divides one trace by the other to find the scalar between the two matrices.
- `card_classesOfOrder_of_mem` without `n ≠ 0` in `K`: the step that takes a primitive `n`-th root of unity. In characteristic `p` there is none when
  `p` divides `n`.
- `card_classesOfOrder_of_mem` at `n = 2`: the step that says maps of order `n` have nonzero trace, so that the value tells their classes apart.

## Not proved here

- How many maps are in a class, or have a given order.
- The number of classes of order `2` over `ℚ_[p]`. By `card_classesOfOrder_two` it is the index of the squares in the nonzero elements of `ℚ_[p]`.
- Conjugacy of finite groups of Möbius maps. Only single maps are classified.

## To follow up

- `isConj_mk_iff` and one sentence of a published paper do not agree, as of 2027-01-01, and the difference is not resolved. The sentence is the second
  one of Corollary 5.4 of C.-L. Simon, "Conjugacy classes in PSL2(K)", Mathematics Research Reports 4 (2023), 23-45, doi:10.5802/mrr.16 (p. 33), over
  a field of characteristic other than `2`: the semisimple classes in PGL2 are classified by `trace² / disc`, which is `0` for "the class of
  involutions". Here `disc` is `trace² - 4 det`, so `trace² / disc` and `trace² / det` determine each other. Over `ZMod 3`, `x ↦ 1 / x` and
  `x ↦ -1 / x` are two involutions with trace `0` that are not conjugate (`value_control_trace`). Away from trace `0` the sentence and our result
  agree. At trace `0` the first sentence of the same corollary fits ours: it says that PGL2 acts transitively on each component of the space of
  involutions, and p. 33 indexes those components by the determinant modulo squares. In arXiv:2210.02481v2 it is Corollary 4.4 (PDF p. 11). We have
  not raised this with the author.
- Theorem 6.2 of Benim, Hunnell and Sutherland (Sources), at the order equal to the characteristic: the section of the same name in
  `ZeroParadox/Multihomed/MobiusOrderPadic.md`.

## Sources

Searched 2027-01-01. A null result says nothing about what exists.

### When two maps are conjugate

- Every field, and `n × n` matrices: G. E. Wall, "Conjugacy classes in projective and special linear groups", Bulletin of the Australian Mathematical
  Society 22 (1980), 339-364, doi:10.1017/S0004972700006675, of which we have read pp. 339-341 and 348. A class of PGLₙ is the union of the GLₙ
  classes of the scalar multiples of a matrix (p. 341), and (3.11) and (3.12) (p. 348) say how a scalar changes the elementary divisors.
  `isConj_mk_iff` is the case `n = 2` in terms of trace and determinant. We did not find that case written out on the pages read.
- Finite fields with `q` elements, `q` odd and above `3`: M. Conder and D. Riley, "Graham Higman's lectures on januarials", arXiv:1207.2966v2,
  Proposition 4.2 (PDF p. 11): one class for each value of `trace² / det` taken other than `0` and `4`, two at `0`, both of involutions, and two at
  `4`, those of the identity and of `z ↦ z + 1`.
- A. W. Bluher, "Explicit Artin maps into PGL2", arXiv:1906.08944v4, Corollary 12.8 (PDF p. 42), over every finite field: two elements of PGL2 other
  than the identity with the same nonzero `trace² / det` are conjugate.
- Simon's Corollary 5.4, over every field of characteristic other than `2`, for semisimple elements of nonzero trace (To follow up).
- Two maps that each fix two points of the line, and two that each fix exactly one: O. Veblen and J. W. Young, "Projective Geometry", volume I (1910),
  § 74, Theorems 4 and 5 (pp. 208-209). The chapter assumes H₀ (p. 205, footnote; stated on p. 45), which excludes characteristic `2`. The first two
  are conjugate iff their characteristic cross ratios are equal. The characteristic cross ratio of a map is the cross ratio of its two fixed
  points, a point and its image; exchanging the fixed points inverts it (p. 205). The second two are always conjugate.
- Order `2`, in PGL2 itself: A. Beauville, "Finite subgroups of PGL2(K)", arXiv:0909.3942v1, Theorem 4.2 (PDF p. 6), over every field of
  characteristic other than `2`: the classes correspond to `Kˣ` modulo squares, `α` going to `z ↦ α / z`. And J. Blanc, "Elements and cyclic subgroups of
  finite order of the Cremona group", arXiv:0809.4673v2, Lemma 3.2 (PDF pp. 10-11), over a field of characteristic `0` that contains all roots of unity.
  Its parts 1 and 2 also settle the other finite orders over such a field: those elements are diagonalisable, and `diag(1, a)` and `diag(1, b)` are
  conjugate in PGL2 iff `a = b` or `a = b⁻¹`.
- Order `2`, characteristic other than `2`, for k-involutions of SL(2, k), the automorphisms of order `2` that are defined over k: C. Ciobotaru and
  A. Leitner, "Chabauty limits of groups of involutions in SL(2,F) for local fields", arXiv:2208.12247v2, Theorem 3.2 (PDF p. 6), credited there to
  A. G. Helminck and L. Wu, "Classification of involutions of SL(2,k)", Communications in Algebra 30 (2002), which we have not read: two are conjugate
  iff their parameters are in the same square class, and the classes are as many as the square classes. For PGL2, the first sentence of Simon's
  Corollary 5.4 fits this (To follow up).
- Order `2`, characteristic `2`, for k-involutions of SL(2, k): N. J. Schwartz, "k-involutions of SL(n,k) over fields of characteristic 2",
  arXiv:1510.00054v1, Theorem 3.9 and Corollary 3.10 (PDF p. 6): the same criterion and the same count.
- A map and its inverse: N. Gill and A. Singh, "Real and strongly real classes in finite linear groups", arXiv:0809.4412v2, § 13.3 (PDF p. 44): for
  `q` odd, `q + 2` classes of PGL2 over the field with `q` elements are closed under inverse. That is every class, by Lemma 2.2 of Demirkiran and Nart
  below. Over any field of characteristic other than `2`, that every Möbius map is conjugate to its inverse follows from Theorem 17 of Veblen and
  Young (§ 78, pp. 223-224), by which every Möbius map is a product of two involutions: if `g = s t` with `s` and `t` their own inverses,
  then `s g s = t s = g⁻¹`. Over a general field we have not located a statement of `isConj_mk_inv`.
- In Lean, order `2` over a finite field of odd order: [Qiuzhen-CFSG/CFSG](https://github.com/Qiuzhen-CFSG/CFSG) at commit `0c663552`,
  `GorensteinWalter/PGL2CanonicalOuterInvolutionFusion.lean`, `pgl2_outer_involutions_conjugate_of_odd_prime_power`: the involutions outside the
  image of PSL2 are all conjugate. Read at that commit; not built.
- In Lean, `isConj_iff_trace_det`, over any field: [TauCeti](https://github.com/TauCetiProject/TauCeti) at commit `0670fb52`,
  `TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/Conjugacy/Classes.lean`, `isConj_iff_of_notMem_range_scalar`. Read at that commit; not built. The
  proof here was written separately.
- In Lean, over `ℂ`: [lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology) at commit `32410dd4`,
  `LowDimensionalTopology/Geometry/Mobius/Classification.lean`, `fractional_isConj_iff_squaredTrace_eq`; and, for the passage from PGL2 to GL2,
  [google-deepmind/formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022) at commit `3945eb92`,
  `arxiv/2211.13360/Papers/arxiv_2211_13360/InfFamilyPGL2.lean`, `isConj_mk_pgl_iff`. Read at those commits; not built.

### How many classes

- R. W. Benim, M. Hunnell and A. K. Sutherland, "Isomorphy classes of finite order automorphisms of SL(2, k)", arXiv:1504.00036v1, Theorem 6.2
  (PDF p. 9), characteristic other than `2`: for `m > 2` the number of classes of k-automorphisms of order `m` is `φ(m) / 2` or `0`, and for `m = 2` it is
  the number of square classes.
- Beauville's Theorem 4.2, for `r > 2` prime to the characteristic: all subgroups of PGL2 isomorphic to `ℤ/r` are conjugate. It counts subgroups, not
  elements.
- C. Demirkiran and E. Nart, "Counting hyperelliptic curves that admit a Koblitz model", arXiv:0705.1423v1, Lemma 2.2 (PDF pp. 8-9), over the field
  with `q` elements, `q` odd: `q + 2` classes in all. They are the identity, one class of order the characteristic, and two families whose orders divide
  `q - 1` and `q + 1`. For each order `m > 1` in a family, the lemma gives the sum over its classes of `1` over the size of the centralizer. Of the sources
  here it is the nearest to `card_classesOfOrder_zmod`.

Not located as of 2027-01-01: the count for `n > 2` over `ℚ_[p]`, stated as such, in print; the count by order over a general field in a proof assistant;
and `isConj_mk_iff`, in terms of trace and determinant, as one statement for every field, in print or in a proof assistant.

### How the search was run

Searched as follows: our corpus; the pinned Mathlib, by text and with `exact?`; the local papers library; theoremsearch, informal and formal
phrasings; GitHub code search for Lean, Rocq, Isabelle and Agda; the pinned public repositories; GigaLean, by fragments of declaration names;
Metamath's `set.mm`; Reservoir, by package name and description; LeanExplore, on a local copy with data of 2026-07-14; the open web; and the
citation lists of Helminck and Wu and of Benim, Hunnell and Sutherland, by title. Two outside repositories were searched as whole archives; the
others with possible matches were not. `isConj_mk_inv` was searched separately, in the
local papers library, theoremsearch, the pinned public repositories and the open web.
