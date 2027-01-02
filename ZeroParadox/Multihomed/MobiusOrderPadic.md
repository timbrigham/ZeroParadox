# MobiusOrderPadic: the finite orders of Möbius maps over `ZMod p` and over `ℚ_[p]`

Ride-along companion to `ZeroParadox/Multihomed/MobiusOrderPadic.lean`. A Möbius map `x ↦ (ax + b) / (cx + d)` over a field `K` acts on
`OnePoint K`, which is `K` with a point `∞` added. `mobiusOrders K` is the set of positive `n` such that some Möbius map over `K` has order
exactly `n`; such an `n` "occurs" over `K` (`ZeroParadox/Multihomed/MobiusOrder.lean`). This file finds the set for the two fields attached to a
prime `p`: `ZMod p`, with `p` elements, and `ℚ_[p]`, the `p`-adic numbers.

| `K` | the finite orders that occur | Lean |
|---|---|---|
| `ZMod p` | `p`, the divisors of `p - 1`, the divisors of `p + 1` | `mobiusOrders_zmod` |
| `ℚ_[p]`, `p ≥ 5` | the divisors of `p - 1`, the divisors of `p + 1` | `mobiusOrders_padic` |
| `ℚ_[3]` | `1, 2, 3, 4, 6` | `mobiusOrders_q3` |
| `ℚ_[2]` | `1, 2, 3, 4, 6` | `mobiusOrders_q2`, in `MobiusOrder.lean` |

At `p = 7` the lists are `1, 2, 3, 4, 6, 7, 8` over `ZMod 7` and `1, 2, 3, 4, 6, 8` over `ℚ_[7]` (`mobiusOrders_seven`).

No novelty is claimed for any of these lists. The one over `ZMod p` is published for every finite field. Over `ℚ_[p]`, we
found a published list only for the smaller group PSL2. It is a different list, called well known there. The main step for PGL2 is published too
(Sources).

## What is proved

Throughout, `p` is prime. By the criterion of `MobiusOrder.lean` (`mem_mobiusOrders_iff`), when `n ≠ 0` in `K`, `n` occurs over `K` iff
`z + z⁻¹` is in `K` for some primitive `n`-th root of unity `z` in the algebraic closure. The multiples of `p` over `ZMod p`, where `n = 0` in `K`, are
settled without that sum (`char_mem_mobiusOrders` and `not_mem_of_char`, in `MobiusOrder.lean`).

- §§ I and II, over `ZMod p`. In characteristic `p`, for `w ≠ 0`, the `p`-th power fixes `w + w⁻¹` iff `w ^ (p - 1) = 1` or `w ^ (p + 1) = 1`
  (`sum_pow_char_iff`). So for `n` not divisible by `p`, `n` occurs iff it divides `p - 1` or `p + 1` (`mem_mobiusOrders_zmod_iff`). Of the
  multiples of `p`, only `p` itself occurs.
- § III, reduction. The integral closure of `ℤ_[p]` in the algebraic closure of `ℚ_[p]` has a ring homomorphism to a field of characteristic `p`
  (`exists_reduction`). It takes a primitive `n`-th root of unity to a primitive `n`-th root of unity when `p` does not divide `n`
  (`primitiveRoot_map`).
- § IV, lifting. `liftPoly p` is the Dickson polynomial `D_p`, which sends `x + x⁻¹` to `x ^ p + x⁻¹ ^ p`, less `X`. Every element of `ZMod p` is
  the residue of a root of it in `ℤ_[p]` (`exists_lift`), by Hensel's lemma.
- § V, over `ℚ_[p]`.
  - For every prime `p` and every `n` not divisible by `p`, `n` occurs iff it divides `p - 1` or `p + 1` (`mem_mobiusOrders_padic_iff`).
  - `p` itself occurs iff `p < 5` (`self_mem_padic_iff`).
- § VI, over `ℚ_[3]`. Orders `9` and `12` do not occur, because `x ^ 3 - 3 x + 1` has no root in `ℤ_[3]` and `3` is not a square there
  (`padicInt_three_no_root_nine`, `padicInt_three_no_root_twelve`).
- § VII, the two lists compared.
  - For every prime `p`, an `n` not divisible by `p` occurs over `ℚ_[p]` iff it occurs over `ZMod p` (`mem_padic_iff_mem_zmod`).
  - The list over `ZMod p` is the list over `ℚ_[p]` with `p` added iff `p ≥ 5` (`zmod_eq_padic_union_iff`).

`Statement:` CARRIER. Which orders occur depends on the field. For `p ≥ 5`, order `p` occurs over `ZMod p` and not over `ℚ_[p]`. For `p = 2` it is the
other way round for `4` and `6`, which occur over `ℚ_[2]` and not over `ZMod 2`, and for `p = 3` the same holds for `6`.

`Statement:` INVARIANT. Running a map backwards keeps its order (Mathlib's `orderOf_inv`).

The homomorphism of § III acts on the sums `z + z⁻¹`. It is not a map from the Möbius maps over `ℚ_[p]` to those over `ZMod p`, and none is
used here.

## Controls

Those without a name are `example`s in § VIII, each named there for the theorem it tests.

- `p ≥ 5`, for `mobiusOrders_padic`: over `ℚ_[2]` orders `2`, `4` and `6` occur and divide neither `1` nor `3`; over `ℚ_[3]` orders `3` and `6`
  occur and divide neither `2` nor `4` (`small_primes_control`).
- `p ≥ 5`, for `zmod_eq_padic_union`: the equality fails at `p = 2` and at `p = 3`.
- `n` not divisible by `p`, for the criteria by divisors: `3` occurs over `ZMod 3` and over `ℚ_[3]` and divides neither `2` nor `4`.
- `n` not divisible by `p`, for `mem_padic_iff_mem_zmod`: it fails in both directions, by the orders in the CARRIER line above.
- The supporting lemmas have controls too: among them `w ≠ 0`, the derivative condition that makes a lifted root unique (`root_unique`), and
  characteristic `p`.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## First unjustified step without the hypotheses

- `mem_mobiusOrders_padic_iff` without "`p` does not divide `n`": the step that says the image of `z` in characteristic `p` is still a primitive
  `n`-th root of unity. When `p` divides `n` there is none in characteristic `p`.
- `mobiusOrders_padic` without `p ≥ 5`: the step that rules out order `p` (`self_mem_padic_iff`). If order `p` occurs over `ℚ_[p]`, some primitive
  `p`-th root of unity `z` has `z + z⁻¹` in `ℚ_[p]`. For that `z`, each of the `p - 1` numbers `(1 - z ^ j)(1 - z ^ (-j))`, `0 < j < p`, is `p`
  times an element of `ℤ_[p]`, and their product is `p ^ 2`, so `p - 1 ≤ 2`. At `2` and `3` that is no contradiction, and order `p` does occur.

## Not proved here

- The list over other finite fields, or over finite extensions of `ℚ_[p]`.
- Which finite groups of Möbius maps occur over these fields. Only the orders of single maps are listed.
- How many maps have a given order. Conjugacy classes are counted in `ZeroParadox/Multihomed/MobiusClasses.lean`.

## To follow up

- Our results and two theorems in an arXiv paper do not agree, as of 2027-01-01, and the difference is not resolved. The first is Theorem 7.9 of
  R. W. Benim, M. Hunnell and A. K. Sutherland, "Isomorphy classes of finite order automorphisms of SL(2, k)", arXiv:1504.00036v1 (PDF pp. 12-13). It
  counts classes of automorphisms of order `n` of SL(2, k), which are conjugations by matrices in GL(2, k) (the proof of its Lemma 3.1, PDF p. 3). Such a
  conjugation has the same order as the Möbius map of its matrix, since each is trivial exactly when the matrix is scalar. For
  `k = ZMod p` with `p` odd, and `n > 2`, it gives some only when `n` divides `p - 1`. Our list also has `p` and the divisors of `p + 1`
  (`mobiusOrders_zmod`): at `p = 3`, the orders `3` and `4`. The theorem of Brown and Leary in Sources gives the
  same list as ours. The second is Theorem 6.2 of the same paper of Benim, Hunnell and Sutherland (PDF p. 9), over a field of characteristic other than `2`: for `m > 2` the number of classes of order `m` is
  `φ(m) / 2` or `0`. Ours is the same count (`card_classesOfOrder`, in `ZeroParadox/Multihomed/MobiusClasses.lean`), except when `m` is the characteristic. There we
  find one class (`card_classesOfOrder_char`), and `φ(m) / 2` is one only for `m = 3`. We have not read the journal's version (Communications in Algebra, 2017,
  doi:10.1080/00927872.2017.1298770), and have not raised this with the authors.

## Sources

Searched 2027-01-01. A null result says nothing about what exists.

### Over `ZMod p`

- T. M. Brown and I. J. Leary, "Groups of type FP via graphical small cancellation", arXiv:2004.04550v6, Theorem 6.2 (PDF p. 25), over the field with
  `q` elements, `q` a power of `p`: the orders of elements of PGL(2, q) are `p` and every factor of `q - 1` and of `q + 1`.
- A. W. Bluher, "Explicit Artin maps into PGL2", arXiv:1906.08944v4, Proposition 11.1 (PDF p. 33): an order greater than `1` is `p`, or divides
  `q - 1`, or divides `q + 1`, according to the fixed points.
- M. Manes and B. Thompson, "Periodic points in towers of finite fields for polynomials associated to algebraic groups", arXiv:1301.6158v1,
  Lemma 5.4 (PDF pp. 12-13): for nonzero `ζ` in the algebraic closure of the field with `p ^ n` elements, `ζ + ζ⁻¹` is in that field iff `ζ` is, or
  `ζ ^ (p ^ n + 1) = 1`. Lemma 5.2 (PDF p. 12) is the factorization behind it. At `n = 1` this is the step of `sum_pow_char_iff`.
- In Lean, the upper bound over every finite field:
  [isadofschi/casacuberta-dicks](https://github.com/isadofschi/casacuberta-dicks) at commit `3d7f9b34`,
  `casacuberta-dicks-compact/CDCompact/FiniteSimpleGroups/PGL2/Orders.lean`, `PGLTwo.orderOf_dvd_PGL`: an order divides `p`, `q - 1` or `q + 1`. That
  each divisor occurs is not stated in that file. Read at that commit; not built.
- In Lean, the whole list at `p = 7`: [google-deepmind/formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) at commit
  `386f845d`, `arxiv/2408.07732/Papers/arxiv_2408_07732/S7PGL27.lean`. The private lemma `s7_orderType_eq_tableOrderS7` counts the elements of each
  order in PGL(2, `ZMod 7`); the orders with a nonzero count are 1, 2, 3, 4, 6, 7 and 8. Read at that commit; not built.

### Over `ℚ_[p]`

- M. J. Conder and J. Schillewaert, "Discrete two-generator subgroups of PSL2 over non-archimedean local fields", arXiv:2208.12404v2,
  Proposition 3.3 (PDF p. 6), for PSL2 in place of PGL2: the nontrivial finite subgroups of
  PSL2(`ℚ_[p]`), which they call a well-known classification. For `p ≥ 5` the cyclic ones have the orders `n > 1` with `p ≡ ±1` modulo `2n`, and for
  `p = 2` and `p = 3` the orders `2` and `3`. Theorem A' (PDF pp. 11-12), for a
  non-archimedean local field in general, says that each of its cases can occur. Version 3 of the paper does not
  contain this list. Its Proposition 3.5 (PDF p. 6) restricts the orders in PSL2(K), for `K` of characteristic `0` with residue field of `q`
  elements: the part of a finite order prime to `p` divides `q + 1` or `q - 1`, and when `q` is odd so
  does twice that part.
- The list for PSL2 does not contain the one for PGL2: at `p = 5`, orders `4` and `6` occur in PGL2 and not in PSL2.
- The list for PGL2(`ℚ_[p]`): not located as of 2027-01-01.
- E. Stacy, "Totally p-adic Numbers of Degree 3", arXiv:2009.01795v1, Lemma 2 (PDF p. 4), called well known there: for `α` in `ℚ(ζ_n)` and `p` not
  dividing `n`, the minimal polynomial of `α` splits completely in `ℚ_[p]` iff the automorphism `ζ_n ↦ ζ_n ^ p` fixes `α`. At `α = ζ_n + ζ_n⁻¹` the
  condition is that `n` divides `p - 1` or `p + 1`, which is `sum_mem_padic_iff`. With the criterion this gives the orders not divisible by `p`.
- S. Cantat and S. U. Jang, "Orbits of automorphism groups of affine surfaces over p-adic fields", arXiv:2410.08579v1 (PDF p. 20), read finite order
  in PGL2 off `trace² / det - 2` over a finite extension of `ℚ_[p]` and conclude that the orders are bounded.
- A. Fan, S. Fan, L. Liao and Y. Wang, "On minimal decomposition of p-adic homographic dynamical systems", arXiv:1305.0762v2 (PDF p. 19): when a
  Möbius map over `ℚ_[p]` fixes neither `∞` nor any point of `ℚ_[p]`, and its multiplier is a root of unity of order `ℓ`, every point has period `ℓ`. Which
  `ℓ` occur is not stated on that page.

The criterion itself, and the lists over `ℚ`, `ℚ_[2]`, `ℝ` and `ℂ`: the Sources of `ZeroParadox/Multihomed/MobiusOrder.md`.

### How the search was run

Also not located as of 2027-01-01: either list, for every prime `p`, in a proof assistant.

Searched as follows: our corpus; the pinned Mathlib, by text and with `exact?`; the local papers library; theoremsearch, informal and formal
phrasings; GitHub code search for Lean, Rocq, Isabelle and Agda; the pinned public repositories; GigaLean, by fragments of declaration names;
Metamath's `set.mm`; Reservoir, by package name and description; LeanExplore, on a local copy with data of 2026-07-14; the open web; and the
citation lists, by title, of Conder and Schillewaert, of Beauville, of Cantat and Jang, and of M. van der Put and H. H. Voskuil, "Discontinuous
subgroups of PGL2(K)", J. Algebra 271 (2004), of which we have searched the text and not read the whole. Five outside repositories were downloaded and searched by text; the
others with possible matches were not.
