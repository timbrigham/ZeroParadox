# SumIndecomposable: points that no sum of other elements reaches

Ride-along companion to `ZeroParadox/Ordinal/SumIndecomposable.lean`. Curated results are indexed in
`ZeroParadox/Ordinal/Epsilon0CannotBe.lean` § III and `ZeroParadox/DieCannotBe.lean` § I.

## What is proved

A point `p` of a carrier with an addition satisfies the condition if `a + b = p` only when `a = p` or `b = p`
(`IsSumIndecomposable`). Equivalently, the elements other than `p` are closed under addition (`iff_others_closed`).

- § I. If `0` is an identity for the addition, the condition at `0` says that `0` is not entered again by adding
  (`zero_iff_not_reentered`), the property treated in `ZeroParadox/Algebra/TwoZeros.lean`.
- § II. Where the condition holds.

  | carrier | points | declaration |
  |---|---|---|
  | `WithZero R`, `R` any type with an addition | the new zero (other points are not treated) | `withZero_zero` |
  | ℕ | exactly 0 and 1 | `nat_iff` |
  | `Ordinal` | exactly 0 and the powers of ω | `ordinal_iff` |
  | `WithTop M`, `M` any type with an addition | `⊤`, and the points of `M` where it holds in `M` | `withTop_top`, `withTop_coe_iff` |
  | `WithTop Ordinal` | exactly 0, the powers of ω, and `⊤` | `withTop_ordinal_iff` |

  In `Ordinal`, 1 is `ω ^ 0`, ω is `ω ^ 1` and ε₀ is `ω ^ ε₀`.
- § IV. What a point absorbs in `WithTop Ordinal`. A power of ω absorbs on the left exactly the elements below it:
  `a + ω ^ c = ω ^ c` iff `a < ω ^ c` (`add_opow_eq_iff`). The cases `c = 0`, `c = 1` and `c = ε₀` are 1, ω and ε₀ of
  `Ordinal`; below 1 there is only 0. The zero of `WithTop Ordinal` absorbs only itself. On the other side an ordinal
  `p` absorbs only 0: `p + a = p` iff `a = 0` (`coe_add_eq_iff`). `⊤` absorbs every element on both sides.
- § V. Put a top on the ordinals below `b`. The result is order isomorphic to `[0, b]`, with the top at the ordinary
  point `b` (`topIso`, `topIso_top`, `topIso_coe`). Two conditions on `b`: sums of ordinals below `b` stay below `b`
  (`sums_below_iff`), and `x + b = b` for each `x < b` (`absorbs_below_iff`). Each holds iff `b` is 0 or a power of ω, so
  each holds iff the other does. At `b = 0` there is no ordinal below `b`, so both hold with nothing to check. At `b = 1`
  the only ordinal below is 0, so 1 is not the least upper bound of the ordinals below it.
- § VI. For `r > 0` and every `a`, some self-homeomorphism of `Ordinal` exchanges `r` and `a + r` (`exchange_add`).
  With `a = r = ε₀`, it moves ε₀.
- §§ VII–VIII. `LastPointFixed b` says that every self-homeomorphism of `[0, b]` fixes `b`. It holds iff `b = 0` or
  `b = ω ^ c` with `c > 0` (`lastPointFixed_iff_opow`); that is, iff the condition of § I holds at `b` and `b ≠ 1`
  (`lastPointFixed_iff`). At `b = 1` the space `[0, 1]` is two isolated points, which can be exchanged. For
  `c > 0`, more is proved: every injective continuous map of `[0, ω ^ c]` to itself fixes `ω ^ c`
  (`injective_fixes_opow`). The proof uses Mathlib's iterated derived sets (`CantorBendixson.iteratedDerivedSet`). An
  injective continuous map takes the `g`-th derived set of a space into that of its target
  (`mapsTo_iteratedDerivedSet`), and for `g > 0` the `g`-th derived set of `Ordinal` is the nonzero multiples of
  `ω ^ g` (`mem_iteratedDerivedSet_ordinal`).

`Reading:` the condition belongs to a point of a carrier with a given addition, not to the role the point plays. The
controls below have a zero, a one and a top at which it fails.

`Reading:` CARRIER. ε₀ can be read as the infinity of the ordinals below it: sums of those stay below ε₀, each of them
is absorbed when added on the left of ε₀, and every self-homeomorphism of `[0, ε₀]` fixes ε₀. In `Ordinal` the same ε₀
is an ordinary point: `ε₀ < ε₀ + 1`, while `⊤ + 1 = ⊤` in `WithTop Ordinal`, and some self-homeomorphism of `Ordinal`
moves ε₀. None of this singles out ε₀: ω, and every `ω ^ c` with `c > 0`, has the same properties. What separates ε₀
from the other powers of ω has two faces: ε₀ is the least fixed point of `α ↦ ω ^ α` (`epsilon0_is_fixedpoint` and
`epsilon0_least_fixedpoint`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`), and it is the supremum of the tower that
iterates that map from 0 (both in `epsilon0_min_eq_max`, `ZeroParadox/Ordinal/Epsilon0MinMax.lean`).

## Controls

- The condition fails at 2 of ℕ, at 0 of ℤ, at 1 of the nonnegative rationals, at the top of `ℕ∞ × ℕ∞`, and at
  `ε₀ + ε₀` of `Ordinal`.
- In an additive group it holds at `p` iff every element is `p` or 0 (`addGroup_iff`). So with three or more elements it
  holds at no point; in the group of two elements it holds at 1 and fails at 0.
- When addition is `max` of a linear order it holds at every point.
- `[0, ε₀ + ε₀]` has a self-homeomorphism that takes its last point to ε₀.
- `r > 0` is needed in `exchange_add`: no self-homeomorphism of `Ordinal` takes 0 to ω. Injectivity is needed in
  `injective_fixes_opow`: a constant map of `[0, ω]` is continuous and moves ω.

## Sources

The condition and its names:

- S. Brinke, E. Grädel and L. Mrkonjić, arXiv:2308.04910v1, p. 22, Definition 38: "+-indecomposable", for a nonzero
  element of a finite lattice semiring.
- B. Brenken, arXiv:1304.2284v3, p. 9, Definition 3.1: "irreducible", for an element of a semigroup.
- At the identity: V. Kumar, K. A. Ross and A. I. Singh, arXiv:1707.09004v5, p. 3, Definition 2.1(i) and
  Proposition 2.2(iii)(a); what they state is in `ZeroParadox/Algebra/TwoZeros.md`, Sources.
- Together with absorbing everything on both sides, as `⊤` does: Á. Otero Sánchez, arXiv:2505.00664v4, p. 6, Theorem 23.
  A finite semigroup with an element that has both properties is not a direct sum of two proper subsemigroups.
- Mathlib's `Ordinal.IsPrincipal` is defined by the order, for any operation. For addition it holds at the same ordinals
  as the condition here, 0 included (`ordinal_iff_isPrincipal`). The usual convention leaves 0 out, as its docstring
  says (`Mathlib/SetTheory/Ordinal/Principal.lean`).
- Mathlib's `AddIrreducible` is a different condition: it asks that one summand be an additive unit, and that `p` not be
  one.

On the ordinals:

- `ordinal_iff` is a short step from two Mathlib lemmas, `Ordinal.isPrincipal_add_iff_add_lt_ne_self` and
  `Ordinal.isPrincipal_add_iff_zero_or_omega0_opow`. So is `absorbs_below_iff`, from the second of these and
  `Ordinal.isPrincipal_add_iff_add_left_eq_self`. That ε₀ is additively principal is `eps0_isPrincipal_add` in
  `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`.
- Metamath, `oacl2g` (set.mm at commit `414fbc0e`): the empty set and every power of ω are closed under addition, in
  one statement.
- Rocq, rocq-community/hydra-battles at commit `ed8e6048`, `theories/ordinals/Schutte/AP.v`: the predicate `AP`
  asks that the ordinal be positive and that every smaller one be absorbed on its left. That is the condition of
  `absorbs_below_iff` in § V, with 0 left out. It is shown there for 1, ω and ε₀, and exactly for the values of `phi0`
  (`AP_phi0`, `AP_to_phi0`), which that file defines as the enumeration of `AP`.

The last point of `[0, b]`:

- M. Bhat, R. Chen, A. Mamun, A. Verbanac, E. Vergo and N. G. Vlamis, arXiv:2412.17103v2, p. 14, text before Lemma 2.24:
  every homeomorphism of `ω ^ α + 1`, the space `[0, ω ^ α]`, fixes `ω ^ α`, the only point of its rank. For `α = 0` the
  space is `[0, 1]`, where this fails (`not_lastPointFixed_one`).
- M. Gheysens, arXiv:1911.09088v2, p. 10, Remark 19: the end point of `[0, ω₁]` is fixed, by the same argument.
- M. Gheysens, arXiv:2011.15009v1, p. 15, Theorem 20: in a Hausdorff space with a base of clopen sets, two points
  that are locally alike (some neighbourhoods of the two match by a homeomorphism that takes one point to the other) are
  exchanged by some self-homeomorphism.
- M. Gheysens, arXiv:2011.15009v1, p. 11, Remark 11: a point of an ordinal space has Cantor–Bendixson rank `α > 0` iff it
  is `x' + ω ^ α` for some `x'`, and two points are locally alike iff their ranks are equal. `lastPointFixed_iff_opow`
  is not stated there; both directions follow from this and Theorem 20, by our inference: for `c > 0`, `ω ^ c` is the
  only point of its rank in `[0, ω ^ c]`, and for any other `b > 0` a smaller point has the rank of `b`.
- V. Kieftenbeld and B. Löwe, "A classification of ordinal topologies", https://eprints.illc.uva.nl/id/document/571,
  p. 3: the Cantor–Bendixson rank of a nonzero ordinal is the last exponent of its Cantor normal form.
- The derived sets of `Ordinal` are in Lean already: `Ordinal.cantorBendixson_top_eq`, both inclusions and every index,
  with a derivative defined in that project (LeanPool/lean-pool at commit `646bda5f`,
  `LeanPool/ConwayRefinement/ConwayRefinement/SetTheory/Ordinal/CantorBendixson.lean`). `mem_iteratedDerivedSet_ordinal`
  states it for Mathlib's `iteratedDerivedSet`. For finite `g`, one inclusion is also `mem_iter` in the file
  `OrdinalRank.lean` named below.
- R. Carroy, Y. Pequignot and Z. Vidnyánszky, arXiv:1802.08341v1, p. 5, Fact 2.3, called folklore there: an embedding
  between countable spaces takes the `α`-th derivative into the `α`-th derivative, for countable `α`.
  `mapsTo_iteratedDerivedSet` is the same statement for injective continuous maps, any spaces and any index. By our
  inference, the Fact gives `injective_fixes_opow` for countable `c`: an injective continuous map of the compact space
  `[0, ω ^ c]` to itself is an embedding, and `ω ^ c` is the only point of that space in its `c`-th derivative.
- M. Gheysens, arXiv:1911.09088v2, p. 8, proof of Lemma 12: on ω₁, two points of equal rank `α > 0` are exchanged by
  exchanging two disjoint clopen intervals that end at them, by the order isomorphism between the intervals. `exchange_add` uses
  the same exchange on `Ordinal`; it takes `r` and `a + r` in place of a rank, and also keeps `[0, a + r]`.
- `swap_clopen` and `exchange_add` are adapted from `swap` and `move` in
  `lean/TopologyByExample/Theorems/OrdinalRank.lean` of DRMacIver/topology-by-example, commit `0ef22a83`, copyright 2026
  David R. MacIver, Apache License 2.0. That file says it was written by Claude under the direction of David R. MacIver.
  Changes: `swap_clopen` also states that the map is its own inverse and fixes every other point; `exchange_add` works
  on `Ordinal` itself, drops the hypothesis `r ≤ a` by moving the lower ends of the two intervals, exchanges both
  points, and maps `[0, a + r]` onto itself.

## Search

Not located as of 2026-12-29:

- the list of points for the ordinals with a top added, as a statement;
- `lastPointFixed_iff_opow`, both directions together, as a statement;
- a source that puts zero, one, an infinity and an epsilon number under this one condition.

The first is a short step from `ordinal_iff`, and the second from Remark 11 and Theorem 20 of arXiv:2011.15009v1, as said
above. Searched as follows: this corpus; the pinned Mathlib; local papers; theoremsearch, informal and formal
phrasings; GitHub code search; pinned public repositories; the Metamath database set.mm; Reservoir; the open web;
citation lists in OpenAlex and Semantic Scholar. Books on ordinals and on semirings were not opened. A null result says
nothing about what exists.
