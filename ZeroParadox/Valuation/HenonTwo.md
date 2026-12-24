# HenonTwo — the area-preserving Hénon map over the 2-adic numbers

Ride-along companion to `ZeroParadox/Valuation/HenonTwo.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLV.

## Formal Overview (AI-assisted)

The map is `F a (x, y) = (a - y - x², x)` on pairs of 2-adic numbers, a permutation of the plane. `J a` is the set
of points whose full orbit, forwards and backwards, is bounded (the filled Julia set). Sizes are 2-adic absolute values.

- For `‖a‖ > 4` (§ III): `J a` is nonempty iff `a` is a square (`nonempty_iff`). For `a = c²` with `‖c‖ ≥ 4`, `J a` is
  homeomorphic to the two-sided sequences of two symbols, with `F a` acting as the shift (`full_shift`). The symbol
  at time `n` says whether the orbit is nearer `c` than `-c`.
- For `‖a‖ = 4` (§ IV): `4a` is `1` or `3` modulo `4` (`four_cases`). In the first case `J a` is the set of pairs
  with both coordinates of size `2` (`J_four`); in the second it is empty (`J_four_empty`). The map keeps every distance
  between points of `J a` (`S_isometry`), and no homeomorphism onto the two-symbol sequences carries it to the
  shift (`not_shift`).
- For `a = c²` with `‖c‖ = 2` (§ V): the four points with coordinates `±c` form a cycle of length four. Every point of
  `J a` is within `1/2` of one of them. Four steps move it by exactly its distance from that point, and twelve steps
  by at most half that distance (`full_turn`). The four are the only points of `J a` that four steps return
  exactly (`closed_turn_iff`).
- § VI: naming `c` and `-c` by the two points of `Pole` makes those four points the four maps of
  `ZeroParadox/Valuation/PoleCorners.lean`, and one step of `F` a quarter turn through them (`F_cornerPt`,
  `quarter_cycle`). Exchanging the two symbols runs the turn backwards (`trade_quarter_trade`).

`Reading:` INVARIANT. Which of `c` and `-c` is called zero is a choice of labels; the cycle of four does not depend on it.

Not proved here: anything for `‖a‖ < 4`; any other coefficient of `y`; the lengths of the longer cycles at `‖a‖ = 4`.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Prior art

Searched 2026-12-24. A null result says nothing about what exists. The papers marked "not read" are cited from
their abstracts or from the papers named.

The same map, odd residue characteristic:

- K. Allen, D. DeMark and C. Petsche, "Non-Archimedean Hénon maps, attractors, and horseshoes", arXiv:1610.04271,
  Theorems 1 and 28. The closest prior art. Over a locally compact non-archimedean field of odd residue characteristic,
  for `(x, y) ↦ (a + b y - x², x)` with `a` large, the filled Julia set is empty iff `a` is not a square, and for `a` a
  square the map on it is topologically conjugate to the two-sided shift on two symbols. They say that
  the case of residue characteristic 2 "would also be very interesting to consider". § III is that statement over
  `ℚ_[2]` for `b = -1`; at `‖a‖ = 4` it fails (`J_four`, `not_shift`).

- D. K. Arrowsmith and F. Vivaldi, "Some p-adic representations of the Smale horseshoe", Phys. Lett. A 176 (1993),
  292–294 (not read): `p`-adic automorphisms related to horseshoe dynamics, for maps other than the standard Hénon map,
  according to Allen, DeMark and Petsche, § 1.

One variable:

- R. Benedetto, J.-Y. Briend and H. Perdry, "Dynamique des polynômes quadratiques sur les corps locaux", J. Théor. Nombres
  Bordeaux 19 (2007), 325–336, Theorem 1.1: over a complete non-archimedean field, the residue characteristic 2 included,
  a quadratic polynomial either has an empty Julia set or is topologically conjugate on it to the one-sided shift on two
  symbols. Theorem 1.2 decides the case over a local field.
- V. Dremov, G. Shabat and P. Vytnova, "On the chaotic properties of quadratic maps over non-archimedean fields",
  AIP Conf. Proc. 826 (2006), 43–54, Theorem 6: in residue characteristic 2, `x ↦ x² + c` has positive topological entropy
  iff `|4c| > 1` and `1 - 4c` is a square.
- A. Fan and L. Liao, arXiv:1706.01227, Theorem 1.2: for `|a| > 1` the map `x ↦ a x + 1/x` over the 2-adic numbers has a
  full shift on two symbols iff `1 - a` is a square, and otherwise every point goes to infinity.
- C. F. Woodcock and N. P. Smart, "p-adic chaos and random number generation", Experiment. Math. 7 (1998), 333–342
  (not read; cited from arXiv:2611.37793, Theorem 1, and from Benedetto, Briend and Perdry): `x ↦ (xᵖ - x)/p` on the
  `p`-adic integers is conjugate to the one-sided shift on `p` symbols.
- E. Thiran, D. Verstegen and J. Weyers, "p-adic dynamics", J. Statist. Phys. 54 (1989), 893–913 (not read): the
  quadratic map over the `p`-adic numbers, for `p ≠ 2` according to Benedetto, Briend and Perdry.
- A. Fan, L. Liao, Y. Wang and D. Zhou, "p-adic repellers in ℚ_p are subshifts of finite type", C. R. Acad. Sci. Paris 344
  (2007), 219–224 (not read).

In Lean:

- google-deepmind/formal-papers-2025 at commit `2b76ada`, `arxiv/2509.08251/Papers/arxiv_2509_08251/ThreeDimHenon.lean`,
  `henon2D_conjugate_twoShift`: the real Hénon map, on its maximal invariant set, conjugate to the two-sided shift on
  two symbols. In the same repository, `arxiv/2511.20535` treats a different 2-variable map over the `p`-adic numbers,
  `(x, y) ↦ (x y + c, x)`, and `arxiv/2507.02133` the filled Julia sets of one-variable polynomials over `ℂ_[p]`.
- google-deepmind/formal-papers-2022 at commit `3945eb9`, `arxiv/2212.06672`, `theorem_4_smale_horseshoe`: a real
  Hénon map in several dimensions with a compact invariant set that maps onto the two-symbol shift.

The Lean sources above were read in part at the commit named, not built.
