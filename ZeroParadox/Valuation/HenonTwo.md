# HenonTwo — the area-preserving Hénon map over the 2-adic numbers

Ride-along companion to `ZeroParadox/Valuation/HenonTwo.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLV.

## Formal Overview (AI-assisted)

The map is `F a (x, y) = (a - y - x², x)` on pairs of 2-adic numbers, a permutation of the plane. `J a` is the set
of points whose full orbit, forwards and backwards, is bounded (the filled Julia set); it is compact for every `a`
(`compact_J`). Sizes are 2-adic absolute values; the distance between two points of the plane is the larger of the two
coordinate distances.

- For every `a` (§ IV): the map on `J a` is conjugate, by a homeomorphism, to the shift on two-sided sequences of two
  symbols iff `a = c²` for some `c` with `‖c‖ ≥ 4` (`shift_iff`).
- For every `a`, rigid or the full shift (§ IV): the map keeps every distance between points of `J a` iff it is not
  conjugate on `J a` to that shift (`isometry_iff_not_shift`). Where `J a` is empty the first side holds with nothing to
  test, so the count is three (`three_cases`): `J a` is empty; or it is not, `‖a‖ ≤ 4`, and the map keeps every distance;
  or `a = c²` with `‖c‖ ≥ 4`, the full shift. No two of the three hold together: in the third `‖a‖ ≥ 16`, and `J a` is
  not empty (`nonempty_iff`).
- For `‖a‖ > 4` (§ III): `J a` is nonempty iff `a` is a square (`nonempty_iff`). For `a = c²` the map
  on `J a` is conjugate to the shift (`full_shift`); the conjugacy built in the proof is `sym`, whose symbol at time `n`
  says whether the orbit is nearer `c` than `-c`.
- For `‖a‖ ≤ 4` (§ IV): the map keeps every distance between points of `J a` (`S_isometry`), and no isometry, nor any
  map that increases no distance, is conjugate to that shift (`isometry_not_shift`, `nonexpanding_not_shift`).
  `nonexpanding_not_shift` holds for every T0 alphabet with two or more symbols, and `nonexpanding_not_one_sided` is the
  same statement for the shift on one-sided sequences. Both follow from the next item, because a map conjugate to one of
  these shifts has a fixed point. The set `J a`, by size:
  - `‖a‖ = 4`: `4a` is `1` or `3` modulo `4` (`four_cases`). In the first case `J a` is the set of pairs with both
    coordinates of size `2` (`J_four`); in the second it is empty (`J_four_empty`). The first case contains nonsquares,
    `5/4` for one (`five_quarters`).
  - `‖a‖ = 2`: `J a` is empty (`J_two_empty`).
  - `‖a‖ ≤ 1`: `J a` is the set of pairs of 2-adic integers (`J_small`).
- One stable fixed point is enough (§ IV): on an R0 space, a map with a Lyapunov-stable fixed point is not conjugate to the
  two-sided or the one-sided shift, for any T0 alphabet with two or more symbols (`stable_not_shift`,
  `stable_not_one_sided`). Lyapunov stable means that every neighbourhood of the point contains all forward iterates of
  every point near enough to it; no metric is used. For a map that increases no distance every fixed point is stable
  (`stable_of_nonexpanding`). The R0 condition, which every pseudometric space meets, cannot be dropped from either
  statement (`stable_sierpinski`, `stable_sierpinski_two_sided`).
- For `a = c²` with `‖c‖ = 2` (§ V): every point of `J a` is within `1/2` of one of the four points with coordinates
  `±c`. Four steps move it by exactly its distance from that point, and twelve steps by at most half that distance
  (`full_turn`). Those four are the only points of the plane that four steps return exactly (`closed_turn_iff`).
- § VI: a point `(x, y)` of an orbit has `x` as the term now and `y` as the term before. Naming `c` and `-c` by the two
  points of `Pole` labels the points with coordinates `±c` by the four maps of `ZeroParadox/Valuation/PoleCorners.lean`.
  For `a = c²`, with any `c`, one step of `F a` on these points is a quarter turn of the labels (`F_cornerPt`,
  `quarter_cycle`); the points are four for `c ≠ 0` and one for `c = 0`. Exchanging the two terms runs the turn backwards
  (`trade_quarter_trade`), and turns `F a` into its inverse on the whole plane, for every `a` (`flip_F`): the map is
  reversible, with the exchange as the reversing symmetry. Exchanging the names of `c` and `-c` commutes with the turn
  (`quarter_names`).
- Longer cycles (§ VIII): for `a` a square with `‖a‖ = 4`, some point returns after twelve steps and not before
  (`cycle_twelve`). The proof looks for an orbit that meets the line `x = y` twice, six steps apart, which is one equation
  in one 2-adic integer, solved by Hensel's lemma. For every `a`, some point returns after three steps and not before iff
  `a - 1` is a square (`cycle_three_iff`); the same holds for this formula over any field (`three_cycle_iff`). For
  `‖a‖ = 4` with `J a` nonempty, that is the case iff `a` is not a square (`cycle_three_iff_not_square`), so there is always
  a cycle of length three or twelve. For `a = c²` with `c ≠ 0`, the point `(c, c)` returns after four steps and not before
  (`corner_period`). For `a = c²` with `‖c‖ = 2`, a periodic point of `F a` is one of the four points with coordinates `±c`,
  of least period four, or its least period is a multiple of twelve (`period_four_or_twelve`).

`Reading:` INVARIANT. Which of `c` and `-c` is called zero is a choice of labels, and the turn does not depend on it
(`quarter_names`).

Not proved here:

- the behaviour of the map for a coefficient of `y` other than `-1`;
- the full list of cycle lengths for `‖a‖ = 4`. When `a` is a square, lengths four and twelve occur, and any
  other length is a multiple of twelve; the Lean file gives no upper bound. With the bound `24`, which rests on Pezda and
  on a step by hand (see "Cycle lengths" below), the only length left open is `24`. When `a` is not a square and `J a` is
  nonempty, length three occurs; which other lengths occur is not decided here;
- the link to orbits from `turn_square` and `swap_nonsquare`, two statements in `ZMod 8` that model how the next term
  follows from the term before.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Prior art

Searched 2026-12-24, and 2026-12-25 for cycle lengths. A null result says nothing about what exists. The papers marked
"not read" are cited from their abstracts or from the papers named.

The two-sided shift for a polynomial automorphism of the plane:

- R. Devaney and Z. Nitecki, "Shift automorphisms in the Hénon mapping", Comm. Math. Phys. 67 (1979), 137–146: over the
  reals, `(x, y) ↦ (A + B y - x², x)` with `B ≠ 0`; at `B = -1` this is the formula of `F`. Theorem, p. 138, at `B = -1`:
  the nonwandering set is empty for `A < -1`, lies in a square about the origin for `A ≥ -1`, has a continuous
  semi-conjugacy onto the two-sided shift on two symbols for `A ≥ 8`, and for `A > 5 + 2√5` the map on it is conjugate to
  that shift. The same page has the reversal: the inverse map is conjugate to the map with parameters `A/B²`, `1/B` by
  `x → -B y`, `y → -B x`, which at `B = -1` is the exchange of coordinates in `flip_F`.
- C. Petsche, "Attractors associated to a family of hyperbolic p-adic plane automorphisms", arXiv:1810.06708, Theorem 1:
  over a complete, locally compact non-archimedean field of any residue characteristic, with `q` the order of the residue
  field, `(x, y) ↦ (α y + β (x^q - x), x)` with `0 < |α| < 1` and `|β| = q` is conjugate on its attractor to the full
  two-sided shift on the residue field.
- C. F. Woodcock and N. P. Smart, "p-adic chaos and random number generation", Experiment. Math. 7 (1998), 333–342 (not
  read): that conjugacy on the pairs of `p`-adic integers for `α = 1`, `β = 1/p`, according to Petsche, p. 3.
- Over `ℚ_[2]` both are standard Hénon maps `(u, v) ↦ (A + α v - u², u)` with `‖A‖ = 16`, after an affine change of
  coordinates (`horseshoe_coords`, `horseshoe_size`). § III has `α = -1`, which neither covers, and every `‖A‖ > 4`.
- K. Allen, D. DeMark and C. Petsche, "Non-Archimedean Hénon maps, attractors, and horseshoes", arXiv:1610.04271,
  Theorems 1 and 28: the same map, in odd residue characteristic. Over a locally compact non-archimedean field, for
  `(x, y) ↦ (a + b y - x², x)` with `b ≠ 0` and `|a| > max(1, |b|²)`, the filled Julia set is empty iff `a` is not a
  square, and for `a` a square the map on it is topologically conjugate to the two-sided shift on two symbols. They say
  that the case of residue characteristic 2 "would also be very interesting to consider", and that much of their work
  would apply there with suitable modifications. § III is that statement over `ℚ_[2]` for `b = -1`, with `‖a‖ > 4` in
  place of their `|a| > 1`; at `‖a‖ = 4` both halves fail (`five_quarters`, `not_shift`). For `|b| = 1` their Theorem 1
  (a), (b), (e) gives the three cases for this map: the filled Julia set is compact, and it is empty, or the closed unit
  ball, or carries that shift. `compact_J` and `three_cases` are the counterparts over `ℚ_[2]` for `b = -1`.
- D. K. Arrowsmith and F. Vivaldi, "Some p-adic representations of the Smale horseshoe", Phys. Lett. A 176 (1993),
  292–294 (not read): `p`-adic automorphisms related to horseshoe dynamics, for maps other than the standard Hénon map,
  according to Allen, DeMark and Petsche, § 1.

For `‖a‖ ≤ 4` (§ IV), where `J a` is not empty, the mechanism is good reduction, at `‖a‖ = 4` after a translation. It is
in Allen, DeMark and Petsche, Theorem 1 (b), for this map in odd residue characteristic; in Benedetto, Briend and
Perdry, Theorem 1.1 (2), in one variable; and in the proof of Theorem 6 of Dremov, Shabat and Vytnova, in one variable,
for residue characteristic 2 and `|4c| ≤ 1`, where the filled Julia set is the part in the field of a unit disc about a
fixed point, possibly in a quadratic extension, and the map does not expand distances on it.

- S. Marcello, "Sur la dynamique p-adique arithmétique des automorphismes de l'espace affine", arXiv:math/0310417,
  Theorem A: one bound for the periods of all maps in a group of automorphisms of the plane over a `p`-adic field.
  Whether the maps with `‖a‖ = 4` belong to that group was not checked.

Cycle lengths:

- T. Pezda, "On cycles and orbits of polynomial mappings ℤ² → ℤ²", Acta Math. Inform. Univ. Ostraviensis 10 (2002), 95–102,
  proof of Theorem 2.1, p. 101: some polynomial map with 2-adic integer coefficients has a cycle of length `k` on the pairs
  of 2-adic integers iff `k` is `1`, `2`, `3`, `4`, `6`, `8`, `9`, `12`, `16`, `18` or `24`. For `‖a‖ = 4` and `J a`
  nonempty, moving the origin to `(1/2, 1/2)` makes `F a` on `J a` such a map on those pairs, so no cycle of `F a` is longer
  than `24` (by hand, not in the Lean file). The list says which lengths occur for some map, not for which `F a`.
- D. Sterling, H. R. Dullin and J. D. Meiss, "Homoclinic bifurcations for the Hénon map", arXiv:chao-dyn/9904019, p. 9:
  over the reals, the two orbits of period three of `(x, y) ↦ (y - k + x², -x)`, written out, created at `k = 1`. Changing
  the sign of `x` turns that map into `F k`, and one of the two orbits into the orbit of `(t, t)` with `t² = k - 1` that the
  proof of `three_cycle_iff` uses. H. R. Dullin and A. V. Ivanov, "(Vanishing) twist in the saddle-centre and
  period-doubling bifurcation", arXiv:nlin/0305033, § 5, p. 16, also have the pair of orbits created at `k = 1`, with a
  point on the line `x = -y`, which the change of sign turns into `x = y`.
- G. de Azevedo Silveira, "Rational cycles of periods three and four for quadratic Hénon maps", an unrefereed preprint,
  github.com/guilhermesilveira/henon-conj4-counterexample at commit `c2a68b3`, Proposition 2.1, p. 3: all cycles of length
  three of `(x, y) ↦ (y, y² + c + b x)` over the rationals. At `b = -1` they exist iff `c = -1 - r²` for some rational `r`.
  Changing signs and exchanging the coordinates turns that map into `F (-c)`, so this is `three_cycle_iff` over the
  rationals. In Lean there, `reproducibility/lean/core/SemanticBridge.lean`: `minus_one_minimal`, a point of least period
  three at `b = -1`, `c = -1`, and `universal_minimal`, one for each rational `b ≠ -1`.
- The cycle of length three and its condition are therefore known. Added here are the field, `ℚ_[2]` in `cycle_three_iff`
  and any field in `three_cycle_iff`, and the Lean statement of the equivalence.
- The cycle of length four in `corner_period` is known too. S. Ushiki, "Parabolic bifurcations of area-preserving Hénon
  maps", a note dated Kyoto, May 2016, on the author's page, § 3, Case I: over the complex numbers, the map
  `(x, y) ↦ (y, y² + α - x)` has the orbit of period four with `y₀ = y₁ = s` and `y₂ = y₃ = -s`, where `α = -s²` by the
  equations there. The change `(x, y) ↦ (-y, -x)` turns that map into `F (s²)` and the orbit into the four points with
  coordinates `±s`. Sterling, Dullin and Meiss, as above, Table 1, p. 10, list by symbols two orbits of period four born from
  a fixed point at `k = 0`; the four points have, in cyclic order, the signs of the first, `(+ - - +)`. Added in
  `corner_period` are the field `ℚ_[2]` and the Lean statement.
- The proof of `cycle_twelve` uses the method of symmetric orbits: look for a point fixed by a reversing symmetry that some
  steps carry to another such point. Sterling, Dullin and Meiss use symmetric orbits for this map over the reals, p. 30: the
  reversing symmetry is `(x, y) ↦ (-y, -x)`, which the change of sign above turns into the exchange of coordinates
  (`flip_F`), and a periodic symmetric orbit has exactly two points on the fixed sets of the symmetry and its companion.
  J. A. G. Roberts and F. Vivaldi, "A combinatorial model for reversible rational maps over finite fields",
  arXiv:0905.4135, pp. 1–2, state reversibility over any field, with the area-preserving Hénon map as an example, and count
  symmetric cycles over finite fields. For the origin of reversibility they cite, among others, R. De Vogelaere, "On the
  structure of symmetric periodic solutions of conservative systems, with applications", in Contributions to the Theory of
  Nonlinear Oscillations IV, Princeton (1958), 53–84 (not read).
- P. S. Casas and R. Ramírez-Ros, "Classification of symmetric periodic trajectories in ellipsoidal billiards",
  arXiv:1203.6188, Theorem 1 (c) (i), p. 4, which they call an old result: for a diffeomorphism of a manifold that is the
  composition of two involutions, an orbit is symmetric under them with period `2k` iff it has a point in the fixed set of
  one of them that `k` steps carry into the same fixed set. `F a` over `ℚ_[2]` is outside that setting, and `cycle_twelve`
  does not rest on the theorem. Its proof has the same form: the involution is the exchange of coordinates, its fixed set
  is the line `x = y`, and `k = 6`. That no smaller number of steps returns the point is a separate step there.
- M. Kang, arXiv:2310.07404: a cycle of a polynomial map of the plane with integer coefficients, through an integer point,
  has length at most `24`. In Lean: google-deepmind/formal-papers-2023 at commit `b881300`, `arxiv/2310.07404`,
  `primitivePeriod_affinePlane_le_twentyFour`; and `twoAdic_plane_period_ne_eight`: if such a map fixes the origin modulo 2
  and meets a condition on its derivative there, the origin does not have period `8`.

One variable:

- R. Benedetto, J.-Y. Briend and H. Perdry, "Dynamique des polynômes quadratiques sur les corps locaux", J. Théor.
  Nombres Bordeaux 19 (2007), 325–336, Theorem 1.1: over a complete non-archimedean field, the residue characteristic 2
  included, a quadratic polynomial either has an empty Julia set or is topologically conjugate on it to the one-sided
  shift on two symbols. Its three cases, p. 327, stated for a monic polynomial: the filled Julia set is empty; it is a
  closed disc of radius 1; or the map on it is conjugate to that shift. `three_cases` has the same shape for the map of
  two variables. Theorem 1.2 decides the case over a local field of characteristic other than 2.
- V. Dremov, G. Shabat and P. Vytnova, "On the chaotic properties of quadratic maps over non-archimedean fields",
  AIP Conf. Proc. 826 (2006), 43–54, Theorem 6: in residue characteristic 2, `x ↦ x² + c` has positive topological entropy
  iff `|4c| > 1` and `1 - 4c` is a square.
- S. Fan and L. Liao, arXiv:1706.01227, Theorem 1.2: for `|a| > 1` the map `x ↦ a x + 1/x` over the 2-adic numbers has a
  full shift on two symbols iff `1 - a` is a square, and otherwise every point goes to infinity.
- Woodcock and Smart, as above (not read; cited from arXiv:2611.37793, Theorem 1):
  `x ↦ (xᵖ - x)/p` on the `p`-adic integers is conjugate to the one-sided shift on `p` symbols.
- E. Thiran, D. Verstegen and J. Weyers, "p-adic dynamics", J. Statist. Phys. 54 (1989), 893–913 (not read): the
  quadratic map over the `p`-adic numbers, for `p ≠ 2` according to Benedetto, Briend and Perdry.
- A. Fan, L. Liao, Y. Wang and D. Zhou, "p-adic repellers in ℚ_p are subshifts of finite type", C. R. Acad. Sci. Paris 344
  (2007), 219–224 (not read).

Stable points and shifts:

- C. Good, R. Leek and J. Mitchell, "Equicontinuity, transitivity and sensitivity: the Auslander-Yorke dichotomy
  revisited", arXiv:1903.09060, Theorem 2.22, p. 12: let a continuous map of a Hausdorff space be topologically transitive
  and have a point of topological equicontinuity. Then those points are exactly the points with dense orbit. The iterates
  are forward, and neither a metric nor compactness is assumed. For Hausdorff alphabets `stable_not_shift` and
  `stable_not_one_sided` follow from it: the full shift is transitive, a Lyapunov-stable fixed point is a point of
  topological equicontinuity, and a fixed point of a Hausdorff space with more than one point has no dense orbit. The
  proofs here use neither transitivity nor a Hausdorff condition.
- E. Kontorovich and M. Megrelishvili, "A note on sensitivity of semigroup actions", arXiv:math/0607440, Lemma 3.3,
  pp. 3–4: in a topologically transitive metric system every equicontinuity point has a dense orbit. The space need not be
  compact, and the iterates of one map, forward only, are a case.
- E. Akin and E. Glasner, "WAP Systems and Labeled Subshifts", arXiv:1410.4753, Lemma 1.22, p. 21: in an expansive metric
  system, a point is an equicontinuity point iff it is isolated. They call it obvious, and note that every subshift is
  expansive. Their equicontinuity points are for all iterates of a homeomorphism, forward and backward; the stability in
  `stable_not_shift` is for forward iterates only.

Maps that increase no distance:

- H. Freudenthal and W. Hurewicz, "Dehnungen, Verkürzungen, Isometrien", Fund. Math. 26 (1936), 120–122, Satz Ib: in a
  totally bounded metric space, a map that increases no distance and has dense image is an isometry. For a metric space and
  the two-sided shift on two symbols, `nonexpanding_not_shift` follows from it and `isometry_not_shift`. For a compact T0
  alphabet it gives `nonexpanding_not_one_sided` without that lemma: the map would be an isometry, so injective, and the
  one-sided shift on two or more symbols is not. The proofs here are direct and do not assume the alphabet compact.
- M. Foreman and B. Weiss, "Odometer Based Systems", arXiv:2009.10162, Proposition 14: an isometry of an infinite compact
  metric space is not expansive, and the shift on a compact two-sided subshift is. They call the first part trivial.

In Lean:

- For the shift on two symbols, `stable_not_shift` and `stable_not_one_sided` follow from statements in two repositories.
  google-deepmind/formal-papers at commit `da9b15a`, `PaperLib/Dynamics/CellularAutomaton/Equicontinuity.lean`,
  `isSensitive_twoSidedShift_bool`: the two-sided shift is sensitive, so no point of it is an equicontinuity point for
  forward iterates. google-deepmind/formal-papers-2023 at commit `b881300`,
  `arxiv/2303.12349/Papers/arxiv_2303_12349/Shadowing.lean`, `isIFSSensitivePt_cantorShift`: the same for each point of the
  one-sided shift. `PaperLib/Dynamics/Topological/Sensitivity.lean` in the first,
  `IsTopologicalConjugacy.equicontinuousPts_image_of_compactSpace`: a conjugacy of compact spaces carries equicontinuity
  points to equicontinuity points. The proofs here do not assume the alphabet finite, discrete or compact.
- google-deepmind/formal-papers at commit `da9b15a`, `PaperLib/Analysis/Normed/Plasticity.lean`,
  `isometry_of_surjective_lipschitzWith_one_of_totallyBounded`: the theorem of Freudenthal and Hurewicz for a surjective
  map of a totally bounded pseudometric space. `PaperLib/Dynamics/Topological/UtzFinite.lean`,
  `not_bijective_oneSidedShift`: the one-sided shift on two or more symbols is not bijective.
- google-deepmind/formal-papers-2025 at commit `2b76ada`, `arxiv/2509.08251/Papers/arxiv_2509_08251/ThreeDimHenon.lean`,
  `henon2D_conjugate_twoShift`: over the reals, `(x, y) ↦ (a - x² - y, x)` with `a > 5 + 2√5`, on the maximal invariant
  set of a square about the origin, is conjugate to the two-sided shift on two symbols. In the same repository,
  `arxiv/2511.20535` treats a different 2-variable map over the `p`-adic numbers, `(x, y) ↦ (x y + c, x)`, and
  `arxiv/2507.02133` the filled Julia sets of one-variable polynomials over `ℂ_[p]`.
- google-deepmind/formal-papers-2022 at commit `3945eb9`, `arxiv/2212.06672`, `theorem_4_smale_horseshoe`: a real
  Hénon map in several dimensions which, under size conditions on its parameters, has a compact invariant set that maps
  onto the two-symbol shift. In the same repository,
  `arxiv/2212.11280/Papers/arxiv_2212_11280/IdealHorseshoeConjugacy.lean`, `idealHorseshoe_topologicalConjugacy` and
  `smaleHorseshoe_conjugacy`: a homeomorphism from the invariant set of a horseshoe to the two-sided sequences of two
  symbols, carrying the map to the shift; the first under conditions on nested squares and
  fibres, the second for a piecewise linear horseshoe on the real unit square.
- google-deepmind/formal-papers-2026 at commit `f9d1bd9`, `arxiv/2609.24449/Papers/arxiv_2609_24449/Henon.lean`: the
  complex family `(x, y) ↦ (x² + c - b y, x)`, its filled Julia set from forward and backward orbits, and, for `b ≠ 0`,
  a bound on that set.
- google-deepmind/formal-papers-2025 at commit `2b76ada`, `arxiv/2509.08251/Papers/arxiv_2509_08251/HenonMaps.lean`,
  `henonMapIIIInv_eq_swap_conj`: the reversal of `flip_F` for a map of real 4-space.
- TauCeti, github.com/TauCetiProject/TauCeti at commit `4cab274`, `TauCeti/Dynamics/Expansive.lean`,
  `Isometry.not_isExpansive`: no isometric permutation of a space with a non-isolated point is expansive.
  `TauCeti/Dynamics/SymbolicDynamics/Expansive.lean`, `Subshift.isExpansiveAction_self`: the two-sided full shift on a
  discrete alphabet is expansive. `IsExpansiveAction.congr`, in the first file, carries expansiveness across a uniform
  conjugacy. The proof of `isometry_not_shift` here does not use expansiveness.
- TauCeti, at the same commit, `TauCeti/Dynamics/Entropy/Equicontinuous.lean`,
  `coverEntropy_univ_eq_zero_of_lipschitzWith_one`: a map of a nonempty compact space that increases no distance has
  topological entropy `0`; and `TauCeti/Dynamics/Entropy/FullShift.lean`, `coverEntropy_shift_int` and
  `coverEntropy_shift_nat`: the two-sided and the one-sided full shift on a finite discrete alphabet have the logarithm of
  the number of symbols. With the invariance of topological entropy under conjugacy, they are another route to
  `nonexpanding_not_shift` and `nonexpanding_not_one_sided` for those alphabets.
- google-deepmind/formal-papers at commit `da9b15a`, `PaperLib/Dynamics/Topological/Expansivity.lean`,
  `isPositivelyExpansive_oneSidedShift`: the one-sided shift on a discrete alphabet is positively expansive for the
  metric `(1/2)^n`, with `n` the first place where two sequences differ; and
  `isPositivelyExpansive_iff_of_homeomorph_compactSpace`: on compact spaces a conjugacy keeps that property. If a map
  that increases no distance is positively expansive, the distances between distinct points have a common positive lower
  bound, so a compact space that has such a map is finite. That is another route to `nonexpanding_not_one_sided`, for a
  finite discrete alphabet. TauCeti, at the commit above, `TauCeti/Dynamics/SymbolicDynamics/Expansive.lean`,
  `isPositivelyExpansive_shift_piNat`, also has the one-sided shift on a discrete alphabet positively expansive, for the
  same metric.
- cmu-l3/reuF2F at commit `230023d`, `lean/reuF2F/allen2018non.lean`: defines `(x, y) ↦ (a + b y - x², x)`, `b ≠ 0`,
  over a field and its filled Julia set over a normed field, and states Conjecture 1 of Allen, DeMark and Petsche with
  the proof left as `sorry`.

The Lean sources above were read in part at the commit named, not built.
