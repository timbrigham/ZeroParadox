# TwoSolenoids — two dyadic solenoids in the 3-sphere, exchanged by one flip that reverses the motion

Ride-along companion to `ZeroParadox/Multihomed/TwoSolenoids.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLIV.

## Formal Overview (AI-assisted)

The carrier is Mathlib's unit sphere of `EuclideanSpace ℂ (Fin 2)`, a round 3-sphere, with points written
`(a, b)`. Two involutions act on it: `R` swaps the coordinates, and `G c` sends `(a, b)` to
`(-a - 2c b²/‖b‖, b)` divided by its norm, the middle term being `0` at `b = 0`. The motion is
`F c = R * G c`.
The two solid rings are `|a| ≤ |b|` (`inner`) and `|b| ≤ |a|` (`outer`). The pulling set `pull c` is what is
left of the first after every number of steps of `F c`; the pushing set `push c` is what is left of the second
after every number of steps of its inverse. For `1 < c` they are, in the standard terms, an attractor and a repeller
(`F_inner`, `one_flip`).

- § I. For any two involutions `R` and `g` of a type, `R` conjugates `R * g` to its inverse
  (`flip_reverses`), and carries the core of a set `N` onto the core of `R '' N` for the inverse map
  (`flip_core`). The core of `N` is what is left of `N` after every number of steps.
- § II. In a Hausdorff space, let `f` be a continuous permutation that carries a compact set `N` into itself,
  and let `M` be a set that covers the space together with `N`. Every point off the core of `M` for the
  inverse of `f` ends up in every open set around the core of `N` for `f` (`runs_to_core`).
- § III. For `1 < c` (`one_flip`): `R` conjugates `F c` to its inverse, carries the pulling set `pull c`
  onto the pushing set `push c`, the two are disjoint, and every point off `push c` runs to `pull c`.
  `R` is an isometry of the round sphere (`isometry_flipR`).
- § IV. For `2 ≤ c`, `pull c` is homeomorphic to the dyadic solenoid, the inverse limit of circles under
  squaring, with `F c` acting as squaring (`pull_is_solenoid`); `push c` is one too, with the inverse
  of `F c` acting as squaring (`push_is_solenoid`).
- § V. The Hopf map `(a, b) ↦ a / b` into `OnePoint ℂ` is continuous, and carries `R` to `onePointInv`,
  `z ↦ 1/z` (`hopf_flipR`). The two solid rings are the preimages of the closed unit disk around `0` of ℂ
  and of its image under `z ↦ 1/z`, the disk around `∞` (`mem_inner_iff_hopf`, `mem_outer_iff_hopf`).
  Two points have the same image iff a unit complex number carries one to the other (`hopf_eq_iff`).
  For `c ≠ 0` no map of `OnePoint ℂ` is covered by `F c` (`F_not_descend`).
- § VI. For `c ≠ 0`, `F c` is not smooth: it takes some smooth curve to one with no derivative at a point
  (`F_not_smooth`).

`Reading:` INVERSION. For `1 < c` the flip exchanges two disjoint sets; it is, one level down, the exchange of `0` and
`∞` on `OnePoint ℂ`. It does not identify them.

Not proved here: that the cores are solenoids for `1 < c < 2`; that the cores are hyperbolic; that `F c` is
conjugate to one of the maps of the prior art below.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Prior art

Searched 2026-12-24. A null result says nothing about what exists. The papers marked "abstract only" were not read.

The pair of solenoids, the exchange of the two rings, and the reversal:

- J. H. Hubbard and R. W. Oberste-Vorth, "Hénon mappings in the complex domain I: the global topology of
  dynamical space", Publ. Math. IHÉS 79 (1994), 5–46, doi:10.1007/bf02698886, pages 20–23. The closest
  prior art. The unit sphere of `ℂ²` is two solid tori exchanged by `(u, v) ↦ (v, u)`; a homeomorphism `h_d`
  of the 3-sphere, a conjugate of that swap composed with a rotation, has one attracting and one repelling
  solenoid, and "is conjugate to its inverse" (Proposition 4.3). Here: a closed formula on
  the round sphere, and ranges of `c`.
- J. H. Hubbard and R. W. Oberste-Vorth, "Linked Solenoid Mappings and the Non-Transversality Locus Invariant",
  Indiana Univ. Math. J. 50 (2001), 553–566. The name "linked solenoid mapping" for a homeomorphism of the
  3-sphere with an attracting and a repelling solenoid in the two solid tori that cut the sphere (§ 2), and
  an "almost explicit construction" of standard ones on the unit sphere of `ℂ²` (§ 4); the map exchanging the
  two solid tori comes from an existence lemma (Lemma 4.5).
- The flip is the classical one. For maps `(x, y) ↦ (p(x) - y, x)` the swap `(x, y) ↦ (y, x)` conjugates the map
  to its inverse: R. Dujardin and C. Favre, arXiv:1405.1377, § 7. The same map, with the coordinates exchanged, as the
  swap after a second involution, the shape of `F c = R * G c`: J. Déserti, arXiv:1708.01569, Lemma 4.6; A. Gómez
  and J. D. Meiss, "Reversible polynomial automorphisms of the plane: the involutory case", Phys. Lett. A 312
  (2003), 49–58, pages 51 and 55. With a general
  function in place of the polynomial, in the exchanged coordinates: M. Gonchenko, S. Gonchenko and K. Safonov,
  arXiv:2006.02542, § 2.
- The same reversal in Lean, for a map of real 4-space: google-deepmind/formal-papers-2025 at commit `2b76ada`,
  `arxiv/2509.08251/Papers/arxiv_2509_08251/HenonMaps.lean`, `henonMapIIIInv_eq_swap_conj`.
- J. Hubbard, P. Papadopol and V. Veselov, arXiv:math/9709227, Theorem XI.1: a composition of Hénon mappings
  extends to a 3-sphere at infinity, with an attracting and a repelling solenoid, the map conjugate to the
  shift on one and to its inverse on the other. That is the shape of § IV. Writing `x` for the second
  coordinate and `y` for the first, `F c` is `(x, y) ↦ (-2c x²/‖x‖ - y, x)` divided by its norm (`zb_F`, `za_F`):
  the form `(x, y) ↦ (p(x) - δ y, x)` of a Hénon mapping, with `δ = 1` and `-2c x²/‖x‖` in place of the polynomial.
  The map `x ↦ x²/‖x‖` (`dbl`) is the winding map of A. Fletcher and D. Goodman, arXiv:1006.0622, Example 4.1.
  Not proved here: that `F c` is conjugate to one of their maps.
- J. C. Gibbons, "One-dimensional basic sets in the three-sphere", Trans. AMS 164 (1972), 163–178.
  Diffeomorphisms of the 3-sphere with one solenoid as source and one as sink (Theorem 3.5), the double
  covering on both sides included, and an involution of the 3-sphere exchanging the two solid pieces,
  built from `(r, θ, φ) ↦ (1/r, θ, φ)` (Proposition 1.3). His maps are smooth; `F c` is not for `c ≠ 0`
  (`F_not_smooth`).
- J. C. Gibbons, "A note on one-dimensional attracting sets in the three-sphere", Proc. AMS 31 (1972),
  620–622: for a diffeomorphism satisfying Smale's axioms A and B whose non-wandering set consists of zero- and
  one-dimensional sinks and sources, that set is one sink and one source of the same dimension.
- S. Smale, "Differentiable dynamical systems", Bull. AMS 73 (1967), 747–817, p. 788: from an
  expanding endomorphism of a compact manifold `M`, an attractor `⋂ hᵐ(D × M)` with a hyperbolic structure,
  locally the product of a Cantor set and a manifold. The figure there is the case `z ↦ z²` on the circle: a solid
  torus and its image, winding twice inside it.
- B. Jiang, Y. Ni and S. Wang, "3-manifolds that admit knotted solenoids as attractors",
  arXiv:math/0403427, Theorem 2: a closed orientable 3-manifold has a diffeomorphism whose non-wandering
  set is a union of finitely many Smale solenoids iff it is a lens space `L(p, q)` with `p ≠ 0`, and the
  set can then be chosen to be two explicit `(p + 1)`-adic solenoids, `p + 1 ≠ 0, ±1`. The 3-sphere is
  the case `p = 1`. Their introduction credits the 2-adic solenoid to Vietoris, 1927.
- N. Isaenkova and E. Zhuzhoma, arXiv:1405.5064, Theorem 3: a family of diffeomorphisms of the 3-sphere
  starting from one with a solenoid attractor and a solenoid repeller.
- T. Medvedev and O. Pochinka, Chaos 36 (2026) 063107, doi:10.1063/5.0329480 (abstract only): a
  diffeomorphism of the 3-sphere whose source and sink are Smale solenoids is associated with an exchangeable braid.

§ I, two involutions:

- A map conjugated to its inverse by an involution is called strongly reversible, and is the same thing as a
  composite of two involutions: N. Gill, A. G. O'Farrell and I. Short, arXiv:0710.3997, introduction.
- J. Kang, arXiv:1410.3997, Remark 2.1, credits the observation for reversible maps to G. D. Birkhoff, "The
  restricted problem of three bodies", Rend. Circ. Mat. Palermo 39 (1915).
- TauCeti, github.com/TauCetiProject/TauCeti at commit `f55e3bd`, `TauCeti/Algebra/Group/Basic.lean`:
  `TauCeti.conj_mul_eq_inv_of_mul_self_eq_one` has the content of `flip_reverses`, and
  `TauCeti.semiconjBy_mul_zpow_neg_of_mul_self_eq_one` that of `flip_pow`.

§ II, the core that draws points in:

- An attractor-repeller pair, after C. Conley: M. R. Razvan, arXiv:math/0009184, § 2 for the definition and
  Lemma 3.1 for a uniform form of the convergence, for flows on metric spaces.
- Mathlib, `Mathlib/Dynamics/OmegaLimit.lean`: `eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset`,
  in a Hausdorff space, a set eventually carried into a compact set is eventually carried into every open set around its
  omega-limit set.

§ IV, the attractor `pull c` as the dyadic solenoid:

- Hubbard and Oberste-Vorth, the paper above, Theorem 3.1 and Proposition 3.6: for a map of degree `d` of a solid
  torus, a circle-valued function carried to its `d`-th power by the map; for their solenoidal mappings, the
  values of that function along the orbit give a homeomorphism from the attractor to the inverse limit. `ang_F`
  and `code` are that construction for `F c`, with `d = 2`.
- google-deepmind/formal-papers-2024 at commit `386f845`,
  `arxiv/2411.14297/Papers/arxiv_2411_14297/SolenoidMap.lean`, formalizing I. del Amo,
  G. Datseris and M. Holland, arXiv:2411.14297: in Lean, the attractor of a map of a solid torus is
  homeomorphic to the dyadic solenoid, the map corresponding to the shift (`solenoidConjugacy`,
  `solenoidConjugacy_semiconj`). § IV here is that statement for `F c` on the 3-sphere, and for the second set.
- The dyadic solenoid itself in Lean: google-deepmind/formal-papers at commit `c6d284c`,
  `PaperLib/Dynamics/Ergodic/DyadicSolenoid.lean`; D. R. MacIver, in LeanPool/lean-pool at commit `7cac327`,
  `LeanPool/TopologyByExample/Spaces/DyadicSolenoid.lean`.
- D. V. Chistyakov, arXiv:math/0202089, Theorem 8: explicit embeddings of `p`-adic solenoids in Euclidean
  3-space.

§ V, the Hopf map:

- H. Hopf, Math. Ann. 104 (1931), 637–665, for the map (text not read).
- Arthur742Ramos/ComputationalPathsLean at commit `5777aa8`,
  `ComputationalPaths/Path/Homotopy/HopfFibration.lean`: `hopfMap_swapTotal`, the coordinate swap covers a
  half turn of the 2-sphere, which is `z ↦ 1/z` in the coordinate `a / b`: the content of `hopf_flipR`.
- TauCeti at commit `f55e3bd`, `TauCeti/Geometry/Manifold/Instances/Sphere/Hopf.lean`:
  `hopfMap_eq_hopfMap_iff`, the content of `hopf_eq_iff`.
- google-deepmind/formal-papers at commit `da9b15a`,
  `PaperLib/AlgebraicTopology/Sphere/ProjectiveLine.lean`: the complex projective line as `OnePoint ℂ`, by the
  ratio of the coordinates.
- S. Antoniou and S. Lambropoulou, arXiv:1603.03644, Remark 6: the nested tori over parallels of the 2-sphere,
  and the two core curves over its poles.

The Lean sources above were read at the commits named, not built.
