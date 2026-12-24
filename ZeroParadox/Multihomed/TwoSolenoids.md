# TwoSolenoids — two dyadic solenoids in the 3-sphere, exchanged by one flip that reverses the motion

Ride-along companion to `ZeroParadox/Multihomed/TwoSolenoids.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLIV.

## Formal Overview (AI-assisted)

The carrier is Mathlib's unit sphere of `EuclideanSpace ℂ (Fin 2)`, a round 3-sphere, with points written
`(a, b)`. Two involutions act on it: `R` swaps the coordinates, and `G c` sends `(a, b)` to
`(-a - 2c b²/‖b‖, b)` divided by its norm. The motion is `F c = R * G c`.

- § I. For any two involutions `R` and `g` of a type, `R` conjugates `R * g` to its inverse
  (`flip_reverses`), and carries the core of a set `N` onto the core of `R '' N` for the inverse map
  (`flip_core`). The core of `N` is what is left of `N` after every number of steps.
- § II. For a homeomorphism that carries a compact set into itself, every point off the repelling core
  ends up in every open set around the attracting one (`runs_to_core`).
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

`Reading:` INVERSION. The flip exchanges two disjoint sets and is, one level down, the exchange of `0` and
`∞` on `OnePoint ℂ`. It does not identify them.

Not proved here: that the cores are solenoids for `1 < c < 2`; that `F c` is smooth or its cores
hyperbolic; that `F c` is one of the maps of the prior art below.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Prior art

Searched 2026-12-24. A null result says nothing about what exists. The papers marked "abstract only" were not read.

The pair of solenoids and the exchange of the two rings:

- J. C. Gibbons, "One-dimensional basic sets in the three-sphere", Trans. AMS 164 (1972), 163–178.
  Diffeomorphisms of the 3-sphere with one solenoid as source and one as sink (Theorem 3.5), the double
  covering on both sides included, and an involution of the 3-sphere exchanging the two solid pieces,
  built from `(r, θ, φ) ↦ (1/r, θ, φ)` (Proposition 1.3). His maps are smooth; `F c` is shown here only to
  be a homeomorphism. Not located in his text: that the involution conjugates the map to its inverse, or
  carries one solenoid onto the other.
- B. Jiang, Y. Ni and S. Wang, "3-manifolds that admit knotted solenoids as attractors",
  arXiv:math/0403427, Theorem 2: a closed orientable 3-manifold has a diffeomorphism whose non-wandering
  set is a union of finitely many Smale solenoids iff it is a lens space `L(p, q)` with `p ≠ 0`, and the
  set can then be chosen to be two explicit `(p + 1)`-adic solenoids, `p + 1 ≠ 0, ±1`. The 3-sphere is
  the case `p = 1`.
- V. Medvedev and O. Pochinka, Chaos 36 (2026) 063107, doi:10.1063/5.0329480 (abstract only): on the
  3-sphere, every such map is associated with an exchangeable braid.
- J. C. Gibbons, "A note on one-dimensional attracting sets in the three-sphere", Proc. AMS 31 (1972),
  620–621 (abstract only).

§ I, two involutions:

- That a reversible map is a composition of two involutions is credited to G. D. Birkhoff, "The restricted
  problem of three bodies", Rend. Circ. Mat. Palermo 39 (1915), in J. Kang, arXiv:1410.3997, Remark 2.1.
- TauCeti, github.com/TauCetiProject/TauCeti at commit `f55e3bd`:
  `TauCeti.conj_mul_eq_inv_of_mul_self_eq_one` (`TauCeti/Algebra/Group/Basic.lean`) has the content of
  `flip_reverses`, and `Function.Involutive.semiconj_mul`
  (`TauCeti/GroupTheory/Perm/Cycle/Reversal.lean`) the step of `flip_pow`.

§ IV, the attractor as the dyadic solenoid:

- google-deepmind/formal-papers-2024 at commit `386f845`, `SolenoidMap.lean`, formalizing I. del Amo,
  G. Datseris and M. Holland, arXiv:2411.14297: in Lean, the attractor of a map of a solid torus is
  homeomorphic to the dyadic solenoid, the map corresponding to the shift (`solenoidConjugacy`,
  `solenoidConjugacy_semiconj`). § IV here is that statement for `F c` on the 3-sphere, and for the second set.
- The dyadic solenoid itself in Lean: google-deepmind/formal-papers at commit `c6d284c`,
  `PaperLib/Dynamics/Ergodic/DyadicSolenoid.lean`; D. R. MacIver, in LeanPool/lean-pool at commit `7cac327`,
  `LeanPool/TopologyByExample/Spaces/DyadicSolenoid.lean`.
- D. V. Chistyakov, arXiv:math/0202089, Theorems 8 and 9: explicit embeddings of `p`-adic solenoids in
  Euclidean 3-space.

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

The Lean sources above were read at the commits named, not built. Not located as of 2026-12-24, in the
searches and texts above: one involution that both conjugates such a map to its inverse and carries one
solenoid onto the other.
