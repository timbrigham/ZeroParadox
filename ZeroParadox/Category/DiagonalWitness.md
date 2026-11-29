# The relativized Lawvere witness: level sets, topology and prior art

Argument and attribution for `ZeroParadox/Category/DiagonalWitness.lean`, moved from its module
docstring. The Lean file holds the declarations, the Engineer's Take and the per-declaration glosses.

`ZeroParadox/DiagonalFixedPoint.lean` *collects* the faces of self-reference; the Lean file asks what
they **minimally have in common**, one level beneath the μ/ν fork. The engine is the diagonal argument of **Lawvere
(1969)**, restated by **Yanofsky (2003)**; that whether the witness exists is *category-relative* is the
recognized effective-topos / Turing-category observation (**Hyland 1982; Cockett–Hofstra 2008**).
Section 3.7 of **van Oosten 2008** (*Realizability: An Introduction to its Categorical Side*) is a
sketch of A. Bauer's ideas (p. 231), from the paper van Oosten cites as [13] (p. 230); we identify that
paper as **Bauer 2006**, "First Steps in Synthetic Computability Theory", ENTCS 155. In that section
Prop. 3.7.1 (p. 231, credited to Lawvere) gives every map `B → B` a fixed point from a surjection
`A → B^A`, and Cor. 3.7.7 (p. 233), "the Recursion theorem", is derived from §3.7's single non-logical
axiom, that `Σ^N` is enumerable (p. 232), `Σ` being the r.e. subobject classifier (p. 231), in a topos
where `N` is projective and internally projective, every ¬¬-stable subobject of an (internally)
projective object is (internally) projective, and Markov's Principle holds (p. 231).
The Lean file only *packages* the Lawvere–Yanofsky diagonal and the category-relative observation —
`HasWitnessRel` is a formalization lever, not a new theorem, and its level sets are the per-face
verdicts already proven in `ZeroParadox/Category/Lawvere.lean` §V–VI.
Another Lean formalization, in MeTTapedia's history from 2026-10-02 (the Lean file `ZeroParadox/Category/DiagonalWitness.lean` landed 2026-07-18): MeTTapedia's
`Logic/Diagonal/Lawvere.lean` (zariuq/MeTTapedia@7d2656ba) states the
diagonal step relative to a relation and a class of maps (`PointSurjectiveOn`, `diagonal`,
`exists_fixedPoint_of_pointSurjectiveOn`); its relativization runs over a relation `R` and a class of maps, ours
(`HasWitnessRel β M`) over a class on the `EvalClass` quotient with equality. Both engines depend on no axioms
(measured 2026-11-29).
There the bare `HasLawvereWitness β` (a point-surjection `α → (α → β)`) is FALSE for every nontrivial
type in **Set** (Cantor), so the lattice and 2-adic faces are *posited* fixed points, while the
computability (Kleene) face is *genuine* — in the **effective** category.

## The underlying level: the witness relative to an admissible endomap class

`HasWitnessRel β M` relativizes the diagonal hypothesis to a class `M` of admissible endomaps: a
self-application `e : α → (α → β)` whose range contains the diagonal `fun x => g (e x x)` for every
`g ∈ M`. This is the minimal requirement — the witness only has to dodge the diagonals of the maps `M`
that "count" in the ambient category. The face table becomes level sets of ONE predicate:
- **M coarse (all endomaps), β nontrivial** — a fixed-point-free swap is admissible ⇒ no witness. Set
  floor faces are *posited*, wall faces *refuted*.
- **M fine (computable endomaps)** — with `HasWitnessRel`'s literal equality the obstruction stays:
  `fun c => Code.pair c c` is computable and fixes no code (`code_pair_diag_fixedPointFree`,
  `ZeroParadox/Category/Lawvere.lean`; the `example` after `no_witnessRel_of_admissible_fpf` in the Lean
  file draws the consequence). It is removed only up to `eval` (the Lean
  file's § Axis 2, `no_computable_evalFixedPointFree`), and even there its absence does not by itself
  supply the witness: `fixedPoint_of_witnessRel` runs from a witness to fixed points, one way. The
  witness itself is built on the quotient of codes by equal `eval`, relative to the maps induced by
  computable `eval`-respecting maps (`hasWitnessRel_evalClass`, § Axis 2 on the quotient; Yanofsky 2003,
  Theorem 5, p. 18); relative to the class of all maps on that quotient there is none
  (`no_witnessRel_evalClass_top`), and with literal equality on codes there is none either (above). The
  general diagonal fixed point on this side, with no `eval`-respecting hypothesis, is **Rogers'
  fixed-point theorem**, cited rather than derived there (`Nat.Partrec.Code.fixed_point`, aliased as
  `computability_face_fixedPoint` in `ZeroParadox/Category/Lawvere.lean`; Mathlib reserves *Kleene's
  second recursion theorem* for `fixed_point₂`).

## The topology (why "underlying level" makes it obvious)

`HasWitnessRel β ·` is **antitone** in `M`: shrinking the admissible class can only help the witness. So
`{M | HasWitnessRel β M}` is downward-closed in `⊆` — a lower set on the lattice of admissible-map-classes,
i.e. a **closed set in the Alexandrov topology** on that lattice. The wall/floor/posited trichotomy is the
level structure of one monotone predicate over that space; the floor can "switch on" only once `M`
contains no fixed-point-free map (`no_witnessRel_of_admissible_fpf`, a necessary condition, one way).
That lattice-of-map-classes, with the witness as an Alexandrov-closed set, is the topology the
collection carries.
