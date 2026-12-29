# TwoZeros: a ring with a new zero, as a die motion and as two copies of the pole

Ride-along companion to `ZeroParadox/Algebra/TwoZeros.lean`. The number system is a known construction (Sources); this page
places the die's roles on it and compares its ends with the two-point type `Pole`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § I (the new zero) and § XIV (the wheel), and in
`ZeroParadox/BottomCannotBe.lean` § INVERSION.

## What is proved

`R` is a ring; where less is enough, a declaration asks for less. `WithZero R` is `R` with one more element, `0`, which is its
zero; the zero of `R` stays, as an ordinary element, `oldZero`. It is a semiring and not a ring: by
`add_eq_zero_iff` no element but `0` has a negative.

- § I. A sum is the new zero iff both terms are (`add_eq_zero_iff`). Add `a` to the new zero and then `-a`: the result is the
  old zero (`zero_add_add_neg`). `merge` is the semiring homomorphism to `R` that sends both zeros to `0` of `R` and fixes the
  rest; exactly those two go there (`merge_eq_zero_iff`).
  *Entered again by adding.* A monoid is zerosumfree, also called conical, if no `a` other than `0` has `a + b = 0` for some `b`
  (the denial of `Reentered`). An additive monoid is zerosumfree iff it is `WithZero` of its nonzero elements
  (`not_reentered_iff_adjoined`; associativity is not used). From one group `G`, commutative or not: for a normal subgroup `H`, the zero of `G ⧸ H` is entered again
  iff `H` is not all of `G`, and the new zero of `WithZero G` never is (`same_start`). A quotient does not settle it (Controls). In a
  group, a completion included, `a + -a = 0`, so zero is entered again as soon as there is an `a ≠ 0`. A zero added as in `WithZero` never is.
- § II. One step adds any element of `R` (`addAny`). The new zero can be left (`leavesAt_zero`) and is never entered
  (`not_step_zero`); every point steps to every element of `R` (`step_coe`). `NonDegenerateAt`, some point is reached that does
  not reach back, holds at the new zero and nowhere else (`nonDegenerateAt_iff`).
  With the arrow reversed the new zero has no step (`reverse_noStepAt_zero`). Multiplying by an element of `R` fixes both
  zeros (`selfOnlyAt_mul`).
- § III. A map that moves one point of a Hausdorff space and fixes the rest is continuous there iff the point is isolated
  (`continuousAt_iff_nhdsNE_eq_bot`; on a T1 space this can fail, an `example`). So, in a Hausdorff topology in which
  adding the old zero is continuous at the new zero, the new zero is isolated
  (`nhdsNE_zero_eq_bot`), so no family of elements of `R` tends to it, along any filter but `⊥` (`not_tendsto_zero`). For `R` with a
  Hausdorff topology such a topology exists in which, moreover, `R` is openly embedded and a sequence tending to
  `0` in `R` tends to the old zero
  (`exists_topology_tendsto_oldZero`).
- § IV. `R` a commutative semiring, `S` a submonoid of it. In the wheel of fractions over `WithZero R` at the image of `S`, the
  two zeros and their reciprocals are `ends S (p, b)`, with `p` in `Pole` and `b` a mark; they are four distinct elements iff
  `0` of `R` is not in `S` (`ends_injective`). The reciprocal acts as `Pole.swap` on `p` and fixes `b` (`winv_ends`). `mergeW`,
  which keeps sums, products, reciprocals, `0` and `1` (`wheelMap_ops`), sends the four to the two poles `0` and `/0` of the wheel
  of fractions of `R` by dropping `b` (`mergeW_ends`). Over each pole lie its two copies and nothing else, iff `0` of `R` is not in `S`
  (`mergeW_eq_pole_iff`). Over `0·/0`, for every `S`, lie exactly four elements, `[x, y]` with `x` and `y` each one of the
  two zeros (the `example` after it). The nonzero elements of a domain are an `S` without `0` (`nz`, an `example`).
- § V. Adding `a` of `R` on that wheel (`addAtZero`), and the same step read from infinity: reciprocal, add, reciprocal
  (`addAtInf`).
  - *Fixed at every step.* Adding fixes both infinities (`addAtZero_infty`). The reciprocal carries the fixed points of one step
    to those of the other (`isFixedPt_addAtInf_iff`), so read from infinity the step fixes both zeros (`addAtInf_zero`).
  - *Fixed by the round trip.* Adding `a` and then `-a` is adding the old zero, whatever `a` is (`addAtZero_neg_add`,
    `addAtInf_neg_add`). It fixes everything it reaches (`addAtZero_zero_idem`). It sends both zeros to the old zero, and
    read from infinity both infinities to the old infinity (`addAtZero_zero_ends`). A single step fixes the old zero
    iff `s * a = 0` for some `s` in `S` (`addAtZero_oldZero_iff`).
  - *The old zero, added once from each side*, sends each of the four to the old one of its pole (`addAtInf_addAtZero_ends`). One side alone does not do this: it
    fixes both ends of the other pole.
  - *Never entered.* No step ends at the new zero (`addAtZero_ne`), and read from infinity none ends at the new infinity
    (`addAtInf_ne`). This does not follow from the fixed points; it comes from `add_eq_zero_iff`.

`Reading:` start a run of § II at the new zero. Before its first step it is at the new zero; after that it is in `R` for good
(`ne_zero_of_reach`), and the zero it can come back to is the old one. For such a run `b` records whether a step has been taken,
one bit, and not how many. `b` is defined on the four ends only. The infinities have the same reading, for runs of steps read
from infinity (§ V). For `0` of `R` not in `S` the four are distinct, and `p` and `b` are two separate marks: the reciprocal changes
`p` and keeps `b`, and the round trips keep `p`.

`Reading:` the four elements of § IV are not the four corners of `ZeroParadox/Valuation/PoleCorners.lean`. Those are the four
maps from `Pole` to itself; these are four points. There is a dictionary between the two (an `example` of § V): an old end goes to a
constant map, a new end to one that can be undone. It is no evidence of a further link: any four points with a map that is its own inverse and fixes none, and
a second map, commuting with it, that is its own square and has two values, match the same way (an `example` beside it).

## Controls

- A zero made by a quotient and never entered again: `ℕ × ℕ → ℕ`, the second coordinate forgotten (an `example` after `same_start`).
- A zero added by a completion and entered again: the positive natural numbers inside the group `ℤ` that they generate (the next `example`).
- The ring alone: with the same steps on `R`, `NonDegenerateAt` holds nowhere (the `example` after `nonDegenerateAt_iff`).
- The new zero is reached by multiplying by it: `x * 0 = 0` in `WithZero R`. The multipliers in § II are elements of `R`.
- The wheel of fractions of `R` itself: there zero is entered, `[-1, 1] + [1, 1] = [0, 1]` (an `example` in § V).
- Adding the new zero, which is not an element of `R`, moves nothing (an `example` in § V).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Sources

- The construction. P. F. Faul, A. Goswami, G. Joubert and G. Manuell, arXiv:2411.12318: Definition 3.6, p. 5, adjoins a zero to an
  inverse semiring, every ring being one, and writes the former zero with a hat; § 3.1, p. 6, gets the construction from an
  adjunction. `merge` is theirs too: Proposition 4.13, p. 8, identifies the two zeros; Lemma 3.1 of hexagon:2611.00993v1, p. 5,
  writes the map. Adjoining a zero to a semiring that already has one is older: Bertman and Selden, below.
- `add_eq_zero_iff`. The standard word is zerosumfree. Proposition 6.1 of hexagon:2611.00993v1 states it for this construction, `R` commutative;
  that paper is AI-produced and says that no human has checked its proofs.
- `not_reentered_iff_adjoined` is known. V. Kumar, K. A. Ross and A. I. Singh, "Hypergroup deformations of semigroups", arXiv:1707.09004v5, p. 3,
  Definition 2.1(i) and Proposition 2.2(iii)(a): for a semigroup with identity, commutative or not, and at least one other element, those other elements are
  a semigroup iff a product is the identity only when both factors are. The Lean adds the equivalence with `WithZero` as a map, and the case of
  one element, and does not use associativity. For commutative monoids in the homotopy-theoretic sense (`𝔼_∞`-monoids): M. Ramzi and M. Yakerson, arXiv:2505.06979, p. 10, Lemma 2.10. That
  adding a zero is left adjoint to forgetting the zero is there, and for ordinary monoids is Mathlib's `AddMonCat.adjoinZeroAdj`.
- `continuousAt_iff_nhdsNE_eq_bot`. Each half is an application of Mathlib: `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE`
  and `continuousAt_of_not_accPt_top`.
- `nhdsNE_zero_eq_bot`. M. Bertman and J. Selden, "Double ideals in compact semirings", J. Austral. Math. Soc. 15 (1973), 123–128,
  doi:10.1017/S1446788700012842, pp. 124–125: for a topological semiring that already has a zero, the adjoined zero has to be isolated;
  stated there in one sentence, without a proof, for both operations continuous.
- `exists_topology_tendsto_oldZero`. K. R. Pearson, "Embedding semirings in semirings with multiplicative unit", J. Austral. Math.
  Soc. 8 (1968), 183–191, doi:10.1017/S1446788700005218, p. 183: a zero adjoined to a topological semiring as an isolated point
  gives a topological semiring.
- The wheel of fractions of a commutative semiring, and the map a homomorphism induces: J. Carlström, "Wheels — On Division by Zero",
  2001:11, printed p. 22. He states the condition `0 ∉ S` on printed p. 5: `[0,0] ≠ [0,1]` unless `0 ∈ S`, and then the wheel is
  trivial. With his Proposition 4.4, printed p. 25, this gives the condition for the two poles `0` and `/0`, that of `pole_injective`; the two steps, and the
  passage from rings to semirings, are in `ZeroParadox/Algebra/WheelFrac.md`, Prior art.
- § IV on the projective line, over the same construction for a field: KokunoYumeto/results-library at commit
  `b07bbb5034259f76d49d708c0976b62d9b12fe25`, chapter 684. Proposition 684.294 has the four points and the map that sends both zeros to `0`
  and both infinities to `∞`; Proposition 684.408 exchanges each zero with its infinity; Corollary 684.414 separates the two
  infinities; Corollary 684.137 is `merge_eq_zero_iff` for commutative `R`. AI-produced, and it says that no human has checked
  the results. § IV here takes a commutative semiring and a submonoid, works in the wheel, where the map keeps sums, products and
  reciprocals, and computes the fibres over the poles and over `0·/0` there.
- § V. That adding fixes the infinities is one line from Carlström's axiom (4), 2001:11, printed p. 5. That `x + (-1)x` is an additive
  idempotent is in the proof of Proposition 4.3 of arXiv:2411.12318, p. 7. The carrying of fixed points is Mathlib's `Function.IsFixedPt.map`. Over a field with a
  new zero, on the projective line, Corollary 684.323 of the chapter above has that a nonzero translation is not a linear automorphism. With one zero
  and one infinity, over `ℚ_[2]`, the step `addAtInf a` is `rLens (-a)` of `ZeroParadox/Valuation/RiemannSphere.lean`, the lower unipotent; that
  name fits here only by analogy, since `addAtInf a` is not onto (`addAtInf_ne`).
- The dictionary with the maps of `Pole`. On two states every map is a permutation or a reset: K.-H. Zimmermann, arXiv:2010.16235, p. 22.
- Two zeros with a reciprocal each, in a different arithmetic: L. S. Aouadene, "Mathematics from Observation: RA, KA, Two Zeros
  and the Emergence of Objects", version 1.0, 2026, doi:10.5281/zenodo.25536876, Theorem 3.6, p. 7. There the
  zeros are `+0` and `−0`, their reciprocals are two elements, and a
  second symmetry, the minus sign, exchanges the pairs.

## Search

Not located as of 2026-12-27: the wheel form of § IV, that is, these four ends in the wheel of fractions over `WithZero R` and the map from them to
the poles of `R`'s wheel. The projective-line form is known (Sources). Searched
as follows: this corpus; the pinned Mathlib; local papers; theoremsearch, informal and formal phrasings; GitHub code search for Lean,
Rocq, Agda and Isabelle; pinned public repositories; the Metamath databases set.mm and iset.mm; Reservoir; the open web; the works
citing Carlström's 2004 journal version, as OpenAlex lists them, by title. A null result says nothing about what exists.

Not located as of 2026-12-29, over the same places: the statements of § V on the wheel, and their halves at the infinities. The facts they rest on
are known (Sources).

Not located as of 2026-12-29: `not_reentered_iff_adjoined` in Lean. Searched as follows: this corpus; the pinned Mathlib, with `exact?`; local
papers; theoremsearch, informal and formal phrasings; GitHub code search; pinned public repositories; the Metamath database set.mm; Reservoir; the open web; citation
lists in OpenAlex and Semantic Scholar.
