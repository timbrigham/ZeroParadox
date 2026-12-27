# TwoZeros: a ring with a new zero, as a die motion and as two copies of the pole

Ride-along companion to `ZeroParadox/Algebra/TwoZeros.lean`. The number system is a known construction (Sources); this page
places the die's roles on it and compares its ends with the two-point type `Pole`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § I and its wheel block, and in `ZeroParadox/BottomCannotBe.lean`
§ INVERSION.

## What is proved

`R` is a ring. `WithZero R` is `R` with one more element, a new zero `0`; the zero of `R` stays, as a second element, `oldZero`.

- § I. A sum is the new zero iff both terms are (`add_eq_zero_iff`). Add `a` to the new zero and then `-a`: the result is the
  old zero (`zero_add_add_neg`). `merge` is the ring homomorphism to `R` that sends both zeros to `0` of `R`; exactly those two
  go there (`merge_eq_zero_iff`).
- § II. One step adds any element of `R` (`addAny`). No point steps to the new zero (`not_step_zero`), every point steps to
  every element of `R` (`step_coe`), and `NonDegenerateAt` holds at the new zero and nowhere else (`nonDegenerateAt_iff`).
  With the arrow reversed the new zero has no step (`reverse_noStepAt_zero`). Multiplying by an element of `R` fixes both
  zeros (`selfOnlyAt_mul`).
- § III. In a Hausdorff topology in which adding the old zero is continuous at the new zero, the new zero is isolated
  (`nhdsNE_zero_eq_bot`), so no sequence of elements of `R` tends to it (`not_tendsto_zero`). Such topologies exist, and in one
  of them a sequence of `R` tending to `0` of `R` tends to the old zero (`exists_topology_tendsto_oldZero`).
- § IV. `R` a commutative domain. In the wheel of fractions over `WithZero R` the two zeros and their reciprocals are four
  distinct elements, `ends (p, b)` with `p` in `Pole` and `b` a mark (`ends_injective`). The reciprocal acts as `Pole.swap` on
  `p` and fixes `b` (`winv_ends`). `mergeW`, which keeps sums, products and reciprocals (`wheelMap_ops`), sends the four to the
  two poles `0` and `/0` of the wheel of fractions of `R` by dropping `b` (`mergeW_ends`), and over each pole lie exactly its two
  copies (`mergeW_eq_pole_iff`).

`Reading:` the new zero is the zero never left, the old zero is the zero come back to, and `b` records which. The mark is one
bit: that a step was taken, not how many.

`Reading:` the four elements of § IV are not the four corners of `ZeroParadox/Valuation/PoleCorners.lean`. Those are the four
maps from `Pole` to itself; these are four points.

## Controls

- The ring alone: with the same steps on `R`, `NonDegenerateAt` holds nowhere (the `example` after `nonDegenerateAt_iff`).
- The new zero is reached by multiplying: `x * 0 = 0` in `WithZero R`. § II is about adding elements of `R` only.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Sources

- The construction. P. F. Faul, A. Goswami, G. Joubert and G. Manuell, arXiv:2411.12318: Definition 3.6, p. 5, adjoins a zero to a
  semiring and writes the former zero with a hat; § 3.1, p. 6, gets the construction from an adjunction.
- `add_eq_zero_iff`. The standard word is zerosumfree. Proposition 6.1 of hexagon:2611.00993v1 states it for this construction;
  that paper is AI-produced and says that no human has checked its proofs.
- `nhdsNE_zero_eq_bot`. M. O. Bertman and J. Selden, "Double ideals in compact semirings", J. Austral. Math. Soc. 15 (1973), 123–128,
  doi:10.1017/S1446788700012842, pp. 124–125: for a topological semiring that already has a zero, the adjoined zero has to be isolated;
  stated there in one sentence, without a proof.
- The wheel of fractions of a commutative semiring, and the map a homomorphism induces: J. Carlström, "Wheels — On Division by Zero",
  2001:11, printed p. 22.
- Two zero–infinity pairs exchanged on the projective line over the same semiring: KokunoYumeto/results-library at commit
  `b07bbb5034259f76d49d708c0976b62d9b12fe25`, Proposition 684.408; AI-produced, and it says that no human has checked the results.

## Search

Not located as of 2026-12-27: the four ends in the wheel of fractions, and the map from them to the poles of `R`'s wheel. Searched
as follows: this corpus; the pinned Mathlib; local papers; theoremsearch, informal and formal phrasings; GitHub code search for Lean,
Rocq, Agda and Isabelle; pinned public repositories; the Metamath databases set.mm and iset.mm; Reservoir; the open web; the works
citing Carlström's 2004 journal version, by title. A null result says nothing about what exists.
