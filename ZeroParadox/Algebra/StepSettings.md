# StepSettings: multiply, turn, add

Ride-along companion to `ZeroParadox/Algebra/StepSettings.lean`. Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XIV.

## What is proved

`K` is a ring, and `WithZero K` is `K` with a new additive identity, the *new zero*; the zero of `K` is the *old zero* (as in
`ZeroParadox/Algebra/TwoZeros.lean`). A step is `x ↦ c * x + z`, with `c` in `K` and `z` in `WithZero K`; `z` the new zero means that nothing is added.

- § II. For left-regular `c`, the step is injective iff it fixes the new zero, iff the new zero is in its range, iff nothing is added (`step_tfae`). If
  anything is added, the old zero included, both zeros go to the same point (`step_merges`). For `c` a unit, the step is a bijection iff nothing is added
  (`step_bijective_iff`).
- § III. Over `ℂ`, a step with `c ≠ 0` has three settings: the size of `c`, its angle, and whether something was added. For nonzero multipliers, under composition sizes
  multiply, angles add, and the third is an "or" (`settings_comp`; the "or", for any ring and any `c`, is `added_eq_zero_iff`). The three are independent: every positive size,
  every angle and either answer occur together (`settings_independent`).
- § IV. On a normed field, distances are multiplied by the size of `c`, whatever is added (`dist_step`).

`Reading:` for `c ≠ 0`, size and angle can be undone by a later step; "something was added" cannot. What it records is one bit: whether anything was added, not how much.

`Reading:` INVERSION, seen from infinity: conjugating multiplication by `c` by the reciprocal inverts the size and negates the angle (`bend_inv_angle`,
`ZeroParadox/Multihomed/BendDie.lean`), and adding from infinity's side and then undoing it sends the new
infinity to the old one (`addAtInf_neg_add` and `addAtZero_zero_ends`, § V of `TwoZeros.lean`).

## Size and angle

When nothing is added, `BendDie.lean` has how the first two settings interact on `OnePoint ℂ`: for sizes other than one, a homeomorphism conjugates any two multiplications by
nonzero numbers, whatever their angles (`bend_conj_of_norm_ne_one`); a Möbius map need not (`spiral_not_mobius_map_conj_scale`). At size one the angle can matter
(`bend_halfturn_ne_quarterturn`).

## Controls

- For nontrivial `K`, times the old zero adds nothing and is not injective, so the hypothesis on `c` is used (an `example`).
- On `K` itself, with no new zero, every step with `c` a unit is a bijection (an `example`): the third setting needs the new zero.
- The settings are not the whole step: adding the old zero and adding `1` agree on all three (an `example`).
- With something added, the size does not decide where a point goes: over `ℝ`, `x ↦ x + 1` has size one and the orbit of `0` tends to infinity, and `x ↦ 2 x + 1` fixes `-1` (an `example` each).

## Sources

- The structure. For `c` a unit these maps form the semidirect product of the units of `K` with the additive monoid `WithZero K`. For `K` a field it is a Clifford monoid,
  that is, a strong semilattice of groups, over two idempotents: the units of `K` (nothing added) and the affine group of `K` (something added). A semidirect product with a group is an
  inverse Clifford semigroup iff the other factor is one and the group fixes its idempotents: T. Banakh and O. Hryniv, arXiv:1012.2550v1, p. 8, Proposition 3(3). The structure theorem:
  P. A. Azeef Muhammed and C. S. Preenu, arXiv:2208.00143v1, p. 2, Theorem 1.1. In Lean here: the composition rule
  (`step_comp`), and that the map determines `c` and `z` (`step_ext`). The rest of the identification is a hand argument.
- The two halves of the third setting. An inverse semiring is E-unitary iff it embeds in a ring times an idempotent semiring: P. F. Faul, A. Goswami, G. Joubert and G. Manuell,
  arXiv:2411.12318, p. 15, Theorem 7.2. For `WithZero K` the second factor has two elements and records "added or not".
- Invertibility. Over a field with a new zero, an invertible matrix has one entry from the units in each row and column, and the new zero elsewhere; a nonzero translation is not a
  linear automorphism of the projective line. KokunoYumeto/results-library at commit `b07bbb5034259f76d49d708c0976b62d9b12fe25`, chapter 684, 684.316 and 684.323. AI-produced, and it says that
  no human has checked the results.
- Without the new zero: the size as a homomorphism is Mathlib's `Dilation.ratioHom`; the multiplier as a homomorphism, `AffineMap.linearHom`; angles add, `Complex.arg_mul_coe_angle`. The composition of
  scalings, rotations and translations of the plane: R. Duits, F. M. Sherry, L. Vis and L. A. Zavala Mondragón, arXiv:2612.05485v3, p. 2.
- The affine maps `x ↦ c x + z` by the size of `c`, translations as a separate case, over finite extensions of the p-adic numbers: S. Fan and L. Liao, arXiv:1401.1062v2, pp. 15-16.
- A neighbouring notion: automata in which each letter acts as a bijection or as a constant. B. Liu, J. T. Ash, S. Goel, A. Krishnamurthy and C. Zhang, arXiv:2210.10749v2, p. 48,
  Definition 5. Here, for nontrivial `K` and `c` a unit, a step that adds something is neither: it merges the two zeros and no other pair (an `example` of § II).

## Search

Not located as of 2026-12-29: `step_tfae` as one equivalence; the settings as one homomorphism on these maps; one statement joining the size of a multiplier with a departure that cannot be
undone. Each is a short check. Searched as follows: this corpus; the pinned Mathlib; LeanExplore; pinned public repositories; local papers; GitHub code search for Lean, Agda, Rocq
and Isabelle; the Metamath databases set.mm and iset.mm; theoremsearch, informal and formal phrasings; Reservoir; the open web; OpenAlex citation lists. A null result says nothing about what exists.
