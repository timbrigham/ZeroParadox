# ν-existence beside Rice undecidability: two conjuncts, two uses of the recursion theorem

Argument, placement and attribution for `ZeroParadox/Computability/Rice.lean`. The Lean file holds the
declarations, the Engineer's Take and the per-declaration glosses.

## What is cited, not re-proved

Rice (1953), Corollary B to his Theorem 6 (p. 364): no nontrivial class of recursively enumerable sets
is completely recursive by his strong definition of complete recursiveness. In his own gloss (p. 365),
no property possessed by some but not all r.e. sets can be decided from a partial recursive function
enumerating the set. Mathlib's statements are different ones, about programs
(`Mathlib/Computability/Halting.lean`): `ComputablePred.rice₂` says a set of codes closed under equal
`eval` is decidable only if it is empty or everything, and `ComputablePred.rice` says that if it is
decidable whether a code's function lies in a set of partial functions, that set contains every
partial recursive function once it contains one. `rice` is proved through `fixed_point₂`, Kleene's
second recursion theorem, and `rice₂` from `rice`. The Lean file does not re-prove either; it **cites**
`rice₂` (and, for the halting problem, `ComputablePred.halting_problem`) and connects Rice to the framework's computability face.

## The connection — the genuine content

The framework's computability face is the one place the diagonal fixed point is *genuinely produced*,
not walled: `computability_face_fixedPoint` (`ZeroParadox/Category/Lawvere.lean`) is **Rogers'
fixed-point theorem** (Mathlib `Nat.Partrec.Code.fixed_point`; Mathlib reserves *Kleene's second
recursion theorem* for `fixed_point₂`, which it derives from it), read as the Kleene quine
(ν-existence); a program that prints its own code takes one further s-m-n step, not in that declaration.
The fixed point is machine-checked; that it is an instance of Lawvere's theorem is cited (Yanofsky
2003, Theorem 5; Bauer 2017, a version of Lawvere's theorem for multi-valued maps, in synthetic
computability).

Mathlib's proof of Rice uses the recursion theorem again, on the **decidability** axis: the quine
*exists*, and *which* programs have any non-trivial semantic property is *undecidable*.
`quine_exists_yet_rice` states the two as a conjunction whose second conjunct does not mention `f`: it is
`rice_face C …` exactly. So nothing is stated about membership at `f`'s fixed point. The standard
recursion-theorem proof of Rice's theorem (Yanofsky 2003, p. 19 of arXiv:math/0305282v1; Mathlib's
`ComputablePred.rice`, via `fixed_point₂`) turns on membership at the fixed point of a different map, one
built from the assumed decider for `C`. MeTTapedia gives Rice both abstractly (`not_representable_decider`,
`Logic/Diagonal/Lawvere.lean`, `[propext]`) and on Mathlib's codes from the diagonal
(`not_computablePred_of_extensional`, `Logic/Diagonal/Kleene.lean`, carrying `Classical.choice`, inherited from
Mathlib's computability library as that file's module docstring says), zariuq/MeTTapedia@7d2656ba. Rice's 1953 proof takes another route (H. G. Rice, Trans. Amer.
Math. Soc. 74(2) (1953) 358–366). His undecidability result is the Corollary B that follows his Theorem 6
(p. 364), and it rests on his Theorems 4 and 6 through the Corollary A beside it. Theorem 4 (pp. 361–362)
shows, by a direct construction, that no class containing only infinite sets is completely recursively
enumerable. Theorem 6 (pp. 363–364) shows that a class containing a finite set but omitting a superset of
it is not completely recursively enumerable, by a reduction from Theorem 5 (p. 362): the unit class of the
empty set is not completely recursively enumerable. Theorem 8 (p. 365) gives the same result under his
weak definition of complete recursiveness. Gloss:
`ZeroParadox/Computability/ComputationCannotBe.lean` § V.

So on the wall map: the total faces (lattice, 2-adic) *posit* the fixed point and it is *refuted* as a
Lawvere instance in Set (Cantor); the computability face *has* the fixed point (recursion theorem), and
beside it sits undecidability (Rice). Reading: the "exists-but-undecidable" pivot face. No theorem here
makes either half depend on the other.

## Honest delta

Rice's theorem is Rice's (1953), stated for classes of r.e. sets; the Lean form cited is Mathlib's form over
program codes, `ComputablePred.rice₂` (sets of codes closed under equal `eval`). Its diagonal-family framing is Yanofsky (2003), p. 19 of
arXiv:math/0305282v1, an application of his Theorem 5 (the recursion theorem); Lawvere (1969) does not
treat it. New here: the framework restatement, a concrete face (the halting problem), and the
`quine_exists_yet_rice` pairing, which states the ν-existence and the undecidability as two
conjuncts.
