# Omega in the Quine-atom role: directions, prior art and fences

Ride-along for `ZeroParadox/Computability/OmegaRole.lean`. The Lean file holds the declarations, the
Engineer's Take and the per-declaration glosses.

**Experimental probe** in the bottom-diagram mapping campaign, not a finalized layer.

## What the file states

- Untyped lambda terms with de Bruijn indices (`Tm`), full beta reduction (`Beta`, the compatible closure
  of the beta rule) and head beta reduction (`Head`), each as the OVER leg of a die motion with UP the
  identity (`betaMotion`, `headMotion`, through `Motion.ofTotal`, `ZeroParadox/Die.lean`).
- `Omega_selfOnly_beta`, `Omega_selfOnly_head`: `Ω = (λx. x x)(λx. x x)` steps to itself and to nothing
  else under both reductions (`Motion.SelfOnlyAt`, the Quine-atom role in `ZeroParadox/DieCannotBe.lean`).
- `no_hnf_of_selfOnly_head`: under head beta, a term stepping to itself only reaches no head normal form.
  The proof is `Motion.eq_of_reflTransGen_of_selfOnlyAt` plus the self-step.

## Directions

- `no_hnf_of_selfOnly_head` runs one way. The converse fails at `W3 = (λx. x x x)(λx. x x x)`: its only
  head step goes to the different term `W3 w3` (`head_W3_iff`), so it does not step to itself only
  (`W3_not_selfOnly_head`), and it reaches no head normal form either (standard; not proved here).
- The role is chart-dependent on `Tm`. `λx. x Ω` is a head normal form, and under full beta it still steps
  to itself only (`xOmega_selfOnly_beta`), because its only redex sits inside the argument. Under head beta it
  has no step at all (`xOmega_no_head`). So full beta does not support the link to head normal forms and
  head beta does.

## The cited bridge, NOT checked here

The chain the file points at has three links, and only the first is machine-checked in this corpus:

1. stepping to itself only under head beta ⇒ head reduction never reaches a head normal form
   (`no_hnf_of_selfOnly_head`);
2. no head normal form ⇒ unsolvable (standard: a term is solvable iff it has a head normal form);
3. unsolvable ⇒ denotes the least element of Scott's D-infinity model: C. P. Wadsworth, "The relation
   between computational and denotational properties for Scott's D∞-models of the lambda-calculus",
   SIAM J. Comput. 5 (1976), 488–521, DOI 10.1137/0205036.

A Lean statement of the Ω case of link 3 exists outside this repository:
`DdLP96Model.interpretOmega` in `lean/LambdaJit/ContextualPreorderCompleteness.lean` of `Atry/Gezi` at
commit 5368083 (MIT licence), whose docstring reads "Ω reads as ⊥ in every environment: it is closed and
not solvable (theorem 4.1)". It is proved from the fields of a model structure, not from a construction
of D-infinity. Neither link 2 nor link 3 is built, imported or checked here.

`Reading:` the operational face (Ω steps only to itself) and the denotational face (Ω denotes the least
element) are two charts on one term. The implication runs from the first to the second only, and `W3`
denotes the least element too without stepping to itself only. No equation across the two charts is
stated.

## Prior art

Searched 2026-12-07, as follows. Our corpus: grep over `ZeroParadox/` for lambda calculus, head normal
form, unsolvable, Wadsworth, de Bruijn; one hit, a citation of Forster and Smolka in
`ZeroParadox/Computability/KleeneChoiceFree.lean`, with no lambda-term syntax. Pinned Mathlib: grep for
the same terms; the hits are tactic and metaprogramming files, with no untyped lambda calculus. GitHub code
search: `"head normal form" Omega` in Lean, and `unsolvable` with lambda or head normal form in Agda, Coq
and Isabelle.

- `google-deepmind/formal-papers` at d081ab71, `PaperLib/Computability/LambdaCalculus/Basic.lean`:
  `Term.NoWhnf.of_self_step` proves that a term with a self-loop `WhnfStep t t` under deterministic weak
  head reduction has no weak head normal form, and `omega_noWhnf` applies it to Ω. That is the closest
  prior formalization. It differs here in two ways: it uses determinism of the step where this file uses
  `SelfOnlyAt`, and it concerns weak head normal forms (no reduction under λ) where this file reduces
  under λ.
- `DrPolonsky/LAM` and `DrPolonsky/FPLA` (Agda) carry modules named `Homega/Unsolvable.agda`. They were
  located by name only and not read.
- No Coq or Isabelle hit for these queries. That null is uninformative: it says nothing about
  formalizations these queries do not match.

Standard names: β-reduction, head reduction, head normal form, solvable and unsolvable terms.

## Fences

- No denotational model is built. "Ω denotes the least element" is cited, not proved.
- `Motion.ofTotal id _ R` takes UP to be the identity, so landings carry no content here. Only OVER is in play.
- `#print axioms`: the role theorems and `no_hnf_of_selfOnly_head` print `[propext]`, and the step
  characterizations print no axioms.
