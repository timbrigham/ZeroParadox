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
- `HeadNF u` is defined as "`u` has no head step". That this matches the syntactic shape `λx̄. y M̄` of a
  head normal form is standard and not proved here.

## Directions

- `no_hnf_of_selfOnly_head` runs one way. The converse fails at `W3 = (λx. x x x)(λx. x x x)`. Its only
  head step goes to the different term `W3 w3` (`head_W3_iff`), so it does not step to itself only
  (`W3_not_selfOnly_head`). Every head reduct of `W3` is `W3 w3 … w3` and steps again, so it reaches no
  head normal form either (`W3_no_hnf`).
- The role is chart-dependent on `Tm`. `λx. x Ω` is a head normal form, and under full beta it still steps
  to itself only (`xOmega_selfOnly_beta`), because its only redex sits inside the argument. Under head beta it
  has no step at all (`xOmega_no_head`). So full beta does not support the link to head normal forms and
  head beta does.

## The cited bridge, NOT checked here

The chain the file points at has four links. Only the first is machine-checked in this corpus:

1. stepping to itself only under head beta ⇒ no head-reduction path reaches a term with no head step
   (`no_hnf_of_selfOnly_head`);
2. ⇒ no beta reduction reaches a head normal form. This is the head normalization theorem: if a term
   beta-reduces to a head normal form, head reduction reaches one;
3. no head normal form ⇒ unsolvable (standard: a term is solvable iff it has a head normal form);
4. unsolvable ⇒ denotes the least element of Scott's D-infinity model.

Link 4 is attributed to C. P. Wadsworth, "The relation between computational and denotational properties
for Scott's D∞-models of the lambda-calculus", SIAM J. Comput. 5 (1976), 488–521, DOI 10.1137/0205036.
The paper was not retrieved. Its content, and so the attribution of link 4 to it, is unverified. The
bibliographic data was matched against the Crossref record only.

Links 2 to 4 are formalized outside this repository, on other term types, and none of them is imported or
checked here:

- `jiamo/lambda-computability` at commit 5474f4f3ff36b73d22cd96af8db49734374cc88d (read 2026-12-07) works
  on pure untyped lambda terms and builds Scott's D-infinity as an inverse limit over the tower
  `D₀ = Bool`, `Dₙ₊₁ = [Dₙ →𝒄 Dₙ]`.
  - Link 2: `Lambda.hasHnf_iff_hasHeadEval` in `Start/HeadReduction.lean`. A term has a head normal form
    (`HasHnf`, reached by any beta reduction) iff the head reduction strategy terminates on it.
  - The same file proves `Lambda.isHnf_iff_no_hstep`: head normal forms are exactly the terms with no head
    step, for its head reduction `hstep`.
  - Link 3, in the direction the chain uses: `Lambda.hasHnf_of_solvable` in `Start/HeadSolvable.lean`.
    Every solvable term has a head normal form, so a term with none is unsolvable.
  - Links 3 and 4: `ScottDinf.ddenot_eq_botDinf_of_not_hasHnf` in `Start/DinfAdequacy.lean`. A term with
    no head normal form denotes the least element of its D-infinity in every environment.
  - Link 4 for closed terms, both directions: `ScottDinf.ddenot_eq_botDinf_iff_not_solvable`, same file.
    A closed term is unsolvable iff it denotes the least element in every environment.
  - The Ω case, twice: `ScottDinf.ddenot_omega` in `Start/DinfApprox.lean`, and a declaration of the same
    name in `Start/ScottDinfOmega.lean` that computes the denotation of Ω directly, without links 2 to 4.
- `Atry/Gezi` at commit 536808380a834b83666ada49c31095a9d9d2b709 (MIT licence, read 2026-12-07) works on
  the extended calculus Λ_{+∥}, which adds choice and parallel constructors to pure lambda terms.
  - `DdLP96Model.interpretOmega` in `lean/LambdaJit/ContextualPreorderCompleteness.lean` is proved from the
    fields of a model structure. Its docstring reads "Ω reads as ⊥ in every environment: it is closed and
    not solvable (theorem 4.1)". The theorem 4.1 there is that of the record Gezi formalizes, not
    Wadsworth's.
  - The same commit has an instance of that structure: `LambdaJit.DInfinity.wadsworthModel` in
    `lean/LambdaJit/DInfinityModel.lean`, whose docstring describes it as Wadsworth's D∞ with the two-point
    D₀, every field proved.
  - At that instance `LambdaJit.ContextualPreorder.solvableIffInterpretNotBottom`
    (`lean/LambdaJit/ContextualPreorderUnconditional.lean`) states, for every term, Gezi's `Solvable` iff
    its reading in the environment sending every variable to the greatest element is not the least
    element.
  - `ContextualPreorderUnconditionalAxioms.lean` records `[propext, Classical.choice, Quot.sound]` for
    both. That is the source's own record and was not re-run here.

`Reading:` CARRIER: the operational face (Ω steps only to itself, under head beta) and the denotational
face (Ω denotes the least element of D-infinity, cited above) are two charts on one term. No equation
across the two charts is stated.

Through the cited links, the implication runs from the operational face to the denotational one only, and
only under head beta. `W3` reaches no head normal form (`W3_no_hnf`, proved here) without stepping to
itself only. By links 2 to 4 (cited, not checked) it would then denote the least element too.

Under full beta the operational face does not imply the denotational one. `λx. x Ω` steps to itself only
(`xOmega_selfOnly_beta`) and has no head step (`xOmega_no_head`). That it does not denote the least
element needs the converse direction, which is none of the four links above. It is cited, not checked:
`λx. x Ω` is closed and a head normal form, hence solvable (`Lambda.solvable_of_hasHnf`, called in that
iff's proof with the closedness hypothesis), so by the other direction of
`ScottDinf.ddenot_eq_botDinf_iff_not_solvable` it does not denote the least element in every environment.

## Prior art

Searched 2026-12-07, as follows.

- Our corpus: grep over `ZeroParadox/` for lambda calculus (both spellings, `lambda` and `λ-`), head
  normal form, unsolvable, Wadsworth and de Bruijn. Re-run 2026-12-07: four files hit outside this file's
  own entries, and none has lambda-term syntax:
  - a citation of Forster and Smolka in `ZeroParadox/Computability/KleeneChoiceFree.lean`;
  - a citation of a call-by-value λ-calculus extraction in
    `ZeroParadox/Computability/UniversalChoiceFree.lean`;
  - the fixed point property of the λ-calculus in `ZeroParadox/Order/OrbitDichotomy.lean` § fpp;
  - `ZeroParadox/Category/WellFoundedCoalgebra.lean`, where `λ-` matches AMM's λ-chains, λ an ordinal, not
    a lambda term.
- Pinned Mathlib: grep for the same terms. The hits are tactic and metaprogramming files, with no untyped
  lambda calculus.
- GitHub code search: `"head normal form" Omega` in Lean, and `unsolvable` with lambda or head normal
  form in Agda, Coq and Isabelle.

Closest prior formalizations, ranked:

1. For the bridge (links 2 to 4): `jiamo/lambda-computability`, above. It proves the head normalization
   theorem and the D-infinity adequacy theorem on pure lambda terms, unconditionally. Its `HasHnf` is
   reachability of a head normal form by any beta reduction, so its link 3 starts where this file's link 2
   ends.
2. For link 1: `DrPolonsky/LAM` at commit bd2803557e550172622ecc2ba4b76bcfdc29a18e, `Homega/Unsolvable.agda`
   (Agda, read 2026-12-07).
   - Head reduction `_⟶h_` is weak head reduction plus reduction under an abstraction (`abs⟶h`), as here.
   - `Omega⟶hOmega : Omega ⟶h Omega` is the self-step.
   - Unsolvability is a coinductive predicate `𝓤`: an infinite head reduction sequence. `Omega∈𝓤` puts Ω
     in it.
   - `SingleValued⟶h` proves head reduction is a function.

   This file differs by working from `SelfOnlyAt` rather than from single-valuedness of the step, and by
   concluding that no head reduct is head-irreducible rather than membership in a coinductive predicate.
3. `Atry/Gezi`, above: link 4 for its own `Solvable` on Λ_{+∥}, in a constructed D-infinity.
4. `google-deepmind/formal-papers` at d081ab71, `PaperLib/Computability/LambdaCalculus/Basic.lean`.
   - `Term.NoWhnf.of_self_step` proves that a term with a self-loop `WhnfStep t t` satisfies `Term.NoWhnf`,
     and `omega_noWhnf` applies it to Ω.
   - `Term.NoWhnf t` says `t` never weak-head reduces to an abstraction. The source states that this
     coincides with having no weak head normal form on closed terms (`Term.Closed.noWhnf_iff_no_isWhnf`).
   - Its proof uses determinism of the step where this file uses `SelfOnlyAt`. Its `WhnfStep` has no rule
     under λ, while this file reduces under λ.

`DrPolonsky/FPLA` at commit e506c69d4cd986d85cc7162f1abbac51356d27c8 carries `LAM/Homega/Unsolvable.agda`
(read 2026-12-07) with the same named items: `_⟶h_` with `abs⟶h`, `Omega⟶hOmega`, `𝓤`, `Omega∈𝓤` and
`SingleValued⟶h`, with `omega` and `Omega` stated for every variable context. No Coq or Isabelle hit came back for
these queries. That null is uninformative: it says nothing about formalizations these queries do not
match.

Standard names: β-reduction, head reduction, head normal form, head normalization, solvable and
unsolvable terms.

## Fences

- No denotational model is built. "Ω denotes the least element" is cited, not proved.
- `Motion.ofTotal id _ R` takes UP to be the identity, so landings carry no content here. Only OVER is in play.
- `#print axioms`:
  - `betaMotion`, `headMotion`, the role theorems and their controls, `no_hnf_of_selfOnly_head`,
    `Omega_no_hnf`, `W3_no_hnf` and its lemmas print `[propext]`;
  - the terms, the two reductions, `HeadNF`, the step characterizations and `w3chain` print no axioms.
