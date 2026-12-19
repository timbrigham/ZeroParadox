# ChoiceSymmetry — invariant classes and unsupported selectors

Ride-along companion to `ZeroParadox/Category/ChoiceSymmetry.lean`.
Curated results are indexed in `ZeroParadox/Category/ChoiceCannotBe.lean` § V.

## Formal Overview (AI-assisted)

- § I, one pair. For `σ : X → X`, `SwapRel σ` relates `x` to `σ x`. The quotient map sends `x` and
  `σ x` to the same class (`swapRel_mk_eq`, `[Quot.sound]`). If `σ` fixes no point and `X` has a
  point, no section `s` of the quotient map has `σ ∘ s = s` (`swapRel_no_invariant_section`, no
  axioms). Its proof does not use the section condition: a map into `X` that `σ` fixes would give a
  point `σ` fixes. Control: with `σ = id` such a section exists on every type
  (`swapRel_id_invariant_section`); the `example` after `swapRel_bool_section` is the control on
  `Empty`, where `id` fixes no point and the section still exists, so the point is needed. On
  `Bool` with `not`, a section exists and `not` moves its value (`swapRel_bool_section`).
- § II, the family of pairs `{(i, false), (i, true)}` in `ι × Bool`. `PairFlip ι` flips any set of
  pairs; it keeps every element in its pair (`pairFlip_fst`), and acts on a selector `g : T → Bool`
  over `T ⊆ ι` through the chosen elements `(i, g i)` (`pairFlip_graph`). Support is Mathlib's
  `MulAction.Supports`: `S` supports `g` if every flip fixing each element of `S` fixes `g`.
  - `supports_list_iff`: the elements of a list `S` support a selector over `T` iff `S` meets the
    pair over every `i ∈ T` (`[propext, Quot.sound]`); for a set, the two halves are
    `supports_of_meets_pairs` and `supports_meets_pair`, whose conclusion is the negated form
    `¬ ∀ b, (i, b) ∉ S`, because membership in an arbitrary set is not decided.
  - `supports_finite_subfamily`: a selector over the indices in a list `T` is supported by the list
    of the `(i, false)`, `i ∈ T`.
  - `not_supports_of_unbounded`: for `T ⊆ ℕ` with elements above every bound, no list supports a
    selector over `T`; `not_supports_nat` is `T = ℕ`. `not_supports_finset_nat` is the same over a
    `Finset`.
  - Control: under the trivial action the empty set supports every selector (the last `example`).

Axiom footprints: the `PurityCheck` section of the Lean file. Every declaration is at most
`[propext, Quot.sound]` except `not_supports_finset_nat`, `[propext, Classical.choice, Quot.sound]`,
which is STATEMENT-CARRIED (`ZeroParadox/Category/ChoiceCannotBe.md`): its statement control
`notSupportsFinsetNatStatement` carries the same triple, through `Finset.instSetLike` (printed
there), while the list form's control `notSupportsNatStatement` measures no axioms. This is why the
supports are lists: membership in a `Finset` resolves through `SetLike.instMembership` to
`Finset.instSetLike` under the pinned Mathlib, measured 2026-12-19.

## What this does NOT establish

No independence result. In Lean the selector `fun _ => false` exists for every family above, and
`Classical.choice` supplies one in general. What is measured is the symmetry of selectors, never
their existence. That the family of pairs has no choice function in a permutation model, and the
transfer of such results to ZF, are about models of set theory, and nothing here builds a model.
`Reading:` the symmetry form of "per instance free, uniform a taboo" (`ChoiceCannotBe.lean` § V): a
finite subfamily's selector is fixed once finitely many pairs are fixed, and no selector of the
whole family is. Both readings stand: the class of each pair and the family of pairs are fixed by
every flip, and every selector is moved by some flip.

`Reading:` contrast `poleSelect_rInv_invariant` (`ZeroParadox/Valuation/PoleChartSelection.lean`):
that selector is constant on the `rInv` orbit, `poleSelect (rInv s) = poleSelect s`, which makes it
a function of the class; `rInv` still moves the point it selects. The condition here, `σ ∘ s = s`,
asks that the selected point not move.

## Prior art

- The second Fraenkel model. E. J. Hall and S. Shelah, "Partial choice functions for families of
  finite sets", Fund. Math. 220 (2013) 207-216, arXiv:0808.0535, § 3, retrieved 2026-12-19: atoms
  partitioned into pairs `U_n`, `G` the permutations fixing each pair, finite supports; "If I is the
  ideal of finite subsets of ω, then N is the “second Fraenkel model.” Clearly P has no infinite
  partial choice function in the second Fraenkel model." `PairFlip ℕ` is that `G` with the pairs
  `{(n, false), (n, true)}`, and `not_supports_of_unbounded` is the support computation behind the
  quoted sentence, without the model. Their reference for permutation models is Jech, *The Axiom of
  Choice* (North-Holland, 1973), named and not read here.
- Lean, outside this project's dependency closure, PARTLY VERIFIED: source read, type not elaborated
  here.
  - changkun/axiom-of-choice at commit `e9fea24`, `lean/AC/Ch17/Socks.lean`: `sockGroup` (the
    permutations of `ℕ × Bool` preserving first coordinates), `socks_no_choice` (the family of pairs
    and each pair are in the second Fraenkel model and the family has no choice function there) and
    `exists_socks_choice` (a choice function exists in the whole universe). That is the model-level
    statement; its README says that in its library `AC` "an axiom report that contains
    `Classical.choice` says nothing about whether a theorem needs choice". This file proves only the
    support computation, and measures it free of `Classical.choice`.
  - gamayos/finite-ring-space at commit `683bffb`, `lean/FrcCore/Theme/Equivariant.lean`:
    `equivariant_section_iff`, an equivariant section exists on a transitive index set iff the
    stabiliser of the base point fixes a point of its fibre. `swapRel_no_invariant_section` is a
    case of the forward direction: the class is fixed by `σ`, and `σ` fixes no point of its fibre.
  - zariuq/MeTTapedia at commit `adf800a`,
    `lean/mettapedia/Mettapedia/Logic/HOL/SevenVirtues/Choice.lean`: a Fraenkel–Mostowski
    permutation model of higher-order logic over the atoms `ℕ` (`permutationModel`), in which the
    sentence `choice` fails (`permutationModel_not_choice`), hence `choice_not_provable` after
    Andrews 1972. A formal independence result of the kind this file does not attempt.
- Mathlib at the pin: `MulAction.Supports` (`Mathlib/GroupTheory/GroupAction/Support.lean`), adopted
  as the definition of support. On 2026-12-19 `exact?` at the pin closed none of: the statement of
  `swapRel_no_invariant_section`, "a set meeting every pair supports a selector", and "a `Finset` of
  `ℕ × Bool` has a bound on its first coordinates". The nulls are uninformative.
- Corpus: `poleSelect_rInv_invariant` (above). Fraenkel–Mostowski is otherwise cited only beside Cohen
  1963 (`ZeroParadox/Category/ChoiceCannotBe.md`).
- Searched and not located as of 2026-12-19, searched as follows: GitHub code search
  `"permutation model" extension:lean` (892, `incomplete_results` false; first page cryptographic
  and group-theoretic uses), `Fraenkel Mostowski extension:lean` (39, false; the three repositories
  above), `Fraenkel Mostowski extension:agda` (0, false), `Fraenkel Mostowski extension:md agda`
  (10, false; no formalization), `"permutation model" Lemma extension:v` (4, false; none FM),
  `"permutation model" extension:thy` (8, false; Bernays–Rieger permutation models in
  `isabelle-prover/mirror-afp-devel` `thys/ZF_finite`, a different method),
  `Fraenkel Mostowski extension:thy` (0, false), `"finitely supported" choice extension:lean` (1068,
  false; first page). theoremsearch, three phrasings, one with `formality: "formal"`; LeanExplore,
  two phrasings; Reservoir `choice` and `nominal`. Repository archives were not downloaded and
  grepped; `spitters/nominal-lean` was not read.
