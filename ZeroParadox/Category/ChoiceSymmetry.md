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

Axiom footprints: the `PurityCheck` section of the Lean file. Every declaration of the file is at
most `[propext, Quot.sound]` except two, each `[propext, Classical.choice, Quot.sound]`:
`not_supports_finset_nat`, which is STATEMENT-CARRIED (`ZeroParadox/Category/ChoiceCannotBe.md`), and
its statement control `notSupportsFinsetNatStatement`. The list form's control
`notSupportsNatStatement` measures no axioms. Elaborated with `pp.explicit` under the pinned Mathlib
(2026-12-19), the `Finset` statement turns `S` into a set by `SetLike.coe` at the instance
`Finset.instSetLike`, which carries the same triple (printed there); membership `a ∈ S` for
`S : Finset` elaborates through `SetLike.instMembership` at the same instance. This is why the
supports are lists.

## What this does NOT establish

No independence result. In Lean the selector `fun _ => false` exists for every family above, and
`Classical.choice` supplies one in general. What is measured is the symmetry of selectors, never
their existence. That the family of pairs has no choice function in a permutation model, and the
transfer of such results to ZF, are about models of set theory, and nothing here builds a model.
`Reading:` the symmetry form of "per instance free, uniform a taboo" (`ChoiceCannotBe.lean` § V): a
finite subfamily's selector is fixed once finitely many pairs are fixed, and no selector of the
whole family is.

`Statement:` a flip keeps every element in its pair (`pairFlip_fst`). Over an index set `T` with a
point `i`, no selector is fixed by every flip, and the flip of the pair over `i` moves every selector
(the two `example`s after `supports_meets_pair`; the first is `supports_meets_pair` at the empty
support). At the boundary, `T` empty, every selector is fixed by every flip (the `example` after
those).

`Statement:` CARRIER, the truth value turns on the index set: over the empty family every selector is
fixed by every flip; over a nonempty one no selector is (the same three `example`s).

`Reading:` contrast `poleSelect_rInv_invariant` (`ZeroParadox/Valuation/PoleChartSelection.lean`):
that selector is constant on the `rInv` orbit, `poleSelect (rInv s) = poleSelect s`, which makes it
a function of the class; `rInv` still moves the point it selects. The condition here, `σ ∘ s = s`,
asks that the selected point not move.

## Prior art

- The second Fraenkel model, the canonical source. T. J. Jech, *The Axiom of Choice* (North-Holland,
  1973), § 4.4 "The second Fraenkel model", pp. 48-49, read 2026-12-19: atoms `A = ⋃ P_n`,
  `P_n = {a_n, b_n}`; `𝒢` the permutations of `A` preserving each pair; `I` the ideal of finite
  subsets of `A`; Theorem 4.3, "The Axiom of Choice for countable families of pairs is unprovable in
  set theory with atoms." The proof of (c) is this file's computation: a choice function `f` with
  support `{a_0, b_0, …, a_k, b_k}` is fixed by a `π` fixing that support with `π a_{k+1} = b_{k+1}`,
  while `π(f(k+1)) ≠ f(k+1)`. The same here: each pair flipped or not, finite supports, and the
  witness, the flip of a pair the support misses (`supports_meets_pair` builds it as `PairFlip.at i`).
  Different here: Jech's supports and choice functions are sets in a permutation model of ZFA, and
  the contradiction is that `f` is not in the model; here supports are lists or sets of `ℕ × Bool`,
  selectors are Lean functions, support is Mathlib's `MulAction.Supports`, and no model is built.
  Jech takes the support in the form `{a_0, b_0, …, a_k, b_k}`; here an arbitrary list is bounded
  first (`exists_fst_bound_list`).
- E. J. Hall and S. Shelah, "Partial choice functions for families of finite sets", Fund. Math. 220
  (2013) 207-216, doi:10.4064/fm220-3-2, arXiv:0808.0535 v2, retrieved 2026-12-19. That PDF holds two
  texts; the passage below is § 3 "Simpler models not useful for the main theorem" of the first
  (`p` prime, p. 6) and § 4 of the second (`m ≥ 2`, dated October 23, 2018, p. 8): atoms partitioned
  into pairs `U_n`, `G` the permutations fixing each pair, finite supports; "If I is the ideal of
  finite subsets of ω, then N is the “second Fraenkel model.” Clearly P has no infinite partial
  choice function in the second Fraenkel model." `PairFlip ℕ` has the elements of `G` with the pairs
  `{(n, false), (n, true)}` (each pair flipped or not), as data with an `SMul` action only: no group
  structure is put on it here, and nothing proves its action gives exactly the pair-preserving
  permutations. `not_supports_of_unbounded` is the support computation behind the quoted sentence,
  without the model. Their reference for permutation models is Jech (above), their [3].
- Related, not governing: support is the key notion of nominal sets (A. M. Pitts, "Nominal
  Techniques", ACM SIGLOG News 3(1), 2016, Definition 2.2; its § 3 traces the notion to Fraenkel and
  Mostowski's model of ZFA). A Lean form: facebookresearch/atlas-lean at commit `cbf7d0a`,
  `library/CSLibExt/Foundations/Nominal/Basic.lean`, `Cslib.Nominal.Supports`, with `Finset`
  supports under the finitely supported permutations `FinPerm Atom` of an infinite type of atoms.
  There the group is every finite permutation of the atoms; here it is the flips of pairs.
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
    stabiliser of the base point fixes a point of its fibre, for the file's own `Group` and
    `Action` structures. Its forward direction is `fixed_point_of_section`, which needs no
    transitivity: an equivariant section's value at `i₀` is fixed by the stabiliser of `i₀`. When
    `σ` is an involution, the two-element group `{id, σ}` acts on `X` by `σ` and trivially on the
    quotient (`swapRel_mk_eq`); an equivariant section is then a section with `σ ∘ s = s`, every
    class is stabilised by the whole group, and `swapRel_no_invariant_section` is the contrapositive
    of `fixed_point_of_section`. Ours needs neither the group nor invertibility: `σ` is any map
    with no fixed point (`Nat.succ`: the `example` after `swapRel_no_invariant_section`).
  - zariuq/MeTTapedia at commit `adf800a`,
    `lean/mettapedia/Mettapedia/Logic/HOL/SevenVirtues/Choice.lean`: a Fraenkel–Mostowski
    permutation model of higher-order logic over the atoms `ℕ` (`permutationModel`), in which the
    sentence `choice` fails (`permutationModel_not_choice`), hence `choice_not_provable` after
    Andrews 1972. A formal independence result of the kind this file does not attempt.
- Mathlib at the pin: `MulAction.Supports` (`Mathlib/GroupTheory/GroupAction/Support.lean`), adopted
  as the definition of support. On 2026-12-19 `exact?` at the pin closed none of: the statement of
  `swapRel_no_invariant_section`, "a set meeting every pair supports a selector", and "a `Finset` of
  `ℕ × Bool` has a bound on its first coordinates". The nulls are uninformative.
- Corpus: `poleSelect_rInv_invariant` (above). Outside this file and its ride-along,
  Fraenkel–Mostowski is named only beside Cohen 1963: `ZeroParadox/Category/ChoiceCannotBe.md`,
  `ZeroParadox/Category/DifferenceGeneratesSystem.md`, `ZeroParadox/Category/DoubleNegationNucleus.md`,
  `ZeroParadox/Category/ExcludedMiddleBridge.md` and `tools/process/core-objects.md`. Searched
  2026-12-19 over the repository tree less its git-ignored paths: `Fraenkel–Mostowski`,
  `Fraenkel-Mostowski`, `Fraenkel and Mostowski`, and, ignoring case, `Fraenkel model`,
  `permutation model`, `Mostowski`; the other `Mostowski` hits are the Mostowski collapse
  (`ZeroParadox/Computability/Kleene.lean`, `ZeroParadox/Settheory/APG.lean`,
  `ZeroParadox/Settheory/GraphBisim.lean`), and the `ssot.json` hits are this file's own registry
  rows.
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
