# Covers are gaps in the value set: prior art, pointers and fences

Ride-along for `ZeroParadox/Order/CoverGap.lean`. It extends `ZeroParadox/Givens.lean` § II-1 (the
discrete face of given (b)) and the value-set contrast of `ZeroParadox/Givens.md` (b).

## What the file states, and where each piece already lived

- `lift_covBy_iff` unfolds Mathlib's `CovBy` at `Preorder.lift f`. Nothing beyond the definition is
  used; its footprint is `[propext]`. The controls in § I show the condition is about VALUES: a
  constant map has no cover, and a non-injective map on `Fin 3` has two points covered by one.
- `q2_norm_lift_covBy_double` is the `ℚ_[2]` form of `q2_double_covBy` (which is stated on the sphere
  `OnePoint ℚ_[2]` in `lmSphN`), proved here from `q2_norm_gap`. `q2_norm_zero_no_cover` is the
  `ℚ_[2]` form of `q2_zero_not_firstStep`.
- `real_abs_lift_no_covBy` is the absolute-value order on ℝ; its sibling for the value set is
  `real_norm_dense`, and the doubling-chart form is `real_not_GDiscrete`.
- `RD` is a subtype of Mathlib's lexicographic product `ℝ ×ₗ Bool`. Its one cover,
  `zero_covBy_delta`, is Mathlib's `Prod.Lex.toLex_covBy_toLex_iff` at `x = 0`, restricted along the
  subtype embedding by `CovBy.of_image`. `delta_covers_nothing_above` and `rd_unique_cover` are the
  file's own.
- That ℝ itself has no first step, and ordered fields no least positive element, is not re-proved:
  `axb1_fails_everywhere_iff_dense`, `f_snap_impossible` (`ZeroParadox/Reals/OrderedField.lean`) and
  `UpAndOver.isEmpty_of_denselyOrdered` (`ZeroParadox/Order/UpAndOver.lean`) are cited by `example`.

## Fences

- `RD.delta` is an order-theoretic point only. `RD` carries no arithmetic, so nothing here makes
  `delta` an infinitesimal, and nothing identifies it with ε₀ (epsilon-zero) or with any ordinal.
- The value set separates the two CARRIERS (2-adic norm against real absolute value), as in
  `ZeroParadox/Givens.md` (b). Nothing in this file separates two routes home inside one carrier.
- The mirror pair `cover_at_zero_mirror` puts two carriers side by side; it asserts no map between
  them.

## Prior-art search (2026-11-29)

1. Corpus: `ZeroParadox/**/*.lean` grepped for `Preorder.lift` with `CovBy`, `×ₗ Bool`, and the
   declaration names used here: no prior statement; the 2-adic and real facts above were found and are
   pointed at.
2. Pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`): `Mathlib/Order/Cover.lean`
   (`not_covBy_of_denselyOrdered`, `denselyOrdered_iff_forall_not_covBy`, `CovBy.of_image`,
   `Set.OrdConnected.apply_covBy_apply_iff`) and `Mathlib/Order/Prod/Lex/Basic.lean`
   (`Prod.Lex.toLex_covBy_toLex_iff`, `Prod.Lex.covBy_iff`). No lemma for `CovBy` at
   `Preorder.lift` was located. `exact?` on the statement of `lift_covBy_iff` and on the 2-adic
   instance, with only `ZeroParadox.Givens` imported, returned no proof (an uninformative null).
3. GitHub code search: `CovBy "Preorder.lift" language:Lean`, 0 results, incomplete_results false;
   `covBy "×ₗ Bool" language:Lean`, 5 results, all copies of Mathlib's
   `Counterexamples/SeparableNotSecondCountable.lean` (leanprover-community/mathlib4 at
   `98f3735536eaaf5893fe84b2281de25724fbb342`), which uses `Prod.Lex.covBy_iff` on `ℝ ×ₗ Bool` to count
   the points `(x, true)`; `"toLex_covBy_toLex_iff" language:Lean`, 15 results, all copies of the
   Mathlib lemma; `"CovBy" padicNormE language:Lean`, 0 results; `repo:zariuq/MeTTapedia CovBy`, 0
   results; Agda (`covering relation lexicographic product language:Agda`, 1 unrelated result;
   `"covering relation" extension:md agda`, 11 results, none on lifted orders;
   `repo:agda/agda-categories covering`, 1 result, Grothendieck coverages), Coq/Rocq
   (`"covers" "lexicographic" language:Coq`, 121 results, first page unrelated) and Isabelle
   (`"covers" "lexicographic" Real language:Isabelle`, 32 results, first page unrelated). Not located
   as of 2026-11-29, searched as above: a formal statement of `lift_covBy_iff` or of a one-point
   restriction of `ℝ ×ₗ Bool`.
4. Literature: theoremsearch, three phrasings. The closest retrieved statement is C. H. Colbert and
   S. Loepp, arXiv:2206.02867, Remark 2.4: a saturated poset embedding reflects and preserves covers.
   That needs an embedding; `lift_covBy_iff` holds for any map, injective or not. The formal phrasing
   returned Mathlib's `WCovBy.of_image` and a name `OrderIso.map_covBy` as nearest; that name does not
   resolve at the pin (a grep of `Mathlib/` for `map_covBy` finds only Submodule lemmas), and the
   pinned order-isomorphism fact is `apply_covBy_apply_iff` (`Mathlib/Order/Cover.lean`).
