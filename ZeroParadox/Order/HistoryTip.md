# The branch end under a policy, and the play from a cut: prior art, directions and fences

Ride-along for `ZeroParadox/Order/HistoryTip.lean`. The Lean file holds the declarations, the Engineer's Take and a
`Statement:` per declaration; this file holds the standard framing, the search record and the fences.

## Standard framing

- Mathlib `PiNat.res z n` (`Mathlib/Topology/MetricSpace/PiNat.lean`, read at the pin) lists the first `n` values of
  `z` newest first (`res_succ : res x n.succ = x n :: res x n`). `reverse_res` reads it oldest first, which is how
  `tip` and `fill` (`ZeroParadox/Order/HistoryTree.lean` § XI) read a word. So a policy `σ` read by `tip` is the
  policy `σ ∘ List.reverse` read by `cylResolve` (`ZeroParadox/Information/AgreementPoint.lean`).
- `cutWord` and `padPlay` split the play UP (`ZeroParadox/Order/HistorySplit.lean`, see
  `ZeroParadox/Order/HistoryTree.md`). Here the same split is lifted to the UPs `tip σ N` and `deepen (σ ∘
  List.reverse) N`: `cutWordTipHom` and `padPlayTipHom` are strict maps of motions (`Motion.Hom`,
  `ZeroParadox/Die.lean`), and `cutWordTip_comp_padPlayTip` is the retract identity.

## Which direction each implication runs

- `cutWord_deepen`, `padPlay_tip`, `cutWord_cylResolve_fill`, `reverse_res`, `tipRoute_tip`: equalities.
- `cutWordTipHom`: steps forward, plus the back clause (`cutWordTip_stepBack`). `padPlayTipHom`: steps forward.
- `cutWordTip_comp_padPlayTip`: words to routes to words is the identity. The other composite is not the identity
  over `Bool`, for every policy (the `example` after it, from `cutWord_not_injective`).
- `cylResolve_of_followsFrom_le`: one way, following from depth `n` to being fixed by the play from every `m ≥ n`.
- `wordsEquivFollows`: an equivalence, both directions.

## Controls

The same policy on both sides fails (over `Bool`, `σ` the first letter, `N = 3`, at `[true, false]`; by
`decide`). Constant policies and policies of the length alone are unchanged by precomposition with
`List.reverse`. Over `Unit` any two following routes are equal. A policy supplies the letter `σ []`, from which
an `Inhabited β` instance `⟨σ []⟩` can be built; the `example` in the Lean file proves the weaker `Nonempty β`.
Over `Empty` there is no policy.

## Readings

- Reading: `tip` reads oldest first and `cylResolve` newest first, so the square closes through `σ ∘ List.reverse`.
- Reading: over all policies the plays fill the whole cylinder set (`range_cylResolve`); one policy picks one
  route from it (the `example` after `wordsEquivFollows`), one per word of length `n`.

## Search record (2026-12-09)

Corpus: grep of `ZeroParadox/` for each new identifier, no hit before this file. Pinned Mathlib: `PiNat.res`,
`res_succ`, `res_length` (no reverse lemma in `PiNat.lean`). `exact?` at the pin on
`(res z m).reverse = (List.range m).map z` and on its `List.ofFn` form: no result.
`PiNat.reverse_res` is defined in TauCetiProject/TauCeti @ a76c352b,
`TauCeti/Topology/Instances/CantorSpace.lean` (LeanExplore, source read, not elaborated):
`(res x n).reverse = List.ofFn fun i : Fin n => x i`, by induction on `n` through `List.ofFn_succ'`. It is not in
the pinned Mathlib. The name `reverse_res` is adopted from TauCeti; the statement here is the
`(List.range m).map z` form, with its own proof. Code search (GitHub): `"PiNat.res" "reverse" extension:lean`
(38 hits on 2026-12-09, `incomplete_results` false): google-deepmind/formal-papers PaperLib uses
`PiNat.reverse_res` (snippets only, `PaperLib/SetTheory/Descriptive/PrunedTree.lean` and others, not read whole). `"cylinder" "prefix" "Equiv" "strategy" extension:lean`
(86 hits, first ten read as snippets: game and measure-theory cylinders, none matching `wordsEquivFollows`).
Not located as of 2026-12-09, searched as above.

Status: the statements are elementary; what this file adds is the square between the two UPs in the die's
`Motion` vocabulary, with its control. No novelty is claimed.
