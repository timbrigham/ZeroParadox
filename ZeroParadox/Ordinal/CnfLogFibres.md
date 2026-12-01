# The fibres of the ordinal log-depth encoding: prior art, directions and fences

Ride-along for `ZeroParadox/Ordinal/CnfLogFibres.lean`. It asks whether `cnf_log_encode`
(`ZeroParadox/Ordinal/B6_CanonicalCNF.lean`) has a left inverse. It does not, because it is not
injective.

## What the file states

- `omegaTower n` is the ω-tower stage `(ω^·)^[n] 0` in `Ordinal`: 0 of `Ordinal`, 1, ω, ω^ω, and so
  on. It is the corpus's `towerOrd n` without the subtype.
- `iterate_log_eq_zero_iff`: `m` iterations of `Ordinal.log ω` reach 0 iff the ordinal lies below
  stage `m + 1`. It holds for every ordinal, with no bound below ε₀ (epsilon-zero).
- `cnfLogDepth_eq_iff`: the log-depth is `n` iff the ordinal lies in `[omegaTower n, omegaTower (n + 1))`.
  Depth 0 is the single point 0 of `Ordinal`, depth 1 is `[1, ω)`, depth 2 is `[ω, ω^ω)`.
- `cnfLogDepth_towerOrd`: the depth of tower stage `k` is exactly `k`, the equality form of
  `k_le_cnfLogDepth`.
- `cnfRank_eq_cnfLogDepth_succ`: P8's tower rank (`ZeroParadox/Ordinal/P8.lean`) is the log-depth
  plus one, so `cnf_encode` is twice `cnf_log_encode` (`cnf_encode_eq_two_mul`).
- `cnf_log_encode_one_eq_two`: 1 and 2 have the same image, so the map is not injective and has no
  left inverse. The control `cnf_encode_not_injective` shows P8's map collides on the same pair.
- `cnfLogBack x := towerOrd x.valuation` inverts the map on tower stages (`cnfLogBack_on_tower`) and
  elsewhere, for `α` below ε₀ (epsilon-zero), `cnfLogBack (cnf_log_encode α)` is the tower stage at
  or below `α`, the input of the composite `cnfLogBack ∘ cnf_log_encode` (`cnfLogBack_is_floor`). The range of the
  map is `{2 ^ n | n : ℕ}` (`range_cnf_log_encode`).

## § IV: every ordinal floor

- `omegaTowerAbove f n` is the ω-tower stage `(ω^·)^[n] (succ f)`, seeded just above the floor `f`.
- `iterate_log_le_iff_lt_omegaTowerAbove`: `m` iterations of `Ordinal.log ω` land at or below `f`
  iff the ordinal lies below `omegaTowerAbove f m`. At 0 of `Ordinal` this is
  `iterate_log_eq_zero_iff` (the control `example` after it).
- `exists_iterate_log_le_iff_lt_nfp`: an ordinal reaches `f` or below in finitely many logs exactly
  when it lies below `nfp (ω^·) (succ f)`, the fixed point seeded strictly above `f`; the forward
  half alone is `exists_iterate_log_le_of_lt_nfp`. At the floor 0 of `Ordinal` that bound is ε₀
  (epsilon-zero) (`nfp_opow_succ_zero_eq_epsilon0`, the `n = 0` case of `ordinalCornerStep_iterate`
  in `ZeroParadox/Order/UpAndOver.lean`); at the floor ε₀ it is ε₁ (the `example` after
  `exists_iterate_log_le_of_lt_nfp`, from `Ordinal.epsilon_add_one_eq_nfp`).
- `iterate_log_omegaTowerAbove`: `n` logs leave stage `n` above `f` and `n + 1` bring it to `f` or
  below. So `cellLogDepth f`, the least such count, is exactly `n + 1` there
  (`cellLogDepth_omegaTowerAbove`), and no tower stage has depth 0.
- `cellLogDepth_eq_zero_iff` and `cellLogDepth_eq_succ_iff`: the fibres of `cellLogDepth f`, depth 0
  is `α ≤ f`, `f` included, and depth `n + 1` is `[omegaTowerAbove f n, omegaTowerAbove f (n + 1))`.
  The fibres depend on `f`: the ordinal 1 has depth 1 at the floor 0 and depth 0 at the floor 1 (the
  `example` after `range_two_pow_cellLogDepth`).
- `cellLogDepth_not_injective`: `succ f` and `succ (succ f)` share depth 1; at the floor 0 of
  `Ordinal` the pair is 1 and 2 (the `example` after it), the pair of `cnf_log_encode_one_eq_two`
  (§ III).
- `cellLogDepth_surjective`: the depth is onto ℕ at every floor; depth 0 is reached at `α = f`
  (its zero case, through `cellLogDepth_eq_zero_iff`). So the range of `α ↦ 2 ^ cellLogDepth f α` in
  ℤ_[2] is `{2 ^ n | n : ℕ}` for every floor `f` (`range_two_pow_cellLogDepth`): that surjectivity
  is what the range statement keeps INVARIANT over floors, while the fibres vary with `f`.
- At the floor 0 of `Ordinal`, § IV is §§ I–III: `omegaTowerAbove 0 n = omegaTower (n + 1)`
  (`omegaTowerAbove_zero`), `cellLogDepth 0 α = cnfLogDepth α` for every `α < ε₀`
  (`cellLogDepth_zero_eq_cnfLogDepth`), and so `cnf_log_encode α = 2 ^ cellLogDepth 0 α`
  (`cnf_log_encode_eq_two_pow_cellLogDepth_zero`). At the floor ε₀, ⊥ of `Set.Ici ε₀`, the domain
  is `α < ε₁` instead (the ε₁ `example` above).
- `log_omega0_fixes_zero_and_epsilon0`: `log ω` fixes 0 of `Ordinal` and ε₀, for different reasons.
  At 0, ⊥ of `Ordinal`, arriving is genuine (one `log ω` sends every `α` with `0 < α < ω` to 0:
  `iterate_log_le_iff_lt_omegaTowerAbove` at `f = 0`, `m = 1`; `Ordinal.log_one_right` is the case
  `α = 1`) and staying is not: no power of ω is at most 0, and Mathlib's `Ordinal.log` docstring says it special-cases
  `log b 0 = 0` (`Ordinal.log_zero_right`), while `ω ^ 0 ≠ 0` (`bot_is_not_a_step`). At ε₀,
  `ω ^ ε₀ = ε₀`, so `log ω ε₀ = ε₀`. At or above ε₀ every iterate stays at least ε₀
  (`epsilon0_le_iterate_log`, the instance `e = ε₀` of `le_iterate_log_of_opow_eq`, which holds at
  every fixed point `e` of `ω^·`), so "at or below ε₀" there means "equal to ε₀". In the other chart, ε₀
  is ⊥ of the carrier `Set.Ici ε₀`, never ⊥ of `Ordinal` (`ZeroParadox/Ordinal/Epsilon0CannotBe.lean`
  § I-b); the iterates stay in that carrier, and ε₀, its floor, is a genuine fixed point of `log ω`,
  not the only one (`log_omega0_eq_self_of_opow_eq`; `log ω ε₁ = ε₁` is the `example` after it).

## § V: one step of `log ω`

§ IV counts how many steps a descent takes; § V looks at a single step and at where descents stop.

- Lateral, the fibre (preimage) of one step: `log_fibre_eq_Ico` (over `β ≠ 0`) and `log_fibre_zero`
  (over 0, where 0 of `Ordinal` sits with every positive natural number, by Mathlib's convention
  `Ordinal.log_zero_right`). `log_fibre_infinite`: every fibre is infinite, so `log ω` is
  infinite-to-one. `opow_fibre_subsingleton`: the up-step `ω^·` is one-to-one. The anonymous
  `example` after it: `log ω` is a left inverse of `ω^·` and not injective. CONTROL: `Order.succ`
  is finite-to-one (the `example` after that).
- `log ω` is a function, so each ordinal has exactly one successor. Many pre-steps is
  non-injectivity, not non-determinism (`ZeroParadox/Computability/ExecutionPoles.lean` § I is
  stated for a step function).
- Depth, along one orbit backwards: `exists_prestep_above` and `backward_chain` (a strictly
  increasing chain of pre-steps from any `β`). Strictly increasing, so well-foundedness does not
  block it. That the backward chains form an infinitely-branching tree follows from combining this
  with `log_fibre_infinite`; it is argued here, not stated in Lean.
- Fixed points: `log_fixed_iff` adds the case 0 of `Ordinal` to `log_omega0_eq_self_iff_opow_eq`
  (§ IV); the `example` after it restates it with Mathlib's `Function.IsFixedPt`, and the next
  one obtains `log_omega0_eq_self_of_opow_eq` from Mathlib's `Function.IsFixedPt.to_leftInverse`.
- Basins of attraction: for a fixed point `e` of `log ω`, `basin_iff` (both directions, for `α ≥ e`);
  its proof uses `exists_iterate_log_le_iff_lt_nfp` (landing implies the bound) and
  `exists_iterate_log_eq` (the bound implies landing, proved through `le_iterate_log_of_log_fixed`,
  the fixed-point-of-`log ω` form of `le_iterate_log_of_opow_eq`). `iterate_log_stays`: the landing
  is absorbing. `cell_unique_fixed`: `e` is the only fixed point in its cell. `logIci`, `logIci_bot`,
  `logIci_reaches_bot`: the same on the carrier `Set.Ici e`, whose ⊥ is `e`.
- `Statement:` INVARIANT over two charts, both anonymous `example`s: at the floor 0, ⊥ of `Ordinal`, every `α < ε₀` lands on 0
  (fixed by `log ω` by convention, not by `ω^·`); at the floor ε₀, ⊥ of `Set.Ici ε₀`, every
  `ε₀ ≤ α < ε₁` lands on ε₀ (fixed by both). What stays fixed across them: each start lands at its
  own finite step, the landing is absorbing (`iterate_log_stays`), and the floor is the only fixed
  point of `log ω` in its cell (`cell_unique_fixed`).
- CONTROLS, at floors `log ω` does not fix: at the floor 1, from the start 2, which lies in
  `[1, nfp (ω^·) (succ 1))`, no iterate equals 1; at the floor ω, from the start `ω ^ 2`, no iterate
  equals ω. Other starts do land on those floors: one step takes ω to 1 and `ω ^ ω` to ω (the
  `example` after the two controls). At every floor `f` that `log ω` does not fix, the equivalence
  of `basin_iff` fails: the start `succ f` lies in `[f, nfp (ω^·) (succ f))` and no iterate equals
  `f` (`iterate_log_succ_ne_of_log_ne`, which names the witness in its type; the anonymous
  `example` before it states the same with the witness existential).
- The sharp form, `log_fixed_iff_cell_lands`: at every floor `f`, every start in
  `[f, nfp (ω^·) (succ f))` lands on `f` iff `log ω f = f`. Its backward half is
  `exists_iterate_log_eq`, its forward half is `iterate_log_succ_ne_of_log_ne`. CONTROLS (the
  `example` after it): the floors 1 and ω fail the left side, ε₁ and 0 of `Ordinal` satisfy it.
- `lt_nfp_of_iterate_log_eq`: `basin_iff`'s forward direction (landing on `f` implies
  `α < nfp (ω^·) (succ f)`) holds at every floor, fixed or not; only the backward direction
  needs the fixed point.
  The infinitely-many-fixed-points `example` uses `Ordinal.veblen_right_strictMono`.
- The step-function form, `logStep`, is in `ZeroParadox/Computability/LogStepPoles.lean`, kept
  apart so this file does not import `ExecutionPoles`.
- Reading, not a theorem linking carriers: on `End` the floor is reached only in the limit
  (`iterate_boundaryDouble_ne_bot`, `ZeroParadox/Valuation/OneWayFlow.lean`), and only that floor
  has an infinite backward orbit (`one_way_flow`); here each start in the cell reaches the floor at
  its own finite step, with no bound uniform over the cell (`cellLogDepth_surjective`: the step count
  is onto ℕ), and every ordinal has an infinite backward chain (`backward_chain`). The tape analogue of `cell_unique_fixed` is
  `localPush_unique_fp` (`ZeroParadox/Valuation/LocalTowers.lean`).

## Directions

- The fibre characterisation and the iterate lemma are both directions.
- Not injective implies no left inverse, since a left inverse forces injectivity
  (`Function.LeftInverse.injective`).
- `cnfRank = cnfLogDepth + 1` implies `cnf_encode = 2 * cnf_log_encode`, so injectivity of either map
  would transfer to the other; both fail.
- § IV: `iterate_log_le_iff_lt_omegaTowerAbove`, `exists_iterate_log_le_iff_lt_nfp` and the two
  fibre iffs are both directions. `ω ^ e = e` implies `log ω e = e`
  (`log_omega0_eq_self_of_opow_eq`, via `Ordinal.log_opow`), and for `e ≠ 0` the two are equivalent
  (`log_omega0_eq_self_iff_opow_eq`, via `Ordinal.opow_log_le_self` and `Ordinal.right_le_opow`).
  Without the nonzero hypothesis, the converse fails at 0 of `Ordinal`: `log ω 0 = 0` holds without
  0 being fixed by `ω^·`.
- At the floor 0 of `Ordinal`, `cellLogDepth_zero_eq_cnfLogDepth` is an equality, so it runs both
  ways: every § I–III fact about `cnfLogDepth` is a fact about `cellLogDepth 0` and back.
- § V: the fibre equalities, `log_fixed_iff` and `basin_iff` are both directions; `basin_iff`
  needs `e` fixed by `log ω` and `e ≤ α`, but only for its backward direction (bound implies
  landing); landing implies the bound at every floor (`lt_nfp_of_iterate_log_eq`).
  `log_fixed_iff_cell_lands` is both directions, over the whole cell at once; per start, a
  non-fixed floor still admits landings (one step takes ω to 1). `cell_unique_fixed`, `iterate_log_stays` and
  `backward_chain` are one way. Left inverse runs one way only: `log ω (ω ^ α) = α`, while
  `ω ^ log ω α = α` fails off the powers of ω.

## Prior art

- Mathlib: `Ordinal.lt_epsilon_zero` (`o < ε₀ ↔ ∃ n, o < (ω^·)^[n] 0`) is the existence half;
  `Ordinal.lt_opow_iff_log_lt` and `Ordinal.log_zero_right` supply the step.
- An iterated-log fibre statement was not located as of 2026-11-30, searched as follows: corpus grep
  for `cnfRank`, `cnfLogDepth` and "log-depth" (hits only in `P8.lean` and `B6_CanonicalCNF.lean`);
  theoremsearch, informal and formal phrasings; GitHub code search for `"log ω" "^[" epsilon` in Lean.
- Searched 2026-12-01: GitHub code search in Agda (`ε₀ tower ω^ height`), Coq (`epsilon0 height
  omega tower`) and Isabelle (`omega_tower epsilon0`, no hits), and repository archives read at the
  commits named below. Two adjacent ω-towers were found, and neither states the fibre
  characterisation: `omega_tower` in rocq-community/hydra-battles@ed8e6048
  (`theories/ordinals/Epsilon0/T1.v`; in `theories/ordinals/Schutte/AP.v` the proof of `lt_phi0`
  extracts the tower interval inline), and a private `omegaTower_eq_iterate` in
  SteveWmoc/lean-ordinal-analysis@0aa35519 (`OrdinalAnalysis/Epsilon0/Completeness.lean`). Partly
  verified: source read, not elaborated.
- § IV: Mathlib's `Ordinal.lt_nfp_iff` is the existence half at every floor, and the § IV iff chains
  Mathlib's one-step `Ordinal.lt_opow_iff_log_lt` (`x < b ^ c ↔ log b x < c`, for `1 < b` and `x ≠ 0`) `m`
  times, with `Ordinal.log_zero_right` at 0. A floor-relative
  iterated-log statement was not located as of 2026-12-01, searched as follows: corpus grep for
  `iterate_log`, `log ω a)^[` and `nfp (fun a => ω ^ a) (Order.succ`; grep of the pinned Mathlib
  `SetTheory/Ordinal` for `^[` beside `log` or `succ`; `exact?` on the § IV iff and on
  `succ f < ω ^ succ f` (`exact?` found no proof of either); GitHub code search for
  `"log ω" "^[" nfp` and `"Ordinal.log" iterate "lt_opow_iff_log_lt"` in Lean, iterated log ordinal
  epsilon tower in Agda, and `log omega tower epsilon0` in Coq. Hits: Mathlib's `Principal.lean` and
  its mirrors (an iterate beside `nfp`, no `log`), and rocq-community/hydra-battles@ed8e6048, read:
  `omega_tower` is seeded at 1 (`theories/ordinals/Epsilon0/T1.v`, `theories/ordinals/Schutte/AP.v`)
  and `T1log` (`theories/gaia/nfwfgaia.v`) is the leading exponent below ε₀; nothing floor-relative.
- § IV, adjacent: Fernández-Duque and Joosten, *Models of transfinite provability logic*,
  arXiv:1204.4837, J. Symbolic Logic 78(2) (2013) 543–561, doi:10.2178/jsl.7802110, § 4: iterated
  hyperlogarithms `ℓ^ξ` with `ℓ^ξ 0 = 0` stipulated, and Lemma 4.1, whose strict clause runs one way
  only (`α < e^ξ β` gives `ℓ^ξ α < β`) beside a separate equality clause. Their `ℓ` is the end-logarithm (the last Cantor-normal-form exponent), under which the
  § IV iff fails (`ℓ(ω^ω + 1) = 0`).
- § IV, the converse, adjacent: `log_lt_self_of_ne_fp` in paulklemstine/Lean@97c0b276
  (`Catalog/Bridges/OrdinalAnalysisBridgeContinuity.lean`), `b ≠ 0 → ω ^ b ≠ b → log ω b < b` at
  `Ordinal.{0}`: a nonzero fixed point of `log ω` is a fixed point of `ω^·`. Source read at that
  commit, not elaborated here. `log_omega0_eq_self_iff_opow_eq` states both directions at every
  universe. At the pinned Mathlib, `exact?` closed neither it nor its converse half nor
  `nfp_opow_succ_zero_eq_epsilon0` (2026-12-01; a fact about the probe, not the library).
- § IV at the floor 0, adjacent: Isabelle AFP *Countable Ordinals* (Brian Huffman, 2005),
  `thys/Ordinal/OrdinalOmega.thy`, read at isabelle-prover/mirror-afp-devel@e2e37a66:
  `oLog_omega_less`, `0 < x → x < ε₀ → oLog ω x < x`, the one-step strict descent below ε₀, beside
  `omega_exp_epsilon0`, `ω ** ε₀ = ε₀`. Source read, not run.
- § V: Mathlib's `Ordinal.log_eq_iff` is the one-step interval behind `log_fibre_eq_Ico`, and
  `Function.IsFixedPt.to_leftInverse` gives the epsilon-number half of `log_fixed_iff`. Adjacent at
  the floor 0: `log_omega0_lt_self` in FormalizedFormalLogic/goodstein-independence@cc0bfad5
  (`GoodsteinPA/ToMathlib/Ordinal/Epsilon0.lean`), `log ω o < o` for `0 ≠ o < ε₀`, so no fixed point
  of `log ω` lies strictly between 0 and ε₀; `cell_unique_fixed` states this at every fixed floor.
  Also `oLog_omega_less` (Isabelle AFP, above). Snippets read from code search, not run. A fibre,
  infinitude, basin or cell-uniqueness statement for the ordinal log was not located as of
  2026-12-01, searched as follows: corpus grep for each § V name; pinned Mathlib grep of
  `SetTheory/Ordinal` for `log` beside `Infinite`, `preimage` or `⁻¹'`, and of `Dynamics` for
  absorbing or basin predicates; `exact?` on `log_fibre_eq_Ico`, `log_fixed_iff` and
  `log_fibre_infinite` (none closed); GitHub code search for `"log ω" IsFixedPt`,
  `"Ordinal.log" preimage Infinite` and `"log ω" "nfp" "^["` in Lean, `oLog epsilon fixed` in
  Isabelle, `ordinal log fixpoint epsilon` in Coq and `ordinal log fixed epsilon` in Agda.
- § V, the sharp form: `log_fixed_iff_cell_lands` combines `exists_iterate_log_eq` with
  `iterate_log_succ_ne_of_log_ne`; the standard term is a basin of attraction of a fixed point. A
  statement that a floor attracts its whole cell exactly when it is fixed, for the ordinal log, was
  not located as of 2026-12-01, searched as follows: corpus grep for `basin_iff`, `log ω f = f` and
  `log ω f ≠ f`; `exact?` on the iff, on the witness and on `lt_nfp_of_iterate_log_eq`, with the
  corpus and the pinned Mathlib imported (none closed; a fact about the probe); GitHub code search
  for `"log ω" "IsFixedPt" nfp`, `"Ordinal.log" iterate fixed basin` and
  `"log ω" "nfp" "Order.succ"` in Lean (no hits) and `ordinal log fixpoint epsilon iterate` in Coq
  (four hits, none about the ordinal log); theoremsearch, two informal phrasings and one formal
  (hits: basin-of-attraction definitions in real and complex dynamics, Mathlib's `Ordinal.epsilon`
  API); LeanExplore (`Ordinal.nfp`, `Ordinal.log`, `Ordinal.log_eq_iff`, nothing on basins).
- § V, adjacent, a build-side code-search miss (found by the prior-art gate's
  `"Ordinal.log" iterate fixed extension:lean`): koteitan/googology-lean@6da2de5c.
  `log_lt_self_of_lt_eps1` (`Googology/Notation/ExBuchholz/Opow.lean`, source read at that commit, not
  elaborated): for its own `eps0` and `eps1` (`nfp` of `ω ^ ·` from 0, and of `x ↦ eps0 * ω ^ x` from
  0), `eps0 < a < eps1` gives `log ω a < a`, a strict one-step descent inside the cell above ε₀, adjacent
  to the landing direction of `log_fixed_iff_cell_lands` at the floor ε₀. `log_lt_self_of_lt_epsN_succ`
  (`Eps.lean`) and `log_lt_self_of_lt_eps_succ` (`Ladder.lean`): code-search snippets only, not read
  at the commit. None of the three states the iff.

## Fences

- `B6_CanonicalCNF.lean` defines `cnfLogDepth` by `log ω`-iteration alone, "the independence P8
  lacked". That holds of the definitions; as functions the two ranks differ by one everywhere below
  ε₀ (`cnfRank_eq_cnfLogDepth_succ`).
- `cnfLogBack` is `noncomputable`, as `Ordinal` is; no computable inverse on `ONote` is attempted.
- Every footprint is `[propext, Classical.choice, Quot.sound]`; `omegaTower` already carries it.
