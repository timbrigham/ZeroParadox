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

## Fences

- `B6_CanonicalCNF.lean` defines `cnfLogDepth` by `log ω`-iteration alone, "the independence P8
  lacked". That holds of the definitions; as functions the two ranks differ by one everywhere below
  ε₀ (`cnfRank_eq_cnfLogDepth_succ`).
- `cnfLogBack` is `noncomputable`, as `Ordinal` is; no computable inverse on `ONote` is attempted.
- Every footprint is `[propext, Classical.choice, Quot.sound]`; `omegaTower` already carries it.
