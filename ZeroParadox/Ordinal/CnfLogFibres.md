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

## Directions

- The fibre characterisation and the iterate lemma are both directions.
- Not injective implies no left inverse, since a left inverse forces injectivity
  (`Function.LeftInverse.injective`).
- `cnfRank = cnfLogDepth + 1` implies `cnf_encode = 2 * cnf_log_encode`, so injectivity of either map
  would transfer to the other; both fail.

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

## Fences

- `B6_CanonicalCNF.lean` defines `cnfLogDepth` by `log ω`-iteration alone, "the independence P8
  lacked". That holds of the definitions; as functions the two ranks differ by one everywhere below
  ε₀ (`cnfRank_eq_cnfLogDepth_succ`).
- `cnfLogBack` is `noncomputable`, as `Ordinal` is; no computable inverse on `ONote` is attempted.
- Every footprint is `[propext, Classical.choice, Quot.sound]`; `omegaTower` already carries it.
