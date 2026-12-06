# The join of two tapes is the race of their runs: prior art, directions and fences

Ride-along for `ZeroParadox/Information/TapeRace.lean`. It brings together the order facts
(`endVal_antitone`, `endVal_gc`, stated in `ZeroParadox/Valuation/DepthIsWait.lean`; `TapeRace.lean`
restates antitonicity only as the first conjunct of `one_tape_width_depth`) and the halting facts
(`toComp_det_results_iff`, `endVal_results_iff`, `ZeroParadox/Information/TapeHalting.lean`) in one
place: the join of two tapes against an operation on their runs. Another corpus statement putting the
two side by side was not located as of 2026-11-30 (the corpus grep under Prior art).

## What the file states

- `ninfMin` is the pointwise `&&` on `NInf`; `ninfMin_le_left`, `ninfMin_le_right` and `le_ninfMin`
  make it the greatest lower bound.
- `det_sup`: the first hitting time of `r ⊔ r'` (fire where either fires) is `ninfMin` of the two.
- `toComp_ninfMin`: running `ninfMin x y` is Mathlib's `toComp x <|> toComp y`, `Computation.orElse`,
  whose docstring reads "the first one that gives a result". Proved by `Computation.eq_of_bisim`
  with `ret_orElse`, `orElse_pure` and `orElse_think`.
- `one_tape_width_depth`: on `End`, the order on tapes reverses depth, the join has the minimum
  depth, its run is the `<|>` of the two runs, depth is the halting step, and infinite depth is the
  run that never halts.

## Directions

- Join of tapes, minimum of hitting times and `<|>` of runs: equalities, both directions.
- Meet of tapes and maximum of hitting times: NOT equal. `meet_not_max` exhibits two tapes that each
  halt and whose meet, ⊥ of `ℕ → Bool`, never does.
- Two Galois connections sit under this. `det` into the order dual of `NInf` is the lower adjoint,
  with upper adjoint `negS` (`NInf.det_gc`, `ZeroParadox/Die.lean`); on `End`, `endVal` into the
  order dual of `ℕ∞` is the lower adjoint (`endVal_gc`), and `endVal_sup` is derived from it. A lower
  adjoint preserves every join that exists and need not preserve meets. `det_sup` itself is proved
  pointwise, not from `NInf.det_gc`, since no `SemilatticeInf NInf` instance is registered (`#synth`
  fails at the project pin) and `ninfMin` is defined by hand.

## Prior art

- Coinductive naturals: `ninfMin` is Escardó's `min` on ℕ∞, the pointwise minimum of binary sequences
  (martinescardo/TypeTopology@acb7c0bc, `source/TypeTopology/GenericConvergentSequence.lagda`
  L726-727). `source/CoNaturals/Arithmetic.lagda` defines `min` by corecursion with `min-eq₀`
  (min Zero v = Zero), `min-eq₁` (min (Succ u) Zero = Zero) and `min-eq₂`
  (min (Succ u) (Succ v) = Succ (min u v)). `ninfMin_ofNat_zero_left` and `ninfMin_succ` are the
  counterparts of `min-eq₀` and `min-eq₂`; `ninfMin_ofNat_zero_right` holds for every `x`, so it
  matches Escardó's derived `min-eq₃` (min u Zero = Zero) and implies `min-eq₁`. `min-unit` (∞ is a
  unit) is the counterpart of the ⊥ identity control. `min-equations-characterize-homomorphisms`
  concludes that any map satisfying the three equations is a coalgebra homomorphism; equality with
  `min` is the further step `homomorphism-uniqueness`, as in `min＝`. That route is analogous to the
  bisimulation proof of `toComp_ninfMin`, which uses `Computation.eq_of_bisim`. `source/TypeTopology/DelayMonad.lagda` takes ℕ∞ as the time of a
  delayed computation. TapeRace follows Escardó's ℕ∞-as-time picture; the statement that
  `min` on ℕ∞ is the race of runs, against Mathlib's `Computation.orElse`, and the tape side
  (`det_sup`) were not located there. Partly verified: source read at that commit, not elaborated.
  Adjacent: `Codata.Sized.Conat._⊓_` in agda/agda-stdlib@f311241e, with the same equations.
- Probability: Grass, arXiv:2307.03618, Prop. 4.1 (p. 14) is stated for two barriers whose hitting
  times generate the same law, and concludes that their union generates that law with hitting time
  the minimum of the two. The minimum is asserted there only for two barriers generating the same
  law; the unconditional identity, that the hitting time of a union is the minimum, is not stated
  there.
- Finite lists, Lean core: `List.min_findIdx_findIdx : min (findIdx p xs) (findIdx q xs) =
  findIdx (fun a => p a || q a) xs`, the finite-list form of `det_sup`.
- Formal: `raceᵈ : Delayed A m → Delayed A n → Delayed A (min m n)` in clayrat/guarded-cm,
  `src/Guarded/Partial/Delayed.agda` (guarded cubical Agda, finite indices, no tape side), located by
  GitHub code search on 2026-11-30.
- Not located as of 2026-11-30, searched as follows: a corpus grep for `<|>`, `orElse`,
  `Computation.parallel`, `race` and `det_sup`; Mathlib for a `Computation.length` or `Results` lemma
  about `orElse`; LeanExplore.

## Fences

- Nothing here concerns "almost every" tape; that is `toComp_det_halts_ae`.
- `Classical.choice` appears in `endVal_sup`, `one_tape_width_depth` and the control
  `race_is_join_not_meet`; every other statement carries at most `[propext, Quot.sound]`.
