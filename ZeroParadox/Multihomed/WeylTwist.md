# Twisted commutation from an eigenfunction of a pullback: sources and search record

Ride-along for `ZeroParadox/Multihomed/WeylTwist.lean`. The Lean file holds the declarations, the
controls and the glosses; this file holds the sources and the prior-art search.

## Standing

The lemma `weyl_eigen` is elementary: if `φ (σ x) = λ * φ x` for every `x`, then multiplying by `φ`
and then pulling back along `σ` equals `λ` times pulling back and then multiplying. In standard terms,
`φ` is an eigenfunction of the composition (Koopman) operator of `σ`, and the conclusion is a twisted
commutation between that composition operator and multiplication by `φ`. The values may lie in any
semigroup; the `example` beside `weyl_eigen` instantiates it at `Matrix (Fin 2) (Fin 2) ℤ`, where
multiplication does not commute. Its character cases (`weyl_char`, `weyl_addChar`) are the Weyl
commutation relation between a translation and multiplication by a character.

The file re-derives five identities the corpus proved separately, in this common shape. The lemma
carries no content of its own: the content of each instance is its eigen property, which is what the
original proof used (`walsh_xor`, `Padic.valuation_mul`, `Real.log_mul`, `bend_sector_shift`).

- `walsh_wordTape_levelFlip` (`ZeroParadox/Information/WalshTensor.lean`) and `phaseZ_shiftX`
  (`ZeroParadox/State/QubitMerminSquare.lean`): `weyl_addChar` at the Walsh character `walshChar`, an
  additive character of `Fin n → Fin 2`, after `levelFlip_eq_add` rewrites a level flip as a
  translation. `phaseZ_shiftX` also uses that the sign `(-1) ^ |S ∩ T|` squares to `1`.
- `dTwist_conj_mul` (`ZeroParadox/Multihomed/TwoAdicBend.lean`): `weyl_char` at `twoAdicChar`, a
  character of the unit group of `ℚ_[2]`. The same identity holds for every `c` and `z` given only
  `u ≠ 0` (`dTwist_conj_mul_of_ne_zero`); at `u = 0` it fails (`dTwist_conj_mul_fails_zero`).
- `bendTwist_conj` (`ZeroParadox/Multihomed/BendDie.lean`): `weyl_char` at `bendChar`, a character of
  the unit group of `ℂ`. The same identity holds for every `c`, `c = 0` included (`bendTwist_conj_all`).
- `bendFive_conj` (`ZeroParadox/Multihomed/BendDie.lean`), on all of `ℂ`: `weyl_char` at the identity
  character with `λ = ζ` and the sector multiplier as the free function (`bendFive_conj_via_weylChar`).
  On the unit group of `ℂ` it also follows from `weyl_eigen` with the sector multiplier as `φ`
  (`bendFive_conj_via_weyl`). The sector multiplier is an eigenfunction of `z ↦ ζ z` off `0` of `ℂ`
  (`bendSectorMult_eigen`) and is not a character (`bendSectorMult_not_char`).

A sibling in the corpus: `paChar_add` and `paChar_koopman_eigen`
(`ZeroParadox/Valuation/PadicJointSpectrum.lean`) state that a p-adic additive character is an
eigenfunction of the odometer's Koopman operator, which is the hypothesis of `weyl_addChar` with `σ` a
translation of `ℤ_[p]`.

## The controls

- At `0` of `ℚ_[2]` and at `0` of `ℂ`, for the instances exhibited (`u = 3` along `z ↦ 2 z`; `α = π`
  along `z ↦ e z`), the multiplier fails the eigen-equation (`dTwistMult_not_eigen_zero`,
  `bendTwistMult_not_eigen_zero`). Mathlib's `Padic.valuation 0` and `Real.log 0` are both `0`, so the
  multiplier takes the value `1` at the point `0`. For other parameters the equation can hold there:
  a scratch probe (2026-12-06) closed it at `0` of `ℚ_[2]` for `u = 1` and at `0` of `ℂ` for `α = 0`.
  What breaks is the multiplier, not the twist identity: the linear factor `z` absorbs the value at
  `0`, and the identities hold there (`dTwist_conj_mul_of_ne_zero`, `bendTwist_conj_all`). The 2-adic
  and logarithmic-spiral corollaries therefore apply the lemma on the unit group and treat `z = 0`
  separately.
- `control_indicator`: the indicator of `0` on `ZMod 3` is not an eigenfunction of `1 + ·`, and no
  integer `λ` makes the conclusion of `weyl_eigen` hold at `f = 1`. At `f = 1` that conclusion is the
  eigen-equation itself, so the control shows a non-eigenfunction failing it.

## Sources

The Weyl commutation relation for translation `T_a f (t) = f (t - a)` and modulation
`M_b f (t) = e^{2πibt} f (t)` on the real line, `T_a M_b = e^{-2πiab} M_b T_a`: C. Heil, *Frames and
Time-Frequency Analysis*, Lecture 4, "The STFT and the Modulation Spaces" (Georgia Tech lecture notes),
p. 3, read. The standard reference those notes rest on is K. Gröchenig, *Foundations of
Time-Frequency Analysis*, Birkhäuser, 2001 (not retrieved; no section number is cited).

## Formal prior art

The character case is formalized elsewhere in Lean. Each item below was read at the commit named on
2026-12-06; the types were not elaborated here.

- google-deepmind/formal-papers at `91adefe6`, `PaperLib/Analysis/HarmonicAnalysis/ElementaryLCA/WeylCCR.lean`:
  `configShiftFun_comp_configModulateFun` (translation of a character-modulated function equals the
  pairing value times the modulated translation, for functions on `ℝ^p × ℤ^q ×` a finite cyclic
  product) and `weylDispFun_comm`.
- nil-commits/Arithmetica4 at `7761646c`, `RHDirect/Stage2WeilMetaplectic.lean`:
  `heisenberg_comm_relation`, `T a ∘ₗ M ψ b = ψ (dotProd a b) • (M ψ b ∘ₗ T a)` for `ψ : AddChar 𝔽 ℂ`.
- kaplan196883/QIQT-H at `0313e28`, `lean/mathlib/QIQTH/Spectral/ModulationFlow.lean`: `weyl_relation`,
  the relation for translation and modulation on `L²(ℝ)`.
- google-deepmind/formal-papers-2024 at `f5424021`, `arxiv/2412.18521/Papers/arxiv_2412_18521/Defs.lean`:
  `transOp`, `modOp` and `transOp_mul_modOp`, the relation on `ZMod d`.

Each states translation against a character multiplier with values in `ℂ`. `weyl_eigen` is the
semigroup-valued form over any self-map, with an eigenfunction that need not be a character. For the
Walsh and Pauli instance, the further formal prior art (the Weyl relation as matrices, a Walsh character
in another Lean repository) is recorded in `ZeroParadox/State/QubitMerminSquare.md` and
`ZeroParadox/Information/WalshTensor.md`.

## Search record (2026-12-06)

Each negative is "not located as of 2026-12-06, searched as follows".

- Corpus: `ZeroParadox/**` searched case-insensitively for
  `eigenfunction|twisted commut|Weyl commut|Heisenberg.?Weyl`. The hits are the Vladimirov-operator
  and Koopman eigenfunctions in `ZeroParadox/Valuation/` (`PadicKozyrev`, `PadicWavelet`,
  `PadicCharacter`, `PadicJointSpectrum` and others) and the Weyl relation `phaseZ_shiftX` in
  `ZeroParadox/State/QubitMerminSquare.lean`. None of them states the general eigenfunction lemma.
- Pinned Mathlib (`.lake/packages/mathlib/Mathlib`): searched case-insensitively for
  `eigenfunction|Weyl commutation|Heisenberg.?Weyl|translation.*modulation|modulation.*translation`,
  with no hits.
- `exact?` against all of Mathlib on the statement of `weyl_eigen`, its pointwise form, and the
  statement of `weyl_addChar`: each returned "could not close the goal". The identity without the
  eigen-hypothesis, `(φ * f) ∘ σ = (φ ∘ σ) * (f ∘ σ)`, is Mathlib's `Pi.mul_comp`; `weyl_eigen` is that
  identity plus the hypothesis. Its proof here is `funext` then
  `simp only [Function.comp_apply, hφ, mul_assoc]`.
- Literature: `theoremsearch` on four phrasings (operator form, eigenfunction-pullback form,
  time-frequency on abelian groups, Koopman eigenfunctions) returned neighbourhood results only, none
  stating the eigenfunction lemma; LeanExplore on two phrasings, no match; the archived papers folder
  searched for Gröchenig, Koopman, Weyl, Heisenberg, Folland and Mackey; Heil's notes retrieved and read.
- Code search: Reservoir (Fourier, harmonic, Koopman, Heisenberg, Weyl, Gabor); GitHub code search on
  Lean files, with the four repositories above found; Coq and Isabelle code search with no hits; Agda
  code search found a finite ternary Heisenberg phase identity (chboishabba/dashi_agda), not the
  general lemma. The repositories openai/math, LeanPool, roos-j/lean-trilinearht, TauCeti and
  facebookresearch/atlas-lean were seen through search snippets only and were not downloaded or read.
