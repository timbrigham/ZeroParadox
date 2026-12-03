# The lazy two-site voter model against the dial: prior art and Reading

Ride-along for `ZeroParadox/Information/VoterDial.lean`. The Lean file holds the declarations, the
Engineer's Take and the per-declaration glosses.

## The model

The voter model is the standard name (Clifford and Sudbury 1973; Holley and Liggett 1975; cited by
name only, neither paper retrieved, so nothing here describes their contents). Here it runs on two
sites in discrete time and is lazy: from disagreement, with probability `κ` one site chosen uniformly
copies the other (`voterMeasure`, `voterKernel`). Agreement is absorbing (`voter_diag_never_leaves`);
the probability of still disagreeing after `k` steps is `(1 - κ) ^ k` (`voter_stay_pow`), equal to the
mass `trials κ` gives the length-`k` cylinder of ⊥ of `ℕ → Bool` (`voter_stay_eq_trials`); agreement is
reached with probability 1 iff `κ ≠ 0` (`voter_reaches_agreement`).

## Relation to the dial

One voter step read through the agreement bit is the dial's two-state kernel `slotKernel κ`
(`voter_map_agreeBit`), and through the XOR bit the same kernel with both states swapped by `not`
(`voter_map_xorBit`). The whole run read through the agreement bit is the `slotKernel κ` run, by the
corpus's lumpability criterion `lumps_iff_runLaw_map` (`ZeroParadox/Information/Dial.lean` § XII; an
`example` in § III).

CONTROL: the synchronous update, both sites copying at once (`syncVoterMeasure`), swaps a disagreeing
pair forever at `κ = 1`, so "agreement is reached iff `κ > 0`" is a property of the lazy update, not of
coupling as such.

Not claimed here: anything about continuous-phase oscillators (the Kuramoto model, whose locking
threshold is positive under frequency spread), and anything about information being created; the
agreeing pair has one free coordinate where the start had two.

## Reading

`Reading:` Tim, 2026-12-02: "Isn't this our dial just turned inside out?" The dial leaves a fixed state
iff its setting is above zero; the coupled pair arrives at one iff `κ` is above zero. In the Lean the
two are one kernel read through two bits, and the swap between them is `not` on the readout: a free
coordinate flip on the ruler, not a property of the voter chain.
