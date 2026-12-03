# The lazy two-site voter model against the dial: prior art and Reading

Ride-along for `ZeroParadox/Information/VoterDial.lean`. The Lean file holds the declarations, the
Engineer's Take and the per-declaration glosses.

## The model

The voter model is the standard name (Clifford and Sudbury 1973; Holley and Liggett 1975; cited by
name only, neither paper retrieved, so nothing here describes their contents). Here it runs on two
sites in discrete time and is lazy: from disagreement, with probability `κ` one site chosen uniformly
copies the other (`voterMeasure`, `voterKernel`). Agreement is absorbing (`voter_diag_never_leaves`).
From a disagreeing start, `(false, true)` or `(true, false)`: the probability of still being at that
start after `k` transitions is `(1 - κ) ^ k` (`voter_stay_pow`, `voter_stay_pow'`), equal to the mass
`trials κ` gives the length-`k` cylinder of ⊥ of `ℕ → Bool` (`voter_stay_eq_trials`,
`voter_stay_eq_trials'`); agreement is reached with probability 1 iff `κ ≠ 0`
(`voter_reaches_agreement`, `voter_reaches_agreement'`).

## Relation to the dial

One voter step read through the agreement bit is the dial's two-state kernel `slotKernel κ`
(`voter_map_agreeBit`), and through the XOR bit its `not`-conjugate, the same kernel with both states
swapped by `not` (`voter_map_xorBit`). The whole run read through the agreement bit is the
`slotKernel κ` run, by strong lumpability (Kemeny and Snell; Dynkin's criterion), adapted in
`ZeroParadox/Information/Dial.lean` § XII as `lumps_iff_runLaw_map` (sources in
`ZeroParadox/Information/Dial.md`, Prior art for § XII); the `example` is in `VoterDial.lean` § III.
The dial run leaves its start with probability 0 or 1 according as its leave-weight is zero or not
(`runLaw_leaves`; for the `trials` law, `stepOff_mass`).

CONTROL: the synchronous update, both sites copying at once (`syncVoterMeasure`), swaps the pair in one
step from either disagreeing start at `κ = 1`, and from `(false, true)` its one-step agreement mass is
`2κ(1 - κ)`, 0 at `κ = 1` (the `example`s in `VoterDial.lean` § IV).

Not claimed here: anything about continuous-phase oscillators, and anything about information being
created.

## Prior art (searched 2026-12-03)

- Public Lean formalizations of the voter model, PARTLY VERIFIED (source read through the GitHub API
  at the commits named, not elaborated): `formal-dynamics/leanamics` at
  `9e4a6d62da93356bdb5d77476338f0d835c78414`, `voter/Voter/Lazy.lean` (a lazy voter model),
  `voter/Voter/Meeting.lean` (two tokens with an absorbing diagonal) and `voter/Voter/CoalescingDual.lean`
  (voter / coalescing random walk duality), on its own kernel type rather than Mathlib's; and
  `holgerdell/lean4-voter-model` at `0e71e88aa5a1e4c7a8a8dc247dd95e70b2181dc5`,
  `VoterProcess/Construction.lean` (a voter kernel as Mathlib's `Kernel.ofFunOfCountable` with an
  `IsMarkovKernel` instance). In the files read, the explicit two-site coupling `κ`, the lump onto
  `slotKernel κ` and the identity with the `trials κ` cylinder mass were not seen; those are what
  `VoterDial.lean` adds.
- Searched: GitHub code search, Lean (`voter` with `Kernel`, 446 results, `incomplete_results: false`),
  Coq (`"voter model"`, 0), Isabelle (0), Agda (61, all voting or ledger code); theoremsearch, one
  phrasing on the two-site voter model and consensus (statement text only); LeanExplore ("voter model
  consensus Markov chain") and Reservoir (`voter`), no voter-model hit. Repositories not downloaded.

## Reading

`Reading:` Tim, 2026-12-02: "Isn't this our dial just turned inside out?" The swap between the
agreement and XOR readouts is `not` on the readout: a free coordinate flip on the ruler, not a
property of the voter chain.
