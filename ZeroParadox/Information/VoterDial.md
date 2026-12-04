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
(`voter_reaches_agreement`, `voter_reaches_agreement'`). The sum of those stay probabilities over `k`
is `κ⁻¹` in `ℝ≥0∞` (`voter_tsum_stay`, `voter_tsum_stay'`), ⊤ of `ℝ≥0∞` at `κ = 0` and 1 at `κ = 1`
(the `example`s after them). Write leave-weight for the mass `K x₀ {x₀}ᶜ` a kernel `K` gives leaving
its start `x₀`; from either disagreeing start the voter's is `κ` (`voter_leave_weight`,
`voter_leave_weight'`). Both sums are the case at leave-weight `κ` of `runLaw_tsum_stay`: for every
Markov kernel `K` on a carrier with measurable singletons and every start `x₀`, the stay sum is the
reciprocal of the leave-weight, `(K x₀ {x₀}ᶜ)⁻¹`. Standard name: the expected holding (sojourn) time
at a state, the reciprocal of its leave probability, written as the tail sum of a geometric holding
time; no textbook statement was retrieved for this file, so none is cited. From an agreeing start
the leave-weight is 0 and the sum is ⊤ of `ℝ≥0∞` for every `κ` (the `example` before
`voter_tsum_stay`). That `example` beside `voter_tsum_stay` shows the sum depends on the start for
`κ ≠ 0`: ⊤ of `ℝ≥0∞` from an agreeing start, `κ⁻¹` from `(false, true)`; at `κ = 0` both starts give
⊤ of `ℝ≥0∞`. The identity of the sum with an expectation over voter runs (under `runLaw`) is not
stated here; the expectation in the next section is under `trials κ hκ`.

## Relation to the dial

One voter step read through the agreement bit is the dial's two-state kernel `slotKernel κ` from the
start's agreement bit (`voter_map_agreeBit`), and through the XOR bit its `not`-conjugate, the same
kernel with both states swapped by `not` (`voter_map_xorBit`). The whole run read through the agreement
bit is the `slotKernel κ` run from the start's agreement bit, by strong lumpability, adapted in
`ZeroParadox/Information/Dial.lean` § XII as `lumps_iff_runLaw_map`; the `example` is in
`VoterDial.lean` § III. Sources for that lemma are in `ZeroParadox/Information/Dial.md`, Prior art for
§ XII: there Wolfer and Watanabe attribute the lumping characterisation to Kemeny and Snell, and,
separately, Dynkin's criterion is cited as Rogers and Pitman state it.

What each 0-or-1 statement says: `runLaw_leaves` (`Dial.lean` § XI): for every Markov kernel on a
carrier whose single points are measurable, the run leaves its start with probability 0 if the kernel
gives leaving mass 0 there, and 1 otherwise; `voter_leaves` is its case at `(false, true)`.
`dial_fire_jump`: the `trials p hp` mass of "some stage fires" is 0 at `p = 0` and 1 at every
`0 < p ≤ 1`. `stepOff_mass`: on a `ZPSemilattice L`, the `trials p hp` mass of `stepOff L` is 1 if ⊥ of
`L` has a first step (`BotHasFirstStep L`) and `p ≠ 0`, and 0 otherwise.

The voter's stay sum is one more than the dial's mean wait (`lintegral_wait`), read through
`voter_stay_eq_trials`: it equals `κ⁻¹`, the mean of `wait + 1` under `trials κ hκ`
(`lintegral_wait_succ`, the `example` after `voter_tsum_stay'`), and the mean of `wait` is `κ⁻¹ - 1`.

CONTROL: the synchronous update (`syncVoterMeasure`), in which from disagreement each site copies the
other independently with probability `κ` in the same step, swaps the pair in one step from either
disagreeing start at `κ = 1`, and from `(false, true)` its one-step agreement mass is `2κ(1 - κ)`, 0 at
`κ = 1` (the `example`s in `VoterDial.lean` § IV). Its purpose: at `κ = 1` the two update rules part,
the lazy one leaving `(false, true)` with weight 1 (`voter_leave_weight`), the synchronous one reaching
agreement in one step with mass 0. Only the one-step behaviour of the synchronous update is stated.

Not claimed here: anything about continuous-phase oscillators, and anything about information being
created.

## Prior art (searched 2026-12-03)

- Public Lean formalizations of the voter model, PARTLY VERIFIED (source read through the GitHub API
  at the commits named, not elaborated): `formal-dynamics/leanamics` at
  `9e4a6d62da93356bdb5d77476338f0d835c78414`, `voter/Voter/Lazy.lean` (read whole and filed on
  2026-12-04; its "lazy synchronous voter" on graphs: in one step every vertex, independently of the
  others, keeps its own colour with probability 1/2 and otherwise copies a vertex sampled from a
  kernel; its "lazy" is not this file's lazy rule, and on two sites, with the kernel that picks the
  other site, its update is this file's synchronous update `syncVoterMeasure` at `κ = 1/2`, by
  reading, not elaborated), `voter/Voter/Meeting.lean` (two tokens with an absorbing diagonal) and
  `voter/Voter/CoalescingDual.lean` (voter / coalescing random walk duality), on its own kernel type
  rather than Mathlib's; and `holgerdell/lean4-voter-model` at
  `0e71e88aa5a1e4c7a8a8dc247dd95e70b2181dc5`, `VoterProcess/Construction.lean` (a voter kernel as
  Mathlib's `Kernel.ofFunOfCountable` with an `IsMarkovKernel` instance). In the files read, the
  explicit two-site coupling `κ`, the lump onto `slotKernel κ` and the identity with the `trials κ`
  cylinder mass were not seen. Not read (seen in tree listings or search fragments only):
  leanamics `voter/Voter/LazyLoop.lean`, `Absorption.lean`, `MeetingConsensus.lean`,
  `ConductanceTime.lean` (expected consensus time bounds on graphs, `lazy_expected_consensus_time`);
  lean4-voter-model `VoterProcess/TwoOpinion.lean`, `VoterProcess/OpinionCoupling.lean`,
  `VoterProcess/Absorption/`.
- Adjacent, PARTLY VERIFIED (the leanamics `dynamics/README.md` row and a source fragment of
  `dynamics/Dynamics/Relations.lean` at the same commit, file not read whole): kernels with the same
  jump chain (the step conditioned on moving) have the same absorption probabilities
  (`SameJumpChain.iSup_event_eq`), a lazy kernel has the jump chain of the original
  (`lazy_sameJumpChain`), and lumping `Kernel.Lumps f K L`, `(K x).map f = L (f x)`, is the same shape
  as `Lumps` here. That is the nearest general statement to "agreement is reached iff `κ ≠ 0`" not
  depending on the size of `κ`; it is not a statement about the two-site `κ` model.
- Adjacent for the stay sum, search fragments only, not read: expected-hitting-time bounds through the
  tail-sum identity under Mathlib kernels in `Jonathangadeaharder/lean-runtime-analysis`, and
  "geometric survival ... expected first hitting time" in `LeanPool/lean-pool` `LeanPool/ECRuntime.lean`.
- Searched, each null or count evidence about the query only. GitHub code search, Lean: `voter` with
  `Kernel` (446 results on the first run, 445 on a re-run, `incomplete_results: false`), `"voter
  model"` (6, all `holgerdell/lean4-voter-model`), `voter absorption time expected` (0); inside
  `formal-dynamics/leanamics`: `expected consensus time` (42) and `lazy_sameJumpChain` (4); inside
  `holgerdell/lean4-voter-model`: `expected` (8). Coq: `"voter model"` (0), `voter consensus Markov` (2,
  word lists). Isabelle: `voter` (0), `voter consensus Markov` (0). Agda: `voter` (61, all voting or
  ledger code). theoremsearch, statement text only: the two-site voter model and consensus; the mean
  consensus time of the voter model on two sites (nearest: Oliveira, arXiv 1109.5684, Proposition 1.1,
  consensus time bounded by coalescence time); the expected absorption time of a two-state chain as a
  tail sum; and one formal phrasing (the geometric sum `∑ (1 - p)^k = p⁻¹` in `ℝ≥0∞`; nearest hits
  Mathlib's `ENNReal.tsum_geometric` neighbours). LeanExplore ("voter model consensus Markov chain")
  and Reservoir (`voter`), no voter-model hit. `exact?` at the pin on `∑' k, (1 - κ)^k = κ⁻¹` in
  `ℝ≥0∞`: no result (the proof uses `ENNReal.tsum_geometric`). Repositories not downloaded.

## Reading

`Reading:` Tim, 2026-12-02, on the coupling threshold of synchronizing oscillators: "Isn't this our
dial just turned inside out?"
`Reading (Claude):` the swap between the agreement and XOR readouts is `not` on the readout: a free
coordinate flip on the ruler, not a property of the voter chain.

`Reading:` Tim, 2026-12-03: "That loose coupling that only agree at kappa above zero..  that sounds a
whole lot like the die having its dial above zero..."
`Statement:` from a disagreeing start, the voter's stay probabilities are the masses `trials κ hκ`
gives the length-`k` cylinders of ⊥ of `ℕ → Bool` (`voter_stay_eq_trials`, `voter_stay_eq_trials'`),
at every `κ`; so at `κ = 0` the voter from a disagreeing start and the zero dial have one series of
stay probabilities, each term 1 (`voter_stay_pow`, `voter_stay_pow'` at `κ = 0`), and from
`(false, true)` its sum is ⊤ of `ℝ≥0∞` (the `example` at `κ = 0` in `VoterDial.lean` § II).
