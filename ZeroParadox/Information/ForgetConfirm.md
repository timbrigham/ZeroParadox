# ForgetConfirm: one role read along the step and against it, at the all-`false` tape

Ride-along companion to `ZeroParadox/Information/ForgetConfirm.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLVII and `ZeroParadox/BottomCannotBe.lean`.

## What is proved

Most of these are one-line facts, stated because the two directions belong side by side.

- § I. `Motion.SelfOnlyAt c` says that `c` steps to itself and every step out of `c` stays there. The same words about the
  reversed motion say that every step into `c` came from `c`. For the step of a map `g` that is: the fibre over `c`
  is `{c}` (`reverse_selfOnlyAt_ofFun_iff`), with no need for `g` to be one-to-one; at a fixed point it fails iff
  some other point is sent to `c` (`not_reverse_selfOnlyAt_ofFun_iff`). Among motions with a self-step all four
  combinations occur (the `example`s on `Bool`). For the step of a function the first property is free at a fixed point,
  so the combinations without it need a relation.
- § II. Under the shift, which drops the first digit, ⊥ of `ℕ → Bool`, the all-`false` tape, has the first property
  and not the second (`shift_bot_selfOnly_not_reverse`). The reversed step writes a digit, either one, in front
  (`reverse_shift_step_iff`), and there the answers swap. The tapes that arrive at ⊥ of `ℕ → Bool` under the shift
  are the eventually-`false` ones (`arrives_shift_bot_iff`).
- § III. Reading `false` at every position of a set `S` confirms that tape iff `S` is every position
  (`false_on_imp_bot_iff`, `dependsOn_eq_bot_iff`). The other answer, "not that tape", is settled by one position
  that reads `true`. A single bit, `slotRun` (`ZeroParadox/Information/CrossingTrials.lean`), records whether a `true`
  has been read: `false` at every `n` iff the tape is ⊥ of `ℕ → Bool` (`forall_slotRun_eq_false_iff`), and `false` at
  one `n` settles nothing. What has no bound is the positions read, not the bit carried.
- § IV. After a map `F` on states, every visible step out of `c` stays at `c` iff every step out of the fibre over `c`
  stays in the fibre (`map_absorbing_iff`). That counts a point with no step; `map_selfOnlyAt_iff` asks for a
  self-step as well. On the history tree with a letter (`ZeroParadox/Order/HistoryTree.lean`): with the whole word
  kept, no word steps to itself only; with only the contents kept, the empty contents still step elsewhere
  (`replay_empty_leaves_both`), though a returned word has the contents of the start (`dp2_tree`); with nothing kept,
  the one point left steps to itself only.

`Statement:` INVERSION. Reversing a motion exchanges "nothing leaves" and "nothing else arrives" at every point
(`Motion.reverse_reverse`). Which of the two a tape has is relative to the step.

`Reading:` a state reached by erasure cannot certify its own past: where another point is also sent to `c`, being at
`c` does not say which one came before. This is about one step back, with the map known. Where the fibre is
`{c}`, the state one step back is certified. The all-`false` tape is the "dead zero" of `ZeroParadox/Category/LawvereTwoAdic.lean`, the tape with an
infinite number of zeros; it is dead for the shift, and not for the step that writes `true` in front.

## Controls

- The shift leaves every constant tape alone, the all-`true` tape ⊤ of `ℕ → Bool` included, with the same two answers.
  Forgetting does not single out ⊥.
- Writing `false` in front keeps ⊥ of `ℕ → Bool`; writing `true` leaves it.
- A known rule replaces reading: a tape known to be constant is settled by position 0.
- On `Unit`, and for the identity map, both properties hold. With an alphabet of one letter no position has to be read.
- With no letter, the history tree has no step, so after forgetting everything the one point has no step at all.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Prior art

Searched 2026-12-26. A null result says nothing about what exists.

- Logical irreversibility. R. Landauer, "Irreversibility and heat generation in the computing process", IBM J. Res.
  Dev. 5 (1961), § 3, p. 186: a device is logically irreversible if its output does not determine its inputs; erasure is
  his example, and keeping extra information restores reversibility. C. H. Bennett, "Logical reversibility of
  computation", IBM J. Res. Dev. 17 (1973), introduction: erasure leaves a state whose immediate predecessor is
  ambiguous, and a history tape makes it determined. Both speak of a whole device or transition function; § I is about the
  fibre over one fixed point.
- § IV. E. M. Clarke, O. Grumberg and D. E. Long, "Model checking and abstraction", ACM TOPLAS 16 (1994), Definition 3.3,
  p. 1519: the minimal abstraction, where two abstract states are joined by a step iff some concrete states over them
  are. That is Mathlib's `Relation.Map`. For quotients whose steps respect the classes, the criterion is
  `quot_selfOnlyAt_mk_iff` (`ZeroParadox/Die.lean`).
- § III for `n` bits is certificate complexity of OR. H. Buhrman and R. de Wolf, "Complexity measures and decision tree
  complexity: a survey", § 4.1: one variable set to 1 is a certificate, and the all-zero input needs all `n`. In Lean:
  `TauCeti.certComplexity_orFn`. Here the positions are ℕ and `S` is any set. For a `Bool`-valued test and a list of
  positions: `not_supports_fires_once` (`ZeroParadox/Category/ChoiceSymmetry.lean`).
- Deciding between the two answers is LPO. V. Brattka and G. Gherardi, arXiv:0905.4679, Definition 6.1, p. 19, treat it
  as a discontinuous map on sequences of natural numbers, asking whether some term is 0; here the question is whether
  some digit is `true`. In this corpus: `ZeroParadox/Category/LawvereTaboo.lean` § V, and
  `no_continuous_test_fires_once` (`ZeroParadox/Information/CrossingTrials.lean`).
- § II is standard symbolic dynamics. V. Salo, arXiv:1905.06093, Definition 2, p. 2: a point is mortal if some iterate
  sends it to 0. D. Lecomte, arXiv:2307.00851, Proposition 10.2, p. 50: the fixed points of the shift are the constant
  sequences. In Lean, in Tau Ceti: `lp.leftShift_pow_apply_eq_zero_iff`, the `m`-th power of the left shift on `ℓ^p`
  sends `f` to 0 iff `f` vanishes from `m` on; `TauCeti.periodicSequencesAddSubmonoid.shift_eq_self_iff`, the shift
  fixes exactly the constant sequences among the periodic ones.
- Not located as of 2026-12-26: a source that pairs "absorbing" with "no other predecessor" at one point; the closed-fibre
  criterion of § IV as a statement; and § III for an arbitrary set of positions in ℕ. Searched as follows: this
  corpus; Mathlib, with `exact?`; theoremsearch; LeanExplore; GitHub code search for Lean, Agda, Rocq and Isabelle; pinned
  public repositories; the set.mm and iset.mm databases of Metamath; Reservoir; the open web; and citation lists in
  OpenAlex.

The Tau Ceti sources were read, not built.

Not proved here: anything about how likely a tape is to arrive (`ZeroParadox/Information/StartBit.lean` has two measures),
or about more than one step back.
