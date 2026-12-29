# ForgetConfirm: one role read along the step and against it, at the all-`false` tape

Ride-along companion to `ZeroParadox/Information/ForgetConfirm.lean`.
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLVII and `ZeroParadox/BottomCannotBe.lean`.

## What is proved

Most of these are one-line facts, stated because the two directions belong side by side.

- § I. `Motion.SelfOnlyAt c` says that `c` steps to itself and every step out of `c` stays there. In the reversed
  motion it says that `c` steps to itself and every step into `c` came from `c`. For the step of a map `g` that is: the
  fibre over `c` is `{c}` (`reverse_selfOnlyAt_ofFun_iff`), with no need for `g` to be one-to-one. The standard name is a
  completely (or totally) invariant singleton, and it gives `g c = c`, the role along the step, as well. At a fixed point
  the role in the reversed motion fails iff some other point is sent to `c`
  (`not_reverse_selfOnlyAt_ofFun_iff`), and for any motion with a self-step at `c`, iff some other point steps to `c`
  (`not_reverse_selfOnlyAt_iff`). Among motions with a self-step all
  four combinations occur (the identity map has both; the other three are `example`s on `Bool`); those where the role
  along the step fails need a relation. An isomorphism of motions (`Motion.StrictIso`) keeps the role in both directions
  (`strictIso_selfOnlyAt_iff`). At a least or a greatest point of a partial order, "reached only from itself" is a fixed
  point that no other point lands on: `floor_reachedOnlyFromItself_iff` and its dual, `ZeroParadox/Givens.lean` § VII.
- § II. Under the shift, which drops the first digit, ⊥ of `ℕ → Bool`, the all-`false` tape, steps to itself only, and
  in the reversed motion it does not (`shift_bot_selfOnly_not_reverse`). The reversed step writes a digit, either one,
  in front (`reverse_shift_step_iff`), so there every tape steps elsewhere (`reverse_shift_leavesAt`). The tapes that
  arrive at ⊥ of `ℕ → Bool` under the shift are the eventually-`false` ones (`arrives_shift_bot_iff`).
  Exchanging the two digits at every position commutes with the shift, so it is an isomorphism of that motion with itself
  (`complementIso`), and it exchanges ⊥ and ⊤ of `ℕ → Bool`. Those two are the only tapes that step to themselves only
  (`shift_selfOnlyAt_iff`), and they have the same roles, along the step and against it. The exchange is not free
  everywhere: a coin with `p ≠ 1/2` is changed by it (`map_complement_trials` and the `example`s after it,
  `ZeroParadox/Information/EnsembleTape.lean`), and so is the record `slotRun` of § III, which looks for `true`.
- § III. In a product of types with at least two elements each, agreeing with a point `c` on a set `S` of coordinates
  confirms `c` iff `S` is every coordinate (`agree_on_imp_eq_iff`, `dependsOn_eq_iff`). With no condition on the types
  it does iff every coordinate outside `S` has at most one possible value (`agree_on_imp_eq_iff_subsingleton`,
  `dependsOn_eq_iff_subsingleton`). So `false` on `S` confirms ⊥ of
  `ℕ → Bool` iff `S` is every position, and no finite `S` does. The other answer, "not that tape", is settled by one
  position that reads `true`. A single bit, `slotRun` (`ZeroParadox/Information/CrossingTrials.lean`), records whether a
  `true` has been read; its next value needs only itself and the digit just read (`slotRun_succ`). It is `false` at `n`
  iff every digit before `n` is `false` (`slotRun_eq_false_iff`), which leaves open whether the tape is ⊥ of
  `ℕ → Bool`; it is `false` at every `n` iff the tape is (`forall_slotRun_eq_false_iff`).
- § IV. After a map `F` on states the steps are those of the image relation, Mathlib's `Relation.Map`: `c` steps to `d`
  iff some state over `c` steps to some state over `d`. Every such step out of `c` stays at `c` iff every step out of the
  fibre over `c` stays in the fibre (`map_absorbing_iff`). That counts a point with no step; `map_selfOnlyAt_iff` asks for a
  self-step as well. In the history tree used here (`ZeroParadox/Order/HistoryTree.lean`) a word is a list of letters
  and truncation entries, and its contents are the letters left (`replay`). With the whole word kept, no word steps to itself
  only. With only the contents kept, and at least one letter, no contents does either, along the step or against it
  (`replay_leaves_both`), though a letter and then a truncation to length 0 give the contents of the start (an
  `example`; `dp2_tree` is the case of `Unit`). With nothing kept, the one point left steps to itself only.
- § IV, for the classes of a normal subgroup `H` of an additive group and the step of an additive map `f`. `f` gives a map on the classes iff it
  sends `H` into `H` (`descends_iff_le_comap`). When it does not, the step on classes has more than one value: the class of `H` steps to itself (an
  `example`) and also to another class (`zero_class_leaves_iff`). For the closed unit ball of `ℚ_[p]` and times `c` that is the case `1 < ‖c‖` (an `example`).

`Statement:` INVERSION. Write "nothing leaves `c`" for `Motion.SelfOnlyAt c`, and "nothing else arrives at `c`" for the
same in the reversed motion; both include the step from `c` to itself. Reversing a motion exchanges the two at every
point, by definition. Which of them a tape has is relative to the step.

`Reading:` a state reached by erasure cannot certify its own past: where another point is also sent to `c`, being at
`c` does not say which one came before. This is about one step back, with the map known. Where the fibre is
`{c}`, the state one step back is certified. The all-`false` tape, every digit `false`, is the "dead zero" of
`ZeroParadox/Category/LawvereTwoAdic.lean`; it is dead for the shift, and not for the step that writes `true` in front.

## Controls

- The shift leaves every constant tape alone, the all-`true` tape ⊤ of `ℕ → Bool` included, so the shift does not
  single out ⊥ of `ℕ → Bool`. `Reading:` exchanging the digits is the reason (`complementIso`).
- Writing `false` in front keeps ⊥ of `ℕ → Bool`; writing `true` leaves it.
- A known rule replaces reading: a tape known to be constant is settled by position 0.
- On `Unit`, for a motion with a self-step, and for the identity map, the role holds in both directions. With one
  possible digit no position has to be read.
- With no letter, the same history tree still steps, by its truncation entries, and the empty contents step to
  themselves only: `replay_leaves_both` needs its letter.

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Prior art

Searched 2026-12-26. A null result says nothing about what exists.

- § I is the standard notion of a completely invariant set, at a singleton. J. E. Fornæss, "Introduction to complex dynamics in
  one dimension", arXiv:1605.09562, p. 6: Definition 1.10 asks that image and preimage both equal the set, and Lemma 1.11 gets it from
  the preimage alone, there for a polynomial. A. Levy, "The Semistable Reduction Problem for the Space of Morphisms on
  ℙⁿ", arXiv:1104.4517, Definition 3.2, p. 8, calls such a point a totally invariant fixed point; G. Levin,
  "Polynomial-like dynamics of analytic maps", arXiv:2508.17308, Example 1.3, p. 4, a completely invariant singleton;
  K. Thomsen, "The C*-algebra of the exponential function", arXiv:1109.5031, p. 4, uses the set of points whose preimage
  is the point itself.
- Logical irreversibility. R. Landauer, "Irreversibility and heat generation in the computing process", IBM J. Res.
  Dev. 5 (1961), § 3, p. 186: a device is logically irreversible if its output does not determine its inputs; erasure is
  his example, and keeping extra information restores reversibility. C. H. Bennett, "Logical reversibility of
  computation", IBM J. Res. Dev. 17 (1973), introduction: erasure leaves a state whose immediate predecessor is
  ambiguous, and a history tape makes it determined. Landauer's definition is about a whole device; Bennett's sentence is
  about one state, as § I is.
- § IV. E. M. Clarke, O. Grumberg and D. E. Long, "Model checking and abstraction", ACM TOPLAS 16 (1994), Definition 3.3,
  p. 1519: the minimal abstraction, where two abstract states are joined by a step iff some concrete states over them
  are. That is Mathlib's `Relation.Map`. For quotients whose steps respect the classes, the criterion is
  `quot_selfOnlyAt_mk_iff` (`ZeroParadox/Die.lean`). `descends_iff_le_comap` is standard: `f` keeps `H` inside itself, and Mathlib's
  `QuotientAddGroup.map` is the induced map.
- § III for `n` bits is certificate complexity of OR. H. Buhrman and R. de Wolf, "Complexity measures and decision tree
  complexity: a survey", Theoret. Comput. Sci. 288 (2002), 21–43, § 4.1 (read in the preprint): one variable
  set to 1 is a certificate, and the all-zero input needs all `n`. There too `S` is any set of variables; here the
  index set is any type, each coordinate has its own type, and the point is any `c`. In Lean: `TauCeti.certComplexity_orFn` (TauCetiProject/TauCeti at commit
  `0670fb52`, `TauCeti/Combinatorics/DecisionTree/FullSensitivity.lean`). Nearest located for any index type:
  `Bondarenko2022.dependsOn_mem_cont_iff` (linglib-community/linglib at commit `094d2b14`,
  `Studies/Bondarenko2022.lean`, with `Set.DependsOn` from `Linglib/Core/Logic/Function/DependsOn.lean`). It is
  `dependsOn_eq_iff` for two-valued coordinates, at any point: "is this set the given one?" depends only on which
  members of `s` it has iff `s` is the whole type. For a separate type at each coordinate, with no condition on the types:
  `dependsOn_iff_varying_subset` (zariuq/MeTTapedia at commit `c25804cf`,
  `lean/mettapedia/Mettapedia/GSLT/Core/CoordinateSupport.lean`). If a reading takes equal values at two points exactly
  when they agree on a set `keys` of coordinates, it depends only on `seen` iff `seen` contains every coordinate in `keys`
  at which some two points differ. § III has the same condition on the coordinates for another reading: the test "is this point
  `c`?", for one `c`, which in general does not separate points that way. For any reading, with a separate type at each coordinate and a
  finite index type: `Function.dependsOn_iff_essentialCoords_subset` (google-deepmind/formal-papers at commit `73c76b4b`,
  `PaperLib/Probability/Independence/ProductCoords.lean`). A reading depends only on `s` iff `s` contains every coordinate
  whose change alone can change it. For the test "is this point `c`?" those are the coordinates with at least two
  values, so it gives the finite case of `dependsOn_eq_iff_subsingleton`. For a `Bool`-valued test and a list of positions: `not_supports_fires_once`
  (`ZeroParadox/Category/ChoiceSymmetry.lean`).
- Deciding, for every tape, "⊥ of `ℕ → Bool` or not" is WLPO; "`true` somewhere or `false` everywhere" is LPO
  (`ZeroParadox/Category/LawvereTaboo.lean` § V). V. Brattka and G. Gherardi, "Weihrauch degrees, omniscience principles
  and weak computability", arXiv:0905.4679, Definition 6.1, p. 19, treat LPO as a discontinuous map on sequences of
  natural numbers, asking whether some term is 0. In this corpus: `no_continuous_test_fires_once`
  (`ZeroParadox/Information/CrossingTrials.lean`).
- § II is standard symbolic dynamics. V. Salo, "Trees are nilrigid", arXiv:1905.06093, Definition 2, p. 2: a point is
  mortal if some iterate sends it to 0. D. Lecomte, "Continuous 2-colorings and topological dynamics",
  arXiv:2307.00851, Proposition 10.2, p. 50: the fixed points of the shift are the constant sequences, written and proved
  there for sequences indexed by ℤ. In Lean, in TauCetiProject/TauCeti: `lp.leftShift_pow_apply_eq_zero_iff` (commit
  `3ce8edf4`, `TauCeti/Analysis/Normed/Lp/Shift.lean`), the `m`-th power of the left shift on `ℓ^p` sends `f` to 0 iff `f`
  vanishes from `m` on; `TauCeti.periodicSequencesAddSubmonoid.shift_eq_self_iff` (commit `0670fb52`,
  `TauCeti/Algebra/Algebra/PeriodicSequences.lean`), the shift fixes exactly the constant sequences among the periodic
  ones. Homeomorphisms that commute with the shift are its automorphisms: D. Calegari, "Sausages and butcher paper",
  arXiv:2105.11265, § 10.2, p. 38, for right-infinite words on `d` letters; exchanging the digits is one, for `d = 2`.
- Not located as of 2026-12-26: the pairing of § I for a general relation, and § III as stated, for the test "is this point
  `c`?" with any index type and a separate type at each coordinate. Searched as follows: Mathlib, with `exact?`; LeanExplore; theoremsearch; GitHub code search for
  Lean; pinned public repositories; for § III also GitHub code search for Agda, Rocq and Isabelle, and the set.mm and
  iset.mm databases of Metamath. Also not located: `map_absorbing_iff` (§ IV) as a statement, searched in all of those
  places, in this corpus, in Reservoir, on the open web, and in citation lists in OpenAlex.

The Lean sources outside this repository and Mathlib were read, not built.

Not proved here: anything about how likely a tape is to arrive (`ZeroParadox/Information/StartBit.lean` has two families of
measures: constant coins and fading coins).
