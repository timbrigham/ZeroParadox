# Crossing trials, § IV–IX: from almost surely to one run, from one firing to a state sequence, and why a finite reading can confirm a firing (`isOpen_fires_once`) and never refute one

Ride-along for `ZeroParadox/Information/CrossingTrials.lean`. The Lean file holds the declarations, the
Engineer's Take and the per-declaration glosses; this file holds the prior art, the open items and the
two-chart reading for § IV–VII and for fence 2 of the Lean header (`Reading:` CARRIER, § Two charts below), and the conditionals of § VIII and § IX below.

## What the sections establish, as conditionals

- § IV. If `0 < p ≤ 1`, some tape fires infinitely often (`exists_fires_io`). Not every tape fires even
  once (the `example` after it, the all-`false` tape). Measure one buys an existential, never a universal.
- § V. If `0 < p ≤ 1`, the tapes silent from stage `N` on (`silentFrom N`) are the intersection of zero
  blocks whose measures are at most `2⁻ᵐ` (`trials_zeroBlock_le`, `silentFrom_eq_iInter`); a tape fails
  to fire infinitely often iff it is silent from some `N` (`not_mem_limsup_fires_iff`).
- § VI. If `0 < p ≤ 1`, a class `𝒯` of tests contains every zero-block test for `trials p hp`, and the
  tape `w` avoids `𝒯`, then `w` fires infinitely often (`fires_io_of_avoids`). The avoidance is the
  hypothesis `htyp` on one tape. For `𝒯` the zero-block tests it is weak: the all-`true` tape, a
  constant tape, meets it at every `p ≤ 1` (the third `example`); for `p < 1` it is not Martin-Löf
  randomness, which implies it at every `p ≤ 1`, one way (`zeroBlockTypical_of_MLRandom`,
  `ZeroParadox/Information/TwoRequirements.lean`), and at `p = 1/2` it does not give Kurtz randomness either,
  since the all-`true` tape is computable (Kurtz and Reimann–Slaman entries below). One way: the squares tape
  fires infinitely often (the first `example`), and for every `0 < p ≤ 1` and every such `𝒯` it does
  not avoid `𝒯` (`squaresTape_not_avoids`; the first `example` is the case `p = 1/2`); at `p = 1/2`
  the all-`true` tape fires infinitely often and lies in every one block, each of measure at most
  `2⁻ᵐ` (the second `example`), so it does not avoid a class that also holds those one-block tests.
- § VII. In `slotMotion`, `false` steps elsewhere and to itself (`slotMotion_leavesAt_false`); `true`
  steps to itself only (`slotMotion_selfOnlyAt_true`). Every tape drives a run (`slotRun_isRun`). Along
  a one-to-one lax map, stepping elsewhere carries to the image (`Motion.LaxHom.leavesAt`, in
  `ZeroParadox/Die.lean`), with no tape and no measure. `slotRun_image_departs_of_avoids` gives an image
  run that leaves its start for a tape meeting § VI's hypotheses. Those hypotheses are sufficient, not
  necessary: any tape that fires once gives such a run (`slotRun_crosses_iff`; the `example` after the
  theorem), and the squares tape gives one while failing them at every `0 < p ≤ 1` (the second
  `example`, from `squaresTape_not_avoids`). `Reading:` what § VI adds is a guarantee stated through
  test sets, naming no stage at which the tape fires. The all-`false` tape drives a run that never leaves `false` (the
  closing `example`).
- § VIII. If a tape fires at some stage (`hw`) and `φ : Bool → L`, `L` a `ZPSemilattice`, sends
  `false` to ⊥ of `L` and `true` to a point other than ⊥ of `L`, then `φ` applied to the run with the
  stages before the first firing dropped is a state sequence meeting `t_snap_given`'s `hcc1` and
  `hocc` (`t_snap_of_fires_once`). It steps once, at index 1, and stays, so it is not an
  `IsStrictStateSequence` (the file's last `example`). If `0 < p ≤ 1`, the tapes that fired at least
  once have `trials p hp` measure one (`trials_fires_once`), and § VI's hypotheses give `hw`
  (`t_snap_of_avoids`). `Reading:` `hw` is occurrence in its slot chart, as one
  hypothesis on the realized tape (both charts: the DA-1 row of `CLAIMS.md`).
- § IX. Topology: the product (Cantor) topology on `ℕ → Bool`, `Bool` discrete; ⊥ of `ℕ → Bool`
  (pointwise order) is the all-`false` tape. If a test `f : (ℕ → Bool) → Bool` is continuous, one
  prefix length `N`, the same for every tape, fixes its value (`prefixDetermined_of_continuous`, by
  compactness of `ℕ → Bool`); if one such `N` exists, `f` is continuous
  (`continuous_of_prefixDetermined`). With the flips of coordinates acting by precomposition, `f` is
  continuous iff a list of `ℕ × Bool` supports it (`continuous_iff_exists_list_supports`, through
  `supports_iff_dependsOn`, `ZeroParadox/Category/ChoiceSymmetry.lean` § III). The tapes that fired at least once form an open set
  (`isOpen_fires_once`); its complement, the tapes that never fire, is closed and not open (a CONTROL
  `example`). If `f w = true` exactly when `w` has a `true`, `f` is not continuous at ⊥ of `ℕ → Bool`
  (`not_continuousAt_bot_of_decides_fires_once`), so no continuous test decides firing on every tape
  (`no_continuous_test_fires_once`). Controls: `w ↦ w 0` is continuous (fired at stage 0 is read off one
  bit); classically a Boolean function on `ℕ → Bool` that is not continuous exists, so § IX is about
  continuity, not definability; on `ℕ → ℕ` (Baire space) `w ↦ (w (w 0) = 0)` is continuous with no
  single prefix length for every tape, so the uniform `N` is not a consequence of continuity alone.
  Direction: fixed by one finite prefix length ⇔ continuous (both proved); computable ⇒ continuous
  (cited below, not proved). A Type-2 machine is Weihrauch's machine model for computing on infinite tapes;
  the proof of his Theorem 2.2.3 (p. 30) rests on its reading only a finite prefix of each infinite
  input tape before it halts or produces each finite piece of output (its definition, § 2.1, was not retrieved here). `Reading:` (cited, not
  claimed) since every computable function on these tapes is continuous (Weihrauch, Thm 2.2.3, p. 30,
  read with a Boolean answer as a one-letter word of Σ*), no Type-2 machine computes a total test
  deciding firing. Asking that every tape be decided, as a proposition rather than by a Boolean
  function, is `LPO` (`ZeroParadox/Category/LawvereTaboo.lean` § V); the split `LPO ↔ WLPO ∧ MP` at
  ⊥ of `ℕ → Bool` is the `example` in `ZeroParadox/Category/ChoiceCannotBe.lean` § II. `Reading:`
  `hw` in `t_snap_of_fires_once` is one tape's instance of the predicate that no continuous test
  decides uniformly over all tapes: at a tape that has fired, a finite prefix settles it
  (`isOpen_fires_once`); at ⊥ of `ℕ → Bool`, no finite prefix does
  (`not_continuousAt_bot_of_decides_fires_once`). Occurrence in its slot chart is a bit that
  a finite reading can confirm and never refute.
  Footprints: every § IX declaration measures `[propext, Classical.choice, Quot.sound]`, and so does
  `ContinuousTestStatement`, the bare proposition that some test on `ℕ → Bool` is continuous
  (STATEMENT-CARRIED, `ZeroParadox/Category/ChoiceCannotBe.md`), and `ContinuousIffSupportsStatement`,
  the statement control of `continuous_iff_exists_list_supports`; Mathlib's `instTopologicalSpaceBool`
  and `Pi.topologicalSpace`, printed beside them, each measure the same triple.
  `ContinuousTestStatement` is the statement control for § IX as a whole; of the § IX theorems, only
  `continuous_iff_exists_list_supports` also has a control of its own statement in the Lean file.
  `t_snap_of_fires_once` itself measures `[propext, Quot.sound]`.

## Prior art

- **Effective second Borel–Cantelli lemma.** G. Davie, "The Borel-Cantelli lemmas, probability laws and
  Kolmogorov complexity", Ann. Probab. 29(4) (2001) 1426–1434. Davie's text was not retrieved; it is cited
  as restated in P. Potgieter, arXiv:1612.09492v1, p. 2, Lemma 1.1, attributed there to [2] = Davie
  (reference list, p. 13): for "a uniform sequence of Σ⁰₁ sets" {A_k}, "(ii) If the events {A_k} are
  pairwise independent and ∑_k λ(A_k) = ∞, then A_k must occur infinitely often for each α ∈ KC", with λ
  the Lebesgue (fair-coin) measure and KC the Kolmogorov–Chaitin complex sequences (p. 1: prefixes
  incompressible up to a constant, `∃k ∀n K(α(n)) ≥ n − k`). With `K` prefix-free complexity, these are
  exactly the Martin-Löf random sequences (Levin–Schnorr: Franklin and Porter, arXiv:2004.02851, p. 16,
  Theorem 2.5); Potgieter's p. 1 does not say whether its `K` is prefix-free. § VI has the shape of
  (ii) for the events `fires n`, with two differences: the measure is Bernoulli(`p`) for any
  `0 < p ≤ 1`, computable or not, and the hypothesis is avoidance of a parameter class `𝒯` holding the
  zero-block tests. At `p = 1/2` the weakest such hypothesis (`𝒯` the zero-block tests) is implied
  by Martin-Löf randomness (`zeroBlockTypical_of_MLRandom`, at every `p ≤ 1`, one way), and
  `trials (1/2)` is the library's fair-coin measure (`trials_eq_bernoulliMeasure`); a larger `𝒯` can make the hypothesis stronger (no tape avoids the class of all families).
  The credit runs from Davie to here.
- **Computable non-atoms are not random.** J. Reimann and T. Slaman, "Measures and their random reals",
  arXiv:0802.2705, p. 9, Theorem 4.4, (i) ⇒ (ii): a computable sequence that is not an atom of a
  probability measure `µ` is not `µ`-random (Martin-Löf randomness relative to a representation of `µ`).
  `squaresTape_not_avoids` has that shape at Bernoulli(`p`), where the squares tape is not an atom for
  any `0 < p ≤ 1`; its test is a zero-block test needing only the integer `K`, and every zero-block
  test is a Martin-Löf test (`zeroBlockTest_isMLTest`); their representation-relative tests are not
  compared here. The credit runs from
  Reimann and Slaman to here.
- **Kurtz null tests.** J. Franklin and C. Porter, "Key developments in algorithmic randomness",
  arXiv:2004.02851, p. 32, Definition 4.24 (citing Wang): "A Kurtz null test is a Martin-Löf test ⟨V_i⟩
  such that for some computable function f : ω → (2^{<ω})^{<ω}, V_n = [f(n)] for all n"; p. 33, Theorem
  4.26 (credited there to Wang and to Downey, Griffiths and Reid): a sequence is Kurtz random iff it
  passes all Kurtz null tests. Each level of a `ZeroBlockTest` is a finite union of cylinders, chosen
  by a primitive recursive index, so at `p = 1/2` a zero-block test has the shape of a Kurtz null test
  (open item 1; the Martin-Löf half is `zeroBlockTest_isMLTest`).
- **Kurtz randomness in Lean.** C. Freer, `algorithmic-randomness`
  (github.com/cameronfreer/algorithmic-randomness, commit `863da3d`,
  `AlgorithmicRandomness/Randomness/Kurtz.lean`, retrieved 2026-11-01): `IsKurtzRandom x := ∀ T :
  ComputableTree, fairCoin T.paths = 0 → x ∉ T.paths`, with `IsMartinLofRandom.isKurtzRandom` and
  `ComputableCantorPoint.not_isKurtzRandom`. Fair-coin measure only.
- **Martin-Löf randomness in Lean.** A. Milovanov, `kolmogorov-complexity-lean`
  (github.com/AlexeyMilovanov/kolmogorov-complexity-lean, commit `7e71116`, the pin
  `ZeroParadox/Information/BrudnoBridge.lean` imports; first retrieved at `28da513`, 2026-11-01,
  `KolmogorovMathlib/AlgorithmicRandomness/MartinLof.lean`):
  `IsMartinLofTest μ U := IsUniformlyEffectiveOpen U ∧ ∀ n, μ (U n) ≤ dyadicValue 1 n`, "a uniformly
  effective open sequence of sets whose measures decrease as `2⁻ⁿ`"; `IsMartinLofRandom μ w := ∀ U,
  IsMartinLofTest μ U → w ∉ ⋂ n, U n`. `AvoidsTests` has the shape of `IsMartinLofRandom` with the test
  class left as a parameter. The same library's `EffectiveSLLNBernoulli.lean` states
  `tendsto_freqOne_of_isMartinLofRandom_bernoulli'` ("SUV Theorem 34"): for `p ≤ 1` with
  `IsComputableReal (p : ℝ)` and `x` Martin-Löf random for its `bernoulliMeasure p hp`, the frequency of
  ones in `x` tends to `p`; for `p > 0` that gives infinitely many ones. Its hypothesis needs a
  computable `p`, which § VI does not. Martin-Löf randomness for `trials p hp` meets § VI's `htyp` for
  `𝒯` = the zero-block tests at every `p ≤ 1`, one way (`zeroBlockTypical_of_MLRandom`). Its
  `bernoulliMeasure` is `trials` (`trials_eq_bernoulliMeasure`), and his `IsMartinLofRandom` and
  `MLRandom` agree at every measure (`isMartinLofRandom_of_MLRandom`, `MLRandom_of_isMartinLofRandom`;
  all three in `ZeroParadox/Information/BrudnoBridge.lean`). For the uniform measure, his
  `bernoulliMeasure (1/2)`, the same library has
  `exists_isMartinLofRandom_uniform` (a Martin-Löf random sequence exists, `EffectiveLaws.lean`) and
  `isEffectivelyNull_singleton_of_computable` (no computable sequence is, `EffectiveNull.lean`); through
  those theorems the first gives a Martin-Löf random tape meeting `htyp` at `p = 1/2` for `𝒯` = the
  zero-block tests. The all-`true` tape meets that `htyp` too, at every `p ≤ 1` (§ VI's third
  `example`), so that hypothesis is weak and Martin-Löf randomness is the stronger property.
  `ZeroParadox/Information/BrudnoBridge.lean` imports Milovanov's library; `ZeroParadox/Information/CrossingTrials.lean` imports neither.
- **Mathlib.** The pin was searched 2026-11-01 for `Martin-L`, `MartinLof`, `algorithmic(ally)? random`,
  `Kurtz` (case-insensitive, `.lake/packages/mathlib/Mathlib`): zero matches. Not located as of
  2026-11-01, searched as stated. theoremsearch, four phrasings (Kurtz null test; Martin-Löf random for
  Bernoulli `p > 0` has infinitely many ones; a formal-only phrasing; effective Borel–Cantelli), found the
  Franklin–Porter and Potgieter passages above; LeanExplore, two phrasings, returned no randomness
  declaration (an uninformative null).
- **§ IX: computable implies continuous on Cantor space.** K. Weihrauch, *Computable Analysis: An
  Introduction* (Springer 2000), p. 30, Theorem 2.2.3 (computable ⇒ continuous): "Every computable
  string function f :⊆ Y₁ × … × Y_k → Y₀ is continuous", each Yᵢ being Σ* or Σ^ω with the Cantor
  topology on Σ^ω (Def. 2.2.2, p. 29). Not formalized here. p. 32, Theorem 2.2.6: (1) "A subset
  X ⊆ Σ^ω is clopen, iff it is decidable, iff X = AΣ^ω for some finite set A ⊆ Σ*"; (2) "A (total)
  function f : Σ^ω → Σ* is continuous, iff it is computable, iff" it is a finite prefix-free table, by
  compactness. `prefixDetermined_of_continuous` has the shape of (2)'s continuous-to-table direction
  with Σ = Bool and one-letter outputs, with one prefix length in place of a prefix-free table. p. 32,
  Exercises 2.2.2–2.2.3: "Show that the characteristic function of the set {0^ω} ⊆ Σ^ω is not
  continuous (Example 2.1.4.6)", "Show that Σ^ω \ {0^ω} is open but not closed"; at Σ = {0, 1} with 0
  read as `false`, {0^ω} is {⊥ of `ℕ → Bool`} and Σ^ω \ {0^ω} is the set of tapes that fired.
  `not_continuousAt_bot_of_decides_fires_once` has the shape of Exercise 2.2.2, for the negated
  characteristic function and stated pointwise at ⊥ of `ℕ → Bool`; `isOpen_fires_once` with the
  never-fired CONTROL `example` has the shape of Exercise 2.2.3. The credit runs from Weihrauch to here.
- **Mathlib, for § IX.** Used: `PiNat.cylinder`, `PiNat.isTopologicalBasis_cylinders`,
  `PiNat.isOpen_cylinder`, `PiNat.mem_cylinder_iff_eq`, `PiNat.self_mem_cylinder`
  (`Mathlib/Topology/MetricSpace/PiNat.lean`). Neighbours: `continuous_boolIndicator_iff_isClopen`
  (`Mathlib/Topology/Clopen.lean`), a set's Boolean indicator is continuous iff the set is clopen, the
  general form of `no_continuous_test_fires_once` given that the fired set is not clopen (Weihrauch's
  Theorem 2.2.6(1) is the decidable-iff-clopen counterpart); `Profinite.exists_locallyConstant`
  (`Mathlib/Topology/Category/Profinite/CofilteredLimit.lean`), a locally constant function on a
  cofiltered limit of profinite spaces factors through one stage, which Mathlib instantiates on closed
  subsets of `I → Bool` as `Profinite.NobelingProof.fin_comap_jointlySurjective` for a linearly
  ordered `I` (`Mathlib/Topology/Category/Profinite/Nobeling/Span.lean`, `ℤ`-valued, through a finite
  set of coordinates), a Mathlib form near `prefixDetermined_of_continuous`, which uses one prefix
  length instead. Closer, for `continuous_iff_exists_list_supports` and the § IX prefix form, and
  read 2026-12-19 (cited in full, with that day's search for the flip-action form, in
  `ZeroParadox/Category/ChoiceSymmetry.md`, prior art for § III):
  TauCeti's `IsLocallyConstant.exists_finset_dependsOn` (TauCetiProject/TauCeti at commit
  `e9109a66`), a locally constant function on a compact product depends on finitely many
  coordinates; formal-papers' `TopologicalSpace.exists_finite_support_of_isClopen`
  (google-deepmind/formal-papers at commit `6fbdced1`), clopen sets in a product of compact spaces
  have finite coordinate support; TauCeti's Cantor-space descent `example` (commit `0e9d92a3`),
  whose complement-of-a-point conjunct at ⊥ of `ℕ → Bool` is the dependence form of "fired at least
  once" having no finite support, over Mathlib's `Profinite.indexCone_isLimit`; and on paper
  J. M. Swart, arXiv:1703.10007v5, Lemma 2.30, p. 45, for finite `S`, `T` and countable `Λ` a map
  `S^Λ → T` is continuous iff finitely many coordinates are relevant and it depends only on them
  (J. N. Latz and J. M. Swart, arXiv:2209.06017v1, Lemma 7, p. 10, state it for finite discrete `L`,
  `V` and cite [Swa22, Lemma 4.13], an earlier version of the same notes). The credit runs from each
  to here; what is ours is the flip action and `MulAction.Supports` form. The prefix form, a
  `DependsOn` form and `¬ IsClopen` of the fired set were not located as of 2026-11-03, searched as
  follows: `exact?` on each (no hit, an uninformative null); LeanExplore, three phrasings (continuous map from Cantor
  space depends on a finite prefix; locally constant map on a compact product factors through finitely
  many coordinates; clopen subsets of Cantor space as finite unions of cylinders), which returned
  `Profinite.exists_locallyConstant` and `TopologicalSpace.Clopens.surjective_finset_sup_prod`
  (`Mathlib/Topology/ClopenBox.lean`, binary products only). Computability on tapes: Mathlib's
  `Computable` takes `Primcodable` types and `ℕ → Bool` has none (the first § IX `example`); the nearest
  Mathlib notion, `RecursiveIn` / `ComputableIn` (`Mathlib/Computability/RecursiveIn.lean`), is
  computability relative to a fixed oracle set, still between `Primcodable` types, not a machine taking
  a tape as input. A case-sensitive grep of the pinned `Mathlib/` for `Weihrauch`, `Type-2`, the word
  `TTE`, `computable analysis`, `represented space` and `oracle machine` returned no match, and
  LeanExplore (one phrasing, type-two computability) returned only `Computable` on `Primcodable` types.

## What remains open (2026-11-01)

1. **Zero-block tests and Kurtz null tests.** That every `ZeroBlockTest` at `p = 1/2` is a Kurtz null
   test is read off the definitions above and is not proved in Lean here. The Martin-Löf half is
   proved: every zero-block test is an `MLTest` (`zeroBlockTest_isMLTest`), so Martin-Löf randomness
   for `trials p hp` implies zero-block typicality at every `p ≤ 1`, one way
   (`zeroBlockTypical_of_MLRandom`, `ZeroParadox/Information/TwoRequirements.lean`); `trials (1/2)` is
   the fair-coin measure (`trials_eq_bernoulliMeasure`), and `MLRandom` agrees with the library's
   `IsMartinLofRandom` (`MLRandom_of_isMartinLofRandom`, `isMartinLofRandom_of_MLRandom`; all three in
   `ZeroParadox/Information/BrudnoBridge.lean`).
2. **Uniformity in `p`.** `exists_halving_block` gives the block length `K` by an existence proof; it is
   not computed from `p`. For one fixed `p` the test needs only the number `K`, so the primitive-recursive
   index holds for every `0 < p` (`zeroBlockTest_silentFrom`). Computability of `p` would matter for a
   test uniform in `p`, and for Milovanov's universal test, which assumes a computable measure.
3. **The bridge to the framework.** No map from ⊥ of a `ZPSemilattice` to a tape is claimed
   (`ZeroParadox/Information/Disjunctive.md` fence 3; fence 1 of the Lean header: nothing here says the
   structureless referent ⊥ is the trial space). `htyp` is a hypothesis on a tape.

## Two charts

`Reading:` CARRIER — Tim's sentence "the bottom is infinitely complex, and somewhere in that complexity
movement is possible" reads here as: if the tape driving a run is typical (it avoids the tests), and the
per-stage chance is positive, the run it drives crosses. Possibility (`LeavesAt` at `false`) is a property
of the motion; crossing is a property of one run; typicality is a property of a tape, a point of
`ℕ → Bool`, never of a state of `slotMotion`, a point of `Bool`.

`Reading:` CARRIER — fence 2 of the Lean header, in both charts
(`ZeroParadox/Information/PoleWithinEnsemble.lean` § IX). Pointwise, measure one is not necessity: the
all-`false` tape of `ℕ → Bool` is the one tape that never fires (uniqueness:
`ZeroParadox/Information/PoleWithinEnsemble.lean` § II control), and for every `φ` no `φ ∘ firedRun`
from it steps at index 1 (`snap_fails_at_allFalse`). Modulo `trials p hp`-null sets, for `0 < p ≤ 1`
the predicate "fires somewhere" IS the top element, ⊤ of `Germ (ae (trials p hp)) Prop`
(`fires_germ_eq_top`); at `p = 0` it is ⊥ of `Germ (ae (trials 0 hp)) Prop` (`fires_germ_eq_bot_zero`),
and ⊤ ≠ ⊥ there (`germ_top_ne_bot`), so `0 < p` is load-bearing.

`Reading:` CARRIER — the tension. In the valuation chart, `infinitude_forces_infinite_complexity`
(`ZeroParadox/Valuation/InfinitudeFloor.lean`) gives complexity ⊤ (the top of `ℕ∞`) at the floor of any
`InfinitudeFloor`; at the 2-adic instance `q2InfinitudeFloor`, on `ℚ_[2]`, the floor is 0 and its
complexity is `cxQ2 0 = ⊤` (`cxQ2_zero`, from the explicit `if x = 0` in the definition of `cxQ2`),
matching the additive-valuation convention that the valuation of 0 is ⊤. Read as a digit tape (a
reading; no map from `ℚ_[2]` to tapes is built here), 0 is the all-`false` tape, the sole member of
`silentFrom 0`, and § VI's hypothesis excludes it at `N = 0` for every `0 < p ≤ 1`
(`zeroBlockTest_silentFrom`). In the tape chart, under the pointwise order, the least element of
`ℕ → Bool` is the same all-`false` tape (the `example` at `ZeroParadox/BottomCannotBe.lean`,
`(⊥ : ℕ → Bool) = fun _ => false`), which is not disjunctive (`allFalse_not_disjunctive`,
`ZeroParadox/Information/Disjunctive.lean`). Tim's maximally complex reading
(`ZeroParadox/Information/Disjunctive.md` fence 3) places the occupant of ⊥ of a `ZPSemilattice`, read as
a tape, among the maximally complex tapes, which by standard theory (Levin–Schnorr; not proved here,
Disjunctive.md fence 2) are Martin-Löf random for the fair coin; such tapes meet § VI's hypothesis at
`p = 1/2` for `𝒯` = the zero-block tests, one way (`zeroBlockTypical_of_MLRandom`, with
`trials_eq_bernoulliMeasure`). That hypothesis is weak and does not single
them out: the all-`true` tape meets it too (§ VI's third `example`). The two readings put different tapes in the
role, and nothing in Lean identifies them.

Not claimed: that the realized tape is typical or has fired, or that ⊥ of any carrier is a tape. The
theorem moves "almost surely" (`crossing_almost_surely`, which already assumes `0 < p`) to "this run
crosses" by adding two premises: a class `𝒯` holding the zero-block tests for `trials p hp`, and `htyp`.
§ VIII's `t_snap_of_avoids` derives `hw` from `htyp`; neither is supplied for the realized tape.
