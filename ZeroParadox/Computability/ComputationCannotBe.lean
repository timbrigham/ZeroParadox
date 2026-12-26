import ZeroParadox.Computability.Kleene
import ZeroParadox.Computability.Rice
import ZeroParadox.Computability.Occurrence
import ZeroParadox.Computability.GroundZero
import ZeroParadox.Computability.SelfCopyReference
import ZeroParadox.Category.DiagonalWitness
import ZeroParadox.Category.LawvereTwoAdic
import ZeroParadox.Category.IgnoranceSeam
import ZeroParadox.Settheory.Wall
import ZeroParadox.Information.Disjunctive
import ZeroParadox.Information.TapeHalting
import ZeroParadox.Computability.GapDecoder
import ZeroParadox.Computability.OffsetReader
import ZeroParadox.Computability.Periodicity
import ZeroParadox.Valuation.ScaleChainComplexity
import ZeroParadox.Valuation.KolmogorovValuation
import ZeroParadox.Valuation.KolmogorovComputableBounds
import ZeroParadox.Category.NextTimeCategorical
import ZeroParadox.Category.RecursiveWellFoundedCat
import ZeroParadox.Category.RecursiveWellFoundedControl
import ZeroParadox.Computability.LogStepPoles
import ZeroParadox.Computability.IterateComplexity
import ZeroParadox.Information.EnsembleTape
import ZeroParadox.Information.ConservationRandomInput
import ZeroParadox.Computability.SelfCopyPrice

/-!
# Machine-checked characterization index of COMPUTATION — what it can and cannot be

## Engineer's Take

We have the bottom, the snap, and epsilon-zero each with an index of what they cannot be.
Computation needed the same thing, formalized into a single reference list. It also needs a
read-this-file rule when discussing computability theory, the way we have for the others, and
that absence is part of what bit us before. Marking each line as Statement or Reading is good
for a human reader as much as for the machines. Putting all of the pieces together is
specifically what this document renders: a list of both positive and negative conditions.

---
## Formal Overview (AI-assisted)
The computational face, beside `ZeroParadox/BottomCannotBe.lean`, `ZeroParadox/Order/SnapCannotBe.lean`,
`ZeroParadox/Ordinal/Epsilon0CannotBe.lean`, `ZeroParadox/Category/ChoiceCannotBe.lean` and
`ZeroParadox/DieCannotBe.lean`: `#check` lines, each glossed
`Statement:` / `Reading:` above it, and anonymous `example`s, this file's only proofs. Conventions and
the commitments the glosses name: `ZeroParadox/Computability/ComputationCannotBe.md`.
-/

section ComputationCannotBeIndex

/-! ### § I. What computation CANNOT do — the walls -/

-- Statement: for any `g : A → (A → Bool)`, `¬ Function.Surjective g`. Proved from
--   `lawvere_fixedpoint` and `bool_not_no_fixedpoint` — the Cantor/Lawvere no-surjection fact.
-- Reading: the halting wall. The halting problem, conventionally credited to Turing (1936; that
--   paper was not consulted here), enters at the NEXT entry, `self_halting_undecidable`; this
--   declaration mentions no machine and no halting.
#check @ZeroParadox.no_self_decider

-- Statement: `fun c => (eval c (encode c)).Dom` is not a ComputablePred.
#check @ZeroParadox.self_halting_undecidable

-- Statement: `IsComputationalQuine` is not a ComputablePred — no algorithm decides membership in the
--   predicate. It does not say no algorithm names a member: the constant codes are members (§ III).
#check @ZeroParadox.isComputationalQuine_undecidable

-- Statement: no computable map is EVAL-fixed-point-free — `eval (g c) ≠ eval c` cannot hold for
-- every c. ⚠ LITERAL fixed-point-freeness is a different property and DOES occur on codes:
-- `fun c => Code.pair c c` fixes nothing (`code_pair_diag_fixedPointFree`,
-- `ZeroParadox/Category/Lawvere.lean`). The qualifier is in the declaration's own name.
#check @ZeroParadox.no_computable_evalFixedPointFree

-- Statement: on `List Bool`, `partialAddOne w = w ↔ w = []` (`ZeroParadox/Category/LawvereTwoAdic.lean`);
--   on `ℤ_[2]`, add-one fixes no point (that file's first `example` of § I).
-- Reading: a contrast with the wall above, not an instance of it: a literal fixed point of one map on
--   `List Bool`, where the wall quantifies over computable maps on codes up to `eval`.
#check @ZeroParadox.partialAddOne_fixed_iff

-- Statement: no map `List Bool → ℤ_[2]` semiconjugates `partialAddOne` to add-one on ℤ_[2]
--   (`ZeroParadox/Category/IgnoranceSeam.lean`).
-- Reading: the obstruction is generic (`no_semiconj_of_fixed_of_fpf`): a fixed point on one side
--   and none on the other, carried by Mathlib's `Function.IsFixedPt.map`; unlike
--   `no_computable_evalFixedPointFree`, it is not specific to computation.
#check @ZeroParadox.partialAddOne_no_semiconj

/-! ### § II. What computation DOES supply — the floors -/

-- Statement: for partial computable `f : Code → (ℕ →. ℕ)`, some code `c` has `eval c = f c` —
--   Kleene's second recursion theorem, imported from Mathlib (`fixed_point₂`). Prior art, cited not
--   claimed.
#check @ZeroParadox.kleene_fixed_point_exists

-- Statement: for partial computable `F`, the codes `c` with `eval c = F c` form an infinite set.
#check @ZeroParadox.fixed_points_infinite

-- Statement: the padding lemma: a partial recursive `g` has infinitely many codes `c`, `eval c = g`.
#check @ZeroParadox.padding

-- Statement: a code satisfying `IsComputationalQuine` exists, via the recursion theorem.
#check @ZeroParadox.computational_quine_exists

-- Statement: for computable `g : Code → Code`, `∃ c, eval (g c) = eval c` — a fixed point of
--   `g` up to extensional equality of the evaluated functions.
-- Reading: "the nontrivial floor in the effective category, where self-reference closes."
--   Floor/wall is framework vocabulary, not a term in the statement.
#check @ZeroParadox.effective_floor_fixedPoint

-- Statement: `selfApply` (`c, n ↦ eval c (encode c + n)`) is partial computable. NB this is NOT the
--   recursion theorem.
#check @ZeroParadox.selfApply_partrec

/-! ### § III. The quine family — a FAMILY, not a point -/

-- Statement: for any n a computational quine exists with Gödel number exceeding n. Its proof's
--   witnesses are the CONSTANT codes, which meet the periodicity condition trivially: both sides
--   evaluate to the constant (the `example` below).
#check @ZeroParadox.infinite_quine_family

-- Statement: every constant code `Code.const k` is a computational quine.
-- Reading: CONTROL. `IsComputationalQuine` holds of programs that ignore their input, so it is a
--   periodicity condition and does not by itself pin self-reference.
example (k : ℕ) : ZeroParadox.IsComputationalQuine (Nat.Partrec.Code.const k) := by
  show Nat.Partrec.Code.eval (Nat.Partrec.Code.const k)
    = ZeroParadox.selfApply (Nat.Partrec.Code.const k)
  funext m
  simp [ZeroParadox.selfApply, Nat.Partrec.Code.eval_const]

-- Statement: equal Gödel numbers imply equal codes (`encode c₁ = encode c₂ → c₁ = c₂`). Proof is
--   `Encodable.encode_inj`; both quine hypotheses are unused. A fact about the encoding, not about
--   quines. The converse holds of any function, by `congrArg`.
#check @ZeroParadox.quine_goedel_injective

-- Statement: `encode c` is *a* period of `eval c` — not shown least, and a constant is
--   periodic with every period.
-- Reading: that the (function, index) pair signatures self-reference. Prior art for
--   index-multiplicity is the Padding Lemma, which gives many indices for the SAME function —
--   a different fact from this family, which is broad. Do not conflate them.
#check @ZeroParadox.quine_period_is_goedel

-- Statement: for every `N` some computational quine `c` has `N < encode c`,
--   `eval c n = Part.some (n % encode c)` for every `n`, and no period `q` with `0 < q < encode c`
--   (`ZeroParadox/Computability/Periodicity.lean`).
#check @ZeroParadox.quine_mod_exists

-- Statement: some code is both `SelfPrints` (channel `0` returns its own Gödel number) and
--   `Universal` (channel `e + 1` agrees with the code numbered `e`).
#check @ZeroParadox.selfref_universal_exists

-- Statement: infinitely many codes are both `SelfPrints` and `Universal`.
#check @ZeroParadox.selfref_universal_infinite

-- Statement: CONTROL, some code is `Universal` and not `SelfPrints`.
#check @ZeroParadox.universal_not_selfprints

-- Statement: two `SelfPrints` codes with the same `eval` are the same code.
-- Reading: computational self-reference has a uniqueness, at the level of behaviour.
#check @ZeroParadox.selfprints_behaviour_injective

-- Statement: two `SelfPrints ∧ Universal` codes agree on every channel `e + 1`, and two distinct
--   ones differ on channel `0`.
-- Reading: replicas share everything but the address; the next instance adds only the address.
#check @ZeroParadox.selfPrints_universal_address

-- Statement: a disjunctive tape `ℕ → Bool` equals its own shift by no `a > 0`: no full copy of
--   itself at any offset. "Copy" here is a tape equal to its own shift, not a `SelfCopyRef`
--   map (§ IX).
-- Reading: the ⊥-role commitment this bears on, with both sides stated, is
--   `ZeroParadox/Information/Disjunctive.lean` § VI.
#check @ZeroParadox.disjunctive_not_periodic

/-! ### § IV. The bottom's computational face — PROVED vs COMMITTED -/

-- Statement: for `q` in a `ZPSemilattice L` carrying `KleeneStructure`,
--   `IsQuineAtom q ↔ q = bot ∧ ∀ x, join q x = x`: the Quine-atom property is equivalent to the
--   CONJUNCTION of the order-bottom and join-identity conditions; those two are equivalent to each
--   other by `da2_bottom_characterization`. Proof term is `t_exec_triple_iff`, a ZP-J result
--   mentioning no computation.
-- Reading: that a fourth, computational face joins the three. No clause of this theorem carries it;
--   `KleeneStructure.botCode_is_quine` below is what the class field supplies.
#check @ZeroParadox.t_comp

-- Statement: under `[KleeneStructure L]`, any Quine atom `q : L` equals `bot` of the `ZPSemilattice L`.
--   No `Code` and no Kleene clause appear; the `[KleeneStructure]` hypothesis is inert on the proof
--   route — though NOT absent from the axiom footprint: `#print axioms` follows the statement as
--   well as the proof, and the hypothesis reaches `Nat.Partrec.Code.instDenumerable` through
--   `IsComputationalQuine` (`ZeroParadox/Computability/Kleene.md`, Axiom footprint).
-- Reading: the Kleene quine and `bot` of `L` are compared through the die's Quine-atom role
--   (`ZeroParadox/Computability/Kleene.lean` § II, § IX), and not through a Lean `=` (`Code` versus `L`
--   for a generic `L`; the `example`s after `botCode_is_quine`).
#check @ZeroParadox.kleene_quine_is_bot

-- Statement: the class field — the instance's `botCode` satisfies `IsComputationalQuine`, which the
--   constant codes also satisfy (§ III). No field of `KleeneStructure` relates `botCode` to `bot`.
-- Reading: that `botCode` is the computational face of `bot` was the reading `KleeneStructure` was
--   built for; its identity half is retired and its running half is the occurrence commitment
--   (`ZeroParadox/Computability/Kleene.lean` § II). No theorem states the identity half. For a
--   generic carrier `L` no `=` can: `botCode` is a `Code` and `bot` an element of `L` (the first
--   `example` below). At `L := Code`, under an assumed instance (none is
--   declared in this corpus), the `=` typechecks (the second).
#check @ZeroParadox.KleeneStructure.botCode_is_quine

-- Statement: for a generic `L`, `botCode = bot` is a type mismatch; this fails to compile if it elaborates.
/--
error: Type mismatch
  bot
has type
  L
but is expected to have type
  Nat.Partrec.Code
-/
#guard_msgs in
open ZeroParadox ZeroParadox.ZPSemilattice in
example (L : Type) [ZPSemilattice L] [KleeneStructure L] : Prop :=
  KleeneStructure.botCode (L := L) = (bot : L)

-- Statement: at `L := Nat.Partrec.Code`, given `ZPSemilattice` and `KleeneStructure` instances on `Code`
--   as hypotheses, the same `=` is a well-typed proposition.
open ZeroParadox ZeroParadox.ZPSemilattice in
example [ZPSemilattice Nat.Partrec.Code] [KleeneStructure Nat.Partrec.Code] : Prop :=
  KleeneStructure.botCode (L := Nat.Partrec.Code) = (bot : Nat.Partrec.Code)

-- Statement: `IsQuineAtom (bot : MachinePhase)` — c₀, ⊥ of `MachinePhase`, is its unique
--   self-containing state. Mentions no `Code` and no execution. `machinePhaseAFA` defines
--   `selfMem x := x = bot`, so the statement holds by definition (the term `⟨rfl, fun _ h => h⟩` proves it), and the
--   `example` after this theorem in
--   `ZeroParadox/Computability/Kleene.lean` proves the same type with no Kleene instance.
-- Reading: that c₀ is self-EXECUTING is DA-1's claim. DA-1's precondition is the occurrence
--   commitment, which DA-1 consumes; no code is read as naming ⊥ of `MachinePhase` (the identity
--   reading is retired, `ZeroParadox/Computability/Kleene.lean` § II).
#check @ZeroParadox.da1_closed_concrete

-- Statement: c₀ is a Quine atom of `MachinePhase` AND a state sequence in that carrier starts at c₀
--   and never steps.
-- Reading: CONTROL. Being a Quine atom does not make anything move; that the snap occurs follows from
--   the occurrence commitment together with DA-1 (`ZeroParadox/Order/Snap.lean`'s Formal Overview).
open ZeroParadox ZeroParadox.ZPSemilattice in
example : IsQuineAtom (bot : MachinePhase) ∧
    ∃ S : ℕ → MachinePhase, S 0 = bot ∧ IsStateSequence S ∧ ∀ n, S (n + 1) = S n :=
  ⟨da1_closed_concrete, fun _ => bot, rfl, ⟨fun _ => bot, fun _ => (bot_join bot).symm⟩,
    fun _ => rfl⟩

-- Statement: the `KleeneStructure MachinePhase` instance. Its `botCode` is
--   `Classical.choose computational_quine_exists` — SOME code meeting the predicate, and the
--   predicate is met by constants. The `example` after it in `ZeroParadox/Computability/Kleene.lean`
--   builds a computable instance with `Code.const 0`.
#check @ZeroParadox.machinePhaseKleene

/-! ### § V. The pivot face — the fixed point exists, and a semantic property is undecidable -/

-- Statement: for computable `f : Code → Code`, `∃ c, eval (f c) = eval c` — Rogers' fixed point up
--   to `eval`, the same type as `effective_floor_fixedPoint` (§ II).
-- Reading: the floor in the Rice setting. That it is the face's bottom is the family's criterion,
--   as the home docstring says, not this theorem.
#check @ZeroParadox.rice_face_has_bottom

-- Statement: a conjunction, for computable `f` and a non-trivial extensional `C : Set Code`: a fixed
--   point of `f` up to `eval` exists, AND membership in `C` is not a ComputablePred. The
--   undecidability is of `C` over all codes, and the second conjunct does not mention `f`; nothing
--   is stated about membership at `f`'s fixed point.
#check @ZeroParadox.quine_exists_yet_rice
#check @ZeroParadox.class_selfOnlyAt_iff     -- Statement: for `eval`-respecting `F`, the class of `c` steps to itself only in the quotient by equal `eval` iff `eval (F c) = eval c`; both directions
#check @ZeroParadox.pullback_not_computable  -- Statement: a property of classes up to equal `eval` that holds at some class and fails at some class is not a computable predicate when read on codes

/-! ### § VI. Occurrence — what it takes for a configuration to MOVE

Configurations of a step function `f : σ → Option σ`; the computational bottom is the framework's
reading of one. The negative conditions of this index. See `ZeroParadox/Computability/Occurrence.lean`. -/

-- Statement: in the operational model, not-halted and no-next-configuration cannot both hold.
-- Reading: "exists but has not begun" is not a state in this model. The next configuration may be
--   the configuration itself (`LoopsInPlace`), so this supplies no change of state.
#check @ZeroParadox.no_unstarted_state

-- Statement: at any configuration — halted, looping in place, or stepping onward.
-- Reading: the middle case is not a third route; it is the self-referential object itself,
--   `s` being a fixed point of its own step. Under a function it shares the halted case's fate:
--   each reaches only itself (self-looping: `loop_is_a_trap`; halted: the `example` below).
#check @ZeroParadox.machine_trichotomy

-- Statement: everything reachable from a halted configuration is that configuration.
example {σ : Type*} (f : σ → Option σ) {s t : σ} (h : f s = Option.none)
    (hr : StateTransition.Reaches f s t) : t = s := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨u, hu, _⟩
  · rfl
  · simp [h] at hu

-- Statement: everything reachable from a self-looping configuration is that configuration.
#check @ZeroParadox.loop_is_a_trap

-- Statement: under `logStep α := some (log ω α)` on `Ordinal`, `α` reaches only itself iff
--   `α = 0 ∨ ω ^ α = α`: 0, ⊥ of `Ordinal`, and the epsilon numbers loop in place, the rest depart.
--   Under `logStep'`, undefined at 0, 0 halts instead and the set is the same
--   (`ZeroParadox/Computability/LogStepPoles.lean`).
#check @ZeroParadox.logStep_stays_iff

-- Statement: no configuration of a deterministic machine is both its own fixed point AND
--   departed from.
-- Reading: the same SHAPE as `f_snap_impossible` for ordered fields — a resemblance between
--   two separate no-go results, never an identity or a transfer between them.
-- Reading: the framework's answer is DA-2, instantiation succession, which denies the
--   single-machine premise. The other exit is a non-functional step (next entry).
#check @ZeroParadox.machine_snap_impossible

-- Statement: over a relation `R`, if `R s s` and `R s t` with `t ≠ s`, then `s` has two distinct
--   `R`-successors.
-- Reading: the positive form of the NO-GO above: a fixed point that departs is a branch point.
#check @ZeroParadox.execution_requires_branching

-- Statement: a halted configuration evaluates to itself; a self-looping one has empty
--   evaluation.
-- Reading: halting and looping are the 0 and ∞ readings of the computational bottom, and what
--   each yields is the opposite of what it is. A shared shape, never a Lean identity.
#check @ZeroParadox.dead_yields_live_withholds

-- Statement: `∃ k, evaln k c n ≠ none` holds exactly when `(eval c n).Dom`.
-- Reading: that this is the framework's "occurrence". A modelling choice, not a theorem. Occurrence
--   is then the halting question: semidecidable, not decidable (`occurrence_undecidable`,
--   `occurrence_semidecidable_nonoccurrence_not`, below).
#check @ZeroParadox.occurs_iff_halts

-- Statement: CONTROL, `Code.zero`, which is not universal, satisfies `Occurs` on every input.
-- Reading: `Occurs` is a static property of a (code, input) pair.
#check @ZeroParadox.zero_occurs

-- Statement: `fun c => Occurs c n` is not a ComputablePred, via Mathlib's
--   `ComputablePred.halting_problem`. The halting problem's undecidability is conventionally
--   credited to Turing (1936; that paper was not consulted here).
#check @ZeroParadox.occurrence_undecidable

-- Statement: occurrence is an REPred; non-occurrence is not.
-- Reading: what can be witnessed runs one way only. A one-way shape like `t_snap_irreversible`'s,
--   an order fact there and a recursion-theoretic one here; a resemblance, never an identity.
#check @ZeroParadox.occurrence_semidecidable_nonoccurrence_not

-- Statement: the run of `f` from `a` halts iff, in `runMotion f`, `a` arrives at a configuration with
--   no step (`Motion.Arrives`, `ZeroParadox/Die.lean` § XVI).
-- Reading: halting is the die's arrival (liveness) cell, termination being a liveness example in
--   Alpern and Schneider, "Defining Liveness", IPL 21 (1985), p. 182; over codes that cell is undecidable
--   (`clock_arrival_undecidable`, `ZeroParadox/DieCannotBe.lean` § XVI).
#check @ZeroParadox.eval_dom_iff_arrives_noStepAt

-- Statement: `(dialMotion Bool).aprod clockMotion = Motion.ofPartialFun carry`.
#check @ZeroParadox.dialClock_eq_carry

-- Statement: in dial × clock, `(d, n)` reaches `(d', m)` iff `d = d'` and `n ≤ m`.
#check @ZeroParadox.dialClock_reach_iff

-- Statement: `dialClockMap g s` is onto iff every `q` is reached from `s d` in `Motion.ofFun g`, for some `d`.
#check @ZeroParadox.dialClockMap_surjective_iff

-- Statement: a valid partial run of `f` (consecutive pairs related by `f`) with last configuration
--   `x` has at most one valid one-step extension, has one iff `f x ≠ none`, and each extension
--   covers it in the prefix order `PrefixHist` (`ZeroParadox/Computability/OffsetReader.lean` § V).
-- Reading: two faces, CARRIER above ⊥ of the prefix order and INVARIANT at it. Above the empty history, ⊥ of the prefix order, extension is single-valued
--   because the step is a function, where IgnoranceSeam § VII's digit streams have two covers. At the
--   empty history itself there is no last configuration and every one-entry history is a valid cover,
--   so the first step is a choice in both charts (the `example`s closing OffsetReader § V). The snap's
--   shape in this chart is that cover above ⊥ of the prefix order, the one step the function does not
--   determine; no `=` to ⊥ of any other carrier.
#check @ZeroParadox.validHist_extend
-- Statement: `done x` is a value of `StateTransition.eval codeStepOpt` at `ev c n halt` iff
--   `x ∈ eval c n`: halting as arrival in `runMotion codeStepOpt`.
#check @ZeroParadox.mem_eval_codeStepOpt_iff

/-! ### § VI-b. The pole, its swap, and what actually blocks the snap -/

-- Statement: exchanging the halted and self-looping poles twice is the identity, pointwise:
--   `flipPoles (flipPoles g) s = g s`.
-- Reading: the computational `rInv` / `swap`. **Level fence:** an automorphism of the SPACE of
--   machines, not of one machine — same shape at a different level, never an identity.
#check @ZeroParadox.flipPoles_involutive

-- Statement: extremal (halted or looping) stays extremal under the swap.
-- Reading: the pole is preserved as a set while its two elements exchange — `rInv` on {0, ∞}.
#check @ZeroParadox.flipPoles_preserves_extremal

-- Statement: a configuration stepping onward to something else is left unchanged by the swap.
-- Reading: the interior is fixed pointwise. `rInv` differs: it maps its seam `‖x‖ = 1` onto itself
--   (`sNorm_rInv` for into, `rInv_involutive` for onto) and fixes on it only the points with `x⁻¹ = x` (`rInv_coe_ne`).
#check @ZeroParadox.flipPoles_fixes_progress

-- Statement: a self-looping configuration makes the step relation non-well-founded.
-- Reading: the bridge to `ZeroParadox/Multihomed/Boundary.lean`'s `floor_not_wellFounded` — the live/dead
--   split has the SHAPE of the ν/μ divide at a different level, never an identity with it.
--   ONE-DIRECTIONAL: the converse is false, and "dead" does NOT give
--   a well-founded relation.
#check @ZeroParadox.live_step_not_wellFounded

-- Statement: a machine can fix two distinct configurations.
-- Reading: self-loops need not be unique, so the step relation is not QuineHost-shaped and no
--   argument from ZP-J's uniqueness may be run on it.
#check @ZeroParadox.loops_not_unique

-- Statement: a deterministic step admits at most one successor.
#check @ZeroParadox.deterministic_has_no_fanout

-- Statement: a non-deterministic relation can self-loop AND reach something else.
-- Reading: what blocks the snap in § VI is DETERMINISM, not the self-loop —
--   `ZeroParadox/Miniature.lean`'s `pole_cannot_fan` in machine vocabulary.
#check @ZeroParadox.nondeterministic_escapes_the_trap

-- Statement: the five faces bundled — halted or has a next configuration, the trichotomy, the
--   pole preserved under swap, the NO-GO, and the inversion (its two halves as two conjuncts).
#check @ZeroParadox.occurrence_shape

/-! ### § VII. NO-GO gauges — what may NOT be inferred -/

-- Statement: every `ZPSemilattice` carries an `AbstractSelfApp`, so no property of the carrier
--   follows from the bare hypothesis.
#check @ZeroParadox.abstractSelfApp_always_inhabited

/-! ### § VIII. Ground zero — the bottom as a BEHAVIOUR, not a configuration

`ZeroParadox/Computability/GroundZero.lean`. Reads the step function as a coalgebra for
`X ↦ 1 + X` and connects it to `ZeroParadox/Computability/NatListRegime.lean`, which the project already carried. -/

-- Statement: `(stepCoalg f s).1` is `false` or `true`. Axiom-free.
-- Reading: there is no "exists but has not begun" — the head type is `Bool`, so that state is
--   absent from the type rather than ruled out by argument.
#check @ZeroParadox.head_is_leaf_or_step

-- Statement: `f s ≠ none → (stepCoalg f s).1 = true`. Axiom-free.
-- Reading: "already executing at ground zero, by definition", GIVEN that `s` has not halted. The
--   head is `true` also for a self-looping configuration (`loop_unfolds_to_infinity`), so
--   "executing" here is taking a step, possibly to itself, and supplies no change of state.
--   Capability and execution are not separated in this model, so a capability that is not being
--   exercised is not expressible. NOT a claim that anything CAUSES execution.
#check @ZeroParadox.not_halted_is_stepping_head

-- Statement: `¬ EventuallyLeaf x → x = natInfinity`. A behaviour that never reaches a leaf is
--   uniquely `natInfinity`. A Lean `=` inside one type, by bisimulation.
-- Reading: the computational counterpart of `quine_unique` — `natInfinity`, in the final coalgebra
--   of `X ↦ 1 + X`, pinned apophatically, by what it never does, with no element-hood in any
--   machine carrier assumed.
#check @ZeroParadox.notEL_unique

-- Statement: a self-looping configuration's unfolding equals `natInfinity`.
-- Reading: a self-looping configuration's BEHAVIOUR and `natInfinity` are the same point of the
--   final coalgebra of `X ↦ 1 + X`. The `=` is between two `Cofix` elements, within one type; the configuration
--   `s : σ` is NOT equated with anything — it lives in a different type. It says nothing about
--   whether the occupant of the framework's ⊥ role, ⊥ of a `ZPSemilattice`, read as a configuration
--   of a step function `f : σ → Option σ` (§ VI), self-loops — that is the commitment.
#check @ZeroParadox.loop_unfolds_to_infinity

-- Statement: `stepCoalg f` is a well-founded coalgebra (`IsWellFoundedCoalg`) iff `stepRel f` is
--   `WellFounded`; both directions.
#check @ZeroParadox.isWellFoundedCoalg_stepCoalg_iff

-- Statement: for any polynomial functor `P`, `α : X → P.Obj X` is a well-founded coalgebra iff its
--   child relation `childRel α` (`y` is some `(α x).2 b`) is `WellFounded`; both directions
--   (`ZeroParadox/Category/WellFoundedCoalgebra.lean`, § VI).
#check @ZeroParadox.isWellFoundedCoalg_iff_wellFounded

-- Statement: `wfPart α` is the set of `childRel α`-accessible points.
#check @ZeroParadox.wfPart_eq_acc

-- Statement: a well-founded polynomial-functor coalgebra is recursive (`IsRecursiveCoalg`: every
--   algebra has exactly one coalgebra-to-algebra map).
#check @ZeroParadox.isRecursiveCoalg_of_isWellFoundedCoalg

-- Statement: a well-founded polynomial-functor coalgebra is parametrically recursive.
#check @ZeroParadox.isParamRecursiveCoalg_of_isWellFoundedCoalg

-- Statement: for a polynomial functor, recursive iff well-founded; both directions.
#check @ZeroParadox.isRecursiveCoalg_iff

-- Statement: categorical recursive coalgebra (AMM Def 3.2), any endofunctor on any category
--   (`ZeroParadox/Category/NextTimeCategorical.lean`, § V).
#check @ZeroParadox.IsRecursiveCoalgCat

-- Statement: for a polynomial functor on `Type u`, `IsRecursiveCoalgCat` iff `IsRecursiveCoalg`.
#check @ZeroParadox.isRecursiveCoalgCat_iff

-- Statement: for a polynomial functor on `Type u`, `IsRecursiveCoalgCat` iff `IsWellFoundedCoalgCat`.
#check @ZeroParadox.isRecursiveCoalgCat_iff_isWellFoundedCoalgCat

-- Statement: with a two-sided inverse `β` of `α`, `(X, α)` is recursive iff every algebra receives
--   exactly one algebra morphism from `(X, β)`.
#check @ZeroParadox.isRecursiveCoalgCat_iff_initial

-- Statement: an initial algebra, read as a coalgebra along its inverse structure map, is recursive.
#check @ZeroParadox.IsInitialAlgebra.isRecursiveCoalgCat

-- Statement: in any category with pullbacks and a subobject classifier, for an endofunctor
--   preserving inverse images, recursive ⇒ well-founded (AMM Thm 8.6, Taylor); one direction only
--   (`ZeroParadox/Category/RecursiveWellFoundedCat.lean`).
#check @ZeroParadox.isWellFoundedCoalgCat_of_isRecursiveCoalgCat

-- Statement: the lemma it runs on: if `F` preserves inverse images, the characteristic map of next
--   time of `s` is `α ≫ F.map (χ s) ≫ (classifierAlgebra F c).str` (AMM p. 34).
-- Reading: next time on subobjects, read through characteristic maps, is one recursion step into the
--   algebra on the classifier object.
#check @ZeroParadox.χ_nextTimeCat_arrow

-- Statement: the same on `Type u`, through `typesClassifier`, for every functor preserving inverse
--   images, polynomial or not.
#check @ZeroParadox.isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types

-- Statement: the distinct-pair functor `R` of AMM Ex 2.3(5) does not preserve inverse images, by the
--   contrapositive of `isWellFoundedCoalgCat_of_isRecursiveCoalgCat_types`: a coalgebra for it is
--   recursive and not well-founded, AMM Ex 8.8 (`ZeroParadox/Category/RecursiveWellFoundedControl.lean`).
#check @ZeroParadox.not_preservesInverseImages_distinctPairFunctor

-- Statement: `isWellFoundedCoalg_stepCoalg_iff` is the instance `P := natPF_NatListRegime`, `α :=
--   stepCoalg f` of the general theorem: the child relation of `stepCoalg f` is `stepRel f`.
example {σ : Type} (f : σ → Option σ) :
    ZeroParadox.childRel (ZeroParadox.stepCoalg f) = ZeroParadox.stepRel f ∧
    (ZeroParadox.IsWellFoundedCoalg (P := ZeroParadox.natPF_NatListRegime)
        (ZeroParadox.stepCoalg f) ↔ WellFounded (ZeroParadox.stepRel f)) := by
  have e : ZeroParadox.childRel (ZeroParadox.stepCoalg f) = ZeroParadox.stepRel f := by
    funext y x
    apply propext
    show (∃ b, (ZeroParadox.stepCoalg f x).2 b = y) ↔ f x = some y
    cases hx : f x with
    | none =>
        have hc : ZeroParadox.stepCoalg f x = ⟨false, fun e => e.elim⟩ := by
          unfold ZeroParadox.stepCoalg; rw [hx]
        rw [hc]
        exact ⟨fun ⟨b, _⟩ => (b : PEmpty).elim, fun h => by cases h⟩
    | some s' =>
        have hc : ZeroParadox.stepCoalg f x = ⟨true, fun _ => s'⟩ := by
          unfold ZeroParadox.stepCoalg; rw [hx]
        rw [hc]
        exact ⟨fun ⟨_, hb⟩ => congrArg some hb, fun h => ⟨PUnit.unit, Option.some.inj h⟩⟩
  refine ⟨e, ?_⟩
  rw [← e]
  exact ZeroParadox.isWellFoundedCoalg_iff_wellFounded _

-- Statement: `wfPart` of `stepCoalg f` is `{s | (StateTransition.eval f s).Dom}`.
#check @ZeroParadox.wfPart_stepCoalg_eq_eval_dom
-- Statement: for every `f : σ → Option σ`, `stepCoalg f` is recursive iff `StateTransition.eval f s`
--   is defined at every `s` (`isRecursiveCoalg_iff`, `isWellFoundedCoalg_iff_wfPart_univ`, the above).
example {σ : Type} (f : σ → Option σ) :
    ZeroParadox.IsRecursiveCoalg (P := ZeroParadox.natPF_NatListRegime) (ZeroParadox.stepCoalg f) ↔
      ∀ s, (StateTransition.eval f s).Dom := by
  rw [ZeroParadox.isRecursiveCoalg_iff, ZeroParadox.isWellFoundedCoalg_iff_wfPart_univ,
    ZeroParadox.wfPart_stepCoalg_eq_eval_dom, Set.eq_univ_iff_forall]
  rfl

-- Statement: `s ∉ wfPart (stepCoalg f)` iff `Cofix.corec (stepCoalg f) s = natInfinity`; both
--   directions, with no self-loop assumed.
#check @ZeroParadox.not_mem_wfPart_iff_unfolds_to_infinity

-- Statement: at the clock machine, as a predicate of the code `c`, `(c, n, 0) ∈ wfPart (stepCoalg
--   clockStep)` is `REPred`, is not a `ComputablePred`, and its negation is not `REPred`.
#check @ZeroParadox.clock_wfPart_re_not_computable

-- Statement: with a three-valued head there IS a configuration neither halted nor stepping.
--   `TriStep` is a deliberate counter-model and must never be used as a framework object.
#check @ZeroParadox.tri_unstarted_state_exists

-- Statement: both halves at once — two-valued, no unstarted state; three-valued, one exists.
-- Reading: what removes the unstarted state is the CLEANNESS OF THE SPLIT, not the dynamics. Having
--   no unstarted state is not motion: a self-loop counts as stepping and changes nothing
--   (`loop_is_a_trap`).
#check @ZeroParadox.forcing_needs_the_binary_split

-- Statement: in `MachinePhase`, T-SNAP's triple (`c₀ ≠ c₁`, `c₁ ≠ c₀`, `join c₀ c₁ = c₁`) holds
--   together with a dynamics `stuckPhase` under which every phase is fixed. It constrains the SHAPE
--   of a transition; it does not assert one occurs.
-- Reading: that the snap occurs follows from the occurrence commitment together with DA-1, as
--   stated in `ZeroParadox/Order/Snap.lean`'s Formal Overview, not from this line.
#check @ZeroParadox.tsnap_holds_but_nothing_moves

/-! ### § IX. Self-copy maps on infinite carriers — a map EXISTS, classically; that one is applied is a commitment -/

-- Statement: for `α : Type`, `α` is infinite iff it carries a `SelfCopyRef` map: one-to-one, not
--   onto, with exactly one fixed point. The infinite-to-map direction is proved with
--   `Classical.choice` and is not provable in set theory without choice (the `PurityCheck` note in
--   `ZeroParadox/Computability/SelfCopyReference.lean`).
-- Reading: SCOPE. This is the existence of such a map, not that one is applied. That ⊥ of a
--   `ZPSemilattice` whose carrier is infinite performs one is a commitment (`ZeroParadox/Computability/SelfCopyReference.lean`
--   § IV); `MachinePhase`, which carries `machinePhaseKleene`, admits none
--   (the `example` below).
#check @ZeroParadox.infinite_iff_exists_selfCopyRef

-- Statement: the same equivalence for a type in every universe.
#check @ZeroParadox.infinite_iff_exists_selfCopyRef_univ

-- Statement: the price of the infinite-to-map direction, asked of every `Type`, an equivalence.
#check @ZeroParadox.SelfCopyPrice.scrAll_iff

-- Statement: for finite `α : Type`, no `SelfCopyRef` map exists.
#check @ZeroParadox.no_selfCopyRef_of_finite

-- Statement: in particular none exists on `MachinePhase`, the two-state carrier of c₀ and c₁.
-- Reading: CARRIER. The infinite-to-map direction reaches infinite carriers only; `MachinePhase`,
--   the carrier of c₀'s Quine atom (§ IV) and of `machinePhaseKleene`, admits no such map.
example (f : ZeroParadox.MachinePhase → ZeroParadox.MachinePhase) : ¬ ZeroParadox.SelfCopyRef f :=
  haveI : Finite ZeroParadox.MachinePhase :=
    Finite.of_surjective (fun b : Bool => if b then ZeroParadox.c₁ else ZeroParadox.c₀)
      (fun x => by cases x; exacts [⟨false, rfl⟩, ⟨true, rfl⟩])
  ZeroParadox.no_selfCopyRef_of_finite f

/-! ### § X. Halting of a tape's first hitting time — THAT and WHEN, not WHAT; a decoder, a choice, gives WHAT

`ZeroParadox/Information/TapeHalting.lean`: a tape `w : ℕ → Bool`, its first hitting time `det w`,
run as Mathlib's delay type `Computation Unit` through `toComp`. -/

-- Statement: `toComp (det w)` terminates iff `w k = true` for some `k`; both directions.
#check @ZeroParadox.toComp_det_terminates_iff
-- Statement: `toComp (det w)` halts at exactly step `n` iff `w n = true` and `w k = false` for `k < n`.
-- Reading: halting says THAT and WHEN (the first firing, not the last), not WHAT runs; the
-- content chart is `code_occurs_of_disjunctive` (`ZeroParadox/Information/Disjunctive.lean`).
#check @ZeroParadox.toComp_det_results_iff
-- Statement: the digit-tape run of `x : End` halts at exactly step `n` iff `endVal x = n`.
-- Reading: finite depth on `End` and halting step are one number, not two.
#check @ZeroParadox.endVal_results_iff
-- Statement: if `0 < p` and `p ≤ 1`, `trials p hp`-almost every `w` fires and halts at `Nat.find hw`.
-- Reading: almost every, not every: ⊥ of `ℕ → Bool` never halts (`NInf.toComp_infty`); one way.
#check @ZeroParadox.toComp_det_halts_ae
-- Reading: CARRIER, a WHAT chart beside THAT and WHEN: reading a program off a tape is a choice, not
--   forced, and `firedRun` still reads one bit (`ZeroParadox/Computability/GapDecoder.lean`).
-- Statement: `gapDecode w` is the code numbered by the run of `false` after the first `true` of `w`,
--   up to the next `true`; `none` without a second `true`.
#check @ZeroParadox.gapDecode
-- Statement: `gapDecode w = none` iff `w` is ⊥ of `ℕ → Bool` or its subtape after its first `true` is.
#check @ZeroParadox.gapDecode_eq_none_iff
-- Statement: a predicate on a measure `μ` and a decoder `D`: every code has positive `μ`-mass under
--   `D`. A predicate (`def … : Prop`), not a class field; the theorems that need it take it as a
--   hypothesis.
#check @ZeroParadox.ReachesEveryCode
-- Statement: if `D` reaches every code for `μ`: the self-printing universal codes form an infinite
--   set, the events `{w | D w = some c}` of distinct codes are pairwise disjoint, each self-printing
--   universal code has positive `μ`-mass under `D`, and so does their union. The first two hold
--   without the hypothesis: `selfref_universal_infinite` (§ III) and the `example` below.
-- Reading: Tim (2026-11-15): "So it's not just one program. It's all programs".
#check @ZeroParadox.selfref_universal_reached
-- Statement: for every decoder `D`, with no hypothesis on it, the events `{w | D w = some c}` of
--   distinct codes are pairwise disjoint: Mathlib's `pairwise_disjoint_fiber` along
--   `Option.some_injective`.
example (D : (ℕ → Bool) → Option Nat.Partrec.Code) :
    Pairwise (fun c c' : Nat.Partrec.Code => Disjoint {w | D w = some c} {w | D w = some c'}) :=
  (pairwise_disjoint_fiber D).comp_of_injective (Option.some_injective _)
-- Statement: WITNESS, for `0 < p < 1`, `gapDecode` reaches every code for `trials p hp`, and is
--   `none` on a `trials p hp`-null set.
#check @ZeroParadox.gapDecode_mem
-- Statement: composing a member with a bijection `Code ≃ Code` gives a member.
#check @ZeroParadox.ReachesEveryCode.map_equiv
-- Statement: CONTROL, for every `μ` the constant decoder `_ ↦ some Code.zero` is not a member.
#check @ZeroParadox.const_not_reachesEveryCode
-- Statement: CONTROL, at `p = 1` the set decoding to `Code.zero` has `trials 1 hp` measure one
--   (`trials_one_eq_dirac`), `Code.zero` is self-printing and not universal, and `gapDecode` is not
--   a member.
#check @ZeroParadox.gapDecode_p_one
-- Statement: the three cases side by side, support of `trials p hp` and what `gapDecode` reads:
--   `{⊥}` of `ℕ → Bool` and `none` with measure one at `p = 0`; all of `ℕ → Bool`, every code reached
--   and decoding almost sure for `0 < p < 1`; `{⊤}` of `ℕ → Bool` and `Code.zero` with measure one at
--   `p = 1`.
#check @ZeroParadox.trials_support_gapDecode_trichotomy
-- Reading: the offset reader, `readAt k w = gapDecode (shiftTape k w)`
--   (`ZeroParadox/Computability/OffsetReader.lean`): the head is the offset, the rule one decoder and
--   one stepper.
-- Statement: for every `p ≤ 1`, the `trials p hp`-mass of reading `c` at offset `k` is that of
--   `{w | gapDecode w = some c}`, independent of `k`.
#check @ZeroParadox.trials_readAt_eq
-- Statement: if `0 < p < 1`, every code is read at every offset with positive mass.
#check @ZeroParadox.trials_readAt_pos
-- Statement: if offset `k` reads `c`, the reader's configurations are a run of
--   `Motion.ofFun codeStep` from `ev c n halt`, reaching `done x` iff `x ∈ eval c n`.
#check @ZeroParadox.readerRun_isRun
-- Statement: for `fairTape`-almost every tape, every code is read at infinitely many offsets.
-- Reading: an offset chosen after seeing the tape is not a fixed `k`; `trials_readAt_eq` does not
--   cover it, and at each fixed offset the mass is below one (`trials_readAt_lt_one`).
#check @ZeroParadox.reads_every_code_ae
-- Statement: if `0 < p < 1`, at each fixed offset the mass of reading `c` is below one.
#check @ZeroParadox.trials_readAt_lt_one
-- Statement: reading `c` at `k` iff the waiting computation from `k` halts at some step `f` and a gap
--   of `encode c` falses then a `true` follows; both directions.
-- Reading: WHAT (the code) after WHEN (the firing); which of the two is the dial is Tim's call
--   (ruling 130).
#check @ZeroParadox.readAt_eq_some_iff_results
-- Statement: the waiting computation from `k` halts at step `0` with `trials p hp`-mass `p`.
#check @ZeroParadox.trials_firstRead

/-! ### § XI. The scale chain `2 ^ n` — complexity given the index is bounded

`ZeroParadox/Valuation/ScaleChainComplexity.lean`, the complexity half beside `scaleChain_isDepthChain`. -/

-- Statement: for an optimal `U`, `condK U (Nat.bits (2 ^ n)) (Nat.bits n)` is bounded by one constant;
--   with `scaleChain_isDepthChain` and the unbounded plain complexity, in one conjunction.
#check @ZeroParadox.scaleChain_depth_vs_condK
-- Statement: CONTROL, for every `U` some sequence `g` has `n ≤ condK U (g n) (Nat.bits n)`.
#check @ZeroParadox.exists_seq_condK_ge_index

/-! ### § XII. Kolmogorov complexity against an `InfinitudeFloor ℕ`'s `cx`

`ZeroParadox/Valuation/KolmogorovValuation.lean`. -/

-- Statement: if the code `n ↦ encENat (cx n)` is computable (a hypothesis) and `U` is optimal, one `c`
--   has `plainK U (encENat (cx n)) ≤ plainKNat U n + c` for all `n`.
#check @ZeroParadox.plainK_cx_code_le
-- Statement: CONTROL, for an optimal `U` some `InfinitudeFloor ℕ` has a code `n ↦ encENat (cx n)` that
--   is not computable and for which no `c` has `plainK U (encENat (cx n)) ≤ plainKNat U n + c` for all
--   `n` (`ZeroParadox/Information/EnsembleTape.lean`).
#check @ZeroParadox.exists_infinitudeFloor_breaks_bridge
-- Statement: if a fibre of `cx` is infinite and `U` is optimal, no `c` has
--   `plainKNat U n ≤ plainK U (encENat (cx n)) + c` for all `n`.
#check @ZeroParadox.not_plainKNat_le_cx_code
-- Statement: for `v2` and an optimal `U`, the plain and conditional bounds from object to code hold
--   and the bounds back fail.
#check @ZeroParadox.v2_kolmogorov_one_way
-- Statement: for an optimal `U`, `plainKNat U (2 ^ k)` and `plainKNat U k` agree within one constant.
#check @ZeroParadox.plainKNat_two_pow_within_const
-- Statement: CONTROL, for an optimal `U` some `g : ℕ → BitString` is not bounded by `plainKNat U n + c`.
#check @ZeroParadox.exists_code_not_le_plainKNat
-- Statement: CONTROL, under `codeAvoidingMap` the bound back from `v2` holds with `c = 0`.
#check @ZeroParadox.codeAvoiding_reverse_holds
-- Reading: the bound runs from the object to the code of its valuation; run backwards it fails on
--   every infinite fibre, and along `2 ^ k`, where `k ↦ 2 ^ k` is a computable section of the
--   valuation, it runs both ways.
-- Statement: for a computable `g : ℕ → BitString` with `n ≤ |g n|` and an optimal `U`,
--   `(plainK U (g n)).toNat / |g n|` does not tend to `1`
--   (`ZeroParadox/Valuation/KolmogorovComputableBounds.lean`).
#check @ZeroParadox.computable_chain_ratio_not_one
-- Statement: for a fair `MLRandom` tape `w`, the ratio along `n ↦ cantorPrefix w n` tends to `1` and
--   that map is not computable.
#check @ZeroParadox.MLRandom_prefix_not_computable
-- Statement: for a computable `g : α → BitString` on a `Primcodable` carrier and an optimal `U`, one `c`
--   has `plainK U (g a) ≤ plainKNat U (encode a) + c` for all `a`.
#check @ZeroParadox.plainK_code_le_encode
-- Statement: for an `InfinitudeFloor ℕ` with `n ↦ (cx n).toNat` computable and an optimal `U`, no `c`
--   has `(cx n).toNat ≤ plainKNat U n + c` for all `n`.
#check @ZeroParadox.not_cx_le_plainKNat

/-! ### § XIII. Iterates of a computable step, and the pole corners on bit strings

`ZeroParadox/Computability/IterateComplexity.lean`. -/

-- Statement: for an optimal `U` and a computable `f` (a hypothesis), one `c` has
--   `condK U (f^[n] x) x ≤ plainKNat U n + c` for all `n` and `x`.
#check @ZeroParadox.condK_iterate_le
-- Statement: for a carrier `α` coded by computable `enc : α → BitString` with computable left inverse
--   `dec`, a computable `f : α → α` and an optimal `U`, one `c` has
--   `condK U (enc (f^[n] x)) (enc x) ≤ plainKNat U n + c` for all `n` and `x`; the `example` after it in
--   the home file instantiates it on every inhabited `Primcodable` carrier.
#check @ZeroParadox.condK_iterate_le_of_code
-- Statement: for every margin `C` some step count `n` has `condK U (f^[n] x) x + C ≤ n` for every `x`.
#check @ZeroParadox.condK_iterate_add_le_steps
-- Statement: CONTROL, for an optimal `U` some step breaks the bound; the `example` after it in the home
--   file shows that step is not computable.
#check @ZeroParadox.exists_step_not_condK_iterate_le
-- Statement: CONTROL, for every `U : Map` no `c` has
--   `condK U (Nat.bits (Nat.succ^[n] x)) (Nat.bits x) ≤ c` for all `n` and `x`: the `K(n)` term is needed.
#check @ZeroParadox.not_condK_succ_iterate_bounded
-- Statement: for every `U : Map` and `n`, `condK U (Nat.bits (Nat.succ^[n] 0)) (Nat.bits 0) =
--   plainKNat U n`: from `0` the successor attains the `K(n)` term.
#check @ZeroParadox.condK_succ_iterate_zero
-- Statement: for a computable `g : ℕ → BitString`, the bound to `g n` holds, the bound back holds
--   under a computable left inverse, and fails on an infinite fibre.
#check @ZeroParadox.code_bridge_cases
-- Statement: letterwise on bit strings, the bound back holds iff the pole corner is bijective.
#check @ZeroParadox.pole_corner_kolmogorov
-- Statement: for an optimal `U`, one `c` has, for every bit string `w`,
--   `plainK U (cornerWord Pole.cornerZero w) ≤ plainKNat U |w| + c` and
--   `plainKNat U |w| ≤ plainK U (cornerWord Pole.cornerZero w) + c`. Proof route: the zero corner's
--   image of `w` is the length-`|w|` prefix of the all-false tape, ⊥ of `ℕ → Bool`
--   (`cornerWord_cornerZero`, `cantorPrefix_const`), and `const_prefix_within_const` bounds that prefix
--   both ways (`ZeroParadox/Information/EnsembleTape.lean`).
open ZeroParadox Kolmogorov in
example (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ w : BitString,
      plainK U (cornerWord Pole.cornerZero w) ≤ plainKNat U w.length + (c : ℕ∞) ∧
        plainKNat U w.length ≤ plainK U (cornerWord Pole.cornerZero w) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := const_prefix_within_const U hU false
  refine ⟨c, fun w => ?_⟩
  rw [cornerWord_cornerZero]
  have h := hc w.length
  rw [cantorPrefix_const] at h
  exact h
-- Statement: the other collapsing corner. For an optimal `U`, one `c` has, for every bit string `w`,
--   `plainK U (cornerWord Pole.cornerInfty w) ≤ plainKNat U |w| + c` and
--   `plainKNat U |w| ≤ plainK U (cornerWord Pole.cornerInfty w) + c`. Proof route: the infinity
--   corner's image of `w` is the length-`|w|` prefix of the all-true tape, which is ⊤ of `ℕ → Bool`
--   (the top, not the least element; the next `example`), through `cornerWord_cornerInfty`,
--   `cantorPrefix_const` and `const_prefix_within_const` at `true`.
open ZeroParadox Kolmogorov in
example (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ w : BitString,
      plainK U (cornerWord Pole.cornerInfty w) ≤ plainKNat U w.length + (c : ℕ∞) ∧
        plainKNat U w.length ≤ plainK U (cornerWord Pole.cornerInfty w) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := const_prefix_within_const U hU true
  refine ⟨c, fun w => ?_⟩
  rw [cornerWord_cornerInfty]
  have h := hc w.length
  rw [cantorPrefix_const] at h
  exact h
-- Statement: the all-true tape is ⊤ of `ℕ → Bool` (pointwise order).
example : (⊤ : ℕ → Bool) = fun _ => true := rfl

/-! ### § XIV. Conservation of information under computable maps with random input

`ZeroParadox/Information/ConservationRandomInput.lean`. -/

-- Statement: for an optimal `U` and a computable two-argument `F`, one `c` has
--   `condK U (F s x) x ≤ condK U s x + c` for all `s` and `x`.
#check @ZeroParadox.condK_read_le_condK
-- Statement: for an optimal `U` and a fixed start `x`, `condK U (x ++ w↾t) x` and `plainK U (w↾t)` are
--   within one constant both ways, for every tape `w` and every `t`.
#check @ZeroParadox.copy_within_const
-- Statement: for an optimal `U`, a computable `f` and a Martin-Löf random fair tape `w`, firing `f` once
--   per success stays within `Nat.size t + c` of the start, and copying `w↾t` breaks every `K(t) + c`
--   at every start.
#check @ZeroParadox.clock_vs_copy
-- Statement: CONTROL, at ⊥ of `ℕ → Bool` the copy stays within `K(t) + c` for all `t` and `x`.
#check @ZeroParadox.bot_copy_within_count
-- Statement: for an optimal `U` and a Martin-Löf random fair tape `w`, against the one bound
--   `Nat.size t + c`: the clock run stays within it and the copy run breaks it at every start.
#check @ZeroParadox.clock_vs_copy_size
-- Statement: for an optimal `U` and a tape whose prefix map is computable, the copy stays within
--   `K(t) + c` for all `t` and `x`, with `c` depending on the tape.
#check @ZeroParadox.copy_within_count_of_computable
-- Statement: for an optimal `U`, one `c` has, at every depth `t` and start `x`, a length-`t` string `s`
--   with `t ≤ condK U (x ++ s) x + c`.
#check @ZeroParadox.ensemble_copy_has_heavy_branch

end ComputationCannotBeIndex
