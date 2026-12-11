import ZeroParadox.Settheory.Wall
import ZeroParadox.Die
import Mathlib.Computability.StateTransition
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Halting
import Mathlib.Tactic

/-!
# Occurrence — what it takes for the bottom to move, in the computational face

## Engineer's Take

My initial statement was that existence itself is a Turing machine. The active case here is
that claim, and we had not covered the others. We worked with the premise of the bottom being
empty, and the other reading is infinity. Anytime there is confusion like this we need to work
both concurrently, the bottom being empty and the bottom being infinity. Three possible routes
turns out to be binary, because the third is a self-referential object. What we end up with is
a version with continuing forward motion, the live one, along with a halted dead version. The
computability face takes the whole concept of the bottom and gives both, and that sounds very
familiar.

---

## Formal Overview
Modelled operationally as `f : σ → Option σ` (`none` = halted, `some s'` = next configuration), both
poles of the bottom appear: the EMPTY one as halting, the INFINITE one as divergence. Argument, prior
art and fences: `ZeroParadox/Computability/Occurrence.md`.
-/

namespace ZeroParadox

/-! ## § 0. ADJACENCY — what this carrier already is

**Read before adding anything here.** The carrier `f : σ → Option σ` is exactly Mathlib's
`StateTransition`, so the trichotomy, the trap and the fan-out results already hold of every Mathlib
Turing machine (enumerated in the ride-along), and
`StateTransition`'s own API is under-used. Adjacency, the asymptotic floor-directed results elsewhere
in the corpus, and why no bridge declaration should be built: `ZeroParadox/Computability/Occurrence.md`. -/

/-! ## § I. A machine is never "not yet started" -/

variable {σ : Type*} (f : σ → Option σ)

/-- From any configuration a machine has either halted or has a next configuration. There is
    no third case, and in particular no "exists but has not begun". A fact about the type
    `σ → Option σ`, not an assumption added to it. -/
theorem step_dichotomy (s : σ) : f s = none ∨ ∃ s', f s = some s' := by
  cases h : f s
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-- A machine that has not halted is, right now, taking a step. "Already running" is not an
    interpretation laid over the model; it is what not-halted means here. -/
theorem not_halted_means_stepping (s : σ) (h : f s ≠ none) : ∃ s', f s = some s' :=
  (step_dichotomy f s).resolve_left h

/-- There is no unstarted state: not-halted and no-next-configuration cannot both hold. DA-1 rejects
    this case (⊥ as a static description awaiting an external executor); here the two-valued head of
    `σ → Option σ` excludes it, and a third head value admits it (`forcing_needs_the_binary_split`). -/
theorem no_unstarted_state (s : σ) : ¬ (f s ≠ none ∧ ¬ ∃ s', f s = some s') := by
  rintro ⟨hne, hnex⟩
  exact hnex (not_halted_means_stepping f s hne)

/-! ## § II. The trichotomy — and the third case is the bottom

Whether the bottom is a self-LOOP or a RECURSION does not change the well-foundedness verdict, which
is what the results below turn on: **distinctness buys nothing.** Sources and the coalgebraic form:
`ZeroParadox/Computability/Occurrence.md`. -/

/-- Running in place: a self-looping configuration. Never halts, never changes.
    Note this is `s` being a **fixed point of the step function** — the same shape as
    `AbstractSelfApp.fixed_bot`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: names the self-looping configuration of a state-transition function as a first-class predicate, so the trichotomy below and the trap result can be stated about it. Mathlib has `Reaches`/`eval` but no name for "steps to itself".
def LoopsInPlace (s : σ) : Prop := f s = some s

/-- The exhaustive cases at a single configuration: halted, looping in place, or stepping
    onward. The middle case is not a third route — it is the self-referential object itself.

    **Read this before asking how the first two cases differ — it is the question this file gets asked
    most, and the answer lives five sections away in § VI.**

    All three are distinct **as states**: `f s = none`, `f s = some s`, and `f s = some s'` with
    `s' ≠ s` are different facts under any dynamics. But under a **FUNCTION** the first two share a
    **FATE**: `loop_is_a_trap` and `eval_of_halted` each give a *singleton* reachable set, so halted
    and self-looping both go nowhere and are terminal alike. Only under a **RELATION** can the
    self-loop retain the possibility of moving — `nondeterministic_escapes_the_trap` exhibits a
    relation where `s` loops **and** reaches something else.

    So "could this still move?" is a **modal** question, and within this trichotomy the framework
    encodes that modality as the **function-vs-relation choice**.

    ⚠ **The choice is not the ONLY encoding of that modality.** § VI-c
    exhibits a deterministic case: a function with **no fixed point anywhere** whose observable
    projection never changes (`carry`). `LoopsInPlace` demands the state return to *itself*; add any
    accumulating component and there is no fixed point, so § III's results do not apply. Such a state
    is in the THIRD case at every step and still shows nothing forever. The trichotomy sorts states,
    not observables. That is why § III's NO-GO is powered by
    determinism rather than by the self-loop (§ VI states it: *"the obstruction of § III is the absence
    of fan-out, not the presence of a fixed point"*), and why the trichotomy is genuinely three-valued
    **only** in the non-deterministic setting — make the step single-valued and the **self-loop** is
    a relabelled trap. ⚠ **Not the third case** — § VI-c's `carry` is in the third case at every
    state, under a function, with an infinite reachable set (its run never repeats a state: the
    injectivity `example` after `carry_no_selfloop`). Cases 1 and 2 share a fate under a
    function; case 3 does not. -/
theorem machine_trichotomy (s : σ) :
    f s = none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s := by
  unfold LoopsInPlace
  rcases step_dichotomy f s with h | ⟨s', h⟩
  · exact Or.inl h
  · by_cases hs : s' = s
    · subst hs; exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨s', h, hs⟩)

/-- `Statement:` if `machine_trichotomy` holds for every `f : σ → Option σ` and every `s : σ`, over
    every `σ : Type`, excluded middle holds; the reduction runs on `σ = Prop`, the constant step to
    `p`, at `s = True`. -/
theorem em_of_machine_trichotomy
    (h : ∀ (σ : Type) (f : σ → Option σ) (s : σ),
      f s = none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s) :
    ∀ p : Prop, p ∨ ¬ p := by
  intro p
  rcases h Prop (fun _ => some p) True with h | h | ⟨s', h, hne⟩
  · cases h
  · exact Or.inl ((Option.some_inj.mp h).symm ▸ trivial)
  · obtain rfl : p = s' := Option.some_inj.mp h
    exact Or.inr fun hp => hne (eq_true hp)

-- The `DecidableEq` binder is kept in the type on purpose: the proof cases on `decEq`, and the
-- PurityCheck prints the footprint that binder buys.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with `DecidableEq σ`, the same trichotomy, with no `by_cases` on `s' = s`. -/
theorem machine_trichotomy_of_decidableEq [DecidableEq σ] (s : σ) :
    f s = none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s := by
  cases hf : f s with
  | none => exact Or.inl rfl
  | some s' =>
    cases decEq s' s with
    | isTrue h => exact Or.inr (Or.inl (show f s = some s by rw [hf, h]))
    | isFalse h => exact Or.inr (Or.inr ⟨s', rfl, h⟩)

/-! ## § III. The loop is a trap — and the NO-GO that follows -/

/-- A self-looping configuration can never be left: everything reachable from it is it. -/
theorem loop_is_a_trap {s t : σ} (hloop : LoopsInPlace f s)
    (h : StateTransition.Reaches f s t) : t = s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      subst ih
      rw [hloop] at hstep
      exact (Option.mem_some_iff.mp hstep).symm

/-- The requirements ZP-K places on the computational bottom, stated over one machine: it is
    the fixed point of its own step (the live, self-referential reading), and the snap departs
    from it. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: bundles the framework's own two requirements on the computational bottom so their joint satisfiability can be decided. Framework-specific by construction; no Mathlib notion corresponds.
structure IsComputationalBottom (s : σ) : Prop where
  /-- The live reading: `s` is a fixed point of the dynamics. -/
  fixed : f s = some s
  /-- The snap: something reachable from `s` is not `s`. -/
  departs : ∃ t, StateTransition.Reaches f s t ∧ t ≠ s

/-- **NO-GO.** The two requirements are jointly unsatisfiable: no single deterministic machine
    hosts a bottom that is both its own fixed point and departed from. The same shape as
    `f_snap_impossible` (no snap in an ordered field), now for machines.

    This says which commitment has to give, not that the framework is wrong. Its own answer
    lies elsewhere — the arc returns to a *different instantiation* (DA-2), which denies the
    single-machine premise rather than either of the two requirements. -/
theorem machine_snap_impossible (s : σ) : ¬ IsComputationalBottom f s := by
  rintro ⟨hfix, t, hreach, hne⟩
  exact hne (loop_is_a_trap f hfix hreach)

/-! ## § IV. The inversion — the dead bottom yields, the live bottom withholds -/

/-- A halted configuration evaluates, to itself. The DEAD bottom yields a value. -/
theorem eval_of_halted (s : σ) (h : f s = none) : s ∈ StateTransition.eval f s :=
  StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, h⟩

/-- A self-looping configuration has an empty evaluation. The LIVE bottom yields nothing. -/
theorem eval_of_loop_is_empty (s : σ) (hloop : LoopsInPlace f s) :
    ∀ b, b ∉ StateTransition.eval f s := by
  intro b hb
  obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.mp hb
  have hbs : b = s := loop_is_a_trap f hloop hreach
  subst hbs
  rw [hloop] at hnone
  exact absurd hnone (by simp)

/-- The inversion in one statement: the bottom that has stopped gives you something; the
    bottom that never stops gives you nothing. Halting and looping are the 0 and ∞ readings of
    the computational bottom, and what each *yields* is the opposite of what it *is*.

    **Fence:** a shared shape, not a Lean identity. Nothing here equates a machine
    configuration with a 2-adic point; the type boundary is not crossed. -/
theorem dead_yields_live_withholds (s : σ) :
    (f s = none → s ∈ StateTransition.eval f s) ∧
    (LoopsInPlace f s → ∀ b, b ∉ StateTransition.eval f s) :=
  ⟨eval_of_halted f s, eval_of_loop_is_empty f s⟩

/-- What survives when the departure requirement is dropped: a coherent object. The bottom is
    the live fixed point, it is a trap, and it yields nothing. It simply never snaps. -/
theorem the_live_bottom_is_coherent (s : σ) (hfix : f s = some s) :
    LoopsInPlace f s ∧ (∀ t, StateTransition.Reaches f s t → t = s)
      ∧ (∀ b, b ∉ StateTransition.eval f s) :=
  ⟨hfix, fun _ h => loop_is_a_trap f hfix h, eval_of_loop_is_empty f s hfix⟩

/-- **BOTH POLES AT ONCE — across charts, at the self-referential point.**

    A self-looping configuration is simultaneously **ZERO** in the output chart (its evaluation
    is empty: it yields nothing) and **INFINITY** in the step chart (it never halts: it runs
    forever). The readings do not conflict, because they are different measurements of one
    object.

    This is the computability face's version of the framework's pole coincidence. The
    valuation face's coincidence is `infinitude_forces_infinite_complexity`
    (`ZeroParadox/Valuation/InfinitudeFloor.lean`): the floor's complexity is `⊤`, at the floor
    itself. Its drift, one sequence converging to the floor while its complexity ascends to `⊤`,
    is `pole_inversion`, which is not the coincidence witness.

    **Note what this does NOT contradict.** Halted and looping are exclusive *within the step
    chart* — `f s` is single-valued, and no amount of non-determinism changes that (halting
    means no successor, looping means a successor). The coincidence is across charts, never
    inside one. -/
theorem selfloop_is_zero_and_infinity (s : σ) (h : LoopsInPlace f s) :
    (∀ b, b ∉ StateTransition.eval f s) ∧ (f s ≠ none) := by
  refine ⟨eval_of_loop_is_empty f s h, ?_⟩
  rw [h]; simp

/-! ## § IV-b. The bridge — live/dead has the SHAPE of the well-foundedness divide (one direction)

**Live ⟹ the step relation is not well-founded, and that single implication is all that is proved**
(`live_step_not_wellFounded` below). Neither converse holds. Why each fails, and what does and does
not import across the correspondence: `ZeroParadox/Computability/Occurrence.md`. -/

/-- **The bridge — ONE DIRECTION ONLY.** A live (self-looping) configuration makes the machine's
    step relation non-well-founded — the same obstruction `floor_not_wellFounded` records for
    `selfApp`.

    **That single implication is all that is proved.** The converse fails, and "dead" does NOT
    yield a well-founded relation: `eval_of_halted` is about ONE configuration while
    well-foundedness is a property of the whole relation, and the `ascent_wellFounded` half of
    `snap_crosses_boundary` is not reachable from here (see the note above). So this is the same
    SHAPE as the framework's ν/μ divide seen at a different level — never an identity between
    them, and never a licence to run a ν/μ argument on the step relation. -/
theorem live_step_not_wellFounded (s : σ) (hloop : LoopsInPlace f s) :
    ¬ WellFounded (fun a b : σ => b ∈ f a) := by
  intro hwf
  exact wf_no_selfloop hwf s (by rw [hloop]; rfl)

/-- The inversion of § IV, read through the bridge — stated at the level where the vocabulary
    actually applies. The live branch is relational: a self-loop makes the **whole step
    relation** non-well-founded (the ν / corecursion side), and such a configuration yields
    nothing. The dead branch is only that a halted configuration yields its value — **not** a
    claim that the relation is well-founded, which one halting configuration cannot establish
    (see the § IV-b note; "recursive"/"corecursive" are properties of the coalgebra, never of a
    single state). So this is the one proved direction of the recursion/corecursion divide
    (Taylor; Adámek-Milius-Moss, cited in the CLAIMS convergence ledger), and it is why the dead
    bottom gives something while the live one withholds. -/
theorem inversion_is_the_wf_divide (s : σ) :
    (f s = none → s ∈ StateTransition.eval f s) ∧
    (LoopsInPlace f s → ¬ WellFounded (fun a b : σ => b ∈ f a)
        ∧ ∀ b, b ∉ StateTransition.eval f s) :=
  ⟨eval_of_halted f s, fun h => ⟨live_step_not_wellFounded f s h, eval_of_loop_is_empty f s h⟩⟩

/-- **A second limit on what the bridge carries: self-loops need NOT be unique.** A machine can
    fix two distinct configurations, so its step relation is not a `QuineHost`-shaped object —
    the uniqueness clause fails. Non-well-foundedness transfers; Quine-atom *uniqueness* does
    not, and no argument from ZP-J's uniqueness may be run on a machine's step relation. -/
theorem loops_not_unique : ∃ g : Bool → Option Bool, ∃ a b : Bool,
    LoopsInPlace g a ∧ LoopsInPlace g b ∧ a ≠ b :=
  ⟨fun x => some x, true, false, rfl, rfl, by decide⟩

/-! ## § IV-c. The pole swap — the inversion, at the level of machines

`Miniature.lean` § IV carries `swap_involutive` and `collapse_irreversible` over the
two-element pole. The computational pole (halted / loops-in-place) carries the same pair. The
involution below preserves the pole as a set, exchanges its two elements, and fixes its interior
pointwise; `rInv` maps its seam `‖x‖ = 1` to itself, fixing only `x⁻¹ = x` (`sNorm_rInv`, `rInv_coe_ne`).

**Level fence (load-bearing).** `rInv` is an automorphism *of the sphere* — one object moved
within itself. `flipPoles` is an automorphism *of the space of machines*: a halting machine
and its flip behave differently and are not one machine seen twice. So this is the same
**shape** at a different **level**, a further member of the family (MC-1), never an identity.
No cross-type `=` is asserted or available. -/

section PoleSwap

variable [DecidableEq σ]

/-- A configuration is EXTREMAL when it sits at one of the two poles: halted, or looping in
    place. Everything else makes progress. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: names the two-element computational pole (halted or self-looping) as a predicate so the swap below can be shown to preserve it as a set. Mathlib has no notion of "at one of the two extremes of a state-transition function".
def Extremal (s : σ) : Prop := f s = none ∨ LoopsInPlace f s

/-- Exchange the poles: halted becomes a self-loop, a self-loop becomes halted, and a
    configuration that steps onward is left alone. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: the computational analogue of `rInv` / `swap` — an involution on step functions exchanging the halted and self-looping poles while fixing the interior. Mathlib has no such operation on `σ → Option σ`.
def flipPoles (g : σ → Option σ) : σ → Option σ := fun s =>
  if g s = none then some s else if g s = some s then none else g s

/-- Doing it twice is the identity — the same property `swap_involutive` records for the
    four-corner pole. -/
theorem flipPoles_involutive (g : σ → Option σ) (s : σ) :
    flipPoles (flipPoles g) s = g s := by
  unfold flipPoles
  by_cases h0 : g s = none
  · simp [h0]
  · by_cases h1 : g s = some s
    · simp [h1]
    · simp [h0, h1]

/-- Dead becomes live. -/
theorem flip_dead_to_live (g : σ → Option σ) (s : σ) (h : g s = none) :
    LoopsInPlace (flipPoles g) s := by
  unfold LoopsInPlace flipPoles; simp [h]

/-- Live becomes dead. -/
theorem flip_live_to_dead (g : σ → Option σ) (s : σ) (h : LoopsInPlace g s) :
    flipPoles g s = none := by
  unfold flipPoles; rw [h]; simp

/-- **The interior is fixed.** A configuration stepping onward to something else is untouched,
    pointwise. `rInv` maps its seam `‖x‖ = 1` onto itself (`sNorm_rInv`, `rInv_involutive`) and
    fixes on it only the points with `x⁻¹ = x` (`rInv_coe_ne`). -/
theorem flipPoles_fixes_progress (g : σ → Option σ) (s t : σ)
    (h : g s = some t) (hne : t ≠ s) : flipPoles g s = g s := by
  unfold flipPoles; rw [h]; simp [hne, Option.some_ne_none]

/-- **The pole is preserved as a set.** Extremal stays extremal: the swap permutes the two
    poles rather than entering or leaving the pole. -/
theorem flipPoles_preserves_extremal (g : σ → Option σ) (s : σ) :
    Extremal g s ↔ Extremal (flipPoles g) s := by
  unfold Extremal LoopsInPlace flipPoles
  by_cases h0 : g s = none
  · simp [h0]
  · by_cases h1 : g s = some s
    · simp [h1]
    · simp [h0, h1]

end PoleSwap

/-! ## § VI. The fan-out — and what actually blocks the snap

`fan_out` in `ZeroParadox/Miniature.lean` (three incomparable successors) sits alongside
`pole_cannot_fan : Fintype.card Pole = 2`: **the two-element pole cannot hold the branching
field**; the theorems below say why that matters. A configuration can sit off the halted-or-looping
set `Extremal` (`machine_trichotomy`'s third case), and under § VI-c's `carry` every step lands off it.

The reading this section supports: `machine_snap_impossible` (§ III) is powered by
DETERMINISM, not by the self-loop. It is `pole_cannot_fan` in machine vocabulary. -/

/-- A deterministic step admits at most one successor: there is no fan-out to be had. -/
theorem deterministic_has_no_fanout (s t u : σ)
    (ht : f s = some t) (hu : f s = some u) : t = u := by
  rw [ht] at hu; exact Option.some_injective _ hu

/-- **The escape.** Drop determinism and a configuration may self-loop AND reach something
    else. So the obstruction of § III is the absence of fan-out, not the presence of a fixed
    point — and the branching field is where a departure could come from. -/
theorem nondeterministic_escapes_the_trap :
    ∃ R : Bool → Bool → Prop, ∃ s t : Bool, R s s ∧ R s t ∧ t ≠ s :=
  ⟨fun _ _ => True, true, false, trivial, trivial, by decide⟩

/-! ## § V. Occurrence is halting — hence undecidable -/

open Nat.Partrec Nat.Partrec.Code

/-- Occurrence in the computational face: some step at which the observable state changes.
    **This identification is a modelling choice, not a theorem.** -/
-- [ZP-CUSTOM] no Mathlib analog | reason: names the framework's "the transition fires" as a step-indexed predicate on codes, so the classical halting results can be applied to it. The identification is the framework's; Mathlib has the halting predicate but not this reading of it.
def Occurs (c : Code) (n : ℕ) : Prop := ∃ k, evaln k c n ≠ Option.none

/-- Occurrence is halting: the step where `none` becomes `some` exists exactly when the
    computation is defined. -/
theorem occurs_iff_halts (c : Code) (n : ℕ) : Occurs c n ↔ (eval c n).Dom := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
    exact Part.dom_iff_mem.mpr ⟨x, evaln_sound (by rw [hx]; rfl)⟩
  · intro hdom
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := evaln_complete.mp hx
    exact ⟨k, by intro hnone; rw [hnone] at hk; exact absurd hk (by simp)⟩

/-- **Whether the snap occurs is undecidable.** No algorithm decides, of an arbitrary
    computation, whether it ever changes observable state. The undecidability of halting is
    conventionally credited to Turing (1936; that paper was not consulted here); the proof uses
    Mathlib's `ComputablePred.halting_problem`, and the reduction is the identification above. -/
theorem occurrence_undecidable (n : ℕ) :
    ¬ ComputablePred (fun c : Code => Occurs c n) := by
  intro h
  apply ComputablePred.halting_problem n
  have hEq : (fun c : Code => Occurs c n) = (fun c : Code => (eval c n).Dom) := by
    funext c; exact propext (occurs_iff_halts c n)
  rwa [hEq] at h

/-- The asymmetry, mirroring the snap's own one-wayness: occurrence is semi-decidable — if it
    fires you will eventually see it — while non-occurrence is not even semi-decidable. What
    can be witnessed runs one way only. -/
theorem occurrence_semidecidable_nonoccurrence_not (n : ℕ) :
    REPred (fun c : Code => Occurs c n) ∧ ¬ REPred (fun c : Code => ¬ Occurs c n) := by
  have hEq : (fun c : Code => Occurs c n) = (fun c : Code => (eval c n).Dom) := by
    funext c; exact propext (occurs_iff_halts c n)
  refine ⟨by rw [hEq]; exact ComputablePred.halting_problem_re n, ?_⟩
  intro h
  apply ComputablePred.halting_problem_not_re n
  have hNeg : (fun c : Code => ¬ Occurs c n) = (fun c : Code => ¬ (eval c n).Dom) := by
    funext c; exact propext (not_congr (occurs_iff_halts c n))
  rwa [hNeg] at h

/-! ## § VI-b. THE REQUIREMENTS — what must hold IF execution occurs

Everything above is unconditional: an obstruction, an escape, a classification. This section
states the conditional form, which is what the framework actually needs. It does not claim the
snap fires. It says **what has to be true of the model if it does.**

The framework's own commitments are the two hypotheses: the bottom is a fixed point of its own
self-application (`AbstractSelfApp.fixed_bot`), and the snap departs from it (DA-1/DA-2). Hold
both and the conclusions below follow — they are not further assumptions. -/

/-- **THE REQUIREMENT.** If the bottom is a fixed point of its own dynamics AND execution
    occurs from it, then the dynamics **branches at the bottom**: `s` has two distinct
    successors. Stated over a relation so that multi-valuedness is available rather than
    assumed away.

    This is the positive form of `machine_snap_impossible`: not "the snap cannot happen" but
    "if it happens, the bottom is a branch point." -/
theorem execution_requires_branching {σ : Type*} (R : σ → σ → Prop) (s : σ)
    (hfix : R s s) (hdep : ∃ t, R s t ∧ t ≠ s) :
    ∃ t u, R s t ∧ R s u ∧ t ≠ u := by
  obtain ⟨t, hRt, hne⟩ := hdep
  exact ⟨t, s, hRt, hfix, hne⟩

/-- **AND THEREFORE THE DYNAMICS IS NOT A FUNCTION.** No single-valued step relation can meet
    the requirement. This is `machine_snap_impossible` restated as a condition on the MODEL
    rather than as an obstruction to the framework: a step function is the wrong shape for a
    bottom that both is its own fixed point and departs. -/
theorem execution_requires_nondeterminism (s : σ)
    (hfix : LoopsInPlace f s) (hdep : ∃ t, StateTransition.Reaches f s t ∧ t ≠ s) :
    False := by
  obtain ⟨t, hreach, hne⟩ := hdep
  exact hne (loop_is_a_trap f hfix hreach)

/-! **The full requirement list, for the record.** Given the framework's two commitments — the
bottom is its own fixed point, and execution occurs from it — the model must satisfy:

1. **Branching at the bottom**, arity ≥ 2 (`execution_requires_branching`).
2. **A non-functional dynamics** — no `σ → Option σ` will do (`execution_requires_nondeterminism`).
3. **Undecidability of the firing** — no algorithm decides whether it occurs
   (`occurrence_undecidable`); occurrence is semi-decidable, confirmed by running the code until
   it halts, and non-occurrence is not (`occurrence_semidecidable_nonoccurrence_not`).
4. **Both poles at the bottom, across charts** — zero output, infinite duration
   (`selfloop_is_zero_and_infinity`).

Items 1 and 2 are requirements on the carrier; 3 and 4 hold regardless. None of them asserts
that execution occurs — that remains the framework's commitment, and `l_inf`'s docstring is
the honest statement of where the argument for it stops. -/

/-! ## § VI-c. STUTTERING — a deterministic case the function-vs-relation framing misses

A function with **no fixed point anywhere** can still hold its observable constant forever, so
`loop_is_a_trap` and `machine_snap_impossible` do not apply to it. `carry` below witnesses that, and
`stutter_obs_const` records that this is a NO-GO rather than a route to the snap. Argument, the two
readings that disagree about `carry`, and prior art: `ZeroParadox/Computability/Occurrence.md`. -/

/-- **`Statement:` every step leaves the observable unchanged.** The stutter condition, as an
explicit hypothesis rather than a property baked into a carrier. -/
def Stutters {σ α : Type*} (f : σ → Option σ) (obs : σ → α) : Prop :=
  ∀ s s', f s = some s' → obs s' = obs s

/-- **`Statement:` a stuttering machine's observable is constant on its whole reachable set.** -/
theorem stutter_obs_const {σ α : Type*} (f : σ → Option σ) (obs : σ → α)
    (h : Stutters f obs) {s t : σ} (hr : StateTransition.Reaches f s t) : obs t = obs s := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih => rw [h _ _ hstep]; exact ih

/-- The witness: a deterministic step carrying an accumulating index. -/
def carry : Bool × ℕ → Option (Bool × ℕ) := fun p => some (p.1, p.2 + 1)

/-- **`Statement:` it has NO self-loop at any state** — so `loop_is_a_trap` and
`machine_snap_impossible`, which both require `f s = some s`, do not apply to it. -/
theorem carry_no_selfloop (p : Bool × ℕ) : ¬ LoopsInPlace carry p := by
  intro h
  have h2 := congrArg Prod.snd (Option.some_injective _ h)
  simp at h2

-- Statement: `carry`'s run never repeats a state: `n ↦` the `n`-fold step from `some p` is injective.
example (p : Bool × ℕ) :
    Function.Injective (fun n : ℕ => (fun o : Option (Bool × ℕ) => o.bind carry)^[n] (some p)) := by
  have h : ∀ n : ℕ, (fun o : Option (Bool × ℕ) => o.bind carry)^[n] (some p) = some (p.1, p.2 + n) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp [carry, Nat.add_assoc]
  intro m n hmn
  simp only [h, Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff, true_and] at hmn
  exact hmn

/-- **`Statement:` and it never halts.** -/
theorem carry_never_halts (p : Bool × ℕ) : carry p ≠ Option.none := by
  simp only [carry]; exact Option.some_ne_none _

/-- **`Statement:` every one of its steps is a stutter.** -/
theorem carry_stutters : Stutters carry Prod.fst := by
  intro s s' h
  simp only [carry, Option.some.injEq] at h
  rw [← h]

/-- **`Statement:` stepping onward forever, showing nothing.** At every state `carry` is in the
trichotomy's THIRD case — stepping onward to something genuinely different — and yet nothing
reachable from it ever shows anything new. Deterministic, never halting, no fixed point, observably
stationary.

`Reading:` conjecture (Tim, 2026-08-06), not proved here: the framework reads this as the honest
shape of a divergent bottom: not a machine trapped at a fixed point, but one whose state advances
forever while what it presents does not. The theorem is about `carry` only. Whether the bottom's
*own* observable ever changes is untouched by this and is not settled anywhere in this file;
`l_inf`'s docstring records that unbounded surprisal does not settle it either. -/
theorem carry_steps_onward_forever_yet_shows_nothing (p : Bool × ℕ) :
    (∃ q, carry p = some q ∧ q ≠ p)
      ∧ (∀ t, StateTransition.Reaches carry p t → t.1 = p.1) := by
  refine ⟨⟨(p.1, p.2 + 1), rfl, ?_⟩,
    fun t hr => stutter_obs_const carry Prod.fst carry_stutters hr⟩
  intro h
  have h2 := congrArg Prod.snd h
  simp at h2

/-! ## § VI-d. CLOCK AND DIAL — `carry` as an interleaving pairing

`carry` is the die's interleaving pairing (`Motion.aprod`, `ZeroParadox/Die.lean`) of a dial that
never steps with a clock that steps `n ↦ n + 1`. The map `dialClockMap` formalizes the
implementation mapping of Chalmers § 4; its Reading is at `dialClockMap_surjective_iff`. -/

/-- `Statement:` the clock: `Motion.ofFun Nat.succ` on `ℕ`, UP the identity, OVER `n ↦ n + 1`. -/
def clockMotion : Motion ℕ := Motion.ofFun Nat.succ

/-- `Statement:` the dial on `D`: UP the identity, no step. -/
def dialMotion (D : Type) : Motion D := Motion.ofTotal id (fun _ => rfl) (fun _ _ => False)

/-- `Statement:` in dial × clock, `(d, n)` steps to `(d', m)` iff `d' = d` and `m = n + 1`. -/
theorem dialClock_step_iff {D : Type} (d d' : D) (n m : ℕ) :
    ((dialMotion D).aprod clockMotion).step (d, n) (d', m) ↔ d' = d ∧ m = n + 1 := by
  show Prod.GameAdd _ _ _ _ ↔ _
  rw [Prod.gameAdd_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h1, h2⟩)
    · exact h.elim
    · exact ⟨h2.symm, h1⟩
  · rintro ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩

/-- `Statement:` UP of dial × clock sends every `p` to `Part.some p`. -/
theorem dialClock_up {D : Type} (p : D × ℕ) :
    ((dialMotion D).aprod clockMotion).up p = Part.some p := by
  show Motion.upPair (Part.some p.1) (Part.some p.2) = _
  rw [Motion.upPair_some]

/-- `Statement:` with `D = Bool`, the step of dial × clock equals the step of
`Motion.ofPartialFun carry`. -/
theorem dialClock_step_eq_carry :
    ((dialMotion Bool).aprod clockMotion).step = (Motion.ofPartialFun carry).step := by
  funext p q
  obtain ⟨d, n⟩ := p; obtain ⟨d', m⟩ := q
  apply propext
  rw [dialClock_step_iff]
  show _ ↔ carry (d, n) = some (d', m)
  simp only [carry, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- `Statement:` with `D = Bool`, the UP of dial × clock equals the UP of
`Motion.ofPartialFun carry`. -/
theorem dialClock_up_eq_carry :
    ((dialMotion Bool).aprod clockMotion).up = (Motion.ofPartialFun carry).up := by
  funext p; rw [dialClock_up]; rfl

/-- `Statement:` the identity is a `Motion.StrictIso` from dial(`Bool`) × clock to
`Motion.ofPartialFun carry`. -/
def dialClockIsoCarry :
    Motion.StrictIso ((dialMotion Bool).aprod clockMotion) (Motion.ofPartialFun carry) where
  hom := ⟨id, fun h => by rw [← dialClock_step_eq_carry]; exact h,
    fun p => by show Part.some p = _; rw [dialClock_up, Part.map_some]; rfl⟩
  inv := ⟨id, fun h => by rw [dialClock_step_eq_carry]; exact h,
    fun p => by rw [dialClock_up]; show Part.some p = (Part.some p).map id; rw [Part.map_some]; rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Statement:` `(dialMotion Bool).aprod clockMotion = Motion.ofPartialFun carry`. -/
theorem dialClock_eq_carry : (dialMotion Bool).aprod clockMotion = Motion.ofPartialFun carry := by
  have h1 := dialClock_up_eq_carry
  have h2 := dialClock_step_eq_carry
  cases h : (dialMotion Bool).aprod clockMotion
  cases h' : Motion.ofPartialFun carry
  rw [h, h'] at h1 h2
  simp only at h1 h2
  subst h1; subst h2; rfl

/-- `Statement:` under the graph `y = g x` of `g`, `a` reaches `b` iff `g^[n] a = b` for some `n`. -/
theorem reflTransGen_fun_graph_iff {Q : Type} (g : Q → Q) (a b : Q) :
    Relation.ReflTransGen (fun x y => y = g x) a b ↔ ∃ n, g^[n] a = b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, hbc]⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact .refl
    | succ k ih => exact ih.tail (Function.iterate_succ_apply' g k a)

/-- `Statement:` under the graph of `Nat.succ`, `n` reaches `m` iff `n ≤ m`. -/
theorem reflTransGen_succ_graph_iff (n m : ℕ) :
    Relation.ReflTransGen (fun x y : ℕ => y = Nat.succ x) n m ↔ n ≤ m := by
  rw [reflTransGen_fun_graph_iff]
  constructor
  · rintro ⟨k, rfl⟩; rw [Nat.succ_iterate]; omega
  · intro h; exact ⟨m - n, by rw [Nat.succ_iterate]; omega⟩

/-- `Statement:` under the empty relation, `d` reaches `d'` iff `d = d'`. -/
theorem reflTransGen_false_iff {D : Type} (d d' : D) :
    Relation.ReflTransGen (fun _ _ : D => False) d d' ↔ d = d' := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact hbc.elim
  · rintro rfl; exact .refl

/-- `Statement:` in dial × clock, `(d, n)` reaches `(d', m)` iff `d = d'` and `n ≤ m`.
From `Motion.rtg_gameAdd_iff` (`ZeroParadox/Die.lean`, the corpus copy of the prepared Mathlib
lemma `Prod.reflTransGen_gameAdd_iff`). -/
theorem dialClock_reach_iff {D : Type} (d d' : D) (n m : ℕ) :
    Relation.ReflTransGen ((dialMotion D).aprod clockMotion).step (d, n) (d', m) ↔
      d = d' ∧ n ≤ m := by
  show Relation.ReflTransGen (Prod.GameAdd _ _) _ _ ↔ _
  rw [Motion.rtg_gameAdd_iff]
  exact and_congr (reflTransGen_false_iff d d') (reflTransGen_succ_graph_iff n m)

/-- `Statement:` `dialClockMap g s (d, n) = g^[n] (s d)`. -/
def dialClockMap {D Q : Type} (g : Q → Q) (s : D → Q) : D × ℕ → Q := fun p => g^[p.2] (s p.1)

/-- `Statement:` `dialClockMap g s` is a `Motion.Hom` from dial × clock to `Motion.ofFun g`. -/
def dialClockMapHom {D Q : Type} (g : Q → Q) (s : D → Q) :
    Motion.Hom ((dialMotion D).aprod clockMotion) (Motion.ofFun g) :=
  ⟨dialClockMap g s, fun {a b} h => by
    obtain ⟨d, n⟩ := a; obtain ⟨d', m⟩ := b
    obtain ⟨h1, h2⟩ := (dialClock_step_iff d d' n m).1 h
    show g^[m] (s d') = g (g^[n] (s d))
    rw [h1, h2]
    exact Function.iterate_succ_apply' g n (s d),
   fun p => by
    rw [dialClock_up, Part.map_some]; rfl⟩

/-- `Statement:` `Motion.StepBack` holds for `dialClockMap g s` from dial × clock to
`Motion.ofFun g`. -/
theorem dialClockMap_stepBack {D Q : Type} (g : Q → Q) (s : D → Q) :
    Motion.StepBack ((dialMotion D).aprod clockMotion) (Motion.ofFun g) (dialClockMap g s) := by
  rintro ⟨d, n⟩ c (hc : c = g (g^[n] (s d)))
  exact ⟨(d, n + 1), (dialClock_step_iff d d n (n + 1)).2 ⟨rfl, rfl⟩,
    by rw [hc]; exact Function.iterate_succ_apply' g n (s d)⟩

/-- `Statement:` the range of `dialClockMap g s` is the set of `q` reached from `s d` in
`Motion.ofFun g`, for some `d`. -/
theorem range_dialClockMap {D Q : Type} (g : Q → Q) (s : D → Q) :
    Set.range (dialClockMap g s) =
      {q | ∃ d, Relation.ReflTransGen (Motion.ofFun g).step (s d) q} := by
  ext q
  constructor
  · rintro ⟨⟨d, n⟩, rfl⟩; exact ⟨d, (reflTransGen_fun_graph_iff g _ _).2 ⟨n, rfl⟩⟩
  · rintro ⟨d, h⟩
    obtain ⟨n, hn⟩ := (reflTransGen_fun_graph_iff g _ _).1 h
    exact ⟨(d, n), hn⟩

/-- `Statement:` onto iff every `q` is reached from some `s d` in `Motion.ofFun g`. `Reading:`
formalizes the § 4 Claim of Chalmers, "Does a Rock Implement Every Finite-State Automaton?",
Synthese 108 (1996) 309–333: *"Every physical system containing a clock and a dial will implement
every inputless FSA."* Not new mathematics. -/
theorem dialClockMap_surjective_iff {D Q : Type} (g : Q → Q) (s : D → Q) :
    Function.Surjective (dialClockMap g s) ↔
      ∀ q, ∃ d, Relation.ReflTransGen (Motion.ofFun g).step (s d) q := by
  rw [← Set.range_eq_univ, range_dialClockMap, Set.eq_univ_iff_forall]; rfl

/-- `Statement:` `dialClockMap g id` is onto, for every `g : Q → Q`.
`Reading:` Chalmers' § 4 Claim (cited at `dialClockMap_surjective_iff`) with one dial value per
state. -/
theorem dialClockMap_id_surjective {Q : Type} (g : Q → Q) :
    Function.Surjective (dialClockMap g (id : Q → Q)) :=
  (dialClockMap_surjective_iff g id).2 fun q => ⟨q, .refl⟩

/-- `Statement:` CONTROL: no `s : Bool → Fin 3` makes `dialClockMap id s` onto. -/
theorem dialClockMap_control_bool_fin3 :
    ¬ ∃ s : Bool → Fin 3, Function.Surjective (dialClockMap id s) := by
  rintro ⟨s, hs⟩
  have hs' : Function.Surjective s := fun q => by
    obtain ⟨⟨d, n⟩, h⟩ := hs q
    exact ⟨d, by simpa [dialClockMap, Function.iterate_id] using h⟩
  have := Fintype.card_le_of_surjective s hs'
  simp at this

/-- `Statement:` the kernel of `dialClockMap g s` is `StepCompat` on dial × clock
(`Motion.Hom.stepCompat_ker`). -/
theorem dialClockMap_ker_stepCompat {D Q : Type} (g : Q → Q) (s : D → Q) :
    ((dialMotion D).aprod clockMotion).StepCompat (Setoid.ker (dialClockMap g s)) :=
  Motion.Hom.stepCompat_ker (dialClockMapHom g s) (dialClockMap_stepBack g s)

/-- `Statement:` the quotient by the kernel of `dialClockMap g s` is equivalent to its range
(Mathlib `Setoid.quotientKerEquivRange`). -/
noncomputable def dialClockMapKerEquivRange {D Q : Type} (g : Q → Q) (s : D → Q) :
    Quotient (Setoid.ker (dialClockMap g s)) ≃ Set.range (dialClockMap g s) :=
  Setoid.quotientKerEquivRange (dialClockMap g s)

/-! ## § VII. The capstone — the whole computational shape in one statement

Mirrors `Miniature.lean`'s `shape`. Five faces of the computational bottom, bundled so the
arrangement is checkable rather than narrated. The undecidability half (§ V) lives over `Code`
rather than a bare `σ` and so is not bundled here; it is the same story at a different carrier.

**Read alongside `Miniature.lean`.** Faces 2 and 3 are that file's pole and `swap_involutive`;
face 4 is `pole_cannot_fan` in machine vocabulary — the two-element pole cannot hold a
branching field, so a deterministic machine cannot depart from its own fixed point. What is
absent here relative to `Miniature` is the engine (Lawvere) and the fan-out itself; the
engine's computational instance lives in `Rice.lean` (`effective_floor_fixedPoint`), and the
fan-out is § VI's escape rather than a face of this pole. -/
theorem occurrence_shape [DecidableEq σ] (s : σ) :
    -- (1) there is no "exists but has not started" state
    (f s = Option.none ∨ ∃ s', f s = some s') ∧
    -- (2) the pole and the interior: halted, looping in place, or stepping onward
    (f s = Option.none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s) ∧
    -- (3) the pole is preserved by the swap (which is an involution, `flipPoles_involutive`)
    (Extremal f s ↔ Extremal (flipPoles f) s) ∧
    -- (4) NO-GO: nothing is both its own fixed point and departed from
    (¬ IsComputationalBottom f s) ∧
    -- (5) the inversion: the dead bottom yields, the live bottom withholds
    ((f s = Option.none → s ∈ StateTransition.eval f s) ∧
     (LoopsInPlace f s → ∀ b, b ∉ StateTransition.eval f s)) :=
  ⟨step_dichotomy f s,
   machine_trichotomy f s,
   flipPoles_preserves_extremal f s,
   machine_snap_impossible f s,
   dead_yields_live_withholds f s⟩

/-! ## § VIII. The machine as a motion — the computation face of the die's stage/closure shape

UP is run-to-halt (`StateTransition.eval f`) and OVER is one step, a `Motion` in the sense of
`ZeroParadox/Die.lean`. The configurations a run passes through before halting are not landings and
share one closure, defined or not. Indexed in `ZeroParadox/DieCannotBe.lean` § VIII. -/

/-- `Statement:` on the configurations of `f`, UP is `StateTransition.eval f` and OVER is one step. -/
def runMotion : Motion σ :=
  ⟨StateTransition.eval f, fun _ _ h =>
    StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, (StateTransition.mem_eval.1 h).2⟩,
    fun a b => b ∈ f a⟩

/-- `Statement:` a landing of the run motion is a halted configuration. -/
theorem runMotion_isLanding_iff (a : σ) : (runMotion f).IsLanding a ↔ f a = Option.none :=
  ⟨fun h => (StateTransition.mem_eval.1 h).2,
   fun h => StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, h⟩⟩

/-- `Statement:` UP is unchanged along a step (Mathlib `StateTransition.reaches_eval`). -/
theorem runMotion_upStepInvariant : (runMotion f).UpStepInvariant :=
  fun _ _ h => StateTransition.reaches_eval (Relation.ReflTransGen.single h)

/-- `Statement:` the not-yet-halted configurations reachable from `a` have the stage/closure shape,
    with closure `eval f a`, defined or not. -/
theorem runMotion_stageClosure (a : σ) :
    (runMotion f).StageClosure {c | StateTransition.Reaches f a c ∧ f c ≠ Option.none}
      (StateTransition.eval f a) := by
  rintro c ⟨hr, hc⟩
  exact ⟨fun hl => hc ((runMotion_isLanding_iff f c).1 hl), (StateTransition.reaches_eval hr).symm⟩

/-- `Statement:` along a run of the motion, no stage is a landing and the closure is undefined. -/
theorem runMotion_run_diverges {s : ℕ → σ} (hs : (runMotion f).IsRun s) :
    (∀ n, ¬ (runMotion f).IsLanding (s n)) ∧ ¬ (StateTransition.eval f (s 0)).Dom := by
  have hstep : ∀ n, s (n + 1) ∈ f (s n) := hs
  refine ⟨fun n hl => ?_, fun hd => ?_⟩
  · have h := hstep n
    rw [(runMotion_isLanding_iff f _).1 hl] at h
    simp at h
  · obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hd
    obtain ⟨hr, hb0⟩ := StateTransition.mem_eval.1 hb
    have key : ∀ c, StateTransition.Reaches f (s 0) c → ∃ k, c = s k := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, rfl⟩
      | tail _ hcd ih =>
        obtain ⟨k, rfl⟩ := ih
        exact ⟨k + 1, Option.mem_unique hcd (hstep k)⟩
    obtain ⟨k, rfl⟩ := key b hr
    have h := hstep k
    rw [hb0] at h
    simp at h

/-- `Statement:` every configuration has at most one successor in the run motion. -/
theorem runMotion_det (a b c : σ) (hb : (runMotion f).step a b) (hc : (runMotion f).step a c) :
    b = c :=
  Option.mem_unique hb hc

/-- `Statement:` a configuration has no step iff `f` halts there; both directions. -/
theorem runMotion_noStepAt_iff (s : σ) : (runMotion f).NoStepAt s ↔ f s = Option.none := by
  constructor
  · intro h
    cases hf : f s with
    | none => rfl
    | some b => exact absurd (show b ∈ f s by rw [hf]; rfl) (h b)
  · intro h b hb
    change b ∈ f s at hb
    rw [h] at hb
    cases hb

/-- `Statement:` `a` arrives at `b` (`Motion.Arrives`) iff `b` is reachable from `a`
    (`StateTransition.Reaches`); both directions. -/
theorem runMotion_arrives_iff_reaches (a b : σ) :
    (runMotion f).Arrives b a ↔ StateTransition.Reaches f a b :=
  ⟨Motion.reflTransGen_of_arrives, fun h => Motion.arrives_of_reflTransGen_of_det (runMotion_det f) h⟩

/-- `Statement:` `b` is a value of the run from `a` iff `a` arrives at `b` and `b` has no step; both
    directions. -/
theorem mem_eval_iff_arrives_noStepAt (a b : σ) :
    b ∈ StateTransition.eval f a ↔ (runMotion f).Arrives b a ∧ (runMotion f).NoStepAt b := by
  rw [StateTransition.mem_eval, runMotion_arrives_iff_reaches, runMotion_noStepAt_iff]

/-- `Statement:` the run from `a` halts iff `a` arrives at a configuration with no step; both
    directions. `Reading:` halting is the arrival (liveness) cell of the die; termination is a liveness
    example in Alpern and Schneider, "Defining Liveness", IPL 21 (1985), p. 182. -/
theorem eval_dom_iff_arrives_noStepAt (a : σ) :
    (StateTransition.eval f a).Dom ↔ ∃ b, (runMotion f).NoStepAt b ∧ (runMotion f).Arrives b a := by
  rw [Part.dom_iff_mem]
  exact exists_congr fun b => (mem_eval_iff_arrives_noStepAt f a b).trans And.comm

/-- `Statement:` a configuration that steps to itself steps to itself only (`runMotion_det`: at most
    one successor). -/
theorem runMotion_selfOnlyAt_of_step_self (s : σ) (h : (runMotion f).step s s) :
    (runMotion f).SelfOnlyAt s :=
  Motion.selfOnlyAt_of_step_self (fun b c hb hc => runMotion_det f s b c hb hc) h

/-- `Statement:` no configuration both steps to itself and steps elsewhere (`runMotion_det`). -/
theorem runMotion_not_step_self_and_leavesAt (s : σ) :
    ¬ ((runMotion f).step s s ∧ (runMotion f).LeavesAt s) :=
  Motion.not_step_self_and_leavesAt_of_subsingleton (fun b c hb hc => runMotion_det f s b c hb hc)

/-- `Statement:` every step into `y` starts at `y` iff every configuration arriving at `y` is `y`;
    both directions. -/
theorem runMotion_noEntry_iff_arrives (y : σ) :
    (∀ a, (runMotion f).step a y → a = y) ↔ ∀ x, (runMotion f).Arrives y x → x = y := by
  rw [Motion.noEntry_iff_noReach]
  exact ⟨fun h x hx => h x (Motion.reflTransGen_of_arrives hx),
    fun h x hx => h x ((runMotion_arrives_iff_reaches f x y).2 hx)⟩

/-! ## § VIII-b. The clock machine: halting as arrival, over all codes

Configurations `(code, input, budget)`: halt once `evaln budget code input` has a value, else raise
the budget. Placed after § VIII because it uses `runMotion`. Indexed in `ZeroParadox/DieCannotBe.lean`
§ XVI. -/

/-- `Statement:` one step: `none` if `evaln k c n` has a value, else `(c, n, k + 1)`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: a `StateTransition`-shaped step built from Mathlib's
-- `evaln`, so that halting of a code is arrival in `runMotion`; such a machine in Mathlib was not
-- located as of 2026-10-21 (the search is recorded in `LEAN_CUSTOM_REGISTRY.md`).
def clockStep : Code × ℕ × ℕ → Option (Code × ℕ × ℕ) := fun p =>
  cond (evaln p.2.2 p.1 p.2.1).isSome Option.none (some (p.1, p.2.1, p.2.2 + 1))

/-- `Statement:` the step is primitive recursive (Mathlib `primrec_evaln`). -/
theorem clockStep_primrec : Primrec clockStep := by
  have he : Primrec fun p : Code × ℕ × ℕ => evaln p.2.2 p.1 p.2.1 :=
    primrec_evaln.comp ((Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (Primrec.fst.comp Primrec.snd)))
  exact Primrec.cond (Primrec.option_isSome.comp he) (Primrec.const Option.none)
    (Primrec.option_some.comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))))

/-- `Statement:` the step halts at `(c, n, k)` iff `evaln k c n` has a value. -/
theorem clockStep_eq_none_iff (c : Code) (n k : ℕ) :
    clockStep (c, n, k) = Option.none ↔ evaln k c n ≠ Option.none := by
  unfold clockStep
  cases h : evaln k c n <;> simp

/-- `Statement:` otherwise it steps to `(c, n, k + 1)`. -/
theorem clockStep_eq_some_iff (c : Code) (n k : ℕ) (b : Code × ℕ × ℕ) :
    clockStep (c, n, k) = some b ↔ evaln k c n = Option.none ∧ b = (c, n, k + 1) := by
  unfold clockStep
  cases h : evaln k c n <;> simp [eq_comm]

/-- `Statement:` every configuration reachable from `(c, n, 0)` is `(c, n, k)` for some `k`. -/
theorem clock_reaches_form {c : Code} {n : ℕ} {b : Code × ℕ × ℕ}
    (h : StateTransition.Reaches clockStep (c, n, 0) b) : ∃ k, b = (c, n, k) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hst ih =>
    obtain ⟨k, rfl⟩ := ih
    exact ⟨k + 1, ((clockStep_eq_some_iff c n k _).1 hst).2⟩

/-- `Statement:` the run from `(c, n, 0)` halts iff `Occurs c n`; both directions. -/
theorem clock_eval_dom_iff (c : Code) (n : ℕ) :
    (StateTransition.eval clockStep (c, n, 0)).Dom ↔ Occurs c n := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
    obtain ⟨hr, hn⟩ := StateTransition.mem_eval.1 hb
    obtain ⟨k, rfl⟩ := clock_reaches_form hr
    exact ⟨k, (clockStep_eq_none_iff c n k).1 hn⟩
  · rintro ⟨k, hk⟩
    have key : ∀ d i, i + d = k → (StateTransition.eval clockStep (c, n, i)).Dom := by
      intro d
      induction d with
      | zero =>
        intro i hi
        simp only [Nat.add_zero] at hi
        subst hi
        exact Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2
          ⟨Relation.ReflTransGen.refl, (clockStep_eq_none_iff c n i).2 hk⟩⟩
      | succ d ih =>
        intro i hi
        cases hs : clockStep (c, n, i) with
        | none =>
          exact Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, hs⟩⟩
        | some b =>
          obtain ⟨-, rfl⟩ := (clockStep_eq_some_iff c n i b).1 hs
          rw [StateTransition.reaches_eval (Relation.ReflTransGen.single (show _ ∈ clockStep _ from hs))]
          exact ih (i + 1) (by omega)
    exact key k 0 (by omega)

/-- `Statement:` `(c, n, 0)` arrives at a configuration with no step iff `Occurs c n`; both
    directions. -/
theorem clock_arrival_iff (c : Code) (n : ℕ) :
    (∃ b, (runMotion clockStep).NoStepAt b ∧ (runMotion clockStep).Arrives b (c, n, 0)) ↔
      Occurs c n := by
  rw [← eval_dom_iff_arrives_noStepAt, clock_eval_dom_iff]

/-- `Statement:` as a predicate of the code, that arrival is not a `ComputablePred`
    (`occurrence_undecidable`), while each step is primitive recursive (`clockStep_primrec`). -/
theorem clock_arrival_undecidable (n : ℕ) :
    ¬ ComputablePred (fun c : Code =>
      ∃ b, (runMotion clockStep).NoStepAt b ∧ (runMotion clockStep).Arrives b (c, n, 0)) := by
  have e : (fun c : Code =>
      ∃ b, (runMotion clockStep).NoStepAt b ∧ (runMotion clockStep).Arrives b (c, n, 0)) =
      fun c => Occurs c n := funext fun c => propext (clock_arrival_iff c n)
  rw [e]; exact occurrence_undecidable n

/-- `Statement:` that arrival is an `REPred`, and its negation is not. -/
theorem clock_arrival_re_not_coRe (n : ℕ) :
    REPred (fun c : Code =>
      ∃ b, (runMotion clockStep).NoStepAt b ∧ (runMotion clockStep).Arrives b (c, n, 0)) ∧
    ¬ REPred (fun c : Code =>
      ¬ ∃ b, (runMotion clockStep).NoStepAt b ∧ (runMotion clockStep).Arrives b (c, n, 0)) := by
  have e : ∀ c : Code, (∃ b, (runMotion clockStep).NoStepAt b ∧
      (runMotion clockStep).Arrives b (c, n, 0)) = Occurs c n :=
    fun c => propext (clock_arrival_iff c n)
  simp only [e]
  exact occurrence_semidecidable_nonoccurrence_not n

/-- `Statement:` no step enters `(c, n, 0)`, for every code `c` and input `n`. `Reading:` at these
    configurations the "no entry from elsewhere" cell holds for every code; nothing is stated about
    deciding that cell elsewhere. -/
theorem clock_start_noEntry (c : Code) (n : ℕ) :
    ∀ a, (runMotion clockStep).step a (c, n, 0) → a = (c, n, 0) := by
  rintro ⟨c', n', k⟩ h
  have h' : clockStep (c', n', k) = some (c, n, 0) := h
  obtain ⟨-, hb⟩ := (clockStep_eq_some_iff c' n' k _).1 h'
  simp at hb

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox

#print axioms step_dichotomy
#print axioms not_halted_means_stepping
#print axioms no_unstarted_state
#print axioms machine_trichotomy
#print axioms em_of_machine_trichotomy
#print axioms machine_trichotomy_of_decidableEq
#print axioms loop_is_a_trap
#print axioms machine_snap_impossible
#print axioms the_live_bottom_is_coherent
#print axioms eval_of_halted
#print axioms eval_of_loop_is_empty
#print axioms dead_yields_live_withholds
#print axioms selfloop_is_zero_and_infinity
#print axioms live_step_not_wellFounded
#print axioms loops_not_unique
#print axioms inversion_is_the_wf_divide
#print axioms flipPoles_involutive
#print axioms flipPoles_fixes_progress
#print axioms flipPoles_preserves_extremal
#print axioms deterministic_has_no_fanout
#print axioms nondeterministic_escapes_the_trap
#print axioms execution_requires_branching
#print axioms execution_requires_nondeterminism
#print axioms stutter_obs_const
#print axioms carry_no_selfloop
#print axioms carry_never_halts
#print axioms carry_stutters
#print axioms carry_steps_onward_forever_yet_shows_nothing
#print axioms clockMotion
#print axioms dialMotion
#print axioms dialClock_step_iff
#print axioms dialClock_up
#print axioms dialClock_step_eq_carry
#print axioms dialClock_up_eq_carry
#print axioms dialClockIsoCarry
#print axioms dialClock_eq_carry
#print axioms reflTransGen_fun_graph_iff
#print axioms reflTransGen_succ_graph_iff
#print axioms reflTransGen_false_iff
#print axioms dialClock_reach_iff
#print axioms dialClockMap
#print axioms dialClockMapHom
#print axioms dialClockMap_stepBack
#print axioms range_dialClockMap
#print axioms dialClockMap_surjective_iff
#print axioms dialClockMap_id_surjective
#print axioms dialClockMap_control_bool_fin3
#print axioms dialClockMap_ker_stepCompat
#print axioms dialClockMapKerEquivRange
#print axioms occurrence_shape
#print axioms occurs_iff_halts
#print axioms occurrence_undecidable
#print axioms occurrence_semidecidable_nonoccurrence_not
#print axioms runMotion
#print axioms runMotion_isLanding_iff
#print axioms runMotion_upStepInvariant
#print axioms runMotion_stageClosure
#print axioms runMotion_run_diverges
#print axioms runMotion_det
#print axioms runMotion_noStepAt_iff
#print axioms runMotion_arrives_iff_reaches
#print axioms mem_eval_iff_arrives_noStepAt
#print axioms eval_dom_iff_arrives_noStepAt
#print axioms runMotion_selfOnlyAt_of_step_self
#print axioms runMotion_not_step_self_and_leavesAt
#print axioms runMotion_noEntry_iff_arrives
#print axioms clockStep
#print axioms clockStep_primrec
#print axioms clockStep_eq_none_iff
#print axioms clockStep_eq_some_iff
#print axioms clock_reaches_form
#print axioms clock_eval_dom_iff
#print axioms clock_arrival_iff
#print axioms clock_arrival_undecidable
#print axioms clock_arrival_re_not_coRe
#print axioms clock_start_noEntry

end PurityCheck
