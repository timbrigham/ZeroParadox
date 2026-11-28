import ZeroParadox.Computability.Occurrence
import ZeroParadox.Computability.NatListRegime
import ZeroParadox.Category.WellFoundedCoalgebra

/-!
# Ground zero — the bottom as a behaviour, not a configuration

## Engineer's Take

This started as a thought in the shower. What if computability never actually reaches zero or
the bottom by definition, and what if it is asymptotic instead. My first guess was that this
would make epsilon-zero the smallest representation above zero. That is not where it landed,
and the reversal is the interesting part.

The bottom is not an unstarted state at all. It is already executing at ground zero by
definition. That corresponds with my view of how it would have to work.

I still honestly think the execution is forced here. I have been at a loss for how to represent
it, and this is the representation. My initial statement was that existence itself is a Turing
machine, and this is that statement with something underneath it.

---

Long form, beside this file: `ZeroParadox/Computability/GroundZero.md`.
-/

namespace ZeroParadox

open QPF

variable {σ : Type} (f : σ → Option σ)

/-! ## § I. The head is `Bool` — a configuration that has not halted is taking a step -/

/-- The step function read as a coalgebra for `X ↦ 1 + X`: halted is a leaf, stepping is a
    successor whose unique child is the next configuration. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: the connector between Mathlib's `StateTransition`-style step function `σ → Option σ` and the framework's own `natPF_NatListRegime` presentation of the `1 + X` functor. Mathlib carries both sides, and a map between them was not located in the Mathlib then pinned (`5450b53`) as of 2026-10-31 (searched: Mathlib files mentioning `StateTransition` together with `PFunctor`, `QPF` or `Coalgebra`, none; `Option` under `Data/PFunctor` and `Data/QPF`, none; one LeanExplore query; nearest neighbour `Computation.corec`, into `Computation α` rather than the QPF `Cofix`); this is the bridge, and it is where the framework's operational and coalgebraic faces meet.
def stepCoalg : σ → natPF_NatListRegime.Obj σ :=
  fun s => match f s with
           | none    => ⟨false, fun e => e.elim⟩
           | some s' => ⟨true,  fun _ => s'⟩

/-- Every configuration is a leaf or a successor. The head is `Bool`, so there is no third case
    and in particular no "exists but has not begun" — that state is absent from the type, not
    ruled out by argument. The coalgebraic form of `no_unstarted_state`. -/
-- Prior art: this is Mathlib's `Bool.dichotomy` (`Data/Bool/Basic.lean`) at `(stepCoalg f s).1`.
theorem head_is_leaf_or_step (s : σ) :
    (stepCoalg f s).1 = false ∨ (stepCoalg f s).1 = true := by
  cases (stepCoalg f s).1
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `Statement:` given `f s ≠ none`, the head of `stepCoalg f s` is `true`: the configuration is
    taking a step, possibly to itself. A self-looping configuration also has head `true` and changes
    nothing (`loop_is_a_trap`, `ZeroParadox/Computability/Occurrence.lean`). The statement says
    nothing about prior states and nothing about what causes the step. -/
theorem not_halted_is_stepping_head (s : σ) (h : f s ≠ none) :
    (stepCoalg f s).1 = true := by
  unfold stepCoalg
  cases hs : f s with
  | none => exact absurd hs h
  | some s' => rfl

/-! ## § II. The apophatic characterization — and it is unique -/

/-- **Never reaching a leaf, unpacked.** Such a behaviour is stepping right now, and its
    successor never reaches a leaf either: non-termination is hereditary along the unfolding.
    Stated as one destructor equation to keep the child cast-free (its type depends on the
    head). -/
theorem notEL_dest {x : Cofix natPF_NatListRegime.Obj} (h : ¬ EventuallyLeaf x) :
    ∃ c, Cofix.dest x = ⟨true, c⟩ ∧ ¬ EventuallyLeaf (c PUnit.unit) := by
  generalize hd : Cofix.dest x = d
  obtain ⟨b, c⟩ := d
  cases b with
  | false => exact absurd (EventuallyLeaf.leaf x c hd) h
  | true  => exact ⟨c, rfl, fun hc => h (EventuallyLeaf.step x c hd hc)⟩

/-- **UNIQUENESS.** Any behaviour that never reaches a leaf *is* `natInfinity`. A purely negative
    description — what it never does — pins a single point of the final coalgebra, with no
    element-hood in any machine carrier assumed.

    This is the computational counterpart of `quine_unique`, and unlike ZP-K's identification it
    is a Lean `=` within one type rather than a reading across types.

    **Prior art:** Escardó's `not-finite-is-∞'` (TypeTopology), proved there from function
    extensionality alone; Rutten, TCS 249 (2000), supplies the carrier and the bisimulation
    technique (§12 pp. 51–52, applied there to arithmetic laws, not to this uniqueness). Also `Miniature.lean`'s `enat_fp_iff` in the `WithTop ℕ` presentation. Cited,
    not claimed. -/
theorem notEL_unique (x : Cofix natPF_NatListRegime.Obj) (h : ¬ EventuallyLeaf x) :
    x = natInfinity := by
  refine Cofix.bisim (fun a b => ¬ EventuallyLeaf a ∧ b = natInfinity) ?_ x natInfinity ⟨h, rfl⟩
  rintro a b ⟨ha, rfl⟩
  obtain ⟨c, hdest, hchild⟩ := notEL_dest ha
  rw [liftr_iff]
  exact ⟨true, c, (fun _ => natInfinity), hdest, natCofix_infinity_dest, fun _ => ⟨hchild, rfl⟩⟩

/-! ## § III. The bridge — a self-looping configuration unfolds to `natInfinity` -/

/-- A self-looping configuration unfolds to its own successor, satisfying the same destructor
    equation `natCofix_infinity_dest` records for `natInfinity`. -/
theorem loop_dest_is_own_successor (s : σ) (h : LoopsInPlace f s) :
    Cofix.dest (Cofix.corec (stepCoalg f) s)
      = ⟨true, fun _ => Cofix.corec (stepCoalg f) s⟩ := by
  rw [Cofix.dest_corec]
  unfold stepCoalg
  rw [h]
  rfl

/-- **The capstone.** The behaviour of a self-looping machine configuration IS `natInfinity` —
    an equality, in one type, by bisimulation.

    Read with `machine_snap_impossible`: a deterministic machine cannot host a configuration
    that both self-loops and is departed from. So the point this lands on is exactly the one the
    snap cannot leave from within a single machine, which is why the framework's departure is
    carried by instantiation succession (DA-2) rather than by the dynamics. -/
theorem loop_unfolds_to_infinity (s : σ) (h : LoopsInPlace f s) :
    Cofix.corec (stepCoalg f) s = natInfinity := by
  refine Cofix.bisim
    (fun a b => a = Cofix.corec (stepCoalg f) s ∧ b = natInfinity) ?_ _ _ ⟨rfl, rfl⟩
  rintro a b ⟨rfl, rfl⟩
  rw [liftr_iff]
  exact ⟨true, (fun _ => Cofix.corec (stepCoalg f) s), (fun _ => natInfinity),
    loop_dest_is_own_successor f s h, natCofix_infinity_dest, fun _ => ⟨rfl, rfl⟩⟩

/-! ## § IV. NO-GO gauge — the forcing needs the binary split

The results above are not facts about dynamics. They are facts about the head being two-valued.
This section supplies the counter-model that shows it, so the file carries its own falsifier. -/

/-- A three-valued step outcome: halted, stepping, or **idle** — present, not halted, and not
    taking a step. Exactly the state `σ → Option σ` cannot express.

    **Standard term first:** process algebra already separates these as *successful termination*
    versus *deadlock* — the defining ACP-versus-CCS distinction (Baeten & Weijland, *Process
    Algebra*, 1990). What is called `idle` here is what that literature calls **deadlock**; the
    framework reads the same state as *unstarted*. Same object, opposite valence. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: a deliberate counter-model, not a construction to build on. Mathlib has no three-valued step outcome because there is no reason to want one; this exists solely to be the carrier in which the forcing fails, and it should never be used as a framework object.
inductive TriStep (σ : Type) : Type
  | halted : TriStep σ
  | idle   : TriStep σ
  | step   : σ → TriStep σ
deriving DecidableEq

/-- "Halted" in the three-valued model. -/
def TriHalted {σ : Type} (g : σ → TriStep σ) (s : σ) : Prop := g s = TriStep.halted

/-- "Taking a step" in the three-valued model. -/
def TriStepping {σ : Type} (g : σ → TriStep σ) (s : σ) : Prop := ∃ s', g s = TriStep.step s'

/-- **The forcing fails with a third head value.** There is a configuration that is neither
    halted nor stepping — an unstarted state, expressible. `no_unstarted_state` proves this
    cannot happen when the head is two-valued; here it does. -/
theorem tri_unstarted_state_exists :
    ∃ (g : Unit → TriStep Unit) (s : Unit), ¬ TriHalted g s ∧ ¬ TriStepping g s := by
  refine ⟨fun _ => TriStep.idle, (), ?_, ?_⟩
  · simp [TriHalted]
  · simp [TriStepping]

/-- **And nothing starts it.** The idle machine stays idle. No dynamics forces it into motion,
    because being capable and being in motion have come apart. -/
theorem tri_idle_never_starts (s : Unit) :
    ∀ _n : ℕ, ¬ TriStepping (fun _ => (TriStep.idle : TriStep Unit)) s := by
  intro _ hstep
  simp [TriStepping] at hstep

/-- **The gauge, both halves in one statement.** Two-valued: the unstarted state is absent from
    the type. Three-valued: it is inhabited. So what removes the unstarted state is the
    CLEANNESS OF THE SPLIT, not the dynamics. Nothing here forces execution: a configuration
    with no unstarted state still halts or steps, and a self-loop counts as stepping while
    changing nothing (`loop_is_a_trap`, `ZeroParadox/Computability/Occurrence.lean`). -/
theorem forcing_needs_the_binary_split :
    (∀ (σ : Type) (f : σ → Option σ) (s : σ), ¬ (f s ≠ none ∧ ¬ ∃ s', f s = some s')) ∧
    (∃ (g : Unit → TriStep Unit) (s : Unit), ¬ TriHalted g s ∧ ¬ TriStepping g s) :=
  ⟨fun _ f s => no_unstarted_state f s, tri_unstarted_state_exists⟩

/-! ## § V. The well-founded coalgebra IS the halting condition

**What this section adds.** `ZeroParadox/Category/WellFoundedCoalgebra.lean` gives an *intrinsic*
well-foundedness test for polynomial-functor coalgebras (Adámek-Milius-Moss Def 4.3: the only fixed
point of the next-time operator is everything). `stepCoalg` above already reads a step function as a
`1 + X`-coalgebra. Applying one to the other gives **exactly halting**.

**⚠ PRIOR ART — AMM DO THIS CASE THEMSELVES. The delta here is the FORMALIZATION, not the
specialization.** An earlier draft credited only their Ex 4.5(1) (powerset/graph) and called § V "the
deterministic specialization of that". That understated them. **Read the paper, not a copy of it** —
Adámek, Milius and Moss, *On Well-Founded and Recursive Coalgebras*, arXiv:1910.09401v2, at these locators:

| AMM | what is there | what it covers here |
|---|---|---|
| **Ex 4.14(2), p. 18** | `F X = X + 1` coalgebras as partial functions, with the canonical graph the graph of `α`; worked instance `ℕ` with `n ↦ n − 1` **for `n > 0`** — the qualifier is load-bearing: it is what makes the function *partial* (undefined at `0`, so `0` is a leaf). ⚠ Partiality is what makes this instance well-founded, **not** a general implication — a partial function can still loop elsewhere | § V's exact setting — such a partial function is `σ → Option σ`, and `stepRel` is its graph **transposed** (see `stepRel`'s docstring below) |
| **Cor 4.13, p. 18** | well-founded iff the canonical graph is, for intersection-preserving set functors | the general theorem `isWellFoundedCoalg_stepCoalg_iff` instantiates |
| **Ex 4.5(5), p. 16** | the `⃝`-approximants, their join `A*`, and well-founded iff `A = A*` (stated there for `F X = K × X^Σ` on `Vec_K`) | `wfPart_stepCoalg`'s content — ⚠ note AMM's "reaches 0 in at most `n` steps" describes the **`n`-th approximant**, and the least fixed point is their **join** of those |

*(Locators, not block quotes, deliberately. A quoted version of this shipped three transcription
errors at once — a wrong page, the **approximant's** description attached to the **lfp**, and an
altered arrow glyph — and a later pass then dropped a load-bearing side condition. A quotation is a
second copy of the source and it drifts; see `CLAUDE.md` § "the pointer must not become a COPY".
**The prior-art credit itself — that AMM cover this case and the delta here is the formalization —
was verified at source and never moved;** only the transcriptions of it did.)*

**So the honest delta:** a Lean formalization of the above on Mathlib's `StateTransition`-shaped
carrier, tying it to `Acc`/`WellFounded`. `ZeroParadox/Computability/Occurrence.lean` records that
`σ → Option σ` is that carrier and the exact type of `Turing.TM0/TM1/TM2.step`, so these reach Mathlib
Turing machines by instantiation — ⚠ **modulo universes**: § V is `Type 0`-bound via `PFunctor.{0,0}`
while Mathlib's `Turing` machines are `Type*`.

**⚠ And narrow the novelty claim about this corpus.** `Occurrence.lean` (which § V imports) already
links step-relation well-foundedness to the live/dead divide in `live_step_not_wellFounded` /
`inversion_is_the_wf_divide`, already citing Taylor and AMM. What was **not** connected is the
*intrinsic* test (`IsWellFoundedCoalg`, next-time fixed points) to halting.

**⚠ Adjacency is not identity.** "Turing machines are witnesses" is licensed; *"the bottom is a Turing machine"* is ill-typed only
across carriers; in the code chart no single code holds the Quine-atom role, a class of codes up to equal `eval` does, for computable `eval`-respecting maps (three levels:
`Occurrence.md` § Consequence 1). And **determinism remains the recurring cost** — `σ → Option σ` is a *function*, so
`deterministic_has_no_fanout` applies and halted / self-looping share a **fate**; the trichotomy is three-valued only relationally. -/

/-- The step relation, **written backwards on purpose**: `stepRel f a b` means `a` is the *successor*
of `b`. A descending `stepRel`-chain is therefore the machine's **forward** run, which is what makes
`WellFounded (stepRel f)` say "every run terminates".

⚠ **This is the CONVERSE of the relation Mathlib and this directory use.** Mathlib's `StateTransition`
and `ZeroParadox/Computability/Occurrence.lean` both orient it as `fun a b => b ∈ f a` — source first.
The two are **not interchangeable**: `stepRel`-well-foundedness is about the machine's *forward* runs,
whereas well-foundedness of the **Mathlib-oriented** relation is about *backward* chains — a different
statement. Nothing in § V mixes them (§ V uses only `stepRel`), but do not read across without
transposing.

**Prior art for the object — and note the orientation there too.** AMM Ex 4.14(2) calls the
**canonical graph** of an `F X = X + 1` coalgebra "the graph of `α`", whose edges run `(a, α(a))` —
i.e. `fun a b => f a = some b`, source first. **`stepRel` is that graph TRANSPOSED**, for the reason in
the first paragraph: it is the orientation under which "descending" means "running forward". Their
results about the canonical graph therefore transfer to `stepRel` only with the transpose applied. -/
def stepRel : σ → σ → Prop := fun a b => f b = some a

/-- **`Statement:` the next-time operator on a step function is "every successor lies in `S`".**

Note what the `none` branch shows: a **halted state has `PEmpty` children, so it lies in `nextTime … S`
vacuously, for every `S`.** Halting is the *leaf* — a base case of the shape, not a rule added to the
dynamics. -/
theorem nextTime_stepCoalg (S : Set σ) :
    nextTime (P := natPF_NatListRegime) (stepCoalg f) S
      = {s | ∀ s', f s = some s' → s' ∈ S} := by
  ext s
  show (∀ b, (stepCoalg f s).2 b ∈ S) ↔ _
  cases hs : f s with
  | none =>
      have hc : stepCoalg f s = ⟨false, fun e => e.elim⟩ := by unfold stepCoalg; rw [hs]
      rw [hc]
      simp only [Set.mem_setOf_eq, hs]
      exact ⟨fun _ s' h => by simp at h, fun _ (b : PEmpty) => b.elim⟩
  | some s' =>
      have hc : stepCoalg f s = ⟨true, fun _ => s'⟩ := by unfold stepCoalg; rw [hs]
      rw [hc]
      simp only [Set.mem_setOf_eq, hs, Option.some.injEq]
      exact ⟨fun h t ht => ht ▸ h PUnit.unit, fun h (_ : PUnit) => h s' rfl⟩

/-- **`Statement:` the accessible set is a fixed point of next time.** Accessibility says exactly
"every successor is accessible", which is exactly membership in `nextTime` of the accessible set. -/
theorem acc_set_is_fixed :
    nextTime (P := natPF_NatListRegime) (stepCoalg f) {s | Acc (stepRel f) s}
      = {s | Acc (stepRel f) s} := by
  rw [nextTime_stepCoalg]
  ext s
  simp only [Set.mem_setOf_eq]
  exact ⟨fun h => Acc.intro s (fun y hy => h y hy), fun h s' hs' => h.inv hs'⟩

/-- **`Statement:` THE COMPUTABILITY FACE — a step function's coalgebra is well-founded in AMM's
sense EXACTLY WHEN the machine halts from every state.**

Left to right: the accessible set is a fixed point, so well-foundedness forces it to be everything.
Right to left: well-founded induction carries membership of any fixed point up from the leaves.

**No halting predicate had to be invented** — halting *is* accessibility of `stepRel`, so this is
stated in Mathlib's standard vocabulary.

Three halting notions are reachable from this file: `Acc (stepRel f)` here; `Occurs` /
`occurs_iff_halts` (Kleene codes) in the imported `ZeroParadox/Computability/Occurrence.lean`; and
Mathlib's own `(StateTransition.eval f s).Dom`, at this section's exact carrier. § V-b bridges them:
`acc_stepRel_iff_eval_dom`, and at the clock machine `clock_mem_wfPart_iff`. -/
theorem isWellFoundedCoalg_stepCoalg_iff :
    IsWellFoundedCoalg (P := natPF_NatListRegime) (stepCoalg f) ↔ WellFounded (stepRel f) := by
  constructor
  · intro hwf
    have h := hwf _ (acc_set_is_fixed f)
    refine ⟨fun s => ?_⟩
    have : s ∈ {s | Acc (stepRel f) s} := by rw [h]; exact Set.mem_univ s
    exact this
  · intro hwfr S hS
    ext s
    simp only [Set.mem_univ, iff_true]
    induction s using hwfr.induction with
    | _ s ih =>
        have : s ∈ nextTime (P := natPF_NatListRegime) (stepCoalg f) S := by
          rw [nextTime_stepCoalg]
          exact fun s' hs' => ih s' hs'
        rwa [hS] at this

/-- **`Statement:` THE INFORMATION FACE — `wfPart` IS THE HALTING SET.** The least fixed point of the
next-time operator on a step function is the accessible set of `stepRel f`; that set is
`{s | (StateTransition.eval f s).Dom}` (`wfPart_stepCoalg_eq_eval_dom`, § V-b).

`Reading:` **COINCIDENCE kind** — one object, two poles read simultaneously: `wfPart` is the halting
set, and its complement is the set of states whose unfolding is `natInfinity`
(`not_mem_wfPart_iff_unfolds_to_infinity`, § V-b). The framework reads that complement as the
INFINITE pole of `CLAUDE.md`'s Two-Pole rule, reached as the complement of a **construction** (a
least fixed point) rather than as a description. -/
theorem wfPart_stepCoalg :
    wfPart (P := natPF_NatListRegime) (stepCoalg f) = {s | Acc (stepRel f) s} := by
  apply le_antisymm
  · exact OrderHom.lfp_le _ (le_of_eq (acc_set_is_fixed f))
  · intro s hs
    induction hs with
    | intro x _ ih =>
        have hstep : x ∈ nextTime (P := natPF_NatListRegime) (stepCoalg f)
            (wfPart (P := natPF_NatListRegime) (stepCoalg f)) := by
          rw [nextTime_stepCoalg]
          exact fun s' hs' => ih s' hs'
        have hfix := OrderHom.map_lfp (nextTimeHom (P := natPF_NatListRegime) (stepCoalg f))
        show x ∈ wfPart (P := natPF_NatListRegime) (stepCoalg f)
        rw [wfPart, ← hfix]
        exact hstep

/-- **`Statement:` a machine that never halts is not well-founded.** With no leaf anywhere, `∅` is a
proper fixed point: every state has a successor, so "all successors lie in `∅`" fails everywhere, and
`∅ ≠ univ` because the state space is inhabited. The concrete counterpart of
`idPF_M_not_wellFounded`. -/
theorem never_halts_not_wellFounded (hne : ∀ s, f s ≠ none) [Nonempty σ] :
    ¬ IsWellFoundedCoalg (P := natPF_NatListRegime) (stepCoalg f) := by
  intro hwf
  have hfix : nextTime (P := natPF_NatListRegime) (stepCoalg f) ∅ = ∅ := by
    rw [nextTime_stepCoalg]
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp (hne s)
    exact ⟨s', hs', fun h => h⟩
  have huniv := hwf ∅ hfix
  obtain ⟨x⟩ := ‹Nonempty σ›
  have hx : x ∈ (∅ : Set σ) := by rw [huniv]; exact Set.mem_univ x
  exact hx

/-! ## § V-b. The bridges: `Acc`, Mathlib's `eval`, `Occurs`, and `natInfinity`

Prior art: Mathlib defines `StateTransition.eval f` as `PFun.fix` of the step, and `PFun.fix` asserts
`Acc` of the transposed step graph before it runs (`Mathlib/Data/PFun.lean`), so
`acc_stepRel_iff_eval_dom` is an adapter between two interfaces that already agree; the `X + 1` case
of `wfPart` is AMM's (§ V table). That the halting set is r.e. and not decidable is Turing's, through
Mathlib's `ComputablePred.halting_problem`. No novelty is claimed. -/

/-- `Statement:` `s` is accessible for `stepRel f` iff the run from `s` halts
(`StateTransition.eval f s` is defined); both directions. -/
theorem acc_stepRel_iff_eval_dom (s : σ) :
    Acc (stepRel f) s ↔ (StateTransition.eval f s).Dom := by
  constructor
  · intro h
    induction h with
    | intro x _ ih =>
      cases hx : f x with
      | none =>
        exact Part.dom_iff_mem.2 ⟨x, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, hx⟩⟩
      | some y =>
        rw [StateTransition.reaches_eval (Relation.ReflTransGen.single (show y ∈ f x from hx))]
        exact ih y hx
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
    obtain ⟨hr, hb0⟩ := StateTransition.mem_eval.1 hb
    clear h hb
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact Acc.intro _ fun y hy => by
        change f b = some y at hy
        rw [hb0] at hy; cases hy
    | head hac _ ih =>
      exact Acc.intro _ fun y hy => by
        have hyc := Option.mem_unique (show y ∈ f _ from hy) hac
        subst hyc
        exact ih

/-- `Statement:` `wfPart` of `stepCoalg f` is the halting set `{s | (StateTransition.eval f s).Dom}`. -/
theorem wfPart_stepCoalg_eq_eval_dom :
    wfPart (P := natPF_NatListRegime) (stepCoalg f) = {s | (StateTransition.eval f s).Dom} := by
  rw [wfPart_stepCoalg]
  ext s
  exact acc_stepRel_iff_eval_dom f s

/-- `Statement:` at the clock machine, `(c, n, 0)` lies in `wfPart` iff `Occurs c n`; both directions
(`clock_eval_dom_iff`). -/
theorem clock_mem_wfPart_iff (c : Nat.Partrec.Code) (n : ℕ) :
    (c, n, 0) ∈ wfPart (P := natPF_NatListRegime) (stepCoalg clockStep) ↔ Occurs c n := by
  rw [wfPart_stepCoalg_eq_eval_dom]
  exact clock_eval_dom_iff c n

/-- `Statement:` as a predicate of the code, membership of `(c, n, 0)` in the clock machine's `wfPart`
(a least fixed point) is `REPred`, is not a `ComputablePred`, and its negation is not `REPred`
(`occurrence_semidecidable_nonoccurrence_not`, `occurrence_undecidable`). -/
theorem clock_wfPart_re_not_computable (n : ℕ) :
    REPred (fun c : Nat.Partrec.Code =>
        (c, n, 0) ∈ wfPart (P := natPF_NatListRegime) (stepCoalg clockStep)) ∧
    ¬ ComputablePred (fun c : Nat.Partrec.Code =>
        (c, n, 0) ∈ wfPart (P := natPF_NatListRegime) (stepCoalg clockStep)) ∧
    ¬ REPred (fun c : Nat.Partrec.Code =>
        (c, n, 0) ∉ wfPart (P := natPF_NatListRegime) (stepCoalg clockStep)) := by
  have e : (fun c : Nat.Partrec.Code =>
      (c, n, 0) ∈ wfPart (P := natPF_NatListRegime) (stepCoalg clockStep)) = fun c => Occurs c n :=
    funext fun c => propext (clock_mem_wfPart_iff c n)
  have e' : (fun c : Nat.Partrec.Code =>
      (c, n, 0) ∉ wfPart (P := natPF_NatListRegime) (stepCoalg clockStep)) =
      fun c => ¬ Occurs c n :=
    funext fun c => propext (not_congr (clock_mem_wfPart_iff c n))
  rw [e, e']
  exact ⟨(occurrence_semidecidable_nonoccurrence_not n).1, occurrence_undecidable n,
    (occurrence_semidecidable_nonoccurrence_not n).2⟩

/-- `Statement:` `s` is accessible for `stepRel f` iff its unfolding `Cofix.corec (stepCoalg f) s`
reaches a leaf (`EventuallyLeaf`); both directions. -/
theorem acc_stepRel_iff_eventuallyLeaf (s : σ) :
    Acc (stepRel f) s ↔ EventuallyLeaf (Cofix.corec (stepCoalg f) s) := by
  constructor
  · intro h
    induction h with
    | intro x _ ih =>
      cases hx : f x with
      | none =>
        refine EventuallyLeaf.leaf _ (fun e => Cofix.corec (stepCoalg f) (PEmpty.elim e)) ?_
        rw [Cofix.dest_corec]; unfold stepCoalg; rw [hx]; rfl
      | some y =>
        refine EventuallyLeaf.step _ (fun _ => Cofix.corec (stepCoalg f) y) ?_ (ih y hx)
        rw [Cofix.dest_corec]; unfold stepCoalg; rw [hx]; rfl
  · intro h
    generalize hx : Cofix.corec (stepCoalg f) s = x at h
    induction h generalizing s with
    | leaf x c hd =>
      subst hx
      rw [Cofix.dest_corec] at hd
      unfold stepCoalg at hd
      cases hs : f s with
      | none => exact Acc.intro _ fun y hy => by change f s = some y at hy; rw [hs] at hy; cases hy
      | some y => rw [hs] at hd; exact Bool.noConfusion (congrArg Sigma.fst hd)
    | step x c hd _ ih =>
      subst hx
      rw [Cofix.dest_corec] at hd
      unfold stepCoalg at hd
      cases hs : f s with
      | none => rw [hs] at hd; exact Bool.noConfusion (congrArg Sigma.fst hd)
      | some y =>
        rw [hs] at hd
        have hc : c = fun _ => Cofix.corec (stepCoalg f) y := by
          have := (Sigma.mk.injEq _ _ _ _).mp hd
          exact (eq_of_heq this.2).symm
        have hy : Acc (stepRel f) y := ih y (by rw [hc])
        exact Acc.intro _ fun z hz => by
          change f s = some z at hz
          rw [hs] at hz
          cases hz
          exact hy

/-- `Statement:` `s` is outside `wfPart` of `stepCoalg f` iff its unfolding is `natInfinity`; both
directions (`notEL_unique`, `eventuallyLeaf_ne_infinity`). Unlike `loop_unfolds_to_infinity`, no
self-loop is assumed. -/
theorem not_mem_wfPart_iff_unfolds_to_infinity (s : σ) :
    s ∉ wfPart (P := natPF_NatListRegime) (stepCoalg f) ↔
      Cofix.corec (stepCoalg f) s = natInfinity := by
  rw [wfPart_stepCoalg]
  show ¬ Acc (stepRel f) s ↔ _
  rw [acc_stepRel_iff_eventuallyLeaf]
  exact ⟨notEL_unique _, fun h hel => eventuallyLeaf_ne_infinity _ hel h⟩

end ZeroParadox

/-! ## Axiom Purity Check

§ I is axiom-free. § II and § III inherit `[propext, Classical.choice, Quot.sound]` from
Mathlib's QPF/`Cofix` machinery (bisimulation and the quotient construction), not from anything
the framework does. Measured, not quoted.

**§ V, measured 2026-08-05 — and the headline is CHOICE-FREE:**
```
nextTime_stepCoalg                [propext, Quot.sound]
acc_set_is_fixed                  [propext, Quot.sound]
isWellFoundedCoalg_stepCoalg_iff  [propext, Quot.sound]   <- well-founded ⟺ halts: NO CHOICE
wfPart_stepCoalg                  [propext, Classical.choice, Quot.sound]
never_halts_not_wellFounded       [propext, Classical.choice, Quot.sound]
```
The two choice-carrying rows do **not** get it from the mathematics: `wfPart` mentions `nextTimeHom`,
hence `Monotone` on `Set σ`, hence `Set.instBooleanAlgebra` — the documented instance hazard, measured
in `ZeroParadox/Category/WellFoundedCoalgebra.lean`'s purity block, where `OrderHom.lfp` itself is
choice-free. `never_halts_not_wellFounded` uses classical `not_forall`. ⚠ **Nothing is claimed
removable** — that is a modal claim needing an exhibited clean proof or a reduction. -/

section PurityCheck
#print axioms ZeroParadox.head_is_leaf_or_step
#print axioms ZeroParadox.not_halted_is_stepping_head
#print axioms ZeroParadox.notEL_dest
#print axioms ZeroParadox.notEL_unique
#print axioms ZeroParadox.loop_dest_is_own_successor
#print axioms ZeroParadox.loop_unfolds_to_infinity
#print axioms ZeroParadox.tri_unstarted_state_exists
#print axioms ZeroParadox.forcing_needs_the_binary_split
#print axioms ZeroParadox.nextTime_stepCoalg
#print axioms ZeroParadox.acc_set_is_fixed
#print axioms ZeroParadox.isWellFoundedCoalg_stepCoalg_iff
#print axioms ZeroParadox.wfPart_stepCoalg
#print axioms ZeroParadox.never_halts_not_wellFounded
#print axioms ZeroParadox.acc_stepRel_iff_eval_dom
#print axioms ZeroParadox.wfPart_stepCoalg_eq_eval_dom
#print axioms ZeroParadox.clock_mem_wfPart_iff
#print axioms ZeroParadox.clock_wfPart_re_not_computable
#print axioms ZeroParadox.acc_stepRel_iff_eventuallyLeaf
#print axioms ZeroParadox.not_mem_wfPart_iff_unfolds_to_infinity
end PurityCheck
