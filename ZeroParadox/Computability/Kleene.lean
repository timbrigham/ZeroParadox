import ZeroParadox.Settheory.SetTheoryAFA
import ZeroParadox.Order.Snap
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Halting
import ZeroParadox.Computability.Occurrence
import ZeroParadox.Category.DiagonalWitness
import ZeroParadox.Computability.Rice
import Mathlib.Tactic

/-!
# ZP-K: Computational Grounding of Self-Reference

## Engineer's Take

ZPJ established the set-theoretic case. ZPK adds the computational grounding.
Existence is itself an action away from null. Action by definition is not null.
There is nothing prior to bottom that could trigger it. So if bottom is going
to do anything, it has to do it itself. Kleene's theorem is basically saying
that there is always a version of that logic. It isn't specific to one
programming language or way of looking at things. Much like the bootstrapping
problem in any sufficiently powerful language. It is not specific to one system.
Any language powerful enough eventually has to face it. T-COMP proves three of
them equivalent. Being bottom, being the Quine atom, and satisfying the join
identity are the same structural fact stated three ways. Being a Kleene fixed
point is the fourth, and it comes in as a requirement of the class rather than
as something the theorem shows. That one is the soft joint, and that is exactly
why I keep coming back to it.

---
## Formal Overview
For `q` in a `ZPSemilattice L` with `KleeneStructure L`, T-COMP (`t_comp`, proof term `t_exec_triple_iff`):
Quine atom ↔ (`q = bot` ∧ join identity); `da2_bottom_characterization` makes the last two equivalent.
`botCode_is_quine` is a requirement. No code is equated with ⊥ of `L`: under the `eval` step no
single code occupies the die's Quine-atom role, and for computable `eval`-respecting maps a class of
codes up to equal `eval` does (§ IX-b); that ⊥ executes is the
occurrence commitment. Footprints: `ZeroParadox/Computability/Kleene.md`.
-/

namespace ZeroParadox

open ZeroParadox ZPSemilattice
open ZeroParadox
open Nat.Partrec Nat.Partrec.Code

/-! ## § I. The Kleene Fixed Point -/

/-- A code c is a Kleene fixed point for f if c's computed behavior equals f(c).
    This is the computational expression of self-containment: c's behavior is
    determined by c itself. -/
-- [ZP-CUSTOM] replaces: Mathlib Function.IsFixedPt | reason: Function.IsFixedPt works on total functions α → α. Here f : Code → ℕ →. ℕ (partial function) and the fixed-point condition is eval c = f c — equality of partial functions. No Mathlib predicate covers this; IsKleeneFixedPoint is the partial-function analog needed for the computability layer.
def IsKleeneFixedPoint (f : Code → ℕ →. ℕ) (c : Code) : Prop :=
  eval c = f c

/-- Kleene's second recursion theorem (Mathlib: fixed_point₂):
    for any partially computable f, a fixed-point code exists.
    This is the direct import — no new content, just a named alias
    establishing the connection to ZP-K's framework. -/
theorem kleene_fixed_point_exists (f : Code → ℕ →. ℕ) (hf : Partrec₂ f) :
    ∃ c : Code, IsKleeneFixedPoint f c :=
  fixed_point₂ hf

/-- The self-application transformation: the map sending each code c to the
    partial function encoding "run c on c's own Gödel number plus offset n."
    A fixed point of selfApply satisfies a periodicity condition with period encode(c):
    eval c n = eval c (encode c + n) for all n — so a code's own Gödel number is a
    period of it, though not necessarily the least. Non-uniqueness is expected: the
    family is infinite, witnessed by the constant codes (`infinite_quine_family`), and
    that proof CONSUMES injectivity of the encoding (`Encodable.encode_inj` with
    `const_inj`) to push the constants' Gödel numbers past every bound. The arrow runs
    injectivity → infinitude and not back: unbounded indices say nothing about whether
    `encode` is injective. `quine_goedel_injective` states that same injectivity as a
    theorem about quines — equal Gödel numbers force equal codes — and it is NOT what
    tells the family's members apart; the `example` below is. (Note this
    says nothing about codes that are not fixed points; most are not.)

    The Gödel numbering uses Mathlib's `Encodable.encode : Code → ℕ`, which gives
    each code a canonical index. selfApply_partrec confirms this is computable. -/
noncomputable def selfApply : Code → ℕ →. ℕ :=
  fun c n => eval c (Encodable.encode c + n)

-- `Statement:` distinct Gödel numbers give distinct codes by `congrArg` alone, which
-- every function supplies — so telling the family's members apart is not injectivity's
-- job. `quine_goedel_injective` is the converse direction, and that one does need it.
example (c₁ c₂ : Code) (h : Encodable.encode c₁ ≠ Encodable.encode c₂) : c₁ ≠ c₂ :=
  fun he => h (congrArg Encodable.encode he)

/-- selfApply is partially computable. -/
lemma selfApply_partrec : Partrec₂ selfApply := by
  simp only [Partrec₂, selfApply]
  exact eval_part.comp Computable.fst
    (Primrec₂.comp Primrec.nat_add
      (Primrec.encode.comp Primrec.fst)
      Primrec.snd).to_comp

/-- A computational Quine is a code satisfying the selfApply periodicity condition:
    eval c n = eval c (encode c + n) for all n. Existence is guaranteed by Kleene's
    second recursion theorem. Non-uniqueness is expected — multiple codes with distinct
    Gödel numbers satisfy the condition independently. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Named alias for IsKleeneFixedPoint selfApply c. Makes the connection to Quine atoms explicit in type signatures and theorem statements; not a raw Mathlib concept. Unlike the AFA Quine (unique by AFA), computational quines are NOT unique — each has a distinct Gödel number, giving the infinite family of §VI.
def IsComputationalQuine (c : Code) : Prop :=
  IsKleeneFixedPoint selfApply c

/-- Kleene guarantees a computational Quine exists. -/
theorem computational_quine_exists : ∃ c : Code, IsComputationalQuine c :=
  kleene_fixed_point_exists selfApply selfApply_partrec

/- Note on computational quine uniqueness (why it is not stated here):
    Unlike the AFA quine (ZP-J quine_unique), computational fixed points of
    selfApply are NOT unique in general. In ZF + AFA that uniqueness is the axiom's own
    content: AFA is "Every graph has a unique decoration" (Aczel, Non-Well-Founded Sets,
    1988, ch. 1, p. 6), whence exactly one set satisfies x = {x} (p. 6, Example 1.3).
    The unique-decoration lemma, Mostowski's Collapsing Lemma (p. 4), covers only
    well-founded graphs, so it does not reach x = {x}. In Lean the uniqueness is the
    `AFAStructure` field `quine_unique`, which each instance supplies. The computational
    setting is richer. A fixed point c of selfApply satisfies:
      eval c n = eval c (Encodable.encode c + n)  for all n
    This is a periodicity condition on eval c, not a global identity constraint.
    Multiple programs can satisfy it independently — including the constant codes,
    which satisfy it trivially (`hconst_quine`, a `have` inside `infinite_quine_family`, § VI), so the condition is strictly
    weaker than self-reference.
    The framework reads the resulting family as the DA-2 instantiation succession —
    each bottom element carrying its own Gödel number, hence its own fixed point and
    period — so that a single unique quine would contradict DA-2. That reading is an
    interpretation of the non-uniqueness, not a theorem: nothing here exhibits a map
    from instantiation index to code, and the type boundary makes such an
    identification unstatable.
    Uniqueness in ZP-K is inherited from ZP-J (set-theoretic side via T-EXEC):
    any element satisfying IsQuineAtom equals ⊥ — this is kleene_quine_is_bot.
    No code (botCode included) is read as naming ⊥: each code chart has its own
    occupancy of the die's Quine-atom role, step by step (§ IX, § IX-b), and no Lean identity between a code and
    ⊥ is stated — see the type-boundary note above. That ⊥ executes is the occurrence
    commitment, not established by behavioral equality of codes. -/

/-! ## § II. KleeneStructure — Bridging Computation and AFA -/

/-! ### NO-GO gauge — `[KleeneStructure L]` does not assert that `botCode` names ⊥ of `L`.

What the class's fields assert, and that none relates `botCode` to `bot`: the
`KleeneStructure.botCode_is_quine` entry of `ZeroParadox/Computability/ComputationCannotBe.lean` § IV.
The `example` after `machinePhaseKleene` (§ V) is an instance with `botCode := Code.const 0`. So the class carries no
identification, and none is committed to: the identity reading is retired in favour of per-chart
occupancy (§ IX), and `da1_closed_concrete`, which proves `IsQuineAtom (bot : MachinePhase)` and nothing
computational, does not supply one. The form for carrying a commitment as an explicit hypothesis:
`CLAUDE.md` § R-COMMIT. -/

/-- A ZP-A semilattice has KleeneStructure if it carries an AFAStructure and
    additionally names a `Code` satisfying `IsComputationalQuine`.

    **The reading it was built for splits in two, and no field asserts either half:** that
    `botCode` is ⊥'s computational witness — "botCode is the code that IS its own program, the
    universal Turing machine in ground state, and this is the computational expression of
    `bot_self_mem`". Its IDENTITY half is retired: no code is equated with ⊥, and each code chart
    has its own occupancy of the die's Quine-atom role `Motion.SelfOnlyAt`, step by step — no single
    code under `evalStepMotion F` for any `F` (`evalStepMotion_not_selfOnlyAt`), a class of codes up
    to equal `eval` in the quotient, for computable `eval`-respecting maps (`codes_vs_classes`). Its RUNNING
    half stays a commitment: that ⊥ actually executes is the occurrence commitment.
    For a generic `L` no Lean `=` between `botCode` (a `Code`) and `bot` (an element of `L`)
    typechecks; at `L := Code` one does: the `example`s after `KleeneStructure.botCode_is_quine`
    in `ZeroParadox/Computability/ComputationCannotBe.lean` § IV.

    Three things to keep in view when relying on this class:
    * `botCode_is_quine` requires only `IsComputationalQuine`, a *periodicity*
      condition satisfied by constant codes (`hconst_quine`, a `have` inside `infinite_quine_family`, § VI). It does not by
      itself pin self-reference.
    * `bot_self_mem_from_kleene` restates the `AFAStructure` field `bot_self_mem`
      that this class already inherits. It records the intent of the bridge; it adds
      no content beyond the inherited field.
    * The AFA side has exactly one self-containing element (`quine_unique`); the
      computational side has infinitely many fixed points (`infinite_quine_family`).
      No identity relates the unique element to the family; § VI says what that family
      is. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: Bridges AFAStructure (set-theoretic self-containment) with Mathlib's computability library (Nat.Partrec.Code). A Mathlib typeclass connecting AFA and Code was not located in the Mathlib then pinned (5450b53) as of 2026-11-05, searched by grep of Mathlib/ for "AFA", "anti-foundation", "Aczel" and "hyperset" (no AFA development found at all). KleeneStructure was built for the reading that botCode is ⊥'s computational witness; no field asserts it, its identity half is retired (no code is equated with ⊥), and its running half, that ⊥ executes, is the occurrence commitment. The AFA Quine atom and the Kleene computational Quine (`IsComputationalQuine`, § I) are compared through the die's Quine-atom role (§ IX), not through an identity: no single code occupies it under `evalStepMotion F` for any F (`evalStepMotion_not_selfOnlyAt`); a class of codes up to equal eval does, for computable eval-respecting maps (`codes_vs_classes`); and a self-printing universal code does under `selfPrintsStepMotion selfPrintOrDelegate` (`exists_selfPrintsStepMotion_selfOnlyAt`).
class KleeneStructure (L : Type*) [ZPSemilattice L] extends AFAStructure L where
  /-- A code the instance supplies. Nothing here distinguishes it, and no equation relates it
      to ⊥ of `L` (the identity reading is retired, class docstring). -/
  botCode : Code
  /-- botCode satisfies `IsComputationalQuine` — a periodicity condition, which constant
      codes also satisfy (`hconst_quine`, a `have` inside `infinite_quine_family`, § VI). Reading it as "the computational
      expression of bot_self_mem" is not a consequence of this field, and the identity half of
      that reading is retired (class docstring). -/
  botCode_is_quine : IsComputationalQuine botCode
  /-- Restates the inherited `AFAStructure` field `bot_self_mem`; it records the intent
      of the bridge and adds no content beyond what `extends AFAStructure L` already
      supplies.
      The intended reading set `selfMem bot` beside `eval botCode = selfApply botCode`;
      the two are not equated: one is about an element of `L`, the other about a `Code` (when an `=`
      between them typechecks: `ZeroParadox/Computability/ComputationCannotBe.lean` § IV). -/
  bot_self_mem_from_kleene : AFAStructure.selfMem (bot : L)

/-! ## § III. T-COMP and `da2_bottom_characterization` — the three-way equivalence, and where the
fourth face sits -/

/-- T-COMP (Computational Grounding Theorem):
    In any KleeneStructure lattice, **three** characterisations of ⊥ of `L` are proved
    equivalent by this theorem together with `da2_bottom_characterization`:
      (1) Quine atom  — IsQuineAtom q  (AFA self-containment, set-theoretic)
      (2) Bottom      — q = ⊥          (order-theoretic minimum)
      (3) Join identity — ∀ x, q ∨ x = x  (algebraic generator)

    **Honest fence.** This statement is (1) ↔ ((2) ∧ (3)), and the proof term is literally
    `t_exec_triple_iff`, a ZP-J result that does not mention computation. (2) ↔ (3) is a
    second theorem, `da2_bottom_characterization` (`ZeroParadox/Order/Snap.lean`); the
    three-way equivalence is the two together (the `example` after this theorem). The fourth
    characterisation,

      (4) Kleene fixed point — computational self-reference,

    is **not** a clause of this theorem. It enters as the `KleeneStructure` class field
    `botCode_is_quine` — a typeclass *requirement*, as the file header states. Reading
    (1)–(4) as "the same structural role in four formal languages" is the framework's
    interpretation of that arrangement, not a theorem proved here.

    Two facts that keep the fence honest:
    * (4) is a condition on a `Code`, (1)–(3) are conditions on an element of `L`.
      There is no equality across those types, and none is claimed.
    * (1)–(3) pick out a **unique** element (`quine_unique`), while the computational
      fixed points form an **infinite** family (`infinite_quine_family`; its members are
      told apart by `congrArg`, the `example` after `selfApply`, not by
      `quine_goedel_injective`). A unique element and an infinite family are not
      identified by this theorem; see the note in § II on why the non-uniqueness is
      structurally expected, and § VI on what the family actually is. -/
theorem t_comp {L : Type*} [ZPSemilattice L] [KleeneStructure L] (q : L) :
    IsQuineAtom q ↔ q = bot ∧ ∀ x : L, join q x = x :=
  t_exec_triple_iff q

-- `Statement:` the three-way equivalence, pairwise: (1) ↔ (2) is `t_exec_iff`, (3) ↔ (2) is
-- `da2_bottom_characterization`; `t_comp` alone gives (1) ↔ ((2) ∧ (3)).
example {L : Type*} [ZPSemilattice L] [KleeneStructure L] (q : L) :
    (IsQuineAtom q ↔ q = bot) ∧ ((∀ x : L, join q x = x) ↔ q = bot) :=
  ⟨t_exec_iff q, da2_bottom_characterization q⟩

/-- Any element satisfying the AFA Quine-atom property equals ⊥.

    **Honest fence.** The statement quantifies over elements of `L` and mentions no
    computational fixed point; the proof term is `t_exec`, a pure ZP-J result. The
    `KleeneStructure` hypothesis is inert *on this proof route* — it supplies the
    `AFAStructure` this inherits from, and nothing else is used. It is not absent from
    the axiom footprint, which follows the statement as well as the proof (see the footprint note in
    `ZeroParadox/Computability/Kleene.md`). No equation relates `botCode` to this
    element (the identity reading is retired, § II); under the `eval` step no single code
    occupies the die's Quine-atom role, and for computable `eval`-respecting maps a class of
    codes does (`codes_vs_classes`, § IX-b). -/
theorem kleene_quine_is_bot {L : Type*} [ZPSemilattice L] [KleeneStructure L]
    (q : L) (hq : IsQuineAtom q) : q = bot :=
  t_exec q hq

/-- Rogers' fixed-point theorem (Mathlib: fixed_point) as used in ZP-K:
    for any total computable transformation of codes, a fixed point exists.
    This is the foundation of the Kleene connection — programs can always
    be self-referential. -/
theorem roger_fixed_point_exists (f : Code → Code) (hf : Computable f) :
    ∃ c : Code, eval (f c) = eval c :=
  fixed_point hf

/-! ## § IV. DA-1: the Lean witnesses -/

/-- DA-1 (Computational Grounding): in any KleeneStructure lattice, the bottom
    element is a Quine atom.

    **Honest fence.** The proof is `bot_is_quine_atom` from ZP-J: ⊥ is self-containing
    by the class field `bot_self_mem` and unique by `quine_unique`. Both are *fields*,
    so this statement unpacks the structure's own requirements — it does not derive
    them. Nothing computational appears in the statement or the proof.

    The reading "if ⊥ executes at all, it is its own executor" (ZP-E, DA-1 Path 1) is the
    framework's interpretation of `bot_self_mem`.
    That the configuration reaching P₀ is running is the occurrence commitment, which
    DA-1 consumes (ZP-E). Neither is a separate Lean theorem. -/
theorem da1_computational {L : Type*} [ZPSemilattice L] [KleeneStructure L] :
    IsQuineAtom (bot : L) :=
  bot_is_quine_atom

/-- Both DA-1 witnesses hold together: ⊥ is an AFA Quine atom, and the class's chosen
    `botCode` is a computational quine.

    **Honest fence.** The statement is a **conjunction**, and a conjunction is not an
    identity. Each conjunct comes from a class field (`bot_self_mem`,
    `botCode_is_quine`); nothing here shows the two are the same fact, and they cannot
    be equated in Lean — one is a property of an element of `L`, the other of a `Code`.

    The framework's reading — that Path 1 (AFA: nothing external to ⊥ can execute it)
    and Path 3 (AIT: no shorter external program generates it) are one structural fact
    expressed in two languages — is the framework's argument for DA-1's precondition,
    carried by this pair of witnesses, not proved by it.

    Note also that `IsComputationalQuine` is a *periodicity* condition, satisfied by
    constant codes (`hconst_quine`, in the proof of `infinite_quine_family`). So the
    second conjunct alone does not pin self-reference; see § VI. -/
theorem da1_paths_unified {L : Type*} [ZPSemilattice L] [KleeneStructure L] :
    IsQuineAtom (bot : L) ∧ IsComputationalQuine (KleeneStructure.botCode (L := L)) :=
  ⟨bot_is_quine_atom, KleeneStructure.botCode_is_quine⟩

/-- ⊥ is a Quine atom, and it is the only one.

    **Honest fence.** Both conjuncts are ZP-J results recombined (`bot_is_quine_atom`,
    `t_exec`); neither mentions computation, and the `KleeneStructure` hypothesis is
    inert in the proof. The statement is about existence-and-uniqueness of the
    self-containing element in `L`, nothing more.

    The framework's reading — that ⊥ is not a description awaiting an external
    executor but IS the executor — is the argument this witness supports. It rules out
    an external executor, not an inert ⊥: that the configuration reaching P₀ is running
    is the occurrence commitment, which DA-1 consumes (ZP-E). "No external program is
    prior to ⊥" is a requirement the framework imposes rather than derives here. -/
theorem description_instantiation_gap_closed {L : Type*} [ZPSemilattice L]
    [KleeneStructure L] : IsQuineAtom (bot : L) ∧
    ∀ (q : L), IsQuineAtom q → q = bot := by
  exact ⟨bot_is_quine_atom, fun q hq => t_exec q hq⟩

/-! ## § V. MachinePhase — the Concrete Lean Counterpart of DA-1's Path 1

AFAStructure and KleeneStructure instances for ZP-E's MachinePhase model. `Reading:` CARRIER —
selfMem x := x = bot is the shadow of the Quine atom (CC-2) on a two-element carrier, not the
literal x = {x}, which is refuted in Mathlib's `ZFSet` (the `example` after `no_quine_atom` in
`ZeroParadox/Settheory/Wall.lean`; `zfset_selfOnlyAt_mem_iff` makes it the die's Quine-atom role), and
the role's two charts are `zfset_quine_role_unoccupied` (no set occupies the role) and `cofix_quine_role_occupied` (occupied in the coalgebra chart,
`ZeroParadox/Settheory/Coalgebra.lean`). Anti-foundation is not required at the typeclass level:
the definition makes ⊥ of `MachinePhase` the unique element satisfying `selfMem`, axiom-free. -/

open ZeroParadox ZeroParadox

/-- AFAStructure instance for MachinePhase.
    selfMem x := x = bot (bot = .initial = c₀).
    The unique element satisfying `selfMem` is the initial state, ⊥ of `MachinePhase`.
    This is the shadow of the Quine atom (CC-2), not the literal x = {x}; the Quine-atom
    role's two charts are in the § V header. -/
-- [ZP-CUSTOM] instance: AFAStructure MachinePhase | reason: selfMem x := x = bot is the shadow of AFA self-containment on MachinePhase. The literal x = {x} is statable in Mathlib's well-founded ZFSet and refuted there (no set occupies the die's Quine-atom role, zfset_quine_role_unoccupied, ZeroParadox/Settheory/Wall.lean); the coalgebra chart Cofix idPF_Coalgebra.Obj occupies it (cofix_quine_role_occupied, ZeroParadox/Settheory/Coalgebra.lean). Quine uniqueness and bot_self_mem are provable by rfl. This is the concrete Lean counterpart of Path 1 for ZP-E's machine model; DA-1 itself is closed given DP-2 (da1_minimal_path).
instance machinePhaseAFA : AFAStructure MachinePhase where
  selfMem x      := x = bot
  quine_unique _ _ hx hy := hx.trans hy.symm
  bot_self_mem   := rfl

/-- KleeneStructure instance for MachinePhase.
    `botCode` is `Classical.choose` applied to `computational_quine_exists` — *some*
    code satisfying `IsComputationalQuine`, whose existence is guaranteed by
    `kleene_fixed_point_exists` (Kleene's second recursion theorem). It is not a
    distinguished code, and the predicate it satisfies is a periodicity condition that
    constant codes also meet (§ VI). Reading it as "the code that IS its own program,
    the computational expression of `bot_self_mem`" is not a property this instance
    establishes, and that reading's identity half is retired (§ II). -/
-- [ZP-CUSTOM] instance: KleeneStructure MachinePhase (noncomputable) | reason: botCode chosen via Classical.choose — it names SOME computational quine and not a distinguished one. isComputationalQuine_undecidable says the MEMBERSHIP PREDICATE is not a ComputablePred, which is why nothing can pin down which code was chosen — it does NOT say no algorithm names a witness, and the constant codes are witnesses. The noncomputable marker comes from this instance's choice of botCode; a computable instance with a constant code also satisfies the class, so the noncomputable marker belongs to the instance, not to DA-1's computational path.
noncomputable instance machinePhaseKleene : KleeneStructure MachinePhase where
  botCode               := Classical.choose computational_quine_exists
  botCode_is_quine      := Classical.choose_spec computational_quine_exists
  bot_self_mem_from_kleene := rfl

-- `Statement:` a computable `KleeneStructure MachinePhase` instance exists: the constant code `Code.const 0`
-- meets `botCode_is_quine`, and this `example` compiles without `noncomputable` or `Classical.choose`.
example : KleeneStructure MachinePhase :=
  { machinePhaseAFA with
    botCode := Code.const 0
    botCode_is_quine := by
      show eval (Code.const 0) = selfApply (Code.const 0)
      funext m
      simp [selfApply, eval_const]
    bot_self_mem_from_kleene := rfl }

/-- Path 1's Lean counterpart (concrete): in the MachinePhase semilattice, ⊥ is a Quine atom.
    Follows from `da1_computational` at the MachinePhase KleeneStructure instance.

    **Honest fence — read this before citing the theorem.** What Lean proves is exactly
    `IsQuineAtom (bot : MachinePhase)`: the initial state is self-containing, and it is
    the only such state. The self-containment comes from the `AFAStructure` instance
    for `MachinePhase` (`machinePhaseAFA`'s `bot_self_mem`), not from any computational
    field — `KleeneStructure`'s `bot_self_mem_from_kleene` is inert on this proof
    route.

    The reading "c₀ is self-**executing** — not a static description awaiting an
    external interpreter" is the framework's: that the configuration reaching P₀ is
    running is the occurrence commitment, which DA-1 consumes (ZP-E). It is meaning attached to this Lean fact, **not** what the
    statement carries. Two specifics that matter when this theorem is cited as
    computational grounding:
    * The statement mentions no `Code` and no execution.
    * `botCode` here is `Classical.choose computational_quine_exists` — *some*
      computational quine, not a distinguished one. `IsComputationalQuine` is a
      periodicity condition satisfied by constant codes (`hconst_quine`, a `have` inside `infinite_quine_family`, § VI), so the
      chosen witness need not itself exhibit self-reference. -/
theorem da1_closed_concrete : IsQuineAtom (bot : MachinePhase) :=
  da1_computational

-- `Statement:` the same statement, proved without the Kleene instance; `bot_is_quine_atom` is axiom-free (`ZeroParadox/AxiomProfile.lean`).
example : IsQuineAtom (bot : MachinePhase) :=
  @bot_is_quine_atom MachinePhase _ machinePhaseAFA

/-! ## § VI. Function-Gödel-Number Correspondence

Argument, fences, prior art and the three formal results of this section:
`ZeroParadox/Computability/Kleene.md`. -/

/-- For any computational quine c, the Gödel number encode(c) is a period of
    eval c in the selfApply sense: eval c n = eval c (encode(c) + n) for all n.
    This makes explicit what IsComputationalQuine encodes definitionally: the index is
    a period. Note "a", not "the" — nothing here shows encode(c) is the *least* period,
    and a constant code is periodic with every period, so this alone does not make the
    function and the Gödel number mutually determining. -/
theorem quine_period_is_goedel (c : Code) (hc : IsComputationalQuine c) :
    ∀ n : ℕ, eval c n = eval c (Encodable.encode c + n) := by
  intro n
  have h := congr_fun hc n
  simp only [selfApply] at h
  exact h

/-- Among computational quines, equal Gödel numbers imply equal codes.

    **Honest fence.** The proof is `Encodable.encode_inj` — injectivity of the encoding
    on all of `Code`. Both quine hypotheses are bound to `_` and are unused, so this is
    a fact about the encoding, not about quines specifically. No map from an
    instantiation index to a code exists anywhere in this development, and none could be
    stated as an equality against a lattice element (§ VI fence above). The framework's
    reading — that each successive bottom carries its own distinct code — is an
    interpretation of the family, not a theorem here. -/
theorem quine_goedel_injective (c₁ c₂ : Code)
    (_ : IsComputationalQuine c₁) (_ : IsComputationalQuine c₂)
    (h : Encodable.encode c₁ = Encodable.encode c₂) : c₁ = c₂ :=
  Encodable.encode_inj.mp h

/-- The predicate "c halts on its own Gödel number" is undecidable.
    Proof: reduce from halting_problem 0. The function φ(c) = Code.comp c (Code.const 0)
    satisfies eval (φ c) k = eval c 0 for all k, so if the self-halting predicate were
    computable, composing with φ would decide "c halts on 0" — contradicting halting_problem 0.
    For a quine c, quine_period_is_goedel ties halting at any n to halting at encode(c) + n;
    at n = 0, halting on its own Gödel number is halting on 0. -/
theorem self_halting_undecidable :
    ¬ComputablePred (fun c : Code => (eval c (Encodable.encode c)).Dom) := by
  intro h
  apply ComputablePred.halting_problem 0
  -- φ(c) = Code.comp c (Code.const 0): run c on 0 regardless of actual input
  have φ_comp : Computable (fun c : Code => Code.comp c (Code.const 0)) :=
    (primrec₂_comp.comp Primrec.id (Primrec.const _)).to_comp
  -- eval (φ c) k = eval c 0 for all k, c  (const 0 feeds 0 to c regardless of k)
  have φ_eval : ∀ (c : Code) (k : ℕ), eval (Code.comp c (Code.const 0)) k = eval c 0 := by
    intro c k
    change eval (Code.const 0) k >>= eval c = eval c 0
    rw [eval_const]
    exact Part.bind_some 0 _
  -- Compose h (deciding self-halting) with φ to get ComputablePred for halting-at-0
  -- Use the same DecidablePred instance w that h carries, composed with φ
  obtain ⟨w, hdec⟩ := h
  have h_phi : ComputablePred (fun c : Code =>
      (eval (Code.comp c (Code.const 0)) (Encodable.encode (Code.comp c (Code.const 0)))).Dom) :=
    ⟨fun c => w (Code.comp c (Code.const 0)), hdec.comp φ_comp⟩
  exact h_phi.of_eq fun c => by simp [φ_eval]

/-- The predicate IsComputationalQuine is undecidable: no algorithm identifies
    which codes are Kleene fixed points of selfApply.

    Proof: reduce from self_halting_undecidable.
    For each c : Code, construct φ c = Code.comp Code.right
      (Code.pair (Code.comp c (Code.const (encode c))) (Code.pair Code.left Code.right)).
    Behavior: eval (φ c) n = (eval c (encode c)).bind (fun _ => Part.some n).
      — diverges everywhere when c does not halt on encode c
      — equals Part.some n for all n when c halts on encode c
    Key encoding fact: encode (φ c) ≠ 0 (φ c is a Code.comp term; Code.zero has encoding 0;
      constructor distinctness + injectivity gives encode (φ c) ≠ encode Code.zero = 0).
    Iff: IsComputationalQuine (φ c) ↔ ¬(eval c (encode c)).Dom.
      Backward (¬Dom → quine): φ c diverges everywhere; selfApply (φ c) n =
        eval (φ c) (encode (φ c) + n) = Part.none; so eval (φ c) = selfApply (φ c). ✓
      Forward (quine → ¬Dom), by contrapositive: Dom gives eval (φ c) n = Part.some n.
        At n = 0: eval (φ c) 0 = Part.some 0 and selfApply (φ c) 0 = Part.some (encode (φ c)).
        Quineness forces encode (φ c) = 0, contradicting the encoding fact. ✓
    Composing hD (hypothetical decider for IsComputationalQuine) with the computable
    map c ↦ φ c gives a decider for ¬self-halting; negating gives a decider for
    self-halting; self_halting_undecidable finishes. -/
theorem isComputationalQuine_undecidable :
    ¬ComputablePred (fun c : Code => IsComputationalQuine c) := by
  intro hD
  apply self_halting_undecidable
  -- φ c: run c on encode c; if halts return input; if diverges return nothing
  let φ : Code → Code := fun c =>
    Code.comp Code.right
      (Code.pair (Code.comp c (Code.const (Encodable.encode c)))
                 (Code.pair Code.left Code.right))
  -- Behavioral lemma: eval (φ c) n = (eval c (encode c)).bind (fun _ => Part.some n)
  -- Proved by case-splitting on whether eval c (encode c) has a value.
  have φ_eval : ∀ (c : Code) (n : ℕ),
      eval (φ c) n = (eval c (Encodable.encode c)).bind (fun _ => Part.some n) := by
    intro c n
    simp only [φ]
    rcases Part.eq_none_or_eq_some (eval c (Encodable.encode c)) with h | ⟨v, h⟩
    · -- Diverge: eval c (encode c) = Part.none → eval (φ c) n = Part.none
      rw [h, Part.bind_none]
      -- inner comp evaluates to Part.none
      have hc : eval (Code.comp c (Code.const (Encodable.encode c))) n = Part.none := by
        show eval (Code.const (Encodable.encode c)) n >>= eval c = Part.none
        rw [eval_const]
        exact (Part.bind_some _ _).trans h
      -- pair with Part.none first arg evaluates to Part.none
      have hp : eval (Code.pair (Code.comp c (Code.const (Encodable.encode c)))
                                 (Code.pair Code.left Code.right)) n = Part.none := by
        show Nat.pair <$> eval (Code.comp c (Code.const (Encodable.encode c))) n
                     <*> eval (Code.pair Code.left Code.right) n = Part.none
        rw [hc, Part.map_eq_map, Part.map_none]
        simp only [Seq.seq, Part.bind]
        exact Part.assert_neg Part.not_none_dom
      -- outer comp: eval pair >>= eval right = Part.none >>= _ = Part.none
      show eval (Code.pair (Code.comp c (Code.const (Encodable.encode c)))
                            (Code.pair Code.left Code.right)) n >>= eval Code.right = Part.none
      rw [hp]; exact Part.bind_none _
    · -- Halting: eval c (encode c) = Part.some v → eval (φ c) n = Part.some n
      rw [h, Part.bind_some]
      have hc : eval (Code.comp c (Code.const (Encodable.encode c))) n = Part.some v := by
        show eval (Code.const (Encodable.encode c)) n >>= eval c = Part.some v
        rw [eval_const]
        exact (Part.bind_some _ _).trans h
      -- eval (pair left right) n = Part.some n (definitional: ↑f applies to give Part.some)
      have h_lr : eval (Code.pair Code.left Code.right) n = Part.some n := by
        show Nat.pair <$> (Part.some n.unpair.1) <*> (Part.some n.unpair.2) = Part.some n
        rw [Part.map_eq_map, Part.map_some]
        -- Part.some (Nat.pair n.unpair.1) <*> Part.some n.unpair.2 = Part.some n
        show Part.bind (Part.some (Nat.pair n.unpair.1)) (fun f => f <$> Part.some n.unpair.2) = Part.some n
        rw [Part.bind_some]
        simp [Part.map_eq_map, Part.map_some, Nat.pair_unpair]
      have hp : eval (Code.pair (Code.comp c (Code.const (Encodable.encode c)))
                                 (Code.pair Code.left Code.right)) n = Part.some (Nat.pair v n) := by
        show Nat.pair <$> eval (Code.comp c (Code.const (Encodable.encode c))) n
                     <*> eval (Code.pair Code.left Code.right) n = Part.some (Nat.pair v n)
        rw [hc, h_lr, Part.map_eq_map, Part.map_some]
        -- Part.some (Nat.pair v) <*> Part.some n = Part.some (Nat.pair v n)
        show Part.bind (Part.some (Nat.pair v)) (fun f => f <$> Part.some n) = Part.some (Nat.pair v n)
        rw [Part.bind_some]
        simp [Part.map_eq_map, Part.map_some]
      -- outer comp: Part.bind (eval pair n) (eval right) = Part.some n
      show Part.bind (eval (Code.pair (Code.comp c (Code.const (Encodable.encode c)))
                                       (Code.pair Code.left Code.right)) n) (eval Code.right) = Part.some n
      rw [hp]
      refine (Part.bind_some _ _).trans ?_
      show Part.some (Nat.pair v n).unpair.2 = Part.some n
      simp [Nat.unpair_pair]
  -- Encoding: encode (φ c) ≠ 0 for all c
  have φ_enc : ∀ c : Code, Encodable.encode (φ c) ≠ 0 := by
    intro c heq
    have h0 : Encodable.encode Code.zero = 0 := by decide
    have hne : φ c ≠ Code.zero := by simp [φ]
    exact hne (Encodable.encode_inj.mp (heq.trans h0.symm))
  -- IsComputationalQuine (φ c) ↔ ¬(eval c (encode c)).Dom
  have φ_iff : ∀ c : Code,
      IsComputationalQuine (φ c) ↔ ¬(eval c (Encodable.encode c)).Dom := by
    intro c
    constructor
    · -- quine → ¬Dom: contrapositive — Dom → not a quine
      contrapose!
      intro h_dom hq
      -- extract a value from Dom
      have hv : eval c (Encodable.encode c) = Part.some ((eval c (Encodable.encode c)).get h_dom) :=
        (Part.some_get h_dom).symm
      -- eval (φ c) n = Part.some n for all n
      have heval : ∀ n, eval (φ c) n = Part.some n := fun n => by
        rw [φ_eval, hv, Part.bind_some]
      -- quineness at 0: eval (φ c) 0 = selfApply (φ c) 0
      have h0 := congr_fun hq 0
      simp only [selfApply] at h0
      rw [heval 0, heval (Encodable.encode (φ c) + 0)] at h0
      -- Part.some 0 = Part.some (encode (φ c) + 0) → encode (φ c) = 0
      have henc : Encodable.encode (φ c) = 0 := by
        have := Part.some_inj.mp h0
        omega
      exact φ_enc c henc
    · -- ¬Dom → quine: both sides Part.none, equal trivially
      intro h_not
      funext n
      have hdiv : eval c (Encodable.encode c) = Part.none := Part.eq_none_iff'.mpr h_not
      -- LHS: eval (φ c) n = Part.none
      rw [φ_eval, hdiv, Part.bind_none]
      -- RHS: selfApply (φ c) n = eval (φ c) (encode (φ c) + n) = Part.none
      simp only [selfApply]
      rw [φ_eval, hdiv, Part.bind_none]
  -- Computability of c ↦ φ c: each Code constructor application is primitive recursive
  have φ_comp : Computable φ := by
    show Computable (fun c : Code => Code.comp Code.right
        (Code.pair (Code.comp c (Code.const (Encodable.encode c)))
                   (Code.pair Code.left Code.right)))
    apply Primrec.to_comp
    exact primrec₂_comp.comp (Primrec.const Code.right)
      (primrec₂_pair.comp
        (primrec₂_comp.comp Primrec.id (primrec_const.comp Primrec.encode))
        (Primrec.const (Code.pair Code.left Code.right)))
  -- Compose: hD ∘ φ gives decider for ¬self-halting; negate for self-halting
  -- hD = ⟨instD, hD_comp⟩ where instD : DecidablePred IsComputationalQuine
  rcases hD with ⟨instD, hD_comp⟩
  have hComp_phi : ComputablePred (fun c : Code => IsComputationalQuine (φ c)) :=
    ⟨fun c => instD (φ c), hD_comp.comp φ_comp⟩
  have hNeg : ComputablePred (fun c : Code => ¬(eval c (Encodable.encode c)).Dom) :=
    hComp_phi.of_eq (fun c => φ_iff c)
  exact hNeg.not.of_eq (fun c => not_not)

/-- The family of computational quines is infinite: for any n, a quine with
    Gödel number greater than n exists.
    Distinct Gödel numbers give distinct codes (the `congrArg` `example` after `selfApply`), so the family is
    infinite; `quine_goedel_injective` is the converse direction and is not cited, though the
    proof uses the same injectivity, `Encodable.encode_inj`.
    Note what witnesses it: the constant codes. So the family is unbounded, and this
    theorem does not show its members are instantiation bottoms — reading it as "the
    DA-2 succession has no finite bound" is the framework's interpretation.
    Proof: Code.const k is a quine for every k (constant functions satisfy the selfApply
    condition: both sides reduce to Part.some k). Code.const is injective (Mathlib:
    const_inj) and Encodable.encode is injective, so encode ∘ Code.const is an injective
    map ℕ → ℕ with infinite range — hence unbounded. No padding lemma required. -/
theorem infinite_quine_family :
    ∀ n : ℕ, ∃ c : Code, IsComputationalQuine c ∧ n < Encodable.encode c := by
  intro n
  -- Code.const k always returns k regardless of input, so both sides of eval c = selfApply c
  -- reduce to Part.some k: constant functions are quines.
  have hconst_quine : ∀ k : ℕ, IsComputationalQuine (Code.const k) := fun k => by
    show eval (Code.const k) = selfApply (Code.const k)
    funext m
    simp [selfApply, eval_const]
  -- encode ∘ Code.const is injective: const_inj (Mathlib) + encode_inj
  have hinj : Function.Injective (fun k : ℕ => Encodable.encode (Code.const k)) :=
    fun a b h => const_inj (Encodable.encode_inj.mp h)
  -- Injective ℕ → ℕ has infinite range, hence unbounded
  have hinf : (Set.range (fun k : ℕ => Encodable.encode (Code.const k))).Infinite :=
    Set.infinite_range_of_injective hinj
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n < Encodable.encode (Code.const k) := by
    by_contra h
    push Not at h
    apply hinf
    apply Set.Finite.subset (Finset.finite_toSet (Finset.range (n + 1)))
    intro x hx
    obtain ⟨k, rfl⟩ := hx
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (h k)
  exact ⟨Code.const k, hconst_quine k, hk⟩

/-! ### § VII. The two spellings of a code's Gödel number

Mathlib proves `Encodable.encode = encodeCode`, so the pair below names the same natural
number. Both are `rfl` and do no work; their axiom footprints differ, because
`Encodable.encode` routes through the `Denumerable Code` instance and `encodeCode` does not.
Witnesses for ZP-K § IV's measurement table. -/

/-- The raw numbering function, applied to itself. `rfl`. -/
theorem encodeCode_self (c : Code) : encodeCode c = encodeCode c := rfl

/-- The same Gödel number, spelled through the `Encodable` instance. `rfl`. -/
theorem encode_self (c : Code) : Encodable.encode c = Encodable.encode c := rfl

/-! ## § VIII. Infinitely many fixed points, padding, and a self-printing universal code

Argument, fences and controls: `ZeroParadox/Computability/Kleene.md` § VIII. -/

/-- `Statement:` for partial computable `F`, some code `c` with `eval c = F c` has Gödel
    number above any given bound `N`. -/
theorem fixed_point₂_unbounded {F : Code → ℕ →. ℕ} (hF : Partrec₂ F) (N : ℕ) :
    ∃ c : Code, eval c = F c ∧ N < Encodable.encode c := by
  classical
  let d : ℕ → Code := fun k =>
    if eval (Denumerable.ofNat Code k) 0 = Part.some 0 then Code.const 1 else Code.const 0
  let L : List Code := (List.range (N + 1)).map d
  let F' : Code → ℕ →. ℕ := fun c x =>
    cond (decide (Encodable.encode c ≤ N)) (eval (L.getD (Encodable.encode c) Code.zero) x)
      (F c x)
  have hF' : Partrec₂ F' := by
    have hc : Computable fun p : Code × ℕ => decide (Encodable.encode p.1 ≤ N) :=
      (Primrec.nat_le.decide.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.const N)).to_comp
    have hf : Partrec fun p : Code × ℕ => eval (L.getD (Encodable.encode p.1) Code.zero) p.2 :=
      eval_part.comp
        ((Primrec.list_getD Code.zero).comp (Primrec.const L)
          (Primrec.encode.comp Primrec.fst)).to_comp Computable.snd
    exact (Partrec.cond hc hf hF).of_eq fun p => rfl
  obtain ⟨c, hc⟩ := fixed_point₂ hF'
  by_cases hN : Encodable.encode c ≤ N
  · exfalso
    have hL : L.getD (Encodable.encode c) Code.zero = d (Encodable.encode c) := by
      simp [L, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hN]
    have hev : eval c = eval (d (Encodable.encode c)) := by
      rw [hc]; funext x; simp only [F', hN, decide_true, Bool.cond_true, hL]
    have h0 := congrFun hev 0
    by_cases hz : eval c 0 = Part.some 0
    · have : d (Encodable.encode c) = Code.const 1 := by
        simp [d, Denumerable.ofNat_encode, hz]
      rw [this, hz] at h0; simp at h0
    · have : d (Encodable.encode c) = Code.const 0 := by
        simp [d, Denumerable.ofNat_encode, hz]
      rw [this, eval_const] at h0; exact hz h0
  · refine ⟨c, ?_, by omega⟩
    rw [hc]; funext x; simp [F', hN]

/-- `Statement:` for partial computable `F`, the codes `c` with `eval c = F c` form an
    infinite set. -/
theorem fixed_points_infinite {F : Code → ℕ →. ℕ} (hF : Partrec₂ F) :
    {c : Code | eval c = F c}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image Encodable.encode).bddAbove
  obtain ⟨c, hc, hcB⟩ := fixed_point₂_unbounded hF B
  have := hB ⟨c, hc, rfl⟩
  omega

/-- `Statement:` the padding lemma: a partial recursive `g` has infinitely many codes. -/
theorem padding {g : ℕ →. ℕ} (hg : Nat.Partrec g) : {c : Code | eval c = g}.Infinite := by
  have : Partrec₂ fun (_ : Code) (x : ℕ) => g x :=
    ((Partrec.nat_iff.2 hg).comp Computable.snd).to₂
  exact fixed_points_infinite this

/-- `Statement:` on every input `Nat.pair 0 n`, `c` returns its own Gödel number. -/
def SelfPrints (c : Code) : Prop :=
  ∀ n, eval c (Nat.pair 0 n) = Part.some (Encodable.encode c)

/-- `Statement:` on every input `Nat.pair (e + 1) n`, `c` agrees with the code numbered `e`. -/
def Universal (c : Code) : Prop :=
  ∀ e n, eval c (Nat.pair (e + 1) n) = eval (Denumerable.ofNat Code e) n

/-- `Statement:` the transformation whose fixed points are self-printing and universal:
    channel `0` returns the Gödel number of `c`, channel `e + 1` is `eval` of code `e`. -/
noncomputable def selfPrintOrDelegate (c : Code) (x : ℕ) : Part ℕ :=
  (x.unpair.1).casesOn (Part.some (Encodable.encode c))
    (fun e => eval (Denumerable.ofNat Code e) x.unpair.2)

/-- `Statement:` `selfPrintOrDelegate` is partial computable. -/
theorem selfPrintOrDelegate_partrec : Partrec₂ selfPrintOrDelegate := by
  have h := Partrec.nat_casesOn_right (α := Code × ℕ) (σ := ℕ)
    (f := fun p => p.2.unpair.1) (g := fun p => Encodable.encode p.1)
    (h := fun p e => eval (Denumerable.ofNat Code e) p.2.unpair.2)
    ((Computable.fst.comp Computable.unpair).comp Computable.snd)
    (Computable.encode.comp Computable.fst)
    (eval_part.comp ((Computable.ofNat Code).comp Computable.snd)
      ((Computable.snd.comp Computable.unpair).comp (Computable.snd.comp Computable.fst))).to₂
  exact h.of_eq fun p => rfl

/-- `Statement:` a fixed point of `selfPrintOrDelegate` is self-printing and universal. -/
theorem selfPrints_universal_of_fixedPoint (c : Code) (h : eval c = selfPrintOrDelegate c) :
    SelfPrints c ∧ Universal c := by
  refine ⟨fun n => ?_, fun e n => ?_⟩
  · rw [h]; simp [selfPrintOrDelegate]
  · rw [h]; simp [selfPrintOrDelegate]

/-- `Statement:` a code that is both self-printing and universal exists. -/
theorem selfref_universal_exists : ∃ c : Code, SelfPrints c ∧ Universal c := by
  obtain ⟨c, hc⟩ := fixed_point₂ selfPrintOrDelegate_partrec
  exact ⟨c, selfPrints_universal_of_fixedPoint c hc⟩

/-- `Statement:` and infinitely many such codes exist. -/
theorem selfref_universal_infinite : {c : Code | SelfPrints c ∧ Universal c}.Infinite :=
  (fixed_points_infinite selfPrintOrDelegate_partrec).mono
    fun c hc => selfPrints_universal_of_fixedPoint c hc

-- `Statement:` CONTROL: no constant code is universal, so the constant codes, which meet
-- `IsComputationalQuine` (`infinite_quine_family`), never meet `SelfPrints ∧ Universal`.
example (k : ℕ) : ¬ Universal (Code.const k) := by
  intro h
  have h1 := h (Encodable.encode Code.succ) 0
  have h0 := h (Encodable.encode Code.zero) 0
  rw [Denumerable.ofNat_encode] at h1 h0
  have e1 : eval Code.succ 0 = Part.some 1 := rfl
  have e0 : eval Code.zero 0 = Part.some 0 := rfl
  rw [eval_const, e1] at h1
  rw [eval_const, e0] at h0
  exact absurd ((Part.some_inj.1 h1).symm.trans (Part.some_inj.1 h0)) (by decide)

-- `Statement:` `Code.zero` is `Code.const 0`, so the control above covers it.
example : Code.const 0 = Code.zero := rfl

-- `Statement:` CONTROL: `Code.zero` is self-printing, since its Gödel number is `0`; so
-- `SelfPrints` alone holds of a code that is not universal.
example : SelfPrints Code.zero := fun _ => by
  rw [(by decide : Encodable.encode Code.zero = 0)]; rfl

/-- `Statement:` CONTROL: a universal code that is not self-printing exists. -/
theorem universal_not_selfprints : ∃ u : Code, Universal u ∧ ¬ SelfPrints u := by
  let G : ℕ →. ℕ := fun x =>
    (x.unpair.1).casesOn (Part.some 0) (fun e => eval (Denumerable.ofNat Code e) x.unpair.2)
  have hG : Partrec G := by
    have h := Partrec.nat_casesOn_right (α := ℕ) (σ := ℕ)
      (f := fun x => x.unpair.1) (g := fun _ => 0)
      (h := fun x e => eval (Denumerable.ofNat Code e) x.unpair.2)
      (Computable.fst.comp Computable.unpair) (Computable.const 0)
      (eval_part.comp ((Computable.ofNat Code).comp Computable.snd)
        ((Computable.snd.comp Computable.unpair).comp Computable.fst)).to₂
    exact h.of_eq fun x => rfl
  obtain ⟨u, hu⟩ := exists_code.1 (Partrec.nat_iff.1 hG)
  refine ⟨u, fun e n => by rw [hu]; simp [G], fun hs => ?_⟩
  have h0 := hs 0
  rw [hu] at h0
  simp [G] at h0
  have huz : u = Code.zero := by
    apply Encodable.encode_injective
    rw [(by decide : Encodable.encode Code.zero = 0)]; omega
  have hU : eval u (Nat.pair (Encodable.encode Code.succ + 1) 0) = eval Code.succ 0 := by
    rw [hu]; simp [G]
  have hs1 : eval Code.succ 0 = Part.some 1 := rfl
  have hz0 : eval Code.zero (Nat.pair (Encodable.encode Code.succ + 1) 0) = Part.some 0 := rfl
  rw [huz, hz0, hs1] at hU
  exact absurd (Part.some_inj.1 hU) (by decide)

/-- `Statement:` two self-printing codes with the same `eval` are the same code.
    `Reading:` among self-printing codes, behaviour determines the code (`Kleene.md` § VIII). -/
theorem selfprints_behaviour_injective {c₁ c₂ : Code} (h₁ : SelfPrints c₁)
    (h₂ : SelfPrints c₂) (he : eval c₁ = eval c₂) : c₁ = c₂ := by
  have := congrFun he (Nat.pair 0 0)
  rw [h₁, h₂] at this
  exact Encodable.encode_injective (Part.some_inj.mp this)

/-- `Statement:` two self-printing universal codes agree on every channel `e + 1`, and two
    distinct ones differ on channel `0`, where each returns its own Gödel number.
    `Reading:` replicas share everything but the address (`Kleene.md` § VIII). -/
theorem selfPrints_universal_address {c d : Code} (hc : SelfPrints c ∧ Universal c)
    (hd : SelfPrints d ∧ Universal d) :
    (∀ e n, eval c (Nat.pair (e + 1) n) = eval d (Nat.pair (e + 1) n)) ∧
      (c ≠ d → ∀ n, eval c (Nat.pair 0 n) ≠ eval d (Nat.pair 0 n)) := by
  refine ⟨fun e n => by rw [hc.2, hd.2], fun hne n h => hne ?_⟩
  rw [hc.1, hd.1] at h
  exact Encodable.encode_injective (Part.some_inj.mp h)

-- `Statement:` CONTROL: `Universal` carries the first half: a self-printing universal code and
-- `Code.zero`, which is self-printing and not universal, differ on a channel `e + 1`.
example {c : Code} (hc : SelfPrints c ∧ Universal c) :
    eval c (Nat.pair (Encodable.encode Code.succ + 1) 0) ≠
      eval Code.zero (Nat.pair (Encodable.encode Code.succ + 1) 0) := by
  rw [hc.2, Denumerable.ofNat_encode]
  intro h
  have e1 : eval Code.succ 0 = Part.some 1 := rfl
  have e0 : eval Code.zero (Nat.pair (Encodable.encode Code.succ + 1) 0) = Part.some 0 := rfl
  rw [e1, e0] at h
  exact absurd (Part.some_inj.1 h) (by decide)

/-- `Statement:` CONTROL: a self-printing code satisfies `Occurs` on channel `0`.
    `Reading:` `Occurs` is a static property of a (code, input) pair (`Kleene.md` § VIII). -/
theorem selfprints_occurs (c : Code) (hS : SelfPrints c) (n : ℕ) :
    Occurs c (Nat.pair 0 n) := by
  rw [occurs_iff_halts, hS]; simp

/-- `Statement:` CONTROL: `Code.zero`, which is not universal, satisfies `Occurs` on every
    input. -/
theorem zero_occurs (n : ℕ) : Occurs Code.zero n := by
  rw [occurs_iff_halts]
  exact Part.dom_iff_mem.mpr ⟨0, Part.mem_some 0⟩

/-! ## § IX. Kleene's fixed points in the die's motion (`ZeroParadox/Die.lean`)

Indexed in `ZeroParadox/DieCannotBe.lean` § XV. -/

/-- `Statement:` on codes, UP the identity and OVER `a → b` when `eval b = F a`. -/
def evalStepMotion (F : Code → ℕ →. ℕ) : Motion Code :=
  Motion.ofTotal id (fun _ => rfl) (fun a b => eval b = F a)

-- Statement: `c` steps to itself in `evalStepMotion F` iff `c` is a Kleene fixed point of `F`; both
-- directions, by definition.
example (F : Code → ℕ →. ℕ) (c : Code) :
    (evalStepMotion F).step c c ↔ IsKleeneFixedPoint F c := Iff.rfl

/-- `Statement:` if `c` steps to itself in `evalStepMotion F`, `c` also steps to a code other than
    `c` (`padding`); one way. -/
theorem evalStepMotion_leavesAt_of_step (F : Code → ℕ →. ℕ) (c : Code)
    (h : (evalStepMotion F).step c c) : (evalStepMotion F).LeavesAt c := by
  have hp : Nat.Partrec (eval c) := exists_code.2 ⟨c, rfl⟩
  obtain ⟨d, hd, hne⟩ := Set.Nontrivial.exists_ne (Set.Infinite.nontrivial (padding hp)) c
  exact ⟨d, show eval d = F c from (hd : eval d = eval c).trans h, hne⟩

/-- `Statement:` no code steps to itself only in `evalStepMotion F`, for every `F`. -/
theorem evalStepMotion_not_selfOnlyAt (F : Code → ℕ →. ℕ) (c : Code) :
    ¬ (evalStepMotion F).SelfOnlyAt c := fun h =>
  Motion.not_selfOnlyAt_and_leavesAt _ c ⟨h, evalStepMotion_leavesAt_of_step F c h.1⟩

/-- `Statement:` `evalStepMotion F` restricted to the universal codes. -/
def universalStepMotion (F : Code → ℕ →. ℕ) : Motion {c : Code // Universal c} :=
  Motion.ofTotal id (fun _ => rfl) (fun a b => eval b.1 = F a.1)

/-- `Statement:` CONTROL: if a universal code steps to itself in `universalStepMotion F`, it also
    steps to a different universal code; one way. -/
theorem universalStepMotion_leavesAt_of_step (F : Code → ℕ →. ℕ) (a : {c : Code // Universal c})
    (h : (universalStepMotion F).step a a) : (universalStepMotion F).LeavesAt a := by
  have hp : Nat.Partrec (eval a.1) := exists_code.2 ⟨a.1, rfl⟩
  obtain ⟨d, hd, hne⟩ := Set.Nontrivial.exists_ne (Set.Infinite.nontrivial (padding hp)) a.1
  have hd' : eval d = eval a.1 := hd
  have hu : Universal d := fun e n => by rw [hd']; exact a.2 e n
  exact ⟨⟨d, hu⟩, show eval d = F a.1 from hd'.trans h, fun he => hne (congrArg Subtype.val he)⟩

/-- `Statement:` `evalStepMotion F` restricted to the self-printing codes. -/
def selfPrintsStepMotion (F : Code → ℕ →. ℕ) : Motion {c : Code // SelfPrints c} :=
  Motion.ofTotal id (fun _ => rfl) (fun a b => eval b.1 = F a.1)

/-- `Statement:` if a self-printing code steps to itself in `selfPrintsStepMotion F`, it steps to
    itself only (`selfprints_behaviour_injective`); one way. -/
theorem selfPrintsStepMotion_selfOnlyAt_of_step (F : Code → ℕ →. ℕ) (a : {c : Code // SelfPrints c})
    (h : (selfPrintsStepMotion F).step a a) : (selfPrintsStepMotion F).SelfOnlyAt a :=
  ⟨h, fun b hb => Subtype.ext (selfprints_behaviour_injective b.2 a.2
    ((hb : eval b.1 = F a.1).trans (h : eval a.1 = F a.1).symm))⟩

/-- `Statement:` some self-printing universal code steps to itself only in
    `selfPrintsStepMotion selfPrintOrDelegate`. -/
theorem exists_selfPrintsStepMotion_selfOnlyAt :
    ∃ a : {c : Code // SelfPrints c},
      (selfPrintsStepMotion selfPrintOrDelegate).SelfOnlyAt a ∧ Universal a.1 := by
  obtain ⟨c, hc⟩ := fixed_point₂ selfPrintOrDelegate_partrec
  have h := selfPrints_universal_of_fixedPoint c hc
  exact ⟨⟨c, h.1⟩, selfPrintsStepMotion_selfOnlyAt_of_step _ _ hc, h.2⟩

-- Statement: on codes with UP the identity and OVER `a → b` when `eval a` halts on input `⌜b⌝`, `b`'s
-- Gödel number, `c` steps to itself and to nothing else iff `eval c` halts on input `⌜c⌝` and on
-- no other input; both directions. Reading: OVER is the converse of Rogers' relation `E`
-- (`m E n` iff `m ∈ W_n`) read on codes, `a → b` iff `⌜b⌝ E ⌜a⌝`, and the right side is his unit
-- set `W_m = {m}` in Mathlib's numbering of codes (Rogers 1967, § 11.4, p. 185; prior art, cited).
example (c : Code) :
    (Motion.ofTotal id (fun _ => rfl)
      (fun a b : Code => (eval a (Encodable.encode b)).Dom)).SelfOnlyAt c ↔
      ∀ n, (eval c n).Dom ↔ n = Encodable.encode c := by
  constructor
  · rintro ⟨hc, hu⟩ n
    refine ⟨fun hn => ?_, fun hn => hn ▸ hc⟩
    have hb := hu (Denumerable.ofNat Code n) (by
      show (eval c (Encodable.encode (Denumerable.ofNat Code n))).Dom
      rwa [Denumerable.encode_ofNat])
    rw [← hb, Denumerable.encode_ofNat]
  · intro h
    exact ⟨(h _).2 rfl, fun b hb => Encodable.encode_injective ((h _).1 hb)⟩

-- Statement: in that motion infinitely many codes step to themselves only (`fixed_points_infinite`).
-- Reading: Rogers has such a code from the recursion theorem (Rogers 1967, § 11.2, p. 181). Here the
-- occupants are many, where `zfset_quine_role_unoccupied` and `cofix_subsingleton` give none and at
-- most one.
example : {c : Code | (Motion.ofTotal id (fun _ => rfl)
      (fun a b : Code => (eval a (Encodable.encode b)).Dom)).SelfOnlyAt c}.Infinite := by
  let F : Code → ℕ →. ℕ := fun c n => cond (n == Encodable.encode c) (Part.some 0) Part.none
  have hF : Partrec₂ F :=
    Partrec.cond (Primrec.beq.comp Primrec.snd (Primrec.encode.comp Primrec.fst)).to_comp
      (Partrec.const' _) Partrec.none
  refine (fixed_points_infinite hF).mono fun c (hc : eval c = F c) => ⟨?_, fun b hb => ?_⟩
  · show (eval c (Encodable.encode c)).Dom
    rw [hc]; simp [F]
  · have hb' : (eval c (Encodable.encode b)).Dom := hb
    rw [hc] at hb'
    by_contra hne
    have : (Encodable.encode b == Encodable.encode c) = false := by
      simpa using fun h => hne (Encodable.encode_injective h)
    change (cond (Encodable.encode b == Encodable.encode c) (Part.some 0) Part.none).Dom at hb'
    rw [this] at hb'
    exact hb'

/-- `Statement:` on inputs, UP `n ↦ n % ⌜c⌝` and OVER `n ↦ ⌜c⌝ + n`, where `⌜c⌝` is `c`'s Gödel
    number. `Reading:` OVER is the shift in `quine_period_is_goedel`; UP is a choice of this encoding,
    not forced by it. -/
def shiftMotion (c : Code) : Motion ℕ :=
  Motion.ofTotal (fun n => n % Encodable.encode c) (fun n => Nat.mod_mod n _)
    (fun a b => b = Encodable.encode c + a)

/-- `Statement:` UP is unchanged along a step of `shiftMotion c`. -/
theorem shiftMotion_upStepInvariant (c : Code) : (shiftMotion c).UpStepInvariant := by
  intro a b hab
  have hb : b = Encodable.encode c + a := hab
  subst hb
  show Part.some (a % _) = Part.some ((Encodable.encode c + a) % _)
  rw [Nat.add_mod_left]

/-- `Statement:` `c` is a computational quine iff `eval c n = eval c (n % ⌜c⌝)` for every `n`; both
    directions. -/
theorem isComputationalQuine_iff_eval_mod (c : Code) :
    IsComputationalQuine c ↔ ∀ n, eval c n = eval c (n % Encodable.encode c) := by
  set k := Encodable.encode c
  constructor
  · intro hq n
    have hp : ∀ x, eval c (k + x) = eval c x := fun x => ((quine_period_is_goedel c hq) x).symm
    have key : ∀ m r, eval c (r + k * m) = eval c r := by
      intro m
      induction m with
      | zero => intro r; simp
      | succ m ih =>
        intro r
        rw [show r + k * (m + 1) = k + (r + k * m) by ring, hp, ih]
    have := key (n / k) (n % k)
    rw [Nat.mod_add_div] at this
    exact this
  · intro h
    show eval c = selfApply c
    funext n
    show eval c n = eval c (k + n)
    rw [h n, h (k + n), Nat.add_mod_left]

/-- `Statement:` if `⌜c⌝ ≠ 0`, `shiftMotion c` loops (from the landing `0` to `⌜c⌝` and back). -/
theorem shiftMotion_loop (c : Code) (hk : Encodable.encode c ≠ 0) : (shiftMotion c).Loop :=
  ⟨0, Encodable.encode c, Part.mem_some_iff.2 (Nat.zero_mod _).symm, rfl, hk,
    Part.mem_some_iff.2 (Nat.mod_self _).symm⟩

/-- `Statement:` the corner of `shiftMotion c` fires iff `⌜c⌝ ≠ 0`; both directions. -/
theorem shiftMotion_corner_iff (c : Code) : (shiftMotion c).Corner ↔ Encodable.encode c ≠ 0 := by
  refine ⟨fun h hk => ?_, fun hk => Motion.loop_corner _ (shiftMotion_loop c hk)⟩
  obtain ⟨y, b, hs, hne⟩ := Motion.corner_step_moves _ h
  have hb : b = Encodable.encode c + y := hs
  exact hne (by rw [hb, hk, zero_add])

/-- `Statement:` in ℕ's order the legs of `shiftMotion c` oppose: UP `n ↦ n % ⌜c⌝` lowers and OVER
    `n ↦ ⌜c⌝ + n` raises. -/
theorem shiftMotion_oppose (c : Code) : (shiftMotion c).Oppose :=
  ⟨fun x _ h => (Part.mem_some_iff.1 h) ▸ Nat.mod_le x _,
   fun x _ h => (show _ = Encodable.encode c + x from h) ▸ Nat.le_add_left x _⟩

/-- `Statement:` `shiftMotion c` has an elbow iff `⌜c⌝ ≠ 0`; both directions. -/
theorem shiftMotion_elbow_iff (c : Code) : (shiftMotion c).Elbow ↔ Encodable.encode c ≠ 0 := by
  constructor
  · rintro ⟨x, y, -, hy, hyx, -⟩ hk
    have hy' : y = x % Encodable.encode c := Part.mem_some_iff.1 hy
    rw [hk, Nat.mod_zero] at hy'
    exact hyx hy'
  · intro hk
    exact ⟨Encodable.encode c, 0, Encodable.encode c, Part.mem_some_iff.2 (Nat.mod_self _).symm,
      Ne.symm hk, show _ = _ + 0 by omega⟩

-- Statement: the statement of `self_halting_undecidable`, by a second route: a decider gives a
-- computable `g`; Rogers' fixed point `c` of `g` makes "`c` halts on `⌜c⌝`" equivalent to its own
-- negation, which would make that proposition step to itself only in `Motion.ofFun Not`, where every
-- proposition steps elsewhere (`Motion.leavesAt_ofFun_not`).
example : ¬ ComputablePred (fun c : Code => (eval c (Encodable.encode c)).Dom) := by
  rintro ⟨inst, hD⟩
  obtain ⟨cn, hcn⟩ := exists_code.1 Nat.Partrec.none
  let g : Code → Code := fun c => cond (@decide _ (inst c)) cn Code.zero
  have hg : Computable g := Computable.cond hD (Computable.const cn) (Computable.const Code.zero)
  obtain ⟨c, hc⟩ := roger_fixed_point_exists g hg
  have hA : (eval c (Encodable.encode c)).Dom → g c = cn := fun hp => by
    show cond (@decide _ (inst c)) cn Code.zero = cn
    rw [@decide_eq_true _ (inst c) hp]; rfl
  have hB : ¬ (eval c (Encodable.encode c)).Dom → g c = Code.zero := fun hp => by
    show cond (@decide _ (inst c)) cn Code.zero = Code.zero
    rw [@decide_eq_false _ (inst c) hp]; rfl
  have hT : (eval c (Encodable.encode c)).Dom ↔ (eval (g c) (Encodable.encode c)).Dom := by
    rw [hc]
  have hflip : (eval c (Encodable.encode c)).Dom ↔ ¬ (eval c (Encodable.encode c)).Dom := by
    constructor
    · intro hp hp'
      have h2 := hT.1 hp
      rw [hA hp, hcn] at h2
      exact h2
    · intro hp
      apply hT.2
      rw [hB hp]
      exact (trivial : (Part.some 0).Dom)
  exact Motion.not_selfOnlyAt_and_leavesAt _ _
    ⟨(Motion.selfOnlyAt_ofFun_iff Not _).2 (propext hflip.symm), Motion.leavesAt_ofFun_not _⟩

-- Statement: the statement of `isComputationalQuine_undecidable`, by the same route through Kleene's
-- second recursion theorem (`kleene_fixed_point_exists`).
example : ¬ ComputablePred (fun c : Code => IsComputationalQuine c) := by
  rintro ⟨inst, hD⟩
  let F : Code → ℕ →. ℕ := fun c n => Part.some (cond (@decide _ (inst c)) n 0)
  have hF : Partrec₂ F :=
    (Computable.cond (hD.comp Computable.fst) Computable.snd (Computable.const 0)).partrec
  obtain ⟨c, hc⟩ := kleene_fixed_point_exists F hF
  have hz : Encodable.encode Code.zero = 0 := by decide
  have hflip : IsComputationalQuine c ↔ ¬ IsComputationalQuine c := by
    constructor
    · intro hq _
      have he : eval c = fun n => Part.some n := by
        rw [hc]; funext n; show Part.some (cond (@decide _ (inst c)) n 0) = _
        rw [@decide_eq_true _ (inst c) hq]; rfl
      have h0 := congrFun hq 0
      simp only [selfApply, he] at h0
      have hk : Encodable.encode c = 0 := by have := Part.some_inj.1 h0; omega
      have hcz : c = Code.zero := Encodable.encode_injective (hk.trans hz.symm)
      have h1 := congrFun he 1
      rw [hcz] at h1
      exact absurd (Part.some_inj.1 h1) (by decide)
    · intro hq
      have he : eval c = fun _ => Part.some 0 := by
        rw [hc]; funext n; show Part.some (cond (@decide _ (inst c)) n 0) = _
        rw [@decide_eq_false _ (inst c) hq]; rfl
      show eval c = selfApply c
      funext n
      simp only [selfApply, he]
  exact Motion.not_selfOnlyAt_and_leavesAt _ _
    ⟨(Motion.selfOnlyAt_ofFun_iff Not _).2 (propext hflip.symm), Motion.leavesAt_ofFun_not _⟩

/-! ### § IX-b. Codes and their classes up to `eval`: the quotient of a motion (`Die.lean` § XVIII)

Reading: codes are drawings and classes are sets, the shape of `MemGraph.drawing_vs_set`
(`ZeroParadox/Settheory/HypersetOrder.lean` § VII); a shared shape, proved separately here, with no
map between `Code` and `MemGraph`. Indexed in `ZeroParadox/DieCannotBe.lean` § XXII. -/

/-- `Statement:` for `eval`-respecting `F`, equal `eval` is step-compatible with
    `evalStepMotion (eval ∘ F)`. -/
theorem evalStep_stepCompat {F : Code → Code} (hF : EvalRespecting F) :
    (evalStepMotion fun a => eval (F a)).StepCompat evalSetoid := by
  intro a a' b haa' hb
  exact ⟨b, (hb : eval b = eval (F a)).trans (hF a a' haa'), rfl⟩

/-- `Statement:` the quotient of that motion steps `X` to `Y` iff `ofFun (liftEval F hF)` does; both
    directions. -/
theorem quot_evalStep_step_iff {F : Code → Code} (hF : EvalRespecting F) (X Y : EvalClass) :
    ((evalStepMotion fun a => eval (F a)).quot evalSetoid).step X Y ↔
      (Motion.ofFun (liftEval F hF)).step X Y := by
  induction X using Quotient.ind with
  | _ a =>
    rw [Motion.quot_step_mk_iff (evalStep_stepCompat hF)]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact Quotient.sound (hb : eval b = eval (F a))
    · intro h
      exact ⟨F a, rfl, h.symm⟩

/-- `Statement:` for computable, `eval`-respecting `F`, no code steps to itself only
    (`evalStepMotion_not_selfOnlyAt`), and some class steps to itself only in the quotient
    (`effective_floor_fixedPoint`). -/
theorem codes_vs_classes {F : Code → Code} (hc : Computable F) (hF : EvalRespecting F) :
    (∀ c, ¬ (evalStepMotion fun a => eval (F a)).SelfOnlyAt c) ∧
      ∃ X, ((evalStepMotion fun a => eval (F a)).quot evalSetoid).SelfOnlyAt X := by
  refine ⟨fun c => evalStepMotion_not_selfOnlyAt _ c, ?_⟩
  obtain ⟨c, hc'⟩ := effective_floor_fixedPoint hc
  refine ⟨Quotient.mk evalSetoid c, ?_⟩
  rw [Motion.quot_selfOnlyAt_mk_iff (evalStep_stepCompat hF)]
  exact ⟨⟨c, show eval c = eval (F c) from hc'.symm, rfl⟩,
    fun b hb => (hb : eval b = eval (F c)).trans hc'⟩

/-- `Statement:` for `eval`-respecting `F`, the class of `c` steps to itself only in the quotient of
    `evalStepMotion (eval ∘ F)` by equal `eval` iff `eval (F c) = eval c`; both directions. -/
theorem class_selfOnlyAt_iff {F : Code → Code} (hF : EvalRespecting F) (c : Code) :
    ((evalStepMotion fun a => eval (F a)).quot evalSetoid).SelfOnlyAt (Quotient.mk evalSetoid c) ↔
      eval (F c) = eval c := by
  rw [Motion.quot_selfOnlyAt_mk_iff (evalStep_stepCompat hF)]
  constructor
  · rintro ⟨⟨b, hb, hbc⟩, -⟩
    exact (hb : eval b = eval (F c)).symm.trans hbc
  · intro h
    exact ⟨⟨c, show eval c = eval (F c) from h.symm, rfl⟩,
      fun b hb => (hb : eval b = eval (F c)).trans h⟩

/-- `Statement:` for computable, `eval`-respecting `F`, no code steps to itself only in
    `evalStepMotion (eval ∘ F)`, and the class of some code `c` steps to itself only in its quotient by
    equal `eval`. -/
theorem role_pushes_not_pulls {F : Code → Code} (hc : Computable F) (hF : EvalRespecting F) :
    (∀ c, ¬ (evalStepMotion fun a => eval (F a)).SelfOnlyAt c) ∧
      ∃ c, ((evalStepMotion fun a => eval (F a)).quot evalSetoid).SelfOnlyAt
        (Quotient.mk evalSetoid c) := by
  refine ⟨fun c => evalStepMotion_not_selfOnlyAt _ c, ?_⟩
  obtain ⟨c, hc'⟩ := effective_floor_fixedPoint hc
  exact ⟨c, (class_selfOnlyAt_iff hF c).2 hc'⟩

/-- `Statement:` for a property `P` of classes up to equal `eval` that holds at some class and fails
    at some class, `c ↦ P (class of c)` is not a computable predicate on codes. -/
theorem pullback_not_computable (P : EvalClass → Prop)
    (h1 : ∃ c, P (Quotient.mk evalSetoid c)) (h0 : ∃ c, ¬ P (Quotient.mk evalSetoid c)) :
    ¬ ComputablePred (fun c => P (Quotient.mk evalSetoid c)) :=
  rice_face {c | P (Quotient.mk evalSetoid c)}
    (fun cf cg e => by
      simp only [Set.mem_setOf_eq]
      rw [show Quotient.mk evalSetoid cf = Quotient.mk evalSetoid cg from Quotient.sound e])
    (by obtain ⟨c, hc⟩ := h1; exact Set.nonempty_iff_ne_empty.1 ⟨c, hc⟩)
    (by obtain ⟨c, hc⟩ := h0; exact fun hu => hc (by rw [Set.eq_univ_iff_forall] at hu; exact hu c))

/-- `Statement:` whether the class of `c` steps to itself only in the quotient of
    `evalStepMotion (fun _ => eval Code.zero)` by equal `eval` is not a computable predicate on
    codes. -/
theorem quine_cell_pullback_undecidable :
    ¬ ComputablePred (fun c => ((evalStepMotion fun _ => eval Code.zero).quot evalSetoid).SelfOnlyAt
      (Quotient.mk evalSetoid c)) := by
  have hF : EvalRespecting (fun _ : Code => Code.zero) := fun _ _ _ => rfl
  apply pullback_not_computable
    (fun X => ((evalStepMotion fun _ => eval Code.zero).quot evalSetoid).SelfOnlyAt X)
  · exact ⟨Code.zero, (class_selfOnlyAt_iff hF Code.zero).2 rfl⟩
  · refine ⟨Code.succ, fun h => ?_⟩
    have h' := congrFun ((class_selfOnlyAt_iff hF Code.succ).1 h) 0
    have e1 : eval Code.succ 0 = Part.some 1 := rfl
    have e0 : eval Code.zero 0 = Part.some 0 := rfl
    rw [e0, e1] at h'
    exact absurd (Part.some_inj.1 h') (by decide)

-- Statement: CONTROL: the constant-true property of classes, read on codes, is a computable
-- predicate.
example : ComputablePred (fun c : Code => (fun _ : EvalClass => True) (Quotient.mk evalSetoid c)) :=
  ⟨fun _ => isTrue trivial, Computable.const true⟩

/-- `Statement:` `eval` is injective on self-printing codes, and some self-printing universal code
    steps to itself only in `selfPrintsStepMotion selfPrintOrDelegate`. -/
theorem name_side_quine :
    (∀ c d : {c : Code // SelfPrints c}, eval c.1 = eval d.1 → c = d) ∧
      ∃ a : {c : Code // SelfPrints c},
        (selfPrintsStepMotion selfPrintOrDelegate).SelfOnlyAt a ∧ Universal a.1 :=
  ⟨fun c d h => Subtype.ext (selfprints_behaviour_injective c.2 d.2 h),
    exists_selfPrintsStepMotion_selfOnlyAt⟩

/-! ### § IX-c. The `PinnedLimit` role (`ZeroParadox/Die.lean` § XXIV) in two computation charts -/

/-- `Statement:` `NInf.toComp (NInf.ofNat 0)` is `Computation.pure ()`; that is least in the preorder
    on `Computation Unit` lifted along `NInf.ninfEquivComp.symm`; the stages
    `NInf.toComp (NInf.ofNat n)` are a run of `Computation.think`; and `Computation.empty Unit`
    occupies `PinnedLimitUnique Computation.think` along them in that preorder. -/
theorem comp_think_pinnedLimitUnique :
    NInf.toComp (NInf.ofNat 0) = Computation.pure () ∧
    @IsBot (Computation Unit) (Preorder.lift NInf.ninfEquivComp.symm).toLE (Computation.pure ()) ∧
    (Motion.ofFun Computation.think).IsRun (fun n => NInf.toComp (NInf.ofNat n)) ∧
    @PinnedLimitUnique (Computation Unit) (Preorder.lift NInf.ninfEquivComp.symm) Computation.think
      (fun n => NInf.toComp (NInf.ofNat n)) (Computation.empty Unit) := by
  have h0 : NInf.toComp (NInf.ofNat 0) = Computation.pure () := by
    apply Subtype.ext; funext n; simp [NInf.toComp, NInf.ofNat, Computation.pure, Stream'.const]
  refine ⟨h0, fun c => ?_, fun n => ?_,
    pinnedLimitUnique_transport NInf.ninfEquivComp (g := NInf.succ) (h := Computation.think)
      NInf.toComp_succ NInf.pinnedLimitUnique_succ.2⟩
  · show NInf.ninfEquivComp.symm (Computation.pure ()) ≤ NInf.ninfEquivComp.symm c
    rw [← h0]
    show NInf.ninfEquivComp.symm (NInf.ninfEquivComp (NInf.ofNat 0)) ≤ _
    rw [Equiv.symm_apply_apply]
    exact bot_le
  · show NInf.toComp (NInf.ofNat (n + 1)) = Computation.think (NInf.toComp (NInf.ofNat n))
    rw [← NInf.succ_ofNat, NInf.toComp_succ]

/-- `Statement:` the functional on `ℕ → Part ℕ` sending `f` to `[0 ↦ 0, k + 1 ↦ f k]`. -/
def firstRecPhi (f : ℕ → Part ℕ) : ℕ → Part ℕ := fun n => match n with
  | 0 => Part.some 0
  | k + 1 => f k

/-- `Statement:` `firstRecPhi^[n] ⊥` is `0` below `n` and undefined from `n` on. -/
theorem firstRecPhi_iterate (n k : ℕ) :
    (firstRecPhi^[n] ⊥) k = if k < n then Part.some 0 else Part.none := by
  induction n generalizing k with
  | zero => simp only [Function.iterate_zero, id, Nat.not_lt_zero, if_false]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => simp [firstRecPhi]
    | succ k => simp only [firstRecPhi, ih, Nat.succ_lt_succ_iff]

/-- `Statement:` the nowhere-defined function ⊥ of `ℕ → Part ℕ` is `eval` of some code; it is not
    fixed by `firstRecPhi`; the constant-`0` function occupies `PinnedLimitUnique firstRecPhi` along
    the run `firstRecPhi^[n] ⊥`; and that function is `eval Code.zero`.
    `Reading:` the Mathlib home of this least-fixed-point computation is `Part.fix` with
    `Part.fix_eq_ωSup` (`Mathlib/Control/LawfulFix.lean`): for a monotone `f` on `(a : α) → Part (β a)`,
    `Part.fix f` is the `ωSup` of its approximation chain from ⊥. `fixedPoints.lfp_eq_sSup_iterate` does
    not apply: it needs a `CompleteLattice`, and `Part ℕ` has no greatest element. -/
theorem kleene_first_pinnedLimitUnique :
    (∃ c : Code, ∀ n, eval c n = (⊥ : ℕ → Part ℕ) n) ∧
    firstRecPhi ⊥ ≠ ⊥ ∧
    PinnedLimitUnique firstRecPhi (fun n => firstRecPhi^[n] ⊥) (fun _ => Part.some 0) ∧
    (∀ n, eval Code.zero n = Part.some 0) := by
  have hmono : Monotone firstRecPhi := fun f g h k => by
    cases k with
    | zero => exact le_rfl
    | succ k => exact h k
  refine ⟨?_, fun h => ?_, ⟨(pinnedLimit_iff_closure_omega firstRecPhi hmono _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩,
    ?_⟩
  · obtain ⟨c, hc⟩ := exists_code.1 Nat.Partrec.none
    exact ⟨c, fun n => by rw [hc]; rfl⟩
  · have := congrFun h 0
    exact Part.some_ne_none 0 this
  · rintro _ ⟨n, rfl⟩ k i hi
    simp only at hi; rw [firstRecPhi_iterate] at hi
    split_ifs at hi
    · exact hi
    · exact absurd hi (Part.notMem_none i)
  · intro b hb k
    have := hb ⟨k + 1, rfl⟩ k
    simp only at this
    rw [firstRecPhi_iterate, if_pos (Nat.lt_succ_self k)] at this
    exact this
  · funext k; cases k <;> rfl
  · intro n hn
    have := congrFun hn n
    rw [← Function.iterate_succ_apply' firstRecPhi n ⊥, firstRecPhi_iterate, firstRecPhi_iterate,
      if_pos (Nat.lt_succ_self n), if_neg (lt_irrefl n)] at this
    exact Part.some_ne_none 0 this
  · intro f hf
    funext k
    induction k with
    | zero => rw [← hf]; rfl
    | succ k ih => rw [← hf]; exact ih
  · intro n; rfl

/-- `Statement:` `firstRecPhi` has no upper adjoint: it moves ⊥ of `ℕ → Part ℕ`
(`kleene_first_pinnedLimitUnique`, second conjunct; `no_upper_adjoint_of_moves_bot`). -/
theorem firstRecPhi_no_upper_adjoint :
    ¬ ∃ g : (ℕ → Part ℕ) → (ℕ → Part ℕ), GaloisConnection firstRecPhi g :=
  no_upper_adjoint_of_moves_bot kleene_first_pinnedLimitUnique.2.1

/-- `Statement:` CONTROL: on `ℕ → Part ℕ`, no point occupies `PinnedLimit` of the shift
    `f ↦ (k ↦ f (k + 1))` along any sequence. -/
theorem kleene_shift_not_pinnedLimit (s : ℕ → ℕ → Part ℕ) (c : ℕ → Part ℕ) :
    ¬ PinnedLimit (fun f : ℕ → Part ℕ => fun k => f (k + 1)) s c :=
  not_pinnedLimit_of_fixed_floor isBot_bot (fun _ h => le_bot_iff.1 h) rfl s c

/-- `Statement:` `c` followed by the identity code, `Code.comp c Code.id`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: a named padding map on Mathlib's `Code`, used as a
-- self-map whose motion has no self-step while every class up to `eval` steps to itself only.
def padId (c : Code) : Code := Code.comp c Code.id

/-- `Statement:` `padId c` has the same `eval` as `c`. -/
theorem eval_padId (c : Code) : eval (padId c) = eval c := by
  funext n
  show eval Code.id n >>= eval c = eval c n
  rw [Code.eval_id]
  exact Part.bind_some n _

/-- `Statement:` `padId c ≠ c`. -/
theorem padId_ne (c : Code) : padId c ≠ c := by
  intro h
  have := congrArg sizeOf h
  simp [padId] at this
  omega

/-- `Statement:` `padId` sends codes with equal `eval` to codes with equal `eval`. -/
theorem padId_respects (a b : Code) (h : evalSetoid.r a b) : evalSetoid.r (padId a) (padId b) :=
  show eval (padId a) = eval (padId b) by rw [eval_padId, eval_padId]; exact h

/-- `Statement:` `padId` is computable. -/
theorem padId_computable : Computable padId :=
  (primrec₂_comp.comp Primrec.id (Primrec.const Code.id)).to_comp

/-- `Statement:` no code steps to itself in `ofFun padId`, and every class steps to itself only in
    its quotient by equal `eval`. -/
theorem padId_drawing_vs_set :
    (∀ c, ¬ (Motion.ofFun padId).step c c) ∧
      ∀ X, ((Motion.ofFun padId).quot evalSetoid).SelfOnlyAt X := by
  refine ⟨fun c h => padId_ne c (show c = padId c from h).symm, fun X => ?_⟩
  induction X using Quotient.ind with
  | _ a =>
    rw [Motion.quot_selfOnlyAt_mk_iff (Motion.stepCompat_ofFun padId_respects)]
    exact ⟨⟨padId a, rfl, eval_padId a⟩, fun b hb => (show b = padId a from hb) ▸ eval_padId a⟩

/-- `Statement:` the constant code returning the Gödel number of `c`. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: a CONTROL map on Mathlib's `Code`, computable and not
-- `eval`-respecting (`constEnc_not_respects`).
def constEnc (c : Code) : Code := Code.const (Encodable.encode c)

/-- `Statement:` `constEnc` is computable. -/
theorem constEnc_computable : Computable constEnc :=
  (primrec_const.comp Primrec.encode).to_comp

/-- `Statement:` distinct constants have distinct `eval`. -/
theorem eval_const_ne {j k : ℕ} (h : j ≠ k) : eval (Code.const j) ≠ eval (Code.const k) := by
  intro e
  have := congrFun e 0
  rw [eval_const, eval_const] at this
  exact h (Part.some_inj.1 this)

/-- `Statement:` CONTROL: `constEnc` is not `eval`-respecting (at `Code.zero` and `padId Code.zero`). -/
theorem constEnc_not_respects : ¬ EvalRespecting constEnc := fun h => by
  have hne : Encodable.encode Code.zero ≠ Encodable.encode (padId Code.zero) := fun e =>
    padId_ne Code.zero (Encodable.encode_injective e).symm
  exact eval_const_ne hne (h _ _ (eval_padId Code.zero).symm)

/-- `Statement:` CONTROL: in the quotient of `ofFun constEnc` by equal `eval`, some class steps to
    two distinct classes. -/
theorem constEnc_two_successors :
    ∃ X Y Z, ((Motion.ofFun constEnc).quot evalSetoid).step X Y ∧
      ((Motion.ofFun constEnc).quot evalSetoid).step X Z ∧ Y ≠ Z := by
  have haa : evalSetoid.r (padId Code.zero) Code.zero := eval_padId Code.zero
  have hne : Encodable.encode Code.zero ≠ Encodable.encode (padId Code.zero) := fun h =>
    padId_ne Code.zero (Encodable.encode_injective h).symm
  refine ⟨Quotient.mk _ Code.zero, Quotient.mk _ (constEnc Code.zero),
    Quotient.mk _ (constEnc (padId Code.zero)),
    ⟨Code.zero, _, rfl, rfl, rfl⟩, ⟨padId Code.zero, _, rfl, Quotient.sound haa, rfl⟩,
    fun h => eval_const_ne hne (Quotient.exact h)⟩

-- `Statement:` instance search's `Primcodable (Code × ℕ)` is `Primcodable.prod` over
-- `Primcodable.ofDenumerable Code`, whose `Denumerable` argument is `Nat.Partrec.Code.instDenumerable`
-- (by `rfl`): the route `ZeroParadox/Computability/Kleene.md` § VIII describes. The footprints of
-- both are printed below.
example : (inferInstance : Primcodable (Nat.Partrec.Code × ℕ)) =
    @Primcodable.prod Nat.Partrec.Code ℕ
      (@Primcodable.ofDenumerable Nat.Partrec.Code Nat.Partrec.Code.instDenumerable) _ := rfl

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox ZeroParadox ZPSemilattice ZeroParadox

#print axioms t_comp
#print axioms kleene_quine_is_bot
#print axioms da1_computational
#print axioms da1_paths_unified
#print axioms description_instantiation_gap_closed
#print axioms kleene_fixed_point_exists
#print axioms roger_fixed_point_exists
#print axioms selfApply_partrec
#print axioms computational_quine_exists
#print axioms da1_closed_concrete
#print axioms isComputationalQuine_undecidable
#print axioms infinite_quine_family
#print axioms self_halting_undecidable
#print axioms quine_period_is_goedel
#print axioms quine_goedel_injective
#print axioms IsComputationalQuine
#print axioms Nat.Partrec.Code.fixed_point₂
-- ZP-K § IV holds the dated measurement table and states no rule: five successive general
-- rules about this one `Classical.choice` were each measured false. What follows is the
-- measurement rather than a rule. Re-run it rather than citing anything.
#print axioms Nat.Partrec.Code
#print axioms Nat.Partrec.Code.eval
#print axioms Nat.Partrec.Code.instDenumerable
#print axioms Primcodable.prod
#print axioms IsKleeneFixedPoint
#print axioms encodeCode_self
#print axioms encode_self
#print axioms fixed_point₂_unbounded
#print axioms fixed_points_infinite
#print axioms padding
#print axioms SelfPrints
#print axioms Universal
#print axioms selfPrintOrDelegate
#print axioms selfPrintOrDelegate_partrec
#print axioms selfPrints_universal_of_fixedPoint
#print axioms selfref_universal_exists
#print axioms selfref_universal_infinite
#print axioms universal_not_selfprints
#print axioms selfprints_behaviour_injective
#print axioms selfPrints_universal_address
#print axioms selfprints_occurs
#print axioms zero_occurs
#print axioms evalStepMotion
#print axioms evalStepMotion_leavesAt_of_step
#print axioms evalStepMotion_not_selfOnlyAt
#print axioms universalStepMotion
#print axioms universalStepMotion_leavesAt_of_step
#print axioms selfPrintsStepMotion
#print axioms selfPrintsStepMotion_selfOnlyAt_of_step
#print axioms exists_selfPrintsStepMotion_selfOnlyAt
#print axioms shiftMotion
#print axioms shiftMotion_upStepInvariant
#print axioms isComputationalQuine_iff_eval_mod
#print axioms shiftMotion_loop
#print axioms shiftMotion_corner_iff
#print axioms shiftMotion_oppose
#print axioms shiftMotion_elbow_iff
#print axioms evalStep_stepCompat
#print axioms quot_evalStep_step_iff
#print axioms codes_vs_classes
#print axioms class_selfOnlyAt_iff
#print axioms role_pushes_not_pulls
#print axioms pullback_not_computable
#print axioms quine_cell_pullback_undecidable
#print axioms name_side_quine
#print axioms comp_think_pinnedLimitUnique
#print axioms firstRecPhi
#print axioms firstRecPhi_iterate
#print axioms kleene_first_pinnedLimitUnique
#print axioms firstRecPhi_no_upper_adjoint
#print axioms kleene_shift_not_pinnedLimit
#print axioms padId
#print axioms eval_padId
#print axioms padId_ne
#print axioms padId_respects
#print axioms padId_computable
#print axioms padId_drawing_vs_set
#print axioms constEnc
#print axioms constEnc_computable
#print axioms eval_const_ne
#print axioms constEnc_not_respects
#print axioms constEnc_two_successors

end PurityCheck
