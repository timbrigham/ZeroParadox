# ZP-E formal inserts, and what T-SNAP does and does not carry

Overview for `ZeroParadox/Order/Snap.lean`. The Lean file holds the declarations, the Engineer's Take and
the per-declaration commentary; the results are described at each declaration, not listed again here.

## The three formal inserts

Cross-framework synthesis of ZP-A through ZP-D. Provides three formal inserts:

- DA-1 (Instantiation as Execution), closed given DP-2. Given its precondition, that the
  configuration reaching P₀ is a running machine's current configuration (Sense B) and not an inert
  string, c₀ → c₁ is D7's (T-SNAP Step 3), and DP-2 with `da1_minimal_path` shows the two
  configurations distinct while returning the same output value. DA-1 consumes the precondition and
  does not supply it; occurrence is stated in the DA-1 row of `CLAIMS.md`, in the execution chart as DA-1's precondition and in the slot chart as theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER. Three paths argue for the
  precondition and none derives it (ZP-E, DA-1 insert § IV):
  - Path 1 (structural, ZP-J T-EXEC + ZP-K): nothing external to ⊥ can execute ⊥, so if ⊥ executes
    at all, the executor is ⊥ itself; the premise "nothing external can execute ⊥" is the framework's
    requirement, not a theorem. That rules out an external executor, not an inert ⊥. Its Lean
    counterpart is `da1_closed_concrete`, which proves IsQuineAtom (bot : MachinePhase) and nothing
    computational. The self-executing reading splits: its identity half is retired, no code being
    equated with ⊥ and the code chart having its own occupants of the die's Quine-atom role, step by
    step: under the behaviour step `evalStepMotion` never a single code
    (`evalStepMotion_not_selfOnlyAt`), under its quotient by equal `eval` a class of codes for
    computable `eval`-respecting maps (`codes_vs_classes`), and under the self-printing step a single
    code (`exists_selfPrintsStepMotion_selfOnlyAt`), `ZeroParadox/Computability/Kleene.lean` § IX and § IX-b
    (the four levels: `ZeroParadox/Computability/Occurrence.md`, "Consequence 1");
    whether ⊥ of `MachinePhase` actually executes is the execution chart's question; the DA-1 row of `CLAIMS.md` gives that chart's reading, DA-1's precondition, beside the slot chart's theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER.
  - Path 2 (informational), in two charts; the point chart's `Statement:` COINCIDENCE is named below. Depth chart, ZP-C L-INF: surprisal is unbounded in the
    ball-hierarchy depth n while each value is finite (`l_inf`, `ZeroParadox/Information/Surprisal.lean`).
    Point chart: at 0 of ℚ₂, the one point in every ball B(0, 2⁻ⁿ) of the chain centred at 0
    (`fB_bottom_is_limit`), the 2-adic additive valuation is ⊤ (`padic_addVal_bot`,
    `ZeroParadox/Valuation/ValuationAFA_Padic.lean`); `Statement:` COINCIDENCE, the floor carrying ⊤ at
    one point, is `infinitude_forces_infinite_complexity` at `q2InfinitudeFloor`. ⊥ of `MachinePhase`, c₀,
    corresponds to that point (the `l_inf` docstring). From this the framework argues that no finite
    interpreter holds ⊥ as a static description. The step from there to executing is a bridge principle of its own,
    which the framework does not adopt, which is neither AX-B1 nor a setting of the dial, and which is not a premise of the Snap.
  - Path 3 (computational, ZP-C D1 + AIT): incompressibility rules out a shorter external
    generator, not an inert string, so this path does not derive executing from incompressibility.
    Its Lean counterpart is the machinePhaseKleene instance's botCode_is_quine field, a KleeneStructure
    requirement that constant codes also meet, not a witness of execution and not a second
    independent proof. Kolmogorov complexity is in the build for infinite tapes
    (`ZeroParadox/Information/BrudnoBridge.lean`, restating kolmogorov-complexity-lean:
    `MLRandom_fair_iff_le_KPPlain`, `brudno_fair_of_MLRandom`), and for each fixed prefix-free decoder
    almost every fair tape is incompressible (`ae_incompressible`, conjunct 2 of
    `tape_totality_two_faces`). The finite-string bound K(x | n) ≥ |x| at P₀ and a definition of P₀ are not
    stated in the corpus (not located as of 2026-11-24, searched: `def`/`theorem`/`lemma`/`abbrev` names
    matching Kolmogorov, incompress, P₀, P0 and entropyRate, and the text `condK`, over
    `ZeroParadox/**/*.lean`). The pinned kolmogorov-complexity-lean defines `Kolmogorov.condK`, so the
    bound is expressible there.

  The Lean counterparts of Paths 1 and 3 are carried together by `da1_paths_unified` as a
  conjunction; that they name one structural fact is the framework's reading. ZP-K states what is
  and is not proved.
- DA-2 (Instantiation Succession): algebraic characterisation of the ⊥ role across instantiations
- DA-3 (Perspective-Relative Cardinality): DA-3-D1 as a definition; DA-3-C1 is a
  candidate claim and is not formalised here

## T-SNAP, and the retirement of AX-1

AX-1 (Binary Snap Causality) is retired. Its content was split in two: the SHAPE of the snap is proved,
as Theorem T-SNAP, and whether the snap OCCURS is stated in the DA-1 row of `CLAIMS.md`, in the execution chart as DA-1's precondition and in the slot chart as theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER.
`tsnap_holds_but_nothing_moves` shows T-SNAP does not carry it. Here the Binary Snap is ⊥ → ε₀ with ε₀
the running phase c₁ of MachinePhase, the first state above ⊥ in the discrete-state chart. The cross-framework link is
established by giving `MachinePhase` (`ZeroParadox/Information/Surprisal.lean`) a `ZPSemilattice`
instance, which makes the join conjunct of T-SNAP a direct consequence of the semilattice bottom law
`bot_join` (`ZeroParadox/Order/Lattice.lean`). `t_snap_given` states two of T-SNAP's premises as
hypotheses: CC-1 (the start at ⊥) and occurrence at the first step.
