import ZeroParadox.Order.Snap
import ZeroParadox.Ordinal.SnapNucleus
import ZeroParadox.Ordinal.SnapNucleusConstructive
import ZeroParadox.Category.DoubleNegationNucleus
import ZeroParadox.Category.ExcludedMiddleBridge
import ZeroParadox.Valuation.PoleChartSelection
import ZeroParadox.Ordinal.SyntacticCollapse
import ZeroParadox.Ordinal.DyadicCollapse
import ZeroParadox.Computability.RootCutTrichotomy
import ZeroParadox.Computability.ChoicePurityInvariant
import ZeroParadox.Settheory.Wall
import ZeroParadox.Ordinal.OrdinalChoiceEssential
import ZeroParadox.Category.LawvereTaboo
import ZeroParadox.Computability.SelfCopyReference
import ZeroParadox.Order.PataraiaChoiceFree
import ZeroParadox.Order.PataraiaFromBourbakiWitt
import ZeroParadox.Reals.OrderedField
import ZeroParadox.Valuation.PoleRegistration
import ZeroParadox.Die
import ZeroParadox.Information.CrossingTrials
import ZeroParadox.Category.ChoiceCantorTopology
import ZeroParadox.Information.TapeHalting
import ZeroParadox.Valuation.TowerTape
import ZeroParadox.Information.PoleWithinEnsemble
import ZeroParadox.Settheory.ForkSchema
import ZeroParadox.Category.WellFoundedCoalgebra
import ZeroParadox.Settheory.HypersetOrder
import ZeroParadox.Computability.Occurrence
import ZeroParadox.Information.StartBit
import ZeroParadox.Valuation.TowerTapeSnap
import ZeroParadox.Valuation.CellsJoint
import ZeroParadox.Order.OrbitDichotomy
import ZeroParadox.Settheory.ForkDuality
import ZeroParadox.Category.ChoiceCalibration
import ZeroParadox.Computability.ArrivalRungs
import ZeroParadox.Category.ChoiceSymmetry
import ZeroParadox.Category.ChoicePerCarrier
import ZeroParadox.Category.ChoicePrices
import ZeroParadox.Category.ShapeSwap
import ZeroParadox.Computability.SelfCopyPrice

/-!
# Machine-checked characterization index of the framework's relationship to `Classical.choice`

An index of the framework's relationship to `Classical.choice`, an ambient Lean axiom and not a
framework object. Indexed names are `#check`ed or printed with `#print axioms`, so the `import`s
recompile each home file; it creates no declarations. The `#check`s cannot overclaim; the comments can, so read every line that
is not a `#check` as unverified prose. Long form: `ZeroParadox/Category/ChoiceCannotBe.md`.

## Engineer's Take

We have built what bottom is not, and what the snap is not. The same kind of file for what choice is not
was in order, as a way to organize and reference that object.

---
-/

section ChoiceCannotBeIndex

/-! ## § I. What choice is NOT — choice-free proofs, beside the classical proofs they replace

Each `ZeroParadox` entry below has its footprint in its home file's `PurityCheck` section; the two Mathlib
entries at the end were measured with `#print axioms` directly. "NO axioms" means the fully axiom-free
footprint; `[propext]` means propositional extensionality only. -/

-- The framework's central theorem. T-SNAP's shape in its `MachinePhase` chart (`c₀ ≠ c₁`,
-- `join c₀ c₁ = c₁`) depends on NO axioms at all — not choice, not
-- `propext`, not `Quot.sound`. Whatever else the corpus carries, T-SNAP itself carries nothing.
#check @ZeroParadox.t_snap_derived

-- The excluded-middle modality ITSELF is choice-free: `a ↦ aᶜᶜ` as a genuine `Nucleus`, `[propext]`.
-- How Mathlib's own proof reaches `Classical.choice`, and where Diaconescu's argument sits on that route:
-- `ZeroParadox/Category/DoubleNegationNucleus.md`, "The constructive footprint".
#check @ZeroParadox.dnegNucleus

-- The lemma that made it possible, and the worked ACCIDENTAL case: Mathlib's `compl_compl_inf_distrib`
-- proves the same statement and reports `Classical.choice`; this re-proof measures `[propext]`. Where the
-- choice enters Mathlib's proof is in this lemma's docstring, with the footprints printed in its home file.
#check @ZeroParadox.dneg_inf_distrib

-- Selecting a chart at a two-ended pole: NO axioms. This is the direct refutation of the naive reading
-- that "viewing the pole as definitely the floor is an act of choice." Given `x₀ : X`, on `OnePoint X`
-- a selector exists that is constant on the pole orbit of `x₀`; empty `X` is not covered.
#check @ZeroParadox.chart_selection_is_freeG

-- The metric-collapse content on the syntactic side: `[propext]`. Contrast the measured
-- `[propext, Classical.choice, Quot.sound]` on `tower_converges_to_zero`, which is STATEMENT-CARRIED
-- (statement control, measured 2026-10-08). **These are DIFFERENT
-- statements on DIFFERENT carriers, not one statement rephrased** — the bridge `synVal` = 2-adic
-- valuation is proved on the tower only (`synVal_tower_eq_valuation`,
-- `ZeroParadox/Ordinal/CnfBridge.lean`), and its statement carries choice. So this is
-- EVIDENCE that the choice in the ℤ_[2] statement is Mathlib-imposed, not a demonstration that the metric
-- collapse is choice-free. See `ZeroParadox/Ordinal/SyntacticCollapse.md`'s "What this does NOT establish".
#check @ZeroParadox.synCollapse_epsN
#check @ZeroParadox.synVal_mono
-- Statement: a restatement on `ℕ` of STATEMENT-CARRIED `tower_converges_to_zero`: for every `k`,
-- `2 ^ k` eventually divides `cnfToNat (tower n)`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.dyadicCollapse
-- Statement: the bridge back, `tower_converges_to_zero`'s statement proved from `dyadicCollapse`
-- through `natToZ2 (cnfToNat x.1) = cnfToZp2 x`; measured `[propext, Classical.choice, Quot.sound]`
-- (`ZeroParadox/Ordinal/DyadicCollapse.lean`).
#check @ZeroParadox.tendsto_of_dyadicCollapse
-- Statement: a restatement on `ℕ` of STATEMENT-CARRIED `cnfToZp2_valuation_unbounded`, over `ONote`;
-- measured `[propext, Quot.sound]`.
#check @ZeroParadox.cnfToNat_valuation_unbounded
-- Statement: a restatement on `ℕ` of STATEMENT-CARRIED `synVal_tower_eq_valuation`; measured
-- `[propext, Quot.sound]`.
#check @ZeroParadox.synVal_tower_eq_v2nat
-- Statement: the bridge back, `cnfToZp2_valuation_unbounded`'s statement; measured
-- `[propext, Classical.choice, Quot.sound]` (`ZeroParadox/Ordinal/DyadicCollapse.lean` § IV).
#check @ZeroParadox.cnfToZp2_valuation_unbounded_of_nat
-- Statement: the bridge back, `synVal_tower_eq_valuation`'s statement; measured
-- `[propext, Classical.choice, Quot.sound]` (`ZeroParadox/Ordinal/DyadicCollapse.lean` § IV).
#check @ZeroParadox.synVal_tower_eq_valuation_of_nat

-- The ν-side inhabitation witnesses at the root cut: NO axioms. These matter because they REFUTE the
-- general form of "choice enters precisely where the diagonal fixed point is asserted inhabited."
-- Inhabiting a non-well-founded (greatest) fixed point can be entirely choice-free. FENCE: the
-- refutation is functor-specific, not universal — the QPF `Cofix` route in
-- `ZeroParadox/Computability/ChoicePurityInvariant.lean`
-- (`cofix_nonempty'`) DOES carry `Classical.choice`. Located exactly, measured 2026-08-03: the M-type
-- FORMER and its constructors are axiom-free (`PFunctor.M`, `M.mk`, `M.corec`), its DESTRUCTOR is
-- not
-- (`M.children`, `M.dest` carry `[propext, Classical.choice, Quot.sound]`), and `QPF.Cofix` inherits
-- from the destructor through `Mcongr`/`IsPrecongr`. The two `#check`s below are axiom-free because
-- they only BUILD and never destruct. So: the general claim
-- is false; the per-functor question stays open case by case.
#check @ZeroParadox.strict_cofix_nonempty
#check @ZeroParadox.mixed_cofix_nonempty

-- The μ side of the same fork, emptiness witnessed by the bare inductive `WType` eliminator: NO axioms,
-- strictly tighter than `fix_isEmpty`'s (`[propext, Quot.sound]`).
#check @ZeroParadox.fix_isEmpty_constructive

-- Statement: Lambek's lemma with initiality as explicit data (`IsInitialAlgebra`), `strInv ≫ I.str = 𝟙`;
-- measured `[propext, Quot.sound]`, where Mathlib's `Algebra.Initial.str_isIso` reports `Classical.choice`.
#check @ZeroParadox.IsInitialAlgebra.strInv_str
-- Statement: and `I.str ≫ strInv = 𝟙`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.IsInitialAlgebra.str_strInv
-- Statement: the dual for an explicit terminal coalgebra (`IsTerminalCoalgebra`), `T.str ≫ strInv = 𝟙`;
-- measured `[propext, Quot.sound]`, where `Coalgebra.Terminal.str_isIso` reports `Classical.choice`.
#check @ZeroParadox.IsTerminalCoalgebra.str_strInv
-- Statement: and `strInv ≫ T.str = 𝟙`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.IsTerminalCoalgebra.strInv_str
-- Statement: for every explicit initial algebra and terminal coalgebra of `idPFFunctor`, the
-- comparison is not an isomorphism; measured `[propext, Quot.sound]`. The same μ-empty / ν-inhabited
-- fork as `cofix_nonempty'` (§ III), over carriers compared with `PEmpty` and `PUnit` instead of
-- `QPF.Fix` / `QPF.Cofix`.
#check @ZeroParadox.idPF_fork_not_collapsesCF
-- Statement: for a polynomial functor, a coalgebra is recursive iff well-founded (the General
--   Recursion Theorem's plain form and its converse); measured `[propext, Quot.sound]`, while the
--   same file's `wfPart_eq_acc` carries `Classical.choice` (`ZeroParadox/Category/WellFoundedCoalgebra.lean`).
#check @ZeroParadox.isRecursiveCoalg_iff
-- Statement: a well-founded polynomial-functor coalgebra is parametrically recursive (AMM Thm 7.2);
--   measured `[propext, Quot.sound]`.
#check @ZeroParadox.isParamRecursiveCoalg_of_isWellFoundedCoalg

-- Statement: `boundaryDouble` is one-to-one, not onto, and has exactly one fixed point; measured
-- `[propext, Quot.sound]`. That the point is `botEnd` is `boundaryDouble_botEnd` with
-- `boundaryDouble_unique_fp` (`ZeroParadox/Valuation/PoleCompletion.lean`), not this type.
#check @ZeroParadox.boundaryDouble_selfCopyRef
-- Statement: along a GIVEN `α ≃ ℕ`, a `SelfCopyRef` map exists on `α`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.selfCopyRef_of_equiv_nat
-- Statement: an ACCIDENTAL case — over `[Finite]` no `SelfCopyRef` map exists, re-proved by list
-- pigeonhole at `[propext, Quot.sound]`, a statement whose constants measure no axioms;
-- `no_selfCopyRef_of_finite` takes Mathlib's `Finite.injective_iff_surjective` route and reports
-- `Classical.choice`. The `example` after the re-proof in its home file derives that statement.
#check @ZeroParadox.no_selfCopyRef_of_finite_constructive
-- Statement: the `[Fintype] [DecidableEq]` form, by the same pigeonhole, measured `[propext,
-- Classical.choice, Quot.sound]`: STATEMENT-CARRIED through the `[Fintype α]` binder, since `Fintype`
-- itself reports that triple under the pinned Mathlib (printed in the home file's PurityCheck).
-- Reading: both instance readings, neither denied: under `[Fintype]` the statement carries the choice
-- and no proof drops it; under `[Finite]` the same pigeonhole runs without it (§ III, STATEMENT-CARRIED
-- IS INSTANCE-RELATIVE).
#check @ZeroParadox.no_selfCopyRef_of_fintype

-- Statement: an ACCIDENTAL case — Pataraia's theorem (monotone `f` on `[CompletePartialOrder α]` has a
-- fixed point below every fixed point), proved via Bourbaki–Witt, measured `[propext, Classical.choice,
-- Quot.sound]`.
#check @ZeroParadox.dcpo_exists_least_fixedPoint
-- Statement: a fixed point below every PRE-fixed point, measured NO axioms; the `example` after it in
-- its home file derives the statement above from it in one line.
#check @ZeroParadox.pataraia_least_prefixedPoint
-- Statement: Pataraia induction — for monotone `f` on `[CompletePartialOrder α]`, a set containing `⊥`,
-- closed under `f` and under sups of nonempty directed subsets, contains every fixed point lying below
-- every fixed point; proved via Bourbaki–Witt, measured `[propext, Classical.choice, Quot.sound]`.
#check @ZeroParadox.pataraia_induction
-- Statement: the same signature as `pataraia_induction`, measured NO axioms.
#check @ZeroParadox.pataraia_induction_constructive
-- Statement: Mathlib, on a nonempty chain-complete partial order every inflationary `f`
-- (`x ≤ f x`) has a fixed point; measured `[propext, Classical.choice, Quot.sound]`.
-- Reading: both classical proofs above call it.
#check @ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary
-- Statement: for any `x y` of any `Sort`, `x = y ∨ x ≠ y`; measured
-- `[propext, Classical.choice, Quot.sound]`.
-- Reading: the case split in both classical proofs' chain-to-directed step.
#check @eq_or_ne
-- Reading: scoped to the ORDER-THEORETIC principle; `⊥` here is the dcpo's least element, and whether a
-- ZP carrier is a dcpo with a monotone self-map is not claimed.

/-! ## § II. What choice is NOT to be confused with — the excluded-middle boundary

The modality of §I generates classical LOGIC — excluded middle — which is strictly weaker than **full**
choice (Cohen 1963). The RESTRICTED fragment is a different matter: see
`ZeroParadox/Category/ChoiceCannotBe.md`. This section indexes
the boundary and its scope fence. -/

-- What the modality's closed points actually are: the regular elements `aᶜᶜ = a` — the Boolean core.
-- That is the whole of "generates classical logic", and it is NOT choice.
#check @ZeroParadox.dnegNucleus_isClosed_iff

-- Excluded middle ⟺ every `Prop` is a closed point of the nucleus. Scoped to `Prop`; see the fence below.
#check @ZeroParadox.em_iff_dnegNucleus_trivial

-- DIACONESCU, hypothesis form: a choice fragment implies excluded middle. PRIOR ART, not a framework
-- result: Diaconescu (1975), "Axiom of choice and complementation"; the analogue in intuitionistic set
-- theory is Goodman–Myhill (1978), "Choice implies excluded middle". The framework contributes only the
-- hypothesis-form packaging in Lean: Lean core (`Init/Classical.lean`) proves `Classical.em` from the
-- axiom `Classical.choice` by the same argument, a theorem about that axiom rather than one taking a
-- choice principle as a hypothesis; the Rocq hypothesis forms are cited in § IV (`Diaconescu.v`).
-- DIRECTION, stated precisely. Diaconescu's theorem is an EQUIVALENCE between two topos properties
-- (p. 176), with choice implying complements as its corollary (p. 178). It already concerns a two-point
-- shape: his construction (pp. 176-177) is a coequalizer of two disjoint monomorphisms, and such a
-- coequalizer has fibres of at most two points. Goodman–Myhill state the restriction explicitly,
-- choice "for sets B, C of at most two elements" (p. 461). With unique choice into `Bool`,
-- `ChoiceFragment` and `ExcludedMiddle` are
-- inter-derivable (see `ZeroParadox/Category/ExcludedMiddleBridge.lean`, the `example` after `em_of_choiceFragment`). "The converse fails"
-- belongs to FULL AC and is Cohen 1963, not Diaconescu.
-- Reading: in `ZeroParadox/Category/ExcludedMiddleBridge.lean` the natural construction of the fragment
-- from `ExcludedMiddle` fails to elaborate without `classical`, and a candidate explanation is Lean's
-- `Prop`/`Type` stratification. A failed construction is not a non-derivability result, so this is a
-- candidate, not a finding.
#check @ZeroParadox.em_of_choiceFragment

-- THE SCOPE FENCE. Excluded middle does NOT make an arbitrary Heyting algebra Boolean: the middle
-- element of the three-element chain has `1ᶜᶜ = 2 ≠ 1`, exhibited inside a classical metatheory where
-- excluded middle is fully available. Scope every "collapses the nucleus" claim to `Prop`.
#check @ZeroParadox.fin3_middle_not_closed_point

-- The Lawvere boundary underneath all of it: logical negation has no fixed point, `¬(p ↔ ¬p)`.
#check @ZeroParadox.negation_no_fixedpoint

-- Statement: the limited principle of omniscience at ⊥ of `ℕ → Bool` (the all-false tape, pointwise
-- order): every tape is ⊥ or has a witnessed `true` is equivalent to the weak limited principle of
-- omniscience (every tape is ⊥ or is not ⊥) together with Markov's principle (a tape that is not ⊥
-- has a witnessed `true`).
-- Reading: the standard ladder, not a finding. This bit-tape form (α ∈ 2^ℕ) is Escardó, "Infinite
-- sets that satisfy the principle of omniscience in any variety of constructive mathematics",
-- J. Symbolic Logic 78(3) (2013) 764–784, doi 10.2178/jsl.7803040, § 3, which also restates all three
-- as questions about the point ∞ = 1^ω of ℕ∞; with `true` and `false` exchanged, that point is this ⊥.
-- The form over ℕ^ℕ is Ishihara, "Reverse mathematics in Bishop's constructive mathematics"
-- (Philosophia Scientiae CS 6, 2006), § 6, Prop 10.1, p. 53. The named principles and the arrows among
-- them are `ZeroParadox/Category/LawvereTaboo.lean` § V.
example :
    (∀ f : ℕ → Bool, f = ⊥ ∨ ∃ n, f n = true) ↔
      (∀ f : ℕ → Bool, f = ⊥ ∨ f ≠ ⊥) ∧ (∀ f : ℕ → Bool, f ≠ ⊥ → ∃ n, f n = true) := by
  refine ⟨fun h => ⟨fun f => (h f).imp id fun ⟨n, hn⟩ heq => ?_, fun f hf => (h f).resolve_left hf⟩,
    fun ⟨hw, hm⟩ f => (hw f).imp id (hm f)⟩
  rw [heq] at hn; cases hn

-- Statement: the same decision at the same ⊥ (LPO's shape), as continuity rather than logic: no continuous Boolean
-- test on `ℕ → Bool` (product topology) is `true` exactly on the tapes with a `true`, and any such
-- test fails to be continuous at ⊥ of `ℕ → Bool`. Home: `ZeroParadox/Information/CrossingTrials.lean`
-- § IX, with the converse direction (a test fixed by one finite prefix is continuous).
-- Reading: (cited, not claimed) Weihrauch, *Computable Analysis* (Springer 2000), Thm 2.2.3, p. 30:
-- computable implies continuous, so no machine computes that total test either.
#check @ZeroParadox.no_continuous_test_fires_once
#check @ZeroParadox.not_continuousAt_bot_of_decides_fires_once -- Statement: discontinuous at ⊥
-- Statement: the same test as symmetry: under the flips of coordinates no list supports it
-- (`ZeroParadox/Category/ChoiceSymmetry.lean` § III).
#check @ZeroParadox.not_supports_fires_once
#check @ZeroParadox.continuous_iff_exists_list_supports -- Statement: continuous iff a list supports it

/-! ## § III. What IS established about choice here

Not "what choice is" — that is Lean's, not the framework's. What this corpus has actually measured or
proved about where choice does work. -/

-- A CHOICE-CARRYING CASE, indexed on purpose. § I on its own risks reading as "the framework is
-- choice-free". It is not, and this entry is the counterweight.
-- Statement: `Nonempty (Cofix idPF_Coalgebra.Obj)` — the ν side is inhabited. Footprint measured
-- `[propext, Classical.choice, Quot.sound]`.
-- Measurement (2026-08-03, about the AMBIENT TYPES rather than about this declaration — hence no
-- Statement:/Reading: label, which belong to claims about the checked decl): `QPF.Cofix` carries
-- `Classical.choice` IN THE TYPE, so no proof of any `Cofix`-mentioning statement is choice-free;
-- while `PFunctor.M`'s former and constructors are axiom-free (its DESTRUCTOR is not) and
-- `strict_cofix_nonempty` proves the same ν-inhabitation over
-- it with NO axioms.
-- Reading: the framework therefore attributes this footprint to Mathlib's QPF *quotient layer*
-- rather than to the mathematics — escaping it means changing the carrier, not cleaning the proof.
-- (Setting: ACS's construction needs only function extensionality, which Lean has; only its
-- uniqueness half uses univalence. See `ZeroParadox/Computability/ChoicePurityInvariant.md`.)
-- Contrast `strict_cofix_nonempty` (§ I, NO axioms): same phenomenon, different construction,
-- opposite footprint. That contrast is the STATEMENT-CARRIED class in one pair: the statement carries
-- the choice, and a restatement on a choice-free carrier holds without it
-- (`ZeroParadox/Category/ChoiceCannotBe.md`).
#check @ZeroParadox.cofix_nonempty'

-- THE TWO MODALITIES, side by side — the comparison a reader arrives wanting. `snapNucleus`
-- (⊥ of `Ordinal` ↦ ε₀) inherits `Classical.choice` from Mathlib's `Ordinal` fixed-point machinery;
-- `dnegNucleus` (§ I) is `[propext]`. Both are difference-generators seeded at their carrier's ⊥ —
-- negation satisfies `a ⇨ ⊥ = aᶜ` (the class law `himp_bot`), and `HeytingAlgebra` extends `OrderBot`,
-- so ⊥ of the Heyting algebra is part of the structure negation lives in. Same role, different
-- carriers, opposite footprints, and
-- opposite behaviour AT the seed: `dnegNucleus` fixes ⊥ of the Heyting algebra (⊥ is always regular),
-- `snapNucleus` provably moves ⊥ of `Ordinal` (`snapNucleus_bot_ne_bot`). On the footprint difference:
-- `snapNucleus` is STATEMENT-CARRIED (`ZeroParadox/Category/ChoiceCannotBe.md`): `Nonempty (Nucleus
-- Ordinal.{0})` and `snapNucleus ⊥ ≠ ⊥`, with no proof attached, already carry the choice (their statement
-- controls, `#check`ed below and printed in `ZeroParadox/Ordinal/SnapNucleus.lean`'s purity block), so no
-- proof of these statements can drop it. What ZP-N re-proved is the ordinal
-- *ascent* (`exp_lt_term`, `omegaPow_no_fixedpoint`, `tower_strictMono` on `ONote`), which is suggestive
-- for the nucleus and is not the nucleus. Choice is NOT in the `Ordinal` type: `Ordinal` measures
-- `[propext, Quot.sound]`. The choice
-- enters through the order instance and the operations (`Ordinal.instLinearOrder`, `nfp`, `omega0`,
-- `epsilon`, each `[propext, Classical.choice, Quot.sound]`). The remaining question is a restatement on
-- a carrier whose statements are choice-free, with two readings: a defined one, in Lean on `E0Note`, and
-- a derived one, on a well-founded carrier, not located as of 2026-10-13; both, with the search record,
-- are in `ZeroParadox/Ordinal/SnapNucleus.md` § "Axiom footprint".
#check @ZeroParadox.snapNucleus
#check @ZeroParadox.snapNucleus_bot_ne_bot
-- Statement: the two statements above as bare propositions, the statement controls.
#check @ZeroParadox.snapNucleusNonemptyStatement
-- Statement: `snapNucleus ⊥ ≠ ⊥` at universe 0, bare.
#check @ZeroParadox.snapNucleusBotStatement

-- THE SAME LOCATION FOR `Code`, measured 2026-09-19:
-- `Nat.Partrec.Code` is axiom-free and so is `Nat.Partrec.Code.eval`, so the choice is not "in
-- the `Code` type" either. It enters through Mathlib's `Denumerable Code` instance, reached by
-- `Encodable.encode` — so the two SPELLINGS of one code's Gödel number differ:
-- `ZeroParadox.encodeCode_self` measures NO axioms while `ZeroParadox.encode_self` carries the
-- triple, although `encode = encodeCode` holds by `rfl`. Both are `rfl` and do no work.
-- Home: `ZeroParadox/Computability/Kleene.lean` § VII declares the pair; its `PurityCheck`
-- section emits the two `#print axioms` lines, printed next as well.
#print axioms ZeroParadox.encodeCode_self
#print axioms ZeroParadox.encode_self
-- ⛔ NO RULE about which declarations carry this footprint is stated here or in ZP-K § IV (a claim
-- about those two sites, not a swept absence claim about the corpus). ZP-K § IV holds a dated
-- measurement table instead, which is `ZeroParadox/Category/ChoiceCannotBe.md`'s § "No count is
-- recorded here" discipline applied to provenance rather than to counts.

-- AND THE NATURAL COUNTERPART ROUTE IS BLOCKED — the attempt was made, and it failed provably.
-- `no_snap_closure`: no idempotent endomap of the notation carrier has the ε-numbers as its closed
-- points. Idempotence alone suffices; `no_snap_nucleus` is the `Nucleus`-typed corollary, and its
-- quantifier ranges over an inhabited type: `idNucleus` is a nucleus on that carrier.
-- **READ THE OBSTRUCTION CORRECTLY — it is NOT about choice.** The three declarations named above,
-- `no_snap_closure`, `no_snap_nucleus` and `idNucleus`, measure `[propext]`.
-- What blocks the counterpart is EXPRESSIVE REACH: the carrier cannot name what the closure produces,
-- because ε₀ is the supremum of Cantor normal form rather than a member. So this does NOT make
-- `snapNucleus`'s footprint accidental, does NOT make it essential, and does NOT show the snap nucleus
-- is constructively impossible in general — the obstruction concerns `ONote` only, and a carrier that
-- reaches ε₀ is not affected by it (`ZeroParadox/Ordinal/SnapNucleus.md` § "Axiom footprint").
-- It is the current state of the restatement question: blocked on `ONote` by naming, not by choice;
-- `snapNucleus` as stated stays STATEMENT-CARRIED.
#check @ZeroParadox.no_snap_closure
#check @ZeroParadox.no_snap_nucleus
#check @ZeroParadox.idNucleus

-- Statement: every infinite `α : Type` carries a `SelfCopyRef` map; measured with `Classical.choice`,
-- ESSENTIAL (`SelfCopyPrice.em_of_scrAll`).
-- Cited, not claimed: in set theory without choice the analogue is unprovable (Banakh,
-- arXiv:2006.01613v4, Rem. 43.14); dependent choice gives a one-to-one, not-onto self-map
-- (Prop. 43.12), and the unique fixed point is not in that result.
#check @ZeroParadox.exists_selfCopyRef_of_infinite
-- Statement: the same map for an infinite type in every universe.
#check @ZeroParadox.exists_selfCopyRef_of_infinite_univ

-- The choice fragment is NON-VACUOUS: `Classical.choice` supplies it. Without this, `em_of_choiceFragment`
-- could be dismissed as an implication with an unsatisfiable hypothesis. Classical by construction —
-- it is the SOURCE end of the arrow.
#check @ZeroParadox.choiceFragment_of_classical

-- Choice suffices for uniform chart selection, one selector for every inhabited predicate on `Bool` — again the
-- source end, again non-vacuity rather than necessity.
#check @ZeroParadox.uniformChartSelection_of_classical

-- And the pole's uniform-selection principle IS the choice fragment — definitionally (`Iff.rfl`). The
-- pole vocabulary is a renaming, and renaming a hypothesis does not make it true.
#check @ZeroParadox.uniformChartSelection_iff_choiceFragment

-- WHERE THE WORK IS: in one selector for both families below. The first alone has a constant one, undecided `p` included.
-- Statement: one function selects from every `b = true ∨ p`, with no axioms.
#check @ZeroParadox.poleAdmissible_selector
-- Statement: one function selecting from those and from every mirror image `b = false ∨ p` gives excluded middle.
#check @ZeroParadox.em_of_selector_and_mirror
-- Statement: from one inhabited decidable predicate the witness is computed by `if`.
#check @ZeroParadox.select_of_decidable

-- THE INSTANCE HAZARD — the most practically dangerous item in this index. `Prop` carries TWO relevant
-- order instances on the SAME object. `Prop.instBooleanAlgebra` discharges its `top_le_sup_compl` field
-- with `Classical.em` and so carries `Classical.choice` IN ITS OWN TERM; `Prop.instHeytingAlgebra` is
-- `[propext]`. A `Prop`-scoped statement that does not PIN its instance can silently resolve through the
-- Boolean one and acquire choice. The theorems of `ZeroParadox/Category/ExcludedMiddleBridge.lean` about
-- regular or closed points of `Prop` pin `Prop.instHeytingAlgebra` explicitly for this reason.
#check @Prop.instHeytingAlgebra
#check @Prop.instBooleanAlgebra

-- STATEMENT-CARRIED IS INSTANCE-RELATIVE — one statement text, two definitionally equal instances,
-- opposite footprints. The same hazard as the entry above, on `WithTop`: Mathlib's order instances
-- there go through the `to_dual` form of `WithBot.le_def`, the preorder and partial order also through
-- that of `WithBot.lt_def`, both proved by `grind` (dependencies of the instances printed next, traced
-- in the pinned Mathlib on 2026-12-21).
-- Statement: Mathlib's `WithTop` preorder, partial order and least element carry
-- `[propext, Classical.choice, Quot.sound]` (printed next).
#print axioms WithTop.instPreorder
#print axioms WithTop.instPartialOrder
#print axioms WithTop.instOrderBot
-- Statement: the corpus's preorder, partial order and least element over the same `≤` and `<`
-- (`WithTop.instLE`, `WithTop.instLT`) measure no axioms (printed next).
#check @ZeroParadox.withTopPreorderCF
#print axioms ZeroParadox.withTopPreorderCF
#print axioms ZeroParadox.withTopPartialOrderCF
#print axioms ZeroParadox.withTopOrderBotCF
-- Statement: on `WithTop ℕ` the two preorders are definitionally equal.
example : (WithTop.instPreorder : Preorder (WithTop ℕ)) = ZeroParadox.withTopPreorderCF := rfl
-- Statement: with no maximal element in `σ`, `BotCovered (WithTop σ) ↔ BotCovered σ`, elaborated under the
-- corpus's instances; its footprint, no axioms, is printed in `ZeroParadox/Die.lean`'s PurityCheck.
#check @ZeroParadox.botCovered_withTop_iff
-- Statement: the same proof term proves the same statement text elaborated under Mathlib's instances,
-- whose elaborated type names `WithTop.instPartialOrder` and `WithTop.instOrderBot`, printed above.
example {σ : Type} [PartialOrder σ] [OrderBot σ] [NoMaxOrder σ] :
    ZeroParadox.BotCovered (WithTop σ) ↔ ZeroParadox.BotCovered σ :=
  ZeroParadox.botCovered_withTop_iff
-- Reading: both sides, neither denied. Read under Mathlib's instances the statement carries
-- `Classical.choice`, since `#print axioms` walks the type (`_trivialAboutZ2` in
-- `ZeroParadox/Valuation/Scale.lean`), and no proof of it can drop it (STATEMENT-CARRIED,
-- `ZeroParadox/Category/ChoiceCannotBe.md`); read under the corpus's, the same text carries none. So
-- the bin is a property of the elaborated statement, instances included, and neither reading says the
-- mathematics needs choice.

-- THAT a tape's first hitting time halts, against WHEN, footprints from the home files' PurityChecks.
-- Statement: `toComp (det w)` terminates iff some `w k = true`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.toComp_det_terminates_iff
-- Statement: the exact halting step is the first firing; measured `[propext, Classical.choice, Quot.sound]`.
-- Reading: it enters at `toComp_results_iff`, whose proof rewrites with Mathlib's `Nat.find_eq_iff`;
-- `det_eq_ofNat_iff`, the same step on the `NInf` side, measures `[propext, Quot.sound]`. Not STATEMENT-CARRIED: the
-- statement alone measures `[propext, Quot.sound]` (statement control, 2026-12-21).
#check @ZeroParadox.toComp_det_results_iff
#check @ZeroParadox.det_eq_ofNat_iff -- Statement: `det w = ofNat n` iff `n` is the first `true`
-- Statement: `NInf ≃o ℕ∞` (`orderIsoWithTopClassical`), the map depth in `ℕ∞` is read through.
-- Reading: a separate cost from the one above: any order isomorphism `NInf ≃o WithTop ℕ` gives LPO
-- (`NInf.lpo_of_iso`), so reading the waiting time as a value of `ℕ∞` carries a taboo.
#check @ZeroParadox.waitENat
#check @ZeroParadox.NInf.wlpo_of_iso -- Statement: an order isomorphism `NInf ≃o WithTop ℕ` gives WLPO
#check @ZeroParadox.NInf.lpo_of_iso -- Statement: an order isomorphism `NInf ≃o WithTop ℕ` gives LPO; measured `[propext, Quot.sound]`
-- Statement: conversely, a `PSum (∃ n, r n = true) (∀ n, r n = false)` for every `r : ℕ → Bool`, LPO
-- as data, gives an order isomorphism `NInf ≃o WithTop ℕ`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.NInf.isoOfLPOData
-- Statement: exact form: an order isomorphism `NInf ≃o WithTop ℕ` exists iff LPO and `DecidedSearchChoice`
-- (`ZeroParadox/Category/ChoicePrices.lean` § V).
#check @ZeroParadox.ChoicePrices.nonempty_nInf_iso_iff

-- The pole within a pole, limit form against value form, footprints from the home files' PurityChecks.
-- Statement: the local floor's subtape is ⊥ of `ℕ → Bool`, `det` ⊤ of `NInf`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.localFloor_subtape_pole_limit
-- Statement: the same plus `localCx v (localBotEnd v) = ⊤` in `ℕ∞`; measured `[propext, Classical.choice, Quot.sound]`.
#check @ZeroParadox.localFloor_subtape_pole
-- Statement: tower members' subtape waits are `ofNat n` in `NInf`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.tower_pole_within_pole_limit
-- Statement: their `localCx` is `n`, tending to ⊤ of `ℕ∞`; measured `[propext, Classical.choice, Quot.sound]`.
#check @ZeroParadox.tower_pole_within_pole
-- Statement: along a pointwise approach to ⊥ of `ℕ → Bool`, `det` passes every `ofNat N`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.det_ge_of_approach
-- Statement: `localCx`, named in the value forms' statements, carries `Classical.choice` (printed next).
#print axioms ZeroParadox.localCx
-- Reading: the same divergence, two bins: as a limit in `NInf`, no choice; as a value in `ℕ∞`, through
-- `localCx` (an `endVal`, equal to a `waitENat` value by `endVal_eq_wait`; any `NInf ≃o ℕ∞` gives LPO,
-- `NInf.lpo_of_enatIso`, `ZeroParadox/Valuation/DepthIsWait.lean`).

-- The random limit against the explicit limit, footprints from the home file's PurityCheck.
-- Statement: for `0 < p` and `p < 1`, random firing tapes with halting runs approach ⊥ of `ℕ → Bool`
-- pointwise, `det` passing every `ofNat N`; measured `[propext, Classical.choice, Quot.sound]`.
#check @ZeroParadox.pole_within_ensemble_limit
-- Statement: the same limit along the explicit tapes `fireAt n`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.pole_limit_explicit
-- Statement: `randFiring`, named in the random limit's statement, and `MLRandom`, named in its definition,
-- carry `Classical.choice` (printed next), so no proof of that statement can drop it.
#print axioms ZeroParadox.MLRandom
#print axioms ZeroParadox.randFiring
-- Reading: choice attaches to typicality, not to the limit: `MLRandom`'s type carries it (it takes a
-- `Measure`), and the explicit statement, which names no measure, does not.

/-! ## § IV. The ESSENTIAL cases — reductions to taboos, and the premise they rest on

The arrow runs from each principle (cases 1 to 13 and case 15 below; case 14 is in § VI and is not
counted here) to its taboo, so each theorem speaks of the principle, not of any one proof of it. ESSENTIAL, in the sense of § "Accidental versus essential" of
`ZeroParadox/Category/ChoiceCannotBe.md`, means that no proof of the principle in Lean's choice-free
fragment (the kernel with `propext` and `Quot.sound` as its only axioms) exists, GIVEN that the taboo
the case reaches is not derivable in that fragment. That premise is not proved in this corpus; without
it, what is proved is that a choice-free proof of the principle would be a choice-free proof of the
taboo. No case is an independence result, and none says the framework's overall use of choice
is essential. -/

-- Each case is a reduction proved without `Classical.choice` (at most `[propext, Quot.sound]`), from a
-- classical principle the framework uses (cases 1 and 2) or states and proves (cases 3 to 13, and 15) to a
-- constructive taboo. The numbers are labels, not a count of every essential case: further rows that meet
-- the same rule and carry no number follow case 15, a list not claimed complete. For cases 3 to 5 the classical theorem is a class-level witness that no other
-- framework proof names (name grep over `ZeroParadox/**/*.lean`, 2026-10-18: purity, index,
-- non-vacuity and `ZeroParadox/AxiomProfile.lean` sites only). Case 1 from comparability of
-- well-orders to excluded middle, case 2 from the fixed-point-free principle over arbitrary `Type` to
-- weak excluded middle, case 3 from the die's cut-to-piece at ⊥ of `α`, over every partial order `α`
-- with a least element on a `Type`, to weak excluded middle, case 4 from a decision of where UP is
-- defined on every motion on a `Type` to excluded middle, case 5 from a data selector of OVER on
-- every such motion to excluded middle, case 6 from every membership graph with a self-loop added at
-- each node without a member being `Same` as `omegaLoop` to excluded middle, case 7 from the
-- halted / looping-in-place / stepping-onward trichotomy of every `σ → Option σ` to excluded middle,
-- case 8 from four statements on bit tapes to Markov's principle, case 9 from three distinct points
-- wherever a sequence with no landing has two different UP values to excluded middle, case 10 from
-- `flipLoops` being an involution to excluded middle, case 11 from "not accessible iff reached from a cycle" on every finite carrier to
-- excluded middle, case 12 from the orbit dichotomy to weak excluded middle, case 13 from
-- `⊥ ⋖ ⊤` making every point of a bounded order ⊥ or ⊤ to excluded middle, and case 15 from
-- `descent_lands`'s conclusion on every well-founded partial order on a `Type` to excluded middle.
-- Where both arrows are proved the case is exact, § VI: case 4's principle is equivalent to the
-- choice fragment and case 5's to `ZermeloAC`, each of which gives excluded middle.

-- ESSENTIAL CASE 1 — comparability of well-orders implies EXCLUDED MIDDLE. Mathlib's `le_total` on
-- `Ordinal` has exactly this shape, which is what puts it in the framework's path.
-- PRIOR ART, not a framework result: Kraus-Nordvall Forsberg-Xu, arXiv:2104.02549, **Theorem 38(d)** —
-- there in the DATA form (`⊎`) and as a paper proof, not covered by their Agda development. The
-- framework's contribution is the propositional (`∨`) form, on their witnesses.
#check @ZeroParadox.em_of_wellOrder_comparable

-- Non-vacuity, the source end of the arrow: Mathlib's `InitialSeg.total` supplies the hypothesis and
-- spends a literal `Classical.choice` in its final branch. Without this the reduction could be dismissed
-- as an implication with an unsatisfiable antecedent.
#check @ZeroParadox.comparable_of_classical

-- ESSENTIAL CASE 2 — the general fixed-point-free principle implies WEAK excluded middle, and this one
-- sits on the KEYSTONE (the diagonal engine) rather than on an imported order instance. Its hypothesis
-- is the ∀-closure of `ZeroParadox/Category/Lawvere.lean`'s `fixedPointFree_of_nontrivial` at
-- `Type`, and every proof `P` of that theorem's statement instantiates to it, choice-free, as
-- `fun _ _ _ hne => P hne` (`fixedPointFree_of_classical` is that instantiation of the classical
-- proof), so that theorem's `classical` is essential in the sense of the header above, and on its
-- premise.
-- Reading (cited, not claimed): related prior art with different statements, Booij–Escardó–Lumsdaine–Shulman,
-- arXiv:1701.05617, Thm 3 and Thm 5 (Simpson's proof technique); their statements and the difference from this case are in the
-- comment above `wem_of_fixedPointFree` in `ZeroParadox/Category/LawvereTaboo.lean`.
#check @ZeroParadox.wem_of_fixedPointFree

-- Non-vacuity again: `fixedPointFree_of_nontrivial` supplies the hypothesis, classically by
-- construction. Contrast `select_of_decidable` (§ III): given the decision of the predicate, the
-- witness is computed by `if`.
#check @ZeroParadox.fixedPointFree_of_nontrivial

-- AND THE ESCAPE, WHICH IS THE HALF THAT MAKES CASE 2 USEFUL RATHER THAN ALARMING. "Essential" scopes
-- to the GENERAL principle, quantified over arbitrary `Type`. Restrict the carrier to decidable
-- equality and the same statement is choice-free — measured `[propext]`, against the general form's
-- `[propext, Classical.choice, Quot.sound]`. `ZeroParadox/Category/DiagonalWitness.lean`'s
-- `no_witnessRel_top_of_nontrivial`
-- carries the same audit for the level-set form. **Where a carrier has `DecidableEq`, the essential
-- form is not needed** — the taboo makes the general statement non-re-provable constructively, on the
-- premise in the header above, and the restriction says it does not have to be *there*. Together they
-- localize the classical content rather than obstruct it: they say where it lives and how far it reaches.
-- SCOPE: how far the escape reaches is UNSURVEYED. Which carriers in this corpus have `DecidableEq`
-- was unmeasured as of 2026-08-02, so "the restriction covers what we need" is unverified in general — and a
-- universal over every carrier would be the sentence shape
-- `ZeroParadox/Category/ChoiceCannotBe.md`'s § "No count" warns about.
-- The two `#check`ed declarations are what is established; the reach is not.
#check @ZeroParadox.fixedPointFree_of_nontrivial_decidable

-- Statement: ESSENTIAL CASE 3 — if a cover of ⊥ gives a two-point first interval (`[⊥, a] = {⊥, a}`)
-- in every partial order with a least element on a `Type`, weak excluded middle holds; measured
-- `[propext]`. The principle is the converse of `botIntervalTwo_botCovered` (`ZeroParadox/Die.lean`),
-- which holds over every such order with no axioms. Its hypothesis is the ∀-closure of
-- `ZeroParadox/Die.lean`'s `botCovered_botIntervalTwo_classical`, a bare `classical` written in
-- framework source, which instantiates to it as `fun _ _ _ => botCovered_botIntervalTwo_classical`
-- (next `example`); so that theorem's `classical` is essential in the sense of the header above, and on
-- its premise.
#check @ZeroParadox.wem_of_botCovered_botIntervalTwo
-- Statement: in the order-dual chart, `Propᵒᵈ` with least element `True`, the same principle gives
-- excluded middle; the exact calibration is `botCovered_botIntervalTwo_all_iff_em` (§ VI).
#check @ZeroParadox.em_of_botIntervalTwo_dual
-- Reading (cited, not claimed): de Jong, "Apartness, sharp elements and the Scott topology of domains",
-- MSCS (2023), arXiv:2106.05064v5, Prop 22, p. 7: "Let D be any pointed dcpo that is nontrivial in the
-- sense that there exists x ∈ D with x ≠ ⊥. If y = ⊥ is decidable for every y ∈ D, then weak excluded
-- middle follows." The reduction is an instance at D = the down-set of `a` in `Prop`, pointed by
-- `False` and nontrivial since `a ≠ False`: there the two-point interval gives `c = False ∨ c = a`
-- for every `c` in D, hence `c = False ∨ c ≠ False` (next `example`); an instance of theirs, not a
-- generalization.
-- Statement: the piece at ⊥ of `Prop` gives some `a ≠ False` on whose down-set `{c | c → a}` every
-- `c = False` is decided (`[propext]`); ⊥ of `Prop` is pinned to `Prop.instHeytingAlgebra` (§ III's
-- instance hazard); under this file's imports an unpinned `OrderBot Prop` resolves through
-- `Prop.instCompleteLattice`.
example (h : @ZeroParadox.BotIntervalTwo Prop _
    (@HeytingAlgebra.toOrderBot Prop Prop.instHeytingAlgebra)) :
    ∃ a : Prop, a ≠ False ∧ ∀ c : {c : Prop // c → a}, c.1 = False ∨ c.1 ≠ False := by
  obtain ⟨a, hlt, h2⟩ := h
  exact ⟨a, hlt.ne', fun c => (h2 c.1 c.2).imp id
    fun (e : c.1 = a) (hc0 : c.1 = False) => hlt.ne' (e.symm.trans hc0)⟩
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (β : Type) [PartialOrder β] [OrderBot β],
    ZeroParadox.BotCovered β → ZeroParadox.BotIntervalTwo β :=
  fun _ _ _ => ZeroParadox.botCovered_botIntervalTwo_classical
#check @ZeroParadox.botCovered_botIntervalTwo_classical -- Statement: cut ⇒ piece at ⊥, proved with `classical`
-- Statement: the escape, as in case 2: with `DecidableEq`, a cover of ⊥ of `α` gives some `a` with
-- `[⊥, a] = {⊥, a}`, with no axioms (footprint in `ZeroParadox/Die.lean`'s PurityCheck).
#check @ZeroParadox.botCovered_botIntervalTwo

-- Statement: beside case 3, and not counted among the cases of this section: its `classical` is
-- Mathlib's, not written in framework source as case 3's is, and unlike case 1's principle it is not
-- located in the framework's path, since no framework proof names `CovBy.Icc_eq` (not located in
-- `ZeroParadox/**/*.lean` as of 2026-10-18, searched for the name `Icc_eq`, the dot form `.Icc_eq`
-- and the statement `Icc a b = {a, b}`: index, comment, non-vacuity and this reduction's own sites
-- only; use through another Mathlib lemma not measured): Mathlib's principle that every
-- cover `a ⋖ b` in every partial order on a `Type` has `Set.Icc a b = {a, b}`, of which the die's
-- piece `BotIntervalTwo` is the case at ⊥, gives excluded middle; measured `[propext]`. The reduction
-- runs at `Prop`, where ⊥ of `Prop` (`False`) is covered by `True` (`ZeroParadox/Reals/OrderedField.lean`
-- § 0, which cites the prior art for that `Prop` case).
#check @ZeroParadox.em_of_covBy_Icc_eq
-- Statement: the framework-source twin, at ⊥ ⋖ ⊤ of a bounded order, is counted: case 13.
#check @ZeroParadox.em_of_bot_covBy_top_two
-- Statement: non-vacuity: Mathlib's `CovBy.Icc_eq` supplies the hypothesis; its footprint is printed next.
example : ∀ (α : Type) [PartialOrder α] (a b : α), a ⋖ b → Set.Icc a b = {a, b} :=
  fun _ _ _ _ h => h.Icc_eq
#check @CovBy.Icc_eq                              -- Statement: Mathlib, `a ⋖ b → Set.Icc a b = {a, b}`
#print axioms CovBy.Icc_eq
-- Statement: the negative form, nothing strictly between (`CovBy.Ioo_eq`); its footprint is printed next.
#check @CovBy.Ioo_eq
#print axioms CovBy.Ioo_eq

-- Statement: ESSENTIAL CASE 4 — if every motion on every `Type` has a decision of where UP is defined
-- (`RegisteredDecidable`), excluded middle holds; measured no axioms. Its hypothesis is the ∀-closure
-- of `ZeroParadox/Die.lean`'s `Motion.registeredDecidable_of_classical`, a bare `classical` written in
-- framework source, which instantiates to it (next `example`); so that theorem's `classical` is
-- essential in the sense of the header above, and on its premise; like case 3's, that theorem is a
-- class-level witness no other framework proof names. The hypothesis alone measures no axioms
-- (statement control, 2026-10-18), so the class is not STATEMENT-CARRIED.
-- Reading (cited, not claimed): PRIOR ART, Escardó and Knapp, CSL 2017, LIPIcs 82, § 2.2, p. 21:4
-- ("every partial element is defined or else undefined is equivalent to ... excluded middle"); the
-- reduction runs on `Part Unit`, one direction of theirs (`ZeroParadox/DieCannotBe.lean` § IX).
#check @ZeroParadox.Motion.em_of_registeredDecidable
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (β : Type) (M : ZeroParadox.Motion β), M.RegisteredDecidable :=
  fun _ _ => ZeroParadox.Motion.registeredDecidable_of_classical
-- Statement: every motion has a decision of definedness, proved with `classical`
#check @ZeroParadox.Motion.registeredDecidable_of_classical
-- Statement: the escape: an `Option`-presented UP has one with no axiom of choice (`[propext]`).
#check @ZeroParadox.Motion.ofOption_registeredDecidable

-- Statement: ESSENTIAL CASE 5 — if every motion on every `Type` has a data selector of OVER
-- (`SelectedData`), excluded middle holds; measured `[propext, Quot.sound]`. The ∀-closure of
-- `ZeroParadox/Die.lean`'s `Motion.selectedTotal_of_classical`, a bare `classical` written in framework
-- source, gives that hypothesis through `selectedData_of_selectedTotal` (next `example`); so that
-- theorem's `classical` is essential in the sense of the header above, and on its premise; like case
-- 3's, that theorem is a class-level witness no other framework proof names. Neither hypothesis form
-- measures any axiom alone (statement control, 2026-10-18).
-- Reading (cited, not claimed): PRIOR ART, Diaconescu's argument as in the Rocq standard library,
-- `theories/Logic/Diaconescu.v` Part A, section `PredExt_RelChoice_imp_EM`, which the file marks "kept
-- for backwards compatibility" (`pred_ext_and_rel_choice_imp_EM`; the current Part A theorem
-- `prop_ext_and_rel_choice_imp_EM` uses the pairs `(True, P)`, `(P, True)`), on that section's two classes
-- `b = true ∨ p`, `b = false ∨ p`, with a selector given as data; an instance of theirs, not a
-- generalization (`ZeroParadox/DieCannotBe.lean` § X).
#check @ZeroParadox.Motion.em_of_selectedData
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (β : Type) (M : ZeroParadox.Motion β), M.SelectedData :=
  fun _ _ => ZeroParadox.Motion.selectedData_of_selectedTotal
    ZeroParadox.Motion.selectedTotal_of_classical
-- Statement: every motion has a total selector, proved with `classical`
#check @ZeroParadox.Motion.selectedTotal_of_classical
-- Statement: the escape: a step given by a function is selected with no axioms.
#check @ZeroParadox.Motion.selectedTotal_of_fun
-- Statement: and one given by an `Option`-valued function, with `[propext]`
#check @ZeroParadox.Motion.selectedTotal_of_option

-- Statement: ESSENTIAL CASE 6 — if `loopDeadEnds A` (a self-loop added at each node without a member)
-- is `Same` as `omegaLoop` for every `A : MemGraph n` and every `n`, excluded middle holds; measured
-- `[propext]`. Its hypothesis is the ∀-closure of `ZeroParadox/Settheory/HypersetOrder.lean`'s
-- `MemGraph.loopDeadEnds_same_omegaLoop`, whose `by_cases` on whether a node has a member is written in
-- framework source, and which instantiates to it (next `example`); so that theorem's `Classical.choice`
-- is essential in the sense of the header above, and on its premise. Unlike cases 3 to 5, that theorem
-- is named by another framework proof, `MemGraph.loopDeadEnds_const_wfPart_not`. The hypothesis alone
-- measures `[propext]` (statement control, 2026-12-10), so its `Classical.choice` is not
-- STATEMENT-CARRIED.
#check @ZeroParadox.MemGraph.em_of_loopDeadEnds_same_omegaLoop
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (n : ℕ) (A : ZeroParadox.MemGraph n),
    ZeroParadox.MemGraph.Same A.loopDeadEnds ZeroParadox.MemGraph.omegaLoop :=
  fun _ A => ZeroParadox.MemGraph.loopDeadEnds_same_omegaLoop A
-- Statement: every `loopDeadEnds A` is `Same` as `omegaLoop`, proved with `by_cases`
#check @ZeroParadox.MemGraph.loopDeadEnds_same_omegaLoop

-- Statement: ESSENTIAL CASE 7 — if `machine_trichotomy` (halted, looping in place, or stepping to
-- another state) holds for every `f : σ → Option σ` and every `s`, over every `σ : Type`, excluded
-- middle holds; measured `[propext]`. Its hypothesis is the ∀-closure of
-- `ZeroParadox/Computability/Occurrence.lean`'s `machine_trichotomy`, whose `by_cases` on `s' = s` is
-- written in framework source, and which instantiates to it (next `example`); so that theorem's
-- `Classical.choice` is essential in the sense of the header above, and on its premise. The
-- hypothesis alone measures no axioms (statement control, 2026-12-10).
#check @ZeroParadox.em_of_machine_trichotomy
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (σ : Type) (f : σ → Option σ) (s : σ),
    f s = none ∨ ZeroParadox.LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s :=
  fun _ f s => ZeroParadox.machine_trichotomy f s
#check @ZeroParadox.machine_trichotomy -- Statement: the trichotomy, proved with `by_cases`
-- Statement: the escape: with `DecidableEq σ` the trichotomy holds with no axioms.
#check @ZeroParadox.machine_trichotomy_of_decidableEq
-- Reading: halted or not is a match on `f s` and costs nothing; the reduction spends the next split,
-- looping in place or moving elsewhere, which is an equality test on states.
-- Reading (cited, not claimed): PRIOR ART for that equality test, Escardó, TypeTopology
-- `source/MGS/Choice.lagda` (martinescardo/TypeTopology@83a186e9), `choice-gives-EM`, whose step
-- `δ : (ω : Ω 𝓤) → decidable (⊤ ＝ ω)` gets excluded middle from deciding equality with ⊤ among
-- truth values; the reduction decides `p = True` in `Prop`, the same step.

-- Statement: ESSENTIAL CASE 8 — Markov's principle: each of four statements on bit tapes, if it holds
-- for every tape, gives `∀ r : ℕ → Bool, ¬¬ (∃ n, r n = true) → ∃ n, r n = true`, which is
-- `MarkovPrinciple` (`ZeroParadox/Category/LawvereTaboo.lean` § V; the `Iff.rfl` `example` below), and whose place in
-- the LPO ladder is § II; Markov's principle gives each statement back, so each is EQUIVALENT to it.
-- The four, with the footprints of the reduction and of its converse: `exists_startBit_iff`
-- (`ZeroParadox/Information/StartBit.lean`), measured `[propext]` and `[propext, Quot.sound]`;
-- `tapeIso_fires_iff` (`ZeroParadox/Valuation/TowerTapeSnap.lean`), `[propext, Quot.sound]` and
-- `[propext, Quot.sound]`; `exists_first_nonzero` (`ZeroParadox/Valuation/CellsJoint.lean`),
-- `[propext]` and `[propext, Quot.sound]`; `shift_of_not_eventuallyConst`
-- (`ZeroParadox/Information/TwoRequirements.lean`), `[propext, Quot.sound]` and `[propext]`. Each
-- hypothesis is the ∀-closure of that theorem, whose `by_contra` or `Classical.byContradiction` is
-- written in framework source (`shift_of_not_eventuallyConst` also reaches `Classical.choice` through
-- `Classical.not_not._simp_2`, declared in `Mathlib.Tactic.Push` as the equation form of Lean core's
-- `Classical.not_not`, by the proof's `push Not`), and each theorem instantiates to it
-- (next `example`s); so their `Classical.choice` is essential in the sense of the header above, on
-- its premise for Markov's principle. The hypotheses alone measure `[propext]`,
-- `[propext, Quot.sound]`, `[propext]` and `[propext]` (statement controls, 2026-12-10).
#check @ZeroParadox.mp_of_exists_startBit_iff
#check @ZeroParadox.mp_of_tapeIso_fires_iff -- Statement: from `tapeIso_fires_iff` to Markov's principle
#check @ZeroParadox.mp_of_exists_first_nonzero -- Statement: from `exists_first_nonzero` to Markov's principle
-- Statement: from `shift_of_not_eventuallyConst` to Markov's principle
#check @ZeroParadox.mp_of_shift_of_not_eventuallyConst
-- Statement: the converses, from Markov's principle to each of the four.
#check @ZeroParadox.exists_startBit_iff_of_mp
#check @ZeroParadox.tapeIso_fires_iff_of_mp -- Statement: from Markov's principle to `tapeIso_fires_iff`
-- Statement: from Markov's principle to `exists_first_nonzero`
#check @ZeroParadox.exists_first_nonzero_of_mp
-- Statement: from Markov's principle to `shift_of_not_eventuallyConst`
#check @ZeroParadox.shift_of_not_eventuallyConst_of_mp
-- Statement: so each of the four, quantified over every tape, is equivalent to `MarkovPrinciple`.
example : ZeroParadox.MarkovPrinciple ↔ ∀ w : ℕ → Bool, (∃ k, w k = true) ↔ w ≠ ⊥ :=
  ⟨ZeroParadox.exists_startBit_iff_of_mp, ZeroParadox.mp_of_exists_startBit_iff⟩
example : ZeroParadox.MarkovPrinciple ↔
    ∀ y : ZeroParadox.End, (∃ k, ZeroParadox.tapeIso y k = true) ↔ y ≠ ZeroParadox.botEnd :=
  ⟨ZeroParadox.tapeIso_fires_iff_of_mp, ZeroParadox.mp_of_tapeIso_fires_iff⟩
example : ZeroParadox.MarkovPrinciple ↔
    ∀ x : ZeroParadox.End, x ≠ ZeroParadox.botEnd → ∃ m, x m ≠ 0 ∧ ∀ i < m, x i = 0 :=
  ⟨ZeroParadox.exists_first_nonzero_of_mp, ZeroParadox.mp_of_exists_first_nonzero⟩
example : ZeroParadox.MarkovPrinciple ↔ ∀ w : ℕ → Bool, ¬ ZeroParadox.EventuallyConstTape w →
    ∀ n : ℕ, (∃ i, ZeroParadox.bitDigit (w (i + n)) ≠ 0) ∧ (∃ i, ZeroParadox.bitDigit (w (i + n)) = 0) :=
  ⟨fun h _ hw n => ZeroParadox.shift_of_not_eventuallyConst_of_mp h hw n,
    ZeroParadox.mp_of_shift_of_not_eventuallyConst⟩
-- Reading (cited, not claimed): PRIOR ART for the first equivalence. Diener, *Constructive Reverse
-- Mathematics*, arXiv:1804.05495v3, § 2.1, Prop 2.1.1 item 1, p. 40 (PDF page 41): Markov's principle
-- is equivalent to "If (a_n)_{n≥1} is a binary sequence such that ¬(∀n ∈ N : a_n = 0), then
-- ∃n ∈ N : a_n = 1", which is the right-to-left half of `exists_startBit_iff` with `w ≠ ⊥` for ¬∀n, a_n = 0.
-- In Lean, google-deepmind/formal-papers@7308d778,
-- `PaperLib/Logic/Constructive/Omniscience/Principles.lean`,
-- `PaperLib.ConstructiveLogic.mp_iff_forall_cantor_apart_of_ne`: Markov's principle iff every
-- `a : ℕ → Bool` with `a ≠ fun _ ↦ false` has some `n` with `a n ≠ false` (source read, not
-- elaborated here). The other three statements carry the first through `tapeIso`, to a least witness,
-- and onto tails.
-- Statement: the conclusion is the corpus's `MarkovPrinciple`, by definition.
example : ZeroParadox.MarkovPrinciple ↔
    ∀ r : ℕ → Bool, ¬ ¬ (∃ n, r n = true) → ∃ n, r n = true := Iff.rfl
-- Statement: non-vacuity: the framework's classical proofs supply the four hypotheses.
example : ∀ w : ℕ → Bool, (∃ k, w k = true) ↔ w ≠ ⊥ := ZeroParadox.exists_startBit_iff
example : ∀ y : ZeroParadox.End, (∃ k, ZeroParadox.tapeIso y k = true) ↔ y ≠ ZeroParadox.botEnd :=
  ZeroParadox.tapeIso_fires_iff
example : ∀ x : ZeroParadox.End, x ≠ ZeroParadox.botEnd → ∃ m, x m ≠ 0 ∧ ∀ i < m, x i = 0 :=
  ZeroParadox.exists_first_nonzero
example : ∀ w : ℕ → Bool, ¬ ZeroParadox.EventuallyConstTape w → ∀ n : ℕ,
    (∃ i, ZeroParadox.bitDigit (w (i + n)) ≠ 0) ∧ (∃ i, ZeroParadox.bitDigit (w (i + n)) = 0) :=
  fun _ h n => ZeroParadox.shift_of_not_eventuallyConst h n
-- Statement: CONTROL, bounded search: below a bound `N`, a tape not `false` everywhere has a witnessed
-- `true`, with no axioms.
#check @ZeroParadox.exists_true_of_not_forall_lt_false
-- Reading: the cost is the unbounded search, not the reading of a bit.

-- Statement: ESSENTIAL CASE 9 — if `three_of_not_runClose` (a sequence with no landing and two
-- different UP values gives three distinct points) holds for every motion on every `α : Type`,
-- excluded middle holds; measured no axioms. Its hypothesis is the ∀-closure of `ZeroParadox/Die.lean`'s
-- `Motion.three_of_not_runClose`, whose `by_cases` on where UP is defined is written in framework
-- source, and which instantiates to it (next `example`); so that theorem's `Classical.choice` is
-- essential in the sense of the header above, and on its premise. The hypothesis alone measures no
-- axioms (statement control, 2026-12-10).
#check @ZeroParadox.Motion.em_of_three_of_not_runClose
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (α : Type) (M : ZeroParadox.Motion α) (s : ℕ → α), (∀ n, ¬ M.IsLanding (s n)) →
    ∀ n : ℕ, M.up (s n) ≠ M.up (s 0) → ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  fun _ _ _ hint _ hne => ZeroParadox.Motion.three_of_not_runClose hint hne
#check @ZeroParadox.Motion.three_of_not_runClose -- Statement: three points, proved with `by_cases`
-- Statement: the escape: with UP total, four distinct points, at `[propext, Quot.sound]`.
#check @ZeroParadox.Motion.four_of_not_runClose

-- Statement: ESSENTIAL CASE 10 — if `flipLoops` is an involution on every `A : MemGraph n` and every
-- `n`, excluded middle holds; measured `[propext]`. Its hypothesis is the ∀-closure of
-- `ZeroParadox/Settheory/HypersetOrder.lean`'s `MemGraph.flipLoops_flipLoops`, whose `by_cases` are
-- written in framework source, and which instantiates to it (next `example`); so that theorem's
-- `Classical.choice` is essential in the sense of the header above, and on its premise. The hypothesis
-- alone measures no axioms (statement control, 2026-12-10).
#check @ZeroParadox.MemGraph.em_of_flipLoops_flipLoops
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (n : ℕ) (A : ZeroParadox.MemGraph n), A.flipLoops.flipLoops = A :=
  fun _ A => ZeroParadox.MemGraph.flipLoops_flipLoops A
#check @ZeroParadox.MemGraph.flipLoops_flipLoops -- Statement: the involution, proved with `by_cases`
-- Statement: the escape: with `DecidableRel A.edge`, the involution at `[propext, Quot.sound]`.
#check @ZeroParadox.MemGraph.flipLoops_flipLoops_of_decidableRel

-- Statement: ESSENTIAL CASE 11 — if `not_acc_iff_reaches_cycle` (on a finite carrier, not accessible
-- iff reached from a cycle) holds for every relation on every finite `α : Type`, excluded middle
-- holds; measured `[propext, Quot.sound]`. Its hypothesis is the ∀-closure of
-- `ZeroParadox/Die.lean`'s `Motion.not_acc_iff_reaches_cycle`, whose `by_contra` is written in
-- framework source and which also calls Mathlib's `Finite.wellFounded_of_trans_of_irrefl`, itself
-- carrying `Classical.choice`, and which instantiates to it (next `example`); so that theorem's
-- `Classical.choice` is essential in the sense of the header above, and on its premise. The hypothesis
-- alone measures no axioms (statement control, 2026-12-10).
-- Reading (cited, not claimed): nLab, "well-founded relation", § Examples (retrieved 2026-12-10), for a
-- finite set S: "any relation on S whose transitive closure is irreflexive is well-founded". The
-- Mathlib lemma above is its transitive-relation form; the reduction uses the forward half of
-- `Motion.not_acc_iff_reaches_cycle`, from not accessible to a cycle.
#check @ZeroParadox.Motion.em_of_not_acc_iff_reaches_cycle
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (α : Type) (r : α → α → Prop) [Finite α] (a : α),
    ¬ Acc r a ↔ ∃ c, Relation.ReflTransGen r c a ∧ Relation.TransGen r c c :=
  fun _ r _ _ => ZeroParadox.Motion.not_acc_iff_reaches_cycle r
#check @ZeroParadox.Motion.not_acc_iff_reaches_cycle -- Statement: the cycle form, proved with `by_contra`

-- Statement: ESSENTIAL CASE 12 — if `orbit_dichotomy` (for a one-to-one self-map whose only periodic
-- point is a fixed point, an invariant set is a subsingleton or infinite) holds over every `X : Type`,
-- weak excluded middle holds; measured `[propext, Quot.sound]`.
-- Its hypothesis is the ∀-closure of `ZeroParadox/Order/OrbitDichotomy.lean`'s `orbit_dichotomy`,
-- whose `by_cases` is written in framework source and which also calls Mathlib's
-- `Set.not_subsingleton_iff`, `Set.infinite_of_injective_forall_mem` and `instInfiniteNat`, each
-- carrying `Classical.choice`, and which instantiates to it (next `example`); so
-- that theorem's `Classical.choice` is essential in the sense of the header above, and on its premise
-- for weak excluded middle. The hypothesis alone measures no axioms (statement control, 2026-12-10).
#check @ZeroParadox.wem_of_orbit_dichotomy
-- Statement: the same principle gives excluded middle, by a reduction on the quotient of `Option ℕ` by
-- `propQuotSetoid q`; the exact calibration is `orbit_dichotomy_all_iff_em` (§ VI).
#check @ZeroParadox.em_of_orbit_dichotomy
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (X : Type) (s : X → X), Function.Injective s → ∀ p : X, s p = p →
    (∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) →
    ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ S.Infinite :=
  fun _ s hs p hp hper _ hS => ZeroParadox.orbit_dichotomy s hs p hp hper hS
#check @ZeroParadox.orbit_dichotomy -- Statement: the orbit dichotomy, proved with `by_cases`
-- Reading: `Set.Infinite` is a negation (`¬ Set.Finite`), and the reduction reaches only the weak
-- taboo: the subsingleton disjunct gives `¬ q`, the infinite one only `¬ ¬ q`.

-- Statement: ESSENTIAL CASE 13 — if `bot_covBy_top_two` (`⊥ ⋖ ⊤` makes every point ⊥ or ⊤) holds in
-- every bounded partial order on a `Type`, excluded middle holds; measured `[propext]`. The reduction
-- runs at `Prop` ordered by implication, with that order and its bounds passed explicitly (§ III's
-- instance hazard). Its hypothesis is the ∀-closure of `ZeroParadox/Settheory/ForkDuality.lean`'s
-- `bot_covBy_top_two`, whose `Classical.byContradiction` is written in framework source and whose
-- `eq_or_ne`, also written there, is Mathlib's and carries `Classical.choice`, and which instantiates
-- to it (next `example`); so that theorem's `Classical.choice` is
-- essential in the sense of the header above, and on its premise. The hypothesis alone measures no
-- axioms (statement control, 2026-12-10). `em_of_covBy_Icc_eq`, beside case 3, runs the same
-- reduction at `False ⋖ True` for Mathlib's `CovBy.Icc_eq`.
#check @ZeroParadox.em_of_bot_covBy_top_two
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (β : Type) [PartialOrder β] [BoundedOrder β], (⊥ : β) ⋖ ⊤ → ∀ x : β, x = ⊥ ∨ x = ⊤ :=
  fun _ _ _ h x => ZeroParadox.bot_covBy_top_two h x
#check @ZeroParadox.bot_covBy_top_two -- Statement: two points, proved with `eq_or_ne`
-- Statement: the escape: with `DecidableEq`, a cover `a ⋖ b` puts every point of `[a, b]` at `a` or
-- `b` (the `DecidableEq` `example` in `ZeroParadox/Reals/OrderedField.lean`, before `em_of_covBy_Icc_eq`).

-- Statement: ESSENTIAL CASE 15 — if `descent_lands`'s conclusion (`PerCarrier.DescentAt`) holds on
-- every partial order on a `Type` whose `<` is well-founded, excluded middle holds; measured
-- `[propext, Quot.sound]`. Its hypothesis is the ∀-closure of `ZeroParadox/Order/AdjointTemplate.lean`'s
-- `descent_lands`, whose `by_cases` on `g a = a` is written in framework source, and which instantiates
-- to it (next `example`); so that theorem's `Classical.choice` is essential in the sense of the header
-- above, and on its premise. Like case 6's, that theorem is named by another framework proof,
-- `template_descent`. The hypothesis alone measures no axioms (statement control, 2026-12-21).
#check @ZeroParadox.PerCarrier.em_of_descentAt_all
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], ZeroParadox.PerCarrier.DescentAt α :=
  fun _ _ _ _ hm hd a => ZeroParadox.descent_lands hm hd a
#check @ZeroParadox.descent_lands -- Statement: the landing, proved with `by_cases`
-- Statement: the escape: on a well-founded order with fixedness decided for monotone deflationary maps,
-- the same conclusion.
#check @ZeroParadox.PerCarrier.descentAt_of_decFix
-- Statement: and under `¬¬` the stopping step holds on every well-founded partial order on a `Type`, with
-- no axioms.
#check @ZeroParadox.PerCarrier.nnStop_of_wf
-- Statement: case 15's order dual, no number of its own: `climb_lands_of_wfGT`'s conclusion
-- (`PerCarrier.ClimbAt`) on every partial order on a `Type` whose `>` is well-founded is excluded middle;
-- measured `[propext, Quot.sound]`. The hypothesis alone measures no axioms (statement control, 2026-12-21).
#check @ZeroParadox.PerCarrier.climbAt_all_iff_em
-- Statement: non-vacuity: the framework's classical proof supplies the hypothesis.
example : ∀ (α : Type) [PartialOrder α] [WellFoundedGT α], ZeroParadox.PerCarrier.ClimbAt α :=
  fun _ _ _ _ hm hi a => ZeroParadox.climb_lands_of_wfGT hm hi a
#check @ZeroParadox.climb_lands_of_wfGT -- Statement: the dual landing, proved with `by_cases`
-- Statement: the chain condition of the literature on Noetherian orders, "every descending sequence halts",
-- on every well-founded partial order on a `Type`, is excluded middle; measured `[propext, Quot.sound]`.
-- Citations: `ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations".
#check @ZeroParadox.PerCarrier.descendingHalts_all_iff_em
-- Statement: its escape: on a well-founded order, decided equality of comparable elements, with no axioms.
#check @ZeroParadox.PerCarrier.descendingHalts_of_decEqComparable

-- Statement: further rows that meet this section's rule and carry no number; the list is not claimed
-- complete. Each reduces a principle that a framework theorem proves with a `classical`, a
-- `Classical.byContradiction` or, for the self-copy row, a `Classical.arbitrary` written in its own source
-- (`ZeroParadox/Die.lean` for the first three). The hypotheses alone measure no axioms, except the fan-in
-- row's, `[propext]` (statement controls, 2026-12-21; the self-copy row's, 2026-12-23).
-- Statement: `¬¬ Corner → Corner` on every motion on `Bool` gives excluded middle (`[propext]`); the
-- principle is proved by `Motion.corner_of_not_not_classical` (§ V).
#check @ZeroParadox.Motion.em_of_dne_corner
-- Statement: "a corner gives a loop or a climb" on every motion on every `β : Type` gives excluded middle
-- (`[propext]`); the principle is a direction of `Motion.corner_iff_loop_or_climb_classical`.
#check @ZeroParadox.Motion.em_of_corner_loop_or_climb
#check @ZeroParadox.ChoicePrices.corner_loop_or_climb_all_iff_em -- Statement: exact form, an equivalence
-- Statement: "if `g` is not one-to-one, some point has fan-in", for every `g : ℕ → ℕ`, gives Markov's
-- principle (`[propext, Quot.sound]`); the principle is `Motion.exists_fanIn_ofFun_of_not_injective` at `ℕ`.
#check @ZeroParadox.Motion.mp_of_exists_fanIn_nat
#check @ZeroParadox.ChoicePrices.exists_fanIn_nat_iff_mp -- Statement: exact form, an equivalence
-- Statement: a total test of definedness on `Part Unit` (`PoleDiscriminator`) gives excluded middle (no
-- axioms); the principle is proved by `poleDiscriminator_of_classical`
-- (`ZeroParadox/Valuation/PoleRegistration.lean`), and is inter-derivable with the choice fragment there.
#check @ZeroParadox.em_of_poleDiscriminator
-- Statement: the choice fragment gives excluded middle (`[propext, Quot.sound]`; prior art at § II); the
-- principle is proved by `choiceFragment_of_classical` (§ III), which also calls `Exists.choose`.
#check @ZeroParadox.em_of_choiceFragment
-- Statement: the self-copy principle, exact form, an equivalence; its reduction to excluded middle is
-- `SelfCopyPrice.em_of_scrAll`, and the principle is proved by `exists_selfCopyRef_of_infinite` (§ III).
#check @ZeroParadox.SelfCopyPrice.scrAll_iff

/-! ## § V. Per instance free, uniform a taboo — pointers

Each row before the Brouwerian-counterexample `Reading:` pairs a uniform principle's reduction with
a per-instance member, except the corner row, whose second member is a classical proof; the block
after that `Reading:` states the split as symmetry, with no reduction (the supports of selectors and
the section fixed by no fixed-point-free map), and ends with rows that do not state the split:
that section lemma at the pole orbit of `Sphere`, which map the swap there is and what determines
it, and support as dependence for tests on tapes.
Pointers only; the uniform legs proved by anonymous `example` are cited by section. -/

-- Statement: chart selection: from one inhabited decidable predicate, computed by `if`
-- (`select_of_decidable`, § III).
#check @ZeroParadox.select_of_decidable
-- Statement: one selector for every inhabited predicate on `Bool` gives excluded middle.
#check @ZeroParadox.em_of_uniformChartSelection
-- Statement: pole discrimination: an `Option` decides its own `none` (`registeredDecider`); a total
-- test of definedness on `Part Unit` gives excluded middle (`em_of_poleDiscriminator`).
#check @ZeroParadox.registeredDecider
-- Statement: a total definedness test on `Part Unit` gives excluded middle
#check @ZeroParadox.em_of_poleDiscriminator
-- Statement: Lawvere's fixed-point-free swap: free with `DecidableEq`; over every `Type`, weak excluded
-- middle (case 2, § IV).
#check @ZeroParadox.fixedPointFree_of_nontrivial_decidable
-- Statement: the general fixed-point-free principle gives weak excluded middle
#check @ZeroParadox.wem_of_fixedPointFree
-- Statement: the die's piece at ⊥: free with `DecidableEq`; over every partial order with a least
-- element on a `Type`, weak excluded middle (case 3, § IV); for every cover, Mathlib's form, excluded
-- middle (beside case 3, § IV).
#check @ZeroParadox.botCovered_botIntervalTwo
#check @ZeroParadox.wem_of_botCovered_botIntervalTwo -- Statement: case 3, § IV
#check @ZeroParadox.em_of_covBy_Icc_eq            -- Statement: beside case 3, § IV
-- Statement: the die's UP leg, registration: an `Option`-presented UP is registered on every carrier;
-- registration of every motion on every `α : Type` and the fragment are inter-derivable, each giving
-- excluded middle (case 4, § IV; `ZeroParadox/DieCannotBe.lean` § IX).
#check @ZeroParadox.Motion.ofOption_registeredDecidable
-- Statement: the die's OVER leg, selection: a step given by a function, or an `Option`-valued one, is
-- selected; a data selector on every motion on every `α : Type`, or a predecessor selector on the
-- image of every step function, gives the fragment, a data selector gives excluded middle directly
-- (`Motion.em_of_selectedData`), and data selectors of successors and of predecessors, each on every
-- motion, are inter-derivable (case 5, § IV; `ZeroParadox/DieCannotBe.lean` §§ X, XII).
#check @ZeroParadox.Motion.selectedTotal_of_fun
#check @ZeroParadox.Motion.selectedTotal_of_option -- Statement: an `Option`-valued step is selected by `getD`
-- Statement: the die's OVER leg, the trichotomy: an `Option`-valued step meets it with `DecidableEq`;
-- at every point of every motion on every `α : Type` it gives excluded middle
-- (`ZeroParadox/DieCannotBe.lean` § XI).
#check @ZeroParadox.Motion.overTrichotomy_of_option
-- Statement: the die's corner under double negation: `¬¬ Corner → Corner` on every motion on `Bool`
-- gives excluded middle; classically it holds (`ZeroParadox/DieCannotBe.lean` § I). It has no number in
-- § IV, and is listed there after case 15.
#check @ZeroParadox.Motion.em_of_dne_corner
#check @ZeroParadox.Motion.corner_of_not_not_classical -- Statement: `¬¬ Corner → Corner`, proved with `Classical.byContradiction`
-- Reading: these reductions are what constructive reverse mathematics calls Brouwerian
-- counterexamples, "T ⟹ P, where P is a general, constructively dubious statement such as LPO" (Diener,
-- *Constructive Reverse Mathematics*, arXiv:1804.05495v3, p. 6, PDF page 7; cited, not claimed). No count of rows is
-- recorded (`ZeroParadox/Category/ChoiceCannotBe.md` § "No count is recorded here").

-- Reading: the same split as symmetry, with no reduction to a taboo: a finite subfamily's selector is
-- fixed once finitely many pairs are, a selector of the whole family over ℕ by no list of them
-- (`ZeroParadox/Category/ChoiceSymmetry.lean`; no independence result).
-- Statement: with `[DecidableEq ι]`, a list supports a selector of pairs iff it meets every pair; so a
-- finite subfamily's selector is finitely supported and no selector over ℕ is.
#check @ZeroParadox.supports_list_iff
#check @ZeroParadox.supports_finite_subfamily -- Statement: a list of `(i, false)` supports it
#check @ZeroParadox.not_supports_nat -- Statement: no list supports a selector over ℕ
-- Statement: on a type with a point, no section is fixed by a `σ` with no fixed point.
#check @ZeroParadox.swapRel_no_invariant_section
-- Statement: at the pole orbit `{∞, 0}` of `Sphere`, `rInv` fixes neither point, so no section of its
-- quotient is fixed by `rInv` (`ZeroParadox/Valuation/PoleChartSelection.lean`); the INVERSION
-- witness, two distinct points exchanged, not the coincidence. Fixed means POSTcomposition,
-- `poleOrbitSwap (s q) = s q`, which no section meets; the floor-end selector there is invariant
-- under PREcomposition (`poleSelect_rInv_invariant`), a different condition. Both hold: the selector
-- is constant on the orbit, and `rInv` moves the point it selects (§ I.b of that file).
#check @ZeroParadox.poleOrbitSwap_no_invariant_section
-- Statement: that restriction of `rInv` is the swap of `∞` and `x₀` at `x₀ = 0`.
#check @ZeroParadox.poleOrbitSwap_eq_poleOrbitSwapG
-- Statement: a self-map of the pole orbit `{∞, x₀}` agrees with the swap iff it fixes no point.
#check @ZeroParadox.forall_eq_poleOrbitSwapG_iff
-- Statement: a set supports a test on tapes iff the test depends only on the coordinates it meets.
#check @ZeroParadox.supports_iff_dependsOn

/-! ## § VI. Exact calibrations — pointers

Each case's `_iff` pairs its ∀-closed principle with excluded middle, except case 1 (first row below), case 4 (the choice fragment), case 5
(`ZermeloAC`), case 2 (weak excluded middle, given unique choice into `Bool`) and case 14 (its rows below);
`sameRank_total_all_iff_em`, `machine_trichotomy_carrier_iff`, `covBy_Icc_eq_all_iff_em`, `kfinHereditary_all_iff_em`,
`SelfCopyPrice.closedTower_total_iff_em` and `orbitStab_all_iff_em` are not § IV cases. Cases 3 and 12 reach
excluded middle by new reductions, not converses of § IV's, which reach weak excluded middle. Case 8's equivalence of each of its four
statements with Markov's principle is at § IV case 8. Proofs and footprints: `ZeroParadox/Category/ChoiceCalibration.lean`;
the rows of cases 1, 14 and 15, `sameRank_total_all_iff_em`, `orbitStab_all_iff_em`, `SelfCopyPrice.closedTower_total_iff_em`
and the continuity iff name their files. For `bid_of_arrivesClosure` and `ftd_of_cantorContinuousIffSupports` (`ChoiceCantorTopology.lean`) no choice-free converse is proved. -/

-- Statement: case 1, comparability of well-orders, is excluded middle together with functional relation
-- reification on well-ordered domains (`ZeroParadox/Category/ChoicePrices.lean`; the table of prices:
-- `ZeroParadox/Category/ChoicePrices.md`).
#check @ZeroParadox.ChoicePrices.comparable_iff
-- Statement: with the relation `SameRank` in place of an embedding, it is excluded middle
-- (`ZeroParadox/Category/ChoicePrices.lean`).
#check @ZeroParadox.ChoicePrices.sameRank_total_all_iff_em
-- Statement: case 3, the cut-to-piece at ⊥, is excluded middle.
#check @ZeroParadox.botCovered_botIntervalTwo_all_iff_em
-- Statement: case 4, a decision of definedness on every motion, is the choice fragment.
#check @ZeroParadox.registeredDecidable_all_iff_choiceFragment
-- Statement: case 5, a data selector of OVER on every motion, is `ZermeloAC`, which gives excluded middle.
#check @ZeroParadox.selectedData_all_iff_zermeloAC
#check @ZeroParadox.em_of_zermeloAC -- Statement: `ZermeloAC` gives excluded middle
#check @ZeroParadox.loopDeadEnds_same_omegaLoop_all_iff_em -- Statement: case 6 is excluded middle
#check @ZeroParadox.machine_trichotomy_all_iff_em -- Statement: case 7 is excluded middle
-- Statement: per carrier, the trichotomy is decided equality, `∀ x y, x = y ∨ x ≠ y`.
#check @ZeroParadox.machine_trichotomy_carrier_iff
#check @ZeroParadox.three_of_not_runClose_all_iff_em -- Statement: case 9 is excluded middle
#check @ZeroParadox.flipLoops_flipLoops_all_iff_em -- Statement: case 10 is excluded middle
#check @ZeroParadox.not_acc_iff_reaches_cycle_all_iff_em -- Statement: case 11 is excluded middle
#check @ZeroParadox.orbit_dichotomy_all_iff_em -- Statement: case 12 is excluded middle
#check @ZeroParadox.bot_covBy_top_two_all_iff_em -- Statement: case 13 is excluded middle
-- Statement: case 15 is excluded middle (`ZeroParadox/Category/ChoicePerCarrier.lean` § VI).
#check @ZeroParadox.PerCarrier.descentAt_all_iff_em
-- Statement: so is its stopping step (`ZeroParadox/Category/ChoicePerCarrier.lean` § VI).
#check @ZeroParadox.PerCarrier.orbitStab_all_iff_em
#check @ZeroParadox.covBy_Icc_eq_all_iff_em -- Statement: beside case 3, `CovBy.Icc_eq` is excluded middle
-- Statement: case 2, given unique choice into `Bool`, is weak excluded middle.
#check @ZeroParadox.fixedPointFree_all_iff_wem_of_uniqueChoice
#check @ZeroParadox.fixedPointFree_of_choiceFragment -- Statement: the choice fragment gives case 2
-- Statement: Kuratowski-finite heredity on every type is excluded middle.
#check @ZeroParadox.kfinHereditary_all_iff_em
-- Statement: a pointwise-decided subset of a Kuratowski-finite set is Kuratowski-finite.
#check @ZeroParadox.kfin_of_subset_decided
-- Statement: "the predicates generated by a step that only adds and by unions are linearly ordered by inclusion", for
-- every type and step, is excluded middle
-- (`ZeroParadox/Computability/SelfCopyPrice.lean`).
#check @ZeroParadox.SelfCopyPrice.closedTower_total_iff_em

-- Statement: CASE 14 (proved in `ZeroParadox/Computability/ArrivalRungs.lean`), not counted in
-- § IV: the ∀-closure of `Motion.arrives_of_forall_run` (`ArrivesClosure`) gives decidable bar
-- induction on the Baire spread.
#check @ZeroParadox.bid_of_arrivesClosure
-- Statement: restricted to binary branching, run-to-arrival is the decidable fan theorem.
#check @ZeroParadox.ftd_iff_arrivesBin
-- Statement: restricted to countable branching, it is decidable bar induction.
#check @ZeroParadox.bid_iff_arrivesEnum
-- Statement: the closure gives double-negated dependent choice on decidable-equality types.
#check @ZeroParadox.nnDC_of_arrivesClosure
-- Statement: under excluded middle, the closure is dependent choice on decidable-equality types.
#check @ZeroParadox.arrivesClosure_iff_dc_of_em
-- Reading: the landing, decidable bar induction, is not among the taboos named in
-- `ZeroParadox/Category/ChoiceCannotBe.md` § "Accidental versus essential", so § IV's premise is not
-- stated for it and case 14 is not counted there.

-- Statement: the continuity iff of `ZeroParadox/Information/CrossingTrials.lean` § IX, over
-- hand-built choice-free topologies, is uniform continuity for Boolean tests, `UCBool`
-- (`ZeroParadox/Category/ChoiceCantorTopology.lean`).
#check @ZeroParadox.cantorContinuousIffSupports_iff_ucBool
#check @ZeroParadox.ftd_of_cantorContinuousIffSupports -- Statement: that iff gives the decidable fan theorem
#check @ZeroParadox.ftd_iff_ucDecBarred -- Statement: `FTD` is uniform continuity for decidably barred tests (same file)

/-! ## § VII. Per-carrier calibrations — pointers

§ IV cases stated at ONE carrier, against an operator at that carrier, after the split of a decider; some rows range
over every carrier instead. Case 7's carrier
form is `machine_trichotomy_carrier_iff` (§ VI). Two kinds of counter-carrier are sorted in the long form: NOT SUFFICIENT, the expected operator holds and the case still
costs a taboo; NOT NECESSARY, the case holds outright and the operator would be a taboo. Proofs and footprints: `ZeroParadox/Category/ChoicePerCarrier.lean`; the table of
operators, the open items and the prior art: `ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations". -/

-- Statement: per proposition, `q ∨ ¬ q` is weak decidedness together with `¬¬`-stability.
#check @ZeroParadox.PerCarrier.dec_iff_weak_and_stable
-- Statement: per tape, the limited principle of omniscience is decided equality with ⊥ of `ℕ → Bool` plus Markov.
#check @ZeroParadox.PerCarrier.lpoAt_iff_decBot_and_mpAt
#check @ZeroParadox.PerCarrier.fpf_glue_iff -- Statement: case 2 at `Glue p` is `¬ p ∨ ¬¬ p`
-- Statement: case 2 at `Glue p` is apartness of the glued point from one of the two ends.
#check @ZeroParadox.PerCarrier.fpf_glue_iff_apart
#check @ZeroParadox.PerCarrier.fpf_of_isolated -- Statement: one isolated point and a distinct partner give case 2
#check @ZeroParadox.PerCarrier.fpf_propBool -- Statement: case 2 holds at `Prop × Bool`
-- Statement: decided equality on `Prop × Bool` gives excluded middle.
#check @ZeroParadox.PerCarrier.em_of_decEq_propBool
-- Statement: case 3 at one order is: a cover of its ⊥ gives a cover with a decided first interval.
#check @ZeroParadox.PerCarrier.cutPiece_carrier_iff
-- Statement: decided equality on the down-set of one cover of the order's ⊥ gives case 3.
#check @ZeroParadox.PerCarrier.cutPiece_of_decided_downset
-- Statement: case 3 at `Prop` is weak excluded middle together with `¬¬` of excluded middle.
#check @ZeroParadox.PerCarrier.cutPiece_prop_iff
-- Statement: case 4 at one carrier is a truncated decision of every predicate on it.
#check @ZeroParadox.PerCarrier.registeredDecidable_carrier_iff
#check @ZeroParadox.PerCarrier.registeredDecidable_bool_iff_em -- Statement: case 4 at `Bool` is excluded middle
#check @ZeroParadox.PerCarrier.selectedData_carrier_iff -- Statement: case 5 at one carrier is `SelectorAt`
-- Statement: case 5 at `(α → Prop) × Option α` gives a Zermelo choice function on `α`.
#check @ZeroParadox.PerCarrier.zermeloAt_of_selectedData_shift
-- Statement: case 6 at one graph is "has a member" decided at every node reached from the root.
#check @ZeroParadox.PerCarrier.loopDeadEnds_same_omegaLoop_carrier_iff
-- Statement: "has a member" decided at every node gives case 6.
#check @ZeroParadox.PerCarrier.loopDeadEnds_same_omegaLoop_of_decidedMember
#check @ZeroParadox.PerCarrier.unreach_same -- Statement: case 6 holds at `unreach q` for every `q`
-- Statement: "has a member" decided at every node of `unreach q` is `q ∨ ¬ q`.
#check @ZeroParadox.PerCarrier.decidedMember_unreach_iff
#check @ZeroParadox.PerCarrier.startBit_tape_iff -- Statement: case 8 (`exists_startBit_iff`) at a tape is Markov there
#check @ZeroParadox.PerCarrier.tapeIso_fires_at_iff -- Statement: the same for `tapeIso_fires_iff`
#check @ZeroParadox.PerCarrier.first_nonzero_at_iff -- Statement: the same for `exists_first_nonzero`
-- Statement: `shift_of_not_eventuallyConst` at the transformed tape `firedOdd r` is Markov at `r`.
#check @ZeroParadox.PerCarrier.shift_transform_iff
#check @ZeroParadox.PerCarrier.runCloseThree_of_dne_three -- Statement: `¬¬`-stable `Three α` gives case 9 at `α`
#check @ZeroParadox.PerCarrier.partialThird_of_runCloseThree -- Statement: case 9 at `α` gives `PartialThird α`
-- Statement: case 9 at `Bool ⊕ PLift q` is `¬¬ q → q`.
#check @ZeroParadox.PerCarrier.runCloseThree_sumPLift_iff
-- Statement: case 10 at one graph is `SoleSelf` `¬¬`-stable at each node, decided at each self-member.
#check @ZeroParadox.PerCarrier.flipLoops_flipLoops_carrier_iff
#check @ZeroParadox.PerCarrier.flipLoops_flipLoops_of_decidedSoleSelf -- Statement: decided `SoleSelf` gives case 10
-- Statement: "case 10 at a graph decides its self-loops", for every graph, is excluded middle (at `bothQ q`).
#check @ZeroParadox.PerCarrier.involution_imp_decidedLoops_iff_em
-- Statement: "decided self-loops give case 10", for every graph, is weak excluded middle.
#check @ZeroParadox.PerCarrier.decidedLoops_imp_involution_iff_wem
-- Statement: the exchange of `∅` and an inhabited `B` undoes itself at every subset iff excluded middle
-- (`ZeroParadox/Category/ShapeSwap.lean`).
#check @ZeroParadox.ShapeSwap.total_empty_iff_em
-- Statement: for `a ≠ b`, the exchange of `{a}` and `{b}` undoes itself at every subset iff equality with `a` and
-- with `b` is decided and weak excluded middle holds.
#check @ZeroParadox.ShapeSwap.total_singletons_iff
-- Statement: on a finite carrier, not accessible is `¬¬` a cycle below.
#check @ZeroParadox.PerCarrier.not_acc_iff_nn_cycleBelow
-- Statement: on a finite carrier, case 11 at one relation and point is `¬¬`-stability of a cycle below.
#check @ZeroParadox.PerCarrier.s11_iff_stable
-- Statement: case 12 at one carrier is a decided subsingleton test on admissible invariant sets.
#check @ZeroParadox.PerCarrier.d12_iff_decided_subsingleton
-- Statement: for one admissible map, case 12's conclusion holds iff both hold: equality with the fixed
-- point is decided; and either the carrier is a subsingleton or weak excluded middle holds.
#check @ZeroParadox.PerCarrier.d12At_iff
-- Statement: the same for any map with a fixed point and no other eventually periodic point.
#check @ZeroParadox.PerCarrier.d12At_iff_of_eventuallyPeriodic
-- Statement: `Option ℕ` has decided equality, and case 12 there is weak excluded middle.
#check @ZeroParadox.PerCarrier.optionNat_decEq_and_d12_iff_wem
-- Statement: under `⊥ ⋖ ⊤`, case 13's two-point conclusion is decided equality.
#check @ZeroParadox.PerCarrier.b13_iff_decEq
-- Statement: equality with ⊥ of `NN` is decided, and case 13 there is excluded middle.
#check @ZeroParadox.PerCarrier.nn_decEqBot_and_b13_iff_em
-- Statement: case 1 against the one-point order `Pt`, over every well-order on `Type`, is excluded middle.
#check @ZeroParadox.PerCarrier.comparablePt_iff_em
-- Statement: comparability of the decidable well-order `lpoRel c` with `Pt` decides `∃ n, c n = true`.
#check @ZeroParadox.PerCarrier.lpo_of_comparable
-- Statement: `descent_lands`'s conclusion at one partial order is: every orbit of a monotone deflationary
-- map reaches a fixed point.
#check @ZeroParadox.PerCarrier.descentAt_iff_orbitStab
-- Statement: on a well-founded carrier, that stopping step is Markov's principle along orbits.
#check @ZeroParadox.PerCarrier.orbitStab_iff_orbitMP
#check @ZeroParadox.PerCarrier.orbitStab_qcar_iff -- Statement: the stopping step on `QCar q` is `q`
-- Statement: "`¬¬`-stability of fixedness gives the stopping step", on every well-founded partial order on a
-- `Type`, is a restricted independence of premise (`IPNegStable`).
#check @ZeroParadox.PerCarrier.q2Principle_iff_ipNegStable
-- Statement: a decision of every proposition is excluded middle plus unique choice into `Bool`; prior
-- formalization, dbccpage/omega_codex: `ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations".
#check @ZeroParadox.PerCarrier.decAll_iff_em_and_ucBool
-- Statement: unique choice into `Bool` is `DecidedChoice` at every carrier.
#check @ZeroParadox.PerCarrier.ucBool_iff_decidedChoice_all
#check @ZeroParadox.PerCarrier.zermeloAt_bool_iff_cf -- Statement: a Zermelo choice function on `Bool` is the choice fragment

end ChoiceCannotBeIndex
