import ZeroParadox.Die
import ZeroParadox.Multihomed.BoundaryOrder
import ZeroParadox.Order.Snap
import ZeroParadox.Computability.GroundZero
import ZeroParadox.Valuation.FloorWitness
import ZeroParadox.Ordinal.Epsilon0LeastFP
import ZeroParadox.Ordinal.Gentzen
import ZeroParadox.Ordinal.Incompleteness
import ZeroParadox.Computability.Occurrence
import ZeroParadox.Valuation.PoleRegistration
import ZeroParadox.Valuation.PoleChartSelection
import Mathlib.Data.NNReal.Basic
import Mathlib.CategoryTheory.Category.Bipointed
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Group.End
import Mathlib.RingTheory.Valuation.PrimeMultiplicity
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.DenselyOrdered
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Seq.Computation
import Mathlib.CategoryTheory.Idempotents.Basic
import ZeroParadox.Ordinal.PricedInterface
import ZeroParadox.Valuation.RiemannSphere
import ZeroParadox.Category.BottomUndecidable
import ZeroParadox.Computability.Rice
import ZeroParadox.Settheory.Loeb
import ZeroParadox.Settheory.Curry
import ZeroParadox.Settheory.Tarski
import ZeroParadox.Settheory.FixedPointFork
import ZeroParadox.Settheory.ForkSchema
import ZeroParadox.Settheory.ForkDuality
import ZeroParadox.Category.LawvereTwoAdic
import ZeroParadox.Multihomed.HilbertDiagonal
import ZeroParadox.Order.UpAndOver
import ZeroParadox.Settheory.QuineHost
import ZeroParadox.Settheory.HypersetOrder
import ZeroParadox.Computability.SelfCopyReference
import ZeroParadox.Algebra.Wheel
import ZeroParadox.Algebra.WheelFrac
import ZeroParadox.Algebra.TwoZeros
import ZeroParadox.Algebra.WheelMotions
import ZeroParadox.Algebra.AdjoinedConverse
import ZeroParadox.Algebra.StepSettings
import ZeroParadox.Ordinal.SumIndecomposable
import ZeroParadox.Category.WellFoundedCoalgebra
import ZeroParadox.Category.ExcludedMiddleBridge
import ZeroParadox.Category.IgnoranceSeam
import ZeroParadox.Multihomed.InfoFunctor
import Mathlib.CategoryTheory.Category.Preorder
import ZeroParadox.Miniature
import ZeroParadox.Valuation.PoleCorners
import ZeroParadox.Computability.IterateComplexity
import ZeroParadox.Reals.MarkovSpectralGap
import ZeroParadox.Order.WellFoundedObstruct
import ZeroParadox.Valuation.PoleCornersBridge
import ZeroParadox.Category.DieNucleus
import ZeroParadox.Order.LeastFixedPoint
import ZeroParadox.Valuation.SemilatticeInstance
import ZeroParadox.Settheory.OntBridge
import ZeroParadox.Settheory.Model
import ZeroParadox.Settheory.APG
import ZeroParadox.Order.SeamSchema
import ZeroParadox.Information.CrossingTrials
import ZeroParadox.Order.DieJoints
import ZeroParadox.Information.SnapEpsilonZero
import ZeroParadox.Information.TapeHalting
import ZeroParadox.Information.PoleWithinEnsemble
import ZeroParadox.Valuation.DoublingAndTree
import ZeroParadox.Valuation.BranchingPerfect
import ZeroParadox.Order.DieBranches
import ZeroParadox.State.DieProjection
import ZeroParadox.State.QubitDie
import ZeroParadox.State.QubitInterference
import ZeroParadox.State.QubitMotion
import ZeroParadox.State.QubitSign
import ZeroParadox.State.QubitCHSH
import ZeroParadox.State.QubitLogic
import ZeroParadox.State.QubitMerminSquare
import ZeroParadox.State.FermiStepDie
import ZeroParadox.Order.MotionFlips
import ZeroParadox.Multihomed.TH3Die
import ZeroParadox.Multihomed.OrbitDie
import ZeroParadox.Multihomed.CollapseDie
import ZeroParadox.Multihomed.LimitMotion
import ZeroParadox.Multihomed.BendDie
import ZeroParadox.Multihomed.TwoAdicBend
import ZeroParadox.Multihomed.UnitMultiplierConj
import ZeroParadox.Multihomed.ContractingMultiplierConj
import ZeroParadox.Multihomed.TwoPrimes
import ZeroParadox.Multihomed.ThreeMotions
import ZeroParadox.Multihomed.ScaleTrades
import ZeroParadox.Multihomed.SlowOrbit
import ZeroParadox.Multihomed.CornerTwin
import ZeroParadox.Multihomed.CornerCentralizer
import ZeroParadox.Multihomed.MobiusOrder
import ZeroParadox.Multihomed.MobiusOrderPadic
import ZeroParadox.Multihomed.MobiusClasses
import ZeroParadox.Multihomed.Tumble
import ZeroParadox.Multihomed.TurnOrder
import ZeroParadox.Multihomed.PowerMap
import ZeroParadox.Multihomed.TwoSolenoids
import ZeroParadox.Multihomed.IterationCell
import ZeroParadox.Multihomed.WeylTwist
import ZeroParadox.Valuation.HenonTwo
import ZeroParadox.DieSameness
import ZeroParadox.Computability.GapDecoder
import ZeroParadox.Computability.OffsetReader
import ZeroParadox.Givens
import ZeroParadox.Information.Dial
import ZeroParadox.Order.AdjointTemplate
import ZeroParadox.Ordinal.CnfLogFibres
import ZeroParadox.Category.RoundingDie
import ZeroParadox.Order.DieAdjoinedSymmetry
import ZeroParadox.Computability.OmegaRole
import ZeroParadox.Information.AgreementPoint
import ZeroParadox.Order.HistoryTree
import ZeroParadox.Order.HistorySplit
import ZeroParadox.Order.HistoryAlphabet
import ZeroParadox.Order.HistoryTip
import ZeroParadox.Order.HistoryReverse
import ZeroParadox.Order.HistoryCode
import ZeroParadox.Computability.ArrivalRungs
import ZeroParadox.Order.AtlasDie
import ZeroParadox.Order.AtlasTower
import ZeroParadox.Category.ShapeSwap
import ZeroParadox.Information.ForgetConfirm

set_option maxHeartbeats 400000

/-!
# Machine-checked characterization index of the die — its premises, with members and non-members

`#check` lines plus anonymous `example`s; every gloss is `Statement:` or `Reading:`. The premise
set is a starting place: each premise is its own item, no combination is claimed final, and no
carrier is claimed to be the only one meeting them. Definitions: `ZeroParadox/Die.lean`.

## Engineer's Take

We need to collect every premise that we have on the die and test each of them. The premise of
the die is shared unification between different branches of mathematics. Content that could
filter here is more aptly applied in one of the other areas, bottom cannot be, snap cannot be,
and so on. The die should be a unification of the other cannot be files at a meta level, at least
in part. Face level data stays within the other cannot be files, and only the meta objects make
it to the die definition. I think up and over versus the die are the same thing in a real way.
Calling the cannot be under the die just gives us flexibility if other rules turn up.

---
-/

section DieCannotBeIndex

universe u

/-! ### § 0. The signature is a record -/
#check @ZeroParadox.Motion                     -- Statement: a partial map `up` whose values are landings, and a relation `step`
-- Statement: every type, in every universe, carries a motion (identity UP, empty step), so membership
-- is uninformative; the premises below carry the content.
example (α : Type u) : Nonempty (ZeroParadox.Motion α) :=
  ⟨ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun _ _ => False)⟩
#check @IsIdempotentElem                       -- Statement: Mathlib, `a * a = a`
-- Statement: on `Function.End α` (composition), a total map is an idempotent element iff `f (f x) = f x`.
example {α : Type} (f : α → α) : IsIdempotentElem (show Function.End α from f) ↔ ∀ x, f (f x) = f x :=
  ⟨fun h x => congrFun h x, fun h => funext h⟩
#check @PFun                                    -- Statement: Mathlib, partial functions `α →. β`

/-! ### § I. The switches -/
-- Reading (cited, not claimed): UP beside OVER has the shape of rewriting logic's split of equations
-- from rules. "One step, then UP" from a landing is the canonical transition system (Meseguer,
-- "Generalized Rewrite Theories and Coherence Completion", Rewriting Logic and Its Applications, LNCS,
-- 2018, pp. 164–183, doi 10.1007/978-3-319-99840-4_10, record checked at Crossref 2026-10-18; Def. 8,
-- p. 10 of the 28-page copy read, which prints no venue and is not the LNCS pagination) and the relation of
-- R. Diaconescu, "Non-Deterministic Algebraic Rewriting as Adjunction", arXiv:2204.12133, Defs.
-- 11–12, so Loop and Climb are properties of one canonical edge. Delta: in Meseguer UP is total, the
-- normal form modulo the axioms B of a convergent equation system; in R. Diaconescu (Def. 11) it is a
-- total homomorphism into a subset it fixes, with equations only in his Examples 8–9. Meseguer requires
-- coherence (p. 11, with Theorem 4) for the canonical system to be faithful to the rules; the
-- counterpart condition in R. Diaconescu is β-coherence (Def. 12, a hypothesis of his Props. 5.1 and 5.5), to which he says
-- the Maude literature's coherence conditions bear "some similarity" while playing "a different role"
-- (p. 26). Neither is imposed here. No counterpart of the switches was located in these two sources
-- as of 2026-10-18 (UP is total in both; their text, searched for "partial", "loop" and "cycle", has
-- no hit bearing on a switch); the dated search for the pair is in `LEAN_CUSTOM_REGISTRY.md`. The
-- loop/climb split has a standard name on transitions: within a corner, labelling each point by its
-- UP value, a loop step is a stutter step (Sharma, arXiv:1210.0408, Def. 5, p. 4: "Transition
-- s → s′ ... is a stutter step if L(s) = L(s′)"), and a climb step is one that is not; UP is
-- partial here, where a Kripke labelling is total. Sharma is cited as a locator for the term, not
-- as its origin; no source for its origin was read. Located 2026-10-31 by theoremsearch only,
-- three phrasings varied by axis, verbatim: "a rewrite step from a normal form followed by
-- normalization returns to the same normal form or reaches a different one" (rewriting
-- vocabulary); "after one rule application and renormalization the normal form never returns to the
-- original normal form" (polarity: the wording if the split were refused); "stuttering steps versus
-- visible steps of a transition system on equivalence classes of states" (concurrency vocabulary);
-- the third returned Sharma's definition, retrieved and read at the page cited. No web search is
-- recorded.
-- Reading: the adjoined-points switch is a CHOICE OF CARRIER: `Option σ` adjoins one point and
-- `Option (Option σ)` two (the `TriStep` example below). `Pointed` and `Bipointed` carry
-- distinguished points, not adjoined ones, and `Bipointed`'s two may coincide.
#check @Pointed                                 -- Statement: Mathlib, a type with one distinguished point
#check @Bipointed                               -- Statement: Mathlib, a type with two distinguished points, possibly equal
#check @Fintype.card_option                     -- Statement: Mathlib, `card (Option α) = card α + 1`
-- Statement: `TriStep σ` is `σ` with two adjoined points.
example (σ : Type) : ZeroParadox.TriStep σ ≃ Option (Option σ) where
  toFun t := match t with
    | .halted => none
    | .idle => some none
    | .step s => some (some s)
  invFun o := match o with
    | none => .halted
    | some none => .idle
    | some (some s) => .step s
  left_inv t := by cases t <;> rfl
  right_inv o := by rcases o with _ | _ | s <;> rfl
#check @WithBot.none_eq_bot                      -- Statement: Mathlib, `none` is ⊥ of `WithBot σ`
#check @WithTop.none_eq_top                      -- Statement: Mathlib, `none` is ⊤ of `WithTop σ`
-- Reading: one adjoined point, ⊥ in the `WithBot` order on `Option σ` and ⊤ in the `WithTop` order, by
-- definition and for every motion on `Option σ`; what depends on the order chosen is polarity and the
-- order route to a trap set (§ XVIII).
#check @ZeroParadox.isBot_and_isTop_iff          -- Statement: in a partial order, `x` is least and greatest iff every point is `x`
#check @ZeroParadox.withBot_bot_isBot_and_isTop_iff -- Statement: ⊥ of `WithBot σ` is also greatest iff `σ` is empty
#check @ZeroParadox.withTop_top_isBot_and_isTop_iff -- Statement: ⊤ of `WithTop σ` is also least iff `σ` is empty
#check @ZeroParadox.inter_subset_of_mem_lowerBounds_upperBounds -- Statement: in a partial order, if `a` is a lower bound of `A` and an upper bound of `B`, every point of `A ∩ B` is `a`
#check @Set.subsingleton_of_isLUB_le_isGLB       -- Statement: Mathlib, a greatest lower bound `a` and a least upper bound `b ≤ a` of one set make it a subsingleton
#check @lowerBounds_le_upperBounds_of_nonempty_inter -- Statement: Mathlib, if `s ∩ s'` is nonempty, a lower bound `a` of `s` and an upper bound `b` of `s'` satisfy `a ≤ b`
#check @ZeroParadox.epsilon0_faces_disjoint      -- Statement: no tower stage is fixed by `α ↦ ω^α`, ε₀ is not a stage, and neither set is a subsingleton
-- Reading: INVARIANT under the order dual, which exchanges lower and upper bounds and keeps `A ∩ B`.
-- One set least and greatest, or least and least upper bound, collapses to a point; two sets collapse
-- only on their overlap. ε₀'s two faces (`epsilon0_min_eq_max`) sit on disjoint sets, so nothing
-- collapses there.
#check @ZeroParadox.eq_of_antitone_involutive_isBot -- Statement: in a partial order, an antitone involution fixing a least point leaves one point
#check @ZeroParadox.eq_of_antitone_involutive_isTop -- Statement: the same at a greatest point; CONTROLS on `Bool` in the home file (`not`, `id`)
-- Reading (cited, not claimed): an antitone involution sends a least point to a greatest one
-- (Clavier, Guo, Paycha and Zhang, SIGMA 17 (2021) 027, Lemma 4.11, pp. 11-12); the unordered
-- sibling is `fixed_pole_forces_collapse` (`ZeroParadox/Algebra/WheelFrac.lean`).
-- Statement: two adjoined points give, on any `σ`, a ⊥ and a ⊤ that differ: in `WithBot (WithTop σ)`
-- the outer `none` and `some none`.
example (σ : Type) [LE σ] :
    IsBot (⊥ : WithBot (WithTop σ)) ∧ IsTop (⊤ : WithBot (WithTop σ)) ∧
      (⊥ : WithBot (WithTop σ)) ≠ ⊤ ∧
      (⊥ : WithBot (WithTop σ)) = (none : Option (Option σ)) ∧
      (⊤ : WithBot (WithTop σ)) = (some none : Option (Option σ)) :=
  ⟨fun _ => bot_le, fun _ => le_top, WithBot.bot_ne_coe, rfl, rfl⟩
-- Statement: CONTROL: one adjoined point to ℤ gives one end only: `WithBot ℤ` has no greatest point.
example : ¬ ∃ t : WithBot ℤ, IsTop t := by
  rintro ⟨t, ht⟩
  induction t using WithBot.recBotCoe with
  | bot => exact WithBot.not_coe_le_bot 0 (ht 0)
  | coe a => exact absurd (WithBot.coe_le_coe.1 (ht ((a + 1 : ℤ) : WithBot ℤ))) (by omega)
-- One adjoined point, free or pinned (`ZeroParadox/Order/DieAdjoinedSymmetry.lean`):
#check @ZeroParadox.perm_option_moves_none_iff   -- Statement: some permutation of `Option α` moves `none` iff `α` is inhabited
#check @ZeroParadox.perm_option_fixes_none_iff   -- Statement: a permutation of `Option α` fixes `none` iff it is `Equiv.optionCongr e`, `e` a permutation of `α`
#check @ZeroParadox.withBot_orderIso_fixes_bot   -- Statement: every order automorphism of `WithBot α` fixes ⊥ of `WithBot α`
#check @ZeroParadox.withTop_orderIso_fixes_top   -- Statement: every order automorphism of `WithTop α` fixes ⊤ of `WithTop α`
#check @ZeroParadox.adjoinedSource_sym_iff       -- Statement: when `none` steps to every other point and nothing else steps, the symmetries are the permutations fixing `none`
#check @ZeroParadox.adjoinedHub_sym_iff          -- Statement: with two distinct points in `α`, the same for the undirected star at `none`; `Option Unit` is the CONTROL where it fails
#check @ZeroParadox.perm_option_zmod2_fixes_none_iff -- Statement: on `Option (ZMod 2)`, the permutations fixing `none` are the translations `z ↦ z + d`
#check @ZeroParadox.treeIso_fixes_root           -- Statement: every automorphism of the rooted 2-adic tree fixes its root
-- A ring `R` with a new zero adjoined, one step adding any element of `R` (`ZeroParadox/Algebra/TwoZeros.lean`;
-- a known construction, credits in `ZeroParadox/Algebra/TwoZeros.md`):
#check @ZeroParadox.TwoZeros.nonDegenerateAt_iff      -- Statement: `NonDegenerateAt` holds at the new zero and at no other point; on `R` alone, nowhere (an `example` there)
#check @ZeroParadox.TwoZeros.not_step_zero            -- Statement: no point steps to the new zero, itself included; it does step away (`leavesAt_zero`)
#check @ZeroParadox.TwoZeros.zero_add_add_neg         -- Statement: from the new zero, adding `a` and then `-a` gives the old zero; the two differ (`WithZero.coe_ne_zero`)
#check @ZeroParadox.TwoZeros.not_reentered_iff_adjoined -- Statement: in an `AddZeroClass` (associativity is not assumed), no `a ≠ 0` has `a + b = 0` for some `b`, iff it is `WithZero` of its nonzero elements; both directions
#check @ZeroParadox.TwoZeros.same_start               -- Statement: from one group, the zero of the quotient by `H` is entered again by adding iff `H` is not the whole group, and the new zero of `WithZero` never is; CONTROLS (two `example`s there): a quotient's zero never entered again, and an added zero entered again
#check @ZeroParadox.TwoZeros.selfOnlyAt_mul           -- Statement: CONTROL: under multiplying by an element of `R`, both zeros step only to themselves
#check @ZeroParadox.TwoZeros.nhdsNE_zero_eq_bot       -- Statement: with a Hausdorff topology in which adding the old zero is continuous at the new one, the new zero is isolated; for any map moving one point and fixing the rest, `continuousAt_iff_nhdsNE_eq_bot`
-- Reading: CARRIER. How many points are adjoined and whether an adjoined point is pinned are two
-- coordinates, not one. On `Option (Fin 2)`, one adjoined point throughout, the symmetry count is 6
-- with no relation, 2 under a relation that pins `none`, 1 under the order of `WithBot (Fin 2)` (the
-- counts in the home file § IV). A pinned adjoined point leaves exactly the symmetries of `Fin 2`
-- (`perm_option_fixes_none_iff`), the count with none adjoined: a pinned point adds no symmetry and a
-- free one adds four. On four points (`TriStep (Fin 2)`'s carrier) the undirected star at `none` has
-- 6 symmetries, all permutations of the other three, and ⊥ with ⊤ adjoined over two incomparable
-- points has 2. Read beside the rooted 2-adic tree, whose root every automorphism fixes
-- (`treeIso_fixes_root`) and whose root has two neighbours (`root_adj_iff`,
-- `ZeroParadox/Valuation/BoundaryGap.lean`): its symmetry at the root is the pinned case. That the
-- unrooted tree's vertex is the free case on the same carrier, and that this one switch is what the
-- corpus's other 2-versus-3 splits share, is not claimed here.
-- The condition "`a + b = p` only if `a = p` or `b = p`" at a point `p` (`ZeroParadox/Ordinal/SumIndecomposable.lean`):
#check @ZeroParadox.SumIndecomposable.zero_iff_not_reentered -- Statement: at the identity `0` of an `AddZeroClass` it holds iff `0` is not entered again by adding; it fails at 0 of ℤ (an `example` there)
#check @ZeroParadox.SumIndecomposable.withTop_ordinal_iff -- Statement: in `WithTop Ordinal` it holds exactly at 0, the powers of ω, and ⊤ of `WithTop Ordinal`
-- Reading: CARRIER. An end approached from one side and not reached there is a cut point of this
-- shape: a joint from below, a dual joint from above (`ZeroParadox/Order/DieJoints.lean`). If an end
-- is adjoined as the limit of the finite stages, it is a joint with the stages as its lower side: ⊤ of `ℕ∞`
-- (`enat_top_isJoint`), NInf's `∞` (`NInf.infty_isJoint`); more generally every occupant of `PinnedLimit`
-- in a partial order is a joint (`PinnedLimit.isJoint`), ε₀ among them, which is neither end of `Ordinal`.
-- ⊥ of a well-founded linear order, ⊥ of `Ordinal` among them, is neither (`not_isJoint_of_isBot`,
-- `not_isDualJoint_of_wellFoundedLT`). "Joint" here names the order shape only (in a linear order,
-- Mathlib's successor limit at the canonical cut); it is not claimed to be the joint of
-- Tim's 2026-10-22 read below.
#check @ZeroParadox.IsCutPoint                   -- Statement: `A` lies below `B`, and `x` is the least upper bound of `A` and the greatest lower bound of `B`
#check @ZeroParadox.IsJoint                      -- Statement: a cut point of `(A, B)` lying in `B`, with `A` nonempty and without a greatest element
#check @ZeroParadox.IsDualJoint                  -- Statement: a cut point of `(A, B)` lying in `A`, with `B` nonempty and without a least element
#check @ZeroParadox.isJoint_toDual_iff           -- Statement: a joint of `(B, A)` in `αᵒᵈ` iff a dual joint of `(A, B)` in `α`; both directions
#check @ZeroParadox.isDualJoint_toDual_iff       -- Statement: a dual joint of `(B, A)` in `αᵒᵈ` iff a joint of `(A, B)` in `α`; both directions
#check @ZeroParadox.not_isJoint_of_isBot         -- Statement: if `x` is least in a preorder, then `x` is a joint of no `(A, B)`
#check @ZeroParadox.not_isDualJoint_of_isTop     -- Statement: if `x` is greatest in a preorder, then `x` is a dual joint of no `(A, B)`
#check @ZeroParadox.not_isDualJoint_of_wellFoundedLT -- Statement: if a linear order is well-founded, then nothing in it is a dual joint; `Ordinal` is an instance, and the `Finset Bool` CONTROL in the home file makes linearity a premise
#check @ZeroParadox.ennreal_top_isJoint          -- Statement: ⊤ of `ℝ≥0∞` is a joint of (the finite values, `{⊤}`)
#check @ZeroParadox.ennreal_zero_isDualJoint     -- Statement: 0 of `ℝ≥0∞` is a dual joint of (`{0}`, the positive values); as ⊥ of `ℝ≥0∞` it is a joint of no `(A, B)` (`not_isJoint_of_isBot`)
#check @ZeroParadox.ennreal_inv_exchanges        -- Statement: on `ℝ≥0∞`, `x ↦ x⁻¹` reverses the order, sends ⊤ to 0 and 0 to ⊤, and `x⁻¹` is positive iff `x ≠ ⊤`
#check @ZeroParadox.isJoint_image_of_isDualJoint -- Statement: if `f` is onto and `f a ≤ f b ↔ b ≤ a`, then `f` sends a dual joint `x` of `(A, B)` to a joint `f x` of `(f '' B, f '' A)`
#check @ZeroParadox.isDualJoint_image_of_isJoint -- Statement: under the same hypotheses, a joint `x` of `(A, B)` goes to a dual joint `f x` of `(f '' B, f '' A)`
#check @ZeroParadox.q2Val_zero_isJoint           -- Statement: `q2Val` reverses the norm order on ℤ_[2], ℤ_[2]'s 0 has least norm, and its `q2Val`, ⊤ of `ℕ∞`, is a joint of (the finite values, `{⊤}`)
-- Reading: INVERSION, no identity: 0 and ⊤ of `ℝ≥0∞` are two points (`ENNReal.zero_ne_top`) that
-- `x ↦ x⁻¹` exchanges. At ℤ_[2]'s 0 only the valuation side is a joint here: ℤ_[2] carries no order
-- instance, so the norm side is stated as least norm, not as a dual joint.
#check @ZeroParadox.Motion.UpTotal            -- Statement: UP switch at total: `up` defined everywhere
-- Statement: member and non-member: `ofTotal`; and UP undefined everywhere.
#check @ZeroParadox.Motion.ofTotal_upTotal
example : ∃ M : ZeroParadox.Motion ℕ, (∀ x, M.up x = Part.none) ∧ ¬ M.UpTotal :=
  ⟨⟨fun _ => Part.none, fun _ _ h => absurd h (Part.notMem_none _), fun _ _ => False⟩,
    fun _ => rfl, fun h => h 0⟩
#check @ZeroParadox.Motion.Climb                -- Statement: loop/climb switch at climb
#check @ZeroParadox.Motion.Loop                 -- Statement: loop/climb switch at loop
-- Statement: CLIMB member: on ℕ, UP rounds up to even, OVER adds one; from the landing 0, step to 1, UP to 2.
example : ∃ M : ZeroParadox.Motion ℕ, (∀ n, M.up n = Part.some (n + n % 2)) ∧
    (∀ a b, M.step a b ↔ b = a + 1) ∧ M.UpTotal ∧ M.Climb :=
  ⟨ZeroParadox.Motion.ofTotal (fun n => n + n % 2)
      (fun n => show (n + n % 2) + (n + n % 2) % 2 = n + n % 2 by omega) (fun a b => b = a + 1),
    fun _ => rfl, fun _ _ => Iff.rfl, ZeroParadox.Motion.ofTotal_upTotal _ _ _,
    ⟨0, 1, 2, Part.mem_some_iff.2 (by decide), rfl, Part.mem_some_iff.2 (by decide),
      by decide, by decide⟩⟩
-- Statement: LOOP member, and CLIMB non-member: on `Bool`, UP constant `true`, OVER `≠`; no motion on
-- `Bool` climbs.
example : ∃ M : ZeroParadox.Motion Bool, (∀ x, M.up x = Part.some true) ∧ (∀ a b, M.step a b ↔ a ≠ b) ∧
    M.Loop :=
  ⟨ZeroParadox.Motion.ofTotal (fun _ => true) (fun _ => rfl) (fun a b => a ≠ b), fun _ => rfl,
    fun _ _ => Iff.rfl, ⟨true, false, Part.mem_some_iff.2 rfl, (Bool.false_ne_true).symm,
      Bool.false_ne_true, Part.mem_some_iff.2 rfl⟩⟩
example : ∀ M : ZeroParadox.Motion Bool, ¬ M.Climb := fun M h => by
  obtain ⟨y, b, z, h1, h2, h3⟩ := M.climb_three h
  revert h1 h2 h3; cases y <;> cases b <;> cases z <;> decide
-- Statement: so the converse of `climb_corner` fails: that `Bool` motion fires the corner and does
-- not climb.
example : ∃ M : ZeroParadox.Motion Bool, M.Corner ∧ ¬ M.Climb :=
  ⟨ZeroParadox.Motion.ofTotal (fun _ => true) (fun _ => rfl) (fun a b => a ≠ b),
    ZeroParadox.Motion.loop_corner _ ⟨true, false, Part.mem_some_iff.2 rfl, Bool.false_ne_true.symm,
      Bool.false_ne_true, Part.mem_some_iff.2 rfl⟩,
    fun h => by
      obtain ⟨y, b, z, h1, h2, h3⟩ := ZeroParadox.Motion.climb_three _ h
      revert h1 h2 h3; cases y <;> cases b <;> cases z <;> decide⟩
-- Statement: LOOP non-member: the identity UP with any step never loops.
example {α : Type} (s : α → α → Prop) : ¬ (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).Loop :=
  fun ⟨_, _, _, _, hby, hyb⟩ => hby (Part.mem_some_iff.1 hyb).symm
#check @ZeroParadox.Motion.climb_three          -- Statement: a climb gives three distinct points
-- Statement: the two switch values are not exclusive: on `Fin 4`, UP `1 ↦ 0`, `2 ↦ 3`, OVER `0 → 1`,
-- `0 → 2`; from the landing 0 one step loops back, the other climbs.
example : ∃ M : ZeroParadox.Motion (Fin 4),
    (∀ x, M.up x = Part.some (if x = 1 then 0 else if x = 2 then 3 else x)) ∧
    (∀ a b, M.step a b ↔ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)) ∧ M.Loop ∧ M.Climb :=
  ⟨ZeroParadox.Motion.ofTotal (fun x : Fin 4 => if x = 1 then 0 else if x = 2 then 3 else x)
      (by decide) (fun a b => (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)),
    fun _ => rfl, fun _ _ => Iff.rfl,
    ⟨0, 1, Part.mem_some_iff.2 (by decide), Or.inl ⟨rfl, rfl⟩, by decide,
      Part.mem_some_iff.2 (by decide)⟩,
    ⟨0, 2, 3, Part.mem_some_iff.2 (by decide), Or.inr ⟨rfl, rfl⟩, Part.mem_some_iff.2 (by decide),
      by decide, by decide⟩⟩
#check @ZeroParadox.Motion.corner_iff_crossing  -- Statement: the corner fires iff a landing steps to a non-landing `b` with `up b` defined; both directions
#check @ZeroParadox.Motion.corner_iff_loop_or_climb -- Statement: with decidable equality, the corner fires iff the motion loops or climbs; both directions
#check @ZeroParadox.Motion.corner_iff_loop_or_climb_classical -- Statement: the same with no binder, proved with `classical`
#check @ZeroParadox.Motion.not_not_loop_or_climb_of_corner -- Statement: with no binder, a corner gives `¬¬ (Loop ∨ Climb)`
#check @ZeroParadox.Motion.em_of_corner_loop_or_climb -- Statement: if a corner gives a loop or a climb on every motion on every `β : Type`, excluded middle holds (`[propext]`); so a choice-free proof of the binder-free twin's forward direction at `Type` would be a choice-free proof of excluded middle (ESSENTIAL on the premise of `ZeroParadox/Category/ChoiceCannotBe.lean` § IV)
#check @ZeroParadox.Motion.em_of_dne_corner     -- Statement: if `¬¬ Corner → Corner` on every motion on `Bool`, excluded middle holds (`[propext]`); one way
#check @ZeroParadox.Motion.corner_of_not_not_classical -- Statement: `¬¬ Corner → Corner` on every motion, proved with `classical`
-- Statement: `¬¬ Corner → Corner` on every motion on `Bool` and excluded middle are inter-derivable;
-- both directions.
example : (∀ M : ZeroParadox.Motion Bool, ¬¬ M.Corner → M.Corner) ↔ ZeroParadox.ExcludedMiddle :=
  ⟨ZeroParadox.Motion.em_of_dne_corner, fun hem M h => (hem M.Corner).resolve_right h⟩
#check @ZeroParadox.UpAndOver.toMotion_climb   -- Statement: the die motion of an `UpAndOver` (UP its closure, OVER the covers) climbs
#check @ZeroParadox.UpAndOver.toMotion_not_loop -- Statement: and does not loop, its legs agreeing (`toMotion_agree`, `not_loop_of_agree`)
#check @ZeroParadox.UpAndOver.toMotion_ne_of_loop -- Statement: so a motion that loops is the die motion of no `UpAndOver`
-- Reading (Tim, 2026-10-22, verbatim): "I do think that that shape can represent a self loop which by
-- definition isn't landing somewhere new correct? That we have a "joint/L/J/boundary/etc" being crossed
-- is what makes it important I think. If that's the case, that needs to be a legal way of representing it."
-- Statement: the corner fires iff a landing steps to a non-landing at which UP is defined
-- (`corner_iff_crossing`); with decidable equality, iff the motion loops or climbs
-- (`corner_iff_loop_or_climb`), not exclusively (`Fin 4` above). In a partial order agreeing legs give
-- no loop (`not_loop_of_agree`), and the legs of `UpAndOver.toMotion`, whose OVER is every cover of the
-- carrier (one chosen wiring, § XIX `cover_overs_differ`), agree (`toMotion_agree`), so that motion climbs
-- and never loops (`toMotion_climb`, `toMotion_not_loop`). `phaseBelowCoverMotion` climbs
-- (§ XXIII). On the ℕ∞ model both wirings below loop: wiring one (UP the join with `c`, OVER the
-- scale step) if `c ≠ ⊤` of `ℕ∞`; wiring two (UP constant ⊤ of `ℕ∞`, OVER the join step) loops,
-- and the loop owes nothing specific to the join: with UP constant ⊤ the always-true step loops too
-- (the last CONTROL of this group, after the crossing-with-no-switch `example`). In each wiring, in
-- ℕ∞'s own order and in ZP-A's induced order alike, one leg raises and the other lowers (the
-- `example` after them).
-- Reading: by the ruling above both kinds are legal up-and-over shapes, and the crossing of the joint
-- is OVER leaving the set of landings and UP returning to a landing (the `Statement:` above). Tim's
-- read, 2026-10-22, verbatim: "My gut reaction is that the joint might fill both of those rolls.. you
-- have plenty of cases where we have overlap". Both ℕ∞ wirings also switch order between the legs, with
-- opposite assignments: in wiring one UP raises in ZP-A's induced order and OVER in ℕ∞'s own, in wiring
-- two UP raises in ℕ∞'s own and OVER in the induced order (the `example` after the wirings). On ℕ∞,
-- legs that oppose in one order switch order, since the induced order is ℕ∞'s own order reversed (the
-- `example` after that one, per leg: raising in the induced order iff lowering in ℕ∞'s own). A switch
-- occurs with no corner (the `CONTROL` after that one), so these examples do not show the switch BEING
-- the crossing; that the joint might fill both roles stays Tim's read. Not claimed here: that the two
-- roles coincide in general. And not every crossing is a switch of order: the die motion of any
-- `UpAndOver` fires the corner while its legs agree and oppose in neither the carrier's order nor its
-- dual (the `example` after that CONTROL), and `UpAndOver` is inhabited (`ordinalUpAndOver`, § V).
-- That inhabitant's carrier, `Ordinal.{u}`, lives in `Type (u+1)`, outside the `{α : Type}` the
-- `example` binds; at `Type` itself, `MemGraph.nonempty_upAndOver_hset2` (§ V) gives an inhabitant
-- on `(HSet 2)ᵒᵈ` (the `example` after the crossing-with-no-switch one).
-- Reading: Q1: in the second wiring the loop's landing is the pole, ⊤ of `ℕ∞` (⊥ of the ZP order), which
-- steps off the landings and is sent back to itself. Q2: run backwards (`reverse`, which keeps UP), a
-- loop is a point `b ≠ y` from which OVER and UP both reach the landing `y`, and a climb one from which
-- they reach two different points (the two examples after the ℕ∞ ones).
-- Statement: LOOP, wiring one, on the ℕ∞ model (`ZeroParadox/Settheory/Model.lean`: join `min`, scale
-- `+ 1`): UP join with `c`, OVER the scale step. If `c ≠ ⊤` of `ℕ∞`, the motion loops (`Loop`; the
-- proof's landing is `c`), does not climb, and is the die motion of no `UpAndOver ℕ∞`.
example (c : ℕ∞) (hc : c ≠ ⊤) :
    let M := ZeroParadox.Motion.ofTotal (fun x : ℕ∞ => ZeroParadox.ZPSemilattice.join x c)
      (fun x => show min (min x c) c = min x c by rw [min_assoc, min_self])
      (fun a b => b = ZeroParadox.ValuationStructure.scale a)
    M.Loop ∧ ¬ M.Climb ∧ ∀ U : ZeroParadox.UpAndOver ℕ∞, U.toMotion ≠ M := by
  intro M
  have hl : M.Loop := by
    refine ⟨c, c + 1, Part.mem_some_iff.2 (min_self c).symm, rfl,
      ((ENat.lt_add_one_iff hc).2 le_rfl).ne', ?_⟩
    show c ∈ Part.some (min (c + 1) c)
    rw [Part.mem_some_iff, min_eq_right le_self_add]
  refine ⟨hl, ?_, fun U => U.toMotion_ne_of_loop hl⟩
  rintro ⟨y, b, z, hy, hs, hz, hzb, hzy⟩
  have hy' : y ≤ c := min_eq_left_iff.1 (Part.mem_some_iff.1 hy).symm
  have hs' : b = y + 1 := hs
  have hz' : z = min b c := Part.mem_some_iff.1 hz
  rw [hs'] at hz' hzb
  rcases min_choice (y + 1) c with h | h
  · exact hzb (hz'.trans h)
  · rw [h] at hz'
    rw [hz'] at hzb hzy
    have hle : c ≤ y + 1 := h ▸ min_le_left _ _
    by_cases hyt : y = ⊤
    · exact hzy ((top_le_iff.1 (hyt ▸ hy')).trans hyt.symm)
    · exact hzy (le_antisymm ((ENat.lt_add_one_iff hyt).1 (lt_of_le_of_ne hle hzb)) hy')
-- Statement: LOOP, wiring two: UP the constant map to ⊤ of `ℕ∞` (the scale's unique fixed point,
-- `natInf_scale_unique_fp`), OVER the join step `a → join a z`; the motion loops at ⊤ of `ℕ∞` and does
-- not climb.
example :
    let M := ZeroParadox.Motion.ofTotal (fun _ : ℕ∞ => (⊤ : ℕ∞)) (fun _ => rfl)
      (fun a b => ∃ z, b = ZeroParadox.ZPSemilattice.join a z)
    M.Loop ∧ ¬ M.Climb := by
  intro M
  refine ⟨⟨⊤, 0, Part.mem_some _, ⟨0, (ZeroParadox.ZPSemilattice.bot_join (0 : ℕ∞)).symm⟩, by simp,
    Part.mem_some _⟩, ?_⟩
  rintro ⟨y, b, z, hy, -, hz, -, hzy⟩
  exact hzy ((Part.mem_some_iff.1 hz).trans (Part.mem_some_iff.1 hy).symm)
-- Statement: the legs of the two wirings in ℕ∞'s own order and in ZP-A's induced order (the reverse of
-- it, `ZeroParadox/Settheory/Model.lean`): wiring one opposes in ℕ∞'s own order (UP lowers, OVER
-- raises), and in the induced order UP raises and OVER lowers; wiring two has UP raising and OVER
-- lowering in ℕ∞'s own order, and opposes in the induced order.
example (c : ℕ∞) :
    let M := ZeroParadox.Motion.ofTotal (fun x : ℕ∞ => ZeroParadox.ZPSemilattice.join x c)
      (fun x => show min (min x c) c = min x c by rw [min_assoc, min_self])
      (fun a b => b = ZeroParadox.ValuationStructure.scale a)
    let N := ZeroParadox.Motion.ofTotal (fun _ : ℕ∞ => (⊤ : ℕ∞)) (fun _ => rfl)
      (fun a b => ∃ z, b = ZeroParadox.ZPSemilattice.join a z)
    (M.Oppose ∧ @ZeroParadox.Motion.UpRaises ℕ∞ M (ZeroParadox.zpSemilatticeSup ℕ∞).toLE ∧
      @ZeroParadox.Motion.StepLowers ℕ∞ M (ZeroParadox.zpSemilatticeSup ℕ∞).toLE) ∧
    (N.UpRaises ∧ N.StepLowers ∧ @ZeroParadox.Motion.Oppose ℕ∞ N (ZeroParadox.zpSemilatticeSup ℕ∞).toLE) := by
  intro M N
  refine ⟨⟨⟨fun x y h => ?_, fun a b h => ?_⟩, fun x y h => ?_, fun a b h => ?_⟩,
    fun x y h => ?_, fun a b ⟨z, h⟩ => ?_, fun x y h => ?_, fun a b ⟨z, h⟩ => ?_⟩
  · rw [Part.mem_some_iff.1 h]; exact min_le_left x c
  · rw [(h : b = a + 1)]; exact le_self_add
  · rw [Part.mem_some_iff.1 h]
    show min x (min x c) = min x c
    rw [← min_assoc, min_self]
  · rw [(h : b = a + 1)]
    show min (a + 1) a = a
    exact min_eq_right le_self_add
  · rw [Part.mem_some_iff.1 h]; exact le_top
  · rw [h]; exact min_le_left a z
  · rw [Part.mem_some_iff.1 h]
    show min ⊤ x = x
    exact min_eq_right le_top
  · rw [h]
    show min a (min a z) = min a z
    rw [← min_assoc, min_self]
-- Statement: on `ℕ∞`, for every motion, UP raises in ZP-A's induced order iff it lowers in ℕ∞'s own, and
-- likewise OVER; both directions.
example (M : ZeroParadox.Motion ℕ∞) :
    (@ZeroParadox.Motion.UpRaises ℕ∞ M (ZeroParadox.zpSemilatticeSup ℕ∞).toLE ↔ M.UpLowers) ∧
    (@ZeroParadox.Motion.StepRaises ℕ∞ M (ZeroParadox.zpSemilatticeSup ℕ∞).toLE ↔ M.StepLowers) :=
  have h : ∀ x y : ℕ∞, (ZeroParadox.zpSemilatticeSup ℕ∞).toLE.le x y ↔ y ≤ x :=
    fun x y => show min x y = y ↔ y ≤ x from min_eq_right_iff
  ⟨forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => h x y,
    forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => h x y⟩
-- Statement: CONTROL: on `ℕ∞`, UP the join with 1 (`x ↦ min x 1`), OVER the scale step from 0 only
-- (`0 → 1`): the legs oppose in ℕ∞'s own order (UP lowers, OVER raises), UP does not raise there (it
-- moves 2 to 1) and raises in ZP-A's induced order, OVER fires at the landing 0, and the corner does
-- not fire, since OVER lands on 1, a landing. So the control fails the corner with OVER at a landing,
-- not only for want of one.
example :
    let M := ZeroParadox.Motion.ofTotal (fun x : ℕ∞ => ZeroParadox.ZPSemilattice.join x 1)
      (fun x => show min (min x 1) 1 = min x 1 by rw [min_assoc, min_self])
      (fun a b => a = 0 ∧ b = ZeroParadox.ValuationStructure.scale a)
    M.Oppose ∧ ¬ M.UpRaises ∧
      @ZeroParadox.Motion.UpRaises ℕ∞ M (ZeroParadox.zpSemilatticeSup ℕ∞).toLE ∧
      M.OverAtLanding ∧ ¬ M.Corner := by
  intro M
  refine ⟨⟨fun x y h => ?_, fun a b ⟨_, h⟩ => ?_⟩, fun h => ?_, fun x y h => ?_,
    ⟨0, 1, Part.mem_some_iff.2 (by simp [ZeroParadox.ZPSemilattice.join]), rfl, rfl⟩, ?_⟩
  · rw [Part.mem_some_iff.1 h]; exact min_le_left x 1
  · rw [(h : b = a + 1)]; exact le_self_add
  · exact absurd (h 2 (min 2 1) (Part.mem_some _)) (by decide)
  · rw [Part.mem_some_iff.1 h]
    show min x (min x 1) = min x 1
    rw [← min_assoc, min_self]
  · rintro ⟨y, b, z, -, ⟨rfl, hb⟩, hz, hzb⟩
    have hb' : b = 1 := by rw [hb]; rfl
    subst hb'
    exact hzb (Part.mem_some_iff.1 hz)
-- Statement: a crossing with no switch: for every `UpAndOver α`, its die motion fires the corner, its
-- legs agree, and they oppose neither in `α`'s order nor in the order dual `αᵒᵈ`.
example {α : Type} [PartialOrder α] (U : ZeroParadox.UpAndOver α) :
    U.toMotion.Corner ∧ U.toMotion.Agree ∧ ¬ U.toMotion.Oppose ∧
      ¬ @ZeroParadox.Motion.Oppose αᵒᵈ U.toMotion _ := by
  obtain ⟨y, b, -, hb, hne⟩ := U.corner
  refine ⟨ZeroParadox.Motion.climb_corner _ U.toMotion_climb, U.toMotion_agree, fun h => ?_,
    fun h => ?_⟩
  · exact hne (le_antisymm (h.1 b (U.up b) (Part.mem_some _)) (U.up.le_closure b))
  · exact lt_irrefl _ (lt_of_lt_of_le hb.lt (h.2 y b hb))
-- Statement: and some `α : Type` carries an `UpAndOver`: `(HSet 2)ᵒᵈ`.
example : ∃ (α : Type) (_ : PartialOrder α), Nonempty (ZeroParadox.UpAndOver α) :=
  ⟨_, inferInstance, ZeroParadox.MemGraph.nonempty_upAndOver_hset2⟩
-- Statement: CONTROL: with UP constant ⊤ of `ℕ∞`, the always-true step loops too, so the loop kind
-- there says nothing specific about the join.
example : (ZeroParadox.Motion.ofTotal (fun _ : ℕ∞ => (⊤ : ℕ∞)) (fun _ => rfl) (fun _ _ => True)).Loop :=
  ⟨⊤, 0, Part.mem_some _, trivial, by simp, Part.mem_some _⟩
-- Statement: Q2: a loop is a landing `y` and a point `b ≠ y` with `b` stepping to `y` in the reversed
-- motion and `y ∈ up b`; both directions.
example {α : Type} (M : ZeroParadox.Motion α) :
    M.Loop ↔ ∃ y b, M.IsLanding y ∧ M.reverse.step b y ∧ b ≠ y ∧ y ∈ M.reverse.up b := Iff.rfl
-- Statement: Q2: a climb is a landing `y` and a point `b` stepping to `y` in the reversed motion, with
-- some `z ∈ up b` other than `b` and `y`; both directions.
example {α : Type} (M : ZeroParadox.Motion α) :
    M.Climb ↔ ∃ y b z, M.IsLanding y ∧ M.reverse.step b y ∧ z ∈ M.reverse.up b ∧ z ≠ b ∧ z ≠ y :=
  Iff.rfl

/-! ### § II. Premises on a motion — existence of a leg, never its use -/
#check @ZeroParadox.Motion.HasLanding           -- Statement: some landing exists
-- Statement: members of `HasLanding`, `OverAtLanding` and `Corner`: on ℕ, UP rounds up to even and
-- OVER adds one; 0 is a landing, OVER goes 0 → 1, and UP sends 1 to 2.
example : ∃ M : ZeroParadox.Motion ℕ, (∀ n, M.up n = Part.some (n + n % 2)) ∧
    (∀ a b, M.step a b ↔ b = a + 1) ∧ M.HasLanding ∧ M.OverAtLanding ∧ M.Corner :=
  ⟨ZeroParadox.Motion.ofTotal (fun n => n + n % 2)
      (fun n => show (n + n % 2) + (n + n % 2) % 2 = n + n % 2 by omega) (fun a b => b = a + 1),
    fun _ => rfl, fun _ _ => Iff.rfl, ⟨0, Part.mem_some_iff.2 (by decide)⟩,
    ⟨0, 1, Part.mem_some_iff.2 (by decide), rfl⟩,
    ⟨0, 1, 2, Part.mem_some_iff.2 (by decide), rfl, Part.mem_some_iff.2 (by decide), by decide⟩⟩
-- Statement: non-member: UP undefined everywhere.
example : ∃ M : ZeroParadox.Motion ℕ, (∀ x, M.up x = Part.none) ∧ ¬ M.HasLanding :=
  ⟨⟨fun _ => Part.none, fun _ _ h => absurd h (Part.notMem_none _), fun _ _ => False⟩,
    fun _ => rfl, fun ⟨_, hy⟩ => Part.notMem_none _ hy⟩
#check @ZeroParadox.Motion.OverAtLanding        -- Statement: OVER exists from some landing
-- Statement: non-member: the empty step relation, any UP.
example {α : Type} (u : α →. α) (h : ∀ x y, y ∈ u x → y ∈ u y) :
    ¬ (⟨u, h, fun _ _ => False⟩ : ZeroParadox.Motion α).OverAtLanding :=
  fun ⟨_, _, _, hs⟩ => hs
#check @ZeroParadox.Motion.Corner               -- Statement: the corner
#check @ZeroParadox.Motion.corner_overAtLanding -- Statement: corner ⇒ OVER at a landing; one way
-- Statement: non-members: `Unit`, and the identity UP with any step.
example : ∀ M : ZeroParadox.Motion Unit, ¬ M.Corner :=
  fun _ ⟨_, _, _, _, _, _, hzb⟩ => hzb (Subsingleton.elim _ _)
example {α : Type} (s : α → α → Prop) : ¬ (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).Corner :=
  fun ⟨_, _, _, _, _, hz, hzb⟩ => hzb (Part.mem_some_iff.1 hz)
#check @ZeroParadox.Motion.OverToUndefined      -- Statement: from a landing, OVER into a point where UP is undefined
-- Statement: member: on ℕ, UP defined on evens only, OVER adds one; from 0, step to 1, UP undefined.
example : ∃ M : ZeroParadox.Motion ℕ, (∀ n, M.up n = if n % 2 = 0 then Part.some n else Part.none) ∧
    (∀ a b, M.step a b ↔ b = a + 1) ∧ M.OverToUndefined :=
  ⟨⟨fun n => if n % 2 = 0 then Part.some n else Part.none, fun x y h => by
      beta_reduce at h ⊢
      by_cases hx : x % 2 = 0
      · rw [if_pos hx, Part.mem_some_iff] at h
        subst h
        rw [if_pos hx]
        exact Part.mem_some _
      · rw [if_neg hx] at h
        exact absurd h (Part.notMem_none _),
    fun a b => b = a + 1⟩, fun _ => rfl, fun _ _ => Iff.rfl,
    ⟨0, 1, by show 0 ∈ (if 0 % 2 = 0 then Part.some 0 else Part.none); rw [if_pos rfl]; exact Part.mem_some _,
      rfl, by show ¬ (if 1 % 2 = 0 then Part.some 1 else Part.none).Dom; rw [if_neg (by decide)]; exact id⟩⟩
#check @ZeroParadox.Motion.not_overToUndefined_of_upTotal -- Statement: non-members: every total motion
-- Reading: two corpus usages sit beside this name, and neither is claimed here: divergence read as the
-- infinite pole (`ZeroParadox/Computability/Occurrence.lean`'s overview; `wfPart_stepCoalg`'s
-- `Reading:` in `ZeroParadox/Computability/GroundZero.lean`, over `wfPart_stepCoalg_eq_eval_dom` and
-- `not_mem_wfPart_iff_unfolds_to_infinity`), and
-- `ZeroParadox/Computability/Occurrence.lean` § IV-c's two-element pole {halted, loops-in-place}.
-- Statement: on an empty carrier the seven premises below, each asking for a point of it, fail ...
example {α : Type} [IsEmpty α] (M : ZeroParadox.Motion α) :
    ¬ M.HasLanding ∧ ¬ M.OverAtLanding ∧ ¬ M.Corner ∧ ¬ M.Elbow ∧ ¬ M.Climb ∧ ¬ M.Loop ∧
      ¬ M.OverToUndefined :=
  ⟨fun ⟨y, _⟩ => isEmptyElim y, fun ⟨y, _⟩ => isEmptyElim y, fun ⟨y, _⟩ => isEmptyElim y,
   fun ⟨x, _⟩ => isEmptyElim x, fun ⟨y, _⟩ => isEmptyElim y, fun ⟨y, _⟩ => isEmptyElim y,
   fun ⟨y, _⟩ => isEmptyElim y⟩
-- Statement: ... and the eight below hold: the "for all" ones with nothing to test, and the existence
-- premises `SelectedTotal` and `RegisteredDecidable`, whose witnesses are a function and a decision
-- family out of the carrier, not points of it.
example {α : Type} [IsEmpty α] [LE α] (M : ZeroParadox.Motion α) :
    M.UpTotal ∧ M.UpStepInvariant ∧ M.RunsClose ∧ M.Agree ∧ M.Oppose ∧ M.SelectedTotal ∧
      M.RegisteredDecidable ∧ ∀ y, M.OverTrichotomy y :=
  ⟨fun x => isEmptyElim x, fun a => isEmptyElim a, fun s => isEmptyElim (s 0),
   ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
   ⟨id, fun a => isEmptyElim a⟩, ⟨fun a => isEmptyElim a⟩, fun y => isEmptyElim y⟩
#check @ZeroParadox.Motion.subsingleton_of_isEmpty -- Statement: an empty carrier has at most one motion
-- Statement: and `Empty` has one, so it has exactly one (with `subsingleton_of_isEmpty`).
example : Nonempty (ZeroParadox.Motion Empty) := ⟨⟨fun x => x.elim, fun x => x.elim, fun x => x.elim⟩⟩
#check @ZeroParadox.isEmpty_orderBot_and_orderTop -- Statement: under any `≤`, an empty carrier has no `OrderBot` and no `OrderTop` structure
-- Reading: so the premises naming ⊥ (`BotCovered`, `BotIntervalTwo`, `UniqueBotCover`, the trap
-- theorems at ⊥) cannot be instantiated on an empty carrier, which is neither a member nor a
-- non-member of them.

/-! ### § III. The smallest step is DERIVED — unique successor, no way back ⇒ cover, one way -/
#check @ZeroParadox.unique_succ_covBy           -- Statement: if `b` is `y`'s only successor and `b` does not reach `y`, then `y ⋖ b` in the reachability preorder; one way, the converse refuted on `Fin 3` below
-- Reading: the closest classical frame is transitive reduction. Source read: A. V. Aho, M. R. Garey
-- and J. D. Ullman, "The transitive reduction of a directed graph", SIAM J. Comput. 1(2):131–137,
-- 1972, doi 10.1137/0201008. Their Theorem 1 (p. 132): a finite acyclic directed graph `G` has a
-- unique graph `Gᵗ` with the same transitive closure such that no proper subset of `Gᵗ` has that
-- closure, namely the intersection of all graphs on its vertex set with that closure. Two of their
-- conventions differ from ours: `Gᵗ` is not required to be a subgraph of `G` (p. 131; for acyclic
-- `G` the two notions agree), and their "acyclic" admits loops, a cycle being required to pass
-- through another vertex (p. 132). After the proof (p. 133) they note that `Gᵗ` is obtained by
-- deleting, in any order, each arc `(u, v)` that is redundant: the graph has a directed path from `u`
-- to `v` not including it (also J. Bang-Jensen and G. Gutin, *Digraphs*, § 4.3, pp. 177-178). The
-- closest statement is AGU's, in the proof of Theorem 3 (p. 136): "arc (u, v) is in G₁ᵗ if and only if
-- (u, v) ∈ G₁, and there is no path from u to v which does not include arc (u, v)"; Bang-Jensen and
-- Gutin do not state the criterion used here as one sentence. It follows, since on an acyclic digraph without
-- loops a path from `u` to `v` that includes the arc `(u, v)` is that arc alone. So on a finite
-- acyclic digraph without loops an arc is in the reduction if and only if it is the only path between
-- its endpoints, and those arcs are exactly the covering pairs of the reachability order (a covering
-- pair has no vertex strictly between, so its only path is the arc). Under this lemma's hypotheses every path from `y` to `b` begins with the arc `y → b`,
-- so on a finite acyclic relation the lemma's `y ⋖ b` is such an arc. The lemma itself assumes
-- neither finiteness nor acyclicity, and on the `Fin 3` cycle below `0 ⋖ 2` holds with no arc
-- `0 → 2`: without acyclicity a covering pair need not be an arc.
-- Statement: on `Fin 3` with steps `0 → 1`, `1 → 2`, `2 → 1` (a cycle), `unique_succ_covBy` gives
-- `0 ⋖ 1` in the reachability preorder.
example : let R : Fin 3 → Fin 3 → Prop := fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    @CovBy (Fin 3) (ZeroParadox.reachPreorder R).toLT 0 1 := by
  intro R
  have back : ∀ a b, Relation.ReflTransGen R a b → b = 0 → a = 0 := by
    intro a b h
    induction h with
    | refl => exact id
    | tail _ hcd _ =>
      intro hd; subst hd
      rcases hcd with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
  exact ZeroParadox.unique_succ_covBy R (Or.inl ⟨rfl, rfl⟩)
    (fun c hc => by
      rcases hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | exact absurd h (by decide))
    (fun h => absurd (back _ _ h rfl) (by decide))
-- Statement: there `0 ⋖ 2` also holds, with no step `0 → 2`.
example : let R : Fin 3 → Fin 3 → Prop := fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    @CovBy (Fin 3) (ZeroParadox.reachPreorder R).toLT 0 2 ∧ ¬ R 0 2 := by
  intro R
  have back : ∀ a b, Relation.ReflTransGen R a b → b = 0 → a = 0 := by
    intro a b h
    induction h with
    | refl => exact id
    | tail _ hcd _ =>
      intro hd; subst hd
      rcases hcd with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
  have r02 : Relation.ReflTransGen R 0 2 := Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩)
    (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  refine ⟨⟨⟨r02, fun h => absurd (back _ _ h rfl) (by decide)⟩, fun c h0c hc2 => ?_⟩, ?_⟩
  · fin_cases c
    · exact h0c.2 Relation.ReflTransGen.refl
    · exact hc2.2 (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact hc2.2 Relation.ReflTransGen.refl
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
-- Statement: the converse fails: on `Fin 3` with `0 → 1` and `0 → 2`, `0 ⋖ 1` in the reachability
-- preorder while `0` has two successors.
example : let R : Fin 3 → Fin 3 → Prop := fun a b => (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)
    @CovBy (Fin 3) (ZeroParadox.reachPreorder R).toLT 0 1 ∧ R 0 1 ∧ R 0 2 := by
  intro R
  have key : ∀ a b, Relation.ReflTransGen R a b → a = b ∨ a = 0 := by
    intro a b h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hcd ih =>
      obtain ⟨hc, -⟩ | ⟨hc, -⟩ := hcd <;> rcases ih with h | h <;>
        first | exact Or.inr (h.trans hc) | exact Or.inr h
  refine ⟨⟨⟨Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩), fun h => ?_⟩, fun c h0c hc1 => ?_⟩,
    Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rcases key _ _ h with h | h <;> exact absurd h (by decide)
  · rcases key _ _ hc1.1 with h | h
    · subst h; exact hc1.2 Relation.ReflTransGen.refl
    · subst h; exact h0c.2 Relation.ReflTransGen.refl
-- Statement: and two routes `0 → 1 → 2`, `0 → 2` do not make `0 ⋖ 2`.
example : ¬ @CovBy (Fin 3) (ZeroParadox.reachPreorder (fun a b : Fin 3 =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2))).toLT 0 2 := by
  intro h
  let R := fun a b : Fin 3 => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2)
  have mono : ∀ a b, Relation.ReflTransGen R a b → a ≤ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ hst ih =>
      rename_i c d
      refine ih.trans ?_
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine h.2 (c := 1) ⟨Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩), fun h' => ?_⟩
    ⟨Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun h' => ?_⟩
  · exact absurd (mono _ _ h') (by decide)
  · exact absurd (mono _ _ h') (by decide)
#check @le_iff_reflTransGen_covBy               -- Statement: Mathlib, in a locally finite partial order `≤` is the reflexive transitive closure of `⋖`
#check @SimpleGraph.hasse                       -- Statement: Mathlib, the Hasse diagram as an undirected graph: `a`, `b` adjacent iff `a ⋖ b ∨ b ⋖ a`
#check @ZeroParadox.deterministic_has_no_fanout -- Statement: a step function has at most one successor

/-! ### § IV. Order premises — general `[PartialOrder α] [OrderBot α]`, then ZP-A's induced order -/
#check @ZeroParadox.BotCovered                  -- Statement: ⊥ of `α` has a cover. Reading: AX-B1's cut
example {α : Type} [PartialOrder α] [OrderBot α] :
    ZeroParadox.BotCovered α ↔ ZeroParadox.HasFirstStep (⊥ : α) := Iff.rfl
#check @bot_covBy_iff                           -- Statement: Mathlib, `⊥ ⋖ a ↔ IsAtom a`
-- Statement: so `BotCovered α` says an atom of `α` exists.
example {α : Type} [PartialOrder α] [OrderBot α] : ZeroParadox.BotCovered α ↔ ∃ a : α, IsAtom a :=
  ⟨fun ⟨a, h⟩ => ⟨a, bot_covBy_iff.1 h⟩, fun ⟨a, h⟩ => ⟨a, bot_covBy_iff.2 h⟩⟩
-- Statement: members `Bool`, ℕ; non-members `Unit`, `NNReal`.
example : ZeroParadox.BotCovered Bool ∧ ZeroParadox.BotCovered ℕ :=
  ⟨⟨true, covBy_of_eq_or_eq (by decide) fun c _ _ => by cases c <;> decide⟩,
    ⟨_, Order.covBy_succ (⊥ : ℕ)⟩⟩
example : ¬ ZeroParadox.BotCovered Unit ∧ ¬ ZeroParadox.BotCovered NNReal :=
  ⟨fun ⟨_, h⟩ => h.lt.ne (Subsingleton.elim _ _), fun ⟨_, h⟩ => not_covBy_of_denselyOrdered h⟩
#check @ZeroParadox.botCovered_withBot_iff        -- Statement: ⊥ of `WithBot σ` has a cover iff `σ` has a minimal point (`[propext, Classical.choice, Quot.sound]`, through Mathlib's `WithBot.bot_covBy_coe`)
#check @ZeroParadox.botCovered_withTop_iff        -- Statement: with ⊥ of `σ` and no maximal point, ⊥ of `WithTop σ` has a cover iff ⊥ of `σ` has one
-- Statement: the two adjoined-point orders can disagree: `NNReal` has the cut in `WithBot` and not in
-- `WithTop`; ℕ has it in both.
example : ZeroParadox.BotCovered (WithBot NNReal) ∧ ¬ ZeroParadox.BotCovered (WithTop NNReal) :=
  ⟨ZeroParadox.botCovered_withBot_iff.2 ⟨⊥, isMin_bot⟩,
   fun h => let ⟨_, ha⟩ := ZeroParadox.botCovered_withTop_iff.1 h; not_covBy_of_denselyOrdered ha⟩
example : ZeroParadox.BotCovered (WithBot ℕ) ∧ ZeroParadox.BotCovered (WithTop ℕ) :=
  ⟨ZeroParadox.botCovered_withBot_iff.2 ⟨⊥, isMin_bot⟩,
   ZeroParadox.botCovered_withTop_iff.2 ⟨_, Order.covBy_succ (⊥ : ℕ)⟩⟩
-- Statement: CONTROL for `NoMaxOrder`: `WithTop PUnit` has the cut and `PUnit` does not.
example : ZeroParadox.BotCovered (WithTop PUnit) ∧ ¬ ZeroParadox.BotCovered PUnit :=
  ⟨⟨⊤, WithTop.coe_covBy_top.2 (fun _ _ => le_rfl)⟩, fun ⟨_, h⟩ => h.lt.ne (Subsingleton.elim _ _)⟩
#check @ZeroParadox.BotIntervalTwo              -- Statement: some `a` above ⊥ of `α` has `[⊥, a] = {⊥, a}`. Reading: AX-B1's piece
-- Statement: members `Bool`, `Fin 3`; non-members `Unit`, `NNReal`.
example : ZeroParadox.BotIntervalTwo Bool ∧ ZeroParadox.BotIntervalTwo (Fin 3) :=
  ⟨⟨true, by decide, fun c _ => by cases c <;> decide⟩, ⟨1, by decide, by decide⟩⟩
example : ¬ ZeroParadox.BotIntervalTwo Unit ∧ ¬ ZeroParadox.BotIntervalTwo NNReal :=
  ⟨fun ⟨_, h, _⟩ => h.ne (Subsingleton.elim _ _),
    fun h => let ⟨_, hc⟩ := ZeroParadox.botIntervalTwo_botCovered h; not_covBy_of_denselyOrdered hc⟩
#check @ZeroParadox.botIntervalTwo_botCovered   -- Statement: piece ⇒ cut, no hypothesis
#check @ZeroParadox.botCovered_botIntervalTwo   -- Statement: cut ⇒ piece, given `DecidableEq`
#check @ZeroParadox.botCovered_botIntervalTwo_classical -- Statement: cut ⇒ piece with no binder, proved with `classical`
-- Reading: decidable equality is the cost of this direction: the `DecidableEq` form depends on no
-- axioms and the `classical` form on `Classical.choice` (both printed in `ZeroParadox/Die.lean`'s
-- PurityCheck).
#check @CovBy.eq_or_eq                          -- Statement: Mathlib, `a ⋖ b → a ≤ c → c ≤ b → c = a ∨ c = b`; its footprint is printed next
#print axioms CovBy.eq_or_eq
#check @CovBy.Icc_eq                            -- Statement: Mathlib, `a ⋖ b → Set.Icc a b = {a, b}`
#check @ZeroParadox.EveryStepCovered            -- Statement: every non-maximal point of `α` has a cover. Reading: AX-B1's scope form
-- Statement: Mathlib's `IsStronglyAtomic` (every `a < b` has `a ⋖ x ≤ b`) gives it; one way, and the
-- converse is not tested here.
example {α : Type} [PartialOrder α] [IsStronglyAtomic α] : ZeroParadox.EveryStepCovered α :=
  fun x hx => by
    obtain ⟨b, hb⟩ := not_isMax_iff.1 hx
    obtain ⟨c, hc, -⟩ := exists_covBy_le_of_lt hb
    exact ⟨c, hc⟩
-- Statement: no hypotheses: ℕ is a member; `WithBot (WithBot ℚ)` has the cut at its ⊥, is not a
-- member, and is not densely ordered.
example : ZeroParadox.EveryStepCovered ℕ := fun x _ => ⟨_, Order.covBy_succ x⟩
example : ZeroParadox.BotCovered (WithBot (WithBot ℚ)) ∧
    ¬ ZeroParadox.EveryStepCovered (WithBot (WithBot ℚ)) ∧ ¬ DenselyOrdered (WithBot (WithBot ℚ)) := by
  have hcut : ZeroParadox.BotCovered (WithBot (WithBot ℚ)) :=
    ⟨((⊥ : WithBot ℚ) : WithBot (WithBot ℚ)), covBy_of_eq_or_eq (WithBot.bot_lt_coe _)
      fun c _ hc => by
        induction c using WithBot.recBotCoe with
        | bot => exact Or.inl rfl
        | coe c => exact Or.inr (congrArg _ (le_bot_iff.mp (WithBot.coe_le_coe.mp hc)))⟩
  refine ⟨hcut, fun h => ?_, fun hd => ZeroParadox.axb1_fails_everywhere_iff_dense.mp hd ⊥ hcut⟩
  obtain ⟨b, hb⟩ := h ((⊥ : WithBot ℚ) : WithBot (WithBot ℚ))
    (not_isMax_of_lt (WithBot.coe_lt_coe.2 (WithBot.bot_lt_coe (0 : ℚ))))
  induction b using WithBot.recBotCoe with
  | bot => exact not_lt_bot hb.lt
  | coe b =>
    have hb' := WithBot.coe_covBy_coe.mp hb
    induction b using WithBot.recBotCoe with
    | bot => exact lt_irrefl _ hb'.lt
    | coe q =>
      exact hb'.2 (WithBot.bot_lt_coe (q - 1)) (WithBot.coe_lt_coe.2 (by linarith))
#check @ZeroParadox.everyStepCovered_botCovered -- Statement: scope form, plus a point other than ⊥ of `α`, ⇒ cut; one way
#check @ZeroParadox.everyStepCovered_of_finite  -- Statement: if `α` is a finite partial order, the scope form holds
#check @ZeroParadox.botCovered_of_finite        -- Statement: if `α` is a finite partial order with ⊥ and a point other than ⊥ of `α`, the cut holds
-- Reading: both measure `[propext, Classical.choice, Quot.sound]`. Not statement-carried (statement
-- control axiom-free, measured 2026-10-28); the choice enters through Mathlib's well-foundedness of a
-- finite order (`Finite.wellFounded_of_trans_of_irrefl` measures the same); no choice-free proof was
-- found, and no reduction to a taboo was attempted, so the class is open between accidental and
-- essential.
-- Statement: CONTROL, infinite: `NNReal` has a point other than its ⊥ and no cut, so finiteness in
-- `botCovered_of_finite` is not removable; `Unit` (finite, no cut, above) is the control for the
-- point other than ⊥.
example : (∃ a : NNReal, a ≠ ⊥) ∧ ¬ ZeroParadox.BotCovered NNReal :=
  ⟨⟨1, one_ne_zero⟩, fun ⟨_, h⟩ => not_covBy_of_denselyOrdered h⟩
#check @ZeroParadox.axb1_fails_everywhere_iff_dense -- Statement: if `α` is a preorder, then `α` is densely ordered iff no point of `α` has a first step (`∀ bot, ¬ HasFirstStep bot`); both directions. ZP-F's restatement (`ZeroParadox/Reals/OrderedField.lean`) of Mathlib's `denselyOrdered_iff_forall_not_covBy`
-- Statement: if `α` is a partial order with ⊥ and has the cut, then `α` is not densely ordered; the
-- converse is refuted at the `WithTop (WithTop NNReal)` example below.
example {α : Type} [PartialOrder α] [OrderBot α] (h : ZeroParadox.BotCovered α) :
    ¬ DenselyOrdered α := fun hd => ZeroParadox.axb1_fails_everywhere_iff_dense.mp hd ⊥ h
-- Statement: if `α` is a partial order, is a member of the scope form, and has a non-maximal point,
-- then `α` is not densely ordered; the converse fails at the `WithBot (WithBot ℚ)` example above.
example {α : Type} [PartialOrder α] (h : ZeroParadox.EveryStepCovered α)
    (hx : ∃ x : α, ¬ IsMax x) : ¬ DenselyOrdered α := fun hd =>
  let ⟨x, hx⟩ := hx
  ZeroParadox.axb1_fails_everywhere_iff_dense.mp hd x (h x hx)
-- Statement: no hypotheses: `Unit` is densely ordered, has no cut, and is a member, so the example
-- above is false without its non-maximal-point hypothesis.
example : DenselyOrdered Unit ∧ ¬ ZeroParadox.BotCovered Unit ∧ ZeroParadox.EveryStepCovered Unit :=
  ⟨⟨fun a b h => (lt_irrefl a (Subsingleton.elim b a ▸ h)).elim⟩,
    fun ⟨_, h⟩ => h.lt.ne (Subsingleton.elim _ _), fun _ hx => absurd (fun _ _ => le_rfl) hx⟩
-- Statement: if `α` is a partial order with ⊥, then (1) no cut, (2) the cut without the scope form, or
-- (3) the scope form with ⊥ of `α` not maximal holds, and (1) and (3) do not both hold.
example {α : Type} [PartialOrder α] [OrderBot α] :
    (¬ ZeroParadox.BotCovered α ∨ (ZeroParadox.BotCovered α ∧ ¬ ZeroParadox.EveryStepCovered α) ∨
      (ZeroParadox.EveryStepCovered α ∧ ¬ IsMax (⊥ : α))) ∧
    ¬ (¬ ZeroParadox.BotCovered α ∧ ZeroParadox.EveryStepCovered α ∧ ¬ IsMax (⊥ : α)) := by
  refine ⟨?_, fun ⟨hn, h, hb⟩ => hn (h ⊥ hb)⟩
  by_cases hc : ZeroParadox.BotCovered α
  · by_cases he : ZeroParadox.EveryStepCovered α
    · obtain ⟨a, ha⟩ := hc
      exact Or.inr (Or.inr ⟨he, fun hm => absurd (hm ha.lt.le) (not_le_of_gt ha.lt)⟩)
    · exact Or.inr (Or.inl ⟨hc, he⟩)
  · exact Or.inl hc
-- Statement: if `α` is a partial order with ⊥, then `α` is a member of the scope form with no cut iff
-- every point of `α` is ⊥ of `α`; both directions.
example {α : Type} [PartialOrder α] [OrderBot α] :
    ZeroParadox.EveryStepCovered α ∧ ¬ ZeroParadox.BotCovered α ↔ ∀ a : α, a = ⊥ :=
  ⟨fun ⟨h, hb⟩ a => by_contra fun ha => hb (ZeroParadox.everyStepCovered_botCovered h ⟨a, ha⟩),
    fun h => ⟨fun x hx => absurd (fun y _ => by rw [h y, h x]) hx, fun ⟨a, ha⟩ => ha.lt.ne (h a).symm⟩⟩
-- Statement: no hypotheses: `WithTop (WithTop NNReal)` has no cut and is not densely ordered, so the
-- converse of the cut ⇒ not-densely-ordered example fails.
example : ¬ ZeroParadox.BotCovered (WithTop (WithTop NNReal)) ∧
    ¬ DenselyOrdered (WithTop (WithTop NNReal)) := by
  refine ⟨fun ⟨a, h⟩ => ?_, fun hd => ?_⟩
  · induction a using WithTop.recTopCoe with
    | top =>
      exact h.2 (c := (((1 : NNReal) : WithTop NNReal) : WithTop (WithTop NNReal)))
        (WithTop.coe_lt_coe.2 (WithTop.coe_lt_coe.2 one_pos)) (WithTop.coe_lt_top _)
    | coe b =>
      induction b using WithTop.recTopCoe with
      | top =>
        exact h.2 (c := (((1 : NNReal) : WithTop NNReal) : WithTop (WithTop NNReal)))
          (WithTop.coe_lt_coe.2 (WithTop.coe_lt_coe.2 one_pos))
          (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
      | coe r =>
        have hr : (0 : NNReal) < r := WithTop.coe_lt_coe.1 (WithTop.coe_lt_coe.1 h.lt)
        exact h.2 (c := (((r / 2 : NNReal) : WithTop NNReal) : WithTop (WithTop NNReal)))
          (WithTop.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (by positivity)))
          (WithTop.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (NNReal.half_lt_self hr.ne')))
  · refine ZeroParadox.axb1_fails_everywhere_iff_dense.mp hd ((⊤ : WithTop NNReal) : WithTop (WithTop NNReal))
      ⟨⊤, WithTop.coe_lt_top _, fun c h1 h2 => ?_⟩
    induction c using WithTop.recTopCoe with
    | top => exact lt_irrefl _ h2
    | coe b => exact not_top_lt (WithTop.coe_lt_coe.1 h1)
#check @LocallyFiniteOrder.denselyOrdered_iff_subsingleton -- Statement: Mathlib, if `X` is a linear order and locally finite, then `X` is densely ordered iff it is a subsingleton; both directions
#check @Dyadic                                  -- Statement: Lean core, the dyadic rationals: zero or `n * 2 ^ (-k)`, `n` odd, `k : ℤ`; the grids below are subsets of ℚ and do not use it
-- Statement: for each `N : ℕ`, the `N`-place grid `{k / 2 ^ N | k : ℕ}` ⊆ ℚ, with 0 as its ⊥, is a
-- member of the scope form and has the cut.
example (N : ℕ) :
    letI : OrderBot {q : ℚ // ∃ k : ℕ, q = k / 2 ^ N} :=
      { bot := ⟨0, 0, by simp⟩
        bot_le := fun ⟨_, k, hk⟩ => show (0 : ℚ) ≤ _ from hk ▸ by positivity }
    ZeroParadox.EveryStepCovered {q : ℚ // ∃ k : ℕ, q = k / 2 ^ N} ∧
      ZeroParadox.BotCovered {q : ℚ // ∃ k : ℕ, q = k / 2 ^ N} := by
  have hp : (0 : ℚ) < 2 ^ N := by positivity
  have cov : ∀ k : ℕ, (⟨k / 2 ^ N, k, rfl⟩ : {q : ℚ // ∃ k : ℕ, q = k / 2 ^ N}) ⋖
      ⟨((k + 1 : ℕ) : ℚ) / 2 ^ N, k + 1, rfl⟩ := fun k => by
    refine ⟨show (k : ℚ) / 2 ^ N < ((k + 1 : ℕ) : ℚ) / 2 ^ N by
      rw [div_lt_div_iff_of_pos_right hp]; exact_mod_cast Nat.lt_succ_self k, ?_⟩
    rintro ⟨_, j, rfl⟩ h0 h1
    change (k : ℚ) / 2 ^ N < j / 2 ^ N at h0
    change (j : ℚ) / 2 ^ N < ((k + 1 : ℕ) : ℚ) / 2 ^ N at h1
    rw [div_lt_div_iff_of_pos_right hp] at h0 h1
    have a : k < j := by exact_mod_cast h0
    have b : j < k + 1 := by exact_mod_cast h1
    omega
  have hE : ZeroParadox.EveryStepCovered {q : ℚ // ∃ k : ℕ, q = k / 2 ^ N} :=
    fun ⟨_, k, hk⟩ _ => by subst hk; exact ⟨_, cov k⟩
  letI : OrderBot {q : ℚ // ∃ k : ℕ, q = k / 2 ^ N} :=
    { bot := ⟨0, 0, by simp⟩
      bot_le := fun ⟨_, k, hk⟩ => show (0 : ℚ) ≤ _ from hk ▸ by positivity }
  exact ⟨hE, ZeroParadox.everyStepCovered_botCovered hE ⟨⟨((1 : ℕ) : ℚ) / 2 ^ N, 1, rfl⟩,
    fun h => absurd (congrArg Subtype.val h) (show ((1 : ℕ) : ℚ) / 2 ^ N ≠ 0 by positivity)⟩⟩
-- Statement: no hypotheses: the union of the grids over all `N : ℕ`, with 0 as its ⊥, is densely
-- ordered and has no cut.
example :
    letI : OrderBot {q : ℚ // ∃ N k : ℕ, q = k / 2 ^ N} :=
      { bot := ⟨0, 0, 0, by simp⟩
        bot_le := fun ⟨_, _, k, hk⟩ => show (0 : ℚ) ≤ _ from hk ▸ by positivity }
    DenselyOrdered {q : ℚ // ∃ N k : ℕ, q = k / 2 ^ N} ∧
      ¬ ZeroParadox.BotCovered {q : ℚ // ∃ N k : ℕ, q = k / 2 ^ N} := by
  have hd : DenselyOrdered {q : ℚ // ∃ N k : ℕ, q = k / 2 ^ N} := by
    refine ⟨fun ⟨a, N, k, ha⟩ ⟨b, M, j, hb⟩ hab => ?_⟩
    subst ha hb
    refine ⟨⟨((k * 2 ^ M + j * 2 ^ N : ℕ) : ℚ) / 2 ^ (N + M + 1), N + M + 1, _, rfl⟩, ?_, ?_⟩ <;>
    · rw [Subtype.mk_lt_mk] at hab ⊢
      have e : ((k * 2 ^ M + j * 2 ^ N : ℕ) : ℚ) / 2 ^ (N + M + 1)
          = ((k : ℚ) / 2 ^ N + j / 2 ^ M) / 2 := by
        push_cast; field_simp; ring
      rw [e]; linarith
  exact ⟨hd, fun ⟨_, h⟩ => not_covBy_of_denselyOrdered h⟩
-- Statement: if `S` is a finite set of precisions and `q` lies in the `n`-place grid for some `n ∈ S`,
-- then `q` lies in the grid of precision `S.sup id`, the largest in `S`; one way; the converse is
-- not claimed.
example (S : Finset ℕ) (q : ℚ) (h : ∃ n ∈ S, ∃ k : ℕ, q = k / 2 ^ n) :
    ∃ k : ℕ, q = k / 2 ^ S.sup id := by
  obtain ⟨n, hn, k, rfl⟩ := h
  have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn
  refine ⟨k * 2 ^ (S.sup id - n), ?_⟩
  have e : (2 : ℚ) ^ S.sup id = 2 ^ n * 2 ^ (S.sup id - n) := by rw [← pow_add]; congr 1; omega
  rw [e]; push_cast; field_simp
-- Reading (Tim's): precision `N` is reading `N` binary digits after the point; see the three grid
-- examples above (the fixed-`N` grid, the union, the finite-set nesting).
#check @ZeroParadox.UniqueBotCover              -- Statement: ⊥ of `α` has at most one cover
-- Statement: members `Bool`, `Fin 3`; non-member `Set Bool` (`∅` is covered by `{true}` and `{false}`).
example : ZeroParadox.UniqueBotCover Bool ∧ ZeroParadox.UniqueBotCover (Fin 3) := by
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · have key : ∀ x : Bool, (⊥ : Bool) ⋖ x → x = true := fun x hx => by
      cases x
      · exact absurd hx.lt (by decide)
      · rfl
    rw [key a ha, key b hb]
  · have key : ∀ x : Fin 3, (⊥ : Fin 3) ⋖ x → x = 1 := fun x hx => by
      fin_cases x
      · exact absurd hx.lt (by decide)
      · rfl
      · exact absurd (hx.2 (show (⊥ : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)) id
    rw [key a ha, key b hb]
example : ¬ ZeroParadox.UniqueBotCover (Set Bool) := fun h =>
  absurd (h _ _ (Set.empty_covBy_singleton true) (Set.empty_covBy_singleton false))
    (fun h' => absurd (h' ▸ Set.mem_singleton true) (by simp))
#check @NoMaxOrder                              -- Statement: Mathlib, no maximal point (the no-top premise)
-- Statement: member ℕ; non-members `Fin 3`, `Bool`.
example : NoMaxOrder ℕ := inferInstance
example : ¬ NoMaxOrder (Fin 3) ∧ ¬ NoMaxOrder Bool := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, hb⟩ := @exists_gt _ _ h (2 : Fin 3)
    revert hb; revert b; decide
  · obtain ⟨b, hb⟩ := @exists_gt _ _ h true
    revert hb; revert b; decide
-- Statement: ZP-A's induced order on `MachinePhase`: ⊥ of `MachinePhase` is `c₀` and is covered,
-- `c₁` is maximal, and `NoMaxOrder` fails.
example : letI := ZeroParadox.zpSemilatticeSup ZeroParadox.MachinePhase
    letI := ZeroParadox.zpOrderBot ZeroParadox.MachinePhase
    (⊥ : ZeroParadox.MachinePhase) = ZeroParadox.c₀ ∧ ZeroParadox.BotCovered ZeroParadox.MachinePhase ∧
      IsMax ZeroParadox.c₁ ∧ ¬ NoMaxOrder ZeroParadox.MachinePhase := by
  letI := ZeroParadox.zpSemilatticeSup ZeroParadox.MachinePhase
  letI := ZeroParadox.zpOrderBot ZeroParadox.MachinePhase
  refine ⟨rfl, ⟨ZeroParadox.c₁, ⟨rfl, by decide⟩, fun c h1 h2 => ?_⟩, fun b _ => ?_, fun h => ?_⟩
  · cases c
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  · cases b
    · show ZeroParadox.ZPSemilattice.join ZeroParadox.c₀ ZeroParadox.c₁ = ZeroParadox.c₁; rfl
    · exact le_rfl
  · obtain ⟨b, hb⟩ := @exists_gt _ _ h ZeroParadox.c₁
    cases b
    · exact absurd hb.1 (by decide)
    · exact lt_irrefl _ hb
-- Reading: CARRIER, one boundary model, two orders: below, the floor has a cover; above, the floor
-- is the top and covers nothing.
#check @ZeroParadox.phase_floor_covBy_snap      -- Statement: floor-below order: the floor is covered by the snap
#check @ZeroParadox.phaseEquivWithTop_floor_covers_nothing -- Statement: floor-above order: the floor is top, and covers nothing

/-! ### § V. The up-and-over shape's climbing kind, an order-theoretic presentation -/
#check @ZeroParadox.UpAndOver                   -- Statement: closure, corner, a cover at every non-maximal landing; `UpAndOver.toMotion` (OVER every cover) climbs and never loops (§ I, `toMotion_climb`, `toMotion_not_loop`). Reading: the loop kind is presented by `Motion.Loop`
#check @ZeroParadox.ordinalUpAndOver            -- Statement: member `Ordinal`
#check @ZeroParadox.nonempty_upAndOver_dual_of_covBy -- Statement: with decidable `≤`, a least point `e` and a cover `b ⋖ a` with `b ≠ e` give a member `αᵒᵈ`
#check @ZeroParadox.MemGraph.nonempty_upAndOver_hset2 -- Statement: member `(HSet 2)ᵒᵈ`; by `no_upAndOver_prune` no member there has pruning as UP
-- Statement: non-member `Bool`.
example : IsEmpty (ZeroParadox.UpAndOver Bool) := ⟨fun U => by
  obtain ⟨y, b, -, hb, hne⟩ := U.corner
  have hbt : b = true := by
    cases b
    · exact absurd hb.lt (by cases y <;> decide)
    · rfl
  subst hbt
  exact hne U.up.isClosed_top.closure_eq⟩

/-! ### § VI. ℤ_[2]'s 0, two coordinates, both indexed -/
#check @PadicInt.valuation_zero                 -- Statement: Mathlib, `PadicInt.valuation 0 = 0`
-- Reading: a totalization convention.
-- Statement: under that convention ℤ_[2]'s 0 and its unit 1 both read 0.
example : PadicInt.valuation (0 : ℤ_[2]) = 0 ∧ PadicInt.valuation (1 : ℤ_[2]) = 0 :=
  ⟨PadicInt.valuation_zero, PadicInt.valuation_one⟩
#check @ZeroParadox.addVal_bot                  -- Statement: an additive valuation sends 0 to ⊤
-- Statement: at ℤ_[2]'s 0 the ℕ-valued valuation reads 0 and the additive valuation reads ⊤.
-- Reading: the additive valuation presents that 0 as the adjoined top; the natural-number reading 0 is
-- Mathlib's totalization value, shared with every unit.
example : PadicInt.valuation (0 : ℤ_[2]) = 0 ∧
    multiplicity_addValuation PadicInt.prime_p (0 : ℤ_[2]) = ⊤ :=
  ⟨PadicInt.valuation_zero, ZeroParadox.addVal_bot _⟩
-- Statement: every unit of ℤ_[2] reads 0 under the ℕ-valued valuation.
example (u : ℤ_[2]ˣ) : PadicInt.valuation (u : ℤ_[2]) = 0 := by
  have h := PadicInt.valuation_mul u.ne_zero (u⁻¹).ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  omega

/-! ### § VII. Runs, beside the die — commitments as hypotheses -/
#check @ZeroParadox.t_snap_given                -- Statement: CC-1 `hcc1` and occurrence `hocc` as hypotheses
#check @ZeroParadox.t_snap_given_cover          -- Statement: and the cover `hcov` as a third
#check @ZeroParadox.tsnap_holds_but_nothing_moves -- Statement: the shape holds where nothing moves
#check @ZeroParadox.natInf_not_botHasFirstStep  -- Statement: CONTROL: on ℕ∞ under `instNatInfZPS` (join `min`), ⊥ of that semilattice has no first step (`BotHasFirstStep`)
-- Statement: CONTROL, the same carrier: ⊥ of ℕ∞ under `min` is the unique point of valuation ⊤ and has
-- no first step, so the first step does not follow from a unique valuation-⊤ point.
example : (ZeroParadox.ValuationStructure.val (ZeroParadox.ZPSemilattice.bot : ℕ∞) = ⊤ ∧
      ∀ x : ℕ∞, ZeroParadox.ValuationStructure.val x = ⊤ → x = ZeroParadox.ZPSemilattice.bot) ∧
    ¬ ZeroParadox.BotHasFirstStep ℕ∞ :=
  ⟨⟨ZeroParadox.ValuationStructure.val_bot, ZeroParadox.ValuationStructure.val_unique⟩,
    ZeroParadox.natInf_not_botHasFirstStep⟩

/-! ### § VIII. Stages and one shared closure — two faces, co-witnesses -/
#check @ZeroParadox.Motion.StageClosure         -- Statement: no stage is a landing, and UP sends every stage to one value `c`, possibly undefined
#check @ZeroParadox.Motion.UpStepInvariant      -- Statement: the premise form: UP unchanged along every step
#check @ZeroParadox.Motion.up_run_const         -- Statement: UP unchanged along steps ⇒ UP constant along a run; one way
#check @ZeroParadox.Motion.stageClosure_of_run  -- Statement: and a run with no landing among its stages has the shape
#check @ZeroParadox.Motion.StageClosure.isLanding_of_mem -- Statement: over a nonempty stage set, a defined closure is a landing
#check @ZeroParadox.Motion.StageClosure.not_mem_of_mem -- Statement: over a nonempty stage set, a defined closure is not a stage
-- Statement: `not_mem_of_mem`'s nonempty premise is redundant: `y ∈ S` supplies it.
example {α : Type} {M : ZeroParadox.Motion α} {S : Set α} {c : Part α} (h : M.StageClosure S c)
    {y : α} (hy : y ∈ c) : y ∉ S :=
  fun hyS => h.not_mem_of_mem ⟨y, hyS⟩ hy hyS
#check @ZeroParadox.Motion.StageClosure.unique  -- Statement: a nonempty stage set has at most one closure
-- Statement: over the empty stage set every value is a closure of every motion.
example {α : Type} (M : ZeroParadox.Motion α) (c : Part α) : M.StageClosure ∅ c :=
  fun _ hs => absurd hs (Set.notMem_empty _)
-- Statement: so `unique` needs its nonempty premise: on any inhabited carrier, `Part.none` and
-- `Part.some default` are two different closures of the empty stage set.
example {α : Type} [Inhabited α] (M : ZeroParadox.Motion α) :
    M.StageClosure ∅ Part.none ∧ M.StageClosure ∅ (Part.some default) ∧
      (Part.none : Part α) ≠ Part.some default :=
  ⟨fun _ hs => absurd hs (Set.notMem_empty _), fun _ hs => absurd hs (Set.notMem_empty _),
    fun h => Part.notMem_none (default : α) (h ▸ Part.mem_some default)⟩
-- Statement: and `isLanding_of_mem` needs it: on ℕ, a defined closure of the empty stage set that is
-- not a landing.
example : ∃ M : ZeroParadox.Motion ℕ, M.StageClosure ∅ (Part.some 1) ∧ ¬ M.IsLanding 1 :=
  ⟨⟨fun _ => Part.some 0, fun _ _ h => by rw [Part.mem_some_iff] at h ⊢; exact h, fun _ _ => False⟩,
    fun _ hs => absurd hs (Set.notMem_empty _), fun h => by simp [ZeroParadox.Motion.IsLanding] at h⟩
#check @ZeroParadox.Motion.RunsClose            -- Statement: the derived form: every landing-free run has the shape, closure `up (s 0)`
#check @ZeroParadox.Motion.runsClose_of_upStepInvariant -- Statement: premise form ⇒ derived form; one way
-- Statement: the converse fails: on ℕ, UP rounds up to even and OVER adds one; no run is
-- landing-free (of two consecutive stages one is even), so `RunsClose` holds, while UP changes
-- along the step `2 → 3`.
example :
    (ZeroParadox.Motion.ofTotal (fun n : ℕ => n + n % 2)
      (fun n => show (n + n % 2) + (n + n % 2) % 2 = n + n % 2 by omega)
      (fun a b => b = a + 1)).RunsClose ∧
    ¬ (ZeroParadox.Motion.ofTotal (fun n : ℕ => n + n % 2)
      (fun n => show (n + n % 2) + (n + n % 2) % 2 = n + n % 2 by omega)
      (fun a b => b = a + 1)).UpStepInvariant := by
  refine ⟨fun s hs hint => ?_, fun h => absurd (Part.some_inj.1 (h 2 3 rfl)) (by decide)⟩
  exfalso
  have h0 : ¬ s 0 = s 0 + s 0 % 2 := fun h => hint 0 (Part.mem_some_iff.2 h)
  have h1 : ¬ s 1 = s 1 + s 1 % 2 := fun h => hint 1 (Part.mem_some_iff.2 h)
  have e : s 1 = s 0 + 1 := hs 0
  rw [e] at h1
  omega
#check @ZeroParadox.Motion.RunClosure           -- Statement: the run form: `s` is a run and its range has the shape
#check @ZeroParadox.Motion.RunClosure.stageClosure -- Statement: run form ⇒ set form; one way
-- Statement: CONTROL: with the empty step on ℕ, `id` is not a run, so the run form fails at every
-- `c`.
example : ∀ c : Part ℕ, ¬ (ZeroParadox.Motion.ofTotal (id : ℕ → ℕ) (fun _ => rfl)
    (fun _ _ => False)).RunClosure id c :=
  fun _ ⟨h, _⟩ => h 0
#check @ZeroParadox.Motion.three_of_not_runClose -- Statement: if no stage of `s` is a landing and `up (s n) ≠ up (s 0)` for some `n`, the carrier has three distinct points (`[propext, Classical.choice, Quot.sound]`, the choice in a case split on definedness; not statement-carried, control measured 2026-10-28)
#check @ZeroParadox.Motion.four_of_not_runClose -- Statement: with UP total, four distinct points (`[propext, Quot.sound]`)
-- Statement: the bounds are met: some motion on `Fin 3` fails `RunsClose`. The proof's witness has
-- UP `0, 2 ↦ 2`, undefined at `1`, OVER `0 ↔ 1`, and the landing-free run `0, 1, 0, …`.
example : ∃ M : ZeroParadox.Motion (Fin 3), ¬ M.RunsClose := by
  let u : Fin 3 → Option (Fin 3) := fun x => if x = 1 then none else some 2
  have hu : ∀ x y, y ∈ u x → y ∈ u y := by decide
  refine ⟨ZeroParadox.Motion.ofOption u hu (fun a b => a ≠ b ∧ a ≠ 2 ∧ b ≠ 2), fun h => ?_⟩
  let s : ℕ → Fin 3 := fun n => if n % 2 = 0 then 0 else 1
  have hs : (ZeroParadox.Motion.ofOption u hu (fun a b => a ≠ b ∧ a ≠ 2 ∧ b ≠ 2)).IsRun s :=
    fun n => by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have : (n + 1) % 2 = 1 := by omega
        simp only [s, h, this]
        show (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2
        decide
      · have : (n + 1) % 2 = 0 := by omega
        simp only [s, h, this]
        show (1 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2
        decide
  have hint : ∀ n, ¬ (ZeroParadox.Motion.ofOption u hu
      (fun a b => a ≠ b ∧ a ≠ 2 ∧ b ≠ 2)).IsLanding (s n) := fun n hl => by
    change s n ∈ Part.ofOption (u (s n)) at hl
    rw [Part.mem_ofOption] at hl
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [s, u, h] at hl
  have hc := (h s hs hint) 1 ⟨1, rfl⟩
  have e : Part.ofOption (u 1) = Part.ofOption (u 0) := hc.2
  have : (2 : Fin 3) ∈ Part.ofOption (u 0) := Part.mem_ofOption.2 rfl
  rw [← e, Part.mem_ofOption] at this
  exact absurd this (by decide)
-- Statement: with UP total: some motion on `Fin 4` has total UP and fails `RunsClose`. The proof's
-- witness has UP `0 ↦ 2`, `1 ↦ 3`, `2`, `3` fixed, OVER `0 ↔ 1`.
example : ∃ M : ZeroParadox.Motion (Fin 4), M.UpTotal ∧ ¬ M.RunsClose := by
  let r : Fin 4 → Fin 4 := fun x => if x = 0 then 2 else if x = 1 then 3 else x
  have hr : ∀ x, r (r x) = r x := by decide
  refine ⟨ZeroParadox.Motion.ofTotal r hr (fun a b => a ≠ b ∧ a.val < 2 ∧ b.val < 2),
    ZeroParadox.Motion.ofTotal_upTotal _ _ _, fun h => ?_⟩
  let s : ℕ → Fin 4 := fun n => if n % 2 = 0 then 0 else 1
  have hs : (ZeroParadox.Motion.ofTotal r hr (fun a b => a ≠ b ∧ a.val < 2 ∧ b.val < 2)).IsRun s :=
    fun n => by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have : (n + 1) % 2 = 1 := by omega
        simp only [s, h, this]
        show (0 : Fin 4) ≠ 1 ∧ (0 : Fin 4).val < 2 ∧ (1 : Fin 4).val < 2
        decide
      · have : (n + 1) % 2 = 0 := by omega
        simp only [s, h, this]
        show (1 : Fin 4) ≠ 0 ∧ (1 : Fin 4).val < 2 ∧ (0 : Fin 4).val < 2
        decide
  have hint : ∀ n, ¬ (ZeroParadox.Motion.ofTotal r hr
      (fun a b => a ≠ b ∧ a.val < 2 ∧ b.val < 2)).IsLanding (s n) := fun n hl => by
    have := Part.mem_some_iff.1 hl
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [s, r, h] at this
  have hc := (h s hs hint) 1 ⟨1, rfl⟩
  have e : Part.some (r 1) = Part.some (r 0) := hc.2
  exact absurd (Part.some_inj.1 e) (by decide)
-- Reading: the two faces below are co-witnesses of one shape; no identity between `Ordinal` and a
-- machine's configurations is claimed, and no claim that an undefined closure is the corpus's pole.
#check @ZeroParadox.ordinalTowerMotion          -- Statement: on `Ordinal`, UP `nfp (ω^·)`, OVER `a ↦ ω^a`
#check @ZeroParadox.ordinalTowerMotion_upStepInvariant -- Statement: member of the premise form
#check @ZeroParadox.ordinalTowerMotion_stageClosure -- Statement: the tower stages `(ω^·)^[n] 0` close at ε₀
#check @ZeroParadox.ordinalTowerMotion_runClosure -- Statement: and the tower is a member of the run form too
-- Statement: those stages are `fundamentalSeq`.
example (n : ℕ) : ZeroParadox.fundamentalSeq n = (fun a : Ordinal => Ordinal.omega0 ^ a)^[n] 0 := rfl
-- Statement: ε₀ is a landing of the ordinal motion: the closure lies in the carrier.
example : ZeroParadox.ordinalTowerMotion.IsLanding (Ordinal.epsilon 0) :=
  (ZeroParadox.ordinalTowerMotion_isLanding_iff _).2 (Ordinal.omega0_opow_epsilon 0)
-- Statement: ⊥ < ε₀ in `Ordinal`, through the die: ⊥ of `Ordinal` is stage 0 of the tower, and a
-- defined closure is not a stage (`StageClosure.not_mem_of_mem`). The direct proofs are
-- `epsilon0_ne_bot` and `epsilon0_ne_zero`; this re-derives them at every universe, not a stronger fact.
example : (⊥ : Ordinal.{u}) < Ordinal.epsilon 0 := by
  refine bot_lt_iff_ne_bot.2 fun h => ?_
  have hne : (Set.range fun n => (fun a : Ordinal.{u} => Ordinal.omega0 ^ a)^[n] 0).Nonempty :=
    ⟨_, 0, rfl⟩
  apply ZeroParadox.ordinalTowerMotion_stageClosure.{u}.not_mem_of_mem hne (Part.mem_some _)
  exact ⟨0, by simp [h]⟩
#check @Ordinal.iterate_omega0_opow_lt_epsilon_zero -- Statement: Mathlib: every tower stage `(ω^·)^[n] 0` is `< ε₀`; at `n = 0` the stage is 0, ⊥ of `Ordinal`
-- Statement: on `E0Note` the zero notation is below ⊤ of `E0Note` in the carrier's own order, decided
-- by evaluation (`e0Coe_lt_top` for every notation), and `e0Repr` sends ⊤ to ε₀ and the zero
-- notation to 0. `<` on `E0Note` does not track `<` on `Ordinal` in general (the comparator `example`
-- after `e0Repr_not_injective` in `ZeroParadox/Ordinal/PricedInterface.lean`), and `e0Repr` is
-- `noncomputable`.
example : ZeroParadox.e0Coe 0 < (⊤ : ZeroParadox.E0Note) ∧
    ZeroParadox.e0Repr ⊤ = Ordinal.epsilon 0 ∧ ZeroParadox.e0Repr (ZeroParadox.e0Coe 0) = 0 :=
  ⟨by decide, rfl, by simp⟩
#check @ZeroParadox.nothing_between_is_a_step   -- Statement: no ordinal below ε₀ is fixed by `α ↦ ω^α`
#check @ZeroParadox.nfp_seed_independent_below_epsilon0 -- Statement: every seed at or below ε₀ closes at ε₀
#check @ZeroParadox.ordinalCornerStep            -- Statement: OVER `succ` then UP `nfp (ω^·)`, as one map on `Ordinal`
-- Statement: it is the corner composite of `ordinalSuccMotion`: `a` steps to `succ a`, and UP sends
-- `succ a` to `ordinalCornerStep a`.
example (a : Ordinal.{u}) : ZeroParadox.ordinalSuccMotion.{u}.step a (Order.succ a) ∧
    ZeroParadox.ordinalCornerStep a ∈ ZeroParadox.ordinalSuccMotion.{u}.up (Order.succ a) :=
  ⟨rfl, Part.mem_some _⟩
#check @ZeroParadox.lt_ordinalCornerStep         -- Statement: it moves every ordinal strictly up
-- Statement: CONTROL, finite: on a nonempty finite preorder no map moves every point strictly up (its
-- iterates from a point would be strictly increasing, hence one-to-one on ℕ).
example {α : Type} [Preorder α] [Finite α] [Nonempty α] (f : α → α) : ¬ ∀ x, x < f x := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  have hm : StrictMono (fun n => f^[n] x) := strictMono_nat_of_lt_succ fun n => by
    rw [Function.iterate_succ_apply']; exact h _
  exact not_finite_iff_infinite.2 (Infinite.of_injective _ hm.injective) ‹_›
#check @ZeroParadox.ordinalCornerStep_iterate    -- Statement: iterated `n + 1` times from 0, ⊥ of `Ordinal`, it gives `ε_n`
-- Statement: the `n`-th iterate from 0 is ⊥ of its own `Set.Ici`, and the `n + 1`-th is strictly
-- above it.
example (n : ℕ) :
    ((⊥ : Set.Ici (ZeroParadox.ordinalCornerStep^[n] (0 : Ordinal.{u}))) : Ordinal.{u}) =
        ZeroParadox.ordinalCornerStep^[n] 0 ∧
      ZeroParadox.ordinalCornerStep^[n] (0 : Ordinal.{u}) < ZeroParadox.ordinalCornerStep^[n + 1] 0 :=
  ⟨rfl, by rw [Function.iterate_succ_apply']; exact ZeroParadox.lt_ordinalCornerStep _⟩
-- Reading: the die supplies an index, the number `n` of corner steps from ⊥ of `Ordinal`, and a
-- direction, strictly up. That the `n`-th iterate is a bottom is stated of the carrier `Set.Ici`;
-- the motion restricted there is `ordinalView n` (`Motion.restrict`, § XVIII). At `n = 1` the value is ε₀,
-- ⊥ of `Set.Ici ε₀` and not ⊥ of `Ordinal` (`epsilon0_ne_bot`). The iterates are distinct values
-- (strictly increasing); reading each as the bottom the snap-arc returns to is a commitment, not shown
-- here, and `t_iz_limit_is_new_null` is the role half only.
#check @ZeroParadox.runMotion                   -- Statement: on configurations of `f : σ → Option σ`, UP `StateTransition.eval f`, OVER one step
#check @ZeroParadox.runMotion_upStepInvariant   -- Statement: member of the premise form
#check @ZeroParadox.runMotion_stageClosure      -- Statement: the not-yet-halted configurations reachable from `a` close at `eval f a`
#check @StateTransition.reaches_eval            -- Statement: Mathlib, `Reaches f a b → eval f a = eval f b`
#check @PFun.fix_fwd_eq                         -- Statement: Mathlib, `Sum.inr a' ∈ f a → f.fix a = f.fix a'`; `eval` is a `PFun.fix`
-- Reading: Mathlib's docstring calls `PFun.fix` the "first return map"; `fix_fwd_eq` is the `Part`
-- case of the Elgot fixpoint law (Goncharov, Jakob, Neves, arXiv:1807.01053, Def. 5, p. 22:7; cited).
-- Reading: for a step RELATION that iteration lands in the powerset, a set of results (ibid.,
-- Example 6, item 1, p. 22:7), not one landing; here `UpStepInvariant` supplies the single closure, one
-- way: premise ⇒ one closure (`stageClosure_of_run`); the converse control above fails.
-- Statement: HALTING member: `n ↦ n + 1` below 3, halted at 3; the stages `0, 1, 2` close at 3.
example : (ZeroParadox.runMotion (fun n : ℕ => if n < 3 then some (n + 1) else none)).StageClosure
    {0, 1, 2} (Part.some 3) := by
  let g : ℕ → Option ℕ := fun n => if n < 3 then some (n + 1) else none
  have r2 : StateTransition.Reaches g 2 3 := Relation.ReflTransGen.single rfl
  have r1 : StateTransition.Reaches g 1 3 := Relation.ReflTransGen.head rfl r2
  have r0 : StateTransition.Reaches g 0 3 := Relation.ReflTransGen.head rfl r1
  have h3 : g 3 = none := rfl
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  refine ⟨fun hl => ?_, ?_⟩
  · have := (ZeroParadox.runMotion_isLanding_iff g s).1 hl
    rcases hs with rfl | rfl | rfl <;> simp [g] at this
  · show StateTransition.eval g s = Part.some 3
    rcases hs with rfl | rfl | rfl
    · exact Part.eq_some_iff.2 (StateTransition.mem_eval.2 ⟨r0, h3⟩)
    · exact Part.eq_some_iff.2 (StateTransition.mem_eval.2 ⟨r1, h3⟩)
    · exact Part.eq_some_iff.2 (StateTransition.mem_eval.2 ⟨r2, h3⟩)
-- Statement: and that machine has no run, so it is a member of the set form and of no run form.
example : ¬ ∃ s : ℕ → ℕ,
    (ZeroParadox.runMotion (fun n : ℕ => if n < 3 then some (n + 1) else none)).IsRun s := by
  rintro ⟨s, hs⟩
  have step : ∀ n, s n < 3 ∧ s (n + 1) = s n + 1 := fun n => by
    have h : s (n + 1) ∈ (if s n < 3 then some (s n + 1) else none) := hs n
    by_cases hlt : s n < 3
    · rw [if_pos hlt] at h
      exact ⟨hlt, (Option.mem_some_iff.1 h).symm⟩
    · rw [if_neg hlt] at h
      simp at h
  have grow : ∀ n, n ≤ s n := fun n => by
    induction n with
    | zero => omega
    | succ n ih => have := (step n).2; omega
  have := (step 3).1
  have := grow 3
  omega
-- Statement: DIVERGENT member: `n ↦ n + 1` forever; every `n` is a stage and the closure is undefined.
example : (ZeroParadox.runMotion (fun n : ℕ => some (n + 1))).StageClosure Set.univ
    (StateTransition.eval (fun n : ℕ => some (n + 1)) 0) ∧
    ¬ (StateTransition.eval (fun n : ℕ => some (n + 1)) 0).Dom := by
  have reach : ∀ n, StateTransition.Reaches (fun n : ℕ => some (n + 1)) 0 n := fun n => by
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail rfl
  refine ⟨fun s _ => ⟨fun hl => ?_, (StateTransition.reaches_eval (reach s)).symm⟩, ?_⟩
  · have := (ZeroParadox.runMotion_isLanding_iff _ s).1 hl
    simp at this
  · exact (ZeroParadox.runMotion_run_diverges (fun n : ℕ => some (n + 1)) (s := id)
      (fun _ => rfl)).2
#check @ZeroParadox.runMotion_run_diverges      -- Statement: along a run of the motion no stage is a landing and the closure is undefined
#check @ZeroParadox.mem_eval_codeStepOpt_iff    -- Statement: `done x ∈ eval codeStepOpt (ev c n halt)` iff `x ∈ eval c n` (`ZeroParadox/Computability/OffsetReader.lean` § II)
#check @ZeroParadox.isRun_codeStep_eq           -- Statement: every run `r` of `Motion.ofFun codeStep` is `t ↦ codeRun t (r 0)`
-- Reading: two run forms for one machine. With the total step `codeStep` a halting run stutters at
-- `done` and is a `Motion.IsRun`; with `codeStepOpt` it is a member of the set form (UP at the start is
-- defined) and of no run form, by `runMotion_run_diverges` (the control in OffsetReader § II).
-- Statement: the delay face: for `f a = some b`, the delayed runs from `a` and from `b` are weakly
-- bisimilar (Mathlib `Computation.Equiv`); the proof unfolds the step as one `think`.
example {σ : Type} (f : σ → Option σ) {a b : σ} (h : f a = some b) :
    Computation.Equiv (Computation.corec (fun s => (f s).elim (Sum.inl s) Sum.inr) a)
      (Computation.corec (fun s => (f s).elim (Sum.inl s) Sum.inr) b) := by
  have e : Computation.destruct (Computation.corec (fun s => (f s).elim (Sum.inl s) Sum.inr) a) =
      Sum.inr (Computation.corec (fun s => (f s).elim (Sum.inl s) Sum.inr) b) := by
    rw [Computation.corec_eq, h]; rfl
  rw [Computation.destruct_eq_think e]
  exact Computation.think_equiv _
-- Statement: NON-MEMBER, stages closing at different values: on ℕ, UP rounds up to even and OVER adds
-- one; `1` closes at 2 and `3` at 4.
example :
    ¬ ∃ c, (ZeroParadox.Motion.ofTotal (fun n : ℕ => n + n % 2)
      (fun n => show (n + n % 2) + (n + n % 2) % 2 = n + n % 2 by omega)
      (fun a b => b = a + 1)).StageClosure {1, 3} c := fun ⟨_, hc⟩ =>
  absurd (Part.some_inj.1 ((hc 1 (by simp)).2.trans (hc 3 (by simp)).2.symm)) (by decide)
-- Statement: NON-MEMBER, a stage that is a landing: the tower stages together with ε₀.
example : ¬ ∃ c, ZeroParadox.ordinalTowerMotion.StageClosure
    (insert (Ordinal.epsilon 0) (Set.range fun n => (fun a : Ordinal => Ordinal.omega0 ^ a)^[n] 0)) c :=
  fun ⟨_, hc⟩ => (hc _ (Set.mem_insert _ _)).1
    ((ZeroParadox.ordinalTowerMotion_isLanding_iff _).2 (Ordinal.omega0_opow_epsilon 0))
-- Statement: under `ordinalSuccMotion`, 0, ⊥ of `Ordinal.{0}`, does not step to itself, steps
-- elsewhere (to `succ 0`), and is not a landing (UP sends it to `nfp (ω^·) 0 ≠ 0`).
example : ¬ ZeroParadox.ordinalSuccMotion.{0}.step 0 0 ∧ ZeroParadox.ordinalSuccMotion.{0}.LeavesAt 0 ∧
    ¬ ZeroParadox.ordinalSuccMotion.{0}.IsLanding 0 := by
  refine ⟨fun h => ?_, ⟨Order.succ 0, rfl, (Order.lt_succ 0).ne'⟩, fun h => ?_⟩
  · have h' : (0 : Ordinal) = Order.succ 0 := h
    exact (Order.lt_succ (0 : Ordinal)).ne h'
  · have h' : (0 : Ordinal) = Ordinal.nfp (fun a => Ordinal.omega0 ^ a) 0 := Part.mem_some_iff.1 h
    have := Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) (0 : Ordinal)
    rw [← h', Ordinal.opow_zero] at this
    exact one_ne_zero this

/-! ### § IX. The registration switch — is closure-definedness data? -/
#check @ZeroParadox.Motion.RegisteredComputable -- Statement: (a) a computable `Bool` test decides where UP is defined
#check @ZeroParadox.Motion.RegisteredDecidable  -- Statement: (b) a `Decidable` family on where UP is defined
#check @ZeroParadox.Motion.registeredDecidable_of_registeredComputable -- Statement: (a) ⇒ (b); one way
#check @ZeroParadox.Motion.registeredDecidable_of_classical -- Statement: under `classical` every motion is in (b), so (b) has no non-member there
#check @ZeroParadox.Motion.ofOption             -- Statement: a motion from an `Option`-valued UP, via `Part.ofOption`
#check @ZeroParadox.Motion.ofOption_registeredDecidable -- Statement: an `Option` presentation is in (b), with no axiom of choice
#check @ZeroParadox.Motion.ofOption_registeredComputable -- Statement: and in (a) when its `Option` map is computable
#check @ZeroParadox.Motion.registeredComputable_of_upTotal -- Statement: members of (a): every total motion on a `[Primcodable α]` carrier; the total ordinal tower is not one (below)
#check @ZeroParadox.Motion.registeredDecidable_of_upTotal -- Statement: members of (b): every total motion
-- Statement: the ordinal tower is a member of (b).
example : ZeroParadox.ordinalTowerMotion.RegisteredDecidable :=
  ZeroParadox.Motion.registeredDecidable_of_upTotal (ZeroParadox.Motion.ofTotal_upTotal _ _ _)
-- Statement: (a) takes `[Primcodable α]`, and `Ordinal` has no `Primcodable` structure (it is uncountable).
example : IsEmpty (Primcodable Ordinal) :=
  ⟨fun h => (Uncountable.not_countable : ¬ Countable Ordinal) (@Encodable.countable _ h.toEncodable)⟩
-- Statement: (a) with an `ℕ`-valued test in place of the `Bool` one: if UP is total on a
-- `[Primcodable α]` carrier, some computable `d : α → ℕ` has `d a = 1` exactly where UP is
-- defined. The proof, like `registeredComputable_of_upTotal`'s, uses `Computable.const`, whose
-- footprint, printed next, includes `Classical.choice`.
example {α : Type} [Primcodable α] (M : ZeroParadox.Motion α) (h : M.UpTotal) :
    ∃ d : α → ℕ, Computable d ∧ ∀ a, d a = 1 ↔ (M.up a).Dom :=
  ⟨fun _ => 1, Computable.const 1, fun _ => ⟨fun _ => h _, fun _ => rfl⟩⟩
#check @Computable.const                         -- Statement: Mathlib, a constant map is computable; its footprint is printed next
#print axioms Computable.const
-- Reading: so this proof's footprint includes `Classical.choice`; no footprint is claimed here for
-- the `ℕ`-valued statement itself.
-- Statement: statement controls, one per codomain: each assumes only a computable map out of `ℕ`.
-- Elaborated, the `Bool` one names `Primcodable.bool` for its codomain and the `ℕ` one names
-- `Primcodable.ofDenumerable ℕ Denumerable.nat` on both sides; the footprints of those constants and
-- of `Computable` are printed next, and of them only `Primcodable.bool` carries `Classical.choice`.
example (_h : ∃ d : ℕ → Bool, Computable d) : True := trivial
example (_h : ∃ d : ℕ → ℕ, Computable d) : True := trivial
#print axioms Primcodable.bool
#print axioms Primcodable.ofDenumerable
#print axioms Denumerable.nat
#print axioms Computable
#check @ZeroParadox.no_computable_registration_at_kleene_floor -- Statement: no computable test decides self-halting on `Nat.Partrec.Code`
-- Statement: NON-MEMBER of (a): on `Nat.Partrec.Code`, UP defined (and fixing `c`) where `c` halts on
-- its own code.
example : ∃ M : ZeroParadox.Motion Nat.Partrec.Code,
    (∀ c, M.up c = (Nat.Partrec.Code.eval c (Encodable.encode c)).map (fun _ => c)) ∧
    ¬ M.RegisteredComputable := by
  refine ⟨⟨fun c => (Nat.Partrec.Code.eval c (Encodable.encode c)).map (fun _ => c),
    fun x y h => ?_, fun _ _ => False⟩, fun _ => rfl, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff _).1 h
    exact Part.mem_map _ ha
  · rintro ⟨d, hdc, hd⟩
    exact ZeroParadox.no_computable_registration_at_kleene_floor ⟨d, hdc, fun c => hd c⟩
-- Reading: three presentations of UP: `Option` (definedness decided), the delay type (Capretta, LMCS
-- 1(2) 2005, Def. 3.1, p. 8; Mathlib `Computation`; p. 9: "A^ν is not isomorphic to A + 1 ...
-- because divergence is undecidable"), and `Part` (definedness a proposition). One chain runs
-- `Option ℕ` → `NInf` → `Part ℕ`, its middle the delay type at `Unit` (`NInf ≃ Computation Unit`,
-- `ninfEquivComp`), not at `ℕ`: § XXVII.
#check @Part.ofOption                           -- Statement: Mathlib, `Option α → Part α`; free
#check @Part.toOption                           -- Statement: Mathlib, `Part α → Option α`, given `[Decidable o.Dom]`
#check @Part.equivOption                        -- Statement: Mathlib, `Part α ≃ Option α`, noncomputable
#check @ZeroParadox.registeredDecider           -- Statement: an `Option` decides its own `none`, with `propext` only, no `Classical.choice`
#check @ZeroParadox.em_of_poleDiscriminator     -- Statement: a total test of definedness on `Part Unit` gives excluded middle
#check @ZeroParadox.em_of_choiceFragment        -- Statement: the two-element choice fragment gives excluded middle
#check @ZeroParadox.select_of_decidable         -- Statement: a decidable inhabited predicate on `Bool` has a witness computed by `if`
#check @ZeroParadox.Motion.em_of_registeredDecidable -- Statement: if every motion on every `α : Type` is registered, excluded middle holds; one way (the converse, given unique choice into `Bool`, is the `example` below)
-- Statement: the two-element choice fragment ⇒ every motion on every `α : Type` registered
-- (`[propext, Quot.sound]`).
example (h : ZeroParadox.ChoiceFragment) {α : Type} (M : ZeroParadox.Motion α) :
    M.RegisteredDecidable := by
  obtain ⟨ch, hch⟩ := h
  refine ⟨fun a => ?_⟩
  let p := (M.up a).Dom
  let A : Bool → Prop := fun b => b = true ∨ p
  let B : Bool → Prop := fun b => b = false ∨ p
  have hA := hch A ⟨true, Or.inl rfl⟩
  have hB := hch B ⟨false, Or.inl rfl⟩
  refine decidable_of_iff (ch A = ch B) ⟨fun e => ?_, fun hp => ?_⟩
  · rcases hA with h1 | h1
    · rcases hB with h2 | h2
      · exact absurd (e ▸ h1 : ch B = true) (by rw [h2]; decide)
      · exact h2
    · exact h1
  · have : A = B := funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    rw [this]
-- Statement: registering every motion on every `α : Type` ⇒ the two-element choice fragment (no axioms).
example (h : ∀ (α : Type) (M : ZeroParadox.Motion α), M.RegisteredDecidable) :
    ZeroParadox.ChoiceFragment := by
  let M : ZeroParadox.Motion (Bool → Prop) :=
    ⟨fun S => Part.mk (S true) (fun _ => S), fun _ _ hy => by
      obtain ⟨hd, rfl⟩ := hy; exact ⟨hd, rfl⟩, fun _ _ => False⟩
  obtain ⟨d⟩ := h _ M
  refine ⟨fun S => @decide (S true) (d S), fun S ⟨b, hb⟩ => ?_⟩
  show S (@decide (S true) (d S))
  cases hS : @decide (S true) (d S)
  · have : ¬ S true := @of_decide_eq_false _ (d S) hS
    cases b
    · exact hb
    · exact absurd hb this
  · exact @of_decide_eq_true _ (d S) hS
-- Statement: by `Motion.em_of_registeredDecidable`, the `example`s after it and `em_of_choiceFragment`,
-- registration on every `α : Type` and the fragment are inter-derivable and each gives excluded
-- middle, none of them using `Classical.choice` (footprints: the glosses above; the PurityChecks of
-- `ZeroParadox/Die.lean` and `ZeroParadox/Category/ExcludedMiddleBridge.lean`); `Part Unit` form:
-- `ZeroParadox/Valuation/PoleRegistration.lean` § II.
-- Statement: given unique choice into `Bool` as a hypothesis, registration on every `α : Type` and
-- excluded middle are inter-derivable (no axioms).
example (uc : ∀ P : Bool → Prop, (∃! b, P b) → {b : Bool // P b}) :
    (∀ (α : Type) (M : ZeroParadox.Motion α), M.RegisteredDecidable) ↔ ZeroParadox.ExcludedMiddle := by
  refine ⟨fun h p => ?_, fun hem α M => ⟨fun a => ?_⟩⟩
  · let M : ZeroParadox.Motion Unit :=
      ⟨fun _ => Part.mk p (fun _ => ()), fun _ _ hy => hy, fun _ _ => False⟩
    obtain ⟨d⟩ := h Unit M
    exact match d () with
      | isTrue hp => Or.inl hp
      | isFalse hn => Or.inr hn
  · have hu : ∃! b : Bool, (b = true ∧ (M.up a).Dom) ∨ (b = false ∧ ¬ (M.up a).Dom) := by
      rcases hem (M.up a).Dom with hp | hn
      · exact ⟨true, Or.inl ⟨rfl, hp⟩, fun _ hy => hy.elim And.left (fun h => absurd hp h.2)⟩
      · exact ⟨false, Or.inr ⟨rfl, hn⟩, fun _ hy => hy.elim (fun h => absurd h.2 hn) And.left⟩
    obtain ⟨b, hb⟩ := uc _ hu
    exact match b, hb with
      | true, hb => isTrue (hb.elim And.right (fun h => absurd h.1 (by decide)))
      | false, hb => isFalse (hb.elim (fun h => absurd h.1 (by decide)) And.right)
-- Reading (cited, not claimed): Escardó and Knapp, "Partial Elements and Recursion via Dominances in
-- Univalent Type Theory", CSL 2017, LIPIcs 82: § 2.2, p. 21:4, "The assertion that every partial
-- element is defined or else undefined is equivalent to the principle of excluded middle (every
-- proposition is inhabited or empty)", and § 2.7, p. 21:6, "L X ≃ X + 1 iff the canonical map 2 → Ω
-- is an equivalence iff excluded middle holds"; T. de Jong, arXiv:2407.06952, Prop. 5.7, p. 13, credits
-- the equivalence to their § 2.2. In Lean's `Prop`/`Type` split their excluded middle sits where `Decidable`
-- is data, under one outer `Nonempty`: `Nonempty (∀ p, Decidable p)`, equivalently the `Bool` choice
-- fragment (the second `example` after `ChoiceFragment` in
-- `ZeroParadox/Category/ExcludedMiddleBridge.lean`), and the PROVED legs above are instances of their
-- equivalence there: registration on every `α : Type` ⇔ the fragment. The `Prop`-valued
-- `ZeroParadox.ExcludedMiddle` is reached one way, and back with the unique-choice hypothesis of the
-- previous `example`; without it the converse is not established in Lean
-- (`ZeroParadox/Category/ChoiceCannotBe.md`). An instance of theirs, not a generalization.

/-! ### § X. The OVER leg's WHICH — selection, in two variants -/
#check @ZeroParadox.Motion.SelectedData         -- Statement: (a) at every point with a successor, a successor chosen as data
#check @ZeroParadox.Motion.SelectedTotal        -- Statement: (b) one map choosing a successor at every point that has one
#check @ZeroParadox.Motion.selectedData_of_selectedTotal -- Statement: (b) ⇒ (a); one way
#check @ZeroParadox.Motion.selectedTotal_of_selectedData -- Statement: (a) ⇒ (b), given a decision at every point of whether a successor exists
#check @ZeroParadox.Motion.selectedTotal_of_classical -- Statement: under `classical` every motion is in (b), so neither variant has a non-member there
#check @ZeroParadox.Motion.selectedTotal_of_fun -- Statement: a step given by a function is in (b)
#check @ZeroParadox.Motion.selectedTotal_of_option -- Statement: a step given by an `Option`-valued function is in (b)
-- Statement: members: the run motion of any `f : σ → Option σ`, and the ordinal tower motion.
example {σ : Type} (f : σ → Option σ) : (ZeroParadox.runMotion f).SelectedTotal :=
  ZeroParadox.Motion.selectedTotal_of_option f (fun _ _ => Iff.rfl)
example : ZeroParadox.ordinalTowerMotion.{0}.SelectedTotal :=
  ZeroParadox.Motion.selectedTotal_of_fun _ (fun _ _ => Iff.rfl)
-- Statement: (a) on every motion on every `α : Type` ⇒ the two-element choice fragment. The carrier is
-- `(Bool → Prop) × Bool` with OVER `(S, _) → (S, b)` when `S b`; both predicates of
-- `em_of_choiceFragment`'s pair are inhabited, so the selector decides `S true` as data
-- (`[propext, Quot.sound]`).
example (h : ∀ (α : Type) (M : ZeroParadox.Motion α), M.SelectedData) :
    ZeroParadox.ChoiceFragment := by
  obtain ⟨g⟩ := h _ (ZeroParadox.Motion.ofTotal id (fun _ => rfl)
    (fun x y : (Bool → Prop) × Bool => y.1 = x.1 ∧ x.1 y.2))
  let pick : ∀ S : Bool → Prop, (∃ b, S b) → Bool := fun S hS =>
    (g (S, true) (hS.elim fun b hb => ⟨(S, b), rfl, hb⟩)).1.2
  have spec : ∀ (S : Bool → Prop) (hS : ∃ b, S b), S (pick S hS) := fun S hS =>
    (g (S, true) (hS.elim fun b hb => ⟨(S, b), rfl, hb⟩)).2.2
  have cong : ∀ (X Y : Bool → Prop) hX hY, X = Y → pick X hX = pick Y hY := by
    intro X Y hX hY e; subst e; rfl
  have key : ∀ S : Bool → Prop, pick (fun b => b = true ∨ S true) ⟨true, Or.inl rfl⟩ =
      pick (fun b => b = false ∨ S true) ⟨false, Or.inl rfl⟩ ↔ S true := by
    intro S
    refine ⟨fun e => ?_, fun hp => cong _ _ ⟨true, Or.inl rfl⟩ ⟨false, Or.inl rfl⟩
      (funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩)⟩
    rcases spec (fun b => b = true ∨ S true) ⟨true, Or.inl rfl⟩ with h1 | h1
    · rcases spec (fun b => b = false ∨ S true) ⟨false, Or.inl rfl⟩ with h2 | h2
      · exact absurd (h1.symm.trans (e.trans h2)) (by decide)
      · exact h2
    · exact h1
  refine ⟨fun S => decide (pick (fun b => b = true ∨ S true) ⟨true, Or.inl rfl⟩ =
    pick (fun b => b = false ∨ S true) ⟨false, Or.inl rfl⟩), fun S ⟨b, hb⟩ => ?_⟩
  show S (decide (pick (fun b => b = true ∨ S true) ⟨true, Or.inl rfl⟩ =
    pick (fun b => b = false ∨ S true) ⟨false, Or.inl rfl⟩))
  cases hd : decide (pick (fun b => b = true ∨ S true) ⟨true, Or.inl rfl⟩ =
    pick (fun b => b = false ∨ S true) ⟨false, Or.inl rfl⟩)
  · have hn : ¬ S true := fun hp => absurd ((key S).2 hp) (of_decide_eq_false hd)
    cases b
    · exact hb
    · exact absurd hb hn
  · exact (key S).1 (of_decide_eq_true hd)
-- Reading (cited, not claimed): Diaconescu's argument as in the Rocq standard library,
-- `theories/Logic/Diaconescu.v` Part A (rocq-prover/stdlib, retrieved 2026-10-31), in its section
-- `PredExt_RelChoice_imp_EM`, which the file marks "kept for backwards compatibility"
-- (`pred_ext_and_rel_choice_imp_EM`, through `AC_bool_subset_to_bool`, a functional relation choosing
-- in every inhabited subset of `bool`); the current Part A theorem, `prop_ext_and_rel_choice_imp_EM`,
-- uses the pairs `(True, P)` and `(P, True)` instead. The file credits Diaconescu 1975 and Lacas
-- and Werner 1999. Run on the data side: there relational choice, a `Prop`, gives excluded middle;
-- here a selector given as data gives the fragment (the `example` above) and excluded middle
-- directly (`Motion.em_of_selectedData`, next line), the latter on that section's own two classes
-- `b = true ∨ p`, `b = false ∨ p`; an instance of theirs, not a generalization.
#check @ZeroParadox.Motion.em_of_selectedData -- Statement: (a) on every motion on every `α : Type` ⇒ excluded middle, directly
#check @ZeroParadox.Motion.lpo_of_selectedTotal_nat_boolStep -- Statement: (b) on every motion on `ℕ` with a `Bool`-valued step ⇒ the limited principle of omniscience (`[propext]`)
-- Statement: CONTROL: (a) there is free: a `Bool`-valued step on `ℕ` has a data selector, `Nat.find`.
example (r : ℕ → ℕ → Bool) :
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun a b => r a b = true)).SelectedData :=
  ⟨fun a h => ⟨Nat.find (p := fun b => r a b = true) h, Nat.find_spec (p := fun b => r a b = true) h⟩⟩
-- Statement: the same reduction lands on `ZeroParadox.LPO` (`ZeroParadox/Category/LawvereTaboo.lean`
-- § V).
example (h : ∀ r : ℕ → ℕ → Bool,
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun a b => r a b = true)).SelectedTotal) :
    ZeroParadox.LPO :=
  ZeroParadox.Motion.lpo_of_selectedTotal_nat_boolStep h
-- Reading: on `ℕ` with a `Bool`-valued step, a data selector is free and a total one costs the
-- limited principle of omniscience: the gap is deciding at each point whether a successor exists,
-- which is the search over the carrier.
-- Statement: with the fragment, (a) at any motion gives (b); so (a) on every motion on every
-- `α : Type` gives (b) on every such motion, with § X's `example` deriving the fragment from (a) on
-- every motion, and (b) gives (a) by
-- `selectedData_of_selectedTotal` (`[propext, Quot.sound]`).
example (hf : ZeroParadox.ChoiceFragment) {α : Type} (M : ZeroParadox.Motion α)
    (h : M.SelectedData) : M.SelectedTotal := by
  obtain ⟨ch, hch⟩ := hf
  refine ZeroParadox.Motion.selectedTotal_of_selectedData (fun a => ?_) h
  have hA := hch (fun b => b = true ∨ ∃ c, M.step a c) ⟨true, Or.inl rfl⟩
  have hB := hch (fun b => b = false ∨ ∃ c, M.step a c) ⟨false, Or.inl rfl⟩
  refine decidable_of_iff (ch (fun b => b = true ∨ ∃ c, M.step a c) =
    ch (fun b => b = false ∨ ∃ c, M.step a c)) ⟨fun e => ?_, fun hp => ?_⟩
  · rcases hA with h1 | h1
    · rcases hB with h2 | h2
      · exact absurd (h1.symm.trans (e.trans h2)) (by decide)
      · exact h2
    · exact h1
  · have : (fun b => b = true ∨ ∃ c, M.step a c) = (fun b => b = false ∨ ∃ c, M.step a c) :=
      funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    rw [this]
-- Reading: the converse, the fragment ⇒ a selector on every motion, is not established here: the
-- fragment chooses in `Bool`, a selector in an arbitrary carrier.
#check @ZeroParadox.Motion.wem_of_selectedTotal_propStep -- Statement: if `α` has points `u ≠ v` and a `Bool` test true exactly at `u`, (b) for every `Prop`-valued step on `α` gives weak excluded middle (`[propext]`)
-- Statement: instances on `NInf` (at `NInf.ofNat 0` and `NInf.ofNat 1`, test `NInf.isAt 0`), on
-- `Option ℕ` (at `none` and `some 0`) and on `ℕ` (at `0` and `1`), each landing on
-- `ZeroParadox.WeakExcludedMiddle`.
example (H : ∀ s : ZeroParadox.NInf → ZeroParadox.NInf → Prop,
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).SelectedTotal) :
    ZeroParadox.WeakExcludedMiddle :=
  ZeroParadox.Motion.wem_of_selectedTotal_propStep (ZeroParadox.NInf.ofNat 0) (ZeroParadox.NInf.ofNat 1)
    (fun e => absurd (ZeroParadox.NInf.ofNat_injective e) (by decide)) (ZeroParadox.NInf.isAt 0)
    (ZeroParadox.NInf.isAt_iff 0) H
example (H : ∀ s : Option ℕ → Option ℕ → Prop,
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).SelectedTotal) :
    ZeroParadox.WeakExcludedMiddle :=
  ZeroParadox.Motion.wem_of_selectedTotal_propStep none (some 0) (by simp) (fun b => b.isNone)
    (fun b => by cases b <;> simp) H
example (H : ∀ s : ℕ → ℕ → Prop, (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).SelectedTotal) :
    ZeroParadox.WeakExcludedMiddle :=
  ZeroParadox.Motion.wem_of_selectedTotal_propStep 0 1 (by decide) (fun b => b == 0) (fun b => by simp) H
-- Statement: CONTROL: on `Unit`, which has no `u ≠ v`, every step has a total selector, with no
-- hypothesis.
example (s : Unit → Unit → Prop) : (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).SelectedTotal :=
  ⟨id, fun a ⟨b, hb⟩ => by cases a; cases b; exact hb⟩
-- Statement: CONTROL: classically the hypothesis holds on every carrier
-- (`Motion.selectedTotal_of_classical`, above).
example {α : Type} : ∀ s : α → α → Prop, (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).SelectedTotal :=
  fun _ => ZeroParadox.Motion.selectedTotal_of_classical
-- Reading: with a `Bool`-valued step the three carriers part: `NInf` is a member with no hypothesis
-- (`selectedTotal_ninf_boolStep`, § XXVII), and membership on `ℕ` and on `Option ℕ` gives LPO (this
-- section and § XXVII). With a `Prop`-valued step, the instances above share one hypothesis shape and
-- one conclusion. On `ℕ` and on `Option ℕ` the same hypothesis also gives LPO, since a
-- `Bool`-valued step is a `Prop`-valued one (the two `example`s next). On `NInf`, where a
-- `Bool`-valued step has a selector with no hypothesis, whether a selector for every
-- `Prop`-valued step gives more than weak excluded middle is not established here.
-- Statement: if every `Prop`-valued step on `ℕ` has a total selector, LPO holds.
example (H : ∀ s : ℕ → ℕ → Prop, (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).SelectedTotal) :
    ZeroParadox.LPO :=
  ZeroParadox.Motion.lpo_of_selectedTotal_nat_boolStep fun _ => H _
-- Statement: if every `Prop`-valued step on `Option ℕ` has a total selector, LPO holds.
example (H : ∀ s : Option ℕ → Option ℕ → Prop,
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).SelectedTotal) :
    ZeroParadox.LPO :=
  ZeroParadox.Motion.lpo_of_selectedTotal_option_boolStep fun _ => H _
-- Reading (cited, not claimed): Bell, J. Phil. Logic 22 (1993), as corrected in Baaz and Zach,
-- arXiv:1907.04477, § 5, p. 14 and fn. 5: intuitionistic ε-calculus with identity derives
-- ¬(B ∧ C) → ¬B ∨ ¬C from ∀x(x = a ∨ ¬x = a) and a ≠ b. Here the ε-term is the selector's value at
-- `u`, the decidable identity is the test `t`, and that De Morgan law is weak excluded middle; an
-- instance of that result (Bell 1993 itself not retrieved).

/-! ### § XI. The OVER leg's WHETHER — what OVER does at a point -/
#check @ZeroParadox.Motion.NoStepAt              -- Statement: no step leaves `y`
#check @ZeroParadox.Motion.SelfOnlyAt            -- Statement: `y` steps to itself and to nothing else
#check @ZeroParadox.Motion.LeavesAt              -- Statement: `y` steps to some point other than `y`
#check @ZeroParadox.Motion.OverTrichotomy        -- Statement: one of the three holds at `y`
-- Statement: the three are pairwise exclusive.
example {α : Type} (M : ZeroParadox.Motion α) (y : α) :
    ¬ (M.NoStepAt y ∧ M.SelfOnlyAt y) ∧ ¬ (M.NoStepAt y ∧ M.LeavesAt y) ∧
      ¬ (M.SelfOnlyAt y ∧ M.LeavesAt y) :=
  ⟨fun ⟨h1, h2⟩ => h1 y h2.1, fun ⟨h1, ⟨b, hb, _⟩⟩ => h1 b hb,
    fun ⟨⟨_, h2⟩, ⟨b, hb, hne⟩⟩ => hne (h2 b hb)⟩
#check @ZeroParadox.Motion.overTrichotomy_of_option -- Statement: with `DecidableEq`, an `Option`-valued step meets the trichotomy at every point
-- Statement: the trichotomy at every point of every motion on every `α : Type` ⇒ excluded middle
-- (`[propext]`).
example (H : ∀ (α : Type) (M : ZeroParadox.Motion α) (y : α), M.OverTrichotomy y) :
    ZeroParadox.ExcludedMiddle := by
  intro p
  rcases H Unit (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun _ _ => p)) () with
    h | ⟨hp, _⟩ | ⟨b, _, hb⟩
  · exact Or.inr (h ())
  · exact Or.inl hp
  · exact absurd (Subsingleton.elim b ()) hb
#check @ZeroParadox.Motion.em_of_trichotomy_propStep -- Statement: if, at a point `y` of `α`, the trichotomy holds for every `Prop`-valued step on `α`, excluded middle holds (`[propext]`)
#check @ZeroParadox.Motion.trichotomy_of_em      -- Statement: if excluded middle holds, every motion meets the trichotomy at every point (no axioms)
-- Statement: the `Unit` example above follows from `em_of_trichotomy_propStep` at `y = ()`.
example (H : ∀ (α : Type) (M : ZeroParadox.Motion α) (y : α), M.OverTrichotomy y) :
    ZeroParadox.ExcludedMiddle :=
  ZeroParadox.Motion.em_of_trichotomy_propStep () fun _ => H Unit _ ()
-- Statement: at a point `y` of any `α : Type`, the trichotomy for every `Prop`-valued step and
-- excluded middle are inter-derivable; both directions.
example {α : Type} (y : α) :
    (∀ s : α → α → Prop, (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).OverTrichotomy y) ↔
      ZeroParadox.ExcludedMiddle :=
  ⟨ZeroParadox.Motion.em_of_trichotomy_propStep y,
    fun em _ => ZeroParadox.Motion.trichotomy_of_em em _ y⟩
-- Statement: instance on `NInf` at `∞`.
example (H : ∀ s : ZeroParadox.NInf → ZeroParadox.NInf → Prop,
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).OverTrichotomy ZeroParadox.NInf.infty) :
    ZeroParadox.ExcludedMiddle :=
  ZeroParadox.Motion.em_of_trichotomy_propStep ZeroParadox.NInf.infty H
-- Statement: CONTROL: on `Empty` the trichotomy holds at every point, vacuously; the theorem takes a
-- point `y`.
example (s : Empty → Empty → Prop) :
    ∀ y : Empty, (ZeroParadox.Motion.ofTotal id (fun _ => rfl) s).OverTrichotomy y :=
  fun y => y.elim
-- Reading: the OVER-leg counterpart of § IX's Escardó–Knapp § 2.2 form ("every partial element is
-- defined or else undefined"), there quoted; cited, not claimed.
#check @ZeroParadox.Motion.lpo_of_trichotomy_nat_boolStep -- Statement: the trichotomy at every point of every motion on `ℕ` with a `Bool`-valued step ⇒ the limited principle of omniscience (`[propext]`)
-- Statement: CONTROL: on `Bool` with a `Bool`-valued step the trichotomy holds at every point, with no
-- hypothesis. Reading: so the cost on `ℕ` is the carrier's search, not the step's values.
example (r : Bool → Bool → Bool) (y : Bool) :
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y := by
  have two : ∀ b : Bool, b = y ∨ b = !y := fun b => by cases b <;> cases y <;> decide
  cases ho : r y (!y)
  · cases hs : r y y
    · refine Or.inl fun b hb => ?_
      have hb' : r y b = true := hb
      rcases two b with rfl | rfl
      · rw [hs] at hb'; exact absurd hb' (by decide)
      · rw [ho] at hb'; exact absurd hb' (by decide)
    · refine Or.inr (Or.inl ⟨hs, fun b hb => ?_⟩)
      have hb' : r y b = true := hb
      rcases two b with rfl | rfl
      · rfl
      · rw [ho] at hb'; exact absurd hb' (by decide)
  · exact Or.inr (Or.inr ⟨!y, ho, by cases y <;> decide⟩)
-- Statement: the `ℕ` reduction lands on `ZeroParadox.LPO`.
example (H : ∀ r : ℕ → ℕ → Bool, ∀ y,
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y) :
    ZeroParadox.LPO :=
  ZeroParadox.Motion.lpo_of_trichotomy_nat_boolStep H
#check @ZeroParadox.machine_trichotomy           -- Statement: the machine face: a configuration of `f : σ → Option σ` is halted, loops in place, or steps to some `s' ≠ s`
-- Reading: under a function the first two values share a fate, as `machine_trichotomy`'s docstring
-- states for the machine face (`loop_is_a_trap`); the obstruction is single-valuedness
-- (`deterministic_has_no_fanout`, § III), not the fixed point.
-- Statement: under a relation a point can step to itself and elsewhere, which is `LeavesAt`: the
-- always-true relation on `Bool`, at `true`.
example : let M := ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => True)
    M.step true true ∧ M.LeavesAt true ∧ ¬ M.SelfOnlyAt true :=
  ⟨trivial, ⟨false, trivial, by decide⟩, fun ⟨_, h⟩ => absurd (h false trivial) (by decide)⟩
-- Statement: `NoStepAt` members: every landing of the run motion.
example {σ : Type} (f : σ → Option σ) (s : σ) (hs : (ZeroParadox.runMotion f).IsLanding s) :
    (ZeroParadox.runMotion f).NoStepAt s := fun b hb => by
  have h := (ZeroParadox.runMotion_isLanding_iff f s).1 hs
  change b ∈ f s at hb
  rw [h] at hb
  cases hb
-- Statement: `SelfOnlyAt` members: every landing of the ordinal tower motion.
example (y : Ordinal.{0}) (hy : ZeroParadox.ordinalTowerMotion.IsLanding y) :
    ZeroParadox.ordinalTowerMotion.SelfOnlyAt y := by
  have h := (ZeroParadox.ordinalTowerMotion_isLanding_iff y).1 hy
  exact ⟨h.symm, fun b hb => hb.trans h⟩
#check @ZeroParadox.ShapeSwap.motion_inv_iff      -- Statement: exchanging the step sets `∅` and `{y}` undoes itself at the step set of `y` iff `SelfOnlyAt y` is `¬¬`-stable and, if `y` steps somewhere, decided
-- Statement: `LeavesAt` member, `NoStepAt` and `SelfOnlyAt` non-member: on `Bool` with OVER `≠`, at
-- `true`.
example : let M := ZeroParadox.Motion.ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => a ≠ b)
    M.LeavesAt true ∧ ¬ M.NoStepAt true ∧ ¬ M.SelfOnlyAt true :=
  ⟨⟨false, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩,
    fun h => h false (fun e => Bool.noConfusion e), fun ⟨h, _⟩ => h rfl⟩
-- Statement: the three OVER cells (`SelfOnlyAt`, `NoStepAt`, `LeavesAt`) crossed with {a landing
-- (`IsLanding`), UP undefined}: each of the six pairs has a member, in the six `example`s below. So "a
-- point that steps to itself only has no UP value" fails, at ε₀ in the ordinal tower.
example : ZeroParadox.ordinalTowerMotion.{0}.SelfOnlyAt (Ordinal.epsilon 0) ∧
    ZeroParadox.ordinalTowerMotion.{0}.IsLanding (Ordinal.epsilon 0) := by
  have h := Ordinal.omega0_opow_epsilon 0
  exact ⟨⟨h.symm, fun b hb => hb.trans h⟩, (ZeroParadox.ordinalTowerMotion_isLanding_iff _).2 h⟩
example : (ZeroParadox.runMotion (fun _ : Unit => some ())).SelfOnlyAt () ∧
    ¬ ((ZeroParadox.runMotion (fun _ : Unit => some ())).up ()).Dom :=
  ⟨⟨rfl, fun _ _ => rfl⟩,
    (ZeroParadox.runMotion_run_diverges (fun _ : Unit => some ()) (s := fun _ => ()) (fun _ => rfl)).2⟩
example : (ZeroParadox.runMotion (fun _ : Unit => (none : Option Unit))).NoStepAt () ∧
    (ZeroParadox.runMotion (fun _ : Unit => (none : Option Unit))).IsLanding () :=
  ⟨fun b hb => (by change b ∈ (none : Option Unit) at hb; cases hb),
    (ZeroParadox.runMotion_isLanding_iff (fun _ : Unit => (none : Option Unit)) ()).2 rfl⟩
example : let M : ZeroParadox.Motion ℕ :=
      ⟨fun _ => Part.none, fun _ _ h => absurd h (Part.notMem_none _), fun _ _ => False⟩
    M.NoStepAt 0 ∧ ¬ (M.up 0).Dom :=
  ⟨fun _ h => h, Part.not_none_dom⟩
example : let M := ZeroParadox.Motion.ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => a ≠ b)
    M.LeavesAt true ∧ M.IsLanding true :=
  ⟨⟨false, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩, Part.mem_some _⟩
example : let M : ZeroParadox.Motion ℕ :=
      ⟨fun _ => Part.none, fun _ _ h => absurd h (Part.notMem_none _), fun a b => b = a + 1⟩
    M.LeavesAt 0 ∧ ¬ (M.up 0).Dom :=
  ⟨⟨1, rfl, by decide⟩, Part.not_none_dom⟩
#check @ZeroParadox.Motion.corner_leavesAt       -- Statement: a corner leaves its landing; with `loop_corner` and `climb_corner`, loop and climb sit at `LeavesAt`
-- Statement: a coalgebra `α : X → P.Obj X` with OVER its child relation (UP the identity): `x` is in
-- the next time of `∅` (`nextTime`, `ZeroParadox/Category/WellFoundedCoalgebra.lean`) iff no step
-- leaves `x` (`[propext]`).
example {X : Type} {P : PFunctor.{0, 0}} (α : X → P.Obj X) (x : X) :
    x ∈ ZeroParadox.nextTime α ∅ ↔
      (ZeroParadox.Motion.ofTotal (id : X → X) (fun _ => rfl)
        (fun x y => ∃ b, (α x).2 b = y)).NoStepAt x :=
  ⟨fun h _ ⟨b, _⟩ => absurd (h b) (Set.notMem_empty _), fun h b => (h _ ⟨b, rfl⟩).elim⟩
-- Statement: so if the coalgebra is well-founded (`IsWellFoundedCoalg`) and no point is without a step,
-- the carrier is empty (`[propext, Quot.sound]`). Reading (cited): the argument of Adámek, Milius and
-- Moss 2020, arXiv:1910.09401v2, Examples 4.5(3), p. 15 ("the empty coalgebra is a fixed point of"
-- next time), here per coalgebra, with no point lacking a step in place of their `F∅ = ∅`.
example {X : Type} {P : PFunctor.{0, 0}} (α : X → P.Obj X) (hwf : ZeroParadox.IsWellFoundedCoalg α)
    (hns : ∀ x, ¬ (ZeroParadox.Motion.ofTotal (id : X → X) (fun _ => rfl)
        (fun x y => ∃ b, (α x).2 b = y)).NoStepAt x) : IsEmpty X := by
  have h : ZeroParadox.nextTime α ∅ = ∅ := Set.ext fun x =>
    ⟨fun hx => hns x fun _ ⟨b, _⟩ => absurd (hx b) (Set.notMem_empty _), fun hx => hx.elim⟩
  have hu := hwf ∅ h
  exact ⟨fun x => by
    have hx : x ∈ (∅ : Set X) := by rw [hu]; trivial
    exact hx⟩
-- Statement: on the leaf-free M-type (`idPF_Coalgebra`, not well-founded: `idPF_M_not_wellFounded`)
-- every point steps to itself only, since any two points are equal (`PFunctor.M.bisim`; the same
-- argument over `QPF.Cofix` is `cofix_subsingleton`, `ZeroParadox/Settheory/Coalgebra.lean`)
-- (`[propext, Classical.choice, Quot.sound]`). Reading: the root cut's two sides sit at two trichotomy
-- values, no step (which an inhabited well-founded carrier cannot lack, previous `example`) and a step
-- to itself only (this one); the root cut's seam half is not derived from them.
example (x : PFunctor.M ZeroParadox.idPF_Coalgebra) :
    (ZeroParadox.Motion.ofTotal (id : PFunctor.M ZeroParadox.idPF_Coalgebra → _) (fun _ => rfl)
      (fun x y => ∃ b, (PFunctor.M.dest x).2 b = y)).SelfOnlyAt x := by
  have heq : ∀ a b : PFunctor.M ZeroParadox.idPF_Coalgebra, a = b := fun a b => by
    refine PFunctor.M.bisim (fun _ _ => True) ?_ a b trivial
    intro a b _
    rcases ha : PFunctor.M.dest a with ⟨i, f⟩
    rcases hb : PFunctor.M.dest b with ⟨j, g⟩
    cases i; cases j
    exact ⟨PUnit.unit, f, g, rfl, rfl, fun _ => trivial⟩
  exact ⟨⟨PUnit.unit, heq _ _⟩, fun b _ => heq _ _⟩

/-! ### § XII. OVER run backwards — fan-in, reversal, predecessor selection -/
#check @ZeroParadox.Motion.FanIn                 -- Statement: `y` has two distinct predecessors
-- Statement: member: on `Bool` with OVER constant `true`, `true` has predecessors `false` and `true`.
example : (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ b => b = true)).FanIn
    true :=
  ⟨false, true, by decide, rfl, rfl⟩
#check @ZeroParadox.Motion.fin3Motion_fanIn_one  -- Statement: member: in `fin3Motion`, `1` has predecessors `0` and `2`
#check @ZeroParadox.Motion.not_fanIn_of_injective -- Statement: non-members: every point of a step given by a one-to-one function
-- Statement: non-member: every motion on `Unit`.
example (M : ZeroParadox.Motion Unit) (y : Unit) : ¬ M.FanIn y :=
  fun ⟨a, b, h, _, _⟩ => h (Subsingleton.elim a b)
-- Reading: the forward twin is `deterministic_has_no_fanout` (§ III): a step function has no
-- fan-out, and fan-in only where it is not one-to-one.
#check @ZeroParadox.DieSelfCopyRef               -- Statement: in `ofFun g`, no fan-in, some point with no predecessor, and exactly one point stepping to itself only
#check @ZeroParadox.selfCopyRef_of_dieSelfCopyRef -- Statement: with `DecidableEq`, the die form gives `SelfCopyRef` (one-to-one, not onto, one fixed point) (`[propext]`)
#check @ZeroParadox.fanIn_selfOnlyAt_of_selfCopyRef -- Statement: `SelfCopyRef` gives no fan-in and exactly one point stepping to itself only (`[propext]`)
#check @ZeroParadox.dieSelfCopyRef_of_selfCopyRef -- Statement: and the die form, the point with no predecessor obtained by contradiction from not-onto (`[propext, Classical.choice, Quot.sound]`)
#check @ZeroParadox.Motion.reverse               -- Statement: the reversed motion: the same UP, OVER flipped
#check @ZeroParadox.Motion.reverse_up            -- Statement: INVARIANT: reversal leaves UP, and with it `up_idem`, unchanged
#check @ZeroParadox.Motion.reverse_reverse       -- Statement: reversing twice returns the motion
#check @ZeroParadox.Motion.fanIn_iff_reverse     -- Statement: fan-in at `y` is two distinct successors of `y` in the reversed motion
#check @ZeroParadox.Motion.reverse_ofFun_of_injective -- Statement: if `g` is one-to-one, the reverse of `ofFun g` has at most one successor per point, and no step / a step to itself only / a step elsewhere at `y` iff `y` is not a value of `g` / `g y = y` / `g x = y` for some `x ≠ y`
-- Statement: that reverse is Mathlib's partial inverse: with `g` one-to-one, `y` steps to `x` in it iff
-- `Function.partialInv g y = some x` (`Function.Injective.isPartialInv`).
example {α : Type} (g : α → α) (hg : Function.Injective g) (y x : α) :
    (ZeroParadox.Motion.ofFun g).reverse.step y x ↔ Function.partialInv g y = some x :=
  ⟨fun h => (hg.isPartialInv x y).2 h.symm, fun h => ((hg.isPartialInv x y).1 h).symm⟩
#check @ZeroParadox.Motion.reverse_ofFun_subsingleton_iff -- Statement: the reverse of `ofFun g` has at most one successor everywhere iff `g` is one-to-one
#check @ZeroParadox.Motion.reverse_ofFun_total_iff -- Statement: every point has a step in that reverse iff `g` is onto
#check @ZeroParadox.Motion.not_fanIn_ofFun_iff_injective -- Statement: with `DecidableEq`, no point of `ofFun g` has fan-in iff `g` is one-to-one (`[propext]`)
#check @ZeroParadox.Motion.reverse_ofFun_isFun_iff_bijective -- Statement: the reverse is the step of a function iff `g` is one-to-one and onto (`[propext, Classical.choice]`, the choice in `Function.surjInv`)
-- Statement: CONTROL: one-to-one is not enough for that: `· + 1` on ℕ is one-to-one, and in its
-- reverse 0 has no step.
example : Function.Injective (fun n : ℕ => n + 1) ∧
    ¬ ∃ a, (ZeroParadox.Motion.ofFun (fun n : ℕ => n + 1)).reverse.step 0 a :=
  ⟨fun _ _ h => Nat.succ_injective h, fun ⟨a, (ha : 0 = a + 1)⟩ => Nat.succ_ne_zero a ha.symm⟩
-- Statement: on a finite carrier it is: if `g` is one-to-one, every point has a step in the reverse of
-- `ofFun g`, and that reverse is the step of a function (`Finite.injective_iff_surjective`, then
-- `reverse_ofFun_total_iff` and `reverse_ofFun_isFun_iff_bijective`); the converse partner of the
-- finite `example` below on points entered from no other point.
example {α : Type} [Finite α] (g : α → α) (hg : Function.Injective g) :
    (∀ y, ∃ a, (ZeroParadox.Motion.ofFun g).reverse.step y a) ∧
      ∃ h : α → α, ∀ y a, (ZeroParadox.Motion.ofFun g).reverse.step y a ↔ a = h y :=
  ⟨(ZeroParadox.Motion.reverse_ofFun_total_iff g).2 (Finite.injective_iff_surjective.1 hg),
    (ZeroParadox.Motion.reverse_ofFun_isFun_iff_bijective g).2
      ⟨hg, Finite.injective_iff_surjective.1 hg⟩⟩
-- Statement: CONTROL, infinite and total: `· + 1` on ℤ is one-to-one and every point has a reverse
-- step, so finiteness is sufficient, not necessary.
example : Function.Injective (fun n : ℤ => n + 1) ∧
    ∀ y : ℤ, ∃ a, (ZeroParadox.Motion.ofFun (fun n : ℤ => n + 1)).reverse.step y a :=
  ⟨fun _ _ h => by simpa using h, fun y => ⟨y - 1, show y = y - 1 + 1 by omega⟩⟩
#check @ZeroParadox.Motion.exists_fanIn_ofFun_of_not_injective -- Statement: if `g` is not one-to-one, some point has fan-in; proved with `classical`
#check @ZeroParadox.Motion.exists_fanIn_bool     -- Statement: on `Bool` the same, by cases (`[propext]`)
#check @ZeroParadox.Motion.mp_of_exists_fanIn_nat -- Statement: the same for every `g : ℕ → ℕ` ⇒ Markov's principle (`[propext, Quot.sound]`); `ℕ` has decidable equality, and a choice-free proof of `exists_fanIn_ofFun_of_not_injective` on `ℕ` would be a choice-free proof of Markov's principle (ESSENTIAL in the sense of `ZeroParadox/Category/ChoiceCannotBe.md` given that Markov's principle is not derivable in the choice-free fragment; that premise is case 8's in `ZeroParadox/Category/ChoiceCannotBe.lean` § IV, and is not proved here)
-- Statement: that reduction lands on `ZeroParadox.MarkovPrinciple`
-- (`ZeroParadox/Category/LawvereTaboo.lean` § V).
example (H : ∀ g : ℕ → ℕ, ¬ Function.Injective g → ∃ y, (ZeroParadox.Motion.ofFun g).FanIn y) :
    ZeroParadox.MarkovPrinciple :=
  ZeroParadox.Motion.mp_of_exists_fanIn_nat H
-- Statement: CONTROL: with a pair `a ≠ b`, `g a = g b` in hand, the fan-in is immediate; the taboo is
-- the passage from "not one-to-one" to the pair.
example {α : Type} (g : α → α) {a b : α} (hab : a ≠ b) (h : g a = g b) :
    (ZeroParadox.Motion.ofFun g).FanIn (g a) :=
  ⟨a, b, hab, rfl, h⟩
#check @ZeroParadox.Motion.not_noEntry_of_fanIn  -- Statement: in any motion, if `y` has fan-in, not every step into `y` starts at `y` (a negated universal; the existential "some step starts elsewhere" needs deciding `a = y`)
-- Statement: members, each with its fan-in exhibited: `cZero` (`ZeroParadox/Miniature.lean`) and
-- `Pole.cornerZero` (`ZeroParadox/Valuation/PoleCorners.lean`) at their zero; `T fullMix`
-- (`ZeroParadox/Reals/MarkovSpectralGap.lean`) at 0, where `v0` and 0 both step to 0.
example : (ZeroParadox.Motion.ofFun ZeroParadox.Miniature.Pole.cZero).FanIn
    ZeroParadox.Miniature.Pole.zero :=
  ⟨ZeroParadox.Miniature.Pole.zero, ZeroParadox.Miniature.Pole.infty, by decide, rfl, rfl⟩
example : (ZeroParadox.Motion.ofFun ZeroParadox.Pole.cornerZero).FanIn ZeroParadox.Pole.zero :=
  ⟨ZeroParadox.Pole.zero, ZeroParadox.Pole.infty, by decide, rfl, rfl⟩
example : (ZeroParadox.Motion.ofFun ⇑(ZeroParadox.T ZeroParadox.fullMix)).FanIn 0 :=
  ⟨ZeroParadox.v0, 0, ZeroParadox.v0_ne_zero,
    (show ZeroParadox.T ZeroParadox.fullMix ZeroParadox.v0 = 0 by
      rw [ZeroParadox.fullMix_eigen_zero, zero_smul]).symm, (map_zero _).symm⟩
-- Statement: each of the four cells {one-to-one or not} × {both trap sets (§ XVI) nonempty, both
-- empty} has a function-step member; the mixed cells are not shown. Not one-to-one, both nonempty:
-- `cZero` (zero steps to itself only; every step into infty starts at infty).
example : (ZeroParadox.Motion.ofFun ZeroParadox.Miniature.Pole.cZero).FanIn
      ZeroParadox.Miniature.Pole.zero ∧
    (∀ a, (ZeroParadox.Motion.ofFun ZeroParadox.Miniature.Pole.cZero).step a
      ZeroParadox.Miniature.Pole.infty → a = ZeroParadox.Miniature.Pole.infty) ∧
    (∀ b, (ZeroParadox.Motion.ofFun ZeroParadox.Miniature.Pole.cZero).step
      ZeroParadox.Miniature.Pole.zero b → b = ZeroParadox.Miniature.Pole.zero) :=
  ⟨⟨ZeroParadox.Miniature.Pole.zero, ZeroParadox.Miniature.Pole.infty, by decide, rfl, rfl⟩,
    fun _ (ha : ZeroParadox.Miniature.Pole.infty = ZeroParadox.Miniature.Pole.zero) => (nomatch ha),
    fun _ hb => hb⟩
-- Statement: not one-to-one, both empty: on ℕ, `0 ↦ 1`, `1 ↦ 0`, `n + 2 ↦ n`; this cell needs an
-- infinite carrier (the `example` after this one).
example : let g : ℕ → ℕ := fun n => match n with | 0 => 1 | 1 => 0 | n + 2 => n
    (ZeroParadox.Motion.ofFun g).FanIn 0 ∧
    (∀ y, ¬ ∀ a, (ZeroParadox.Motion.ofFun g).step a y → a = y) ∧
    (∀ y, ¬ ∀ b, (ZeroParadox.Motion.ofFun g).step y b → b = y) := by
  intro g
  refine ⟨⟨1, 2, by decide, rfl, rfl⟩, fun y h => ?_, fun y h => ?_⟩
  · have := h (y + 2) rfl; omega
  · have h' := h (g y) rfl
    match y, h' with
    | 0, h' => exact absurd h' (by decide)
    | 1, h' => exact absurd h' (by decide)
    | n + 2, h' => exact absurd (show n = n + 2 from h') (by omega)
-- Statement: on a finite carrier, if `g` is not one-to-one, some point is entered from no other point
-- in `ofFun g` (`g` is not onto, `Finite.injective_iff_surjective`).
example {α : Type*} [Finite α] (g : α → α) (h : ¬ Function.Injective g) :
    ∃ y, ∀ a, (ZeroParadox.Motion.ofFun g).step a y → a = y := by
  have hns : ¬ Function.Surjective g := fun hs => h (Finite.injective_iff_surjective.2 hs)
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨y, hy⟩ := hns
  exact ⟨y, fun a (ha : y = g a) => absurd ha.symm (hy a)⟩
-- Statement: one-to-one, both nonempty: `Pole.cornerId`; one-to-one, both empty: `Pole.swap`.
example : Function.Injective ZeroParadox.Pole.cornerId ∧
    (∀ a, (ZeroParadox.Motion.ofFun ZeroParadox.Pole.cornerId).step a ZeroParadox.Pole.zero →
      a = ZeroParadox.Pole.zero) ∧
    (∀ b, (ZeroParadox.Motion.ofFun ZeroParadox.Pole.cornerId).step ZeroParadox.Pole.zero b →
      b = ZeroParadox.Pole.zero) :=
  ⟨ZeroParadox.Pole.cornerId_bijective.1, fun _ ha => ha.symm, fun _ hb => hb⟩
example : Function.Injective ZeroParadox.Pole.swap ∧
    (∀ y, ¬ ∀ a, (ZeroParadox.Motion.ofFun ZeroParadox.Pole.swap).step a y → a = y) ∧
    (∀ y, ¬ ∀ b, (ZeroParadox.Motion.ofFun ZeroParadox.Pole.swap).step y b → b = y) := by
  refine ⟨ZeroParadox.Pole.swap_bijective.1, fun y h => ?_, fun y h => ?_⟩
  · cases y
    · exact absurd (h ZeroParadox.Pole.infty rfl) (by decide)
    · exact absurd (h ZeroParadox.Pole.zero rfl) (by decide)
  · cases y
    · exact absurd (h _ rfl) (by decide)
    · exact absurd (h _ rfl) (by decide)
-- Statement: bit tapes, OVER prepending `false` (§ XIII): in the reverse, the tapes with no step are
-- the tapes whose first bit is `true`.
example (y : ℕ → Bool) : (ZeroParadox.Motion.ofFun
      (fun a : ℕ → Bool => fun n => match n with | 0 => false | k + 1 => a k)).reverse.NoStepAt y ↔
    y 0 = true := by
  rw [(ZeroParadox.Motion.reverse_ofFun_of_injective _
    (fun _ _ h => funext fun k => congrFun h (k + 1)) y).2.1]
  constructor
  · intro h
    cases h0 : y 0
    · exact absurd (funext fun n => by cases n with
        | zero => exact h0.symm
        | succ k => rfl) (h (fun k => y (k + 1)))
    · rfl
  · intro h x hx
    have := congrFun hx 0
    rw [h] at this
    exact Bool.false_ne_true this
-- Statement: CONTROL: the shift `x ↦ (n ↦ x (n + 1))` is not one-to-one, and in its reverse ⊥ of
-- `ℕ → Bool` has two distinct successors. Reading: deciding the reverse trichotomy at every tape is
-- not measured here; the forward one is the weak limited principle of omniscience (§ XIII).
example : let M := ZeroParadox.Motion.ofFun (fun x : ℕ → Bool => fun n => x (n + 1))
    ∃ a b, a ≠ b ∧ M.reverse.step ⊥ a ∧ M.reverse.step ⊥ b :=
  ⟨⊥, fun n => decide (n = 0), fun h => by simpa using congrFun h 0, rfl, rfl⟩
-- Statement: selecting predecessors on every motion on every `α : Type` and selecting successors there
-- are inter-derivable, since reversal is an involution (no axioms).
example : (∀ (α : Type) (M : ZeroParadox.Motion α), M.reverse.SelectedData) ↔
    ∀ (α : Type) (M : ZeroParadox.Motion α), M.SelectedData :=
  ⟨fun h α M => h α M.reverse, fun h α M => h α M.reverse⟩
#check @ZeroParadox.Motion.mem_up_self_of_mem_up -- Statement: a value of UP is its own UP-preimage, so on UP's image the identity selects a UP-preimage
#check @CategoryTheory.IsIdempotentComplete      -- Statement: Mathlib, a category in which every idempotent splits. Reading: the general frame for the line above; not claimed of partial maps
#check @ZeroParadox.first_cell_eq_Iic            -- Statement: the seeds `α` with `nfp (ω^·) α = ε₀` are exactly `Set.Iic ε₀`. Reading: these are UP's preimages of ε₀, whose least is ⊥ of `Ordinal`, not its only one; OVER there is one-to-one, so no point has `FanIn` (next `example`)
-- Statement: OVER of the ordinal tower motion, `a ↦ ω ^ a`, is one-to-one, so no ordinal has fan-in.
example (y : Ordinal.{0}) : ¬ ZeroParadox.ordinalTowerMotion.FanIn y :=
  ZeroParadox.Motion.not_fanIn_of_injective _
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (fun _ _ => Iff.rfl) y
#check @Function.Surjective.hasRightInverse      -- Statement: Mathlib, a surjection has a right inverse; its footprint is printed next. Reading: prior art; the governing source is Diaconescu, "Axiom of Choice and Complementation", Proc. AMS 51 (1975), p. 176, "AC: Every epimorphism has a section"; cited, not re-proved
#print axioms Function.Surjective.hasRightInverse
-- Statement: choosing, on the image of every step function on every `α : Type`, a predecessor (a total
-- selector of the reversed motion) ⇒ the two-element choice fragment (`[propext]`).
example (h : ∀ (α : Type) (f : α → α),
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun a b => b = f a)).reverse.SelectedTotal) :
    ZeroParadox.ChoiceFragment := by
  let X := {x : (Bool → Prop) × Bool // x.1 x.2} ⊕ (Bool → Prop)
  let f : Option X → Option X := fun o => match o with
    | some (Sum.inl x) => some (Sum.inr x.1.1)
    | _ => none
  obtain ⟨g, hg⟩ := h (Option X) f
  refine ⟨fun S => match g (some (Sum.inr S)) with
    | some (Sum.inl x) => x.1.2
    | _ => true, fun S ⟨b, hb⟩ => ?_⟩
  have e : some (Sum.inr S) = f (g (some (Sum.inr S))) :=
    hg (some (Sum.inr S)) ⟨some (Sum.inl ⟨(S, b), hb⟩), rfl⟩
  show S (match g (some (Sum.inr S)) with
    | some (Sum.inl x) => x.1.2
    | _ => true)
  revert e
  generalize g (some (Sum.inr S)) = o
  rcases o with _ | (⟨⟨T, c⟩, hc⟩ | T)
  · intro e; cases e
  · intro e
    have hT : S = T := Sum.inr.inj (Option.some.inj e)
    subst hT
    exact hc
  · intro e; cases e
-- Reading: ε₀'s two faces in die terms: the tower's stages close at ε₀
-- (`ordinalTowerMotion_stageClosure`, § VIII), the supremum; UP at a seed is the least fixed point at
-- or above it (`ZeroParadox/Ordinal/Epsilon0CannotBe.lean` § I-b), the least fixed point; one point in
-- one order (`epsilon0_min_eq_max`). `Motion` carries no order, and reversal leaves UP unchanged.
#check @ZeroParadox.epsilon0_min_eq_max          -- Statement: ε₀ is the sup of the tower ∧ the least fixed point of ω^· (`IsLeast`)

/-! ### § XIII. Per face — which legs come as data, and what the others cost -/
-- Reading: three costs are kept apart: a taboo (excluded middle, the weak limited principle of
-- omniscience, the fragment); non-computability (`no_computable_registration_at_kleene_floor`, § IX);
-- and STATEMENT-CARRIED choice (`ZeroParadox/Category/ChoiceCannotBe.md`): `runMotion` and
-- `ordinalTowerMotion` each carry `[propext, Classical.choice, Quot.sound]`, and a statement that only
-- assumes a premise of either reports it (statement control, measured 2026-10-18).
-- Statement: `Motion.ofOption`: UP is data, so registration is free on every carrier
-- (`ofOption_registeredDecidable`, § IX); OVER is any relation, and a data selector on every such
-- motion gives one on every motion (`[propext]`), hence the fragment by § X's `example` deriving it
-- from (a) on every motion.
example (h : ∀ (α : Type) (u : α → Option α) (hu : ∀ x y, y ∈ u x → y ∈ u y) (s : α → α → Prop),
    (ZeroParadox.Motion.ofOption u hu s).SelectedData) :
    ∀ (α : Type) (M : ZeroParadox.Motion α), M.SelectedData :=
  fun α M => h α some (fun _ _ _ => rfl) M.step
-- Statement: `Bool`, UP constant `true`, OVER `≠`: registered, selected, the trichotomy at every point,
-- and no fan-in (`[propext]`).
example : let M := ZeroParadox.Motion.ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => a ≠ b)
    M.RegisteredDecidable ∧ M.SelectedTotal ∧ (∀ y, M.OverTrichotomy y) ∧ ∀ y, ¬ M.FanIn y :=
  ⟨ZeroParadox.Motion.registeredDecidable_of_upTotal (ZeroParadox.Motion.ofTotal_upTotal _ _ _),
   ZeroParadox.Motion.selectedTotal_of_fun (fun b => !b) (fun a b => show a ≠ b ↔ b = !a by
     cases a <;> cases b <;> decide),
   fun y => Or.inr (Or.inr ⟨!y, show y ≠ !y by cases y <;> decide, by cases y <;> decide⟩),
   fun y ⟨a, b, hab, ha, hb⟩ => by
     change a ≠ y at ha; change b ≠ y at hb
     revert hab ha hb; cases a <;> cases b <;> cases y <;> decide⟩
-- Statement: the ordinal face on `E0Note` (`ZeroParadox/Ordinal/PricedInterface.lean`), UP constant ⊤,
-- the only fixed point of OVER `e0OmegaPow` (`e0OmegaPow_fixedpoint_iff`, below): registered, selected,
-- the trichotomy at every point (`e0DecidableEq`), no fan-in, and the notation tower's stages close at
-- ⊤ (`[propext]`).
example : let M := (ZeroParadox.Motion.ofTotal (fun _ : ZeroParadox.E0Note => ⊤) (fun _ => rfl)
      (fun a b => b = ZeroParadox.e0OmegaPow a))
    M.RegisteredDecidable ∧ M.SelectedTotal ∧ (∀ y, M.OverTrichotomy y) ∧ (∀ y, ¬ M.FanIn y) ∧
      M.StageClosure (Set.range fun n => ZeroParadox.e0Coe (ZeroParadox.tower n)) (Part.some ⊤) := by
  intro M
  have inj : Function.Injective ZeroParadox.e0OmegaPow := by
    intro a b h
    induction a using WithTop.recTopCoe with
    | top =>
      induction b using WithTop.recTopCoe with
      | top => rfl
      | coe y => exact absurd h.symm WithTop.coe_ne_top
    | coe x =>
      induction b using WithTop.recTopCoe with
      | top => exact absurd h WithTop.coe_ne_top
      | coe y =>
        have h' : ZeroParadox.omegaPow (ZeroParadox.ofSyn x) =
            ZeroParadox.omegaPow (ZeroParadox.ofSyn y) :=
          congrArg ZeroParadox.ofSyn (WithTop.coe_injective h)
        unfold ZeroParadox.omegaPow at h'
        cases h'
        rfl
  exact ⟨ZeroParadox.Motion.registeredDecidable_of_upTotal (ZeroParadox.Motion.ofTotal_upTotal _ _ _),
    ZeroParadox.Motion.selectedTotal_of_fun _ (fun _ _ => Iff.rfl),
    fun y => @ZeroParadox.Motion.overTrichotomy_of_option _ M ZeroParadox.e0DecidableEq
      (fun a => some (ZeroParadox.e0OmegaPow a))
      (fun _ _ => ⟨fun h => h ▸ rfl, fun h => (Option.some_inj.1 h).symm⟩) y,
    fun y => ZeroParadox.Motion.not_fanIn_of_injective _ inj (fun _ _ => Iff.rfl) y,
    by rintro _ ⟨n, rfl⟩; exact ⟨fun h => WithTop.coe_ne_top (Part.mem_some_iff.1 h), rfl⟩⟩
-- Reading: ⊤ is adjoined by definition (`e0OmegaPow_top` is `rfl`) and `E0Note`'s order is not
-- well-founded; naming ⊤ as ε₀ crosses into `Ordinal` by `e0Repr`, whose footprint carries choice, so
-- on this face the cost moved to that map and did not vanish. Against it, `ordinalTowerMotion` meets
-- the same four cells (§§ IX–XII) with statement-carried footprints.
#check @ZeroParadox.e0Repr_eq_epsilon0_iff        -- Statement: `e0Repr a = ε₀ ↔ a = ⊤`
#check @ZeroParadox.e0OmegaPow_top                -- Statement: `e0OmegaPow ⊤ = ⊤`, by `rfl`
#check @ZeroParadox.e0OmegaPow_fixedpoint_iff     -- Statement: `e0OmegaPow a = a ↔ a = ⊤`
-- Statement: the machine face's OVER, an `Option`-valued function: the trichotomy at every point of
-- every carrier `σ : Type` gives excluded middle (`[propext]`). At `Prop`, `_ ↦ some True` returns to
-- `p` exactly when `p` holds; with `DecidableEq` it is free (`overTrichotomy_of_option`, § XI).
example (H : ∀ (σ : Type) (f : σ → Option σ) (y : σ),
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun a b => f a = some b)).OverTrichotomy y) :
    ZeroParadox.ExcludedMiddle := by
  intro p
  rcases H Prop (fun _ => some True) p with h | ⟨_, h⟩ | ⟨b, hb, hne⟩
  · exact absurd rfl (h True)
  · exact Or.inl ((h True rfl) ▸ trivial)
  · have hb' : b = True := (Option.some_inj.1 hb).symm
    subst hb'
    exact Or.inr fun hp => hne (propext ⟨fun _ => hp, fun _ => trivial⟩)
-- Statement: bit tapes `ℕ → Bool`, UP constant ⊥ (the all-false tape), OVER prepending `false`: both
-- legs are functions, registered and selected, with no fan-in (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (fun _ : ℕ → Bool => ⊥) (fun _ => rfl)
      (fun a b => b = fun n => match n with | 0 => false | k + 1 => a k))
    M.RegisteredDecidable ∧ M.SelectedTotal ∧ ∀ y, ¬ M.FanIn y :=
  ⟨ZeroParadox.Motion.registeredDecidable_of_upTotal (ZeroParadox.Motion.ofTotal_upTotal _ _ _),
   ZeroParadox.Motion.selectedTotal_of_fun _ (fun _ _ => Iff.rfl),
   fun y => ZeroParadox.Motion.not_fanIn_of_injective
     (fun a : ℕ → Bool => fun n => match n with | 0 => false | k + 1 => a k)
     (fun _ _ h => funext fun k => congrFun h (k + 1)) (fun _ _ => Iff.rfl) y⟩
-- Statement: and there the trichotomy at every point is equivalent to the weak limited principle of
-- omniscience at ⊥ of `ℕ → Bool` (`ZeroParadox/Category/ChoiceCannotBe.lean` § II), since the step
-- returns to `x` exactly when `x = ⊥` (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (fun _ : ℕ → Bool => ⊥) (fun _ => rfl)
      (fun a b => b = fun n => match n with | 0 => false | k + 1 => a k))
    (∀ y, M.OverTrichotomy y) ↔ ∀ x : ℕ → Bool, x = ⊥ ∨ x ≠ ⊥ := by
  intro M
  have fix : ∀ x : ℕ → Bool, ((fun n => match n with | 0 => false | k + 1 => x k) = x) ↔ x = ⊥ := by
    intro x
    constructor
    · intro h
      funext n
      induction n with
      | zero => exact (congrFun h 0).symm
      | succ k ih => rw [← congrFun h (k + 1)]; exact ih
    · rintro rfl; funext n; cases n <;> rfl
  constructor
  · intro H x
    rcases H x with h | ⟨h, _⟩ | ⟨b, hb, hne⟩
    · exact absurd rfl (h _)
    · exact Or.inl ((fix x).1 h.symm)
    · refine Or.inr fun hx => hne ?_
      rw [hb]; exact (fix x).2 hx
  · intro W y
    rcases W y with h | h
    · refine Or.inr (Or.inl ⟨((fix y).2 h).symm, fun b hb => ?_⟩)
      rw [hb]; exact (fix y).2 h
    · exact Or.inr (Or.inr ⟨_, rfl, fun e => h ((fix y).1 e)⟩)
-- Reading: the prediction that a face pays a taboo exactly on the legs it does not present as data
-- holds on `Motion.ofOption` (over every carrier) and on `Bool` and `E0Note` (per instance), and fails
-- on the OVER leg of the last two faces, uniformly over all carriers for the machine face and on the one carrier
-- `ℕ → Bool` for bit tapes: OVER is a function, and the trichotomy still reaches a taboo through the
-- carrier's equality, which the leg does not supply. The machine face's own UP,
-- `StateTransition.eval`, is partial and is not the leg measured here.
-- Statement: where the uniform die statements land among the omniscience principles
-- (`ZeroParadox/Category/LawvereTaboo.lean` § V): excluded middle from the corner split
-- (`em_of_corner_loop_or_climb`, § I); weak excluded middle from the cut (`wem_of_botCovered_botIntervalTwo`,
-- `ZeroParadox/Die.lean` § V); LPO from the trichotomy and from a total selector over a `Bool`-valued step on `ℕ` (§§ X, XI);
-- Markov's principle from fan-in on `ℕ` (§ XII). Each lands on its principle and on the weaker ones
-- the arrows there reach; here the cut's.
example (h : ∀ (β : Type) [PartialOrder β] [OrderBot β], ZeroParadox.BotCovered β →
    ZeroParadox.BotIntervalTwo β) : ZeroParadox.WLPO ∧ ZeroParadox.LLPO :=
  have w := ZeroParadox.wlpo_of_weakExcludedMiddle (ZeroParadox.wem_of_botCovered_botIntervalTwo h)
  ⟨w, ZeroParadox.llpo_of_wlpo w⟩
-- Reading (cited, not claimed): the reductions to LPO and to Markov's principle are Brouwerian
-- counterexamples in the "stable" form, a statement implying a principle quantified over all binary
-- sequences (Diener, arXiv:1804.05495v3, § 0.3, p. 5); the excluded-middle and weak-excluded-middle
-- reductions quantify over `Prop` instead. The die-shaped statements themselves were not located in the
-- sources read, as of 2026-10-28. Decidable equality frees the corner split
-- (`Motion.corner_iff_loop_or_climb`) and the cut (`botCovered_botIntervalTwo`); it does not free
-- registration. Registration's taboo comes from a `Prop`-valued UP-definedness and is reached on
-- `Unit` (`Motion.em_of_registeredDecidable`); UP-definedness itself is decided when UP is total
-- or presented as an `Option` (`registeredDecidable_of_upTotal`, `ofOption_registeredDecidable`).
-- On `ℕ`, the quantifier in the trichotomy, the selector and fan-in
-- returns as LPO or Markov's principle; this is measured for `ℕ`, and for the trichotomy and the
-- selector also on `Option ℕ` (§ XXVII). Escardó (preprint of JSL 78(3) (2013), p. 1) grades the
-- same principle by the set searched, "For X finite this is trivial, and for X = ℕ, this is LPO",
-- and exhibits infinite sets on which it holds, the first being ℕ∞ (`NInf.omniscient`, § XXVII).
-- LPO and weak excluded middle are not shown comparable here: the model over ℝ shows that LPO does
-- not imply weak excluded middle (`ZeroParadox/Category/LawvereTaboo.lean` § V, last Reading), and
-- the converse was not settled from the sources read.
-- Statement: `Prop`, UP double negation `p ↦ ¬¬p` (total, so registration is free,
-- `registeredDecidable_of_upTotal`), OVER negation `p → ¬p`: a decidable proposition is a landing.
example (p : Prop) [Decidable p] :
    (ZeroParadox.Motion.ofTotal (fun q : Prop => ¬¬q)
      (fun _ => propext ⟨fun h hn => h fun hnn => hnn hn, fun h hnnn => hnnn h⟩)
      (fun a b => b = ¬a)).IsLanding p :=
  Part.mem_some_iff.2 (propext ⟨fun h hn => hn h, Decidable.of_not_not⟩)
-- Statement: and every proposition is a landing iff excluded middle (`em_iff_all_props_regular`).
example : (∀ p, (ZeroParadox.Motion.ofTotal (fun q : Prop => ¬¬q)
      (fun _ => propext ⟨fun h hn => h fun hnn => hnn hn, fun h hnnn => hnnn h⟩)
      (fun a b => b = ¬a)).IsLanding p) ↔ ZeroParadox.ExcludedMiddle := by
  constructor
  · intro h
    refine ZeroParadox.em_iff_all_props_regular.2 fun p => ?_
    exact (ZeroParadox.prop_isRegular_iff p).2 (Part.mem_some_iff.1 (h p)).symm
  · intro hem p
    exact Part.mem_some_iff.2
      ((ZeroParadox.prop_isRegular_iff p).1 (ZeroParadox.em_iff_all_props_regular.1 hem p)).symm
-- Statement: CONTROL: on `Fin 3` with UP `x ↦ xᶜᶜ`, the middle point is not a landing
-- (`fin3_middle_not_regular`).
example : ¬ (ZeroParadox.Motion.ofTotal (fun x : Fin 3 => xᶜᶜ)
    (fun x => congrArg compl (compl_compl_compl x)) (fun _ _ => False)).IsLanding 1 :=
  fun h => ZeroParadox.fin3_middle_not_regular (Part.mem_some_iff.1 h).symm
-- Statement: with OVER negation the corner does not fire, since `¬¬¬a = ¬a`: every step lands on a
-- landing. No proposition is a fixed point of negation (`leavesAt_ofFun_not`), so the premise of
-- `not_corner_of_fun` fails here.
example : ¬ (ZeroParadox.Motion.ofTotal (fun q : Prop => ¬¬q)
      (fun _ => propext ⟨fun h hn => h fun hnn => hnn hn, fun h hnnn => hnnn h⟩)
      (fun a b => b = ¬a)).Corner := by
  rintro ⟨y, b, z, -, hs, hz, hzb⟩
  have hb : b = ¬y := hs
  have hz' : z = ¬¬b := Part.mem_some_iff.1 hz
  apply hzb
  rw [hz', hb]
  exact propext ⟨fun h hy => h fun hny => hny hy, fun h hnny => hnny h⟩

/-! ### § XIV. Reversing OVER by an involution of the carrier -/
-- Statement: an involution `σ` with `step a b ↔ step (σ b) (σ a)` sends each source (a point with no
-- predecessor, `M.reverse.NoStepAt`) to a sink (a point with no successor, `NoStepAt`) (`[propext]`).
-- Reading (cited, not claimed): the shape is Devaney's reversing involution, `R² = identity`, under which
-- a vector field or a diffeomorphism is R-reversible (Devaney, "Reversible diffeomorphisms and flows",
-- Trans. AMS 218 (1976) 89–113, pp. 89–90), here for a step relation and without his condition
-- `dim Fix(R) = ½ dim M`; an instance of that shape, not a generalization of his results.
example {α : Type} (M : ZeroParadox.Motion α) (σ : α → α) (hσ : Function.Involutive σ)
    (hr : ∀ a b, M.step a b ↔ M.step (σ b) (σ a)) (y : α) :
    (∀ a, ¬ M.step a y) ↔ M.NoStepAt (σ y) :=
  ⟨fun h b hb => h _ (by rw [hr, hσ] at hb; exact hb), fun h a ha => h (σ a) ((hr _ _).1 ha)⟩
#check @ZeroParadox.Motion.bijOn_sources_sinks   -- Statement: and the sources map one-to-one onto the sinks
-- Reading (cited, not claimed): folklore, of which the theorem is an instance. A digraph isomorphic to
-- its converse is called self-converse; the term is in the title of Harary and Palmer, "Enumeration of
-- self-converse digraphs", Mathematika 13 (1966), whose text was not read (bibliographic record
-- only), so no definition or result is attributed to them here. The theorem says an involutive such
-- isomorphism sends the sources onto the sinks; the poset form is Chajda and Länger, arXiv:2502.01266v1, Lemma 3.6, p. 5: for an antitone
-- involution `'` and `A ⊆ P`, "(Max A)' = Min A' and (Min A)' = Max A'". The dynamical analogue is in
-- Devaney's § IX (PDF page 26 of the copy read): for a symmetric hyperbolic critical point `p`, "by
-- R-reversibility, we have R(W^s(p)) = W^u(p)", the stable manifold sent onto the unstable one.
-- Statement: and the sinks onto the sources: the same theorem at the reversed motion (no axioms).
example {α : Type} {M : ZeroParadox.Motion α} {σ : α → α} (hσ : Function.Involutive σ)
    (hr : ∀ a b, M.step a b ↔ M.step (σ b) (σ a)) :
    Set.BijOn σ {y | M.NoStepAt y} {y | M.reverse.NoStepAt y} :=
  ZeroParadox.Motion.bijOn_sources_sinks (M := M.reverse) hσ (fun a b => hr b a)
-- Statement: the trichotomy of § XI is carried across: at `y` no step, a step to itself only, or a
-- step elsewhere holds exactly when its counterpart for predecessors holds at `σ y` (no axioms).
example {α : Type} {M : ZeroParadox.Motion α} {σ : α → α} (hσ : Function.Involutive σ)
    (hr : ∀ a b, M.step a b ↔ M.step (σ b) (σ a)) (y : α) :
    (M.NoStepAt y ↔ M.reverse.NoStepAt (σ y)) ∧ (M.SelfOnlyAt y ↔ M.reverse.SelfOnlyAt (σ y)) ∧
      (M.LeavesAt y ↔ M.reverse.LeavesAt (σ y)) := by
  have key : ∀ b, M.step y b ↔ M.reverse.step (σ y) (σ b) := fun b => hr y b
  refine ⟨⟨fun h a ha => h (σ a) ?_, fun h b hb => h (σ b) ((key b).1 hb)⟩,
    ⟨fun ⟨h1, h2⟩ => ⟨(key y).1 h1, fun a ha => ?_⟩, fun ⟨h1, h2⟩ => ⟨(key y).2 h1, fun b hb => ?_⟩⟩,
    ⟨fun ⟨b, hb, hne⟩ => ⟨σ b, (key b).1 hb, fun e => hne (hσ.injective e)⟩,
     fun ⟨a, ha, hne⟩ => ⟨σ a, (key (σ a)).2 (by rw [hσ a]; exact ha),
       fun e => hne (by rw [← e, hσ a])⟩⟩⟩
  · exact (key (σ a)).2 (by rw [hσ a]; exact ha)
  · have h := h2 (σ a) ((key (σ a)).2 (by rw [hσ a]; exact ha))
    rw [← hσ a, h]
  · exact hσ.injective (h2 (σ b) ((key b).1 hb))
-- Statement: non-member: on `OnePoint ℕ`, which is `Option ℕ`, OVER `Option.map Nat.succ` steps `∞` to
-- itself and has the source `0` and no sink; no involution reverses it (`[propext]`).
example : ¬ ∃ σ : OnePoint ℕ → OnePoint ℕ, Function.Involutive σ ∧
    ∀ a b : OnePoint ℕ, (b = Option.map Nat.succ a ↔ σ a = Option.map Nat.succ (σ b)) := by
  rintro ⟨σ, hσ, hr⟩
  have h0 : ∀ a : OnePoint ℕ, ¬ (OnePoint.some 0 = Option.map Nat.succ a) := fun a ha =>
    match a, ha with
    | none, (ha : some 0 = none) => nomatch ha
    | some n, (ha : some 0 = some (n + 1)) => Nat.succ_ne_zero n (Option.some.inj ha).symm
  refine h0 (σ (Option.map Nat.succ (σ (OnePoint.some 0)))) ?_
  have := (hr (σ (OnePoint.some 0)) (Option.map Nat.succ (σ (OnePoint.some 0)))).1 rfl
  rw [hσ] at this
  exact this
#check @ZeroParadox.Motion.not_exists_involution_reverses_lt -- Statement: if OVER is `<` on a preorder with a least element and no maximal element, no involution reverses it
-- Statement: its hypotheses already make the carrier infinite (Mathlib `NoMaxOrder.infinite`, the
-- least element supplying `Nonempty`).
example {α : Type} [Preorder α] [OrderBot α] [NoMaxOrder α] : Infinite α := NoMaxOrder.infinite
-- Statement: CONTROL: infinitude alone does not block the reversal: `WithBot (WithTop ℤ)` is infinite,
-- has ⊥ and ⊤, and `z ↦ -z` with ⊥ and ⊤ exchanged is an involution reversing `<` (`[propext,
-- Classical.choice, Quot.sound]`). Reading: both hypotheses are operative. Dropping the absence of a
-- maximal element gives this example; dropping the least element gives ℤ under negation (the CONTROLS
-- below); `Fin 3` with `Fin.rev` (below) is the finite member.
example : Infinite (WithBot (WithTop ℤ)) ∧ ∃ σ : WithBot (WithTop ℤ) → WithBot (WithTop ℤ),
    Function.Involutive σ ∧ ∀ a b, a < b ↔ σ b < σ a := by
  obtain ⟨σ, e1, e2, e3⟩ : ∃ σ : WithBot (WithTop ℤ) → WithBot (WithTop ℤ),
      σ ⊥ = ((⊤ : WithTop ℤ) : WithBot (WithTop ℤ)) ∧
      σ ((⊤ : WithTop ℤ) : WithBot (WithTop ℤ)) = ⊥ ∧
      ∀ z : ℤ, σ (((z : WithTop ℤ)) : WithBot (WithTop ℤ)) =
        (((-z : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) :=
    ⟨fun x => match x with
      | none => some none
      | some none => none
      | some (some z) => some (some (-z)), rfl, rfl, fun _ => rfl⟩
  refine ⟨Infinite.of_injective (fun z : ℤ => ((z : WithTop ℤ) : WithBot (WithTop ℤ)))
      (fun _ _ h => WithTop.coe_injective (WithBot.coe_injective h)), σ, fun x => ?_, fun a b => ?_⟩
  · induction x using WithBot.recBotCoe with
    | bot => rw [e1, e2]
    | coe x =>
      induction x using WithTop.recTopCoe with
      | top => rw [e2, e1]
      | coe z => rw [e3, e3, neg_neg]
  · induction a using WithBot.recBotCoe with
    | bot =>
      induction b using WithBot.recBotCoe with
      | bot => simp
      | coe b =>
        induction b using WithTop.recTopCoe with
        | top => rw [e1, e2]
        | coe b =>
          rw [e1, e3]
          exact ⟨fun _ => WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _), fun _ => WithBot.bot_lt_coe _⟩
    | coe a =>
      induction a using WithTop.recTopCoe with
      | top =>
        induction b using WithBot.recBotCoe with
        | bot => rw [e1, e2]
        | coe b =>
          induction b using WithTop.recTopCoe with
          | top => simp
          | coe b => rw [e2, e3]; simp
      | coe a =>
        induction b using WithBot.recBotCoe with
        | bot => rw [e1, e3]; simp
        | coe b =>
          induction b using WithTop.recTopCoe with
          | top =>
            rw [e2, e3]
            exact ⟨fun _ => WithBot.bot_lt_coe _,
              fun _ => WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)⟩
          | coe b =>
            rw [e3, e3, WithBot.coe_lt_coe, WithBot.coe_lt_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
            exact neg_lt_neg_iff.symm
-- Statement: it applies to `NNReal`, `Ordinal`, and `WithBot ℤ`, so no involution reverses `<` on
-- any of them; `WithBot ℤ`'s `<` is not well-founded (next `example`), so the hypotheses hold there
-- without well-foundedness.
example : ¬ ∃ σ : NNReal → NNReal, Function.Involutive σ ∧
    ∀ a b, (ZeroParadox.Motion.ofTotal (id : NNReal → NNReal) (fun _ => rfl) (· < ·)).step a b ↔
      (ZeroParadox.Motion.ofTotal (id : NNReal → NNReal) (fun _ => rfl) (· < ·)).step (σ b) (σ a) :=
  ZeroParadox.Motion.not_exists_involution_reverses_lt
example : ¬ ∃ σ : Ordinal.{0} → Ordinal.{0}, Function.Involutive σ ∧
    ∀ a b, (ZeroParadox.Motion.ofTotal (id : Ordinal.{0} → Ordinal.{0}) (fun _ => rfl) (· < ·)).step a b ↔
      (ZeroParadox.Motion.ofTotal (id : Ordinal.{0} → Ordinal.{0}) (fun _ => rfl) (· < ·)).step
        (σ b) (σ a) :=
  ZeroParadox.Motion.not_exists_involution_reverses_lt
example : ¬ ∃ σ : WithBot ℤ → WithBot ℤ, Function.Involutive σ ∧
    ∀ a b, (ZeroParadox.Motion.ofTotal (id : WithBot ℤ → WithBot ℤ) (fun _ => rfl) (· < ·)).step a b ↔
      (ZeroParadox.Motion.ofTotal (id : WithBot ℤ → WithBot ℤ) (fun _ => rfl) (· < ·)).step
        (σ b) (σ a) :=
  ZeroParadox.Motion.not_exists_involution_reverses_lt
example : ¬ WellFounded ((· < ·) : WithBot ℤ → WithBot ℤ → Prop) :=
  ZeroParadox.not_wf_of_descent (fun n : ℕ => ((-(n : ℤ) : ℤ) : WithBot ℤ))
    (fun n => WithBot.coe_lt_coe.2 (by omega))
-- Statement: CONTROLS: `<` is reversed by negation on ℤ (no least element) and by `Fin.rev` on `Fin 3`
-- (a maximal element).
example : ∀ a b : ℤ, a < b ↔ -b < -a := fun _ _ => neg_lt_neg_iff.symm
example : ∀ a b : Fin 3, a < b ↔ Fin.rev b < Fin.rev a := by decide
-- Statement: member on the same carrier: OVER `0 → ∞` alone, reversed by the involution exchanging `0`
-- and `∞`.
example : let σ : OnePoint ℕ → OnePoint ℕ := fun o => match o with
      | none => some 0
      | some 0 => none
      | some (n + 1) => some (n + 1)
    Function.Involutive σ ∧ ∀ a b : OnePoint ℕ,
      (a = some 0 ∧ b = none) ↔ (σ b = some 0 ∧ σ a = none) := by
  intro σ
  have l1 : ∀ b, σ b = some 0 ↔ b = none := by
    intro b
    rcases b with _ | _ | m
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun h => absurd (Option.some.inj h) (Nat.succ_ne_zero m), fun h => (nomatch h)⟩
  have l2 : ∀ a, σ a = none ↔ a = some 0 := by
    intro a
    rcases a with _ | _ | n
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => (nomatch h), fun h => absurd (Option.some.inj h) (Nat.succ_ne_zero n)⟩
  refine ⟨fun o => ?_, fun a b => ⟨fun ⟨ha, hb⟩ => ⟨(l1 b).2 hb, (l2 a).2 ha⟩,
    fun ⟨hb, ha⟩ => ⟨(l2 a).1 ha, (l1 b).1 hb⟩⟩⟩
  rcases o with _ | _ | n <;> rfl
-- Statement: members: `Fin 3` with OVER `0 → 1 → 2` and `Fin.rev`; `Bool` with OVER `false → true` and
-- `not`, the two-state step off ⊥ of `Bool`.
example : ∀ a b : Fin 3, ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ↔
    ((Fin.rev b = 0 ∧ Fin.rev a = 1) ∨ (Fin.rev b = 1 ∧ Fin.rev a = 2)) := by decide
example : ∀ a b : Bool, (a = false ∧ b = true) ↔ ((!b) = false ∧ (!a) = true) := by decide
-- Statement: member: ℤ with OVER `a ↦ a + 1`, and negation (`[propext, Quot.sound]`).
example : ∀ a b : ℤ, (b = a + 1 ↔ -a = -b + 1) := fun a b => by constructor <;> intro h <;> omega
-- Statement: the ends of those motions. `Fin 3`, OVER `0 → 1 → 2`: the source is `0` and the sink `2`
-- (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (id : Fin 3 → Fin 3) (fun _ => rfl)
      (fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)))
    {y | M.reverse.NoStepAt y} = {0} ∧ {y | M.NoStepAt y} = {2} := by
  intro M
  refine ⟨Set.ext fun y => ?_, Set.ext fun y => ?_⟩ <;>
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, ZeroParadox.Motion.NoStepAt,
      ZeroParadox.Motion.reverse, flip, M, ZeroParadox.Motion.ofTotal] <;> revert y <;> decide
-- Statement: `Bool`, OVER `false → true`: the source is `false` and the sink `true`
-- (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl)
      (fun a b => a = false ∧ b = true))
    {y | M.reverse.NoStepAt y} = {false} ∧ {y | M.NoStepAt y} = {true} := by
  intro M
  refine ⟨Set.ext fun y => ?_, Set.ext fun y => ?_⟩ <;>
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, ZeroParadox.Motion.NoStepAt,
      ZeroParadox.Motion.reverse, flip, M, ZeroParadox.Motion.ofTotal] <;> revert y <;> decide
-- Statement: ℤ, OVER `a ↦ a + 1`: no source, no sink, and no point steps only to itself
-- (`[propext, Quot.sound]`).
example : let M := ZeroParadox.Motion.ofTotal (id : ℤ → ℤ) (fun _ => rfl) (fun a b => b = a + 1)
    (∀ y, ¬ M.reverse.NoStepAt y) ∧ (∀ y, ¬ M.NoStepAt y) ∧ ∀ y, ¬ M.SelfOnlyAt y := by
  intro M
  exact ⟨fun y h => h (y - 1) (show y = y - 1 + 1 by omega), fun y h => h (y + 1) rfl,
    fun y ⟨h, _⟩ => by change y = y + 1 at h; omega⟩
-- Statement: `OnePoint ℕ`, OVER `Option.map Nat.succ`: the only source is `0`, there is no sink, and `∞`
-- steps only to itself and is stepped into only from itself (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (id : OnePoint ℕ → OnePoint ℕ) (fun _ => rfl)
      (fun a b => b = Option.map Nat.succ a))
    {y | M.reverse.NoStepAt y} = {OnePoint.some 0} ∧ (∀ y, ¬ M.NoStepAt y) ∧
      M.SelfOnlyAt OnePoint.infty ∧ M.reverse.SelfOnlyAt OnePoint.infty := by
  intro M
  refine ⟨Set.ext fun y => ⟨fun h => ?_, fun h => ?_⟩, fun y h => h _ rfl,
    ⟨rfl, fun b hb => hb⟩, ⟨rfl, fun a ha => ?_⟩⟩
  · rcases y with _ | _ | n
    · exact absurd (show M.reverse.step OnePoint.infty OnePoint.infty from rfl) (h OnePoint.infty)
    · rfl
    · exact absurd (show M.reverse.step (OnePoint.some (n + 1)) (OnePoint.some n) from rfl)
        (h (OnePoint.some n))
  · rw [Set.mem_singleton_iff] at h
    subst h
    intro a ha
    change OnePoint.some 0 = Option.map Nat.succ a at ha
    rcases a with _ | n
    · exact nomatch ha
    · exact Nat.succ_ne_zero n (Option.some.inj ha).symm
  · change OnePoint.infty = Option.map Nat.succ a at ha
    rcases a with _ | n
    · rfl
    · exact nomatch ha
-- Statement: the same carrier, OVER `0 → ∞` alone: the source that steps is `0` and the sink stepped
-- into is `∞`; a point that does neither, such as `1`, is a source and a sink at once
-- (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (id : OnePoint ℕ → OnePoint ℕ) (fun _ => rfl)
      (fun a b => a = OnePoint.some 0 ∧ b = OnePoint.infty))
    {y | M.reverse.NoStepAt y ∧ ∃ b, M.step y b} = {OnePoint.some 0} ∧
      {y | M.NoStepAt y ∧ ∃ a, M.step a y} = {OnePoint.infty} ∧
      M.reverse.NoStepAt (OnePoint.some 1) ∧ M.NoStepAt (OnePoint.some 1) := by
  intro M
  refine ⟨Set.ext fun y => ⟨fun ⟨_, b, hb⟩ => hb.1, fun h => ?_⟩,
    Set.ext fun y => ⟨fun ⟨_, a, ha⟩ => ha.2, fun h => ?_⟩, fun a ha => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at h; subst h
    exact ⟨fun a ha => (nomatch ha.2), OnePoint.infty, rfl, rfl⟩
  · rw [Set.mem_singleton_iff] at h; subst h
    exact ⟨fun b hb => (nomatch hb.1), OnePoint.some 0, rfl, rfl⟩
  · exact nomatch ha.2
  · exact absurd (Option.some.inj hb.1) (by decide)
-- Statement: the run motion: the sinks are exactly the halted configurations, and a self-looping
-- configuration steps only to itself and is no sink (`[propext, Classical.choice, Quot.sound]`, which
-- `runMotion` carries, § XIII).
#check @ZeroParadox.runMotion_noStepAt_iff      -- Statement: in the run motion, no step at `s` iff `f s = none`
example {σ : Type} (f : σ → Option σ) (s : σ) (h : ZeroParadox.LoopsInPlace f s) :
    (ZeroParadox.runMotion f).SelfOnlyAt s ∧ ¬ (ZeroParadox.runMotion f).NoStepAt s :=
  ⟨⟨show s ∈ f s by rw [h]; rfl, fun b hb => by
      change b ∈ f s at hb; rw [h] at hb; exact (Option.mem_some_iff.1 hb).symm⟩,
    fun hn => hn s (show s ∈ f s by rw [h]; rfl)⟩
-- Statement: NON-MEMBER by `bijOn_sources_sinks`: the machine `0 ↦ 2`, `1 ↦ 2`, `2` halted, on `Fin 3`
-- has the sources `0` and `1` and the one sink `2`, so no involution reverses it
-- (`[propext, Classical.choice, Quot.sound]`).
example : ¬ ∃ σ : Fin 3 → Fin 3, Function.Involutive σ ∧ ∀ a b,
    (ZeroParadox.runMotion (fun a : Fin 3 => if a = 2 then none else some 2)).step a b ↔
      (ZeroParadox.runMotion (fun a : Fin 3 => if a = 2 then none else some 2)).step (σ b) (σ a) := by
  rintro ⟨σ, hσ, hr⟩
  have hb := ZeroParadox.Motion.bijOn_sources_sinks hσ hr
  have src : ∀ y : Fin 3, y ≠ 2 →
      (ZeroParadox.runMotion (fun a : Fin 3 => if a = 2 then none else some 2)).reverse.NoStepAt y := by
    intro y hy a ha
    change y ∈ (if a = 2 then none else some 2) at ha
    revert ha hy; revert a y; decide
  have snk : ∀ y : Fin 3,
      (ZeroParadox.runMotion (fun a : Fin 3 => if a = 2 then none else some 2)).NoStepAt y → y = 2 := by
    intro y hy
    by_contra hne
    fin_cases y
    · exact hy 2 (show (if (0 : Fin 3) = 2 then none else some 2) = some 2 from rfl)
    · exact hy 2 (show (if (1 : Fin 3) = 2 then none else some 2) = some 2 from rfl)
    · exact hne rfl
  have h0 := snk _ (hb.mapsTo (src 0 (by decide)))
  have h1 := snk _ (hb.mapsTo (src 1 (by decide)))
  exact absurd (hσ.injective (h0.trans h1.symm)) (by decide)
-- Statement: the converse fails: on `Fin 4` with OVER `0 → 1 → 2 → 3` and `0 → 2`, the one source is `0`
-- and the one sink `3`, and no involution reverses it (`[propext]`).
example : ¬ ∃ σ : Fin 4 → Fin 4, Function.Involutive σ ∧
    ∀ a b : Fin 4, ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ b = 2)) ↔
      ((σ b = 0 ∧ σ a = 1) ∨ (σ b = 1 ∧ σ a = 2) ∨ (σ b = 2 ∧ σ a = 3) ∨ (σ b = 0 ∧ σ a = 2)) := by
  rintro ⟨σ, hσ, hr⟩
  have noPred0 : ∀ a : Fin 4, ¬ ((a = 0 ∧ (0 : Fin 4) = 1) ∨ (a = 1 ∧ (0 : Fin 4) = 2) ∨
      (a = 2 ∧ (0 : Fin 4) = 3) ∨ (a = 0 ∧ (0 : Fin 4) = 2)) := by decide
  have s0 : ∀ b : Fin 4, ¬ ((σ 0 = 0 ∧ b = 1) ∨ (σ 0 = 1 ∧ b = 2) ∨ (σ 0 = 2 ∧ b = 3) ∨
      (σ 0 = 0 ∧ b = 2)) := by
    intro b hb
    apply noPred0 (σ b)
    have := (hr (σ b) 0).2
    rw [hσ b] at this
    exact this hb
  have e0 : σ 0 = 3 := by
    revert s0; generalize σ 0 = x; revert x; decide
  have e1 : σ 1 = 2 := by
    have h := (hr 0 1).1 (Or.inl ⟨rfl, rfl⟩)
    rw [e0] at h
    revert h; generalize σ 1 = x; revert x; decide
  have e2 : σ 2 = 2 := by
    have h := (hr 0 2).1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    rw [e0] at h
    revert h; generalize σ 2 = x; revert x; decide
  exact absurd (hσ.injective (e1.trans e2.symm)) (by decide)
-- Statement: and there the source is `0` and the sink `3` (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (id : Fin 4 → Fin 4) (fun _ => rfl)
      (fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ b = 2)))
    {y | M.reverse.NoStepAt y} = {0} ∧ {y | M.NoStepAt y} = {3} := by
  intro M
  refine ⟨Set.ext fun y => ?_, Set.ext fun y => ?_⟩ <;>
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, ZeroParadox.Motion.NoStepAt,
      ZeroParadox.Motion.reverse, flip, M, ZeroParadox.Motion.ofTotal] <;> revert y <;> decide
-- Statement: counting a self-loop as an end: the points stepped into only from themselves or from
-- nothing map one-to-one onto the points stepping only to themselves or nowhere (no axioms) ...
example {α : Type} {M : ZeroParadox.Motion α} {σ : α → α} (hσ : Function.Involutive σ)
    (hr : ∀ a b, M.step a b ↔ M.step (σ b) (σ a)) :
    Set.BijOn σ {y | ∀ a, M.step a y → a = y} {y | ∀ b, M.step y b → b = y} := by
  refine ⟨fun y hy b hb => ?_, hσ.injective.injOn, fun z hz => ⟨σ z, fun a ha => ?_, hσ z⟩⟩
  · have h := (hr (σ b) y).2 (by rw [hσ b]; exact hb)
    rw [← hσ b, hy _ h]
  · have h := (hr a (σ z)).1 ha
    rw [hσ z] at h
    rw [← hσ a, hz _ h]
-- Statement: ... and on `OnePoint ℕ` under `Option.map Nat.succ` the first set is `{0, ∞}` and the
-- second `{∞}`, so that count refuses a reversal too (`[propext, Quot.sound]`).
example : let M := (ZeroParadox.Motion.ofTotal (id : OnePoint ℕ → OnePoint ℕ) (fun _ => rfl)
      (fun a b => b = Option.map Nat.succ a))
    {y | ∀ a, M.step a y → a = y} = {OnePoint.some 0, OnePoint.infty} ∧
      {y | ∀ b, M.step y b → b = y} = {OnePoint.infty} := by
  intro M
  refine ⟨Set.ext fun y => ⟨fun h => ?_, fun h => ?_⟩, Set.ext fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases y with _ | _ | n
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact absurd (h (OnePoint.some n) rfl) (fun e => by have := Option.some.inj e; omega)
  · rcases h with rfl | rfl
    · intro a ha
      change OnePoint.some 0 = Option.map Nat.succ a at ha
      rcases a with _ | n
      · exact nomatch ha
      · exact absurd (Option.some.inj ha).symm (Nat.succ_ne_zero n)
    · intro a ha
      change OnePoint.infty = Option.map Nat.succ a at ha
      rcases a with _ | n
      · rfl
      · exact nomatch ha
  · rcases y with _ | n
    · rfl
    · exact absurd (h _ rfl) (fun e => by have := Option.some.inj e; omega)
  · rw [Set.mem_singleton_iff] at h; subst h
    intro b hb; exact hb
-- Statement: the adjoined points. `Option σ` under `Option.map f`: `none` steps only to itself and is
-- stepped into only from itself, so it is neither a source nor a sink (`[propext]`).
example {σ : Type} (f : σ → σ) : let M := (ZeroParadox.Motion.ofTotal (id : Option σ → Option σ)
      (fun _ => rfl) (fun a b => b = Option.map f a))
    M.SelfOnlyAt none ∧ M.reverse.SelfOnlyAt none ∧ ¬ M.NoStepAt none ∧ ¬ M.reverse.NoStepAt none := by
  intro M
  refine ⟨⟨rfl, fun b hb => hb⟩, ⟨rfl, fun a ha => ?_⟩, fun h => h none rfl, fun h => h none rfl⟩
  change none = Option.map f a at ha
  rcases a with _ | x
  · rfl
  · exact nomatch ha
-- Statement: `TriStep σ` as the codomain of a step `g`: on `σ` with OVER `g a = step b`, a configuration
-- at either adjoined value, `halted` or `idle`, has no step (`[propext]`).
example {σ : Type} (g : σ → ZeroParadox.TriStep σ) (s : σ)
    (h : g s = ZeroParadox.TriStep.halted ∨ g s = ZeroParadox.TriStep.idle) :
    (ZeroParadox.Motion.ofTotal (id : σ → σ) (fun _ => rfl)
      (fun a b => g a = ZeroParadox.TriStep.step b)).NoStepAt s := by
  intro b hb
  change g s = ZeroParadox.TriStep.step b at hb
  rcases h with h | h <;> rw [h] at hb <;> exact nomatch hb
-- Statement: `E0Note` under `e0OmegaPow`: ⊤ of `E0Note`, the adjoined point, steps only to itself and
-- is stepped into only from itself, and `e0Coe 0` is a source (`[propext]`).
example : let M := (ZeroParadox.Motion.ofTotal (id : ZeroParadox.E0Note → ZeroParadox.E0Note)
      (fun _ => rfl) (fun a b => b = ZeroParadox.e0OmegaPow a))
    M.SelfOnlyAt ⊤ ∧ M.reverse.SelfOnlyAt ⊤ ∧ M.reverse.NoStepAt (ZeroParadox.e0Coe 0) := by
  intro M
  refine ⟨⟨rfl, fun b hb => hb⟩, ⟨rfl, fun a ha => ?_⟩, fun a ha => ?_⟩
  · change ⊤ = ZeroParadox.e0OmegaPow a at ha
    induction a using WithTop.recTopCoe with
    | top => rfl
    | coe x => exact absurd ha.symm WithTop.coe_ne_top
  · change ZeroParadox.e0Coe 0 = ZeroParadox.e0OmegaPow a at ha
    induction a using WithTop.recTopCoe with
    | top => exact absurd ha WithTop.coe_ne_top
    | coe x =>
      have h' := WithTop.coe_injective ha
      unfold ZeroParadox.omegaPow at h'
      exact nomatch congrArg ZeroParadox.ofSyn h'
-- Statement: the wheel carrier `ZPWheelElem` is ℚ with two adjoined points.
example : ZeroParadox.ZPWheelElem ≃ Option (Option ℚ) where
  toFun x := match x with
    | .bot => none
    | .inf => some none
    | .fin q => some (some q)
  invFun o := match o with
    | none => .bot
    | some none => .inf
    | some (some q) => .fin q
  left_inv x := by cases x <;> rfl
  right_inv o := by rcases o with _ | _ | q <;> rfl
-- Statement: there, OVER the wheel inversion `/` (an involution, `winv_winv`): `0·/0` steps only to
-- itself, and `0` and `∞` are exchanged, each stepping elsewhere. The exchange is the INVERSION kind,
-- two distinct points swapped, never the coincidence of the pole ⊥ = 0 = ∞, which is a chart claim
-- (`ZeroParadox/BottomCannotBe.lean` § INVERSION).
example : (ZeroParadox.Motion.ofFun ZeroParadox.zpwInv).SelfOnlyAt ZeroParadox.ZPWheelElem.bot ∧
    ZeroParadox.zpwInv (.fin 0) = .inf ∧ ZeroParadox.zpwInv .inf = .fin 0 ∧
    (ZeroParadox.Motion.ofFun ZeroParadox.zpwInv).LeavesAt (.fin 0) ∧
    (ZeroParadox.Motion.ofFun ZeroParadox.zpwInv).LeavesAt .inf :=
  ⟨(ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 rfl, ZeroParadox.zpw_inv_zero_eq_inf,
    ZeroParadox.zpw_inv_inf_eq_zero,
    (ZeroParadox.Motion.leavesAt_ofFun_iff _ _).2 (by rw [ZeroParadox.zpw_inv_zero_eq_inf]; simp),
    (ZeroParadox.Motion.leavesAt_ofFun_iff _ _).2 (by rw [ZeroParadox.zpw_inv_inf_eq_zero]; simp)⟩
#check @ZeroParadox.wheelBot_selfOnlyAt_winv     -- Statement: in every wheel, `0·/0` steps only to itself under `/`
-- Statement: CONTROL, no adjoined point: in a group with zero (ℚ), inversion fixes `0` (`inv_zero`), so
-- `0` steps only to itself.
example : (ZeroParadox.Motion.ofFun (Inv.inv : ℚ → ℚ)).SelfOnlyAt 0 :=
  (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 inv_zero
#check @ZeroParadox.wheel_three_distinct         -- Statement: in a non-trivial wheel, `0`, `/0`, `0·/0` are pairwise distinct
#check @ZeroParadox.wheel_trivial_of_bot_eq_zero -- Statement: in a wheel, `0·/0 = 0` makes every two elements equal
#check @ZeroParadox.TwoZeros.ends_injective           -- Statement: `R` a commutative semiring, `S` a submonoid: in the wheel of fractions over `WithZero R` at the image of `S`, the two zeros and their reciprocals, indexed by `Pole × Bool`, are four distinct elements iff `0` of `R` is not in `S`
#check @ZeroParadox.TwoZeros.mergeW_eq_pole_iff       -- Statement: merging the two zeros sends to each of the poles `0`, `/0` of the wheel of fractions of `R` its two copies and nothing else, iff `0` of `R` is not in `S`; for every `S` it sends exactly four elements to `0·/0` (an `example`)
-- Adding an element of `R` on that wheel, from zero's side (`addAtZero`) and read from infinity (`addAtInf`):
#check @ZeroParadox.TwoZeros.isFixedPt_addAtInf_iff   -- Statement: the reciprocal carries the fixed points of the one step to those of the other; adding fixes both infinities (`addAtZero_infty`), read from infinity it fixes both zeros (`addAtInf_zero`)
#check @ZeroParadox.TwoZeros.addAtInf_addAtZero_ends  -- Statement: adding the old zero once from each side sends each of the four ends to the old end of its pole; from one side only, it fixes both ends of the other pole
#check @ZeroParadox.TwoZeros.addAtInf_ne              -- Statement: read from infinity, no step ends at the new infinity; from zero's side none ends at the new zero (`addAtZero_ne`)
-- Add one, times `c` and the reciprocal on the wheel of fractions of a commutative ring `K` at a submonoid `S`, which
-- is the nonzero elements of `K` in the last two lines
-- (`ZeroParadox/Algebra/WheelMotions.lean`; its hypotheses on `K` are in each signature):
#check @ZeroParadox.WheelMotions.common_fixed_iff         -- Statement: for every commutative ring and every `S`, `0·/0` is the only element fixed by both add one and the reciprocal
#check @ZeroParadox.WheelMotions.eq_bot_iff_of_map        -- Statement: for `c` in `S`, none of the three sends another element to `0·/0`; times `0` sends `/0` there (an `example`)
#check @ZeroParadox.WheelMotions.addOne_fixed_iff_discrete -- Statement: "every fixed point of add one is `/0` or `0·/0`" iff every element of `K` is `0` or not
#check @ZeroParadox.WheelMotions.double_differ_iff_stable -- Statement: for `1 + 1 ≠ 0`, "wherever `x + x` and `x · (1 + 1)` differ, `x = /0`" iff `¬¬ b = 0` gives `b = 0` in `K`
-- An additive group with an absorbing point, beside the same group with a new identity
-- (`ZeroParadox/Algebra/AdjoinedConverse.lean`), one step adding any element:
#check @ZeroParadox.AdjoinedConverse.errStep_converse     -- Statement: INVERSION: each step relation is the converse of the other, the extra points matched and the group fixed
#check @ZeroParadox.AdjoinedConverse.no_unreversed_match  -- Statement: CONTROL: for a nontrivial group no injective map, so no bijection, matches them without the reversal
#check @ZeroParadox.AdjoinedConverse.bothStep_exchange    -- Statement: with both points adjoined, exchanging them reverses the relation
-- Multiply by `c`, then add `z` or nothing, on a ring with a new zero (`ZeroParadox/Algebra/StepSettings.lean`):
#check @ZeroParadox.StepSettings.step_tfae                -- Statement: for left-regular `c`, the step is injective iff it fixes the new zero iff the new zero is in its range iff nothing is added
#check @ZeroParadox.StepSettings.settings_comp            -- Statement: over `ℂ`, for nonzero multipliers, under composition sizes multiply, angles add, and "something was added" is an "or"
#check @ZeroParadox.StepSettings.dist_step                -- Statement: on a normed field, distances are multiplied by the size of `c`, whatever is added; where a point goes is not decided by the size (two `example`s)
-- The common meadow `ℚ_a` (Bergstra & Ponse, arXiv:1406.6878v4) on `Option ℚ`, ℚ with one adjoined point:
#check @ZeroParadox.cm_inv_inv                   -- Statement: their (e13), `(x⁻¹)⁻¹ = x + 0·x⁻¹`, on the model
#check @ZeroParadox.cm_a_selfOnly                -- Statement: under inversion, `a` steps only to itself
#check @ZeroParadox.cm_zero_one_way              -- Statement: under inversion, `0` steps to `a` and `a` not to `0`
#check @ZeroParadox.cm_not_involutive            -- Statement: inversion is not an involution, `(0⁻¹)⁻¹ ≠ 0` (it is `a`, by the two lines around it)
#check @ZeroParadox.cm_preimage_a                -- Statement: exactly `a` and `0` step into `a` under inversion
#check @ZeroParadox.cm_a_absorbs                 -- Statement: with OVER `x → x + z`, `a` steps only to itself and every point steps to it
-- Reading: comparing the totalisations of division on ℚ by the values they adjoin outside ℚ is
-- Bergstra's frame (J. A. Bergstra, "Division by Zero: A Survey of Options", Transmathematica 1(1),
-- 2019, § 3, pp. 9–18: the common meadow § 3.1, `0⁻¹ = 0` § 3.2, `0⁻¹ = 1` § 3.3, one added point `∞`
-- with `0⁻¹ = ∞` and `∞⁻¹ = 0` § 3.4, the wheel § 3.5, the transrationals § 3.6; J. A. Bergstra and
-- J. V. Tucker, "The Wheel of Rational Numbers as an Abstract Data Type", WADT 2020, LNCS 12669,
-- pp. 13–30, § 1 pp. 13–14 and p. 29). The corpus reads three of the structures his survey compares
-- through the die, an instance of his frame and not the reverse, each by the shape of its inversion: the involutive meadow
-- ℚ₀ (the ℚ control above), where `0` is fixed and inversion is an involution; the common meadow ℚ_a,
-- where inversion is a one-way arrow `0 → a`, not an involution, and `a` absorbs addition; the wheel,
-- where `0` and `∞` are exchanged and `0·/0` is the fixed centre. The number of adjoined points does
-- not decide the shape: the survey's ℚ∞ adds one point and its inversion exchanges `0` and `∞` (§ 3.4),
-- and its ℚ₁ adds none and its inversion is not an involution (§ 3.3). This is a reading of separate
-- results, not a theorem; no structural connection between the three structures is claimed.
-- Statement: the two counter-instances' inversions alone, on their carriers: on `Option ℚ` (`none`
-- for `∞`), `0⁻¹ = ∞` with `∞⁻¹ = 0` is an involution; on ℚ, `0⁻¹ = 1` is not.
example : (∀ x : Option ℚ,
      (fun y : Option ℚ => match y with | none => some 0 | some q => if q = 0 then none else some q⁻¹)
        ((fun y : Option ℚ => match y with | none => some 0 | some q => if q = 0 then none else some q⁻¹) x)
        = x) ∧
    (fun q : ℚ => if q = 0 then (1 : ℚ) else q⁻¹) ((fun q : ℚ => if q = 0 then (1 : ℚ) else q⁻¹) 0) ≠ 0 := by
  refine ⟨fun x => ?_, by simp⟩
  rcases x with _ | q
  · simp
  · by_cases hq : q = 0
    · subst hq; simp
    · simp [hq]
#check @ZeroParadox.rInv_conj_rScale            -- Statement: on `OnePoint ℚ_[2]`, `rInv ∘ rScale n ∘ rInv = rScale (-n)`
-- Statement: `OnePoint ℚ_[2]` under `rScale n`: `rInv` reverses the motion, `0` and `∞` each step only
-- to themselves, and there is no source and no sink (`[propext, Classical.choice, Quot.sound]`).
example (n : ℤ) : let M := (ZeroParadox.Motion.ofTotal (id : ZeroParadox.Sphere → ZeroParadox.Sphere)
      (fun _ => rfl) (fun a b => b = ZeroParadox.rScale n a))
    (∀ a b, M.step a b ↔ M.step (ZeroParadox.rInv b) (ZeroParadox.rInv a)) ∧
      M.SelfOnlyAt (OnePoint.some 0) ∧ M.SelfOnlyAt OnePoint.infty ∧
      (∀ y, ¬ M.reverse.NoStepAt y) ∧ (∀ y, ¬ M.NoStepAt y) := by
  intro M
  have inv : ∀ z, ZeroParadox.rScale n (ZeroParadox.rScale (-n) z) = z := fun z => by
    rw [ZeroParadox.rScale_add, add_neg_cancel, ZeroParadox.rScale_zero]; rfl
  have inv' : ∀ z, ZeroParadox.rScale (-n) (ZeroParadox.rScale n z) = z := fun z => by
    rw [ZeroParadox.rScale_add, neg_add_cancel, ZeroParadox.rScale_zero]; rfl
  have conj : ∀ z, ZeroParadox.rScale n (ZeroParadox.rInv z) =
      ZeroParadox.rInv (ZeroParadox.rScale (-n) z) := fun z => by
    rw [← ZeroParadox.rInv_conj_rScale n z, ZeroParadox.rInv_involutive]
  refine ⟨fun a b => ?_, ⟨(ZeroParadox.rScale_fixes_poles n).1.symm,
      fun b hb => hb.trans (ZeroParadox.rScale_fixes_poles n).1⟩,
    ⟨rfl, fun b hb => hb⟩, fun y h => h (ZeroParadox.rScale (-n) y) (inv y).symm, fun y h => h _ rfl⟩
  change b = ZeroParadox.rScale n a ↔ ZeroParadox.rInv a = ZeroParadox.rScale n (ZeroParadox.rInv b)
  rw [conj]
  constructor
  · rintro rfl; rw [inv']
  · intro h
    rw [ZeroParadox.rInv_involutive.injective h, inv]
-- Statement: the reverse half: under `rScale n`, `0` and `∞` of `OnePoint ℚ_[2]` are each stepped
-- into only from themselves.
example (n : ℤ) : let M := (ZeroParadox.Motion.ofTotal (id : ZeroParadox.Sphere → ZeroParadox.Sphere)
      (fun _ => rfl) (fun a b => b = ZeroParadox.rScale n a))
    M.reverse.SelfOnlyAt (OnePoint.some 0) ∧ M.reverse.SelfOnlyAt OnePoint.infty := by
  intro M
  have inv' : ∀ z, ZeroParadox.rScale (-n) (ZeroParadox.rScale n z) = z := fun z => by
    rw [ZeroParadox.rScale_add, neg_add_cancel, ZeroParadox.rScale_zero]; rfl
  refine ⟨⟨(ZeroParadox.rScale_fixes_poles n).1.symm, fun b hb => ?_⟩, ⟨rfl, fun b hb => ?_⟩⟩
  · have hb' : OnePoint.some 0 = ZeroParadox.rScale n b := hb
    rw [← inv' b, ← hb']; exact (ZeroParadox.rScale_fixes_poles (-n)).1
  · have hb' : OnePoint.infty = ZeroParadox.rScale n b := hb
    rw [← inv' b, ← hb']; rfl
#check @ZeroParadox.rInv_swaps                   -- Statement: `rInvHomeo` sends `0` to `∞` and `∞` to `0` on `OnePoint ℚ_[2]`: the INVERSION witness, two distinct points exchanged, not the coincidence
-- Reading: Tim's reading of the two ends, measured. A source (nothing steps in) and a sink (nothing
-- steps out) are roles of the MOTION, not points of its carrier, and a reversal maps the first
-- one-for-one onto the second (`bijOn_sources_sinks`), as `0` and `∞` under `0 → ∞` on `OnePoint ℕ`.
-- Read as the motion's local 0 and local ∞ they pair with the pole ⊥ = 0 = ∞, a chart claim
-- (`ZeroParadox/BottomCannotBe.lean` § INVERSION), as a reading, not an identity. The implication runs
-- one way: a reversal matches the ends, matched ends force no reversal (`Fin 4`), and a reversal needs
-- no ends (ℤ). An adjoined point that the motion maps to itself is not an end in the no-step sense (in
-- the self-loop count above it falls in both sets): it steps only to itself and is stepped into only
-- from itself, INVARIANT under reversal (`Option.map`; ⊤ of `E0Note`; `∞` of `OnePoint ℚ_[2]` under
-- `rScale n`, where `0`, not adjoined, behaves the same, `rInv` reverses the motion, and `rInv_swaps`
-- exchanges the two). ⊤ of `E0Note` is the point `e0Repr` sends to ε₀, and ε₀ is the minimum step
-- next to the pole, never the pole, and the tower's supremum, both at once (`epsilon0_min_eq_max`,
-- `ZeroParadox/Ordinal/Epsilon0CannotBe.lean` § III); it sits
-- in that list beside `∞` as a self-loop, not as the pole's infinity. An
-- adjoined value in the step's codomain gives a sink instead (`runMotion`; both `TriStep` values, which
-- the relation does not tell apart). Under a function a halted and a self-looping configuration share
-- a fate (§ XI); under reversal the first goes to a source and the second to a point stepped into only
-- from itself. The adjoined-points switch (§ I) counts points of the carrier, not ends of a motion, and
-- stands as stated in § I.

/-! ### § XV. Diagonal faces as inputs to the die's motion: carrier, map, witness, quotient -/
-- Reading: each face below enters as INPUTS: a carrier `β` and a self-map `g` (or a relation); the
-- Lawvere and Cantor entries and the computability witness also take a class of admissible maps with
-- a witness (`HasWitnessRel`); Rice, Löb and the biproduct entries take a quotient, where the face's
-- fixed point holds only up to an equivalence. No classification of the faces is claimed. Reading
-- (cited, not claimed): Lawvere 1969 (TAC reprint p. 3) says the similarity of "the famous arguments
-- of Cantor, Russell, Gödel and Tarski ... suggests that these arguments should all be special cases
-- of a single theorem" and offers "a fixed-point theorem in cartesian closed categories which seems
-- to play this role"; extending Lawvere, Yanofsky 2003 treats the
-- halting problem (pp. 11–12), the diagonal lemma (Theorem 4, pp. 15–16), Löb's paradox (p. 18), the
-- recursion theorem (pp. 18–19) and Rice (p. 19). No shared mechanism among the faces below is claimed.
#check @ZeroParadox.Motion.ofFun                 -- Statement: encoding 1: UP the identity, OVER the graph of `g`
#check @ZeroParadox.Motion.selfOnlyAt_ofFun_iff  -- Statement: there `y` steps to itself only iff `g y = y`; both directions
#check @ZeroParadox.Motion.leavesAt_ofFun_iff    -- Statement: and `y` steps elsewhere iff `g y ≠ y`; both directions
#check @ZeroParadox.Motion.not_selfOnlyAt_and_leavesAt -- Statement: no point does both, in any motion
#check @ZeroParadox.Motion.ofFixedPoints         -- Statement: encoding 2: UP the partial identity on the fixed points of `g`, OVER the graph of `g`
#check @ZeroParadox.Motion.isLanding_ofFixedPoints_iff -- Statement: there `y` is a landing iff `g y = y`; both directions
-- Statement: in encoding 2, UP is total iff `g` is the identity; both directions.
example {β : Type} (g : β → β) : (ZeroParadox.Motion.ofFixedPoints g).UpTotal ↔ ∀ x, g x = x := Iff.rfl
#check @ZeroParadox.Motion.not_corner_of_fun     -- Statement: if OVER is the graph of a function `g` and every landing is fixed by `g`, no corner; one way, any UP
#check @ZeroParadox.Motion.not_corner_ofFixedPoints -- Statement: so encoding 2 never fires the corner
#check @ZeroParadox.Motion.corner_ofTotal_iff    -- Statement: if UP `r` is idempotent with the fixed points of `g`, and OVER is the graph of `h`, the corner fires iff some fixed point `y` of `g` has `h y` not fixed by `g`; both directions
-- Statement: CONTROL: with `h = g` the corner does not fire: the ordinal tower motion (UP `nfp (ω^·)`,
-- OVER `ω^·`).
example : ¬ ZeroParadox.ordinalTowerMotion.{0}.Corner := fun hc => by
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  obtain ⟨y, hy, hn'⟩ := (ZeroParadox.Motion.corner_ofTotal_iff
    (Ordinal.nfp fun a => Ordinal.omega0 ^ a) (fun a => Ordinal.omega0 ^ a)
    (fun a => Ordinal.omega0 ^ a) (fun x => Ordinal.nfp_eq_self (Ordinal.nfp_fp hn x))
    (fun x => ⟨fun h => h ▸ Ordinal.nfp_fp hn x, Ordinal.nfp_eq_self⟩)).1 hc
  exact hn' (by rw [hy, hy])
#check @ZeroParadox.ordinalSuccMotion_corner     -- Statement: with OVER `Order.succ` instead (`ordinalSuccMotion`), the motion has a corner; the type names no point, and the proof's witness is ε₀
#check @ZeroParadox.selfOnlyAt_of_witnessRel     -- Statement: Lawvere: if `β` has a witness relative to `M` and `M g`, some point steps to itself only in `ofFun g`; one way
#check @ZeroParadox.hasLanding_ofFixedPoints_of_witnessRel -- Statement: and encoding 2 then has a landing; one way
#check @ZeroParadox.no_witnessRel_of_leavesAt    -- Statement: Cantor: if `M g` and `ofFun g` steps elsewhere everywhere, no witness relative to `M`; one way
-- Statement: CONTROL: `Bool` negation steps elsewhere everywhere, so `Bool` has no witness relative to
-- the class of all maps.
example : ¬ ZeroParadox.HasWitnessRel Bool (fun _ => True) :=
  ZeroParadox.no_witnessRel_of_leavesAt (g := fun b => !b) trivial
    fun b => (ZeroParadox.Motion.leavesAt_ofFun_iff _ b).2 (by cases b <;> decide)
-- Statement: Cantor, Russell, Tarski (`cantor_via_engine`, `russell_via_engine`,
-- `tarski_no_internal_truth`): no `e : A → (A → Prop)` is onto, since `ofFun Not` steps elsewhere at
-- every proposition.
example {A : Type} (e : A → (A → Prop)) : ¬ Function.Surjective e := fun he =>
  let ⟨b, hb⟩ := Function.exists_fixed_point_of_surjective e he Not
  ZeroParadox.Motion.not_selfOnlyAt_and_leavesAt _ b
    ⟨(ZeroParadox.Motion.selfOnlyAt_ofFun_iff Not b).2 hb, ZeroParadox.Motion.leavesAt_ofFun_not b⟩
-- Statement: Turing (`no_self_decider`): the same with `Bool` and `not`.
example {A : Type} (e : A → (A → Bool)) : ¬ Function.Surjective e := fun he =>
  let ⟨b, hb⟩ := Function.exists_fixed_point_of_surjective e he (fun b => !b)
  ZeroParadox.Motion.not_selfOnlyAt_and_leavesAt _ b
    ⟨(ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ b).2 hb,
      (ZeroParadox.Motion.leavesAt_ofFun_iff _ b).2 (ZeroParadox.bool_not_no_fixedpoint b)⟩
-- Statement: Curry: some proposition steps to itself only in `ofFun (· → P)` iff `P`; both directions
-- (`curry_paradox` one way, `True` the other).
example (P : Prop) : (∃ y, (ZeroParadox.Motion.ofFun (fun q : Prop => q → P)).SelfOnlyAt y) ↔ P := by
  constructor
  · rintro ⟨y, hy⟩
    exact ZeroParadox.curry_paradox
      (iff_of_eq ((ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ y).1 hy)).symm
  · intro hP
    exact ⟨True, (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2
      (propext ⟨fun _ => trivial, fun _ _ => hP⟩)⟩
-- Statement: self-application (`AbstractSelfApp`): `y` steps to itself only in `ofFun selfApp` iff `y`
-- is ⊥ of the `ZPSemilattice`; both directions, from the class fields `fixed_bot` and `unique_fp`.
example {L : Type} [ZeroParadox.ZPSemilattice L] [ZeroParadox.AbstractSelfApp L] (y : L) :
    (ZeroParadox.Motion.ofFun (ZeroParadox.AbstractSelfApp.selfApp (L := L))).SelfOnlyAt y ↔
      y = ZeroParadox.ZPSemilattice.bot :=
  (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ y).trans
    ⟨ZeroParadox.AbstractSelfApp.unique_fp y, fun h => h ▸ ZeroParadox.AbstractSelfApp.fixed_bot⟩
-- Statement: the Knaster–Tarski fork: exactly one point steps to itself only in `ofFun f` iff
-- `f.lfp = f.gfp`; both directions (`fork_collapse_iff`).
example {α : Type} [CompleteLattice α] (f : α →o α) :
    (∃! y, (ZeroParadox.Motion.ofFun f).SelfOnlyAt y) ↔ f.lfp = f.gfp :=
  (existsUnique_congr fun y => ZeroParadox.Motion.selfOnlyAt_ofFun_iff f y).trans
    (ZeroParadox.fork_collapse_iff f).symm
#check @ZeroParadox.forkCollapses_iff_existsUnique_fixed -- Statement: the same fork as initial algebra (`lfp`) against terminal coalgebra (`gfp`): the canonical comparison is an isomorphism iff `f` has a unique fixed point (`ZeroParadox/Settheory/ForkSchema.lean`)
#check @ZeroParadox.forkCollapsesCF_iff_existsUnique_fixed -- Statement: the same equivalence over explicit universal properties (`IsInitialAlgebra`, `IsTerminalCoalgebra`), with no `Classical.choice`
#check @ZeroParadox.forkComparisonCF_op -- Statement: under the opposite category the ends swap (terminal coalgebra to initial `F.op`-algebra, initial algebra to terminal `F.op`-coalgebra) and the comparison is the same morphism read in `Cᵒᵖ`, so collapse is self-dual (`forkCollapsesCF_op_iff`, `ZeroParadox/Settheory/ForkDuality.lean`)
#check @ZeroParadox.idPF_fork_not_collapses -- Statement: for the one-child polynomial functor on `Type`, that comparison is never an isomorphism, at any chosen initial algebra and terminal coalgebra
#check @ZeroParadox.Motion.selfOnlyAt_ofFun_lfp  -- Statement: the existence half: on a complete lattice, for a monotone `f`, `f.lfp` steps to itself only in `ofFun f` (`OrderHom.map_lfp`)
#check @ZeroParadox.Motion.not_monotone_of_forall_leavesAt -- Statement: so if `ofFun f` steps elsewhere at every point of a complete lattice, `f` is not monotone; one way
-- Statement: `Bool` negation, which steps elsewhere at every point, is not monotone, through it.
example : ¬ Monotone (fun b : Bool => !b) :=
  ZeroParadox.Motion.not_monotone_of_forall_leavesAt _ fun y =>
    (ZeroParadox.Motion.leavesAt_ofFun_iff _ y).2 (by cases y <;> decide)
-- Statement: CONTROL: on ℕ, not a complete lattice, `Nat.succ` is monotone and steps elsewhere at every
-- point.
example : Monotone Nat.succ ∧ ∀ y, (ZeroParadox.Motion.ofFun Nat.succ).LeavesAt y :=
  ⟨fun _ _ h => Nat.succ_le_succ h,
    fun y => (ZeroParadox.Motion.leavesAt_ofFun_iff _ y).2 (Nat.succ_ne_self y)⟩
-- Statement: the converse fails: on ℕ∞ the map exchanging `0` and `1` and fixing the rest is not
-- monotone, and `2` steps to itself only.
example : let f : ℕ∞ → ℕ∞ := fun x => if x = 0 then 1 else if x = 1 then 0 else x
    ¬ Monotone f ∧ (ZeroParadox.Motion.ofFun f).SelfOnlyAt 2 := by
  intro f
  refine ⟨fun hm => absurd (hm (show (0 : ℕ∞) ≤ 1 from zero_le_one)) (by simp [f]),
    (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 (by simp [f])⟩
-- Statement: Curry's `q ↦ (q → P)` is antitone. Reading: with the Curry entry above (a point stepping
-- to itself only iff `P`), an antitone map decides nothing either.
example (P : Prop) : Antitone (fun q : Prop => q → P) := fun _ _ hab h ha => h (hab ha)
-- Statement: OVER a relation `r` with UP the identity: if `r` is well-founded, no point steps to itself
-- only (`wf_no_selfloop`); one way.
example {α : Type} {r : α → α → Prop} (h : WellFounded r) (y : α) :
    ¬ (ZeroParadox.Motion.ofTotal id (fun _ => rfl) r).SelfOnlyAt y :=
  fun hy => ZeroParadox.wf_no_selfloop h y hy.1
#check @ZeroParadox.Motion.rank_add_one_le_of_transGen -- Statement: if a rank into ℕ∞ drops by at least one along each step, it drops by at least one along every run of one or more steps
#check @ZeroParadox.Motion.rank_eq_top_of_cycle  -- Statement: so every point on a cycle of steps has rank ⊤ of ℕ∞
#check @ZeroParadox.Motion.eq_of_step_self_of_rank -- Statement: and if `p` is the only point of rank ⊤ of ℕ∞, every point that steps to itself is `p`; one way
#check @ZeroParadox.Motion.not_cycle_of_nat_rank -- Statement: if such a rank is ℕ-valued, no point lies on a cycle
-- Statement: member, the carrier ℕ∞ of `ZeroParadox/Settheory/Model.lean`: the reverse of `ofFun (· + 1)`
-- has the rank `id`, so a point on a cycle of it is ⊤ of ℕ∞.
example (y : ℕ∞)
    (hy : Relation.TransGen (ZeroParadox.Motion.ofFun (fun x : ℕ∞ => x + 1)).reverse.step y y) :
    y = ⊤ :=
  ZeroParadox.Motion.rank_eq_top_of_cycle id (fun a b h => by
    change a = b + 1 at h
    subst h; exact le_rfl) hy
-- Statement: CONTROL, `eq_of_step_self_of_rank`'s converse fails: on `Fin 3` with OVER `0 → 0`,
-- `1 → 2`, `2 → 1`, `0` is the only point that steps to itself, and no such rank has all its points of
-- rank ⊤ of ℕ∞ equal to one point.
example : let M := (ZeroParadox.Motion.ofTotal (id : Fin 3 → Fin 3) (fun _ => rfl)
      (fun a b => (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)))
    M.step 0 0 ∧ (∀ y, M.step y y → y = 0) ∧
      ¬ ∃ (v : Fin 3 → ℕ∞) (p : Fin 3), (∀ a b, M.step a b → v b + 1 ≤ v a) ∧ ∀ x, v x = ⊤ → x = p := by
  intro M
  refine ⟨Or.inl ⟨rfl, rfl⟩, fun y hy => by
    rcases hy with ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide), ?_⟩
  rintro ⟨v, p, hv, hu⟩
  have c1 : Relation.TransGen M.step 1 1 :=
    Relation.TransGen.tail (Relation.TransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have c2 : Relation.TransGen M.step 2 2 :=
    Relation.TransGen.tail (Relation.TransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have e1 := hu 1 (ZeroParadox.Motion.rank_eq_top_of_cycle v hv c1)
  have e2 := hu 2 (ZeroParadox.Motion.rank_eq_top_of_cycle v hv c2)
  exact absurd (e1.trans e2.symm) (by decide)
-- Reading: the three ℕ∞-valued rank theorems print `[propext, Classical.choice, Quot.sound]`; the
-- bare statement `(∀ x : ℕ∞, x + 1 ≤ x → x = ⊤) → True` prints no axioms (statement control, measured
-- 2026-11-13), so the choice is not carried by the statement and enters through their proofs, by
-- Mathlib's ℕ∞ order lemmas (`le_top` at ℕ∞ alone measures the same three); no choice-free proof was
-- attempted and no reduction to a taboo, so the class is open between accidental and essential.
-- `not_cycle_of_nat_rank` states no ℕ∞ and is proved directly over ℕ: `[propext, Quot.sound]`. It covers ℕ-valued ranks only; an ordinal-valued
-- form, for well-founded relations in general, is not built here. A rank dropping along every step is
-- a well-foundedness argument, the kind a liveness proof rests on (Alpern and Schneider, IPL 21 (1985),
-- p. 181).
-- Reading: CARRIER — the Quine-atom role is `SelfOnlyAt`; of the two charts below one occupies it and one
-- provably does not, and no equation across the two carriers is stated.
#check @ZeroParadox.zfset_selfOnlyAt_mem_iff     -- Statement: `ZFSet` with OVER `a → b` when `b ∈ a`: `x` steps to itself only iff `x = {x}`; both directions
#check @ZeroParadox.zfset_quine_role_unoccupied  -- Statement: and no `ZFSet` does (`no_quine_atom`)
#check @ZeroParadox.cofix_quine_role_occupied    -- Statement: `Cofix idPF_Coalgebra.Obj` with OVER `x → y` when `y` is a child of `x` under `Cofix.dest`: some point steps to itself only
#check @ZeroParadox.dest_cofixSelf               -- Statement: that point, `cofixSelf`, unfolds to the one-slot node whose only child is itself
#check @ZeroParadox.cofix_subsingleton           -- Statement: and `Cofix idPF_Coalgebra.Obj` has at most one point
-- Statement: CONTROL: OVER always true on `Unit` has a point stepping to itself only, and OVER empty
-- has none. Reading: occupancy alone discriminates nothing until OVER is the chart's own relation.
example : (ZeroParadox.Motion.ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => True)).SelfOnlyAt () ∧
    ¬ ∃ y, (ZeroParadox.Motion.ofTotal (id : Unit → Unit) (fun _ => rfl) (fun _ _ => False)).SelfOnlyAt y :=
  ⟨⟨trivial, fun _ _ => rfl⟩, fun ⟨_, h⟩ => h.1⟩
-- Statement: `QuineHost`'s two fields give a self-step at ⊥ of the host and do not give `SelfOnlyAt`:
-- on `Bool` with `mem x y := y = false` (the control in `ZeroParadox/Settheory/QuineHost.lean`), OVER
-- `a → b` when `b` is a member of `a` steps `false` to itself and to `true`.
example : let M := ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a _ => a = false)
    M.step false false ∧ M.LeavesAt false ∧ ¬ M.SelfOnlyAt false :=
  ⟨rfl, ⟨true, rfl, by decide⟩, fun ⟨_, h⟩ => absurd (h true rfl) (by decide)⟩
-- Statement: ℤ_[2]: add one steps elsewhere at every point (`succ_ne_self`); doubling steps to itself
-- only exactly at 0; both directions.
example (x : ℤ_[2]) : (ZeroParadox.Motion.ofFun (· + (1 : ℤ_[2]))).LeavesAt x ∧
    ((ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).SelfOnlyAt x ↔ x = 0) :=
  ⟨(ZeroParadox.Motion.leavesAt_ofFun_iff _ x).2 (succ_ne_self x)
,
    (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ x).trans
      ⟨fun h => by linear_combination h, fun h => by rw [h, mul_zero]⟩⟩
-- Reading: CARRIER — two pairings through `snapEmbed` (`ZeroParadox/Ordinal/Incompleteness.lean`
-- § I-b), each a map, no equation across `MachinePhase` and ℤ_[2].
#check @ZeroParadox.machineJoinMotion_selfOnlyAt_iff -- Statement: `MachinePhase` with OVER `a → join a z`: only `c₁` steps to itself only
#check @ZeroParadox.z2MulMotion_selfOnlyAt_iff       -- Statement: ℤ_[2] with OVER `x → x * w`: only `0` steps to itself only
#check @ZeroParadox.snapEmbedHom                     -- Statement: `snapEmbed` is a strict map between those two motions (`snapEmbed_c1` sends `c₁` to `0`); it has no back clause at `c₀` (an `example` in Incompleteness.lean § I-b)
#check @ZeroParadox.snapEmbed_selfOnlyAt_c1          -- Statement: the role carries over at `c₁`: its image steps to itself only in the multiplication motion
#check @ZeroParadox.z2_double_selfOnlyAt_iff         -- Statement: ℤ_[2] under doubling: `y` steps to itself only iff `y = 0`; both directions
#check @ZeroParadox.snapEmbed_doubling_noStepAt      -- Statement: a motion on `MachinePhase` whose steps `snapEmbed` sends to doubling steps has no step at `c₀`
-- Statement: partial digit streams (`ZeroParadox/Category/LawvereTwoAdic.lean`): `partialAddOne` steps
-- to itself only exactly at `[]`; `partialDouble` steps elsewhere at every stream.
example (w : List Bool) : ((ZeroParadox.Motion.ofFun ZeroParadox.partialAddOne).SelfOnlyAt w ↔ w = []) ∧
    (ZeroParadox.Motion.ofFun ZeroParadox.partialDouble).LeavesAt w :=
  ⟨(ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ w).trans (ZeroParadox.partialAddOne_fixed_iff w),
    (ZeroParadox.Motion.leavesAt_ofFun_iff _ w).2 (ZeroParadox.partialDouble_ne_self w)⟩
-- Statement: `QuineAtomHost`'s (Y') does give it: with OVER `a → b` when `b` is a member of `a`, ⊥ steps
-- to itself only.
example {L : Type} [ZeroParadox.QuineAtomHost L] :
    (ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
      (fun a b => ZeroParadox.QuineAtomHost.mem b a)).SelfOnlyAt ZeroParadox.QuineAtomHost.bot :=
  ⟨(ZeroParadox.QuineAtomHost.bot_mem_iff _).2 rfl,
    fun b hb => (ZeroParadox.QuineAtomHost.bot_mem_iff b).1 hb⟩
#check @ZeroParadox.Lam.Omega_selfOnly_head      -- Statement: untyped lambda terms, OVER head beta: `Ω = (λx. x x)(λx. x x)` steps to itself only (`Omega_selfOnly_beta`: also under full beta; `ZeroParadox/Computability/OmegaRole.lean`)
#check @ZeroParadox.Lam.xOmega_selfOnly_beta     -- Statement: CONTROL: the head normal form `λx. x Ω` steps to itself only under full beta and has no head step (`xOmega_no_head`)
#check @ZeroParadox.Lam.no_hnf_of_selfOnly_head  -- Statement: under head beta, stepping to itself only excludes reaching a head normal form; one way: `W3` reaches none (`W3_no_hnf`) and does not step to itself only (`W3_not_selfOnly_head`)
-- Reading: CARRIER — the seam role is exactly one point stepping to itself only (on a complete lattice,
-- `lfp = gfp`, the `fork_collapse_iff` entry above); each chart below occupies it or not by its own
-- theorem, and no equation across the charts is stated.
#check @ZeroParadox.selfApp_seam_role_unique              -- Statement: `ofFun selfApp` on a `ZPSemilattice` with `AbstractSelfApp`: exactly one point steps to itself only; the type names no point, and `selfApp_fp_set_eq_singleton_bot` (with `Motion.selfOnlyAt_ofFun_iff`) identifies it as the least element `bot` of the `ZPSemilattice`
#check @ZeroParadox.seam_role_unique_iff_wellFounded      -- Statement: `ofFun (nextTime α)` on `Set X`: exactly one set steps to itself only iff `α` is well-founded (`IsWellFoundedCoalg`); both directions. Reading (cited, not claimed): Adámek, Milius and Moss's definition of a well-founded coalgebra (arXiv:1910.09401v2, Def 4.3, p. 15: `id_A` is the only fixed point of the next time operator; they credit the characterisation to Taylor), restated in the die vocabulary for polynomial functors on types (`isWellFoundedCoalgCat_iff` relates it to their categorical form); not a new result
#check @ZeroParadox.constPF_seam_role_unique              -- Statement: so on `Cofix (constPF A).Obj` (no recursive position) exactly one does
#check @ZeroParadox.idPF_seam_role_not_unique             -- Statement: and on `Cofix idPF_Coalgebra.Obj` (one recursive position) not exactly one does
#check @ZeroParadox.not_seam_role_unique_of_step_self     -- Statement: a point that is its own child rules uniqueness out; one way (converse-fails control in `ZeroParadox/Category/RootCutDegeneracy.lean`)
#check @ZeroParadox.moduleCat_seam_role_unique_iff_isZero -- Statement: elements of a module, OVER an endomorphism: every endomorphism has exactly one point stepping to itself only iff the module is a zero object; both directions
#check @ZeroParadox.hilbert_zero_seam_role_unique         -- Statement: so at the Hilbert zero object `fD_functor.obj 0` every endomorphism does. Reading: that carrier has one point, so the occupancy restates `IsZero`
#check @ZeroParadox.Motion.ofPartialFun          -- Statement: a partial self-map `g : β → Option β`: UP the identity, OVER `g x = some y`
#check @ZeroParadox.Motion.noStepAt_ofPartialFun_iff -- Statement: no step at `y` iff `g y = none`; both directions
#check @ZeroParadox.Motion.selfOnlyAt_ofPartialFun_iff -- Statement: a step to itself only iff `g y = some y`; both directions
#check @ZeroParadox.Motion.leavesAt_ofPartialFun_iff -- Statement: a step elsewhere iff `g y = some b`, `b ≠ y`; both directions
-- Statement: the nowhere-defined partial map on `Bool` has no step at any point: the third value of
-- the trichotomy, which a total map never takes (next `example`).
example (y : Bool) : (ZeroParadox.Motion.ofPartialFun (fun _ : Bool => (none : Option Bool))).NoStepAt y :=
  (ZeroParadox.Motion.noStepAt_ofPartialFun_iff _ y).2 rfl
-- Statement: for every self-map `g`, `ofFun g` has a step at every point.
example {β : Type*} (g : β → β) (y : β) : ¬ (ZeroParadox.Motion.ofFun g).NoStepAt y :=
  fun h => h (g y) rfl
-- Statement: adjoin one point: if every admissible map on `Option β` is a lift `x ↦ x.bind g`, no
-- admissible map is fixed-point-free, since each fixes `none`; so the Cantor route
-- (`no_witnessRel_of_admissible_fpf`) has no admissible input there; one way.
example {β : Type} (M : (Option β → Option β) → Prop)
    (hM : ∀ f, M f → ∃ g : β → Option β, f = fun x => x.bind g) :
    ¬ ∃ f, M f ∧ ∀ x, f x ≠ x := by
  rintro ⟨f, hf, hfpf⟩
  obtain ⟨g, rfl⟩ := hM f hf
  exact hfpf none rfl
-- Statement: CONTROL: `Bool` negation fixes no `Bool`, and its lift fixes `none`.
example : (∀ b : Bool, (!b) ≠ b) ∧ (none : Option Bool).bind (fun b => some (!b)) = none :=
  ⟨by decide, rfl⟩
-- Statement: biproduct diagonal on isomorphism classes of `ModuleCat ℂ` (the quotient by `≅`): a
-- finite-dimensional `X` whose class steps to itself only under `Y ↦ Y ⊞ Y` is zero
-- (`biprod_diagonal_only_zero`); one way. `freeNat`, not finite (`freeNat_not_finite`), has a class
-- that does and is not zero.
open CategoryTheory CategoryTheory.Limits in
example (X : ModuleCat.{0} ℂ) [Module.Finite ℂ X] :
    let D : Quotient (isIsomorphicSetoid (ModuleCat.{0} ℂ)) → Quotient (isIsomorphicSetoid _) :=
      Quotient.map (fun Y : ModuleCat.{0} ℂ => Y ⊞ Y) (fun _ _ ⟨i⟩ => ⟨biprod.mapIso i i⟩)
    ((ZeroParadox.Motion.ofFun D).SelfOnlyAt ⟦X⟧ → IsZero X) ∧
      (ZeroParadox.Motion.ofFun D).SelfOnlyAt ⟦ZeroParadox.freeNat⟧ ∧ ¬ IsZero ZeroParadox.freeNat ∧
      ¬ Module.Finite ℂ ZeroParadox.freeNat := by
  intro D
  refine ⟨fun h => ?_, (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2
    (Quotient.sound ⟨ZeroParadox.freeNat_biprod_self.symm⟩), ZeroParadox.freeNat_not_isZero,
    ZeroParadox.freeNat_not_finite⟩
  obtain ⟨i⟩ := (Quotient.exact ((ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).1 h) :
    IsIsomorphic (X ⊞ X) X)
  exact ZeroParadox.biprod_diagonal_only_zero X ⟨i.symm⟩
#check @ZeroParadox.ProvabilityLogic.loebMapQuot -- Statement: Löb's `p ↦ (□p → A)` on the Lindenbaum quotient (provable equivalence)
#check @ZeroParadox.ProvabilityLogic.selfOnlyAt_loebMapQuot_iff -- Statement: a class steps to itself only iff it is a Löb diagonal for `A`; both directions
#check @ZeroParadox.ProvabilityLogic.loeb_of_selfOnlyAt -- Statement: if such a class exists and `⊢ □A → A`, then `⊢ A`; one way
-- Statement: Gödel's second theorem in the same form (`godel_two`): if a class steps to itself only
-- under `p ↦ (□p → falsum)` and `⊬ falsum`, then `⊬ □falsum → falsum`. The diagonal is a hypothesis.
example {S : Type} [ZeroParadox.ProvabilityLogic S] {falsum : S} (psi : S)
    (hy : (ZeroParadox.Motion.ofFun (ZeroParadox.ProvabilityLogic.loebMapQuot falsum)).SelfOnlyAt
      (⟦psi⟧ : ZeroParadox.ProvabilityLogic.Lindenbaum S))
    (hcon : ¬ ZeroParadox.ProvabilityLogic.Thm falsum) :
    ¬ ZeroParadox.ProvabilityLogic.Thm
      (ZeroParadox.ProvabilityLogic.imp (ZeroParadox.ProvabilityLogic.box falsum) falsum) :=
  fun h => hcon (ZeroParadox.ProvabilityLogic.loeb_of_selfOnlyAt psi hy h)
#check @ZeroParadox.hasWitnessRel_evalClass      -- Statement: codes up to equal `eval` carry a witness relative to the maps induced by computable `eval`-respecting maps
#check @ZeroParadox.no_witnessRel_evalClass_top  -- Statement: CONTROL: relative to the class of all maps on that quotient, none
-- Statement: so every such induced map has a class that steps to itself only in `ofFun`.
example (G : ZeroParadox.EvalClass → ZeroParadox.EvalClass) (hG : ZeroParadox.ComputableOnEval G) :
    ∃ y, (ZeroParadox.Motion.ofFun G).SelfOnlyAt y :=
  ZeroParadox.selfOnlyAt_of_witnessRel ZeroParadox.hasWitnessRel_evalClass hG
#check @ZeroParadox.rice_of_evalClassWitness     -- Statement: Rice's theorem (`rice_face` cites Mathlib), proved through that witness
#check @ZeroParadox.occurrence_undecidable       -- Statement: occurrence at `n` is not a `ComputablePred`
-- Statement: occurrence at `n` is not a `ComputablePred`, the type of `occurrence_undecidable`, here
-- through the witness (`rice_of_evalClassWitness`); the proof discharges that occurrence respects `eval`.
example (n : ℕ) : ¬ ComputablePred (fun c : Nat.Partrec.Code => ZeroParadox.Occurs c n) := by
  obtain ⟨cn, hcn⟩ := Nat.Partrec.Code.exists_code.1 Nat.Partrec.none
  refine ZeroParadox.rice_of_evalClassWitness {c | ZeroParadox.Occurs c n}
    (fun x y e => by simp only [Set.mem_setOf_eq, ZeroParadox.occurs_iff_halts, e])
    (a := Nat.Partrec.Code.zero) (b := cn) ?_ ?_
  · show ZeroParadox.Occurs _ n
    rw [ZeroParadox.occurs_iff_halts]; exact (trivial : (Part.some 0).Dom)
  · show ¬ ZeroParadox.Occurs cn n
    rw [ZeroParadox.occurs_iff_halts, hcn]; exact Part.not_none_dom
#check @ZeroParadox.evalStepMotion_not_selfOnlyAt -- Statement: with OVER `eval b = F a` on codes, no code steps to itself only (padding)
#check @ZeroParadox.universalStepMotion_leavesAt_of_step -- Statement: CONTROL: on universal codes, a self-step still leaves
#check @ZeroParadox.selfPrintsStepMotion_selfOnlyAt_of_step -- Statement: on self-printing codes, a self-step is a step to itself only; one way
#check @ZeroParadox.exists_selfPrintsStepMotion_selfOnlyAt -- Statement: and a self-printing universal code does so
#check @ZeroParadox.selfref_universal_infinite   -- Statement: infinitely many codes are self-printing and universal
#check @ZeroParadox.shiftMotion                  -- Statement: on inputs, OVER `n ↦ ⌜c⌝ + n` (`quine_period_is_goedel`), UP `n ↦ n % ⌜c⌝` (a choice of encoding)
#check @ZeroParadox.isComputationalQuine_iff_eval_mod -- Statement: `c` is a computational quine iff `eval c` is constant on the fibres of that UP; both directions
#check @ZeroParadox.shiftMotion_corner_iff       -- Statement: the corner fires iff `⌜c⌝ ≠ 0`; both directions
-- Statement: ZP-M's two sides, two conjuncts with no `Code`/`Ordinal` equation: some computational
-- quine's `shiftMotion` loops and does not climb; `ordinalSuccMotion` climbs and does not loop.
example :
    (∃ c : Nat.Partrec.Code, ZeroParadox.IsComputationalQuine c ∧ (ZeroParadox.shiftMotion c).Loop ∧
      ¬ (ZeroParadox.shiftMotion c).Climb) ∧
    (ZeroParadox.ordinalSuccMotion.{0}.Climb ∧ ¬ ZeroParadox.ordinalSuccMotion.{0}.Loop) := by
  refine ⟨?_, ZeroParadox.ordinalSuccMotion_climb, ZeroParadox.ordinalSuccMotion_not_loop⟩
  obtain ⟨c, hc, hk⟩ := ZeroParadox.infinite_quine_family 0
  exact ⟨c, hc, ZeroParadox.shiftMotion_loop c (by omega),
    ZeroParadox.Motion.not_climb_of_upStepInvariant (ZeroParadox.shiftMotion_upStepInvariant c)⟩
-- Statement: CONTROL: `Code.zero` is a computational quine with Gödel number 0, and its `shiftMotion`
-- has no corner.
example : Encodable.encode Nat.Partrec.Code.zero = 0 ∧
    ZeroParadox.IsComputationalQuine Nat.Partrec.Code.zero ∧
    ¬ (ZeroParadox.shiftMotion Nat.Partrec.Code.zero).Corner := by
  have hz : Encodable.encode Nat.Partrec.Code.zero = 0 := by decide
  refine ⟨hz, ?_, fun h => (ZeroParadox.shiftMotion_corner_iff _).1 h hz⟩
  show Nat.Partrec.Code.eval Nat.Partrec.Code.zero = ZeroParadox.selfApply Nat.Partrec.Code.zero
  funext n; simp [ZeroParadox.selfApply, hz]
#check @ZeroParadox.ordinalSuccMotion_up_succ_epsilon0 -- Statement: there UP sends `succ ε₀` to ε₁
#check @ZeroParadox.selfOnlyAt_ofFun_app_iff     -- Statement: for `S : SelfContained C`, `x` steps to itself only in `ofFun S.app` iff `x = S.bot`; both directions
#check @ZeroParadox.wem_of_decidable_selfOnlyAt_glue -- Statement: deciding that at the glued point, uniformly in `p`, gives weak excluded middle; one way

/-! ### § XVI. The over-then-up / up-then-over pair; leg polarity against a carrier order, the causes
of the trap sets, arrival and fan-in, the clock machine -/
#check @ZeroParadox.Motion.Elbow                 -- Statement: up-then-over: `up x = y ≠ x`, and `y` steps, possibly to itself
-- Reading: `Corner` (over-then-up) and `Elbow` (up-then-over) are a pair; neither is the preferred member.
#check @ZeroParadox.Motion.corner_elbow_of_over_up_over -- Statement: a run OVER, UP, OVER from a landing gives a corner and an elbow
#check @ZeroParadox.Motion.corner_elbow_of_up_over_up -- Statement: a run UP, OVER, UP gives a corner and an elbow
#check @ZeroParadox.Motion.elbow_reverse_iff     -- Statement: reversed, an elbow is UP and OVER arriving at one point
#check @ZeroParadox.Motion.corner_reverse_iff    -- Statement: reversed, a corner is OVER and UP leaving one point
-- Statement: CONTROL: a corner without an elbow, on `Fin 3`: UP `1 ↦ 2`, OVER only `0 → 1`.
example : let M := (ZeroParadox.Motion.ofTotal (fun x : Fin 3 => if x = 1 then 2 else x) (by decide)
      (fun a b => a = 0 ∧ b = 1))
    M.Corner ∧ ¬ M.Elbow := by
  refine ⟨⟨0, 1, 2, Part.mem_some_iff.2 (by decide), ⟨rfl, rfl⟩, Part.mem_some_iff.2 (by decide),
    by decide⟩, ?_⟩
  rintro ⟨x, y, b, hy, hyx, hs, -⟩
  have hy' : y = (if x = 1 then 2 else x) := Part.mem_some_iff.1 hy
  subst hs
  clear hy
  revert hy' hyx; revert x; decide
-- Statement: CONTROL: an elbow without a corner, on `Fin 2`: UP constant `0`, OVER only `0 → 0`;
-- the elbow's step does not leave `0` (`¬ LeavesAt 0`), where a corner's step always leaves its
-- landing (the `example` after this one).
example : let M := (ZeroParadox.Motion.ofTotal (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => rfl)
      (fun a b => a = 0 ∧ b = 0))
    M.Elbow ∧ ¬ M.Corner ∧ ¬ M.LeavesAt 0 := by
  refine ⟨⟨1, 0, 0, Part.mem_some_iff.2 rfl, by decide, ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨y, b, z, -, ⟨-, rfl⟩, hz, hzb⟩
    exact hzb (Part.mem_some_iff.1 hz)
  · rintro ⟨b, ⟨-, hb⟩, hne⟩
    exact hne hb
-- Statement: from a landing `y`, `step y b`, `z ∈ up b` and `z ≠ b` give `b ≠ y`, in every motion.
example {α : Type*} (M : ZeroParadox.Motion α) :
    ∀ y b z, M.IsLanding y → M.step y b → z ∈ M.up b → z ≠ b → b ≠ y := by
  intro y b z hy _ hz hzb hb
  subst hb
  exact hzb (Part.mem_unique hz hy)
#check @ZeroParadox.ordinalSuccMotion_elbow      -- Statement: `ordinalSuccMotion` has an elbow; with `ordinalSuccMotion_corner`, both members
#check @ZeroParadox.shiftMotion_elbow_iff        -- Statement: `shiftMotion c` has an elbow iff `⌜c⌝ ≠ 0`, as with the corner (`shiftMotion_corner_iff`)
#check @ZeroParadox.Motion.UpRaises              -- Statement: every value of `up x` is `≥ x`
#check @ZeroParadox.Motion.UpLowers              -- Statement: every value of `up x` is `≤ x`
#check @ZeroParadox.ordinalTowerMotion_not_upLowers -- Statement: non-member: `ordinalTowerMotion`'s UP sends 0, ⊥ of `Ordinal`, to ε₀, and `ε₀ ≤ 0` fails (`epsilon0_ne_zero`)
#check @ZeroParadox.Motion.StepRaises            -- Statement: every step `x → y` has `x ≤ y`
#check @ZeroParadox.Motion.StepLowers            -- Statement: every step `x → y` has `y ≤ x`
#check @ZeroParadox.Motion.Agree                 -- Statement: UP raises and OVER raises
#check @ZeroParadox.Motion.Oppose                -- Statement: UP lowers and OVER raises
-- Statement: CONTROL: `Agree` and `Oppose` overlap, and `Oppose` does not force a loop: on ℕ, the
-- identity UP both raises and lowers, OVER `n ↦ n + 1` raises, and the motion does not loop.
example : let M := ZeroParadox.Motion.ofTotal (id : ℕ → ℕ) (fun _ => rfl) (fun a b => b = a + 1)
    M.Agree ∧ M.Oppose ∧ ¬ M.Loop := by
  have hu : ∀ x y : ℕ, y ∈ Part.some (id x) → y = x := fun _ _ h => Part.mem_some_iff.1 h
  have hs : ∀ x y : ℕ, y = x + 1 → x ≤ y := fun _ _ h => h ▸ Nat.le_succ _
  exact ⟨⟨fun x y h => (hu x y h).ge, hs⟩, ⟨fun x y h => (hu x y h).le, hs⟩,
    fun ⟨_, _, _, _, hby, hyb⟩ => hby (Part.mem_some_iff.1 hyb).symm⟩
-- Statement: CONTROL: they do not cover every motion: on `Fin 4`, UP `1 ↦ 0` lowers and `2 ↦ 3`
-- raises, so UP neither raises nor lowers, and the motion neither agrees nor opposes.
example : let M := (ZeroParadox.Motion.ofTotal
      (fun x : Fin 4 => if x = 1 then 0 else if x = 2 then 3 else x) (by decide)
      (fun a b => (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)))
    ¬ M.Agree ∧ ¬ M.Oppose :=
  ⟨fun h => absurd (h.1 1 0 (Part.mem_some_iff.2 (by decide))) (by decide),
    fun h => absurd (h.1 2 3 (Part.mem_some_iff.2 (by decide))) (by decide)⟩
#check @ZeroParadox.MemGraph.pruneMotion_upLowers -- Statement: under `Sub`, pruning's UP lowers, at every node count
#check @ZeroParadox.MemGraph.pruneMotion_not_stepRaises -- Statement: on two nodes its OVER, edge inclusion, does not raise
#check @ZeroParadox.MemGraph.pruneMotion_two_neither -- Statement: on two nodes the legs neither agree nor oppose
#check @ZeroParadox.MemGraph.pruneMotion_one_oppose -- Statement: on one node the legs oppose (UP lowers; OVER raises, `pruneMotion_one_stepRaises`)
#check @ZeroParadox.MemGraph.pruneMotion_one_loop -- Statement: and on one node the motion loops
#check @ZeroParadox.Motion.upRaises_dual         -- Statement: in the order dual, UP raises iff it lowers here
#check @ZeroParadox.Motion.stepRaises_dual       -- Statement: and OVER raises iff it lowers here
#check @ZeroParadox.Motion.agree_dual            -- Statement: the order dual flips both legs: agree there is both lowering here
#check @ZeroParadox.Motion.oppose_dual           -- Statement: oppose there is UP raising and OVER lowering here
#check @ZeroParadox.Motion.upRaises_reverse      -- Statement: INVARIANT: reversal leaves whether UP raises unchanged
#check @ZeroParadox.Motion.upLowers_reverse      -- Statement: INVARIANT: and whether UP lowers
#check @ZeroParadox.Motion.stepRaises_reverse    -- Statement: reversal flips OVER's polarity only
#check @ZeroParadox.Motion.agree_dual_reverse_iff -- Statement: reversed, in the order dual, the motion agrees iff it opposes here
#check @ZeroParadox.Motion.not_loop_of_agree     -- Statement: in a partial order, agreeing legs give no loop, by antisymmetry; one way
-- Statement: in a partial order, both legs lowering gives no loop (`not_loop_of_agree` in the
-- order dual).
example {α : Type*} [PartialOrder α] (M : ZeroParadox.Motion α) (hu : M.UpLowers)
    (hs : M.StepLowers) : ¬ M.Loop :=
  ZeroParadox.Motion.not_loop_of_agree (α := αᵒᵈ) (M := M) ⟨hu, hs⟩
#check @ZeroParadox.ordinalSuccMotion_agree      -- Statement: `ordinalSuccMotion`'s legs agree in `Ordinal`'s order
#check @ZeroParadox.shiftMotion_oppose           -- Statement: `shiftMotion c`'s legs oppose in ℕ's order
-- Statement: polarity beside ZP-M's two sides: `ordinalSuccMotion` agrees and does not loop; for
-- `⌜c⌝ ≠ 0`, `shiftMotion c` opposes and loops.
example (c : Nat.Partrec.Code) (hk : Encodable.encode c ≠ 0) :
    (ZeroParadox.ordinalSuccMotion.{0}.Agree ∧ ¬ ZeroParadox.ordinalSuccMotion.{0}.Loop) ∧
      ((ZeroParadox.shiftMotion c).Oppose ∧ (ZeroParadox.shiftMotion c).Loop) :=
  ⟨⟨ZeroParadox.ordinalSuccMotion_agree,
      ZeroParadox.Motion.not_loop_of_agree ZeroParadox.ordinalSuccMotion_agree⟩,
    ZeroParadox.shiftMotion_oppose c, ZeroParadox.shiftMotion_loop c hk⟩
#check @ZeroParadox.Motion.upOverLoop_iff_loop   -- Statement: an up-then-over loop (`UpOverLoop`) exists iff `Loop` does; both directions. Reading: one cycle entered at either leg, as Mathlib's `Function.IsPeriodicPt.map` rotates a cycle of `g ∘ f` to one of `f ∘ g`
#check @ZeroParadox.z2TowerMotion_loop           -- Statement: `z2TowerMotion` on ℤ_[2] (UP constant 0, OVER the tower's `cnfToZp2` images) loops. The loop comes from the definition's constant-0 UP, a modelling choice stated in `z2TowerMotion`'s docstring, and one OVER edge out of 0; the proof does not use the tower's convergence. Related corpus fact: the 2-adic arc reapproaches the same 0 (`snap_arc_z2_loop`)
#check @ZeroParadox.z2_no_agreeing_order         -- Statement: so no partial order on ℤ_[2] makes both its legs raise
#check @ZeroParadox.z2_valuation_oppose          -- Statement: under Mathlib's ℕ-valued `PadicInt.valuation` (the totalization `valuation 0 = 0`, § VI, which carries both 0 being least and the law's `n = 0` step, since stage 0's image is ℤ_[2]'s 0), 0 is least and the image of stage `n + 1` has the valuation of stage `n` plus one. No motion or preorder is in its type: that preordered that way the legs oppose, and preordered by the norm reversed (the additive valuation's order, 0 reads ⊤) they neither agree nor oppose, are the two `example`s after `z2_norm_drift` in `ZeroParadox/Order/MotionFlips.lean` § II
#check @ZeroParadox.z2_norm_drift                -- Statement: DRIFT, under the norm, 0 is least, OVER rises at the seed and falls from stage 1
#check @ZeroParadox.Motion.loop_not_reverse_invariant -- Statement: some looping motion on `Bool` (`boolOneWayMotion`) has a reverse that does not loop
#check @ZeroParadox.z2TowerMotion_reverse_not_loop -- Statement: `z2TowerMotion.reverse` does not loop
-- Reading: Tim, 2026-11-14: "that move can be both rotated and flipped I think". INVARIANT: rotation (which
-- leg first, `upOverLoop_iff_loop`) and the order dual keep `Loop`, which takes no order.
-- Statement: INVERSION, time reversal (`Motion.reverse`) can remove a loop (`Motion.loop_not_reverse_invariant`,
-- `z2TowerMotion_reverse_not_loop`).
-- Statement: in a partial order, `Agree` excludes a loop (`not_loop_of_agree`); `Oppose` permits one
-- (`shiftMotion c` for `⌜c⌝ ≠ 0`, the polarity `example` above) without forcing it (the ℕ control above).
-- Reading: one-way "cannot be" as membership in two trap sets, `{y | ∀ a, step a y → a = y}`
-- (the points stepped into only from themselves or from nothing) and `{y | ∀ b, step y b → b = y}`
-- (the points stepping only to themselves or nowhere). Each trap theorem below uses one datum, named in
-- its premises, and the data are kept apart: the next three use the carrier order
-- (antisymmetry, ⊥ least), and of them the second and third state membership; the first states that
-- no step goes strictly down, and at ⊥ it gives membership in the first set, as
-- `eq_bot_of_step_to_bot` states; the fourth uses at most one
-- successor and no order. After the controls: emptiness of a carrier, a thin category's order,
-- absorption, at most one predecessor, and reachability under a function step.
#check @ZeroParadox.Motion.eq_of_step_le_of_stepRaises -- Statement: in a partial order, if OVER raises, no step goes strictly down
#check @ZeroParadox.Motion.eq_bot_of_step_to_bot -- Statement: with ⊥ of `α`, if OVER raises, every step into ⊥ starts at ⊥: ⊥ is in the first set
#check @ZeroParadox.Motion.eq_bot_of_step_from_bot -- Statement: if OVER lowers, every step out of ⊥ ends at ⊥: ⊥ is in the second set
#check @ZeroParadox.Motion.selfOnlyAt_of_step_self -- Statement: if `y` has at most one successor and steps to itself, it steps to itself only: `y` is in the second set
-- Statement: read in the order dual, the lowering fact at ⊥ (`eq_bot_of_step_from_bot` in `αᵒᵈ`)
-- becomes a raising fact at ⊤: if OVER raises, every step out of ⊤ of `α` ends at ⊤.
example {α : Type*} [PartialOrder α] [OrderTop α] (M : ZeroParadox.Motion α) (h : M.StepRaises)
    (b : α) (hs : M.step ⊤ b) : b = ⊤ :=
  ZeroParadox.Motion.eq_bot_of_step_from_bot (α := αᵒᵈ) (M := M) h b hs
-- Statement: reversing the step (`Motion.reverse`) swaps the two sets ...
example {α : Type*} (M : ZeroParadox.Motion α) :
    {y | ∀ a, M.reverse.step a y → a = y} = {y | ∀ b, M.step y b → b = y} := rfl
example {α : Type*} (M : ZeroParadox.Motion α) :
    {y | ∀ b, M.reverse.step y b → b = y} = {y | ∀ a, M.step a y → a = y} := rfl
-- Statement: ... so the fact that, if OVER lowers, every step out of ⊥ ends at ⊥, is
-- `eq_bot_of_step_to_bot` applied to the reversed motion (`stepRaises_reverse`).
example {α : Type*} [PartialOrder α] [OrderBot α] (M : ZeroParadox.Motion α) (h : M.StepLowers)
    (b : α) (hs : M.step ⊥ b) : b = ⊥ :=
  ZeroParadox.Motion.eq_bot_of_step_to_bot (M := M.reverse)
    (ZeroParadox.Motion.stepRaises_reverse.2 h) b hs
-- Statement: raising trap at ⊥ (the first set), a member with nothing to test: the ordinal tower
-- motion's OVER raises (`Ordinal.right_le_opow`) and nothing steps into ⊥ of `Ordinal` (`ω ^ a ≠ 0`),
-- so `eq_bot_of_step_to_bot` holds there with no step into ⊥ to check.
example : ZeroParadox.ordinalTowerMotion.{0}.StepRaises ∧
    ∀ a, ¬ ZeroParadox.ordinalTowerMotion.{0}.step a ⊥ := by
  refine ⟨?_, fun a h => ?_⟩
  · rintro a b rfl
    exact Ordinal.right_le_opow a Ordinal.one_lt_omega0
  · exact (Ordinal.opow_ne_zero a Ordinal.omega0_ne_zero) h.symm
-- Statement: raising trap at ⊥, a member with a step into ⊥ to test: `ofFun id` on ℕ raises, steps
-- 0, ⊥ of ℕ, to 0, and every step into 0 starts at 0.
example : (ZeroParadox.Motion.ofFun (id : ℕ → ℕ)).StepRaises ∧
    (ZeroParadox.Motion.ofFun (id : ℕ → ℕ)).step 0 0 ∧
    ∀ a, (ZeroParadox.Motion.ofFun (id : ℕ → ℕ)).step a 0 → a = 0 :=
  have h : (ZeroParadox.Motion.ofFun (id : ℕ → ℕ)).StepRaises := by rintro a b rfl; exact le_rfl
  ⟨h, rfl, ZeroParadox.Motion.eq_bot_of_step_to_bot h⟩
-- Statement: lowering trap at ⊥ (the second set), a member with steps out of ⊥ to test: `Nat.pred`
-- lowers, so every step out of 0, ⊥ of ℕ, lands on 0 (the order route). Separately, `SelfOnlyAt 0`
-- in `ofFun Nat.pred` comes from the function route, `selfOnlyAt_ofFun_iff` with `Nat.pred 0 = 0`.
example : ∀ b, (ZeroParadox.Motion.ofFun Nat.pred).step 0 b → b = 0 :=
  ZeroParadox.Motion.eq_bot_of_step_from_bot (by rintro a b rfl; exact Nat.pred_le a)
example : (ZeroParadox.Motion.ofFun Nat.pred).SelfOnlyAt 0 :=
  (ZeroParadox.Motion.selfOnlyAt_ofFun_iff Nat.pred 0).2 rfl
-- Reading (cited): a point that steps to itself only is what Markov-chain texts call an absorbing
-- state (Levin–Peres, Markov Chains and Mixing Times, 2nd ed., § 1.7, p. 15: "the chain never leaves
-- x once it first visits x; such states are called absorbing"); the corpus uses the term at
-- `blockKernel_pure0_stationary` (`ZeroParadox/Computability/MarkovNuUniversal.lean`). A transition
-- matrix gives every state a step, so the second set's points with no step have no counterpart there.
#check @ZeroParadox.not_subordinate_of_noStepAt -- Statement: CONTROL: at a point with no step, no Markov kernel gives full mass to the steps out of it (`ZeroParadox/Information/Dial.lean` § XI)
#check @ZeroParadox.ofFun_kernel_dirac          -- Statement: CONTROL: a kernel subordinate to `Motion.ofFun g` gives `{g a}ᶜ` mass 0 at every `a`
#check @ZeroParadox.ae_isRun                    -- Statement: the positive half of the two CONTROLs above: if a Markov kernel `K` is subordinate to `M` and the step relation is a measurable set of pairs, almost every run from `x₀` is a run of `M`
#check @ZeroParadox.ae_leaves_iff               -- Statement: with measurable single points (`MeasurableSingletonClass`), under the chain law of a supplied Markov kernel `K` from `x₀`, almost every run leaves `x₀` iff `K x₀ {x₀}ᶜ > 0`; both directions
-- Statement: ZP-A's join step `a → a ⊔ z` raises in the induced order, so
-- `eq_of_step_le_of_stepRaises` re-derives `t_snap_irreversible`.
example {L : Type*} [ZeroParadox.ZPSemilattice L] {x y : L} (hle : ZeroParadox.ZPSemilattice.le x y)
    (hne : x ≠ y) : ¬ ∃ z, ZeroParadox.ZPSemilattice.join y z = x := by
  letI := ZeroParadox.zpSemilatticeSup L
  let M := ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
    (fun a b => ∃ z, b = ZeroParadox.ZPSemilattice.join a z)
  have hr : M.StepRaises := by
    rintro a b ⟨z, rfl⟩
    exact (le_sup_left : a ≤ a ⊔ z)
  rintro ⟨z, hz⟩
  exact hne (ZeroParadox.Motion.eq_of_step_le_of_stepRaises hr ⟨z, hz.symm⟩ hle)
-- Statement: the machine face: a configuration that loops in place steps only to itself, with at most
-- one successor from `deterministic_has_no_fanout`.
example {σ : Type} (f : σ → Option σ) (s : σ) (h : ZeroParadox.LoopsInPlace f s) :
    (ZeroParadox.runMotion f).SelfOnlyAt s :=
  ZeroParadox.Motion.selfOnlyAt_of_step_self
    (fun b c hb hc => ZeroParadox.deterministic_has_no_fanout f s b c hb hc) h
-- Statement: CONTROL for the order traps: on `Bool`, OVER `≠` neither raises nor lowers, and ⊥ of
-- `Bool`, `false`, is entered from `true`. For the fourth: § XI's always-true relation on `Bool` steps
-- `true` to itself and elsewhere.
example : let M := ZeroParadox.Motion.ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => a ≠ b)
    M.step true ⊥ ∧ ¬ M.StepRaises ∧ ¬ M.StepLowers :=
  ⟨show true ≠ false by decide,
    fun h => absurd (h true false (show true ≠ false by decide)) (by decide),
    fun h => absurd (h false true (show false ≠ true by decide)) (by decide)⟩
#check @ZeroParadox.Motion.eq_of_step_to_isEmpty -- Statement: emptiness: if each step `a → b` gives a map `E a → E b`, `E y` is empty and every `a` has `E a` inhabited or `a = y`, then `y` is in the first set; no order, and the step need not be single-valued
-- Statement: member: on ℕ with OVER "a map `Fin m → Fin n` exists", `0` is in the first set, and the
-- step has two successors at `0`, does not raise (`3 → 1`) and does not lower (`0 → 1`) in ℕ's order.
example : let M := (ZeroParadox.Motion.ofTotal (id : ℕ → ℕ) (fun _ => rfl)
      (fun m n => Nonempty (Fin m → Fin n)))
    M.step 0 1 ∧ M.step 0 2 ∧ ¬ M.StepRaises ∧ ¬ M.StepLowers ∧ ∀ a, M.step a 0 → a = 0 := by
  intro M
  refine ⟨⟨Fin.elim0⟩, ⟨Fin.elim0⟩, fun h => absurd (h 3 1 ⟨fun _ => 0⟩) (by decide),
    fun h => absurd (h 0 1 ⟨Fin.elim0⟩) (by decide),
    ZeroParadox.Motion.eq_of_step_to_isEmpty (M := M) (E := fun n => Fin n) (fun _ _ h => h)
      ⟨fun i => i.elim0⟩ (fun a => ?_)⟩
  cases a with
  | zero => exact Or.inr rfl
  | succ k => exact Or.inl ⟨0⟩
-- Statement: member: the same with morphisms of `KleisliCat PMF` between `fC_functor`'s objects, where
-- `0` is in the first set by `fC_no_return` (`ZeroParadox/Multihomed/InfoFunctor.lean`).
open CategoryTheory in
example : let M := (ZeroParadox.Motion.ofTotal (id : ℕ → ℕ) (fun _ => rfl)
      (fun m n => Nonempty (ZeroParadox.fC_functor.obj m ⟶ ZeroParadox.fC_functor.obj n)))
    M.step 0 1 ∧ M.step 0 2 ∧ ¬ M.StepRaises ∧ ¬ M.StepLowers ∧ ∀ a, M.step a 0 → a = 0 := by
  intro M
  have s01 : M.step 0 1 := ⟨ZeroParadox.fC_zero_isInitial.to _⟩
  have s02 : M.step 0 2 := ⟨ZeroParadox.fC_zero_isInitial.to _⟩
  have s31 : M.step 3 1 := ⟨fun _ => PMF.pure (0 : Fin 1)⟩
  refine ⟨s01, s02, fun h => absurd (h 3 1 s31) (by decide),
    fun h => absurd (h 0 1 s01) (by decide), fun a ⟨f⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos a with h | h
  · exact h
  · exact ((ZeroParadox.fC_no_return h).false f).elim
-- Statement: in the step's own reachability preorder (`reachPreorder`, § III) every step raises.
-- Reading: so "OVER raises" informs about a trap only against an order given apart from the step.
example : let M := (ZeroParadox.Motion.ofTotal (id : ℕ → ℕ) (fun _ => rfl)
      (fun m n => Nonempty (Fin m → Fin n)))
    @ZeroParadox.Motion.StepRaises ℕ M (ZeroParadox.reachPreorder M.step).toLE :=
  fun _ _ h => Relation.ReflTransGen.single h
-- Statement: a thin category's order: in a partial order viewed as a category, OVER "a morphism
-- exists" raises, and `eq_bot_of_step_to_bot` puts ⊥ in the first set.
open CategoryTheory in
example (α : Type) [PartialOrder α] [OrderBot α] :
    let M := ZeroParadox.Motion.ofTotal (id : α → α) (fun _ => rfl) (fun X Y => Nonempty (X ⟶ Y))
    M.StepRaises ∧ ∀ X, M.step X ⊥ → X = ⊥ := by
  intro M
  have h : M.StepRaises := fun _ _ ⟨f⟩ => leOfHom f
  exact ⟨h, ZeroParadox.Motion.eq_bot_of_step_to_bot h⟩
-- Statement: and in any category, that motion on `Cᵒᵖ` is the reversed motion on `C`.
open CategoryTheory in
example {C : Type} [Category C] (X Y : C) :
    (ZeroParadox.Motion.ofTotal (id : Cᵒᵖ → Cᵒᵖ) (fun _ => rfl) (fun X Y => Nonempty (X ⟶ Y))).step
        (Opposite.op X) (Opposite.op Y) ↔
      (ZeroParadox.Motion.ofTotal (id : C → C) (fun _ => rfl)
        (fun X Y => Nonempty (X ⟶ Y))).reverse.step X Y :=
  ⟨fun ⟨f⟩ => ⟨f.unop⟩, fun ⟨f⟩ => ⟨f.op⟩⟩
-- Reading: outside thin categories "a morphism exists" is a preorder that need not be antisymmetric,
-- and a strict initial object is entered only from objects isomorphic to it
-- (`ax_g2_from_strict_initial`, `ZeroParadox/Category/AxG2Reduce.lean`), a trap up to isomorphism;
-- that cause is not stated as a die premise here.
#check @ZeroParadox.wheelBot_absorbs             -- Statement: absorption: in every wheel, with OVER `a → a + z` for some `z`, `0·/0` steps only to itself (the second set) and every point steps to it
#check @ZeroParadox.zpw_addStep_no_polarity      -- Statement: on `ZPWheelElem` no partial order makes that step raise, nor lower
-- Statement: and there `0` has two successors, `0` and `1`, so the step is not single-valued: neither
-- the order datum nor the at-most-one-successor datum is available on this face.
example : let M := (ZeroParadox.Motion.ofTotal (id : ZeroParadox.ZPWheelElem → _) (fun _ => rfl)
      (fun a b => ∃ z, b = ZeroParadox.Wheel.wadd a z))
    M.step (.fin 0) (.fin 0) ∧ M.step (.fin 0) (.fin 1) ∧
      ZeroParadox.ZPWheelElem.fin 0 ≠ .fin 1 :=
  ⟨⟨.fin 0, show ZeroParadox.ZPWheelElem.fin 0 = ZeroParadox.zpwAdd (.fin 0) (.fin 0) by
      simp [ZeroParadox.zpwAdd]⟩,
    ⟨.fin 1, show ZeroParadox.ZPWheelElem.fin 1 = ZeroParadox.zpwAdd (.fin 0) (.fin 1) by
      simp [ZeroParadox.zpwAdd]⟩, by simp⟩
-- Statement: CAVEAT: where addition is idempotent, a join, the step raises and the absorber is ⊤, which
-- the order dual already puts in the second set (`eq_bot_of_step_from_bot` in `αᵒᵈ`).
example {α : Type} [SemilatticeSup α] [OrderTop α] (b : α)
    (hs : (ZeroParadox.Motion.ofTotal (id : α → α) (fun _ => rfl)
      (fun a b => ∃ z, b = a ⊔ z)).step ⊤ b) : b = ⊤ :=
  ZeroParadox.Motion.eq_bot_of_step_from_bot (α := αᵒᵈ)
    (by rintro a b ⟨z, rfl⟩; exact le_sup_left) b hs
-- Statement: CONTROL: ⊥ of a `ZPSemilattice` under its own join step is no absorber: it steps to every
-- point.
example {L : Type} [ZeroParadox.ZPSemilattice L] (a : L) :
    (ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
      (fun x y => ∃ z, y = ZeroParadox.ZPSemilattice.join x z)).step ZeroParadox.ZPSemilattice.bot a :=
  ⟨a, (ZeroParadox.ZPSemilattice.bot_join a).symm⟩
#check @ZeroParadox.collect_absorbs_bot          -- Statement: ⊥ of `U` absorbs `collect` in every `DecorationUniverse U`: `collect S = bot` whenever `bot ∈ S`
#check @ZeroParadox.absorb_of_unique_top         -- Statement: from bare data, a `v`-raising `c` and at most one `v`-⊤ point, `b`: `v b = ⊤` and `c S = b` whenever `b ∈ S`
-- Statement: at most one predecessor, on the reversed motion: ⊤ of ℕ∞ steps only to itself in the
-- reverse of `ofFun (· + 1)` (`selfOnlyAt_of_step_self` there, since `x + 1 = ⊤` only at `x = ⊤`), so ⊤
-- of ℕ∞ is in the first set of `ofFun (· + 1)`. In ℕ∞'s own order the step raises, and that datum puts
-- `0`, ⊥ of ℕ∞, in the first set, not ⊤.
example : (ZeroParadox.Motion.ofFun (fun x : ℕ∞ => x + 1)).reverse.SelfOnlyAt ⊤ :=
  ZeroParadox.Motion.selfOnlyAt_of_step_self
    (fun b c (hb : ⊤ = b + 1) (hc : ⊤ = c + 1) => by
      have hb' := (WithTop.add_eq_top.1 hb.symm).resolve_right WithTop.one_ne_top
      have hc' := (WithTop.add_eq_top.1 hc.symm).resolve_right WithTop.one_ne_top
      rw [hb', hc'])
    (show (⊤ : ℕ∞) = ⊤ + 1 from rfl)
#check @ZeroParadox.Motion.eq_of_step_to_ofFun_iff_iterate -- Statement: for a function step, `y` is in the first set iff no start other than `y` reaches `y` by iterating; both directions
-- Statement: member: doubling on ℚ_[2] puts `0` in the first set and steps `0` to itself only.
example : (∀ a, (ZeroParadox.Motion.ofFun (fun x : ℚ_[2] => 2 * x)).step a 0 → a = 0) ∧
    (ZeroParadox.Motion.ofFun (fun x : ℚ_[2] => 2 * x)).SelfOnlyAt 0 :=
  ⟨fun a (ha : (0 : ℚ_[2]) = 2 * a) => (mul_eq_zero.mp ha.symm).resolve_left two_ne_zero,
   (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 (mul_zero 2)⟩
-- Statement: CONTROL: `Nat.pred` steps `1` to `0` and steps `0` to itself only, so `0` is reached
-- from another start and is not in the first set.
example : ¬ (∀ a, (ZeroParadox.Motion.ofFun Nat.pred).step a 0 → a = 0) ∧
    (ZeroParadox.Motion.ofFun Nat.pred).SelfOnlyAt 0 :=
  ⟨fun h => absurd (h 1 rfl) (by decide), (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 rfl⟩
-- Reading: the first trap set says no other start ever gets in, the second that no step leaves to
-- elsewhere; read on runs, each forbids a "bad thing" (safety, Alpern and Schneider, "Defining
-- Liveness", IPL 21 (1985), p. 181). `Arrives` implies that every run passes through `y`
-- (`exists_run_eq_of_arrives`; the converse holds given `DecidableEq` and a step at every point
-- other than `y`, `arrives_of_forall_run`), a "good thing" eventually happening (liveness, p. 182, termination among
-- their examples); theirs are properties of executions, these of a step relation. Arrival is a die
-- notion; approach in a metric (`Tendsto`) is not, since a motion carries no topology.
#check @ZeroParadox.Motion.Arrives              -- Statement: `x = y`, or `x` has a step and every step from `x` lands at a point arriving at `y`
-- Reading (cited, not claimed): `Arrives y` is CTL's inevitability `AF` at the proposition "is `y`"
-- (Clarke and Emerson, "Design and Synthesis of Synchronization Skeletons Using Branching Time
-- Temporal Logic", Logics of Programs, LNCS 131 (1981), p. 55: `AFf₁ ≡ A[true U f₁]`, "for every
-- path, there exists a state on the path at which f₁ holds", a path being an infinite sequence of
-- states), in Emerson's least-fixpoint form `AFP = μZ.P ∨ AXZ` ("Temporal and Modal Logic", Handbook
-- of Theoretical Computer Science vol. B (1990); § 8.4 "Fixpoint Logics" in the author's preprint, the
-- published chapter's numbering not checked); the `next` clause's `∃ b, M.step x b` is the source's
-- totality requirement ("we require that A be total", p. 55) carried inside the predicate, since a
-- motion's step need not be total; with a step at every point other than `y` and `DecidableEq`,
-- arrival is the path form, every run from `x` visits `y` (`arrives_iff_forall_run`). Delta: theirs
-- are properties of executions, these of a step relation. Neighbour: Stefanescu, Ciobaca, Mereuta,
-- Moore, Rosu and Serbanuta, "All-Path Reachability Logic", LMCS 15(2) 2019, Lemma 8.6, stated one
-- way (`→`) at p. 5:17 and used as the iff at p. 5:19, `coreach(φ) ↔ φ ∨ (∃c' step(c, c') ∧
-- ∀c' (step(c, c') → coreach(φ)[c'/□]))`, the `next` clause's unfolding stated for a step that need
-- not be total; delta: their `coreach` (Fig. 5, p. 5:15) ranges over complete paths, each ending at a
-- configuration with no step, so a diverging run does not obstruct it, where `Arrives` is the least
-- fixed point of that unfolding and every run from `x` visits `y` (`exists_run_eq_of_arrives`); that
-- split is named in Buruiana and Ciobaca, "Reducing Total Correctness to Partial Correctness by a
-- Transformation of the Language Semantics", WPTE 2018, EPTCS 289 (2019), Def. 2.6 (complete paths,
-- p. 7) against Def. 3.2 (complete or diverging executions, p. 8).
#check @ZeroParadox.Motion.reflTransGen_of_arrives -- Statement: arrival gives a path of steps (Mathlib `ReflTransGen`)
#check @ZeroParadox.Motion.exists_run_eq_of_arrives -- Statement: arrival from `x` gives that every run starting at `x` visits `y`
#check @ZeroParadox.Motion.arrives_ofFun_iff    -- Statement: in `ofFun g`, arrival is `g^[n] x = y` for some `n`
#check @ZeroParadox.Motion.arrives_ofFun_iff_reflTransGen -- Statement: in `ofFun g`, arrival iff a path of steps
-- Statement: CONTROL, off function steps a path does not give arrival: on `Bool` with the always-true
-- step, `true` reaches `false` in one step, and `true` does not arrive at `false` (the run staying at
-- `true` never visits it).
example : let M := ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => True)
    Relation.ReflTransGen M.step true false ∧ ¬ M.Arrives false true := by
  intro M
  refine ⟨Relation.ReflTransGen.single trivial, fun h => ?_⟩
  have key : ∀ x, M.Arrives false x → x = false := by
    intro x hx
    induction hx with
    | here => rfl
    | next _ _ ih => exact ih _ trivial
  exact absurd (key true h) (by decide)
#check @ZeroParadox.Motion.eq_of_reflTransGen_of_noEntry -- Statement: if every step into `y` starts at `y`, every path ending at `y` starts at `y`
#check @ZeroParadox.Motion.not_noEntry_of_arrives -- Statement: in any motion, if some `x ≠ y` arrives at `y`, not every step into `y` starts at `y`
#check @ZeroParadox.Motion.noEntry_ofFun_iff_arrives -- Statement: in `ofFun g`, every step into `y` starts at `y` iff every point arriving at `y` is `y`
-- Statement: CONTROL, the `←` direction fails off function steps: on `Bool` with the always-true
-- step, every point arriving at `false` is `false`, and `true` steps into `false`.
example : let M := ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => True)
    (∀ x, M.Arrives false x → x = false) ∧ ¬ ∀ a, M.step a false → a = false := by
  intro M
  refine ⟨fun x hx => ?_, fun h => absurd (h true trivial) (by decide)⟩
  induction hx with
  | here => rfl
  | next _ _ ih => exact ih _ trivial
#check @ZeroParadox.Motion.eq_of_noEntry_of_forall_arrives -- Statement: in `ofFun g`, if every step into `y` starts at `y` and every point arrives at `y`, every point is `y`
#check @ZeroParadox.Motion.acc_of_arrives       -- Statement: arrival at `y` gives Mathlib's `Acc` for the step with `y` removed as a source
#check @ZeroParadox.Motion.arrives_of_acc       -- Statement: and back, with `DecidableEq` and a step at every point other than `y`
#check @ZeroParadox.Motion.arrives_of_forall_run -- Statement: with `DecidableEq` and a step at every point other than `y`, if every run from `x` visits `y` then `x` arrives at `y`; `[propext, Classical.choice, Quot.sound]`, through Mathlib's `not_acc_iff_exists_descending_chain`, where the forward half `exists_run_eq_of_arrives` is axiom-free; the control in `ZeroParadox/Die.lean` § XVI drops the step hypothesis
#check @ZeroParadox.Motion.arrives_iff_forall_run -- Statement: both directions under that hypothesis
-- Statement: the ∀-closure of `arrives_of_forall_run` gives decidable bar induction; on binary motions
-- run-to-arrival is the decidable fan theorem (`ZeroParadox/Computability/ArrivalRungs.lean`).
#check @ZeroParadox.bid_of_arrivesClosure
#check @ZeroParadox.ftd_iff_arrivesBin -- Statement: binary run-to-arrival is the decidable fan theorem
#check @ZeroParadox.Motion.reach_and_stay_iff   -- Statement: in `ofFun g`, an orbit eventually constant at `y` iff arrival at `y` and `SelfOnlyAt y`
#check @ZeroParadox.Motion.not_arrives_of_stageClosure -- Statement: no point of a run's stage closure is arrived at from the run's first stage
-- Statement: members: `Nat.pred` (`pred_orbit_reaches_floor`) and every self-map of ℕ strictly
-- lowering off 0 (`descent_with_strict_steps_reaches_floor`) arrive at 0 from every start
-- (`ZeroParadox/Order/WellFoundedObstruct.lean`).
example (n : ℕ) : (ZeroParadox.Motion.ofFun Nat.pred).Arrives 0 n := by
  obtain ⟨N, hN⟩ := ZeroParadox.pred_orbit_reaches_floor n
  exact (ZeroParadox.Motion.arrives_ofFun_iff _ _ _).2 ⟨N, hN N le_rfl⟩
example (g : ℕ → ℕ) (hg : ∀ k, k ≠ 0 → g k < k) (x : ℕ) :
    (ZeroParadox.Motion.ofFun g).Arrives 0 x := by
  obtain ⟨N, hN⟩ := ZeroParadox.descent_with_strict_steps_reaches_floor (fun k => g^[k] x)
    (fun k hk => by
      show g^[k + 1] x < g^[k] x
      rw [Function.iterate_succ_apply']
      exact hg _ hk)
  exact (ZeroParadox.Motion.arrives_ofFun_iff _ _ _).2 ⟨N, hN⟩
-- Statement: a relation member with many successors: OVER "to any smaller number" on ℕ arrives at 0
-- from every start, through `Acc` of `<` (`arrives_of_acc`).
example (x : ℕ) :
    (ZeroParadox.Motion.ofTotal (id : ℕ → ℕ) (fun _ => rfl) (fun a b => b < a)).Arrives 0 x :=
  ZeroParadox.Motion.arrives_of_acc (fun _ ha => ⟨0, Nat.pos_of_ne_zero ha⟩)
    (Subrelation.accessible (fun {_ _} h => h.2) (wellFounded_lt.apply x))
-- Statement: approach is not arrival: on ℚ_[2], for `x ≠ 0` the doubling orbit tends to 0
-- (`doubling_orbit_tendsto_zero`), `x` does not arrive at 0 (`padic_orbit_never_reaches_zero`), and
-- every step into 0 starts at 0.
example (x : ℚ_[2]) (hx : x ≠ 0) :
    Filter.Tendsto (fun n : ℕ => (2 : ℚ_[2]) ^ n * x) Filter.atTop (nhds 0) ∧
    ¬ (ZeroParadox.Motion.ofFun (fun z : ℚ_[2] => 2 * z)).Arrives 0 x ∧
    (∀ a, (ZeroParadox.Motion.ofFun (fun z : ℚ_[2] => 2 * z)).step a 0 → a = 0) := by
  have hit : ∀ n : ℕ, (fun z : ℚ_[2] => 2 * z)^[n] x = (2 : ℚ_[2]) ^ n * x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
  refine ⟨ZeroParadox.doubling_orbit_tendsto_zero x, fun h => ?_,
    fun a (ha : (0 : ℚ_[2]) = 2 * a) => (mul_eq_zero.mp ha.symm).resolve_left two_ne_zero⟩
  obtain ⟨n, hn⟩ := (ZeroParadox.Motion.arrives_ofFun_iff _ _ _).1 h
  rw [hit] at hn
  exact ZeroParadox.padic_orbit_never_reaches_zero x hx n hn
-- Statement: the tower seeded at 0, ⊥ of `Ordinal`, closes at ε₀ (`ordinalTowerMotion_stageClosure`),
-- and 0 does not arrive at ε₀.
example : ¬ ZeroParadox.ordinalTowerMotion.{0}.Arrives (Ordinal.epsilon 0) 0 :=
  ZeroParadox.Motion.not_arrives_of_stageClosure
    (s := fun n => (fun a : Ordinal.{0} => Ordinal.omega0 ^ a)^[n] 0)
    ZeroParadox.ordinalTowerMotion_isRun ZeroParadox.ordinalTowerMotion_stageClosure (Part.mem_some _)
-- Reading: three cells kept apart: finite arrival (`Nat.pred`), stage closure (the tower), and metric
-- approach (doubling on ℚ_[2]); the third is stated with `Tendsto` beside the die.
#check @ZeroParadox.Motion.fanIn_ofFun_of_arrives -- Statement: with `DecidableEq`, if `g y = y` and some `x ≠ y` arrives at `y`, `y` has fan-in
#check @ZeroParadox.Motion.eq_of_arrives_ofFun_of_injective -- Statement: if `g` is one-to-one and `g y = y`, every point arriving at `y` is `y`
#check @ZeroParadox.Motion.arrives_of_reflTransGen_of_det -- Statement: if every point has at most one successor, a path of steps gives arrival
-- Reading: `zeroStar_reaches_not_arrives` (§ XX) is the CONTROL: node 0 of `zeroStar` also steps to
-- itself, so a path to node 1 does not give arrival there.
#check @ZeroParadox.Motion.noEntry_iff_noReach   -- Statement: in any motion, every step into `y` starts at `y` iff every path ending at `y` starts at `y`
-- Reading: halting as arrival, in `ZeroParadox/Computability/Occurrence.lean` § VIII and § VIII-b.
#check @ZeroParadox.runMotion_arrives_iff_reaches -- Statement: in the run motion, arrival iff reachability (`StateTransition.Reaches`)
#check @ZeroParadox.mem_eval_iff_arrives_noStepAt -- Statement: `b` is a value of the run from `a` iff `a` arrives at `b` and `b` has no step
#check @ZeroParadox.eval_dom_iff_arrives_noStepAt -- Statement: the run from `a` halts iff `a` arrives at a configuration with no step
#check @ZeroParadox.runMotion_noEntry_iff_arrives -- Statement: in the run motion, every step into `y` starts at `y` iff every configuration arriving at `y` is `y`
#check @ZeroParadox.runMotion_selfOnlyAt_of_step_self -- Statement: a configuration stepping to itself steps to itself only
#check @ZeroParadox.runMotion_not_step_self_and_leavesAt -- Statement: no configuration steps to itself and elsewhere
-- Reading: both rest on `runMotion_det`, at most one successor: the step is a function, and a
-- self-loop alone gives neither (§ XX's `Fin 3` relation).
#check @ZeroParadox.clockStep_primrec            -- Statement: the clock machine's step on `(code, input, budget)` is primitive recursive
#check @ZeroParadox.clock_arrival_iff            -- Statement: `(c, n, 0)` arrives at a configuration with no step iff `Occurs c n`
#check @ZeroParadox.clock_arrival_undecidable    -- Statement: as a predicate of the code, that arrival is not a `ComputablePred`
#check @ZeroParadox.clock_arrival_re_not_coRe    -- Statement: it is an `REPred`, and its negation is not
#check @ZeroParadox.clock_start_noEntry          -- Statement: every step into `(c, n, 0)` starts at `(c, n, 0)`, for every code
-- Statement: stronger, no step enters `(c, n, 0)` at all: `clockStep` only outputs budget `k + 1`.
example (c : Nat.Partrec.Code) (n : ℕ) :
    ∀ a, ¬ (ZeroParadox.runMotion ZeroParadox.clockStep).step a (c, n, 0) := by
  rintro ⟨c', n', k⟩ h
  have h' : ZeroParadox.clockStep (c', n', k) = some (c, n, 0) := h
  obtain ⟨-, hb⟩ := (ZeroParadox.clockStep_eq_some_iff c' n' k _).1 h'
  simp at hb
-- Reading: on the clock machine the liveness cell, arrival FROM `(c, n, 0)` at a configuration with no
-- step, is undecidable over codes, and the safety cell, no step INTO `(c, n, 0)` from elsewhere,
-- holds for every code.
-- Whether the safety cell is decidable on other machines or configurations is not stated.

/-! ### § XVII. Maps of motions: Mathlib's `RelHom` on the steps -/
#check @RelHom                                   -- Statement: Mathlib, a map `f` with `r a b → s (f a) (f b)`; on two motions' steps, a step-preserving map
#check @ZeroParadox.Motion.semiconj_iff_exists_relHom -- Statement: `c` semiconjugates `A` to `B` iff it is such a map from `ofFun A` to `ofFun B`; both directions
#check @ZeroParadox.Motion.isEmpty_relHom_of_step_self -- Statement: a self-step goes to a self-step, so there is no such map from a motion with one into a motion with none
#check @ZeroParadox.Motion.selfOnlyAt_relHom     -- Statement: if `y` steps to itself only and its image has at most one successor, the image steps to itself only
-- Reading: the last transfer rests on the target's single-valuedness (its premise), not on the
-- self-loop: § XI's always-true relation on `Bool` has a self-step at `true` that is no `SelfOnlyAt`.
-- Statement: `partialAddOne_no_semiconj` re-derived: `partialAddOne` fixes `[]`, add one on ℤ_[2]
-- fixes nothing, so no `c` semiconjugates the first to the second.
example : ¬ ∃ c : List Bool → ℤ_[2], Function.Semiconj c ZeroParadox.partialAddOne (· + 1) := by
  rintro ⟨c, hc⟩
  obtain ⟨φ, -⟩ := (ZeroParadox.Motion.semiconj_iff_exists_relHom _ _ c).1 hc
  exact (ZeroParadox.Motion.isEmpty_relHom_of_step_self
    (M := ZeroParadox.Motion.ofFun ZeroParadox.partialAddOne)
    (N := ZeroParadox.Motion.ofFun (· + (1 : ℤ_[2]))) (y := [])
    ((ZeroParadox.partialAddOne_fixed_iff []).2 rfl).symm
    (fun t (ht : t = t + 1) => succ_ne_self t ht.symm)).false φ
-- Statement: CONTROL, stepping elsewhere is not carried: the constant map from `ofFun not` on `Bool`
-- to `ofFun id` on `Unit` preserves steps, `true` steps elsewhere, and its image steps to itself only.
example : ∃ φ : (ZeroParadox.Motion.ofFun (fun b : Bool => !b)).step →r
      (ZeroParadox.Motion.ofFun (id : Unit → Unit)).step,
    (ZeroParadox.Motion.ofFun (fun b : Bool => !b)).LeavesAt true ∧
      (ZeroParadox.Motion.ofFun (id : Unit → Unit)).SelfOnlyAt (φ true) :=
  ⟨⟨fun _ => (), fun _ => rfl⟩, ⟨false, rfl, by decide⟩, ⟨rfl, fun _ _ => rfl⟩⟩
-- Statement: complement on bit tapes (`compl_semiconj_tapeCons`) is such a map from prepending
-- `false` to prepending `true`; it sends ⊥ of `ℕ → Bool`, which steps to itself only in the first,
-- to ⊤, which steps to itself only in the second.
example : ∃ φ : (ZeroParadox.Motion.ofFun (ZeroParadox.tapeCons false)).step →r
      (ZeroParadox.Motion.ofFun (ZeroParadox.tapeCons true)).step,
    ⇑φ = compl ∧ (ZeroParadox.Motion.ofFun (ZeroParadox.tapeCons false)).SelfOnlyAt ⊥ ∧
      (ZeroParadox.Motion.ofFun (ZeroParadox.tapeCons true)).SelfOnlyAt (φ ⊥) ∧ φ ⊥ = ⊤ := by
  obtain ⟨φ, hφ⟩ := (ZeroParadox.Motion.semiconj_iff_exists_relHom _ _ _).1
    ZeroParadox.compl_semiconj_tapeCons
  refine ⟨φ, hφ, (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 (ZeroParadox.tapeCons_const false),
    (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 ?_, by rw [hφ]; exact compl_bot⟩
  rw [hφ]
  show ZeroParadox.tapeCons true (⊥ : ℕ → Bool)ᶜ = (⊥ : ℕ → Bool)ᶜ
  rw [compl_bot]
  exact ZeroParadox.tapeCons_const true
-- Reading: a `RelHom` carries OVER only. Adding UP gives two notions, strict (the square commutes in
-- Par) and lax (it commutes up to the restriction order, Cockett and Lack, TCS 270 (2002), § 2.1.4,
-- p. 230); adding the back clause on OVER gives Rutten's homomorphism of transition systems (TCS 249
-- (2000), p. 10). Each premise below needs its own combination; none of the three is the map of
-- motions.
#check @ZeroParadox.Motion.UpLax                  -- Statement: every UP value goes to an UP value
#check @ZeroParadox.Motion.UpStrict               -- Statement: UP at `f x` is UP at `x` mapped by `f`
#check @ZeroParadox.Motion.StepBack               -- Statement: every step out of `f a` is the image of a step out of `a`; Mathlib's `Relation.Fibration` of the reversed steps
#check @ZeroParadox.Motion.Hom                    -- Statement: steps to steps, with `UpStrict`
#check @ZeroParadox.Motion.LaxHom                 -- Statement: steps to steps, with `UpLax`
#check @ZeroParadox.Motion.upLax_iff_le           -- Statement: `UpLax` iff `(M.up x).map f ≤ N.up (f x)` in `Part`'s order, at every `x`
#check @ZeroParadox.Motion.upStrict_iff           -- Statement: strict iff lax and UP-definedness reflected
#check @ZeroParadox.Motion.upStrict_of_upLax_of_upTotal -- Statement: lax ⇒ strict when the source UP is total
-- Statement: CONTROL: on `Bool` with the empty step, `id` is not lax from UP the identity to UP
-- constant `true`, and is lax from UP the identity to itself.
open ZeroParadox.Motion in
example : ¬ UpLax (ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => False))
      (ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun _ _ => False)) id ∧
    UpLax (ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => False))
      (ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => False)) id :=
  ⟨fun h => absurd (Part.mem_some_iff.1 (h false false (Part.mem_some _))) (by decide),
    fun _ _ h => h⟩
#check @ZeroParadox.Motion.Hom.comp_assoc         -- Statement: strict maps compose associatively, with `Hom.id` as unit (`Hom.id_comp`, `Hom.comp_id`), by `rfl`
#check @ZeroParadox.Motion.Hom.reverse            -- Statement: a strict map is a strict map of the reverses; involutive (`Hom.reverse_reverse`)
#check @ZeroParadox.Motion.semiconj_iff_exists_hom -- Statement: on `ofFun` motions, strict maps are the semiconjugacies
#check @ZeroParadox.Motion.stepBack_ofFun         -- Statement: and they have the back clause
-- Statement: transfers, each with the hypothesis it needs: forward along any lax map, landings
-- (`LaxHom.isLanding`, `hasLanding`, `overAtLanding`); forward, one-to-one, the corner, loop, climb,
-- elbow, stepping elsewhere and fan-in (`LaxHom.corner`, `loop`, `climb`, `elbow`, `leavesAt`,
-- `fanIn`); forward, onto, UP totality (`LaxHom.upTotal`); forward, back clause, no step, a step to
-- itself only, arrival (`LaxHom.noStepAt`, `selfOnlyAt`, `arrives`); backward, no hypothesis, no step
-- (`LaxHom.noStepAt_of_image`); backward, back clause, stepping elsewhere (`LaxHom.leavesAt_of_image`),
-- and with one-to-one a step to itself only (`LaxHom.selfOnlyAt_of_image`); backward, strict, UP
-- totality (`Hom.upTotal_of`), and with one-to-one landings (`Hom.isLanding_of_image`). The NO-GO
-- `example`s after them in `ZeroParadox/Die.lean` § XIX refute the forward corner, climb and arrival
-- and the backward landing without their hypotheses.
#check @ZeroParadox.Motion.LaxHom.corner         -- Statement: along a one-to-one lax map the corner is carried forward
#check @ZeroParadox.Motion.LaxHom.selfOnlyAt     -- Statement: along a lax map with the back clause a step to itself only is carried forward
#check @ZeroParadox.Motion.Hom.isLanding_of_image -- Statement: along a one-to-one strict map landings are reflected
-- Statement: a cross-face strict map: `towerToZp2Hom` on the steps, with identity UP on both sides,
-- is a strict map from `ofFun omegaPowNote` on `NONote` to `ofFun towerImageStep` on ℤ_[2], and
-- `towerToOrdHom` one into `ofFun (ω^·)` on `Ordinal`. Reading: with identity UP the UP square holds for
-- any map, so these carry content on OVER only.
example : ∃ φ : ZeroParadox.Motion.Hom (ZeroParadox.Motion.ofFun ZeroParadox.omegaPowNote)
    (ZeroParadox.Motion.ofFun ZeroParadox.towerImageStep), φ.toFun = ZeroParadox.towerToZp2Hom :=
  ⟨ZeroParadox.Motion.ofRelHomIdUp (fun _ => rfl) (fun _ => rfl) ZeroParadox.towerToZp2Hom, rfl⟩
example : ∃ φ : ZeroParadox.Motion.Hom (ZeroParadox.Motion.ofFun ZeroParadox.omegaPowNote)
    (ZeroParadox.Motion.ofFun (fun a : Ordinal => Ordinal.omega0 ^ a)),
    φ.toFun = ZeroParadox.towerToOrdHom :=
  ⟨ZeroParadox.Motion.ofRelHomIdUp (fun _ => rfl) (fun _ => rfl) ZeroParadox.towerToOrdHom, rfl⟩
-- Statement: a cross-face map with a non-identity UP: from the run motion of `f : σ → Option σ` to
-- `MachinePhase` (UP constant `c₀`, OVER from `c₁` to every phase), halted configurations to `c₀` and
-- the others to `c₁`, is a lax map; and it is strict iff UP of the run motion is total, that is, iff
-- every configuration's run halts; both directions. Reading: sending halted configurations to `c₀` is
-- a choice of labelling.
example {σ : Type} (f : σ → Option σ) :
    let ph : σ → ZeroParadox.MachinePhase := fun c => match f c with
      | none => ZeroParadox.c₀
      | some _ => ZeroParadox.c₁
    let T := ZeroParadox.Motion.ofTotal (fun _ : ZeroParadox.MachinePhase => ZeroParadox.c₀)
      (fun _ => rfl) (fun a _ => a = ZeroParadox.c₁)
    (∃ φ : ZeroParadox.Motion.LaxHom (ZeroParadox.runMotion f) T, φ.toFun = ph) ∧
      (ZeroParadox.Motion.UpStrict (ZeroParadox.runMotion f) T ph ↔
        (ZeroParadox.runMotion f).UpTotal) := by
  intro ph T
  have h1 : ∀ {c d : σ}, d ∈ f c → ph c = ZeroParadox.c₁ := fun {c d} h => by
    show (match f c with | none => _ | some _ => _) = _
    rw [Option.mem_def.1 h]
  have hlax : ZeroParadox.Motion.UpLax (ZeroParadox.runMotion f) T ph := fun x y hy => by
    show ph y ∈ Part.some ZeroParadox.c₀
    have h0 : f y = none := (StateTransition.mem_eval.1 hy).2
    show (match f y with | none => _ | some _ => _) ∈ _
    rw [h0]; exact Part.mem_some _
  refine ⟨⟨⟨ph, fun h => h1 h, hlax⟩, rfl⟩,
    ⟨fun h x => (ZeroParadox.Motion.upStrict_iff.1 h).2 x trivial,
     fun h => ZeroParadox.Motion.upStrict_iff.2 ⟨hlax, fun x _ => h x⟩⟩⟩
-- Statement: CONTROL: on `Unit` with `() ↦ some ()` the run diverges, so that map is not strict.
example : ¬ ZeroParadox.Motion.UpStrict (ZeroParadox.runMotion (fun _ : Unit => some ()))
    (ZeroParadox.Motion.ofTotal (fun _ : ZeroParadox.MachinePhase => ZeroParadox.c₀) (fun _ => rfl)
      (fun a _ => a = ZeroParadox.c₁)) (fun _ => ZeroParadox.c₁) := fun h => by
  have hd := (ZeroParadox.Motion.upStrict_iff.1 h).2 () trivial
  exact (ZeroParadox.runMotion_run_diverges (fun _ : Unit => some ()) (s := fun _ => ())
    (fun _ => rfl)).2 hd
-- Reading: occurrence (every run halts) appears here as strictness of a map into the two-state face.
-- Not claimed: that this map is canonical, or an identity between the machine face and `MachinePhase`.
-- Not stated in this section: maps through ℕ∞ to ℤ_[2] and `Ordinal` with UP constant at an orbit's
-- limit; that UP is a choice the corpus does not make.

/-! ### § XVIII. Views: a carrier order passed as data, and restriction -/
-- Reading: a view is an order on the carrier given as an argument, never a field of `Motion`. The
-- motion and its two trap sets mention no order; polarity, ⊥ and ⊤, and the cut depend on the view.
-- Statement: the two trap sets are the same set under any two `≤`. Reading: a typing fact, not a
-- finding: the sets take no order argument.
example {α : Type} (M : ZeroParadox.Motion α) (L₁ L₂ : LE α) :
    (letI := L₁; {y : α | ∀ a, M.step a y → a = y}) = (letI := L₂; {y : α | ∀ a, M.step a y → a = y}) ∧
    (letI := L₁; {y : α | ∀ b, M.step y b → b = y}) = (letI := L₂; {y : α | ∀ b, M.step y b → b = y}) :=
  ⟨rfl, rfl⟩
#check @ZeroParadox.Motion.stepRaises_iff_of_dual -- Statement: if `L₂` is `L₁` reversed pointwise, OVER raises under `L₂` iff it lowers under `L₁`
#check @ZeroParadox.Motion.upRaises_iff_of_dual  -- Statement: and the same for UP
#check @ZeroParadox.Motion.eq_of_step_from_of_stepLowers -- Statement: under any `≤`, if OVER lowers and `y` is the only point `≤ y`, every step out of `y` ends at `y`
#check @ZeroParadox.Motion.eq_of_step_from_of_stepRaises -- Statement: if OVER raises and `y` is the only point `≥ y`, every step out of `y` ends at `y`
#check @ZeroParadox.q2Val_le_iff_norm_le          -- Statement: on ℤ_[2], ℤ_[2]'s 0 included, `q2Val x ≤ q2Val y ↔ ‖y‖ ≤ ‖x‖`
#check @ZeroParadox.z2_two_views                  -- Statement: ℤ_[2]'s 0 is least by norm and greatest by `q2Val`; doubling lowers by norm, raises by `q2Val`, does not raise by norm; 0 is in both trap sets
-- Reading: one point at opposite ends of two mutually reverse orders, each defined on ℤ_[2] apart from
-- the other. Reading the valuation's ⊤ as the pole's ∞ is interpretation; the coincidence witness of
-- the pole stays `infinitude_forces_infinite_complexity` (`ZeroParadox/BottomCannotBe.lean` § INVERSION).
-- Statement: the premises of the two order routes to the same membership: doubling lowers by norm and
-- 0 is the only point `≤ 0` there; doubling raises by `q2Val` and 0 is the only point `≥ 0` there; and
-- every step out of 0 ends at 0 (`Motion.eq_of_step_from_of_stepLowers` from the first pair).
example :
    (@ZeroParadox.Motion.StepLowers ℤ_[2] (ZeroParadox.Motion.ofFun (fun x : ℤ_[2] => 2 * x))
        (Preorder.lift (‖·‖ : ℤ_[2] → ℝ)).toLE ∧ ∀ b : ℤ_[2], ‖b‖ ≤ ‖(0 : ℤ_[2])‖ → b = 0) ∧
    (@ZeroParadox.Motion.StepRaises ℤ_[2] (ZeroParadox.Motion.ofFun (fun x : ℤ_[2] => 2 * x))
        (Preorder.lift ZeroParadox.q2Val).toLE ∧
      ∀ b : ℤ_[2], ZeroParadox.q2Val 0 ≤ ZeroParadox.q2Val b → b = 0) ∧
    (∀ b, (ZeroParadox.Motion.ofFun (fun x : ℤ_[2] => 2 * x)).step 0 b → b = 0) := by
  have hn : ∀ b : ℤ_[2], ‖b‖ ≤ ‖(0 : ℤ_[2])‖ → b = 0 :=
    fun b h => norm_le_zero_iff.mp (by simpa using h)
  have hv : ∀ b : ℤ_[2], ZeroParadox.q2Val 0 ≤ ZeroParadox.q2Val b → b = 0 :=
    fun b h => ZeroParadox.q2Val_unique b (top_le_iff.mp (ZeroParadox.q2Val_bot ▸ h))
  exact ⟨⟨ZeroParadox.z2_two_views.2.2.2.1, hn⟩, ⟨ZeroParadox.z2_two_views.2.2.2.2.1, hv⟩,
    @ZeroParadox.Motion.eq_of_step_from_of_stepLowers _ _ (Preorder.lift (‖·‖ : ℤ_[2] → ℝ)).toLE
      ZeroParadox.z2_two_views.2.2.2.1 0 hn⟩
-- Statement: CONTROL: least in one order and greatest in another is had by any carrier with a least
-- point, through the order dual (this `example`); `false` on `Bool` is an instance (the next).
example {β : Type*} [LE β] {b : β} (h : IsBot b) : IsBot b ∧ IsTop (OrderDual.toDual b) :=
  ⟨h, fun c => h (OrderDual.ofDual c)⟩
example : IsBot false ∧ @IsTop Bool (OrderDual.instLE Bool) false :=
  ⟨fun b => Bool.false_le b, fun b => Bool.false_le b⟩
-- Statement: CONTROL: on `Unit` one point is least and greatest in one order.
example : IsBot () ∧ IsTop () := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
-- Statement: CONTROL: on ℝ doubling raises by norm, and 0 is still in both trap sets.
example : @ZeroParadox.Motion.StepRaises ℝ (ZeroParadox.Motion.ofFun (fun x : ℝ => 2 * x))
      (Preorder.lift (‖·‖ : ℝ → ℝ)).toLE ∧
    (∀ a, (ZeroParadox.Motion.ofFun (fun x : ℝ => 2 * x)).step a 0 → a = 0) ∧
    (ZeroParadox.Motion.ofFun (fun x : ℝ => 2 * x)).SelfOnlyAt 0 := by
  refine ⟨?_, fun a (ha : (0 : ℝ) = 2 * a) => (mul_eq_zero.mp ha.symm).resolve_left two_ne_zero,
    (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 (mul_zero 2)⟩
  rintro x y rfl
  show ‖x‖ ≤ ‖(2 : ℝ) * x‖
  rw [norm_mul, Real.norm_two]; nlinarith [norm_nonneg x]
#check @ZeroParadox.sNorm                         -- Statement: the extended norm on `OnePoint ℚ_[2]`, ⊤ of `ℝ≥0∞` at `∞`
#check @ZeroParadox.sNorm_rInv                    -- Statement: `sNorm (rInv s) = (sNorm s)⁻¹` at every point
#check @ZeroParadox.rInv_reverses                 -- Statement: `rInv` reverses the order lifted along `sNorm`
#check @ZeroParadox.rInvRelIso                    -- Statement: `rInvHomeo` as a `RelIso` from that order to its reverse
#check @ZeroParadox.sphere_exchange               -- Statement: EXCHANGE: in that order 0 is least and `∞` greatest, `0 ≠ ∞`, and `rInv` swaps them; two distinct points, not the coincidence witness
#check @ZeroParadox.sphere_polarity_swap          -- Statement: for every motion on the sphere, OVER raises in the order lifted along `sNorm ∘ rInv` iff it lowers in the order lifted along `sNorm`
-- Reading: two ways to change view: read the same point in the reverse order (ℤ_[2], `z2_two_views`),
-- or move the point by an order-reversing involution (the sphere, `rInv_reverses`).
#check @ZeroParadox.Motion.UpClosed               -- Statement: every value of UP at a point of `S` lies in `S`
#check @ZeroParadox.Motion.StepClosed             -- Statement: every step from a point of `S` lands in `S`
-- Statement: CONTROL: on `Bool` with UP the identity and the always-true step, `Set.univ` is closed
-- and `{false}` is not OVER-closed.
open ZeroParadox.Motion in
example : (ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => True)).Closed Set.univ ∧
    ¬ (ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => True)).StepClosed {false} :=
  ⟨⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩,
    fun h => absurd (h false rfl true trivial) (by simp)⟩
#check @ZeroParadox.Motion.restrict               -- Statement: the motion on the subtype of an UP-closed `S`; OVER is Mathlib's `Subrel`
#check @ZeroParadox.Motion.mem_restrict_up        -- Statement: UP of the restriction is UP of the motion
#check @ZeroParadox.Motion.restrict_isLanding_iff -- Statement: a landing of the restriction is a landing lying in `S`
#check @ZeroParadox.Motion.restrict_step_iff      -- Statement: a step of the restriction is a step of the motion
#check @ZeroParadox.Motion.restrict_step_complete -- Statement: if `S` is also OVER-closed, every step from a point of `S` is a step of the restriction
#check @ZeroParadox.Motion.restrictVal            -- Statement: the inclusion of `S` is a relation embedding of steps
#check @ZeroParadox.Motion.restrictVal_up         -- Statement: and UP commutes with it
#check @ZeroParadox.Motion.restrictInclusion      -- Statement: for `T ⊆ S`, `Set.inclusion` is a relation embedding of the restricted steps
#check @ZeroParadox.Motion.restrictInclusion_up   -- Statement: and UP commutes with it
#check @ZeroParadox.Motion.upClosed_Ici           -- Statement: in a preorder, if UP raises, `Set.Ici a` is UP-closed
#check @ZeroParadox.Motion.stepClosed_Ici         -- Statement: if OVER raises, `Set.Ici a` is OVER-closed
#check @ZeroParadox.Motion.restrict_stepRaises_Ici -- Statement: if OVER raises, OVER of the restriction to `Set.Ici a` raises
-- Statement: CONTROL: on ℕ, UP constant 0 is not UP-closed on `Set.Ici 1`.
example : ¬ (ZeroParadox.Motion.ofTotal (fun _ : ℕ => 0) (fun _ => rfl) (fun _ _ => False)).UpClosed
    (Set.Ici 1) :=
  fun h => absurd (h 1 (Set.mem_Ici.2 le_rfl) 0 (Part.mem_some _)) (by simp)
-- Statement: CONTROL: `∅` is UP-closed for every motion, so being a restriction is uninformative.
example {α : Type} (M : ZeroParadox.Motion α) : M.UpClosed ∅ := fun _ hx => hx.elim
-- Statement: CONTROL: the order trap at a least point needs OVER raising: `ofFun Nat.pred` restricted
-- to `Set.Ici 3` steps 4 into 3, the least point there.
example : ∃ h : (ZeroParadox.Motion.ofFun Nat.pred).UpClosed (Set.Ici 3),
    ((ZeroParadox.Motion.ofFun Nat.pred).restrict (Set.Ici 3) h).step ⟨4, by decide⟩
      ⟨3, Set.mem_Ici.2 le_rfl⟩ ∧ IsBot (⟨3, Set.mem_Ici.2 le_rfl⟩ : Set.Ici 3) ∧
      (⟨4, by decide⟩ : Set.Ici 3) ≠ ⟨3, Set.mem_Ici.2 le_rfl⟩ :=
  ⟨fun x hx y hy => (Part.mem_some_iff.1 hy) ▸ hx, show (3 : ℕ) = Nat.pred 4 from rfl,
   fun x => x.2, fun h => absurd (congrArg Subtype.val h) (show (4 : ℕ) ≠ 3 by decide)⟩
#check @ZeroParadox.ordinalView                   -- Statement: `ordinalSuccMotion` restricted to `Set.Ici` of the `n`-th corner iterate from 0
#check @ZeroParadox.ordinalView_bot_isLanding     -- Statement: ⊥ of view `n + 1` is a landing there
#check @ZeroParadox.ordinalView_zero_bot_not_isLanding -- Statement: ⊥ of view 0, which is 0, ⊥ of `Ordinal`, is not a landing there
#check @ZeroParadox.ordinalView_zero_least_landing -- Statement: every landing of view 0 is at or above ε₀
-- Statement: and ε₀ is a landing of view 0, so it is the least landing there.
example : (ZeroParadox.ordinalView.{0} 0).IsLanding ⟨Ordinal.epsilon 0, by simp⟩ := by
  rw [ZeroParadox.ordinalView, ZeroParadox.Motion.restrict_isLanding_iff]
  show _ ∈ Part.some _
  rw [Part.mem_some_iff]
  exact (Ordinal.nfp_eq_self (Ordinal.omega0_opow_epsilon 0)).symm
-- Statement: the corner composite sends ⊥ of view `n` to ⊥ of view `n + 1`.
example (n : ℕ) : ZeroParadox.ordinalCornerStep
      ((⊥ : Set.Ici (ZeroParadox.ordinalCornerStep^[n] (0 : Ordinal.{u}))) : Ordinal.{u}) =
    ((⊥ : Set.Ici (ZeroParadox.ordinalCornerStep^[n + 1] (0 : Ordinal.{u}))) : Ordinal.{u}) :=
  (Function.iterate_succ_apply' _ _ _).symm
-- Reading: ε₀ is ⊥ of view 1, `Set.Ici ε₀`, and in view 0 it is the least landing, not ⊥ (⊥ of view 0
-- is 0, `epsilon0_ne_bot`). That view `n + 1`'s ⊥ is the bottom the snap-arc returns to is a commitment;
-- `t_iz_limit_is_new_null` is the role half only.
#check @ZeroParadox.ordinalView_bot_noEntry       -- Statement: every step of view `n` into its ⊥ starts at its ⊥
#check @ZeroParadox.ordinalView_next_bot_noEntry  -- Statement: the `n + 1`-th iterate, as an element of `ordinalView n`'s carrier, is not its ⊥, and every step into it starts at it
-- Reading: so membership in the first trap set does not pick out ⊥ of a view: no ordinal steps to 0 or
-- to an ε-number (`not_step_into_ordinalCornerStep_iterate` and the `example` after it), and the set
-- holds them all.
#check @ZeroParadox.not_step_into_ordinalCornerStep_iterate -- Statement: no ordinal steps under `ordinalSuccMotion` to a corner iterate from 0
-- Statement: nor to any ε-number `Ordinal.epsilon o`.
example (o a : Ordinal.{u}) : ¬ ZeroParadox.ordinalSuccMotion.step a (Ordinal.epsilon o) := by
  intro h
  have h' : Ordinal.epsilon o = Order.succ a := h
  have hf := Ordinal.omega0_opow_epsilon o
  rw [h'] at hf
  exact ZeroParadox.omega0_opow_succ_ne a hf
#check @ZeroParadox.ordinalView_bot_leavesAt      -- Statement: ⊥ of view `n` steps elsewhere, to its successor
#check @ZeroParadox.ordinalViewInclusion          -- Statement: view `n + 1`'s steps embed in view `n`'s by `Set.inclusion`
#check @ZeroParadox.ordinalViewInclusion_up       -- Statement: and UP commutes with that embedding
#check @ZeroParadox.ordinalViewInclusion_bot_ne   -- Statement: the embedding does not send ⊥ of view `n + 1` to ⊥ of view `n`
-- Statement: on `Option σ` with OVER `Option.map g` (UP the identity), `none` is in both trap sets with
-- no order used; for `g` with `x ≤ g x`, OVER raises in the `WithBot` order and in the `WithTop` order,
-- and the `WithBot` order gives the first set's membership of `none`, the `WithTop` order the second's.
example {σ : Type} [PartialOrder σ] (g : σ → σ) (hg : ∀ x, x ≤ g x) :
    let M := ZeroParadox.Motion.ofTotal (id : Option σ → Option σ) (fun _ => rfl)
                (fun a b => b = Option.map g a)
    ((∀ a, M.step a none → a = none) ∧ (∀ b, M.step none b → b = none)) ∧
    (@ZeroParadox.Motion.StepRaises (WithBot σ) M _ ∧ @ZeroParadox.Motion.StepRaises (WithTop σ) M _) ∧
    (∀ a : WithBot σ, M.step a (⊥ : WithBot σ) → a = ⊥) ∧
      (∀ b : WithTop σ, M.step (⊤ : WithTop σ) b → b = ⊤) := by
  intro M
  have hb : @ZeroParadox.Motion.StepRaises (WithBot σ) M _ := by
    rintro a b rfl
    rcases a with _ | x
    · exact le_rfl
    · exact WithBot.coe_le_coe.2 (hg x)
  have ht : @ZeroParadox.Motion.StepRaises (WithTop σ) M _ := by
    rintro a b rfl
    rcases a with _ | x
    · exact le_rfl
    · exact WithTop.coe_le_coe.2 (hg x)
  refine ⟨⟨fun a ha => ?_, fun _ hb => hb⟩, ⟨hb, ht⟩, ZeroParadox.Motion.eq_bot_of_step_to_bot hb,
    ZeroParadox.Motion.eq_bot_of_step_from_bot (α := (WithTop σ)ᵒᵈ) (M := M) ht⟩
  change none = Option.map g a at ha
  rcases a with _ | x
  · rfl
  · exact nomatch ha
-- Statement: CONTROL: with `g = succ` on ℕ, OVER lowers in neither order, so neither order's route
-- reaches the other membership.
example : let M := ZeroParadox.Motion.ofTotal (id : Option ℕ → Option ℕ) (fun _ => rfl)
                (fun a b => b = Option.map Nat.succ a)
    ¬ @ZeroParadox.Motion.StepLowers (WithBot ℕ) M _ ∧ ¬ @ZeroParadox.Motion.StepLowers (WithTop ℕ) M _ :=
  ⟨fun h => absurd (WithBot.coe_le_coe.1 (h (some 0) (some 1) rfl)) (by decide),
   fun h => absurd (WithTop.coe_le_coe.1 (h (some 0) (some 1) rfl)) (by decide)⟩
-- Statement: CONTROL, a motion moving `none`: OVER `none ↦ some 0`, `some n ↦ some (n + 1)` raises in
-- the `WithBot` order and neither raises nor lowers in the `WithTop` order; `none` is in the first set
-- and not in the second.
example : let M := ZeroParadox.Motion.ofTotal (id : Option ℕ → Option ℕ) (fun _ => rfl)
                (fun a b => b = some (a.elim 0 Nat.succ))
    @ZeroParadox.Motion.StepRaises (WithBot ℕ) M _ ∧ ¬ @ZeroParadox.Motion.StepRaises (WithTop ℕ) M _ ∧
      ¬ @ZeroParadox.Motion.StepLowers (WithTop ℕ) M _ ∧
      (∀ a, M.step a none → a = none) ∧ ¬ (∀ b, M.step none b → b = none) := by
  intro M
  refine ⟨?_, fun h => absurd (h none (some 0) rfl) (WithTop.not_top_le_coe 0),
    fun h => absurd (WithTop.coe_le_coe.1 (h (some 0) (some 1) rfl)) (by decide), fun a ha => ?_,
    fun h => absurd (h (some 0) rfl) (by decide)⟩
  · rintro a b rfl
    rcases a with _ | n
    · exact bot_le
    · exact WithBot.coe_le_coe.2 (Nat.le_succ n)
  · change none = some _ at ha; exact nomatch ha
-- Reading: `UpOrthogonal` takes an inner product as its argument where `UpRaises` takes an order (`ZeroParadox/State/DieProjection.lean`).
#check @ZeroParadox.Motion.UpOrthogonal          -- Statement: PREMISE, every displacement `x - y`, `y ∈ up x`, is orthogonal to every landing
#check @ZeroParadox.Motion.upOrthogonal_ofStarProjection -- Statement: member: the orthogonal projection onto `K`, whose landings are `K` (`isLanding_ofStarProjection_iff`)
#check @ZeroParadox.Motion.starProjection_eq_of_upOrthogonal -- Statement: with `UpOrthogonal` and landings exactly `K`, every value of `up x` is `K.starProjection x`
#check @ZeroParadox.landings_not_determine_up    -- Statement: CONTROL: an oblique and the orthogonal projection onto one line in ℝ²: same landings and OVER, both total, different motions, only the orthogonal one in `UpOrthogonal`
#check @ZeroParadox.obliqueOrthoIso              -- Statement: a `Motion.StrictIso` between those two motions
#check @ZeroParadox.obliqueOrthoIso_not_norm_preserving -- Statement: its map does not preserve the norm
#check @ZeroParadox.upOrthogonal_not_iso_invariant -- Statement: `UpOrthogonal` is not invariant under `Motion.StrictIso`
#check @ZeroParadox.Motion.up_eq_starProjection_of_upOrthogonal -- Statement: with `UpOrthogonal`, landings exactly `K` and UP total, `up x = Part.some (K.starProjection x)`
#check @ZeroParadox.upOrthogonal_values_not_domain -- Statement: CONTROL: UP the identity on the line only: same landings and OVER as `orthoLineMotion`, both in `UpOrthogonal`, not total, a different motion
#check @ZeroParadox.Motion.upOrthogonal_of_isometric_iso -- Statement: a `Motion.StrictIso` whose map preserves the real inner product carries `UpOrthogonal`
-- Reading: the collapse by the kernel of UP, Tim's simplification action (`ZeroParadox/Die.lean` § XXI).
#check @ZeroParadox.Motion.upCompat_ker_up       -- Statement: the kernel of `r` is UP-compatible for `ofTotal r hr st`
#check @ZeroParadox.Motion.collapse_all_landings -- Statement: in `quotUp` of `ofTotal r hr st` by the kernel of `r`, every class is a landing
#check @ZeroParadox.Motion.collapseEquiv         -- Statement: the classes of the kernel of `r` are in bijection with the fixed points of `r`
#check @ZeroParadox.Motion.collapseEquiv_mk      -- Statement: `collapseEquiv` sends the class of `a` to `r a`
#check @ZeroParadox.orthoCollapseEquiv           -- Statement: the classes of the kernel of `K.starProjection` are in bijection with `K`
#check @ZeroParadox.ortho_classes                -- Statement: `x`, `y` share a class of the kernel of `K.starProjection` iff `x - y ∈ Kᗮ`; both directions
#check @ZeroParadox.obliqueCollapseEquiv         -- Statement: CONTROL: the classes of the kernel of `obliqueProj` are in bijection with `planeLine`
#check @ZeroParadox.collapses_differ             -- Statement: `planeE1`, `-planeE0` share a class of the kernel of `obliqueProj`, not of `planeLine.starProjection`
#check @ZeroParadox.qubitMeasure                 -- Statement: measurement on ℂ² as a real inner-product space: UP the orthogonal projection onto `K`, OVER empty (`ZeroParadox/State/QubitDie.lean`)
#check @ZeroParadox.upOrthogonal_qubitMeasure    -- Statement: member: every `qubitMeasure K`, whose landings are `K` (`isLanding_qubitMeasure_iff`)
#check @ZeroParadox.bitFlipIso                   -- Statement: σ_x as a `Motion.StrictIso` from measure-`|0⟩` to measure-`|1⟩`
-- Statement: CONTROL: the identity map is no strict map from measure-`|0⟩` to measure-`|1⟩`.
open ZeroParadox ZeroParadox.Motion in
example : ¬ ∃ φ : Hom (qubitMeasure qubitLine0) (qubitMeasure qubitLine1), ∀ x, φ.toFun x = x := by
  rintro ⟨φ, hφ⟩
  have hf : φ.toFun = id := funext hφ
  have h := φ.map_up qubitKet0
  rw [hf] at h
  have hl0 : qubitLine0.starProjection qubitKet0 = qubitKet0 := by
    rw [Submodule.starProjection_eq_self_iff, qubitLine0, Submodule.restrictScalars_mem]
    exact Submodule.mem_span_singleton_self _
  have h1 : qubitKet0 ∈ (qubitMeasure qubitLine1).up qubitKet0 := by
    have hm : qubitKet0 ∈ ((qubitMeasure qubitLine0).up qubitKet0).map id := by
      show qubitKet0 ∈ (Part.some (qubitLine0.starProjection qubitKet0)).map id
      rw [Part.map_some, hl0]; exact Part.mem_some _
    rw [← h] at hm
    exact hm
  have h2 : (qubitMeasure qubitLine1).IsLanding qubitKet0 := (qubitMeasure qubitLine1).up_idem _ _ h1
  rw [isLanding_qubitMeasure_iff, qubitLine1, Submodule.restrictScalars_mem,
    Submodule.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  have := congrArg (fun v : Qubit => v 0) hc
  simp [qubitKet0, qubitKet1] at this
#check @ZeroParadox.upOrthogonal_qubitMeasure_line1_of_bitFlip -- Statement: the test carried by `bitFlipIso`
#check @ZeroParadox.qubit_poles_flip_eq_perp     -- Statement: the orthocomplement of the line through `|0⟩` is the line through `|1⟩`
#check @ZeroParadox.qubit_poles_flip_eq_perp'    -- Statement: the orthocomplement of the line through `|1⟩` is the line through `|0⟩`
#check @ZeroParadox.qubit_flip_fixes_plus        -- Statement: σ_x fixes `|0⟩ + |1⟩`
#check @ZeroParadox.qubit_perp_moves_plus        -- Statement: `|0⟩ + |1⟩` is not in the orthocomplement of its own line
#check @ZeroParadox.qubit_flip_perp_agree_at_poles -- Statement: on complex lines, σ_x-image equals orthocomplement at `|0⟩` and `|1⟩`; at `|0⟩ + |1⟩` σ_x fixes the line and the orthocomplement differs from it
#check @ZeroParadox.interference_separation      -- Statement: real Hadamard against `coinStep`: same one-step Born weights from `ket0R`, two steps give `ket0R` against outcome-1 mass `1/2` (`ZeroParadox/State/QubitInterference.lean`)
#check @ZeroParadox.fullMix_transferMatrix_eq_coinStep -- Statement: `coinStep` is the transfer matrix `P fullMix`
#check @ZeroParadox.orthostochastic_mem_doublyStochastic -- Statement: the entrywise square of a real orthogonal matrix is doubly stochastic
#check @ZeroParadox.hadamard_exchanges_lines     -- Statement: INVERSION: the involution `hadamard` exchanges the lines through `ket0R` and `ketPlusR`, and conjugates `proj0R` and `coinStep` into each other
#check @ZeroParadox.Motion.reverse_ofFun_eq_ofFun_iff -- Statement: the reverse of `ofFun g` is `ofFun h` iff `h` is a two-sided inverse of `g` (`ZeroParadox/State/QubitMotion.lean`)
#check @ZeroParadox.Motion.reverse_ofFun_eq_self_iff -- Statement: `ofFun g` equals its reverse iff `g` is an involution
#check @ZeroParadox.reverse_ofFun_mulVec_orthogonal -- Statement: for orthogonal `A`, the reverse of `ofFun (A *ᵥ ·)` is `ofFun (Aᵀ *ᵥ ·)`
#check @ZeroParadox.orthogonal_reversible_iff    -- Statement: for orthogonal `A`: `DetailedBalance A` at weight `1` iff `Aᵀ = A` iff `A * A = 1` iff `ofFun (A *ᵥ ·)` equals its reverse
#check @ZeroParadox.hadamardMotion_reverse       -- Statement: `ofFun (hadamard *ᵥ ·)` equals its reverse, and `DetailedBalance hadamard` holds at weight `1`
#check @ZeroParadox.quarterTurn_separates        -- Statement: CONTROL: the quarter turn is orthogonal, its reverse motion is its transpose's motion, it is not symmetric, its motion differs from its reverse, no positive weight gives `DetailedBalance`
#check @ZeroParadox.quarterTurn_detailedBalance_iff -- Statement: `DetailedBalance quarterTurn π` iff `π 1 = -π 0`
#check @ZeroParadox.quarterTurn_entrywise_sq     -- Statement: the quarter turn and its transpose have the same entrywise square, the swap matrix, which meets `DetailedBalance` at weight `1`
#check @ZeroParadox.up_orthogonal_eq_one         -- Statement: a motion whose total UP is `x ↦ A *ᵥ x` with `A` orthogonal has `A = 1`
#check @ZeroParadox.hadamard_not_up              -- Statement: no motion has total UP `x ↦ hadamard *ᵥ x`
#check @ZeroParadox.corner_proj0HadamardMotion   -- Statement: with UP `proj0R` and OVER `hadamard`, the corner fires from `ket0R`, landing at a point of squared norm `coinStep 0 0`
#check @ZeroParadox.not_corner_hadamardMotion    -- Statement: CONTROL: with UP the identity and OVER `hadamard`, the corner does not fire
#check @ZeroParadox.born_at_corner               -- Statement: UP by `proj0R` or `proj1R` after `A` from a basis vector has squared norm the matching entry of `A.map (· ^ 2)`
#check @ZeroParadox.rotationMatrix_eq_planeConformalMatrix -- Statement: `rotationMatrix θ` is the matrix of Mathlib's `planeConformalMatrix (cos θ) (sin θ)` (`ZeroParadox/State/QubitSign.lean`)
#check @ZeroParadox.toMatrix_rotation_circleExp  -- Statement: `rotationMatrix θ` is the matrix of Mathlib's `rotation (Circle.exp θ)` in `Complex.basisOneI`
#check @ZeroParadox.rotationMatrix_add           -- Statement: `rotationMatrix (θ + φ) = rotationMatrix θ * rotationMatrix φ`
#check @ZeroParadox.rotationMatrix_pi            -- Statement: `rotationMatrix π = -1`
#check @ZeroParadox.rotationMatrix_add_pi_div_two -- Statement: `rotationMatrix (θ + π / 2) = rotationMatrix θ * quarterTurn`
#check @ZeroParadox.rotationMatrix_nat_mul_pi_div_two -- Statement: `rotationMatrix (n * (π / 2)) = quarterTurn ^ n`
#check @ZeroParadox.hadamard_eq_rotationMatrix_mul_pauliZR -- Statement: `hadamard = rotationMatrix (π / 4) * pauliZR = pauliZR * rotationMatrix (-(π / 4))`
#check @ZeroParadox.hadamard_ne_rotationMatrix   -- Statement: `hadamard` has determinant `-1` and equals no `rotationMatrix θ`
#check @ZeroParadox.rot4_two_steps_neg_of_intertwines -- Statement: a map `c` with `c (rot4 x) = quarterTurn *ᵥ c x` has `c (rot4 (rot4 x)) = -c x`
#check @ZeroParadox.rot4PlaneChart_two_steps     -- Statement: `rot4PlaneChart (rot4 (rot4 x)) = -rot4PlaneChart x`
#check @ZeroParadox.rot4ZeroChart_no_intertwiner -- Statement: CONTROL: no matrix intertwines `rot4` through `rot4ZeroChart`
#check @ZeroParadox.rot4_parityChart             -- Statement: CONTROL: through `rot4ParityChart`, `rot4` is the swap matrix and two steps return the same vector
#check @ZeroParadox.boolSwap_chart_eq_zero_of_mul_self_eq_neg_one -- Statement: CONTROL: a map intertwining the swap of `Bool` with a matrix squaring to `-1` is `0`
#check @ZeroParadox.halfTurn_entrywise_sq        -- Statement: CONTROL: the entrywise square of `quarterTurn * quarterTurn` is `1`
#check @ZeroParadox.rotationMatrix_pi_mulVec     -- Statement: `rotationMatrix π *ᵥ v = -v` for every `v` (`ZeroParadox/State/QubitSign.lean` § IV)
#check @ZeroParadox.axisEmbed_neg                -- Statement: `axisEmbed (-n) = rotationMatrix π *ᵥ axisEmbed n`, where `axisEmbed n = (n, 0)`
#check @ZeroParadox.axisEmbed_neg_reflection     -- Statement: `axisEmbed (-n) = axisReflection *ᵥ axisEmbed n`, where `axisReflection = [[-1, 0], [0, 1]] = -pauliZR`
#check @ZeroParadox.axisReflection_not_rotation  -- Statement: CONTROL: `axisReflection` has determinant `-1` and equals no `rotationMatrix θ`
#check @ZeroParadox.halfTurn_axisReflection_off_axis -- Statement: CONTROL: on `(0, 1)` the half turn gives `(0, -1)` and `axisReflection` gives `(0, 1)`
#check @ZeroParadox.quarterTurn_leaves_axis      -- Statement: CONTROL: `quarterTurn *ᵥ axisEmbed 1 = (0, 1)`, which no `axisEmbed n` equals
#check @ZeroParadox.rotationMatrix_preserves_axis_iff -- Statement: `rotationMatrix θ` sends `(1, 0)` into the first axis iff it is `1` or `-1`; both directions
#check @ZeroParadox.chsh_abs_le_two_of_sq_eq_one -- Statement: for reals squaring to `1`, the CHSH combination has absolute value at most `2` (Mathlib `CHSH_inequality_of_comm`; `ZeroParadox/State/QubitCHSH.lean`)
#check @ZeroParadox.chsh_integral_abs_le_two     -- Statement: under a probability measure, the integral of the CHSH combination of four `±1`-valued functions has absolute value at most `2`
#check @ZeroParadox.sgnCoord_chsh_integral       -- Statement: under `trials p hp`, the integral of the CHSH combination of four `sgnCoord`s has absolute value at most `2`
#check @ZeroParadox.chsh_isCHSHTuple             -- Statement: `pauliZR ⊗ₖ 1`, `pauliXR ⊗ₖ 1`, `1 ⊗ₖ hadamard`, `1 ⊗ₖ hadamardMinusR` form an `IsCHSHTuple` in real `4 × 4` matrices
#check @ZeroParadox.chsh_tsirelson               -- Statement: in the Loewner order, `chshOp ≤ √2 ^ 3 • 1` (Mathlib `tsirelson_inequality`)
#check @ZeroParadox.chshOp_mulVec_bellVecR       -- Statement: `chshOp *ᵥ bellVecR = (2 * √2) • bellVecR`
#check @ZeroParadox.chshOp_not_le_two            -- Statement: in the Loewner order, `¬ chshOp ≤ 2`
#check @ZeroParadox.chshOp_ket00R                -- Statement: CONTROL: `ket00R ⬝ᵥ (chshOp *ᵥ ket00R) = √2` with `ket00R ⬝ᵥ ket00R = 1`
#check @ZeroParadox.chshOp_product_le            -- Statement: CONTROL: at every `x = fun p => u p.1 * v p.2`, `x ⬝ᵥ (chshOp *ᵥ x) ≤ √2 * (x ⬝ᵥ x)`
#check @ZeroParadox.qubitPairEquiv_tmul          -- Statement: `qubitPairEquiv (u ⊗ₜ v) = fun p => u p.1 * v p.2`
#check @ZeroParadox.bellVecR_not_pure_tensor     -- Statement: no `u ⊗ₜ v` is sent to `bellVecR` by `qubitPairEquiv`; `ket0R ⊗ₜ ket0R` is sent to `ket00R`
#check @ZeroParadox.finrank_qubit_three          -- Statement: three copies of `Fin 2 → ℝ`: Cartesian product `finrank` `6`, tensor product `8`
#check @ZeroParadox.finrank_qubit_pi_lt_piTensor -- Statement: for `3 ≤ n`, `finrank ℝ (Fin n → Fin 2 → ℝ)` is below the `finrank` of the `PiTensorProduct` of `n` copies (values `2 * n`, `2 ^ n`: `finrank_qubit_pi`, `finrank_qubit_piTensor`)
#check @ZeroParadox.phaseZ_shiftX                -- Statement: `phaseZ S (shiftX T f) = (-1) ^ |S ∩ T| • shiftX T (phaseZ S f)` on real functions of depth-`n` words (`ZeroParadox/State/QubitMerminSquare.lean`)
#check @ZeroParadox.phaseZ_shiftX_ne             -- Statement: CONTROL: at one level with `S = T = {0}`, `phaseZ` and `shiftX` do not commute
#check @ZeroParadox.weyl_eigen                   -- Statement: for `φ ∘ σ = λ · φ`, `(φ · f) ∘ σ = λ · (φ · (f ∘ σ))` (`ZeroParadox/Multihomed/WeylTwist.lean`)
#check @ZeroParadox.phaseZ_shiftX_via_weyl       -- Statement: `phaseZ_shiftX` re-derived from `weyl_addChar` at the Walsh character `walshChar`
#check @ZeroParadox.dTwist_conj_mul_via_weyl     -- Statement: `dTwist_conj_mul` re-derived from `weyl_char` on `ℚ_[2]ˣ`, `z = 0` of `ℚ_[2]` separately
#check @ZeroParadox.bendTwist_conj_via_weyl      -- Statement: `bendTwist_conj` re-derived from `weyl_char` on `ℂˣ`, `z = 0` of `ℂ` separately
#check @ZeroParadox.bendFive_conj_via_weyl       -- Statement: `bendFive_conj` on `ℂˣ` from `weyl_eigen` at `σ = (ζ * ·)`, `λ = ζ`
#check @ZeroParadox.bendFive_conj_via_weylChar   -- Statement: `bendFive_conj` on all of `ℂ` from `weyl_char` at the identity character, sector multiplier as `f`
#check @ZeroParadox.dTwist_conj_mul_of_ne_zero   -- Statement: `dTwist_conj_mul` for every `c`, `z` of `ℚ_[2]`, given only `u ≠ 0`
#check @ZeroParadox.dTwist_conj_mul_fails_zero   -- Statement: CONTROL: at `u = 0`, `c = 2`, `z = 1/2` that identity fails
#check @ZeroParadox.bendTwist_conj_all           -- Statement: `bendTwist_conj` for every `c` of `ℂ`, `c = 0` included
#check @ZeroParadox.bendSectorMult_not_char      -- Statement: CONTROL: the multiplier `z ↦ ζ ^ bendSector z` is not a character of `ℂˣ`
#check @ZeroParadox.dTwistMult_not_eigen_zero    -- Statement: CONTROL: at `0` of `ℚ_[2]`, `z ↦ 3 ^ v(z)` fails the eigen-equation along `z ↦ 2 z`
#check @ZeroParadox.bendTwistMult_not_eigen_zero -- Statement: CONTROL: at `0` of `ℂ`, `z ↦ exp (i π log ‖z‖)` fails the eigen-equation along `z ↦ e z`
#check @ZeroParadox.control_indicator            -- Statement: CONTROL: for the indicator of `0` on `ZMod 3`, no `l : ℤ` satisfies `weyl_eigen`'s conclusion along `1 + ·`
#check @ZeroParadox.pauliZR_mul_pauliXR          -- Statement: `pauliZR * pauliXR = -(pauliXR * pauliZR)`
#check @ZeroParadox.pm_row_comm                  -- Statement: the cells of each row of the Peres–Mermin square `pm` commute pairwise
#check @ZeroParadox.pm_col_comm                  -- Statement: the cells of each column of `pm` commute pairwise
#check @ZeroParadox.pm_row_prod                  -- Statement: every row of `pm` multiplies to `1`
#check @ZeroParadox.pm_col_prod                  -- Statement: the columns of `pm` multiply to `1, 1, -1`
#check @ZeroParadox.grid_col_eq_one              -- Statement: in a commutative monoid, a `3 × 3` grid with rows multiplying to `1` and columns to `1, 1, c` has `c = 1`
#check @ZeroParadox.pm_no_noncontextual          -- Statement: no real assignment to the cells of `pm` respects every row and column product identity
#check @ZeroParadox.diagonal_grid_assignment     -- Statement: CONTROL: for a grid `d` of diagonal real matrices on a finite index and any index `ω` (so the index is nonempty), the assignment `d i j ω` respects every row and column product identity
#check @ZeroParadox.signDie                     -- Statement: the die on ℝ with UP `Real.sign` (idempotent: `real_sign_idem`) and OVER `st` (`ZeroParadox/State/FermiStepDie.lean`)
#check @ZeroParadox.isLanding_signDie_iff        -- Statement: its landings are exactly `-1`, `0`, `1`; both directions
#check @ZeroParadox.sigmoid_cold_limit_is_sign   -- Statement: `Real.sigmoid (β * x) → (Real.sign x + 1) / 2` as `β → ∞`, at every `x`
#check @ZeroParadox.signDieMirrorAuto            -- Statement: with OVER `≠`, negation is a strict self-isomorphism of `signDie`
#check @ZeroParadox.signDieMirrorReverse         -- Statement: with OVER `<`, negation is a strict isomorphism onto `Motion.reverse`
#check @ZeroParadox.signDie_mirror_not_self_hom  -- Statement: CONTROL: with OVER `<`, no strict self-map of `signDie` has negation as its map
-- Statement: CONTROL: with OVER `≠` and UP the constant `1` on ℝ, which is not odd, no strict
-- self-map has negation as its map.
open ZeroParadox.Motion in
example : ¬ ∃ φ : Hom (ofTotal (fun _ : ℝ => (1 : ℝ)) (fun _ => rfl) (· ≠ ·))
      (ofTotal (fun _ : ℝ => (1 : ℝ)) (fun _ => rfl) (· ≠ ·)), ∀ x, φ.toFun x = -x := by
  rintro ⟨φ, hφ⟩
  have hf : φ.toFun = fun x => -x := funext hφ
  have h := φ.map_up 0
  rw [hf] at h
  have h2 : Part.some (1 : ℝ) = Part.some (-1) := h
  have h3 : (1 : ℝ) = -1 := Part.some_injective h2
  norm_num at h3
#check @ZeroParadox.signDie_mirror_on_landings   -- Statement: negation fixes `0`, swaps `-1` and `1`, and fixes no other real

/-! ### § XIX. Two points and their views: the four corners, the tower span, the ends of a view -/
#check @ZeroParadox.Pole.cornerZero_cells        -- Statement: the cells of `ofFun cornerZero` at `zero` and `infty`: trap sets, fan-in, arrival
#check @ZeroParadox.Pole.cornerInfty_cells       -- Statement: the same cells with `zero` and `infty` exchanged
#check @ZeroParadox.Pole.cornerId_cells          -- Statement: in `ofFun cornerId` every point steps to itself only and is in both trap sets
#check @ZeroParadox.Pole.swap_cells              -- Statement: in `ofFun swap` every point steps elsewhere and neither trap set has a member
#check @ZeroParadox.Pole.eq_of_selfOnlyAt_iff    -- Statement: on `Pole`, two self-maps with the same points stepping to themselves only are equal
#check @ZeroParadox.Pole.corner_of_selfOnlyAt    -- Statement: that set names the corner
-- Statement: CONTROL, the classification is a two-point fact: on `Fin 3`, `i ↦ i + 1` and `i ↦ i + 2`
-- differ, and in both motions every point steps elsewhere, no point has fan-in, and every point
-- arrives at every point.
example : (fun i : Fin 3 => i + 1) ≠ (fun i => i + 2) ∧
    (∀ y : Fin 3, (ZeroParadox.Motion.ofFun (fun i : Fin 3 => i + 1)).LeavesAt y ∧
      (ZeroParadox.Motion.ofFun (fun i : Fin 3 => i + 2)).LeavesAt y) ∧
    (∀ y : Fin 3, ¬ (ZeroParadox.Motion.ofFun (fun i : Fin 3 => i + 1)).FanIn y ∧
      ¬ (ZeroParadox.Motion.ofFun (fun i : Fin 3 => i + 2)).FanIn y) ∧
    (∀ x y : Fin 3, (ZeroParadox.Motion.ofFun (fun i : Fin 3 => i + 1)).Arrives y x ∧
      (ZeroParadox.Motion.ofFun (fun i : Fin 3 => i + 2)).Arrives y x) := by
  have i1 : Function.Injective (fun i : Fin 3 => i + 1) := fun a b h => by simpa using h
  have i2 : Function.Injective (fun i : Fin 3 => i + 2) := fun a b h => by simpa using h
  refine ⟨fun h => absurd (congrFun h 0) (by decide), fun y => ⟨?_, ?_⟩,
    fun y => ⟨ZeroParadox.Motion.not_fanIn_of_injective _ i1 (fun _ _ => Iff.rfl) y,
      ZeroParadox.Motion.not_fanIn_of_injective _ i2 (fun _ _ => Iff.rfl) y⟩, fun x y => ⟨?_, ?_⟩⟩
  · rw [ZeroParadox.Motion.leavesAt_ofFun_iff]; revert y; decide
  · rw [ZeroParadox.Motion.leavesAt_ofFun_iff]; revert y; decide
  · rw [ZeroParadox.Motion.arrives_ofFun_iff]
    have : ∀ x y : Fin 3, ∃ n : Fin 3, (fun i : Fin 3 => i + 1)^[n] x = y := by decide
    obtain ⟨n, hn⟩ := this x y
    exact ⟨n, hn⟩
  · rw [ZeroParadox.Motion.arrives_ofFun_iff]
    have : ∀ x y : Fin 3, ∃ n : Fin 3, (fun i : Fin 3 => i + 2)^[n] x = y := by decide
    obtain ⟨n, hn⟩ := this x y
    exact ⟨n, hn⟩
#check @ZeroParadox.Pole.swap_conj               -- Statement: conjugating by `swap` exchanges the two collapses and keeps `cornerId` and `swap`
#check @ZeroParadox.Pole.zeroInftyIso            -- Statement: `swap` is a relation isomorphism from the steps of `ofFun cornerZero` to those of `ofFun cornerInfty`
#check @ZeroParadox.Motion.fixed_iff_of_relIso   -- Statement: a relation isomorphism of function motions carries fixed points to fixed points, both directions
#check @ZeroParadox.Pole.three_classes           -- Statement: the motions `ofFun f` on `Pole` fall in three isomorphism classes, `cornerId`, `swap`, `cornerZero`
-- Reading: EXCHANGE, not coincidence: `zeroInftyIso` carries the distinct collapse targets `zero` and
-- `infty` onto each other, as `rInv_swaps` exchanges 0 and ∞; the coincidence witness of the pole
-- stays `infinitude_forces_infinite_complexity` (`ZeroParadox/BottomCannotBe.lean` § INVERSION).
#check @ZeroParadox.Pole.dnegLayer              -- Statement: `zero ↦ ¬¬P`, `infty ↦ ¬¬¬P`
#check @ZeroParadox.Pole.not_dnegLayer_iff      -- Statement: negating `dnegLayer P q` gives `dnegLayer P (swap q)`
#check @ZeroParadox.Pole.dnegLayer_injective_exclusive -- Statement: `¬¬P ≠ ¬¬¬P`, and the two do not both hold
#check @ZeroParadox.Pole.not_dnegLayer_conj     -- Statement: conjugating a map of the layer by negation is conjugating the corner by `swap`
#check @ZeroParadox.Pole.not_not_dnegLayer_iff  -- Statement: on the layer, negation twice is equivalent to the identity
-- Reading: EXCHANGE, as `zeroInftyIso`: negation carries the distinct `¬¬P` and `¬¬¬P` onto each
-- other, on the two-element regular layer only; on `Prop`, `P ↦ ¬¬P` is one-way (`dnegNucleus`),
-- so this is `swap`'s shape at another level, never an identity.
#check @ZeroParadox.Pole.corner_polarity        -- Statement: under `poleView`, `cornerZero` lowers, `cornerInfty` raises, `cornerId` does both, `swap` neither
#check @ZeroParadox.Pole.pole_polarity_swap      -- Statement: for every motion on `Pole`, raising under `poleViewSwap` is lowering under `poleView`
#check @ZeroParadox.Pole.eq_cornerId_of_monotone_bijective -- Statement: a bijection of `Pole` monotone for `poleView` is `cornerId`
#check @ZeroParadox.Pole.eq_swap_of_antitone_bijective -- Statement: a bijection of `Pole` antitone for `poleView` is `swap`; CONTROL in the home file: both collapses are monotone and antitone
#check @ZeroParadox.Pole.toBelnap_corners        -- Statement: by the points each fixes, `cornerZero ↦ t`, `cornerInfty ↦ f`, `cornerId ↦ b` (both), `swap ↦ n` (neither) of `BelnapFour`
#check @ZeroParadox.Pole.belnapEquiv             -- Statement: that map is an equivalence `(Pole → Pole) ≃ BelnapFour`
#check @ZeroParadox.Pole.klLE_toBelnap_iff       -- Statement: the knowledge order between values is inclusion of the sets of fixed points
#check @ZeroParadox.BelnapFour.klLE_extremes     -- Statement: `n` is least and `b` greatest in the knowledge order
#check @ZeroParadox.Pole.trLE_toBelnap_iff       -- Statement: the truth order: fixing `zero` passes up, fixing `infty` passes down
#check @ZeroParadox.Pole.toBelnap_swap_conj      -- Statement: conjugating by `swap` is Belnap negation, which fixes exactly `b` and `n` (`neg_fixed_iff`)
#check @ZeroParadox.Pole.fixedSet_surj_iff_em    -- Statement: every `Prop`-valued predicate on `Pole` is some corner's fixed-point predicate iff excluded middle (no axioms)
#check @ZeroParadox.fixedSet_surj_imp_em        -- Statement: its forward direction on any inhabited type with decidable equality (no axioms)
-- Reading (cited, not claimed): the encoding is `BelnapFour.toBoolPair` of google-deepmind/formal-papers
-- (`PaperLib/Order/Lattice/BelnapBilattice.lean`, commit `73c76b4`), whose `isKleeneFixedPoint_iff` is
-- the formal counterpart of `neg_fixed_iff`; the negation table is Omori and Wansing, "40 years of FDE:
-- An Introductory Overview", Studia Logica 105 (2017) 1021-1049, § 2.1, pp. 1022-1023, and Cantú and
-- Figallo, arXiv:2304.11626, Remark 3.1, p. 6. The four corners are the four unary truth functions of `Bool`.
-- Reading: `fixedSet_surj_iff_em` has the Brouwerian shape, every subset of a two-point set
-- decidable iff excluded middle, quantified over `Prop`, the contrast § XIII draws with Diener § 0.3.
#check @ZeroParadox.pole_corner_kolmogorov        -- Statement: letterwise on bit strings, every corner's plain complexity bound runs forward; the bound back holds iff the corner is bijective (`ZeroParadox/Computability/IterateComplexity.lean` § IV)
#check @ZeroParadox.towerToZp2Hom                -- Statement: `cnfToZp2` maps the steps of `ofFun omegaPowNote` on `NONote` to those of `ofFun towerImageStep` on ℤ_[2]
#check @ZeroParadox.towerToOrdHom                -- Statement: `NONote.repr` maps the same steps to those of `ofFun (ω^·)` on `Ordinal`
#check @ZeroParadox.towerNONote_orbits           -- Statement: the `n`-th stage maps to `towerImageStep^[n] 0` and to `fundamentalSeq n`
#check @ZeroParadox.isEmpty_relHom_omegaPow_towerImageStep -- Statement: no relation homomorphism from the steps of `ofFun (ω^·)` on `Ordinal` to those of `ofFun towerImageStep`
-- Reading: a span `Ordinal ← NONote → ℤ_[2]`, two maps out of one motion; no map of motions runs from
-- `ofFun (ω^·)` on `Ordinal` to `ofFun towerImageStep` on the 2-adic side, and no equation between
-- ε₀ and ℤ_[2]'s 0 is stated.
#check @ZeroParadox.tower_polarity               -- Statement: stage to stage, the ordinal value and the image's valuation rise; the image's norm rises and its `q2Val` falls at stage 0, the reverse from stage 1
#check @ZeroParadox.towerImageStep_no_polarity_norm_q2Val -- Statement: under the norm view and under the `q2Val` view the image step neither raises nor lowers
#check @ZeroParadox.towerImageStep_nonzero_polarity -- Statement: on the nonzero points it lowers by norm and raises by `q2Val`
-- Reading: DRIFT. Mathlib's valuation view raises at every stage, as the ordinal does; the norm and
-- `q2Val` views, each the other reversed, change polarity at the seed.
-- Statement: CONTROL: the valuation view is not the norm view reversed: it fails at `0`, `1`.
example : ¬ ∀ x y : ℤ_[2], (x.valuation ≤ y.valuation ↔ ‖y‖ ≤ ‖x‖) := by
  intro h
  have := (h 0 1).1 (by simp)
  norm_num at this
-- Statement: CONTROL: doubling fixes ℤ_[2]'s 0 and the image step does not.
example : (2 : ℤ_[2]) * 0 = 0 ∧ ZeroParadox.towerImageStep 0 ≠ 0 :=
  ⟨mul_zero 2, ZeroParadox.towerImageStep_ne_zero 0⟩
#check @ZeroParadox.PoleEnds                     -- Statement: under a `≤`, a least point exists iff `b`, a greatest iff `t`
#check @ZeroParadox.poleEnds_unique              -- Statement: a `≤` is in at most one cell
#check @ZeroParadox.poleEnds_of_dual             -- Statement: reversing the `≤` exchanges the two answers
#check @ZeroParadox.poleEnds_dual_cells          -- Statement: the order dual exchanges `(true, false)` and `(false, true)` and keeps the other two cells
#check @ZeroParadox.ends_ne_iff_nontrivial       -- Statement: in a partial order, a least and a greatest point differ iff the carrier is `Nontrivial`
-- Statement: members: ℕ is in `(true, false)`, its order dual in `(false, true)`, ℤ in
-- `(false, false)`, `WithTop ℕ` in `(true, true)`.
example : ZeroParadox.PoleEnds ℕ true false ∧ ZeroParadox.PoleEnds ℕᵒᵈ false true ∧
    ZeroParadox.PoleEnds ℤ false false ∧ ZeroParadox.PoleEnds (WithTop ℕ) true true := by
  have hn : ZeroParadox.PoleEnds ℕ true false :=
    ⟨⟨fun _ => rfl, fun _ => ⟨0, fun _ => Nat.zero_le _⟩⟩,
      ⟨fun ⟨x, h⟩ => absurd h (not_isTop x), fun h => absurd h Bool.false_ne_true⟩⟩
  exact ⟨hn, (ZeroParadox.poleEnds_dual _ _).2 hn,
    ⟨⟨fun ⟨x, h⟩ => absurd h (not_isBot x), fun h => absurd h Bool.false_ne_true⟩,
      ⟨fun ⟨x, h⟩ => absurd h (not_isTop x), fun h => absurd h Bool.false_ne_true⟩⟩,
    ⟨⟨fun _ => rfl, fun _ => ⟨⊥, isBot_bot⟩⟩, ⟨fun _ => rfl, fun _ => ⟨⊤, isTop_top⟩⟩⟩⟩
-- Statement: CONTROLS: `PUnit` is in `(true, true)` with one point least and greatest; `Empty` is in
-- `(false, false)`, ℤ's cell; `Fin 3` is in `(true, true)` with three points.
example : ZeroParadox.PoleEnds PUnit true true ∧ (IsBot PUnit.unit ∧ IsTop PUnit.unit) ∧
    ZeroParadox.PoleEnds Empty false false ∧ ZeroParadox.PoleEnds (Fin 3) true true :=
  ⟨⟨⟨fun _ => rfl, fun _ => ⟨PUnit.unit, fun _ => le_rfl⟩⟩,
      ⟨fun _ => rfl, fun _ => ⟨PUnit.unit, fun _ => le_rfl⟩⟩⟩,
    ⟨fun _ => le_rfl, fun _ => le_rfl⟩,
    ⟨⟨fun ⟨x, _⟩ => x.elim, fun h => absurd h Bool.false_ne_true⟩,
      ⟨fun ⟨x, _⟩ => x.elim, fun h => absurd h Bool.false_ne_true⟩⟩,
    ⟨⟨fun _ => rfl, fun _ => ⟨⊥, isBot_bot⟩⟩, ⟨fun _ => rfl, fun _ => ⟨⊤, isTop_top⟩⟩⟩⟩
-- Reading: a cell counts the ends of a view, an `≤` passed as data. `(true, true)` gives two distinct
-- ends only on a `Nontrivial` carrier (`PUnit` fails this), and identification with `Pole` needs exactly
-- two points (`Fin 3` fails this); `Empty` and ℤ share a cell, so the cell does not see emptiness.
#check @ZeroParadox.PoleEndsInhabited            -- Statement: the carrier is inhabited iff `i`, and the `≤` is in `PoleEnds` cell `(b, t)`
#check @ZeroParadox.poleEndsInhabited_unique     -- Statement: a `≤` is in at most one such cell
#check @ZeroParadox.poleEndsInhabited_dual       -- Statement: the order dual keeps `i` and exchanges `b` and `t`
#check @ZeroParadox.poleEndsInhabited_of_end     -- Statement: a least or a greatest point gives `i = true`
-- Statement: members: `Empty` is in `(false, false, false)`, ℤ in `(true, false, false)`, `PUnit` in
-- `(true, true, true)`; `Empty` and ℤ, one `PoleEnds` cell, are in different cells here
-- (`poleEndsInhabited_unique`).
example : ZeroParadox.PoleEndsInhabited Empty false false false ∧
    ZeroParadox.PoleEndsInhabited ℤ true false false ∧
    ZeroParadox.PoleEndsInhabited PUnit true true true := by
  refine ⟨⟨⟨fun ⟨x⟩ => x.elim, fun h => absurd h Bool.false_ne_true⟩,
      ⟨fun ⟨x, _⟩ => x.elim, fun h => absurd h Bool.false_ne_true⟩,
      ⟨fun ⟨x, _⟩ => x.elim, fun h => absurd h Bool.false_ne_true⟩⟩,
    ⟨⟨fun _ => rfl, fun _ => ⟨0⟩⟩,
      ⟨fun ⟨x, h⟩ => absurd h (not_isBot x), fun h => absurd h Bool.false_ne_true⟩,
      ⟨fun ⟨x, h⟩ => absurd h (not_isTop x), fun h => absurd h Bool.false_ne_true⟩⟩,
    ⟨⟨fun _ => rfl, fun _ => ⟨PUnit.unit⟩⟩,
      ⟨fun _ => rfl, fun _ => ⟨PUnit.unit, fun _ => le_rfl⟩⟩,
      ⟨fun _ => rfl, fun _ => ⟨PUnit.unit, fun _ => le_rfl⟩⟩⟩⟩
-- Reading: `PoleEnds` alone cannot tell the empty carrier from ℤ (both in `(false, false)`); the added
-- datum `Nonempty` separates them at the level of a view's cell, and it records whether a point exists
-- and does not count points.
#check @ZeroParadox.Pole.poleView_ends           -- Statement: under `poleView`, `Pole` is in `(true, true)`, `zero` least, `infty` greatest, `zero ≠ infty`
#check @ZeroParadox.Pole.poleView_swap_ends      -- Statement: under `poleViewSwap`, `infty` least and `zero` greatest
#check @ZeroParadox.Pole.two_point_both_ends_is_poleView -- Statement: a two-point partial order with `DecidableEq`, a least and a greatest point is `Pole` under `poleView`, by an order-preserving and -reflecting equivalence
-- Statement: the order ZP-A's join induces on `MachinePhase` (`machinePhaseZPS`) is order-isomorphic
-- to `poleView` on `Pole`: `initial ↦ zero`, `running ↦ infty`, `≤` preserved and reflected.
-- Reading: the two-point order shape only, not computation; what `MachinePhase` carries
-- computationally is in `ZeroParadox/Computability/ComputationCannotBe.lean` § IV.
example : ∃ e : ZeroParadox.MachinePhase ≃ ZeroParadox.Pole,
    e ZeroParadox.MachinePhase.initial = ZeroParadox.Pole.zero ∧
    e ZeroParadox.MachinePhase.running = ZeroParadox.Pole.infty ∧
    ∀ x y, @ZeroParadox.ZPSemilattice.le ZeroParadox.MachinePhase ZeroParadox.machinePhaseZPS x y ↔
      ZeroParadox.Pole.poleView.le (e x) (e y) :=
  ⟨⟨fun x => match x with | .initial => ZeroParadox.Pole.zero | .running => ZeroParadox.Pole.infty,
    fun p => match p with | .zero => .initial | .infty => .running,
    fun x => by cases x <;> rfl, fun p => by cases p <;> rfl⟩,
   rfl, rfl, fun x y => by
    show ZeroParadox.machinePhaseZPS.join x y = y ↔ ZeroParadox.Pole.poleRank _ ≤ ZeroParadox.Pole.poleRank _
    cases x <;> cases y <;> decide⟩
-- Statement: the sphere `OnePoint ℚ_[2]` in the order lifted along `sNorm` is in `(true, true)`;
-- in the order lifted along `sNorm ∘ rInv`, ∞ is least and 0 greatest.
example : @ZeroParadox.PoleEnds ZeroParadox.Sphere (Preorder.lift ZeroParadox.sNorm).toLE true true ∧
    @IsBot ZeroParadox.Sphere (Preorder.lift (ZeroParadox.sNorm ∘ ZeroParadox.rInv)).toLE OnePoint.infty ∧
    @IsTop ZeroParadox.Sphere (Preorder.lift (ZeroParadox.sNorm ∘ ZeroParadox.rInv)).toLE
      (OnePoint.some 0) := by
  have hd : ∀ x y : ZeroParadox.Sphere, (Preorder.lift (ZeroParadox.sNorm ∘ ZeroParadox.rInv)).toLE.le x y ↔
      (Preorder.lift ZeroParadox.sNorm).toLE.le y x := fun x y => ZeroParadox.rInv_reverses x y
  exact ⟨⟨⟨fun _ => rfl, fun _ => ⟨_, ZeroParadox.sphere_exchange.1⟩⟩,
      ⟨fun _ => rfl, fun _ => ⟨_, ZeroParadox.sphere_exchange.2.1⟩⟩⟩,
    fun y => (hd _ y).2 (ZeroParadox.sphere_exchange.2.1 y),
    fun y => (hd y _).2 (ZeroParadox.sphere_exchange.1 y)⟩
-- Reading: INVERSION, an exchange: two provably distinct points trade the least and greatest roles, as
-- `sphere_exchange`; not the coincidence witness.
-- Statement: `Bool`: the `&&` view is the `||` view reversed (each `x ≤ y :↔ join x y = y`, ZP-A's
-- D1); OVER of `ofFun (fun _ => true)` raises under `||`, lowers and does not raise under `&&`;
-- `true` steps to itself only and no step enters `false`, with no order used.
example :
    let Lor : LE Bool := ⟨fun x y => (x || y) = y⟩
    let Land : LE Bool := ⟨fun x y => (x && y) = y⟩
    (∀ x y, Land.le x y ↔ Lor.le y x) ∧
      @ZeroParadox.Motion.StepRaises Bool (ZeroParadox.Motion.ofFun (fun _ => true)) Lor ∧
      @ZeroParadox.Motion.StepLowers Bool (ZeroParadox.Motion.ofFun (fun _ => true)) Land ∧
      ¬ @ZeroParadox.Motion.StepRaises Bool (ZeroParadox.Motion.ofFun (fun _ => true)) Land ∧
      (ZeroParadox.Motion.ofFun (fun _ : Bool => true)).SelfOnlyAt true ∧
      (∀ a, ¬ (ZeroParadox.Motion.ofFun (fun _ : Bool => true)).step a false) := by
  intro Lor Land
  have hd : ∀ x y, Land.le x y ↔ Lor.le y x := by
    intro x y
    show (x && y) = y ↔ (y || x) = x
    cases x <;> cases y <;> decide
  have hr : @ZeroParadox.Motion.StepRaises Bool (ZeroParadox.Motion.ofFun (fun _ => true)) Lor := by
    rintro x y rfl
    show (x || true) = true
    cases x <;> rfl
  refine ⟨hd, hr, (ZeroParadox.Motion.stepRaises_iff_of_dual Land Lor (fun x y => (hd y x).symm) _).1 hr,
    fun h => ?_, (ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ _).2 rfl, fun a h => Bool.false_ne_true h⟩
  exact absurd (show (false && true) = true from h false true rfl) (by decide)
#check @ZeroParadox.phase_views_shape            -- Statement: on `Phase`, the floor-below and floor-above views agree on `up a`, `up b`; the floor is least in one, greatest in the other
#check @ZeroParadox.phase_views_not_dual         -- Statement: the floor-above view is not the floor-below view reversed
#check @ZeroParadox.phase_cover_three_views      -- Statement: one motion raises under the floor-below view, lowers under its reverse, neither under the floor-above view; nothing steps into the floor
#check @ZeroParadox.phase_trap_route             -- Statement: under the floor-below view, a raising OVER has every step into the floor start at the floor
#check @ZeroParadox.poleEnds_phase               -- Statement: the floor-below view is in `(true, false)`, the floor-above view in `(true, true)`
-- Reading: unlike `||` and `&&` on `Bool`, the two placements are not each other's reverse: moving the
-- floor changes the cell from `(true, false)` to `(true, true)`, where a reversal gives `(false, true)`.
#check @ZeroParadox.three_overs_one_up           -- Statement: three motions on `Phase` with one UP; at the floor OVER steps to itself only, steps elsewhere, or has no step
#check @ZeroParadox.cover_overs_differ           -- Statement: the two cover relations, as OVER, differ
-- Reading: carrier, UP and view do not fix OVER; the die keeps OVER as its own field `Motion.step`.

/-! ### § XX. The drawing and the set: self-steps, ranks, accessibility -/
#check @ZeroParadox.Motion.selfOnlyAt_or_step_self_and_leavesAt -- Statement: a point stepping to itself steps to itself only, or to itself and elsewhere
#check @ZeroParadox.Motion.not_step_self_and_leavesAt_of_subsingleton -- Statement: with at most one successor at `y`, not both
#check @ZeroParadox.Motion.two_successors_of_step_self_and_leavesAt -- Statement: stepping to itself and elsewhere gives two distinct successors
#check @ZeroParadox.Motion.not_step_self_and_leavesAt_ofFun -- Statement: in `ofFun g` no point steps to itself and elsewhere
-- Reading: the obstruction is that the step is a FUNCTION (at most one successor), never the self-loop,
-- which both cells have; a relation gives the possibility of leaving, not its occurrence
-- (`zeroStar_reaches_not_arrives`). Tim's Engineer's Take in `ZeroParadox/Settheory/GraphBisim.lean`
-- says: "The quines here, and the up and over, decide whether it is a dead perfect zero or an imperfect
-- zero allowing local movement in the other direction." Our reading, not his, from these definitions:
-- stepping to itself only matches the dead perfect zero, stepping to itself and elsewhere the imperfect
-- zero.
-- Statement: CONTROLS: `ofFun id` on `Bool`: every point steps to itself only and none steps to
-- itself and elsewhere; `≠` on `Bool`: no point steps to itself and every point steps elsewhere; on
-- `Fin 3`, one relation with `0` stepping to itself only and `1` stepping to itself and to `2`.
example (x : Bool) : (ZeroParadox.Motion.ofFun (id : Bool → Bool)).SelfOnlyAt x ∧
    ¬ ((ZeroParadox.Motion.ofFun (id : Bool → Bool)).step x x ∧
      (ZeroParadox.Motion.ofFun (id : Bool → Bool)).LeavesAt x) :=
  ⟨(ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ x).2 rfl,
    ZeroParadox.Motion.not_step_self_and_leavesAt_ofFun _ x⟩
example (x : Bool) :
    ¬ (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a b => a ≠ b)).step x x ∧
      (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a b => a ≠ b)).LeavesAt x :=
  ⟨fun h => h rfl, ⟨!x, show x ≠ !x from Bool.self_ne_not x, show (!x) ≠ x from Bool.not_ne_self x⟩⟩
example :
    let M := ZeroParadox.Motion.ofTotal (id : Fin 3 → Fin 3) (fun _ => rfl)
      (fun a b => (a = 0 ∧ b = 0) ∨ (a = 1 ∧ (b = 1 ∨ b = 2)))
    M.SelfOnlyAt 0 ∧ (M.step 1 1 ∧ M.LeavesAt 1) := by
  refine ⟨⟨Or.inl ⟨rfl, rfl⟩, fun b hb => ?_⟩,
    ⟨Or.inr ⟨rfl, Or.inl rfl⟩, 2, Or.inr ⟨rfl, Or.inr rfl⟩, by decide⟩⟩
  rcases hb with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h (by decide)
#check @ZeroParadox.MemGraph.memberMotion        -- Statement: UP the identity, OVER from a node to each of its members
#check @ZeroParadox.MemGraph.omegaLoop_selfOnlyAt -- Statement: in `omegaLoop` node 0 steps to itself only
#check @ZeroParadox.MemGraph.zeroStar_cells      -- Statement: in `zeroStar` node 0 steps to itself and elsewhere, node 1 has no step
#check @ZeroParadox.MemGraph.omegaPair_no_step_self -- Statement: in `omegaPair` no node steps to itself
#check @ZeroParadox.MemGraph.selfOnlyAt_root_not_same_invariant -- Statement: `Same omegaLoop omegaPair`, and only the first root steps to itself
-- Reading: so stepping to itself is a property of the DRAWING of Ω, not of Ω.
#check @ZeroParadox.MemGraph.zeroStar_reaches_not_arrives -- Statement: in `zeroStar` node 0 reaches node 1 and does not arrive at it
#check @ZeroParadox.Motion.eq_of_reflTransGen_of_selfOnlyAt -- Statement: everything reachable from a point stepping to itself only is that point
#check @ZeroParadox.Motion.run_const_of_selfOnlyAt -- Statement: a run starting at such a point stays there
#check @ZeroParadox.Motion.rank_eq_top_of_reflTransGen_selfOnlyAt -- Statement: a rank dropping by at least one per step is ⊤ of `ℕ∞` on everything reachable from such a point
#check @ZeroParadox.Motion.not_acc_of_cycle      -- Statement: a point on a cycle is not accessible (Mathlib `Acc`)
#check @ZeroParadox.Motion.acc_of_reflTransGen   -- Statement: accessibility passes down along steps
#check @ZeroParadox.Motion.not_acc_iff_reaches_cycle -- Statement: on a finite carrier, not accessible iff a cycle lies below
-- Statement: so, on a finite carrier, if the motion has a run, some point lies on a cycle of OVER: the
-- run's first stage is not accessible for the reversed step. The cycle is of OVER, not a loop of the
-- die (the `Bool` motion with identity UP never loops, § I).
example {α : Type} [Finite α] (M : ZeroParadox.Motion α) {s : ℕ → α} (hs : M.IsRun s) :
    ∃ c, Relation.TransGen M.step c c := by
  have key : ∀ a, Acc (fun x a => M.step a x) a → ∀ n, s n = a → False := by
    intro a ha
    induction ha with
    | intro a _ ih => intro n hn; subst hn; exact ih (s (n + 1)) (hs n) (n + 1) rfl
  obtain ⟨c, -, hc⟩ := (ZeroParadox.Motion.not_acc_iff_reaches_cycle (fun x a => M.step a x)).1
    (fun h => key _ h 0 rfl)
  exact ⟨c, hc.swap⟩
-- Statement: and a run whose stages are pairwise distinct needs an infinite carrier
-- (Mathlib `Infinite.of_injective`).
example {α : Type} (s : ℕ → α) (hinj : Function.Injective s) : Infinite α :=
  Infinite.of_injective s hinj
#check @ZeroParadox.Motion.acc_of_rank_ne_top    -- Statement: a dropping `ℕ∞` rank finite at `a` makes `a` accessible
#check @ZeroParadox.Motion.rank_eq_top_of_not_acc -- Statement: at a point that is not accessible, every dropping rank is ⊤ of `ℕ∞`
#check @ZeroParadox.Motion.accHeight             -- Statement: `Set.ncard` of the strict descendants at accessible points (their count on a finite carrier), ⊤ elsewhere
#check @ZeroParadox.Motion.accHeight_drops       -- Statement: on a finite carrier it drops by at least one per step
#check @ZeroParadox.Motion.forall_rank_eq_top_iff_not_acc -- Statement: on a finite carrier, every dropping rank is ⊤ at `a` iff `a` is not accessible
#check @ZeroParadox.MemGraph.acc_root_iff_of_same -- Statement: `Same A B` gives: the root of `A` accessible iff the root of `B` is
#check @ZeroParadox.MemGraph.ForcedTop           -- Statement: every rank dropping by at least one along the member motion is ⊤ of `ℕ∞` at `a`
#check @ZeroParadox.MemGraph.forcedTop_iff_not_acc -- Statement: iff `a` is not accessible
#check @ZeroParadox.MemGraph.forcedTop_iff_reaches_cycle -- Statement: iff a node on a cycle is reachable from `a`
#check @ZeroParadox.MemGraph.forcedTop_bisim     -- Statement: bisimilar nodes agree on it
#check @ZeroParadox.MemGraph.forcedTop_same      -- Statement: `Same A B` gives it at one root iff at the other
#check @ZeroParadox.MemGraph.omega_forcedTop     -- Statement: it holds at the roots of `omegaLoop` and `omegaPair`
#check @ZeroParadox.MemGraph.zeroStar_empty_forcedTop -- Statement: it holds at node 0 of `zeroStar`, fails at its node 1 and at the root of `empty`
#check @ZeroParadox.MemGraph.junkLoop_control    -- Statement: CONTROL: `Same junkLoop empty`, a node of `junkLoop` has it, its root does not
-- Reading: on finite membership graphs a forced ⊤ rank at the root is a property of the set (invariant
-- under `Same`), stepping to itself is not. It is a termination fact (not accessible); it is not a
-- complexity measure, not Tim's maximally-complex commitment (`ZeroParadox/BottomCannotBe.lean`,
-- § "The infinitude in two charts: content and self", opened there as a COINCIDENCE), and
-- no implication with `infinitude_forces_infinite_complexity` is proved either way.
-- Statement: CONTROL, finiteness in `not_acc_iff_reaches_cycle`: on ℕ with `x` a member of `y` iff
-- `x = y + 1`, 0 is not accessible and no point lies on a cycle.
example : ¬ Acc (fun x y : ℕ => x = y + 1) 0 ∧
    ∀ c, ¬ Relation.TransGen (fun x y : ℕ => x = y + 1) c c := by
  refine ⟨fun h => ?_, fun c hc => ?_⟩
  · have : ∀ a, Acc (fun x y : ℕ => x = y + 1) a → False := by
      intro a ha
      induction ha with
      | intro a _ ih => exact ih (a + 1) rfl
    exact this 0 h
  · have : ∀ x y, Relation.TransGen (fun x y : ℕ => x = y + 1) x y → y < x := by
      intro x y h
      induction h with
      | single h => omega
      | tail _ h ih => omega
    exact lt_irrefl _ (this c c hc)
-- Statement: CONTROL, finiteness in `forall_rank_eq_top_iff_not_acc`: on `Option ℕ`, with every
-- `some n` a member of `none` and `some n` a member of `some (n + 1)`, `none` is accessible and every
-- dropping rank is ⊤ of `ℕ∞` at `none`.
example :
    let fan : Option ℕ → Option ℕ → Prop :=
      fun x a => (a = none ∧ x ≠ none) ∨ ∃ n, a = some (n + 1) ∧ x = some n
    Acc fan none ∧ ∀ v : Option ℕ → ℕ∞, (∀ a x, fan x a → v x + 1 ≤ v a) → v none = ⊤ := by
  intro fan
  have hs : ∀ n, Acc fan (some n) := by
    intro n
    induction n with
    | zero =>
      refine Acc.intro _ fun x hx => ?_
      rcases hx with ⟨h, _⟩ | ⟨n, h, _⟩
      · exact absurd h (by simp)
      · simp at h
    | succ n ih =>
      refine Acc.intro _ fun x hx => ?_
      rcases hx with ⟨h, _⟩ | ⟨m, h, hx⟩
      · exact absurd h (by simp)
      · have hm : m = n := by have := Option.some.inj h; omega
        subst hm
        subst hx
        exact ih
  refine ⟨Acc.intro _ fun x hx => ?_, fun v hv => ?_⟩
  · rcases hx with ⟨_, hx⟩ | ⟨n, h, _⟩
    · obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.1 hx
      exact hs n
    · simp at h
  · have hge : ∀ n : ℕ, (n : ℕ∞) ≤ v (some n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hv (some (n + 1)) (some n) (Or.inr ⟨n, rfl, rfl⟩)
        calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
          _ ≤ v (some n) + 1 := by gcongr
          _ ≤ v (some (n + 1)) := this
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    exact le_trans (hge n) (le_trans le_self_add (hv none (some n) (Or.inl ⟨rfl, by simp⟩)))
-- Statement: under doubling on ℤ_[2], ℤ_[2]'s 0 steps to itself only, every step into it starts at
-- it, and every path of steps ending at it starts at it.
example : (ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).SelfOnlyAt 0 ∧
    (∀ a, (ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).step a 0 → a = 0) ∧
    ∀ x, Relation.ReflTransGen (ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).step x 0 → x = 0 := by
  have hF : ∀ a, (ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).step a 0 → a = 0 := by
    intro a h
    have h' : (0 : ℤ_[2]) = 2 * a := h
    rcases mul_eq_zero.1 h'.symm with h2 | h2
    · exact absurd h2 two_ne_zero
    · exact h2
  exact ⟨(ZeroParadox.Motion.selfOnlyAt_ofFun_iff _ 0).2 (mul_zero 2), hF,
    fun x hx => ZeroParadox.Motion.eq_of_reflTransGen_of_noEntry hF hx⟩
-- Statement: the 2-adic order `emultiplicity 2` drops by at least one along every step of REVERSED doubling, so
-- it is ⊤ of `ℕ∞` at ℤ_[2]'s 0, which steps to itself (`rank_eq_top_of_cycle`).
example : (∀ a b, (ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).reverse.step a b →
      emultiplicity (2 : ℤ_[2]) b + 1 ≤ emultiplicity (2 : ℤ_[2]) a) ∧
    emultiplicity (2 : ℤ_[2]) 0 = ⊤ := by
  have hp : Prime (2 : ℤ_[2]) := by
    have := PadicInt.irreducible_p (p := 2)
    exact_mod_cast this.prime
  have hd : ∀ a b, (ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).reverse.step a b →
      emultiplicity (2 : ℤ_[2]) b + 1 ≤ emultiplicity (2 : ℤ_[2]) a := by
    intro a b h
    have h' : a = 2 * b := h
    subst h'
    rw [emultiplicity_mul hp,
      (FiniteMultiplicity.of_prime_left hp hp.ne_zero).emultiplicity_self, add_comm]
  exact ⟨hd, ZeroParadox.Motion.rank_eq_top_of_cycle _ hd
    (Relation.TransGen.single (show (0 : ℤ_[2]) = 2 * 0 by rw [mul_zero]))⟩
-- Statement: and `emultiplicity 2 b + 1 = emultiplicity 2 a` along each such step, by the same
-- rewrite: off ℤ_[2]'s 0 a drop of exactly one; on the self-step at 0, whose order is ⊤ of `ℕ∞`,
-- the equation holds as `⊤ + 1 = ⊤` and nothing drops.
example : ∀ a b, (ZeroParadox.Motion.ofFun (fun y : ℤ_[2] => 2 * y)).reverse.step a b →
    emultiplicity (2 : ℤ_[2]) b + 1 = emultiplicity (2 : ℤ_[2]) a := by
  have hp : Prime (2 : ℤ_[2]) := by
    have := PadicInt.irreducible_p (p := 2)
    exact_mod_cast this.prime
  intro a b h
  have h' : a = 2 * b := h
  subst h'
  rw [emultiplicity_mul hp,
    (FiniteMultiplicity.of_prime_left hp hp.ne_zero).emultiplicity_self, add_comm]
-- Reading: the 2-adic order ranks the REVERSED motion; along doubling itself it rises.

/-! ### § XXI. Orders on motions, one least-fixed-point shape, UP legs as nuclei -/
#check @ZeroParadox.Motion.Closed                -- Statement: `S` is UP-closed and OVER-closed
#check @ZeroParadox.Motion.closedSublattice      -- Statement: those sets form a complete sublattice of `Set α`
-- Statement: ⊥ of `closedSublattice M` is `∅` and ⊤ is `Set.univ`.
example {α : Type} (M : ZeroParadox.Motion α) :
    ((⊥ : M.closedSublattice) : Set α) = ∅ ∧ ((⊤ : M.closedSublattice) : Set α) = Set.univ :=
  ⟨rfl, rfl⟩
#check @ZeroParadox.Motion.closed_inf_sup        -- Statement: `closedSublattice M` is distributive, at every motion (`ZeroParadox/Die.lean` § XVII-a)
#check @ZeroParadox.Motion.closed_inf_sSup       -- Statement: `a ⊓ sSup s ≤ ⨆ b ∈ s, a ⊓ b` there (the frame law)
#check @ZeroParadox.Motion.isCompl_closed        -- Statement: if UP and OVER are symmetric, every closed set has a closed complement
#check @ZeroParadox.Motion.oneWay_not_complemented -- Statement: CONTROL: under the one-way step `false → true`, `{true}` has no complement
#check @ZeroParadox.Motion.oneWay_closed_iff     -- Statement: there the closed sets are exactly `∅`, `{true}`, `Set.univ`
#check @ZeroParadox.subspace_not_distrib         -- Statement: the subspace lattice of `Fin 2 → ℝ` fails distributivity at three lines (`ZeroParadox/State/QubitLogic.lean`)
#check @ZeroParadox.coordSub_distrib             -- Statement: coordinate subspaces satisfy the distributive law
#check @ZeroParadox.hadamard_leaves_coord        -- Statement: `hadamard` carries `coordSub {0}` to no coordinate subspace
#check @ZeroParadox.quarterTurn_stays_coord      -- Statement: CONTROL: `quarterTurn` carries `coordSub {0}` to `coordSub {1}`
#check @ZeroParadox.perm_map_coord               -- Statement: CONTROL: relabelling coordinates by `σ` carries `coordSub S` onto `coordSub (S.map σ)`
-- Statement: CONTROL: on `Bool`, identity UP and the single step `false → true`, `{false}` is
-- UP-closed and not OVER-closed.
example :
    (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl)
        (fun a b => a = false ∧ b = true)).UpClosed {false} ∧
      ¬ (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl)
        (fun a b => a = false ∧ b = true)).Closed {false} :=
  ⟨fun x hx y hy => by
      have : y = id x := Part.mem_some_iff.1 hy
      subst this
      exact hx,
   fun h => by
      have := h.2 false rfl true ⟨rfl, rfl⟩
      simp at this⟩
#check @ZeroParadox.Motion.restrictInclusion_refl -- Statement: restriction inclusion along `S ⊆ S` is the identity
#check @ZeroParadox.Motion.restrictInclusion_trans -- Statement: and along `U ⊆ T ⊆ S` it composes
#check @ZeroParadox.ordinalViewClosed            -- Statement: the carrier of `ordinalView n` as a closed set of `ordinalSuccMotion`
#check @ZeroParadox.ordinalViewClosed_strictAnti -- Statement: strictly antitone in `n`
#check @ZeroParadox.Motion.instPartialOrder      -- Statement: `M ≤ N` when UP is the same and every step of `M` is a step of `N`; a partial order
#check @ZeroParadox.Motion.leHom                 -- Statement: `M ≤ N` gives the identity as a relation homomorphism on the steps, `M.step →r N.step`
#check @ZeroParadox.Motion.isLanding_iff_of_le   -- Statement: `M ≤ N` gives the same landings
#check @ZeroParadox.Motion.noEntry_anti          -- Statement: the "no entry from elsewhere" set of `N` lies in that of `M`
#check @ZeroParadox.Motion.noExit_anti           -- Statement: the "no exit elsewhere" set of `N` lies in that of `M`
#check @ZeroParadox.Motion.noStepAt_anti         -- Statement: a point with no step in `N` has none in `M`
#check @ZeroParadox.Motion.leavesAt_mono         -- Statement: stepping elsewhere passes from `M` to `N`
#check @ZeroParadox.Motion.fanIn_mono            -- Statement: fan-in passes from `M` to `N`
#check @ZeroParadox.Motion.corner_mono           -- Statement: the corner passes from `M` to `N`
#check @ZeroParadox.Motion.climb_mono            -- Statement: the climb passes from `M` to `N`
#check @ZeroParadox.Motion.reverse_le_iff        -- Statement: INVARIANT: reversing both keeps `≤`
-- Statement: CONTROL, arrival is not monotone: on `Bool` with identity UP, the step `false → true` is
-- below "every step from `false`"; `false` arrives at `true` in the first and not in the second.
example :
    (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a b => a = false ∧ b = true)) ≤
      ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a _ => a = false) ∧
    (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl)
      (fun a b => a = false ∧ b = true)).Arrives true false ∧
    ¬ (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl)
      (fun a _ => a = false)).Arrives true false := by
  refine ⟨⟨rfl, fun _ _ h => h.1⟩, .next ⟨true, rfl, rfl⟩ fun b hb => ?_, fun h => ?_⟩
  · obtain ⟨-, rfl⟩ := hb
    exact .here
  have key : ∀ x, (ZeroParadox.Motion.ofTotal (id : Bool → Bool) (fun _ => rfl)
      (fun a _ => a = false)).Arrives true x → x = true := by
    intro x hx
    induction hx with
    | here => rfl
    | next hex _ ih =>
      obtain ⟨_, hb⟩ := hex
      exact ih _ hb
  exact absurd (key false h) (by decide)
#check @ZeroParadox.IsLeastFixedPointUpTo        -- Statement: the least-fixed-point schema with the equation `f mu = mu` passed as a relation `e`
#check @ZeroParadox.upTo_eq_iff                  -- Statement: with `e = Eq` it is `IsLeastFixedPointFrom`
#check @ZeroParadox.nat_isLeastFixedPointUpTo    -- Statement: on `Type`, with injections and equivalences, ℕ is the least fixed point of `Option` from `Empty`
#check @ZeroParadox.aleph0_isLeastFixedPointFrom -- Statement: on `Cardinal`, `ℵ₀` is the least fixed point of `· + 1` from 0
#check @ZeroParadox.fin_not_fixed                -- Statement: no `Option (Fin n) ≃ Fin n`
#check @ZeroParadox.optIter_lt_nat               -- Statement: each stage of adjoining points to `Empty` injects into ℕ and is not equivalent to it
#check @ZeroParadox.epsilonZero_tower_lt         -- Statement: each ω-tower stage is below ε₀
#check @ZeroParadox.nothing_between_is_a_step    -- Statement: no ordinal below ε₀ is fixed by `ω^·`
-- Reading: one shape, two implementations: adjoining a point from `Empty` and the ω-tower from 0, ⊥
-- of `Ordinal`, have no fixed stage and close at the first fixed point, ℕ up to `≃` and ε₀ up to `=`.
-- No map between ℕ and ε₀ is stated, and the count of adjoined points is not linked to the corner
-- index `ordinalCornerStep^[n]`.
#check @ZeroParadox.Motion.toNucleus             -- Statement: on a meet-semilattice, a total, raising, `⊓`-preserving UP is a Mathlib `Nucleus`
#check @ZeroParadox.Motion.ofNucleus             -- Statement: a nucleus with any OVER is a motion
#check @ZeroParadox.Motion.toNucleus_ofNucleus   -- Statement: the round trip nucleus → motion → nucleus returns the nucleus
#check @ZeroParadox.Motion.isLanding_ofNucleus_iff -- Statement: landings are the fixed points of the nucleus
#check @ZeroParadox.Motion.isLanding_ofNucleus_anti -- Statement: `n ≤ m` gives every landing of `ofNucleus m s` as a landing of `ofNucleus n s`; one way
#check @ZeroParadox.Motion.isLanding_ofNucleus_subset_iff -- Statement: and both directions, on a meet-semilattice; on a frame the same iff is Mathlib's `Nucleus.range_subset_range`
-- Reading: the order on UP legs is Mathlib's order on nuclei, on any meet-semilattice; when the
--   carrier is a frame it is the frame of nuclei, the corpus's lattice of systems
--   (`ZeroParadox/Category/DifferenceGeneratesSystem.lean`; on `WithTop Ordinal`,
--   `ZeroParadox/Ordinal/SnapMetaLattice.lean` § II). `⊓`-preservation is a hypothesis no die premise
--   supplies. The binder is a meet-semilattice, so § I of `ZeroParadox/Category/DieNucleus.lean`
--   reaches bare `Ordinal`:
#check @ZeroParadox.toNucleus_ordinalTowerMotion -- Statement: MEMBER: `toNucleus` of `ordinalTowerMotion` is `snapNucleus`, by `rfl`; UP at `a` is `Part.some (snapNucleus a)` (the `example` after it in `ZeroParadox/Category/DieNucleus.lean` § III)
-- Reading: what bare `Ordinal` lacks is a top over its order (`IsEmpty (OrderTop Ordinal)`,
--   `ZeroParadox/Category/DieNucleus.lean` § IV), hence Mathlib's `⊤ : Nucleus Ordinal` is not stated
--   (`instTop`, like `ofNucleus_top_up`, takes `[OrderTop X]`), nor the frame of nuclei, so
--   `ofNucleus_top_up` and the two-ended lattice of DieNucleus § II do not reach it; adjoining ⊤
--   gives the frame where the lift is a member:
#check @ZeroParadox.snapNucleusTop_isLanding_iff -- Statement: MEMBER: on the frame `WithTop Ordinal`, for any OVER `s`, the landings of `ofNucleus snapNucleusTop s` are `⊤` and the lifted ε-numbers `↑(ε_ o)`; UP at `↑a` is `ordinalTowerMotion`'s UP at `a` pushed through `↑`, and the round trip returns `snapNucleusTop` (the `example`s after it in `ZeroParadox/Category/DieNucleus.lean` § III)
-- `Statement:` `↑⊥`, the ordinals' ⊥ lifted, is not a landing there: UP sends it to `↑ε₀`
-- (`snapNucleusTop_coe_bot`), and `ε₀ ≠ ⊥` in `Ordinal` (`epsilon0_ne_bot`).
example (s : WithTop Ordinal → WithTop Ordinal → Prop) :
    ¬ (ZeroParadox.Motion.ofNucleus ZeroParadox.snapNucleusTop s).IsLanding
      ((⊥ : Ordinal) : WithTop Ordinal) := by
  rw [ZeroParadox.Motion.isLanding_ofNucleus_iff, ZeroParadox.snapNucleusTop_coe_bot]
  exact fun h => ZeroParadox.epsilon0_ne_bot (WithTop.coe_injective h)
#check @ZeroParadox.em_iff_ofNucleus_dneg_isLanding -- Statement: MEMBER: excluded middle iff every proposition is a landing of `ofNucleus (dnegNucleus Prop) s` (`em_iff_dnegNucleus_trivial` through `isLanding_ofNucleus_iff`); `[propext]`: the statement's `SemilatticeInf Prop` instance is read off the pinned `Prop.instHeytingAlgebra` and is choice-free; the `SemilatticeInf Prop` instance synthesized under that file's imports goes through `Prop.instCompleteLattice`, and the forced form `dnegLandingForcedInstance` measures `[propext]`; `Prop.completeLinearOrder`, a definition and not an instance, carries `Classical.choice` (`Prop.instHeytingAlgebra`, `Prop.completeLinearOrder` and `dnegLandingForcedInstance` are printed in `ZeroParadox/Category/DieNucleus.lean`)
#check @ZeroParadox.no_snap_nucleus              -- Statement: NON-MEMBER: for every nucleus `j` on `SynONote`, not every closed point of `j` is fixed by `omegaPow`; so no `ofTotal j _ s` has only `omegaPow`-fixed landings (the die form in `ZeroParadox/Category/DieNucleus.lean` § IV, whose next `example` gives the landings as the closed points). The `Nucleus`-typed corollary of `no_snap_closure`; `SynONote` has no ⊤ over its order (`tower_no_upper_bound`), so `ofNucleus_top_up` is not stated there
#check @ZeroParadox.no_snap_closure              -- Statement: the order-free form: no idempotent endomap of `ONote` has only `omegaPow`-fixed fixed points; no order, no monotonicity, no inflation assumed

/-! ### § XXII. Quotients of a motion: the drawing and the set; carrier-changing steps -/
#check @ZeroParadox.Motion.StepCompat            -- Statement: related starts have related successors
-- Statement: for a setoid, step-compatibility is both transfer clauses, forward and back. Reading: the
-- bisimulation condition of `MemGraph.IsBisim` (Aczel's `R⁺`, 1988, p. 20; Park's, credited p. 92),
-- cited in `ZeroParadox/Settheory/GraphBisim.lean`, here for one relation on one carrier; with it `quot`
-- is the quotient by a bisimulation equivalence.
example {α : Type} (M : ZeroParadox.Motion α) (s : Setoid α) :
    M.StepCompat s ↔ ∀ a a', s.r a a' →
      (∀ b, M.step a b → ∃ b', M.step a' b' ∧ s.r b b') ∧
      (∀ b', M.step a' b' → ∃ b, M.step a b ∧ s.r b b') :=
  ⟨fun h a a' r => ⟨fun b hb => h a a' b r hb, fun b' hb' =>
      let ⟨b, hb, hbb⟩ := h a' a b' (s.symm r) hb'
      ⟨b, hb, s.symm hbb⟩⟩,
    fun h a a' b r hb => (h a a' r).1 b hb⟩
#check @ZeroParadox.Motion.quot                 -- Statement: on the classes, UP the identity and OVER Mathlib's `Relation.Map` of OVER
#check @ZeroParadox.Motion.quotHom               -- Statement: the class map is a map of motions on the steps, for every setoid
#check @ZeroParadox.Motion.quot_step_mk_iff      -- Statement: with step-compatibility, a class steps to `Y` iff a representative steps into `Y`
#check @ZeroParadox.Motion.quot_selfOnlyAt_mk_iff -- Statement: with step-compatibility, a class steps to itself only iff some successor and every successor of a representative is related to it
#check @ZeroParadox.Motion.stepCompat_ofFun      -- Statement: a map sending related points to related points gives step-compatibility for `ofFun`
-- Statement: CONTROL: non-member: `ofFun` of `Die.lean` § XVIII's `Fin 3` map (`0 ↦ 0`, `1 ↦ 2`,
-- `2 ↦ 2`) is not step-compatible with the classes `{0, 1}` and `{2}`.
open ZeroParadox.Motion in
example : let s : Setoid (Fin 3) := Setoid.ker fun x : Fin 3 => decide (x = 2)
    ¬ (ofFun (fun x : Fin 3 => if x = 1 then 2 else x)).StepCompat s := by
  intro s h
  obtain ⟨b', hb', hr⟩ := h 0 1 0 (by show decide _ = decide _; decide) rfl
  have : b' = 2 := hb'
  subst this
  exact absurd hr (by show ¬ (decide _ = decide _); decide)
#check @ZeroParadox.Motion.quot_ofFun_step_iff   -- Statement: and the quotient's OVER is the graph of `Quotient.map'`
#check @ZeroParadox.Motion.UpCompat              -- Statement: related points have related UP values
#check @ZeroParadox.Motion.upCompat_map_eq       -- Statement: with it, related points have the same UP after the class map
#check @ZeroParadox.Motion.quotUp                -- Statement: with it, UP on the classes is the class of UP; OVER as in `quot`
#check @ZeroParadox.Motion.mem_quotUp_up_mk_iff  -- Statement: UP of a class is read off any representative
#check @ZeroParadox.Motion.isLanding_quotUp_mk_iff -- Statement: a class is a landing iff some UP value of a representative is related to it
#check @ZeroParadox.Motion.isLanding_quotUp_mk   -- Statement: if `a` is a landing, its class is; one way (`Die.lean` § XVIII's `Fin 3` member refutes the converse)
#check @ZeroParadox.Motion.quotUp_step           -- Statement: OVER of `quotUp` is OVER of `quot`
#check @ZeroParadox.Motion.upCompat_of_up_eq_some -- Statement: if UP is the identity, every setoid is UP-compatible
#check @ZeroParadox.Motion.quotUp_eq_quot        -- Statement: and then `quotUp` is `quot`
#check @ZeroParadox.Motion.upCompat_ofTotal      -- Statement: a total idempotent sending related points to related points is UP-compatible
-- Statement: `graphMotion n` and `evalStepMotion F` have the identity UP, so `quotUp` is `quot` there.
example (n : ℕ) (s : Setoid (ZeroParadox.MemGraph n)) :
    (ZeroParadox.MemGraph.graphMotion n).quotUp s
        (ZeroParadox.Motion.upCompat_of_up_eq_some (fun _ => rfl) s) =
      (ZeroParadox.MemGraph.graphMotion n).quot s :=
  ZeroParadox.Motion.quotUp_eq_quot (fun _ => rfl) s
example (F : Nat.Partrec.Code → ℕ →. ℕ) :
    (ZeroParadox.evalStepMotion F).quotUp ZeroParadox.evalSetoid
        (ZeroParadox.Motion.upCompat_of_up_eq_some (fun _ => rfl) _) =
      (ZeroParadox.evalStepMotion F).quot ZeroParadox.evalSetoid :=
  ZeroParadox.Motion.quotUp_eq_quot (fun _ => rfl) _
-- Statement: a hyperset member with a non-identity UP: `pruneMotion n` (UP `wfPart`) is UP-compatible
-- with mutual `Sub`, since `wfPart` is monotone (`wfPart_sub_mono`).
example (n : ℕ) :
    (ZeroParadox.MemGraph.pruneMotion n).UpCompat (AntisymmRel.setoid (ZeroParadox.MemGraph n) (· ≤ ·)) :=
  ZeroParadox.Motion.upCompat_ofTotal _ _ fun _ _ h =>
    ⟨ZeroParadox.MemGraph.wfPart_sub_mono h.1, ZeroParadox.MemGraph.wfPart_sub_mono h.2⟩
-- Statement: a `Fin 3` member with a non-identity UP, and the `Fin 3` control where UP does not
-- respect the classes: `Die.lean` § XVIII's two examples after `upCompat_ofTotal`.
-- Statement: members, a self-step of the class with none of a representative: hypersets
-- (`HSet 2`) and codes up to `eval`.
#check @ZeroParadox.MemGraph.drawing_vs_set      -- Statement: `omegaPair` has no self-step in `graphMotion 2`; its class steps to itself only
#check @ZeroParadox.MemGraph.graphMotion_omegaLoop_step_self -- Statement: `omegaLoop` steps to itself in `graphMotion 1`
#check @ZeroParadox.padId_drawing_vs_set         -- Statement: no code steps to itself in `ofFun padId`; every class up to `eval` steps to itself only
#check @ZeroParadox.codes_vs_classes             -- Statement: for computable `eval`-respecting `F`, no code steps to itself only, some class does
#check @ZeroParadox.quot_evalStep_step_iff       -- Statement: that quotient is `ofFun (liftEval F hF)`, step for step
-- Reading: for hypersets SOME representative of Ω's class has no self-step (`omegaPair`) and another
-- has one (`omegaLoop`); for `padId` NO code has one. "Codes are drawings, behaviours are sets" is a
-- shared SHAPE, proved separately in each member; `Code` and `MemGraph` are not related by any map
-- here, and no ⊥ is named on `HSet 2` or `EvalClass` (no view is given).
-- Statement: CONTROLS: `Die.lean` § XVIII's `Fin 3` example (without step-compatibility the class
-- steps to itself and elsewhere, and `quot_step_mk_iff` fails); `constEnc` on codes.
#check @ZeroParadox.constEnc_not_respects        -- Statement: CONTROL: `constEnc` is not `eval`-respecting
#check @ZeroParadox.constEnc_computable          -- Statement: and it is computable
#check @ZeroParadox.constEnc_two_successors      -- Statement: CONTROL: its quotient steps some class to two distinct classes
-- Statement: carrier-changing steps, as one motion on a larger carrier: `wrap` on `Σ n, MemGraph n`.
#check @ZeroParadox.MemGraph.wrapMotion          -- Statement: `ofFun` of `(n, A) ↦ (n + 1, wrap A)`
#check @ZeroParadox.MemGraph.wrapMotion_stepCompat -- Statement: `Same` on graphs of every size is step-compatible with it
#check @ZeroParadox.MemGraph.wrapMotion_omegaLoop_selfOnlyAt -- Statement: the class of `omegaLoop` steps to itself only
#check @ZeroParadox.MemGraph.eq_omegaLoop_of_wrapMotion_step_self -- Statement: every class stepping to itself is the class of `omegaLoop`
-- Statement: `Option` on `Type`.
#check @ZeroParadox.optionMotion                 -- Statement: `ofFun Option` on `Type`
#check @ZeroParadox.optionMotion_isRun_optIter   -- Statement: the stages `optIter n` form a run of it
#check @ZeroParadox.quot_optionMotion_step_iff   -- Statement: up to an equivalence, on `Cardinal.{0}`, the class `X` steps to `Y` iff `Y = X + 1`
#check @ZeroParadox.quot_optionMotion_selfOnlyAt_nat -- Statement: the class of ℕ steps to itself only
#check @ZeroParadox.quot_optionMotion_not_selfOnlyAt_fin -- Statement: the class of `Fin n` does not
-- Reading: the change of carrier disappears into a larger carrier (`Σ n, MemGraph n`, `Type`). On the
-- graphs no point steps to itself (`HypersetOrder.lean` § VII's `example`); on `Type` no equation
-- between types is stated. The fixed classes are read off the quotient, the shape of `drawing_vs_set`.

/-! ### § XXIII. T-SNAP as the die's first case study: a run's motion, both directions, the gaps -/
-- Reading (cited, not claimed): each part of the die has a standard home, and this index catalogues
-- them. UP is an idempotent of the category of sets and partial functions (Cockett and Lack, TCS 270
-- (2002), Example 1, p. 228; named Par in Cockett and Hofstra 2008, p. 186), not in general a
-- restriction idempotent (Cockett and Lack, p. 227; Cockett and Hofstra, pp. 186–187, as at
-- `ZeroParadox/Die.lean` § I); OVER is an abstract reduction system, with `NoStepAt` its normal form
-- (Waldmann, Automated Reasoning lecture notes, 2011, p. 2, citing Baader and Nipkow 1998, ch. 2);
-- `quot` under `StepCompat` is the quotient by a bisimulation equivalence (Rutten, TCS 249 (2000),
-- p. 26 for labelled transition systems, generalized as Prop. 5.8, p. 34), of the OVER leg only, since
-- `quot` replaces UP by the identity; a premise free per face and a taboo over all carriers is a
-- Brouwerian counterexample (Diener, arXiv:1804.05495v3, pp. 6, 11). The pair itself, a partial idempotent beside
-- a relation with per-leg premises tabulated across carriers, was not located as a named structure as
-- of 2026-10-22, searched in 13 theoremsearch queries varied by vocabulary, a text grep of 38 papers on
-- restriction categories, rewriting, coalgebra and constructive reverse mathematics, and nLab.
-- Reading: T-SNAP is the die's first case study, read in the converse of the direction the die was
-- built in: "The entire shape of up and over is what gave rise to the premise of the die to start
-- with" (`ZeroParadox/Die.lean`'s Engineer's Take), and these examples render the snap in the die.
-- "Instance" is too strong: the OVER used is CHOSEN, the run motion of `S` (UP the identity, OVER from
-- each stage `S n` to the next), and carrier, UP and view do not fix OVER (§ XIX,
-- `cover_overs_differ`); that choice is the first step these examples do not justify.
-- Statement: each clause is an `example` below. If a run `S` on a `ZPSemilattice L` has `S 0 = ⊥`
-- (CC-1, `hcc1`) and `S 1 ≠ S 0` (`hocc`), then in its run motion ⊥ of `L` steps elsewhere, and the
-- first step strictly raises in ZP-A's induced order (`t_snap_given`'s triple is `S 0 < S 1` there);
-- ⊥ of `L` is also a landing, but UP is the identity there, so every point is one and that conjunct
-- is free. If moreover `S` is a state sequence (ZP-A's D3, which is `StepRaises` of the run motion),
-- then ⊥ of `L` is in the first trap set and no later stage is ⊥ of `L`. From `hcc1` and `hcov` alone,
-- `BotCovered L`; the per-run converse fails on ℕ (`BotCovered ℕ` holds, and a run meets `hcc1` and
-- `hocc` and not `hcov`). UP is the identity in the run motion, so the corner does
-- not fire (§ II); with UP `phaseClosure` on the boundary model `Phase` and OVER the covers of its
-- floor-below order (`WithBot Ordinal`), the corner fires and the motion climbs. In the other
-- direction, if some motion on `L` steps elsewhere at ⊥ of `L`, some step elsewhere out of ⊥ of `L`
-- carries T-SNAP's triple, and that premise gives neither `hocc` nor a run.
-- Statement: if `S 0 = ⊥` and `S 1 ≠ S 0`, then in the run motion of `S` the point `S 0`, ⊥ of `L`, is a
-- landing (free: UP is the identity), steps to `S 1`, steps elsewhere, and `S 0 < S 1` in ZP-A's
-- induced order.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (S : ℕ → L)
    (hcc1 : S 0 = ZeroParadox.ZPSemilattice.bot) (hocc : S 1 ≠ S 0) :
    let M := ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
      (fun a b => ∃ n, a = S n ∧ b = S (n + 1))
    M.IsLanding (S 0) ∧ M.step (S 0) (S 1) ∧ M.LeavesAt (S 0) ∧
      (letI := ZeroParadox.zpSemilatticeSup L; S 0 < S 1) := by
  intro M
  letI := ZeroParadox.zpSemilatticeSup L
  obtain ⟨hab, -, hj⟩ := ZeroParadox.t_snap_given S hcc1 hocc
  exact ⟨Part.mem_some_iff.2 rfl, ⟨0, rfl, rfl⟩, ⟨S 1, ⟨0, rfl, rfl⟩, hocc⟩,
    hj, fun h => hab (h.symm.trans ((ZeroParadox.ZPSemilattice.join_comm _ _).trans hj))⟩
-- Statement: INVARIANT, no motion in it: T-SNAP's triple at `(a, b)` is `a < b` in ZP-A's induced order;
-- both directions.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (a b : L) :
    (a ≠ b ∧ b ≠ a ∧ ZeroParadox.ZPSemilattice.join a b = b) ↔
      (letI := ZeroParadox.zpSemilatticeSup L; a < b) := by
  letI := ZeroParadox.zpSemilatticeSup L
  constructor
  · rintro ⟨hab, -, hj⟩
    exact ⟨hj, fun h => hab (h.symm.trans ((ZeroParadox.ZPSemilattice.join_comm b a).trans hj))⟩
  · intro h
    obtain ⟨hj, hn⟩ := lt_iff_le_not_ge.1 h
    refine ⟨fun h => hn ?_, fun h => hn ?_, hj⟩
    · subst h; exact ZeroParadox.ZPSemilattice.join_idem a
    · subst h; exact ZeroParadox.ZPSemilattice.join_idem _
-- Statement: ZP-A's D3, `IsStateSequence S`, is `StepRaises` of the run motion of `S` in ZP-A's induced
-- order; both directions.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (S : ℕ → L) :
    ZeroParadox.ZPSemilattice.IsStateSequence S ↔ @ZeroParadox.Motion.StepRaises L
      (ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
        (fun a b => ∃ n, a = S n ∧ b = S (n + 1))) (ZeroParadox.zpSemilatticeSup L).toLE := by
  constructor
  · intro hS
    rintro a b ⟨n, rfl, rfl⟩
    exact ZeroParadox.ZPSemilattice.state_sequence_monotone S hS n
  · intro h
    exact ⟨fun n => S (n + 1), fun n => (h (S n) (S (n + 1)) ⟨n, rfl, rfl⟩).symm⟩
-- Statement: if moreover `S` is a state sequence, every step of the run motion into ⊥ of `L` starts at
-- ⊥ of `L` (the first trap set, by `eq_bot_of_step_to_bot`) and no later stage is ⊥ of `L`. Under the
-- extra hypothesis `IsStateSequence S`, it adds these trap-set and no-return conclusions to
-- `t_snap_given`'s.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (S : ℕ → L) (hS : ZeroParadox.ZPSemilattice.IsStateSequence S)
    (hcc1 : S 0 = ZeroParadox.ZPSemilattice.bot) (hocc : S 1 ≠ S 0) :
    let M := ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
      (fun a b => ∃ n, a = S n ∧ b = S (n + 1))
    (∀ a, M.step a ZeroParadox.ZPSemilattice.bot → a = ZeroParadox.ZPSemilattice.bot) ∧
      ∀ n, S (n + 1) ≠ ZeroParadox.ZPSemilattice.bot := by
  intro M
  letI := ZeroParadox.zpSemilatticeSup L
  letI := ZeroParadox.zpOrderBot L
  have hr : M.StepRaises := by
    rintro a b ⟨n, rfl, rfl⟩
    exact ZeroParadox.ZPSemilattice.state_sequence_monotone S hS n
  have trap : ∀ a, M.step a ⊥ → a = ⊥ := ZeroParadox.Motion.eq_bot_of_step_to_bot hr
  refine ⟨trap, fun n => ?_⟩
  induction n with
  | zero => exact fun h => hocc (h.trans hcc1.symm)
  | succ n ih => exact fun h => ih (trap _ ⟨n + 1, rfl, h.symm⟩)
-- Statement: Q2, OVER run backwards: for a state sequence, in the reversed run motion every step out of
-- ⊥ of `L` ends at ⊥ of `L` (the second trap set, by `eq_bot_of_step_from_bot`).
example {L : Type*} [ZeroParadox.ZPSemilattice L] (S : ℕ → L) (hS : ZeroParadox.ZPSemilattice.IsStateSequence S) :
    letI := ZeroParadox.zpSemilatticeSup L; letI := ZeroParadox.zpOrderBot L;
    ∀ b, (ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
      (fun a b => ∃ n, a = S n ∧ b = S (n + 1))).reverse.step (⊥ : L) b → b = ⊥ := by
  letI := ZeroParadox.zpSemilatticeSup L
  letI := ZeroParadox.zpOrderBot L
  intro b hb
  refine ZeroParadox.Motion.eq_bot_of_step_from_bot (M := (ZeroParadox.Motion.ofTotal (id : L → L)
    (fun _ => rfl) (fun a b => ∃ n, a = S n ∧ b = S (n + 1))).reverse) ?_ b hb
  rintro x y ⟨n, rfl, rfl⟩
  exact ZeroParadox.ZPSemilattice.state_sequence_monotone S hS n
-- Statement: from `hcc1` and `hcov` alone, ⊥ of `L` has a cover in ZP-A's induced order:
-- `BotCovered L`; one way. The proof goes through `t_snap_given_cover`, whose premise `S 1 ≠ S 0`
-- it derives from `hcov`.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (S : ℕ → L)
    (hcc1 : S 0 = ZeroParadox.ZPSemilattice.bot)
    (hcov : letI := ZeroParadox.zpSemilatticeSup L; S 0 ⋖ S 1) :
    letI := ZeroParadox.zpSemilatticeSup L; letI := ZeroParadox.zpOrderBot L;
      ZeroParadox.BotCovered L :=
  ⟨S 1, (ZeroParadox.t_snap_given_cover S hcc1
    (by letI := ZeroParadox.zpSemilatticeSup L; exact hcov.1.ne') hcov).2⟩
-- Statement: GAP, carrier cover against run cover: on ℕ (join `max`, ⊥ = 0), `BotCovered ℕ` holds in
-- ZP-A's induced order while the run `0, 2, 2, …` meets `hcc1` and `hocc` and not `hcov`.
example :
    let S : ℕ → ℕ := fun n => match n with | 0 => 0 | _ + 1 => 2
    @ZeroParadox.BotCovered ℕ (ZeroParadox.zpSemilatticeSup ℕ).toPartialOrder
        (ZeroParadox.zpOrderBot ℕ) ∧
      S 0 = ZeroParadox.ZPSemilattice.bot ∧ S 1 ≠ S 0 ∧
      ¬ @CovBy ℕ (ZeroParadox.zpSemilatticeSup ℕ).toLT (S 0) (S 1) := by
  intro S
  have key : ∀ a b : ℕ, @LT.lt ℕ (ZeroParadox.zpSemilatticeSup ℕ).toLT a b ↔ a < b := by
    intro a b
    show (max a b = b ∧ ¬ max b a = a) ↔ a < b
    omega
  refine ⟨⟨1, (key 0 1).2 (by decide), fun c h1 h2 => ?_⟩, rfl, by decide, fun h => ?_⟩
  · have h1' := (key 0 c).1 h1
    have h2' := (key c 1).1 h2
    clear h1 h2
    omega
  · exact h.2 (c := 1) ((key 0 1).2 (by decide)) ((key 1 2).2 (by decide))
-- Statement: BRIDGE across the GAP above, one way. The GAP stands for an arbitrary run; the bridge
-- supplies one run from a tape. The tape's randomness is a hypothesis on `w`, its measure sits
-- beside the die (§ XXVIII), and ⊥ of `L` is not claimed random.
#check @ZeroParadox.snap_of_firstStep_MLRandom    -- Statement: if ⊥ of `L` has a first step in ZP-A's induced order (`BotHasFirstStep L`) and `w` is Martin-Löf random for `trials p hp` with `0 < p`, then some `φ` and firing proof `hw` make `φ ∘ firedRun w hw` a state sequence meeting `hcc1`, `hocc` and `hcov`; one way
#check @ZeroParadox.linearMaxZPS_snap_target      -- Statement: if `α` is linearly ordered with least element `b`, `b ⋖ a`, and `w` is as above, then under join `max` the run's `S 1` covers `b` in `α`'s order and equals `a`; one way
#check @ZeroParadox.phase_snap_of_MLRandom        -- Statement: CORNER leg: if `w` is as above, then on `WithBot Ordinal` under join `max` some run starting at ⊥ of `WithBot Ordinal` has `S 1` covering that ⊥, equal to the snap `↑0`, different from `↑ε₀`, and sent to `↑ε₀` by `phaseUpAndOver.up`; one way
#check @ZeroParadox.epsilonOrZero_snap_of_MLRandom -- Statement: COVER leg: if `w` is as above, then on `EpsilonOrZero` (0 of `Ordinal` and the fixed points of `ω^·`) under join `max` some run starting at `epsilonOrZero_bot`, ⊥ of `EpsilonOrZero` (value 0 of `Ordinal`), has `S 1` covering it in `EpsilonOrZero`'s subtype order with value ε₀, which is not 0 of `Ordinal`; one way
#check @ZeroParadox.phase_snap_of_fires            -- Statement: the CORNER leg for every firing tape, no randomness hypothesis, with the map fixed (`phaseSnapMap`); one way
#check @ZeroParadox.epsilonOrZero_snap_of_fires    -- Statement: the COVER leg for every firing tape, no randomness hypothesis, with the map fixed (`epsilonOrZeroSnapMap`); one way
#check @ZeroParadox.epsilonOrZeroIsoLanding_spec  -- Statement: RELATION: the order isomorphism from `EpsilonOrZero` to the landings of `phaseUpAndOver.up` sends 0 of `Ordinal` to ⊥ of `WithBot Ordinal` (not to `↑0`) and ε₀ to `↑ε₀`, and carries the cover `0 ⋖ ε₀` to a cover among the landings
-- Reading: CARRIER, two views of one step, neither THE view. On the full carrier the first step
-- lands on `↑0` and `↑ε₀` is one UP further (the corner); on the view of landings the first step is
-- ε₀ itself (the cover). The isomorphism is the relation; in neither is ε₀ the floor: it is reached
-- from the floor by a step and then UP in the first, by one step in the second.
-- Statement: the other direction: if a motion on `L` steps elsewhere at ⊥ of `L`, some step `⊥ → b`
-- carries T-SNAP's triple at `(⊥, b)`. No landing hypothesis is used, so the UP leg plays no part.
example {L : Type*} [ZeroParadox.ZPSemilattice L] (M : ZeroParadox.Motion L)
    (hl : M.LeavesAt (ZeroParadox.ZPSemilattice.bot : L)) :
    ∃ b, M.step ZeroParadox.ZPSemilattice.bot b ∧
      (ZeroParadox.ZPSemilattice.bot ≠ b ∧ b ≠ ZeroParadox.ZPSemilattice.bot ∧
        ZeroParadox.ZPSemilattice.join ZeroParadox.ZPSemilattice.bot b = b) :=
  let ⟨b, hs, hne⟩ := hl
  ⟨b, hs, ZeroParadox.t_snap_given
    (fun n => match n with | 0 => ZeroParadox.ZPSemilattice.bot | _ + 1 => b) rfl hne⟩
-- Statement: GAP, a point fact against an index fact: stepping elsewhere at `S 0` does not give `hocc`.
-- The run `c₀, c₀, c₁, c₁, …` on `MachinePhase` starts at ⊥ of `MachinePhase`, steps elsewhere at `S 0`
-- in its run motion, and has `S 1 = S 0`.
example :
    let S : ℕ → ZeroParadox.MachinePhase := fun n => match n with
      | 0 => ZeroParadox.c₀ | 1 => ZeroParadox.c₀ | _ + 2 => ZeroParadox.c₁
    S 0 = ZeroParadox.ZPSemilattice.bot ∧
      (ZeroParadox.Motion.ofTotal (id : ZeroParadox.MachinePhase → ZeroParadox.MachinePhase)
        (fun _ => rfl) (fun a b => ∃ n, a = S n ∧ b = S (n + 1))).LeavesAt (S 0) ∧ S 1 = S 0 := by
  intro S
  exact ⟨rfl, ⟨ZeroParadox.c₁, ⟨1, rfl, rfl⟩, (by decide : ZeroParadox.c₁ ≠ ZeroParadox.c₀)⟩, rfl⟩
-- Statement: GAP, no run: on `MachinePhase` with UP the identity and OVER the single step `c₀ → c₁`, ⊥
-- of `MachinePhase` steps elsewhere and no sequence is a run.
example :
    let M := ZeroParadox.Motion.ofTotal (id : ZeroParadox.MachinePhase → ZeroParadox.MachinePhase)
      (fun _ => rfl) (fun a b => a = ZeroParadox.c₀ ∧ b = ZeroParadox.c₁)
    M.LeavesAt ZeroParadox.c₀ ∧ ¬ ∃ S : ℕ → ZeroParadox.MachinePhase, M.IsRun S := by
  intro M
  refine ⟨⟨ZeroParadox.c₁, ⟨rfl, rfl⟩, by decide⟩, ?_⟩
  rintro ⟨S, hS⟩
  exact absurd ((hS 1).1.symm.trans (hS 0).2) (by decide)
-- Statement: the face on `MachinePhase`, the run `c₀, c₁, c₁, …` (`t_snap_derived`'s): a state
-- sequence; in its run motion ⊥ of `MachinePhase` (`c₀`) is a landing that steps elsewhere, `c₁` steps to
-- itself only, the corner does not fire, no later stage is `c₀`, and `BotCovered` holds.
example :
    let S : ℕ → ZeroParadox.MachinePhase := fun n => match n with
      | 0 => ZeroParadox.c₀ | _ + 1 => ZeroParadox.c₁
    let M := ZeroParadox.Motion.ofTotal (id : ZeroParadox.MachinePhase → ZeroParadox.MachinePhase)
      (fun _ => rfl) (fun a b => ∃ n, a = S n ∧ b = S (n + 1))
    ZeroParadox.ZPSemilattice.IsStateSequence S ∧ M.IsLanding ZeroParadox.c₀ ∧ M.LeavesAt ZeroParadox.c₀ ∧
      M.SelfOnlyAt ZeroParadox.c₁ ∧ ¬ M.Corner ∧ (∀ n, S (n + 1) ≠ ZeroParadox.ZPSemilattice.bot) ∧
      (letI := ZeroParadox.zpSemilatticeSup ZeroParadox.MachinePhase;
        letI := ZeroParadox.zpOrderBot ZeroParadox.MachinePhase;
        ZeroParadox.BotCovered ZeroParadox.MachinePhase) := by
  intro S M
  refine ⟨⟨fun _ => ZeroParadox.c₁, fun n => by cases n <;> rfl⟩, Part.mem_some_iff.2 rfl,
    ⟨ZeroParadox.c₁, ⟨0, rfl, rfl⟩, by decide⟩, ⟨⟨1, rfl, rfl⟩, ?_⟩,
    fun ⟨_, _, _, _, _, hz, hzb⟩ => hzb (Part.mem_some_iff.1 hz),
    fun n h => (by decide : ZeroParadox.c₁ ≠ ZeroParadox.c₀) h, ?_⟩
  · rintro b ⟨n, hn, hb⟩
    cases n with
    | zero => exact absurd hn (by decide : ZeroParadox.c₁ ≠ ZeroParadox.c₀)
    | succ k => exact hb
  · letI := ZeroParadox.zpSemilatticeSup ZeroParadox.MachinePhase
    letI := ZeroParadox.zpOrderBot ZeroParadox.MachinePhase
    refine ⟨ZeroParadox.c₁, ⟨rfl, by decide⟩, fun c h1 h2 => ?_⟩
    cases c
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
-- Statement: the same cells on `OntologicalStates` (⊥ of `OntologicalStates` is `null`), run
-- `null, exist, exist, …`.
example :
    let S : ℕ → ZeroParadox.OntologicalStates := fun n => match n with
      | 0 => .null | _ + 1 => .exist
    let M := ZeroParadox.Motion.ofTotal
      (id : ZeroParadox.OntologicalStates → ZeroParadox.OntologicalStates)
      (fun _ => rfl) (fun a b => ∃ n, a = S n ∧ b = S (n + 1))
    ZeroParadox.ZPSemilattice.IsStateSequence S ∧ S 0 = ZeroParadox.ZPSemilattice.bot ∧
      M.IsLanding .null ∧ M.LeavesAt .null ∧ M.SelfOnlyAt .exist ∧ ¬ M.Corner ∧
      (∀ n, S (n + 1) ≠ ZeroParadox.ZPSemilattice.bot) ∧
      (letI := ZeroParadox.zpSemilatticeSup ZeroParadox.OntologicalStates;
        letI := ZeroParadox.zpOrderBot ZeroParadox.OntologicalStates;
        ZeroParadox.BotCovered ZeroParadox.OntologicalStates) := by
  intro S M
  refine ⟨⟨fun _ => .exist, fun n => by cases n <;> rfl⟩, rfl, Part.mem_some_iff.2 rfl,
    ⟨.exist, ⟨0, rfl, rfl⟩, by decide⟩, ⟨⟨1, rfl, rfl⟩, ?_⟩,
    fun ⟨_, _, _, _, _, hz, hzb⟩ => hzb (Part.mem_some_iff.1 hz),
    fun n h => (by decide : ZeroParadox.OntologicalStates.exist ≠ .null) h, ?_⟩
  · rintro b ⟨n, hn, hb⟩
    cases n with
    | zero => exact absurd hn (by decide : ZeroParadox.OntologicalStates.exist ≠ .null)
    | succ k => exact hb
  · letI := ZeroParadox.zpSemilatticeSup ZeroParadox.OntologicalStates
    letI := ZeroParadox.zpOrderBot ZeroParadox.OntologicalStates
    refine ⟨.exist, ⟨rfl, by decide⟩, fun c h1 h2 => ?_⟩
    cases c
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
-- Statement: the snap's UP leg at the boundary model: `phaseBelowCoverMotion` (UP `phaseClosure`, OVER
-- the covers of `WithBot Ordinal`) climbs and its corner fires (`climb_corner`). The proof's climb
-- runs from the landing `floor`, the point sent to ⊥ of `WithBot Ordinal`, over the cover to the
-- snap `up 0`, then UP to `up ε₀`, which is neither the snap (`epsilon0_ne_zero`) nor `floor`. The statement names
-- `phaseBelowCoverMotion`, which measures `[propext, Classical.choice, Quot.sound]`, and its UP
-- `phaseClosure` measures the same, through Mathlib's `Ordinal` order and fixed-point theory, while
-- `phaseEquivWithBot` measures `[propext, Quot.sound]` (`ZeroParadox/Multihomed/BoundaryOrder.lean`'s
-- PurityCheck); the type `Ordinal` itself measures `[propext, Quot.sound]`
-- (`ZeroParadox/Ordinal/OrdinalChoiceEssential.lean`'s PurityCheck).
example : ZeroParadox.phaseBelowCoverMotion.Climb ∧ ZeroParadox.phaseBelowCoverMotion.Corner := by
  have h : ZeroParadox.phaseBelowCoverMotion.Climb := by
    refine ⟨ZeroParadox.Phase.floor, ZeroParadox.snap, ZeroParadox.Phase.up ZeroParadox.epsilonZero,
      Part.mem_some_iff.2 rfl, ZeroParadox.phase_floor_covBy_snap, ?_, ?_, ?_⟩
    · exact Part.mem_some_iff.2 (congrArg ZeroParadox.Phase.up
        (ZeroParadox.epsilon0_eq_nfp_bot.trans (congrArg _ Ordinal.bot_eq_zero)))
    · exact fun e => ZeroParadox.epsilon0_ne_zero (ZeroParadox.Phase.up.inj e)
    · exact fun e => ZeroParadox.Phase.noConfusion e
  exact ⟨h, ZeroParadox.Motion.climb_corner _ h⟩
-- Reading: Q1 and Q2 restate, as answers to the two-pole questions, the `Statement:` examples above
-- and the CONTROLs below, which carry every conditional here; this gloss adds no claim of its own.
-- Q1: if `hcc1` and `hocc`, ⊥ of `L` is the source the run leaves (the constant run at ⊥ of
-- `L`, a CONTROL below, never leaves); if moreover `S` is a state sequence, it never re-enters, and in
-- the two-state runs above (`c₀, c₁, c₁, …` and `null, exist, exist, …`) the other end (`c₁`, `exist`)
-- is where the run stays, stepping to itself only.
-- Q2: if `S` is a state sequence, then run backwards (`reverse`), ⊥ of `L` is in the second trap set:
-- every step from it stays at it (CONTROL below: without that premise, on ℕ it fails).
-- INVARIANT: UP (`reverse` keeps it) and the equivalence of T-SNAP's triple with `<`.
-- Statement: CONTROL for Q2's premise: on ℕ (join `max`, ⊥ = 0) the run `0, 1, 0, 1, …` is not a
-- state sequence, and its reversed run motion steps from 0 to 1.
example :
    (ZeroParadox.Motion.ofTotal (id : ℕ → ℕ) (fun _ => rfl)
      (fun a b => ∃ n, a = n % 2 ∧ b = (n + 1) % 2)).reverse.step 0 1 ∧
    ¬ ZeroParadox.ZPSemilattice.IsStateSequence (fun n : ℕ => n % 2) :=
  ⟨⟨1, rfl, rfl⟩, fun ⟨e, he⟩ => by have := he 1; simp [ZeroParadox.ZPSemilattice.join] at this; omega⟩
-- Statement: CONTROL, `tsnap_holds_but_nothing_moves`: T-SNAP's triple holds on `MachinePhase` while in
-- `ofFun stuckPhase` every phase steps to itself only, so ⊥ of `MachinePhase` does not step elsewhere.
example : (ZeroParadox.c₀ ≠ ZeroParadox.c₁ ∧ ZeroParadox.c₁ ≠ ZeroParadox.c₀ ∧
      ZeroParadox.ZPSemilattice.join ZeroParadox.c₀ ZeroParadox.c₁ = ZeroParadox.c₁) ∧
    (∀ p, (ZeroParadox.Motion.ofFun ZeroParadox.stuckPhase).SelfOnlyAt p) ∧
    ¬ (ZeroParadox.Motion.ofFun ZeroParadox.stuckPhase).LeavesAt ZeroParadox.c₀ :=
  ⟨ZeroParadox.tsnap_holds_but_nothing_moves.1,
    fun p => (ZeroParadox.Motion.selfOnlyAt_ofFun_iff ZeroParadox.stuckPhase p).2 rfl,
    fun h => ZeroParadox.Motion.not_selfOnlyAt_and_leavesAt _ ZeroParadox.c₀
      ⟨(ZeroParadox.Motion.selfOnlyAt_ofFun_iff ZeroParadox.stuckPhase ZeroParadox.c₀).2 rfl, h⟩⟩
-- Statement: CONTROL: the constant run at ⊥ of any `L`: in its run motion ⊥ of `L` steps to itself only
-- and does not step elsewhere.
example {L : Type*} [ZeroParadox.ZPSemilattice L] :
    let M := ZeroParadox.Motion.ofTotal (id : L → L) (fun _ => rfl)
      (fun a b => ∃ _ : ℕ, a = ZeroParadox.ZPSemilattice.bot ∧ b = ZeroParadox.ZPSemilattice.bot)
    M.SelfOnlyAt ZeroParadox.ZPSemilattice.bot ∧ ¬ M.LeavesAt ZeroParadox.ZPSemilattice.bot := by
  intro M
  have hs : M.SelfOnlyAt ZeroParadox.ZPSemilattice.bot := ⟨⟨0, rfl, rfl⟩, fun _ ⟨_, _, hb⟩ => hb⟩
  exact ⟨hs, fun h => ZeroParadox.Motion.not_selfOnlyAt_and_leavesAt _ _ ⟨hs, h⟩⟩
-- Statement: CONTROL, an ordered field (ℝ is one), in the field's OWN linear order: it has no
-- `OrderBot`, so `BotCovered` is not stated in that order (neither member nor non-member); no pair is
-- a cover (`not_covBy_of_denselyOrdered`); and the field's 0 has no first step (`axb1_fails_in_ordered_field`). `hcov`
-- is typed in the order a `ZPSemilattice` induces, not this one, so this control is silent on `hcov`.
example {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (S : ℕ → F) :
    IsEmpty (OrderBot F) ∧ ¬ (S 0 ⋖ S 1) ∧ ¬ ZeroParadox.HasFirstStep (0 : F) :=
  ⟨⟨fun h => by letI := h; exact not_lt.2 (bot_le : (⊥ : F) ≤ ⊥ - 1) (sub_one_lt ⊥)⟩,
    not_covBy_of_denselyOrdered, ZeroParadox.axb1_fails_in_ordered_field⟩
-- Statement: CONTROL, `Unit`: `hocc` has no member and no motion on `Unit` steps elsewhere.
example : (¬ ∃ S : ℕ → Unit, S 1 ≠ S 0) ∧ ∀ M : ZeroParadox.Motion Unit, ¬ M.LeavesAt () :=
  ⟨fun ⟨_, h⟩ => h rfl, fun _ ⟨_, _, h⟩ => h rfl⟩
-- Statement: CONTROL, `Fin 3` in its own order (⊥ = 0): the run `0, 2, 2, …` has `hocc` and steps
-- elsewhere at `S 0` in its run motion, and `S 1` does not cover `S 0` (1 lies between).
example :
    let S : ℕ → Fin 3 := fun n => match n with | 0 => 0 | _ + 1 => 2
    S 1 ≠ S 0 ∧ (ZeroParadox.Motion.ofTotal (id : Fin 3 → Fin 3) (fun _ => rfl)
      (fun a b => ∃ n, a = S n ∧ b = S (n + 1))).LeavesAt (S 0) ∧ ¬ (S 0 ⋖ S 1) := by
  intro S
  exact ⟨by decide, ⟨2, ⟨0, rfl, rfl⟩, by decide⟩, fun h => h.2 (c := 1) (by decide) (by decide)⟩

/-! ### § XXIV. A motion as a coalgebra for `Part × Set` -/
#check @ZeroParadox.Motion.structMap             -- Statement: `x ↦ (up x, {b | step x b})`
#check @ZeroParadox.Motion.toCoalgebra           -- Statement: a motion as a Mathlib `Endofunctor.Coalgebra` for `FunctorToTypes.prod (ofTypeFunctor Part) (ofTypeFunctor Set)`
#check @ZeroParadox.Motion.motionEquiv           -- Statement: motions on `α` are equivalent to maps `α → Part α × Set α` whose `Part` component satisfies `up_idem`'s law
#check @ZeroParadox.Motion.coalgHom_iff          -- Statement: a coalgebra homomorphism with underlying map `f` exists iff `f` carries steps to steps, has the back clause and has `UpStrict`; both directions
#check @ZeroParadox.Motion.idem_of_surj          -- Statement: along an onto map making the `Part` square commute, the law is carried forward
#check @ZeroParadox.Motion.idem_of_inj           -- Statement: along a one-to-one such map, the law is reflected
-- Statement: CONTROLS in `ZeroParadox/Die.lean` § XX: a structure map on `Bool` failing the law; the
-- swap on `Bool` mapped onto `Unit` (not reflected along onto); the map out of `Empty` into the swap
-- (not carried forward along one-to-one); a strict map that is no coalgebra homomorphism.
-- Reading (cited, not claimed): Rutten, "Universal coalgebra", TCS 249 (2000): coalgebras p. 8,
-- homomorphisms of transition systems p. 10; a covariety is a class closed under subsystems,
-- homomorphic images and sums (p. 7; Theorem 17.3, p. 64). `idem_of_inj` and `idem_of_surj` give the
-- first two closures for the `up_idem` law; sums are not built here, so no covariety is claimed. The
-- powerset functor has no final coalgebra (p. 43); a final coalgebra for `Part × Set` is not stated.
-- A coalgebra whose structure map has an idempotent component was not located as of 2026-10-28 (the
-- search is recorded under `Motion` in `LEAN_CUSTOM_REGISTRY.md`).

/-! ### § XXV. Observation as a parameter: a motion paired with a map out of it -/
-- Reading: each entry takes the observation as an argument (a strict map `φ`, or `obs : α → O`) and is
-- about the pair; none states that a motion alone is or is not observable.
#check @ZeroParadox.Motion.Hom.upCompat_ker      -- Statement: the kernel of a strict map is UP-compatible
#check @ZeroParadox.Motion.Hom.stepCompat_ker    -- Statement: with the back clause, that kernel is step-compatible
#check @ZeroParadox.Motion.mkHom                 -- Statement: for an UP-compatible setoid, the class map is a strict map into `quotUp`
#check @ZeroParadox.Motion.mkHom_stepBack        -- Statement: if the setoid is also step-compatible, the class map has the back clause
#check @ZeroParadox.Motion.mkHom_surjective      -- Statement: the class map is onto
-- Reading: a strict map with the back clause (the observer) gives a compatible kernel, and a
-- compatible setoid gives such a map onto its quotient (what the observer shows; the observed
-- motion is the source; Rutten's homomorphic image, or quotient, TCS 249 (2000), p. 10).
-- How this relates to Rutten's Proposition* 5.7 and Proposition 5.8
-- (pp. 33–34) is in the Readings on `Hom.stepCompat_ker` and `mkHom_stepBack`
-- (`ZeroParadox/Die.lean` § XXI); the bisimulation half of 5.7 for `Part × Set` is `isBisim_ker`, § XXVI below.
#check @ZeroParadox.Motion.Hom.upTotal_iff       -- Statement: along an onto strict map, UP total in the source iff in the target
#check @ZeroParadox.Motion.Hom.hasLanding_iff    -- Statement: along an onto strict map, a landing in the source iff one in the target
#check @ZeroParadox.Motion.LaxHom.noStepAt_iff   -- Statement: along a lax map with the back clause, no step at `y` iff none at its image
#check @ZeroParadox.Motion.Hom.corner_of_image   -- Statement: along an onto strict map with the back clause, a corner in the target gives one in the source
#check @ZeroParadox.Motion.Hom.climb_of_image    -- Statement: along an onto strict map with the back clause, a climb in the target gives one in the source
#check @ZeroParadox.Motion.LaxHom.leavesAt_of_image -- Statement: along a lax map with the back clause, stepping elsewhere at the image gives it at `y`
#check @ZeroParadox.Motion.LaxHom.selfOnlyAt     -- Statement: along a lax map with the back clause, stepping to itself only at `y` gives it at the image
-- Statement: NO-GO `example`s, each a strict onto map with the back clause, in `ZeroParadox/Die.lean`
-- § XXI: on `Fin 4` a climb is seen as a loop (a climb not carried forward, a loop not reflected); on
-- `Bool` a loop is seen as a stutter (a loop and a corner not carried forward, stepping to itself
-- only not reflected). Reading: under these hypotheses the loop transfers in neither direction.
#check @ZeroParadox.Motion.quot_leavesAt_iff     -- Statement: with a step-compatible kernel of `obs`, the class of `a` steps elsewhere iff `a` has a successor with a different observation
#check @ZeroParadox.Motion.leavesAt_of_quot      -- Statement: under the same hypothesis, if the class of `a` steps elsewhere, `a` does
#check @ZeroParadox.Motion.stepCompat_ker_of_injective -- Statement: the kernel of a one-to-one `obs` is step-compatible
-- Statement: CONTROL, a one-to-one observation: the class of `a` steps elsewhere iff `a` does.
example {α O : Type} (M : ZeroParadox.Motion α) (obs : α → O) (hi : Function.Injective obs) (a : α) :
    (M.quot (Setoid.ker obs)).LeavesAt (Quotient.mk _ a) ↔ M.LeavesAt a := by
  rw [ZeroParadox.Motion.quot_leavesAt_iff M obs
    (ZeroParadox.Motion.stepCompat_ker_of_injective M obs hi)]
  exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, fun e => h (e ▸ rfl)⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, fun e => h (hi e)⟩⟩
-- Statement: CONTROL, a constant observation: no class steps elsewhere.
example {α O : Type} (M : ZeroParadox.Motion α) (o : O) (a : α) :
    ¬ (M.quot (Setoid.ker fun _ : α => o)).LeavesAt (Quotient.mk _ a) := by
  rintro ⟨Y, -, hne⟩
  induction Y using Quotient.ind
  exact hne (Quotient.sound rfl)
-- Statement: `Stutters f obs` (`ZeroParadox/Computability/Occurrence.lean`) gives that no class of the
-- quotient of `ofPartialFun f` by the kernel of `obs` steps elsewhere.
example {σ O : Type} (f : σ → Option σ) (obs : σ → O) (h : ZeroParadox.Stutters f obs) (a : σ) :
    ¬ ((ZeroParadox.Motion.ofPartialFun f).quot (Setoid.ker obs)).LeavesAt (Quotient.mk _ a) := by
  rintro ⟨Y, ⟨a', b, hs, ha', rfl⟩, hne⟩
  exact hne (Quotient.sound ((h a' b hs).trans (Quotient.exact ha')))
-- Statement: with decidable equality on `O`, the converse holds as well; both directions.
example {σ O : Type} [DecidableEq O] (f : σ → Option σ) (obs : σ → O) :
    ZeroParadox.Stutters f obs ↔
      ∀ a, ¬ ((ZeroParadox.Motion.ofPartialFun f).quot (Setoid.ker obs)).LeavesAt (Quotient.mk _ a) := by
  refine ⟨fun h a => ?_, fun h s s' hs => ?_⟩
  · rintro ⟨Y, ⟨a', b, hs, ha', rfl⟩, hne⟩
    exact hne (Quotient.sound ((h a' b hs).trans (Quotient.exact ha')))
  · cases decEq (obs s') (obs s) with
    | isTrue e => exact e
    | isFalse e => exact (h s ⟨Quotient.mk _ s', ⟨s, s', hs, rfl, rfl⟩, fun q => e (Quotient.exact q)⟩).elim
-- Statement: the converse for every `O : Type` gives double-negation elimination: `Bool`, `true ↦ false`,
-- observed in `Prop` as `true ↦ True`, `false ↦ P`.
example (H : ∀ (σ O : Type) (f : σ → Option σ) (obs : σ → O),
      (∀ a, ¬ ((ZeroParadox.Motion.ofPartialFun f).quot (Setoid.ker obs)).LeavesAt
        (Quotient.mk _ a)) → ZeroParadox.Stutters f obs)
    (P : Prop) : ¬¬P → P := by
  intro hnn
  have hq : ∀ a, ¬ ((ZeroParadox.Motion.ofPartialFun fun b : Bool => cond b (some false) none).quot
      (Setoid.ker fun b : Bool => cond b True P)).LeavesAt (Quotient.mk _ a) := by
    rintro a ⟨Y, ⟨a', b, hs, ha', rfl⟩, hne⟩
    change cond a' (some false) none = some b at hs
    cases a' <;> cases b
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · exact hnn fun hp => hne (ha' ▸ Quotient.sound (show P = True from eq_true hp))
    · exact absurd hs (by decide)
  exact of_eq_true (show P = True from H Bool Prop _ _ hq true false rfl)
-- Reading: so the converse is classified STATEMENT-CARRIED: from decidable equality on `O` it is
-- proved by cases on `decEq` (a named copy of that proof printed `[propext, Quot.sound]`, measured
-- 2026-11-19; no `#print axioms` reaches this `example`), and stated for every `O` it is a taboo
-- (double-negation elimination).
-- Statement: `carry` (`ZeroParadox/Computability/Occurrence.lean`) under `Prod.fst`: the kernel is
-- step-compatible, every state steps elsewhere, and no class of the quotient does.
example :
    (ZeroParadox.Motion.ofPartialFun ZeroParadox.carry).StepCompat (Setoid.ker Prod.fst) ∧
    (∀ p, (ZeroParadox.Motion.ofPartialFun ZeroParadox.carry).LeavesAt p) ∧
    ∀ p, ¬ ((ZeroParadox.Motion.ofPartialFun ZeroParadox.carry).quot (Setoid.ker Prod.fst)).LeavesAt
      (Quotient.mk _ p) := by
  refine ⟨?_, fun p => ⟨(p.1, p.2 + 1), rfl, fun h => by simpa using congrArg Prod.snd h⟩, ?_⟩
  · intro a a' b (r : a.1 = a'.1) (hs : ZeroParadox.carry a = some b)
    refine ⟨(a'.1, a'.2 + 1), rfl, ?_⟩
    simp only [ZeroParadox.carry, Option.some.injEq] at hs
    show b.1 = a'.1
    rw [← hs]; exact r
  · rintro p ⟨Y, ⟨a', b, hs, ha', rfl⟩, hne⟩
    exact hne (Quotient.sound ((ZeroParadox.carry_stutters a' b hs).trans (Quotient.exact ha')))
-- Reading: when the kernel of the observation is step-compatible, stepping elsewhere is reflected by
-- the observation (`leavesAt_of_quot`) and, by `carry`, not carried forward.
-- Reading: the weighted observer (`ZeroParadox/Information/Dial.lean` § XII): lumping, `Lumps`, is to a
-- supplied Markov kernel what `StepCompat` is to the steps.
#check @ZeroParadox.lumps_deterministic_iff      -- Statement: with measurable singletons on the target, the deterministic kernel of measurable `g` lumps along measurable `f` to that of measurable `g'` iff `f (g a) = g' (f a)` for every `a`; both directions (that semiconjugacy is a strict map `ofFun g → ofFun g'`: `Motion.semiconj_iff_exists_hom`; a `RelHom` of the steps: `Motion.semiconj_iff_exists_relHom`)
#check @ZeroParadox.lumps_iff_runLaw_map         -- Statement: for measurable `f`, `K` lumps to `L` along `f` iff from every start the observed run has the law of the `L`-chain; both directions
#check @ZeroParadox.chainLaw_map_of_lumps        -- Statement: if `K` lumps to `L` along measurable `f`, from every initial probability law `μ` the observed run has the law of the `L`-chain from `μ.map f`; one way
#check @ZeroParadox.stepCompat_supp_of_fiberConst -- Statement: on a countable carrier, lumpable weights make the support die step-compatible; one way (`suppControlKernel_stepCompat_not_fiberConst`: a step-compatible support die, weights that do not lump)
#check @ZeroParadox.quot_leavesAt_of_ae          -- Statement: if `K` is subordinate to `M` and lumps along `f`, the kernel of `f` is step-compatible, and almost every observed run changes value, the class of `x₀` steps elsewhere in the quotient; one way
#check @ZeroParadox.lumps_id_of_upStepInvariant  -- Statement: on a carrier with measurable singletons, with a total idempotent UP `r` and `UpStepInvariant`, a subordinate Markov kernel lumps along `r` to the identity kernel
#check @ZeroParadox.ae_landing_const             -- Statement: on a carrier with measurable singletons, with a measurable total idempotent UP `r` and `UpStepInvariant`, under a subordinate Markov kernel almost every run from `x₀` has `r (x n) = r x₀` at every `n`
#check @ZeroParadox.isReversible_map_of_lumps    -- Statement: if `K` is reversible w.r.t. `π` (Mathlib `Kernel.IsReversible`) and lumps to `L` along measurable `f`, `L` is reversible w.r.t. `π.map f`; one way
#check @ZeroParadox.a4_direction_erased          -- Statement: the rotation of `Fin 4` is reversible w.r.t. no probability measure and lumps along parity to the swap of `Bool`, which is reversible w.r.t. the counting measure on `Bool`
#check @ZeroParadox.chainLaw_coarse3_reverse     -- Statement: on a finite carrier with measurable singletons, if the Markov kernel `K` is reversible w.r.t. the initial probability law, every measurable observer with measurable singletons on its target puts equal mass on `{(a, b, c)}` and `{(c, b, a)}` at times 0, 1, 2 (the full law at every window of consecutive times is `chainLaw_window_map_reverse`)
#check @ZeroParadox.chainLaw_coarseN_reverse     -- Statement: on a finite carrier with measurable singletons, if the Markov kernel `K` is reversible w.r.t. the initial probability law `μ`, every measurable observer (lumpable or not) with measurable singletons on its target puts, for every `n`, equal mass on `{a}` and `{a ∘ Fin.rev}` at times 0, …, n
#check @ZeroParadox.chainLaw_window_map_reverse  -- Statement: on a finite carrier with measurable singletons, if the Markov kernel `K` is reversible w.r.t. the initial probability law `μ`, then for every measurable observer, every start `t` and every `n`, the law of the observed window at times t, …, t + n equals the law of its reversal, as measures
#check @ZeroParadox.coarse_graining_trade        -- Statement: both directions: `rot4` is reversible w.r.t. no probability measure and lumps along parity to the swap of `Bool`, reversible w.r.t. some probability measure; and `chainLaw_window_map_reverse`'s statement, with all its premises, for every finite carrier
#check @ZeroParadox.symWalk_lumps                -- Statement: along every additive map `φ` between discrete abelian groups, the symmetric walk `symWalk s` lumps to `symWalk (φ s)` (`ZeroParadox/Information/Dial.lean` § XIV)
#check @ZeroParadox.symWalk_reversible           -- Statement: on a discrete abelian group, for every `s` and every measure `μ` (not only a probability measure) with `μ.map (· + s) = μ`, the symmetric walk `symWalk s` is reversible w.r.t. `μ` (Mathlib `Kernel.IsReversible`) (`ZeroParadox/Information/Dial.lean` § XIV)
#check @ZeroParadox.zoom_rot_lumps               -- Statement: the rotation `x ↦ x + 1` on `ZMod (2^(n+1))` lumps along `zoom n` (forget the top binary digit) to the rotation on `ZMod (2^n)`
#check @ZeroParadox.topBit_eq_uniformOn_cell     -- Statement: `topBit (2 ^ n) c` is the uniform law on the fibre of `zoom n` through `c`
#check @ZeroParadox.shr8_not_lumps               -- Statement: CONTROL, the right shift on `ZMod 8` lumps along `zoom 2` to no kernel on `ZMod 4`
#check @ZeroParadox.zoom_last_step_erases_arrow  -- Statement: the rotation on `ZMod 4` is reversible w.r.t. no probability measure and lumps along `zoom 1` to the flip on `ZMod 2`, reversible w.r.t. the uniform law
#check @ZeroParadox.parity4_eq_zoom              -- Statement: on `Fin 4 = ZMod 4`, `parity4 x` is `decide (zoom 1 x = 1)`
#check @ZeroParadox.log2Band_two_charts          -- Statement: for every `k : ℤ`, the nonzero absolute values of ℝ fill the band `[2 ^ k, 2 ^ (k + 1))` of `Int.log 2` (`ZeroParadox/Information/Dial.lean` § XV; Mathlib's Galois coinsertion `Int.zpowLogGi`) and meet its interior, while the nonzero norms of `ℚ_[2]` meet it exactly at `2 ^ k` (`ZeroParadox/Givens.lean`)
#check @ZeroParadox.absorb4_not_sigma_reversible -- Statement: no involution reverses the steps of `Motion.ofFun absorb4` (§ XIV's shape), while its kernel is reversible w.r.t. every measure on its fixed points (`absorb4_reversible`)
#check @ZeroParadox.Motion.dom_factor            -- Statement: if the kernel of `obs` is UP-compatible, UP-definedness is `D ∘ obs` for some `D`
#check @ZeroParadox.Motion.registeredDecidable_of_factor -- Statement: if UP-definedness is `D ∘ obs` and `D` is decided at every point, registration is decided
#check @ZeroParadox.Motion.upCompat_ker_dom      -- Statement: the kernel of the definedness map `a ↦ (up a).Dom` is UP-compatible
-- Statement: CONTROL, the constant observation on `Bool` with UP defined at `true` only:
-- `ZeroParadox/Die.lean` § XXI's last `example`. Reading: these are sufficient conditions for deciding
-- registration through an observation; the definedness map always meets the first hypothesis, so the
-- content is in `D` being decided.

/-! ### § XXVI. Weak pullbacks for `Part × Set`, and bisimulations of motions -/
#check @ZeroParadox.IsWeakPullback              -- Statement: the square commutes and every commuting cone has some mediating map
#check @ZeroParadox.PreservesWeakPullbacks      -- Statement: `F` sends every `IsWeakPullback` square to one
#check @ZeroParadox.PreservesWeakPullbacksElementwise -- Statement: `F f x = F g y` gives some `z` in `F` of `Types.PullbackObj f g` projecting to `x` and `y`
#check @ZeroParadox.PreservesWeakPullbacks.elementwise -- Statement: `PreservesWeakPullbacks F` gives the elementwise form
#check @ZeroParadox.PreservesWeakPullbacksElementwise.preserves -- Statement: the elementwise form gives `PreservesWeakPullbacks F`
#check @ZeroParadox.PreservesWeakPullbacksElementwise.part -- Statement: `ofTypeFunctor Part` has the elementwise form
#check @ZeroParadox.PreservesWeakPullbacksElementwise.set -- Statement: `ofTypeFunctor Set` has the elementwise form
#check @ZeroParadox.PreservesWeakPullbacksElementwise.prod -- Statement: if `F` and `G` have it, `FunctorToTypes.prod F G` has it
#check @ZeroParadox.PreservesWeakPullbacksElementwise.partSet -- Statement: the functor of `Motion.toCoalgebra` has the elementwise form
-- Statement: in `ZeroParadox/Die.lean` § XXII, an `example` that the functor of `Motion.toCoalgebra`
-- satisfies `PreservesWeakPullbacks`, and a NO-GO `example`: `S ↦ (S → Prop) → Prop` fails the
-- elementwise form. Reading: `.elementwise` is choice-free and `.preserves` is proved with
-- `Classical.choice` (`ZeroParadox/Die.lean`, `section PurityCheck`); the hypothesis Rutten's star
-- marks (TCS 249 (2000), Convention 4.4, p. 28) holds for `Part × Set`.
#check @ZeroParadox.Motion.IsBisim              -- Statement: some map on the related pairs makes both projections match `structMap`
#check @ZeroParadox.Motion.isBisim_iff          -- Statement: `IsBisim` iff, at related pairs, UP-definedness agrees, UP values are related, and steps are matched both ways
#check @ZeroParadox.Motion.isBisim_iff_coalgHom -- Statement: `IsBisim` iff some structure map on the related pairs makes both projections coalgebra homomorphisms into `M.toCoalgebra` and `N.toCoalgebra`
#check @ZeroParadox.Motion.isBisim_eq          -- Statement: equality is a bisimulation
#check @ZeroParadox.Motion.isBisim_flip         -- Statement: the flip of a bisimulation is one
#check @ZeroParadox.Motion.isBisim_comp         -- Statement: the composite of two bisimulations is one
#check @ZeroParadox.Motion.Bisimilar            -- Statement: related by some bisimulation
#check @ZeroParadox.Motion.bisimilar_equivalence -- Statement: `Bisimilar M M` is an equivalence relation
#check @ZeroParadox.Motion.isBisim_bisimilar    -- Statement: `Bisimilar M N` is a bisimulation
-- Statement: CONTROL: on `Bool` with UP the identity and the one step `false → true`, `true` is
-- bisimilar to itself and `false` is not bisimilar to `true`.
open ZeroParadox.Motion in
example : let M := ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a b => a = false ∧ b = true)
    Bisimilar M M true true ∧ ¬ Bisimilar M M false true := by
  intro M
  refine ⟨(bisimilar_equivalence M).refl true, fun ⟨R, hR, r⟩ => ?_⟩
  obtain ⟨-, -, fo, -⟩ := (isBisim_iff M M R).1 hR false true r
  obtain ⟨b', ⟨h1, -⟩, -⟩ := fo true ⟨rfl, rfl⟩
  exact Bool.noConfusion h1
#check @ZeroParadox.Motion.isBisim_of_compat    -- Statement: a UP- and step-compatible setoid is a bisimulation
#check @ZeroParadox.Motion.isBisim_ker          -- Statement: the kernel of a map carrying steps to steps, with `StepBack` and `UpStrict`, is a bisimulation
#check @ZeroParadox.Motion.isBisim_ker_coalgHom -- Statement: the kernel of a coalgebra homomorphism's underlying map is a bisimulation
#check @ZeroParadox.Motion.isBisim_preimage     -- Statement: under the same map, the preimage of a bisimulation on `N` is one on `M`
-- Statement: CONTROL in `ZeroParadox/Die.lean` § XXII: a strict map from `Bool` onto `Unit` whose
-- kernel is not a bisimulation and which has no back clause.
-- Reading: Rutten, TCS 249 (2000): `isBisim_iff_coalgHom` states `IsBisim` as the bisimulation of
-- p. 11 for this functor, for carriers in one universe;
-- `isBisim_eq` is Proposition 5.1 and `isBisim_flip` Theorem 5.2 (p. 31), `isBisim_comp` Theorem* 5.4
-- (p. 32); `Bisimilar` with `isBisim_bisimilar` is the clause of Corollary 5.6 (p. 33) that the
-- greatest bisimulation exists; its last clause, that on one system the greatest bisimulation is a
-- bisimulation equivalence, is `bisimilar_equivalence` (the equivalence half) with `isBisim_bisimilar`
-- at `N := M` (the bisimulation half); its complete-lattice clause is not built; `isBisim_ker` is
-- the bisimulation half of Proposition* 5.7 (p. 33), `isBisim_preimage` Proposition* 5.9(2) (p. 34).

/-! ### § XXVII. The adjoined point: tagged or a limit -/
-- Reading: a second coordinate on § I's adjoined-points switch: one point adjoined to `ℕ` as a
-- constructor (`Option ℕ`, tagged) or as the limit of the finite stages (`NInf`, Escardó's ℕ∞, the
-- one-point compactification of `ℕ`; untagged); `ℕ` adjoins none. Definitions and proofs:
-- `ZeroParadox/Die.lean` § XXIII.
#check @ZeroParadox.enat_top_isJoint           -- Statement: TAGGED: ⊤ of `ℕ∞` (`WithTop ℕ`) is a joint of (the finite values, `{⊤}`)
#check @ZeroParadox.NInf.infty_isJoint         -- Statement: LIMIT: `NInf.infty` is a joint of (the finite stages, `{∞}`)
-- Reading: INVARIANT: the joint shape holds on both sides of this coordinate, so it does not separate
-- the tagged point from the limit point; identifying the two carriers is priced in § XXIX.
#check @ZeroParadox.NInf                       -- Statement: decreasing sequences `ℕ → Bool`; finite stages `NInf.ofNat n` and the point `NInf.infty`
#check @ZeroParadox.NInf.omniscient            -- Statement: every `p : NInf → Bool` is `false` somewhere or `true` everywhere
#check @ZeroParadox.NInf.eps_spec              -- Statement: `eps` is a selection function: `p (eps p) = true` gives `p` true everywhere
#check @ZeroParadox.NInf.exists_ne_infty_eq_false_or -- Statement: some point other than `∞` has `p = false`, or every finite stage has `p = true`
#check @ZeroParadox.NInf.separated             -- Statement: `¬¬ (b = y) → b = y` on `NInf`
-- Statement: MEMBER `NInf`, with no hypothesis, for every `Bool`-valued step:
#check @ZeroParadox.Motion.overTrichotomy_ninf_boolStep -- Statement: the trichotomy holds at every point
#check @ZeroParadox.Motion.selectedTotal_ninf_boolStep -- Statement: a total selector exists
-- Statement: on `ℕ` (§ X and § XI: `lpo_of_selectedTotal_nat_boolStep`,
-- `lpo_of_trichotomy_nat_boolStep`; one way) and on `Option ℕ` (below, read at `none`), membership
-- gives LPO; classically both are members (`Motion.selectedTotal_of_classical`, § X, and the
-- `example` below).
example {α : Type} (M : ZeroParadox.Motion α) (y : α) : M.OverTrichotomy y := by
  classical
  by_cases h1 : ∃ b, M.step y b ∧ b ≠ y
  · exact Or.inr (Or.inr h1)
  · by_cases h2 : M.step y y
    · exact Or.inr (Or.inl ⟨h2, fun b hb => by_contra fun hne => h1 ⟨b, hb, hne⟩⟩)
    · exact Or.inl fun b hb => by
        by_cases e : b = y
        · exact h2 (e ▸ hb)
        · exact h1 ⟨b, hb, e⟩
#check @ZeroParadox.Motion.lpo_of_trichotomy_option_boolStep -- Statement: the trichotomy at every point of every `Bool`-valued step on `Option ℕ` gives LPO
#check @ZeroParadox.Motion.overTrichotomy_option_boolStep_of_lpo -- Statement: and LPO gives it
#check @ZeroParadox.Motion.lpo_of_selectedTotal_option_boolStep -- Statement: a total selector for every `Bool`-valued step on `Option ℕ` gives LPO; one way
-- Statement: on `Option ℕ` the uniform `Bool`-step trichotomy is `ZeroParadox.LPO`; both directions.
example : (∀ (r : Option ℕ → Option ℕ → Bool) (y : Option ℕ),
    (ZeroParadox.Motion.ofTotal id (fun _ => rfl) (fun a b => r a b = true)).OverTrichotomy y) ↔
    ZeroParadox.LPO :=
  ⟨ZeroParadox.Motion.lpo_of_trichotomy_option_boolStep,
    ZeroParadox.Motion.overTrichotomy_option_boolStep_of_lpo⟩
#check @ZeroParadox.Omniscient                 -- Statement: every `p : X → Bool` is `true` somewhere or `false` everywhere
#check @ZeroParadox.Searchable                 -- Statement: a selection function: `p (ε p) = true` or `p` is `false` everywhere
#check @ZeroParadox.PointwiseSearchable        -- Statement: per `p`, a point `x` exists such that `p x = true` or `p` is `false` everywhere; the point is owed in both cases, so `Empty` fails it and the two lemmas below take `Nonempty X`
#check @ZeroParadox.OmniscientAway             -- Statement: every `p` is `true` at a point other than `y`, or `true` at no point other than `y` (possibly nowhere)
#check @ZeroParadox.BoolStepTrichotomy         -- Statement: every `Bool`-valued step on `X` meets the trichotomy at every point
#check @ZeroParadox.BoolStepSelected           -- Statement: every `Bool`-valued step on `X` has a total selector
#check @ZeroParadox.boolStepTrichotomy_iff_omniscientAway -- Statement: `BoolStepTrichotomy X` iff `OmniscientAway X y` at every `y`
#check @ZeroParadox.omniscient_of_omniscientAway -- Statement: `OmniscientAway X y` at one `y` gives `Omniscient X`
#check @ZeroParadox.omniscient_of_boolStepTrichotomy -- Statement: on an inhabited `X`, the trichotomy gives `Omniscient X`
#check @ZeroParadox.boolStepTrichotomy_of_omniscient -- Statement: with `DecidableEq`, `Omniscient X` gives the trichotomy
#check @ZeroParadox.boolStepTrichotomy_of_subsingleton -- Statement: a carrier with all points equal has the trichotomy
#check @ZeroParadox.em_of_boolStepTrichotomy_imp_omniscient -- Statement: CONTROL: the trichotomy-to-omniscience arrow without `Nonempty`, on every `Type`, gives excluded middle
#check @ZeroParadox.em_of_omniscient_imp_boolStepTrichotomy -- Statement: CONTROL: the converse without `DecidableEq`, on every inhabited `Type`, gives excluded middle
#check @ZeroParadox.boolStepSelected_of_searchable -- Statement: `Searchable X` gives `BoolStepSelected X`
#check @ZeroParadox.pointwiseSearchable_of_boolStepSelected -- Statement: on an inhabited `X`, `BoolStepSelected X` gives `PointwiseSearchable X`
#check @ZeroParadox.pointwiseSearchable_iff_omniscient -- Statement: on an inhabited `X`, `PointwiseSearchable X ↔ Omniscient X`
#check @ZeroParadox.boolStepSelected_empty_not_searchable -- Statement: CONTROL: `Empty` has `BoolStepSelected` and is not `Searchable`
#check @ZeroParadox.omniscient_option_iff      -- Statement: `Omniscient (Option X) ↔ Omniscient X`
-- Statement: `NInf` is omniscient away from every point (`OmniscientAway`), from
-- `overTrichotomy_ninf_boolStep`.
example (y : ZeroParadox.NInf) : ZeroParadox.OmniscientAway ZeroParadox.NInf y :=
  ZeroParadox.boolStepTrichotomy_iff_omniscientAway.1
    (fun r y => ZeroParadox.Motion.overTrichotomy_ninf_boolStep r y) y
-- Statement: the `Option ℕ` iff above, again, through the general theorems.
example : ZeroParadox.BoolStepTrichotomy (Option ℕ) ↔ ZeroParadox.LPO :=
  ⟨fun h => ZeroParadox.omniscient_option_iff.1 (ZeroParadox.omniscient_of_boolStepTrichotomy ⟨none⟩ h),
   fun h => ZeroParadox.boolStepTrichotomy_of_omniscient (ZeroParadox.omniscient_option_iff.2 h)⟩
-- Reading: for a `Bool`-valued step the trichotomy's cost is the carrier's search away from a point:
-- none on `Bool` (§ XI) and `NInf`, LPO on `Option ℕ` and on `ℕ`. Escardó grades omniscience by the
-- set searched (preprint of JSL 78(3) (2013), p. 1); this file's § XIII.
-- Reading: the converse of the selector reduction, LPO to a total selector on `Option ℕ`, was not
-- located in the corpus as of 2026-10-29, searched by case-insensitive greps of
-- `ZeroParadox/**/*.lean` for `selectedtotal`, for `selector` and `lpo` on one line in either order,
-- and for `_of_lpo` (`Motion.selectedTotal_of_classical` gets one classically, not from LPO).
-- Statement: the other direction of the trade: a `Bool` test for "is this the adjoined point" exists
-- on `Option ℕ` with no hypothesis (`registeredDecider`, § IX), and on `NInf` one for each finite
-- stage (`isAt_iff`); a test isolating `∞`, that is, deciding membership in `{∞}`
-- (`t b = true ↔ b = ∞`; equivalently `t` is `false` at every `n̲` and `true` at `∞`,
-- `NInf.isolating_infty_iff`, `basic-discontinuity` in TypeTopology `Taboos.BasicDiscontinuity`),
-- gives WLPO.
-- Reading (cited, not claimed): "isolating" is Escardó's isolatedness (arXiv:2609.10447v3, 2026,
-- Def. 3.2, p. 14) and TypeTopology `is-isolated` in `UF.DiscreteAndSeparated`, whose
-- `is-isolated'` is the `b = ∞` orientation. Compare his Examples 3.3(4) with `isAt_iff`, 3.3(5)
-- with the `Nonempty` `example` below (`wlpo_of_isolating_infty` is its forward direction at the
-- `Prop` level), and 3.3(3) with `decEq_of_wlpoData` and `wlpoData_of_decEq`.
-- `isolating_infty_of_decEq` is the `Prop`-level (truncated) form of the step "If ℕ∞ is discrete
-- then in particular ∞ is isolated" of his proof (p. 14): it concludes only that a test exists.
#check @ZeroParadox.NInf.isAt_iff              -- Statement: `isAt m b = true ↔ b = NInf.ofNat m`
#check @ZeroParadox.NInf.wlpo_of_isolating_infty -- Statement: a `Bool` test true exactly at `∞` gives WLPO
-- Statement: such a test is a decision of `b = ∞` at every `b`, as data.
example : {t : ZeroParadox.NInf → Bool // ∀ b, t b = true ↔ b = ZeroParadox.NInf.infty} ≃
    ∀ b : ZeroParadox.NInf, Decidable (b = ZeroParadox.NInf.infty) where
  toFun t b := decidable_of_iff _ (t.2 b)
  invFun _ := ⟨fun b => decide (b = ZeroParadox.NInf.infty), fun _ => decide_eq_true_iff⟩
  left_inv t := Subtype.ext (funext fun b =>
    Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (decidable_of_iff _ (t.2 b))).trans (t.2 b).symm))
  right_inv _ := funext fun _ => Subsingleton.elim _ _
-- Reading: compare the right side with TypeTopology `Taboos.WLPO`: `(u : ℕ∞) → (u ＝ ∞) + (u ≠ ∞)`.
#check @ZeroParadox.NInf.isolating_infty_iff  -- Statement: a `Bool` test isolates `∞` iff it is `false` at every `NInf.ofNat n` and `true` at `∞`
#check @ZeroParadox.NInf.decEq_of_isolating_infty -- Statement: such a test gives `DecidableEq NInf`
#check @ZeroParadox.NInf.isolating_infty_of_decEq -- Statement: and `DecidableEq NInf` gives that such a test exists
-- Statement: such a test exists iff `WLPOData` is inhabited; both directions.
example : Nonempty {t : ZeroParadox.NInf → Bool // ∀ b, t b = true ↔ b = ZeroParadox.NInf.infty} ↔
    Nonempty ZeroParadox.WLPOData :=
  ⟨fun ⟨t⟩ => ⟨ZeroParadox.NInf.wlpoData_of_decEq
      (ZeroParadox.NInf.decEq_of_isolating_infty t.1 t.2)⟩,
    fun ⟨d⟩ => (ZeroParadox.NInf.isolating_infty_of_decEq
      (ZeroParadox.NInf.decEq_of_wlpoData d)).elim fun t ht => ⟨⟨t, ht⟩⟩⟩
#check @ZeroParadox.Motion.overTrichotomy_ninf_of_isolating -- Statement: a test isolating `y` gives the trichotomy at `y`
#check @ZeroParadox.Motion.wlpo_of_selfOnlyAt_infty -- Statement: a `Bool`-valued step on `NInf` stepping from `∞` to `∞` only gives WLPO
#check @ZeroParadox.Motion.wlpo_or_leavesAt_infty -- Statement: if `p ∞ = true`, WLPO or `p` is `true` at some point other than `∞`
-- Reading: against `overTrichotomy_ninf_boolStep` at `∞`, `wlpo_of_selfOnlyAt_infty` reaches WLPO
-- through which of the three cells holds there, not through whether one does.
-- Statement: WLPO and decidable equality on `NInf`, as `Prop` and as data.
#check @ZeroParadox.NInf.wlpo_iff_eqOr         -- Statement: WLPO iff any two points of `NInf` are equal or not; both directions
example : ZeroParadox.WLPO ↔ ∀ x y : ZeroParadox.NInf, x = y ∨ x ≠ y := ZeroParadox.NInf.wlpo_iff_eqOr
#check @ZeroParadox.WLPOData                   -- Statement: a decision of `∀ n, r n = false` at every `r`
#check @ZeroParadox.NInf.decEq_of_wlpoData     -- Statement: `WLPOData` gives `DecidableEq NInf`
#check @ZeroParadox.NInf.wlpoData_of_decEq     -- Statement: `DecidableEq NInf` gives `WLPOData`
#check @ZeroParadox.NInf.decEq_of_wlpo_uc      -- Statement: WLPO with unique choice into `Bool` as a hypothesis gives `DecidableEq NInf`
#check @ZeroParadox.NInf.decEq_classical       -- Statement: CONTROL: `DecidableEq NInf` from `Classical.decEq`, with no WLPO hypothesis
-- Statement: the chain `Option ℕ` → `NInf` → `Part ℕ`: forward maps with no hypothesis, and the
-- triangle with Mathlib's `Part.ofOption` commutes.
#check @ZeroParadox.NInf.ofOption              -- Statement: `none ↦ ∞`, `some n ↦ NInf.ofNat n`
#check @ZeroParadox.NInf.toPart                -- Statement: defined iff some bit is `false`, value the least such index
#check @ZeroParadox.NInf.mem_toPart_iff        -- Statement: `n ∈ toPart x ↔ x = NInf.ofNat n`
#check @ZeroParadox.NInf.toPart_injective      -- Statement: `toPart` is one-to-one
#check @ZeroParadox.NInf.toPart_ofOption       -- Statement: `toPart ∘ ofOption = Part.ofOption`
-- Statement: between `NInf` and `Part ℕ`, the Rosolini partial elements: `toRos` is `toPart` with a
-- witness for its definedness, and the inclusion into `Part ℕ` undoes the witness.
#check @ZeroParadox.NInf.RosPart               -- Statement: partial elements of `ℕ` defined iff `∃ n, α n = true`, for some `α : ℕ → Bool`
#check @ZeroParadox.NInf.toRos                 -- Statement: `toPart x`, with the witness `fun n => !x n`
example (x : ZeroParadox.NInf) : (ZeroParadox.NInf.toRos x).1 = ZeroParadox.NInf.toPart x := rfl
#check @ZeroParadox.NInf.toRos_surjective_iff  -- Statement: `toRos` is onto iff LPO; both directions
example : Function.Surjective ZeroParadox.NInf.toRos ↔ ZeroParadox.LPO :=
  ZeroParadox.NInf.toRos_surjective_iff
#check @ZeroParadox.NInf.AllRosolini           -- Statement: every `p : Prop` has some `α` with `p ↔ ∃ n, α n = true`
#check @ZeroParadox.NInf.rosIncl_surjective_iff -- Statement: the inclusion `RosPart → Part ℕ` is onto iff `AllRosolini`; both directions
#check @ZeroParadox.NInf.allRosolini_of_em     -- Statement: excluded middle gives `AllRosolini`; one way
#check @ZeroParadox.NInf.em_of_allRosolini_lpo -- Statement: `AllRosolini` and LPO together give excluded middle
-- Reading: whether `AllRosolini` alone gives excluded middle, or any taboo, is not established here.
-- Reading (cited, not claimed): `AllRosolini` is Kripke's schema, "all propositions are Rosolini"
-- (Knapp, arXiv:2011.00272, § 5.12, p. 108, with "Kripke's Schema and Markov's Principle together
-- imply excluded middle"), and `BKS⁺` in TypeTopology `NotionsOfDecidability.SemiDecidable` (de Jong,
-- retrieved 2026-11-01), which has `EM→BKS⁺`, `BKS⁺→LPO→EM`, and for `Ω` the analogues of
-- `rosIncl_surjective_iff` (`BKS⁺-in-terms-of-Ωˢᵈ-and-Ω`) and of `toRos_surjective_iff`
-- (`LPO-in-terms-of-𝟚-and-Ωˢᵈ`).
-- Statement: backward, each exact map gives a taboo.
#check @ZeroParadox.NInf.lpo_of_exactTag       -- Statement: `NInf → Option ℕ` with `g x = some n ↔ x = NInf.ofNat n` gives LPO
#check @ZeroParadox.NInf.wlpo_of_tag           -- Statement: `NInf → Option ℕ` with `g x = none ↔ x = ∞` gives WLPO
#check @ZeroParadox.NInf.wlpo_of_discrete_tag  -- Statement: `g : NInf → D`, `D` with decidable equality, with `g x = g ∞ ↔ x = ∞` at every `x`, gives WLPO (`[propext, Quot.sound]`)
-- Reading (cited, not claimed): compare `disagreement-taboo'` (discrete `D`) and
-- `basic-discontinuity-taboo`, TypeTopology `Taboos.BasicDiscontinuity` (retrieved 2026-10-29).
-- Statement: `wlpo_of_tag`'s conclusion follows from it at `D = Option ℕ`.
example (g : ZeroParadox.NInf → Option ℕ) (hg : ∀ x, g x = none ↔ x = ZeroParadox.NInf.infty) :
    ZeroParadox.WLPO :=
  ZeroParadox.NInf.wlpo_of_discrete_tag g fun x => by
    rw [(hg ZeroParadox.NInf.infty).2 rfl]; exact hg x
-- Statement: CONTROL: a constant map into any type fails the hypothesis, at `NInf.ofNat 0`.
example {D : Type} (c : D) :
    ¬ ∀ x : ZeroParadox.NInf, (fun _ => c) x = (fun _ => c) ZeroParadox.NInf.infty ↔
      x = ZeroParadox.NInf.infty :=
  fun h => ZeroParadox.NInf.ofNat_ne_infty 0 ((h (ZeroParadox.NInf.ofNat 0)).1 rfl)
-- Statement: CONTROL: `g = id` into `D = NInf` meets the hypothesis, so `DecidableEq NInf` alone gives
-- WLPO; `NInf.decEq_classical` (above) supplies that instance with no WLPO hypothesis.
example (d : DecidableEq ZeroParadox.NInf) : ZeroParadox.WLPO :=
  @ZeroParadox.NInf.wlpo_of_discrete_tag ZeroParadox.NInf d id fun _ => Iff.rfl
#check @ZeroParadox.NInf.em_of_partToNInf      -- Statement: `Part ℕ → NInf` with `g o = NInf.ofNat n ↔ n ∈ o` gives excluded middle
example (g : Part ℕ → ZeroParadox.NInf) (hg : ∀ o n, g o = ZeroParadox.NInf.ofNat n ↔ n ∈ o) :
    ZeroParadox.ExcludedMiddle := ZeroParadox.NInf.em_of_partToNInf g hg
-- Statement: `Part` to `Option` is § IX's `em_of_poleDiscriminator` at `Part Unit`.
example (g : Part ℕ → Option ℕ) (hg : ∀ o n, g o = some n ↔ n ∈ o) :
    ZeroParadox.ExcludedMiddle :=
  ZeroParadox.em_of_poleDiscriminator ⟨fun x => (g (x.map fun _ => 0)).isSome, fun x => by
    constructor
    · intro h
      change (g (x.map fun _ => 0)).isSome = true at h
      cases hx : g (x.map fun _ => 0) with
      | none => rw [hx] at h; cases h
      | some n =>
        have := (hg _ n).1 hx
        exact (Part.mem_map_iff _).1 this |>.elim fun a ha => Part.dom_iff_mem.2 ⟨a, ha.1⟩
    · intro hd
      have hm : (0 : ℕ) ∈ x.map (fun _ => 0) :=
        (Part.mem_map_iff _).2 ⟨x.get hd, Part.get_mem hd, rfl⟩
      change (g (x.map fun _ => 0)).isSome = true
      rw [(hg _ 0).2 hm]; rfl⟩
#check @ZeroParadox.NInf.ninfEquivComp         -- Statement: `NInf ≃ Computation Unit`, Mathlib's delay type at `Unit`
#check @ZeroParadox.NInf.toComp_infty          -- Statement: `∞` goes to `Computation.empty Unit`
-- Statement: the round trip through `ofOption`: a left inverse is a right inverse, and either gives LPO.
#check @ZeroParadox.NInf.ofNat_injective       -- Statement: `ofNat` is one-to-one
#check @ZeroParadox.NInf.ofOption_injective    -- Statement: `ofOption` is one-to-one
#check @ZeroParadox.NInf.density               -- Statement: maps `NInf → NInf` agreeing at `∞` and every `NInf.ofNat n` agree at every point
-- Statement: the same into any ¬¬-separated codomain `Y`: `ofOption` is right-cancellable there.
example {Y : Sort*} (hY : ∀ a b : Y, ¬¬ a = b → a = b) (f g : ZeroParadox.NInf → Y)
    (h : ∀ o, f (ZeroParadox.NInf.ofOption o) = g (ZeroParadox.NInf.ofOption o)) :
    ∀ x, f x = g x := fun x =>
  hY _ _ fun hne => hne (by
    have : x = ZeroParadox.NInf.infty :=
      ZeroParadox.NInf.eq_infty_of_ne_ofNat x fun n e => hne (e ▸ h (some n))
    rw [this]; exact h none)
#check @ZeroParadox.NInf.not_not_mem_range_ofOption -- Statement: every point is not not in the range of `ofOption`
-- Statement: the same, as no point outside the range; and a point other than `∞` and every `n̲` is
-- refuted by `eq_infty_of_ne_ofNat`.
example : ¬ ∃ x : ZeroParadox.NInf, x ∉ Set.range ZeroParadox.NInf.ofOption :=
  fun ⟨x, hx⟩ => ZeroParadox.NInf.not_not_mem_range_ofOption x hx
example : ¬ ∃ x : ZeroParadox.NInf, x ≠ ZeroParadox.NInf.infty ∧ ∀ n, x ≠ ZeroParadox.NInf.ofNat n :=
  fun ⟨x, hx, hn⟩ => hx (ZeroParadox.NInf.eq_infty_of_ne_ofNat x hn)
#check @ZeroParadox.NInf.rightInverse_of_leftInverse -- Statement: a left inverse of `ofOption` is a right inverse
#check @ZeroParadox.NInf.leftInverse_iff_rightInverse -- Statement: left inverse iff right inverse of `ofOption`; both directions
#check @ZeroParadox.NInf.lpo_of_rightInverse   -- Statement: a right inverse of `ofOption` gives LPO
#check @ZeroParadox.NInf.lpo_of_leftInverse    -- Statement: a left inverse of `ofOption` gives LPO
example (r : ZeroParadox.NInf → Option ℕ) (h : Function.LeftInverse r ZeroParadox.NInf.ofOption) :
    ZeroParadox.LPO := ZeroParadox.NInf.lpo_of_leftInverse r h
-- Statement: and Markov's principle, through `markovPrinciple_of_lpo`.
example (r : ZeroParadox.NInf → Option ℕ) (h : Function.LeftInverse r ZeroParadox.NInf.ofOption) :
    ZeroParadox.MarkovPrinciple :=
  ZeroParadox.markovPrinciple_of_lpo (ZeroParadox.NInf.lpo_of_leftInverse r h)
#check @ZeroParadox.NInf.surjective_ofOption_iff -- Statement: `ofOption` is onto iff LPO; both directions
example : Function.Surjective ZeroParadox.NInf.ofOption ↔ ZeroParadox.LPO :=
  ZeroParadox.NInf.surjective_ofOption_iff
#check @ZeroParadox.LPOData                    -- Statement: a decision of `∃ n, r n = true` at every `r`
#check @ZeroParadox.NInf.ofLPOData             -- Statement: from `LPOData`, a map `NInf → Option ℕ`
#check @ZeroParadox.NInf.rightInverse_ofLPOData -- Statement: it is a right inverse of `ofOption`
#check @ZeroParadox.NInf.equivOptionOfLPOData  -- Statement: `LPOData` gives `NInf ≃ Option ℕ`, inverse `ofOption`
#check @ZeroParadox.NInf.equivOptionClassical  -- Statement: CONTROL: `NInf ≃ Option ℕ` from `Classical.dec`, with no LPO hypothesis
-- Statement: CONTROL: into `Part ℕ` instead of `Option ℕ`, `toPart ∘ ofOption = Part.ofOption`
-- with no hypothesis; a map back
-- `g : Part ℕ → NInf` with `g o = NInf.ofNat n ↔ n ∈ o`, which is then a two-sided inverse of
-- `toPart` (the second `example` below), gives excluded middle (`NInf.em_of_partToNInf`).
example (o : Option ℕ) :
    ZeroParadox.NInf.toPart (ZeroParadox.NInf.ofOption o) = Part.ofOption o :=
  ZeroParadox.NInf.toPart_ofOption o
example (g : Part ℕ → ZeroParadox.NInf) (hg : ∀ o n, g o = ZeroParadox.NInf.ofNat n ↔ n ∈ o) :
    Function.RightInverse g ZeroParadox.NInf.toPart ∧
      Function.LeftInverse g ZeroParadox.NInf.toPart := by
  constructor
  · intro o
    ext n
    rw [ZeroParadox.NInf.mem_toPart_iff, hg]
  · intro x
    apply ZeroParadox.NInf.separated
    intro hne
    apply hne
    have hx : ∀ k, x ≠ ZeroParadox.NInf.ofNat k := fun k e => hne (by
      rw [e]; exact (hg _ k).2 ((ZeroParadox.NInf.mem_toPart_iff _ k).2 rfl))
    have hy : ∀ k, g (ZeroParadox.NInf.toPart x) ≠ ZeroParadox.NInf.ofNat k := fun k e => hne (by
      have := (ZeroParadox.NInf.mem_toPart_iff x k).1 ((hg _ k).1 e)
      rw [e, this])
    rw [ZeroParadox.NInf.eq_infty_of_ne_ofNat _ hy]
    exact (ZeroParadox.NInf.eq_infty_of_ne_ofNat _ hx).symm
-- Statement: the round trip as a motion on `Option ℕ ⊕ NInf`: UP `toLimit`, OVER from `r`.
#check @ZeroParadox.Motion.LoopAt              -- Statement: a landing `y`, a step to `b ≠ y`, and `up b` returns to `y`
#check @ZeroParadox.Motion.loop_iff_exists_loopAt -- Statement: `Loop` iff `LoopAt` some `y`; both directions
-- Statement: CONTROL: on `Bool` with OVER `≠`, UP constant `true` loops at `true`, and UP the
-- identity loops at no point.
open ZeroParadox.Motion in
example : (ofTotal (fun _ : Bool => true) (fun _ => rfl) (fun a b => a ≠ b)).LoopAt true ∧
    ∀ y : Bool, ¬ (ofTotal (id : Bool → Bool) (fun _ => rfl) (fun a b => a ≠ b)).LoopAt y :=
  ⟨⟨Part.mem_some _, false, (show true ≠ false by decide), (show false ≠ true by decide), Part.mem_some _⟩,
    fun _ ⟨_, _, _, hby, hyb⟩ => hby (Part.mem_some_iff.1 hyb).symm⟩
#check @ZeroParadox.NInf.TaggedOrLimit         -- Statement: the carrier `Option ℕ ⊕ NInf`
#check @ZeroParadox.NInf.toLimit               -- Statement: UP: `inl o ↦ inr (ofOption o)`, `inr x ↦ inr x`
#check @ZeroParadox.NInf.toLimit_idem          -- Statement: `toLimit` is idempotent
#check @ZeroParadox.NInf.returnStep            -- Statement: OVER: `inr x` steps to `inl o` iff `r x = o`
#check @ZeroParadox.NInf.returnMotion          -- Statement: the motion with UP `toLimit` and OVER `returnStep r`
#check @ZeroParadox.Motion.loopAt_returnMotion_iff -- Statement: loops at `inr x` iff `ofOption (r x) = x`; both directions
#check @ZeroParadox.Motion.loopAt_all_iff_rightInverse -- Statement: loops at every `inr x` iff `r` is a right inverse of `ofOption`; both directions
#check @ZeroParadox.Motion.loopAt_image_iff_leftInverse -- Statement: loops at every `inr (ofOption o)` iff `r` is a left inverse; both directions
#check @ZeroParadox.Motion.loopAt_image_iff_loopAt_all -- Statement: loops at every `inr (ofOption o)` iff at every `inr x`; both directions
#check @ZeroParadox.Motion.lpo_of_loopAt_image -- Statement: loops at every `inr (ofOption o)` give LPO
-- Statement: the limit map `L` into `Ordinal`. If `L : NInf → Ordinal.{0}` is
-- `L x = ⨆ n, (if x n then fundamentalSeq (n + 1) else 0)` at every `x`, then: (i) `L` sends
-- `NInf.ofNat k` to `fundamentalSeq k`, the `k`-th stage of the ω-tower; (ii) the image of
-- `NInf.infty` is not ⊥ of `Ordinal` (`epsilon0_ne_bot`), and the image of `NInf.ofNat 0` is;
-- (iii) `L` sends `NInf.infty` to `epsilonZero`, ε₀; (iv) `L x = ε₀ ↔ x = NInf.infty` at every `x`;
-- (v) on `Option ℕ`, `L ∘ ofOption` is the tagged map `none ↦ ε₀`, `some k ↦ fundamentalSeq k`;
-- (vi) any decidable equality on `Ordinal.{0}` gives WLPO, by `wlpo_of_discrete_tag` with (iv).
example (L : ZeroParadox.NInf → Ordinal.{0})
    (hL : ∀ x, L x = ⨆ n : ℕ, if x.1 n = true then ZeroParadox.fundamentalSeq (n + 1) else 0) :
    (∀ k, L (ZeroParadox.NInf.ofNat k) = ZeroParadox.fundamentalSeq k) ∧
    (L ZeroParadox.NInf.infty ≠ ⊥ ∧ L (ZeroParadox.NInf.ofNat 0) = ⊥) ∧
    L ZeroParadox.NInf.infty = ZeroParadox.epsilonZero ∧
    (∀ x, L x = ZeroParadox.epsilonZero ↔ x = ZeroParadox.NInf.infty) ∧
    (∀ o : Option ℕ, L (ZeroParadox.NInf.ofOption o) =
      o.elim ZeroParadox.epsilonZero ZeroParadox.fundamentalSeq) ∧
    (DecidableEq Ordinal.{0} → ZeroParadox.WLPO) := by
  have mono : Monotone ZeroParadox.fundamentalSeq :=
    (strictMono_nat_of_lt_succ ZeroParadox.fundamentalSeq_strictMono).monotone
  have zle : ∀ a : Ordinal.{0}, 0 ≤ a := fun a => by rw [← Ordinal.bot_eq_zero]; exact bot_le
  have bdd : ∀ x : ZeroParadox.NInf, BddAbove (Set.range fun n : ℕ =>
      if x.1 n = true then ZeroParadox.fundamentalSeq (n + 1) else (0 : Ordinal.{0})) := fun x =>
    ⟨ZeroParadox.epsilonZero, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      split
      · exact le_of_lt (ZeroParadox.epsilonZero_tower_lt (n + 1))
      · exact zle _⟩
  have h1 : ∀ k, L (ZeroParadox.NInf.ofNat k) = ZeroParadox.fundamentalSeq k := fun k => by
    rw [hL]
    apply le_antisymm
    · apply ciSup_le
      intro n
      show (if decide (n < k) = true then _ else _) ≤ _
      split
      · next h => exact mono (by simpa using h)
      · exact zle _
    · cases k with
      | zero => exact zle _
      | succ j =>
        refine le_trans ?_ (le_ciSup (bdd (ZeroParadox.NInf.ofNat (j + 1))) j)
        show _ ≤ (if decide (j < j + 1) = true then _ else _)
        rw [if_pos (by simp)]
  have h2 : L ZeroParadox.NInf.infty = ZeroParadox.epsilonZero := by
    rw [hL]
    apply le_antisymm
    · apply ciSup_le
      intro n
      show (if true = true then _ else _) ≤ _
      rw [if_pos rfl]; exact le_of_lt (ZeroParadox.epsilonZero_tower_lt (n + 1))
    · rw [ZeroParadox.epsilonZero_eq_iSup]
      apply ciSup_le
      intro n
      refine le_trans (mono (Nat.le_succ n))
        (le_trans ?_ (le_ciSup (bdd ZeroParadox.NInf.infty) n))
      show _ ≤ (if true = true then _ else _)
      rw [if_pos rfl]
  have h3 : ∀ x, L x = ZeroParadox.epsilonZero ↔ x = ZeroParadox.NInf.infty := fun x => by
    constructor
    · intro h
      apply ZeroParadox.NInf.separated
      intro hne
      apply hne
      apply ZeroParadox.NInf.eq_infty_of_ne_ofNat
      intro k e
      rw [e, h1] at h
      exact absurd h (ne_of_lt (ZeroParadox.epsilonZero_tower_lt k))
    · rintro rfl; exact h2
  refine ⟨h1, ⟨fun e => ZeroParadox.epsilon0_ne_bot (h2.symm.trans e),
    (h1 0).trans (Ordinal.bot_eq_zero).symm⟩, h2, h3, fun o => ?_, ?_⟩
  · cases o with
    | none => exact h2
    | some k => exact h1 k
  · intro d
    exact @ZeroParadox.NInf.wlpo_of_discrete_tag Ordinal.{0} d L fun x => by rw [h2]; exact h3 x
-- Statement: CONTROL: under `classical`, WLPO holds with no `L` at all.
example : ZeroParadox.WLPO := by
  classical
  exact fun r => em _
-- Statement: CONTROL: a decidable equality on `Ordinal.{0}` gives weak excluded middle with no `L`,
-- deciding `⨆ _ : p, 1 = 0`.
example (d : DecidableEq Ordinal.{0}) : ZeroParadox.WeakExcludedMiddle := by
  intro p
  let o : Ordinal.{0} := ⨆ _ : p, (1 : Ordinal.{0})
  have hb : BddAbove (Set.range fun _ : p => (1 : Ordinal.{0})) := Ordinal.bddAbove_of_small
  cases d o 0 with
  | isFalse h =>
    refine Or.inr fun hnp => h ?_
    have : IsEmpty p := ⟨hnp⟩
    simp [o]
  | isTrue h =>
    refine Or.inl fun hp => ?_
    have h1 : (1 : Ordinal.{0}) ≤ o := le_ciSup hb hp
    rw [h] at h1
    exact absurd h1 (by simp)
-- Statement: `epsilonZero` and `fundamentalSeq`, named in `hL` and in (i), (iii), (iv) and (v), each
-- depend on `Classical.choice`; their footprints are printed next.
#print axioms ZeroParadox.epsilonZero
#print axioms ZeroParadox.fundamentalSeq
-- Statement: weak excluded middle gives WLPO.
#check @ZeroParadox.wlpo_of_weakExcludedMiddle
-- Statement: (vi) also holds with no `L`: a decidable equality on `Ordinal.{0}` gives WLPO, by the
-- second CONTROL above's argument composed with `wlpo_of_weakExcludedMiddle`.
example (d : DecidableEq Ordinal.{0}) : ZeroParadox.WLPO := by
  refine ZeroParadox.wlpo_of_weakExcludedMiddle fun p => ?_
  let o : Ordinal.{0} := ⨆ _ : p, (1 : Ordinal.{0})
  have hb : BddAbove (Set.range fun _ : p => (1 : Ordinal.{0})) := Ordinal.bddAbove_of_small
  cases d o 0 with
  | isFalse h =>
    refine Or.inr fun hnp => h ?_
    have : IsEmpty p := ⟨hnp⟩
    simp [o]
  | isTrue h =>
    refine Or.inl fun hp => ?_
    have h1 : (1 : Ordinal.{0}) ≤ o := le_ciSup hb hp
    rw [h] at h1
    exact absurd h1 (by simp)
-- Reading: in (vi) `L` tags `NInf.infty` through a decidable equality on `Ordinal.{0}`, as
-- `wlpo_of_tag` tags it through `Option ℕ`'s. `Option ℕ`'s decidable equality is an instance; the one
-- on `Ordinal.{0}` is a hypothesis here, and given one, weak excluded middle follows (the second
-- CONTROL above, and the `example` after `wlpo_of_weakExcludedMiddle`). No `#print axioms` reaches an
-- `example`; named copies of both proofs printed `Classical.choice` (measured 2026-11-19), so their
-- constructive reading is not measured here. Read
-- constructively, the content of (vi) lies in its hypothesis: by de Jong and Escardó's argument (cited
-- next) a decidable equality gives weak excluded middle, and `wlpo_of_weakExcludedMiddle` gives WLPO;
-- neither Lean proof measures this. Classically WLPO needs no hypothesis (the first
-- CONTROL above). `L` is not claimed to be computable or choice-free.
-- Reading (cited, not claimed): T. de Jong and M. H. Escardó, "Predicative Aspects of Order Theory
-- in Univalent Foundations", FSCD 2021, arXiv:2102.08812, Theorem 37, p. 10: a nontrivial locally
-- small δ-complete poset with decidable equality gives weak excluded middle. The second CONTROL above meets
-- their hypothesis at `0 < 1` in `Ordinal.{0}`, with `⨆ _ : p, 1` their `Δ_{0,1}(p)` (Definition 29,
-- p. 9); its proof decides only `o = 0`, equality with ⊥ of `Ordinal.{0}`, and is the proof of T. de Jong,
-- "Apartness, sharp elements and the Scott topology of domains", MSCS (2023), arXiv:2106.05064v5,
-- Prop 22, p. 7 ("¬P holds if and only if ⨆ {x | P} = ⊥").
-- Reading (cited, not claimed): N. Kraus, F. Nordvall Forsberg and C. Xu, "Type-theoretic approaches
-- to ordinals", TCS 957 (2023), arXiv:2208.03844, Theorem 17, p. 18: an ordinal structure with zero,
-- successors and limits of strictly increasing sequences, and with decidable equality, gives WLPO.
-- (vi) is a conclusion of that shape at `Ordinal.{0}`, reached here through `wlpo_of_discrete_tag`.
-- Reading (cited, not claimed): Escardó, preprint of JSL 78(3) (2013), § 11, p. 19: Coquand,
-- Hancock and Setzer's limit structures reach `γ`-transfinite iteration for any `γ < ε₀` in the
-- presence of simple types, and Escardó infers from that ("The argument of the first paragraph
-- shows ...") that "it is not possible to embed ε₀ in 2^ℕ using limit structures"; of embedding
-- `[0, ε₀]` in `2^ℕ` within HA^ω: "We do not dare to conjecture this or its negation". `L` is not
-- such an embedding: it runs the other way, from `NInf`, a subset of `2^ℕ`, into `Ordinal`, and at
-- `NInf.ofNat k` and `NInf.infty` it takes only the values `fundamentalSeq k` and `epsilonZero`
-- ((i), (iii)).
-- Reading (cited, not claimed): Escardó, preprint of JSL 78(3) (2013): `NInf` is his `ℕ∞` (p. 1),
-- `eps` his selection function (Theorem 3.5, p. 5), `exists_ne_infty_eq_false_or` his Lemma 8.1 by his
-- proof (p. 14), `wlpo_of_eqOr_infty` the right-to-left half of his WLPO row (p. 4) and
-- `wlpo_of_tag` its data form, `lpo_of_exactTag` the right-to-left half of his LPO row (p. 4; compare
-- his Corollary 3.7, p. 5), and `wlpo_of_isolating_infty`, whose hypothesis his Lemma 3.3 (p. 4)
-- makes equivalent (`isolating_infty_iff`) to the basic discontinuity (p. 5; `basic-discontinuity`
-- in TypeTopology `Taboos.BasicDiscontinuity`), which his WLPO row, with Lemma 3.3 again, turns
-- into WLPO; compare de Jong and Escardó, arXiv:2601.12536, § 7.2, Lemma 7.2, p. 25, for a map
-- `f : ℕ∞ → ℕ∞` with `f n̲ = 0̲` and `f ∞ = 1̲`, values that are points of `ℕ∞`. Escardó's
-- Theorem 7.1(1) (p. 13) gets WLPO from
-- any discontinuous map `ℕ∞ → 2` assuming countable choice.
-- `wlpo_iff_eqOr`, `decEq_of_wlpoData` and `wlpoData_of_decEq`: compare Escardó's TypeTopology
-- module `Taboos.WLPO` (retrieved 2026-10-29), `ℕ∞-discrete-gives-WLPO` and
-- `WLPO-gives-ℕ∞-discrete`, for his `WLPO` indexed by the points of `ℕ∞`; the bit-sequence form
-- here is the `Prop` form of his `WLPO-traditional`, with the bits complemented (`r n = false` for
-- his `α n ＝ ₁`), linked there by `WLPO-gives-WLPO-traditional` and `WLPO-traditional-gives-WLPO`,
-- here by `wlpo_of_eqOr_infty` and, to every pair rather than to `∞` only, `eqOr_of_wlpo` (there
-- `WLPO-traditional-gives-WLPO` then `WLPO-gives-ℕ∞-discrete`). `ninfEquivComp`:
-- C. Knapp, "Partial Functions and Recursion in Univalent Type Theory," 2020 (arXiv:2011.00272),
-- § 4.1, Lemma 4.4 (p. 76) and Theorem 4.7 (p. 78) at `X = 1`.
-- Escardó and Knapp, CSL 2017, LIPIcs 82, § 2.7, p. 21:6: lifting by the decidable dominance is
-- `X + 1` and by all propositions is `L X`; § 2.8, pp. 21:6–21:7: "the decidability of Rosolini
-- propositions is known as LPO", and the Rosolini structures sit in their `ℕ∞`, presented there
-- as `Σ α, isProp ⟨α⟩` (p. 21:7); that presentation is not formalized here. Their Rosolini
-- propositions (§ 2.4, p. 21:5) correspond to the definedness of `RosPart`, with the differences
-- stated below, and `toRos_surjective_iff` relates `NInf` to them: `toRos` is onto iff LPO;
-- compare the quoted sentence. There a proposition `A` is Rosolini when
-- `∃ α, isProp⟨α⟩ × (A = ⟨α⟩)` with `⟨α⟩ = Σ n, α n = 1` (p. 21:4); in `RosPart` the existential
-- is a `Prop`, definedness is `↔`, not `=`, and `isProp⟨α⟩` (`α` true at most once) is dropped,
-- as in TypeTopology `NotionsOfDecidability.SemiDecidable`, whose `is-semidecidable` "is called
-- isRosolini in [EK2017]" (retrieved 2026-11-01). The trichotomy route through `hmap` is
-- constructed here, not from a source.
-- `ofOption` is `ι𝟙 : ℕ + 𝟙 → ℕ∞` in TypeTopology's module
-- `TypeTopology.GenericConvergentSequence` (retrieved 2026-10-29), which also holds `ℕ∞-density`,
-- `ι𝟙-dense` and `not-finite-is-∞`. `density` is the two-map form of Escardó's Lemma 3.4, by the
-- same argument, with Lemma 3.3 (pp. 4–5); it is the `Y = ℕ∞` instance of `ℕ∞-density`;
-- `not_not_mem_range_ofOption` his fullness of `ℕ ∪ {∞}` (Lemma 3.3, p. 4; `ι𝟙-dense`,
-- `not-finite-is-∞`). `rightInverse_of_leftInverse` is an instance of TypeTopology
-- `dense-maps-into-¬¬-separated-types-are-rc` (module `TypeTopology.Density`) at `ι𝟙` with
-- `ι𝟙-dense`, using that `NInf` is ¬¬-separated (`NInf.separated`): `ofOption` is
-- right-cancellable against ¬¬-separated codomains (the `example` after `density` above), so a
-- left inverse is a right inverse. `lpo_of_rightInverse`: compare `ι𝟙-has-section-gives-LPO`, and
-- `equivOptionOfLPOData`: compare `LPO-gives-ι𝟙-is-equiv` (module `Taboos.LPO`, retrieved
-- 2026-10-30), where a section of `ι𝟙` is our right inverse, a retraction our left inverse, and `LPO`
-- is every point of `ℕ∞` decidably finite. `surjective_ofOption_iff` is his LPO row (p. 4);
-- compare his Corollary 3.7 (p. 5). For a model in which `ℕ ⊔ {∞} → ℕ∞` is not an isomorphism, see
-- D. Wärn, arXiv:2409.12835 (2024), Lemma 2, p. 3; his `ℕ∞` is the one-point compactification in
-- LCond (light condensed sets), which is not related to `NInf` in Lean here.
-- `markovPrinciple_of_lpo`: compare Escardó's "LPO ⟺ WLPO ∧ MP" (p. 4). The left-inverse form
-- `lpo_of_leftInverse` was not located as one statement as of 2026-10-30, searched as follows:
-- GitHub code search of TypeTopology for `ι𝟙`, for
-- `"is-section ι𝟙" OR "retraction ι𝟙" OR "ι𝟙-has-retraction"`, for `is-dense has-retraction` and
-- for `ℕ∞ retraction LPO`; the 2013 paper; theoremsearch in four phrasings; the open web. The
-- composition is assembled here from his lemmas. In the pinned Mathlib, `DenseRange.equalizer` is a
-- topological analogue of `density` and does not apply to `NInf` as a bare type; `exact?` on the
-- statements of `density` and `rightInverse_of_leftInverse`, run against the corpus before these
-- lemmas existed, closed neither (2026-10-30).

/-! ### § XXVIII. The slot machine: possibility on the motion, one run's crossing under typicality -/
-- Reading: OVER's possibility of leaving a point is a fact about the motion; whether ONE run leaves
-- is a fact about that run. The measure sits beside the die, on the tapes that drive runs.
-- Definitions and proofs: `ZeroParadox/Information/CrossingTrials.lean` § IV–VII.
#check @ZeroParadox.slotMotion                 -- Statement: on `Bool`, UP the identity; every point steps to itself, and `false` steps to `true`
#check @ZeroParadox.slotMotion_leavesAt_false  -- Statement: `false` steps elsewhere and steps to itself
#check @ZeroParadox.slotMotion_selfOnlyAt_true -- Statement: `true` steps to itself and to nothing else
#check @ZeroParadox.Motion.LaxHom.leavesAt     -- Statement: along a one-to-one lax map, stepping elsewhere at `y` gives it at the image of `y`
#check @ZeroParadox.slotRun_isRun              -- Statement: every tape drives a run of `slotMotion`
#check @ZeroParadox.slotRun_crosses_iff        -- Statement: the run starts at `false`, and reaches `true` iff the tape fires somewhere; both directions
#check @ZeroParadox.exists_fires_io            -- Statement: SOME tape fires infinitely often. Reading: the conclusion does not mention `p`, so `0 < p ≤ 1` does no work in it; the proof goes through measure one being nonempty
#check @ZeroParadox.fires_io_of_avoids         -- Statement: if `0 < p ≤ 1` and the tape avoids a class holding every zero-block test for `trials p hp`, it fires infinitely often; one way
#check @ZeroParadox.slotRun_image_departs_of_avoids -- Statement: under the same hypotheses and a one-to-one lax map, the image run is a run that leaves its start; one way
#check @ZeroParadox.squaresTape_not_avoids    -- Statement: if `0 < p ≤ 1` and `𝒯` holds every zero-block test for `trials p hp`, the squares tape does not avoid `𝒯`
-- Statement: sufficient, not necessary: the second `example` after `slotRun_image_departs_of_avoids`
-- in `ZeroParadox/Information/CrossingTrials.lean` gives, for every one-to-one lax map `φ`, every
-- `0 < p ≤ 1` and every class `𝒯` holding the zero-block tests for `trials p hp`, the squares tape,
-- whose image run under `φ` leaves its start, yet which does not avoid `𝒯`.
-- Statement: CONTROL: with no typicality hypothesis, the all-`false` tape drives a run of
-- `slotMotion` that is `false` at every stage, though `false` steps elsewhere.
example : (∀ n, ZeroParadox.slotRun (fun _ => false) n = false) ∧
    ZeroParadox.slotMotion.LeavesAt false :=
  ⟨fun n => by simp [ZeroParadox.slotRun], ZeroParadox.slotMotion_leavesAt_false.1⟩
-- Fired once gives T-SNAP's hypotheses: `ZeroParadox/Information/CrossingTrials.lean` § VIII.
#check @ZeroParadox.firedRun_spec              -- Statement: if the tape fires somewhere, the shifted run is `false` at stage 0 and `true` at every later stage
#check @ZeroParadox.t_snap_of_fires_once       -- Statement: if `φ` sends `false` to ⊥ of `L` and `true` elsewhere, and the tape fires somewhere (`hw`), `φ ∘ firedRun` meets `t_snap_given`'s `hcc1`, `hocc`; one way
#check @ZeroParadox.trials_fires_once          -- Statement: if `0 < p ≤ 1`, the tapes that fire somewhere have `trials p hp` measure one
#check @ZeroParadox.t_snap_of_avoids           -- Statement: § VI's hypotheses on a tape give its `hw` and `t_snap_of_fires_once`'s conclusion; one way
-- Reading: `hw` is the occurrence commitment in its slot chart (`ZeroParadox/Order/SnapCannotBe.lean` § II).
-- Statement: if ⊥ of `L` has a first step and the tape is Martin-Löf random for `trials p hp` with `0 < p`, some run from it also carries the cover `hcov`, one way: `snap_of_firstStep_MLRandom`, the carrier-to-run bridge in § XXIII.
-- Halting of the tape's first hitting time: `ZeroParadox/Information/TapeHalting.lean`.
#check @ZeroParadox.toComp_det_results_iff_slotRun -- Statement: `toComp (det w)` halts at exactly step `n` iff `slotRun w` is `false` at `n` and `true` at `n + 1`; both directions. Reading: the delay-type chart and the slot chart count one step, not two
#check @ZeroParadox.toComp_det_halts_ae         -- Statement: if `0 < p` and `p ≤ 1`, for `trials p hp`-almost every `w`, `w` fires and `toComp (det w)` halts at step `Nat.find hw`; one way. Reading: almost every, not every: ⊥ of `ℕ → Bool` never halts, and under `trials 0` the claim fails (TapeHalting § V)
-- The never-firing tape inside the ensemble: `ZeroParadox/Information/PoleWithinEnsemble.lean`.
#check @ZeroParadox.trials_bot_null            -- Statement: if `0 < p`, `{⊥}` of `ℕ → Bool` is `trials p hp`-null. Reading: almost surely, not surely: the only non-firing tape is ⊥ of `ℕ → Bool` (the CONTROL after it in the home file)
#check @ZeroParadox.bot_mem_support_iff        -- Statement: ⊥ of `ℕ → Bool` is in the support of `trials p hp` iff `p < 1`; both directions. Reading: COINCIDENCE for `0 < p < 1`: null and in the support at once; null is not absent
#check @ZeroParadox.bot_not_MLRandom           -- Statement: if `0 < p`, ⊥ of `ℕ → Bool` is not Martin-Löf random for `trials p hp`
#check @ZeroParadox.gapDecode_and_halts_of_MLRandom -- Statement: if `0 < p`, every tape `w` Martin-Löf random for `trials p hp` has `gapDecode w = some c` for some code `c`, and `toComp (det w)` terminates; no `p < 1` (`ZeroParadox/Computability/GapDecoder.lean`)
#check @ZeroParadox.dense_MLRandom             -- Statement: if `0 < p < 1`, the Martin-Löf random tapes for `trials p hp` are dense. Reading: dense, not every: ⊥ of `ℕ → Bool` is a limit of them and not one of them
#check @ZeroParadox.pole_within_ensemble_limit -- Statement: if `0 < p < 1`, random firing tapes with halting runs approach ⊥ of `ℕ → Bool` pointwise, `det` passing every `ofNat N`, and ⊥'s run does not halt. Reading: no map from ⊥ of a `ZPSemilattice` to this tape or to `trials p hp` is claimed (`mlRandom_and_snap_ae`)
#check @ZeroParadox.bot_support_three          -- Statement: the support of `trials p hp` is `{⊥}` of `ℕ → Bool` at `p = 0`, all of `ℕ → Bool` for `0 < p < 1`, and `{⊤}` at `p = 1`
#check @ZeroParadox.botMass_not_continuousAt_zero -- Statement: the `trials` mass of `{⊥}` of `ℕ → Bool`, with `p` clamped to `[0, 1]`, is not continuous at `p = 0`: 1 there, 0 for every `p > 0` (`trials_bot_mass_jump`)
#check @ZeroParadox.botMass_eq_iInf            -- Statement: that mass is the infimum over `n` of the mass of the length-`n` cylinder at ⊥, each continuous in `p` (`cylMass_continuous`). Reading: the jump is at infinity: every cylinder's mass is continuous in `p`
#check @ZeroParadox.pole_limit_explicit        -- Statement: the explicit tapes `fireAt n`, firing exactly at `n`, have halting runs and approach ⊥ of `ℕ → Bool` pointwise, `det` passing every `ofNat N`; ⊥'s run does not halt. Reading: choice attaches to typicality: the random limit `pole_within_ensemble_limit` measures `Classical.choice`, this one `[propext, Quot.sound]` (`ZeroParadox/Category/ChoiceCannotBe.lean` § III)
#check @ZeroParadox.fireAt_not_MLRandom        -- Statement: CONTROL, for `0 < p`, no `fireAt n` is Martin-Löf random for `trials p hp`
-- Reading: a heat-bath rate relocates `0 < p` into the choice of the rate's form (the sigmoid's codomain, at every `T`); it does not remove it, and no theorem consumes `T > 0` (PoleWithinEnsemble § VIII).
#check @ZeroParadox.glauber_fires_once         -- Statement: at every `ΔE`, `T`, the firing tapes have `trials (glauberExciteNN ΔE T)` measure one
#check @ZeroParadox.glauber_botMass            -- Statement: at every `ΔE`, `T`, `botMass (glauberExciteNN ΔE T) = 0`
#check @ZeroParadox.glauber_jump               -- Statement: if `0 < ΔE`: `botMass` 0 at every `T`, `glauberExcite ΔE T → 0` as `T → 0⁺`, and `botMass 0 = 1`

/-! ### § XXIX. A limit pinned from two directions: `PinnedLimit` -/
-- Reading: Tim's role, "squishy" in his word: pinned from below by the stages of a run and from the
-- step map by its fixed points. Definitions and proofs: `ZeroParadox/Die.lean` § XXIV.
#check @ZeroParadox.PinnedLimit                -- Statement: `c` is the least upper bound of `Set.range s`, is not in it, and is the least fixed point of `g`, and the run climbs (`Monotone s`)
#check @ZeroParadox.PinnedLimitUnique          -- Statement: `PinnedLimit g s c`, and every fixed point of `g` is `c`
#check @ZeroParadox.PinnedLimitAbove           -- Statement: `PinnedLimit` with clause (c) relative: the least fixed point of `g` at or above `s 0`
#check @ZeroParadox.PinnedLimit.toAbove        -- Statement: `PinnedLimit g s c → PinnedLimitAbove g s c`, for every run; the converse fails (ε₁, the CONTROL in `ZeroParadox/Order/UpAndOver.lean` § V)
#check @ZeroParadox.pinnedLimitAbove_iff_of_bot -- Statement: when `s 0` is ⊥ of the carrier, the two are equivalent; both directions
#check @ZeroParadox.pinnedLimit_iff_closure_omega -- Statement: monotone `g`, run from ⊥ of a partial order: `PinnedLimit` at `c` iff `c` is the least upper bound of the stages, `g c = c`, and no stage is fixed; both directions
-- Reading (cited, not claimed): the right side is closure ordinal ω (A. Das and L. Melgaard, FSCD
-- 2023, doi:10.4230/LIPIcs.FSCD.2023.23, 23:4, Example 2.9).
#check @ZeroParadox.not_pinnedLimitAbove_of_finite -- Statement: on a finite partial order, `PinnedLimitAbove` has no occupant, at any step and any run
#check @ZeroParadox.not_pinnedLimit_of_finite  -- Statement: on a finite partial order, `PinnedLimit` has no occupant, at any step and any run
#check @ZeroParadox.not_pinnedLimit_of_fixed_floor -- Statement: if `g` fixes a least point that nothing else is at or below, `PinnedLimit g s` has no occupant, for every run; one direction
#check @ZeroParadox.NInf.instPartialOrder      -- Statement: tape-wise order on `NInf`
#check @ZeroParadox.NInf.bot_eq                -- Statement: ⊥ of `NInf` is `NInf.ofNat 0`, the all-`false` tape
#check @ZeroParadox.NInf.top_eq                -- Statement: ⊤ of `NInf` is `NInf.infty`, the all-`true` tape
#check @ZeroParadox.NInf.succ_fixed_iff        -- Statement: `succ x = x ↔ x = ∞`; both directions
-- Reading (cited, not claimed): TypeTopology's `TypeTopology.GenericConvergentSequence` has both
-- halves, `unique-fixed-point-of-Succ : funext₀ → (u : ℕ∞) → u ＝ Succ u → u ＝ ∞` and
-- `Succ-∞-is-∞ : funext₀ → Succ ∞ ＝ ∞`; `TypeTopology.SquashedCantor` uses "the fact that ∞ is the
-- unique fixed point of Succ" (retrieved 2026-11-03).
#check @ZeroParadox.NInf.pinnedLimitUnique_succ -- Statement: `NInf.ofNat` is a run of `succ`, and `∞` occupies `PinnedLimitUnique succ NInf.ofNat`
#check @ZeroParadox.epsilon0_pinnedLimit       -- Statement: ε₀ occupies `PinnedLimit (ω^·) fundamentalSeq`, the tower from ⊥ of `Ordinal`
#check @ZeroParadox.epsilon0_not_pinnedLimitUnique -- Statement: ε₀ does not occupy `PinnedLimitUnique`: ε₁ is another fixed point
-- Statement: CARRIER. The strong form `PinnedLimitUnique` holds at `NInf`'s `∞`
-- (`NInf.pinnedLimitUnique_succ`) and fails at ε₀ (`epsilon0_not_pinnedLimitUnique`); no identity
-- between `∞` and ε₀ is stated.
#check @ZeroParadox.pinnedLimit_opow_eq_epsilon0 -- Statement: under ω^·, every occupant of `PinnedLimit`, over any run, is ε₀
#check @ZeroParadox.opow_selfOnlyAt_iff_epsilon -- Statement: under `Motion.ofFun (ω ^ ·)` on `Ordinal`, `y` steps to itself only iff `y = Ordinal.epsilon o` for some `o`; both directions
#check @ZeroParadox.ordinalCornerStep_pinnedLimitAbove -- Statement: at every floor `f`, `ordinalCornerStep f` occupies `PinnedLimitAbove (ω^·)` at the run from `succ f`
#check @ZeroParadox.epsilon_succ_pinnedLimitAbove -- Statement: ε_(o+1) occupies `PinnedLimitAbove (ω^·)` at the run from `succ ε_o`, for every `o`
#check @ZeroParadox.NInf.covered_limit_searchable -- Statement: each `NInf.ofNat n ⋖ NInf.ofNat (n + 1)`, `BotCovered` and `EveryStepCovered` hold, `∞` is a successor limit, and some `e` has `p (e p) = true → ∀ x, p x = true` for every `p`
-- Statement: INVARIANT: `PinnedLimitUnique` holds at `NInf`'s `∞` and at `WithTop ℕ`'s `⊤` with
-- `· + 1`, so the predicate does not separate the two carriers.
#check @ZeroParadox.pinnedLimitUnique_withTop
#check @ZeroParadox.PinnedLimit.isJoint        -- Statement: in a partial order, if `c` occupies `PinnedLimit g s c`, then `c` is a joint of (the stages, the fixed points of `g`); one way, and the `Bool` preorder CONTROL in `ZeroParadox/Order/DieJoints.lean` makes antisymmetry a premise
#check @ZeroParadox.epsilon0_isJoint           -- Statement: ε₀ is a joint of (the ω-tower from ⊥ of `Ordinal`, the fixed points of `ω^·`), by `epsilon0_pinnedLimit`; CONTROLs in the home file: ω is a joint too, and against the fixed points at or above ε₁ the tower has no cut point at ε₀
#check @ZeroParadox.PinnedLimitAbove.isJoint   -- Statement: in a partial order, if `c` occupies `PinnedLimitAbove g s c`, then `c` is a joint of (the stages, the fixed points of `g` at or above `s 0`); one way
#check @ZeroParadox.PinnedLimitAbove.isDualJoint -- Statement: the other end: an occupant for `g` read in `αᵒᵈ` is, in `α`, a dual joint of (the fixed points of `g` at or below `s 0`, the stages); one way
#check @ZeroParadox.not_pinnedLimitAbove_of_map_map_le -- Statement: ruled out along one run: in a partial order, if a run `s` of `g` has `g (g x) ≤ g x` at one stage `x = s k`, nothing occupies `PinnedLimitAbove g s`; one way. The other end, for `g` read in `αᵒᵈ` and `g x ≤ g (g x)`, is `not_pinnedLimitAbove_dual_of_le_map_map`
#check @ZeroParadox.not_reachedFromBelow_of_decreasing -- Statement: ruled out: in a partial order, `g (g x) ≤ g x` for every `x` leaves no run of `g` with an occupant of `PinnedLimitAbove`; one way, and add-one on `ℕ∞` is the CONTROL in the home file
#check @ZeroParadox.not_reachedFromAbove_of_increasing -- Statement: ruled out at the other end: `g x ≤ g (g x)` for every `x` leaves none for `g` read in `αᵒᵈ`; one way
#check @ZeroParadox.not_property_of_reached_both -- Statement: a self-map of a lattice, monotone or not, with the relative role filled from below and from above has none of the seven properties idempotent, extensive, contractive, tensive, dually tensive, increasing, decreasing
#check @ZeroParadox.exists_hasPattern_iff      -- Statement: over complete lattices in `Type` and monotone self-maps, a pattern of those seven properties and the four roles occurs iff it satisfies `PatternRules`; both directions; "only if" holds on every lattice in every universe (`HasPattern.rules`). Sources: `ZeroParadox/Order/DieJoints.md`
#check @ZeroParadox.card_patternRules          -- Statement: 34 of the 2048 patterns satisfy `PatternRules`
-- The role table of fourteen charts (`ZeroParadox/Givens.lean` § VII, `ChartRow`): one theorem per chart.
#check @ZeroParadox.ChartRow.dual              -- Statement: in any preorder, the row of `g` read in the dual order is the row of `g` with its two ends exchanged; both directions
#check @ZeroParadox.int_succ_row               -- Statement: ℤ, usual order, `n ↦ n + 1`: no floor, no ceiling, no role filled; 0 of ℤ at neither end
#check @ZeroParadox.nat_succ_row               -- Statement: ℕ, usual order, `n ↦ n + 1`: a floor, 0 of ℕ, and no other role filled
#check @ZeroParadox.ordinal_succ_row           -- Statement: `Ordinal` (universe 0), `Order.succ`: a floor, 0 of `Ordinal`, and no other role filled
#check @ZeroParadox.ordinal_opow_row           -- Statement: `Ordinal` (universe 0), `ω ^ ·`: floor 0 of `Ordinal`, no ceiling, both roles from below filled
#check @ZeroParadox.ninf_succ_row              -- Statement: `NInf`, `NInf.succ`: both ends, both roles from below, and a run that closes in on the ceiling
#check @ZeroParadox.bool_const_true_row        -- Statement: `Bool`, constant `true`: both ends, no limit role, and a step that lands on the ceiling from off it
#check @ZeroParadox.computation_think_row      -- Statement: `Computation Unit` in the order pulled back from `NInf`, `think`: the truth values of `ninf_succ_row`
#check @ZeroParadox.firstRecPhi_row            -- Statement: `ℕ → Part ℕ` by definedness, `firstRecPhi`: a floor, no ceiling, both roles from below filled
#check @ZeroParadox.z2_double_valuation_row    -- Statement: ℤ_[2] by `q2Val`, doubling: a run closes in on the ceiling, 0 of ℤ_[2]; roles from below filled
#check @ZeroParadox.z2_double_norm_row         -- Statement: ℤ_[2] by norm, doubling: a run closes in on the floor, 0 of ℤ_[2], without landing; roles from above filled
#check @ZeroParadox.q2_double_valuation_row    -- Statement: ℚ_[2], smaller norm above, doubling: no floor; a run closes in on the ceiling, 0 of ℚ_[2]
#check @ZeroParadox.q2_double_norm_row         -- Statement: ℚ_[2] by norm, doubling: no ceiling; a run closes in on the floor, 0 of ℚ_[2], without landing
#check @ZeroParadox.sphere_double_row          -- Statement: the 2-adic sphere by `lmSphV`, doubling: the relative role from below filled, the strict one not; 0 of ℚ_[2] the ceiling
#check @ZeroParadox.sphere_halve_row           -- Statement: the 2-adic sphere by `lmSphN`, halving: the truth values of `sphere_double_row`; 0 of ℚ_[2] the floor
#check @ZeroParadox.never_floor_of_le_map      -- Statement: ruled out: in any preorder, `x ≤ g x` for every `x` leaves no landing on a least point from off one, and no run from off one that closes in on it; one way. The other end is `never_ceiling_of_map_le`
#check @ZeroParadox.control_lands_without_closing_in -- Statement: CONTROL: a self-map of `Fin 3` lands on 0 of `Fin 3` and no run from off it closes in on it
#check @ZeroParadox.selfOnlyAt_of_reverse_ofFun -- Statement: for a map, a point reached only from itself steps to itself only; one way; CONTROL for a relation: `reverse_const_true_control`
#check @ZeroParadox.floor_reachedOnlyFromItself_iff -- Statement: in a partial order, a floor is reached only from itself iff it is fixed and never landed on from off it; the other end is `ceiling_reachedOnlyFromItself_iff`; CONTROL in a preorder: `floor_reachedOnlyFromItself_preorder_control`
#check @ZeroParadox.halving_reverse_no_limit_role -- Statement: reversing the motion is not reversing the order: on `ℝ≥0` halving fills the strict role from above, and its reverse, doubling, fills no limit role
#check @ZeroParadox.NInf.wlpo_of_iso           -- Statement: identifying the two carriers by an order isomorphism `NInf ≃o WithTop ℕ` gives WLPO (`[propext, Quot.sound]`); `lpo_of_iso`, next, gives LPO
#check @ZeroParadox.NInf.lpo_of_iso            -- Statement: any order isomorphism `NInf ≃o WithTop ℕ` gives `∀ r : ℕ → Bool, (∃ n, r n = true) ∨ ∀ n, r n = false`, LPO (`[propext, Quot.sound]`)
#check @ZeroParadox.NInf.iso_ofNat             -- Statement: any order isomorphism `e : NInf ≃o WithTop ℕ` has `e (ofNat n) = ↑n` at every `n`
#check @ZeroParadox.NInf.lpoData_of_iso        -- Statement: any order isomorphism `NInf ≃o WithTop ℕ` gives, for each `r : ℕ → Bool`, a `PSum (∃ n, r n = true) (∀ n, r n = false)`
#check @ZeroParadox.NInf.isoOfLPOData          -- Statement: conversely, a `PSum (∃ n, r n = true) (∀ n, r n = false)` for every `r : ℕ → Bool` gives an order isomorphism `NInf ≃o WithTop ℕ` (`[propext, Quot.sound]`)
#check @ZeroParadox.NInf.orderIsoWithTopClassical -- Statement: CONTROL: such an isomorphism from `Classical.propDecidable`, with no LPO hypothesis
#check @ZeroParadox.waitENat                    -- Statement: `orderIsoWithTopClassical` as `NInf ≃o ℕ∞`, the map `endVal_eq_wait` (§ XXX) reads waiting times through. Reading: the exact depth in `ℕ∞` costs at least LPO, not the tape: any `NInf ≃o ℕ∞` gives LPO (`NInf.lpo_of_enatIso`, `ZeroParadox/Valuation/DepthIsWait.lean`), and LPO given as data suffices for `NInf ≃o WithTop ℕ` (`NInf.isoOfLPOData`)

/-! ### § XXX. First-occurrence time as a Galois insertion: tapes onto `NInf`, order reversed -/
-- Reading: Tim's "bend" (2026-11-03): one tape, a firing record in `ℕ → Bool` (pointwise order) and a
-- waiting time `NInf.det` in `NInf`. "Time" is his reading, not a claim. Definitions and proofs:
-- `ZeroParadox/Die.lean` § XXV.
-- Statement: the waiting time is the 2-adic depth on `End` (`endVal_eq_wait`, below) and the step at
-- which `toComp (det w)` halts (`toComp_det_results_iff`, `ZeroParadox/Information/TapeHalting.lean`;
-- `toComp_det_results_iff_slotRun`, § XXVIII).
#check @ZeroParadox.NInf.det_antitone          -- Statement: `det` is antitone: `r ≤ r'` gives `det r' ≤ det r`
#check @ZeroParadox.NInf.det_poles             -- Statement: `det ⊥ = ⊤` and `det ⊤ = ⊥`, ⊥ and ⊤ of `ℕ → Bool` to ⊤ and ⊥ of `NInf`
-- Statement: CARRIER. The all-`false` tape is ⊥ of `ℕ → Bool`; its waiting time is ⊤ of `NInf`, `∞`
-- (`det_poles`), and that point occupies `PinnedLimitUnique succ ofNat`:
#check @ZeroParadox.NInf.det_bot_pinnedLimitUnique
#check @ZeroParadox.NInf.le_det_iff            -- Statement: `x ≤ det r ↔ r ≤ negS x`; both directions
#check @ZeroParadox.NInf.det_gi                -- Statement: `det` into `NInfᵒᵈ` and `negS` form a Galois insertion (Mathlib `GaloisInsertion`)
-- Reading: collapsed to the two poles of each carrier, an order-reversing bijection is `swap`
-- (`Pole.eq_swap_of_antitone_bijective`, `ZeroParadox/Valuation/PoleCorners.lean` § VII); the CARRIER line stands.
-- Statement: `(det r).1 n = !(partialSups r n)` at every `n`, pointwise against Mathlib's `partialSups`
-- (the `example` after `det_gi`, `ZeroParadox/Die.lean` § XXV). Axioms: `det_gi` `[propext, Quot.sound]`,
-- Mathlib's `partialSups.gi` `[propext, Classical.choice, Quot.sound]`.
-- Statement: `det r = ofNat n` iff `n` is the first `k` with `r k = true` (`det_eq_ofNat_iff`, below; the
-- `example` in `ZeroParadox/Die.lean` § XXV is its instance at `Nat.find hw`)
-- and `det r = infty` iff it never does (`NInf.det_eq_infty_iff`): `det r` is the first hitting time
-- of `true` in `r`, as `Nat.find` is in `firedRun` (`ZeroParadox/Information/CrossingTrials.lean`).
#check @ZeroParadox.NInf.detHom                -- Statement: `det` as a `BoundedOrderHom` from `ℕ → Bool` into `NInfᵒᵈ`
#check @ZeroParadox.NInf.no_lower_adjoint      -- Statement: no `g` has `g x ≤ r ↔ det r ≤ x`
#check @ZeroParadox.NInf.det_not_injective     -- Statement: `det` is not injective
#check @ZeroParadox.NInf.det_exactS            -- Statement: `exactS` is a second section of `det`; `exactS (ofNat j)` fires exactly at `j`, `exactS infty` never (examples in `ZeroParadox/Die.lean` § XXV)
#check @ZeroParadox.NInf.exactS_not_mono       -- Statement: and `exactS` is neither antitone nor monotone
#check @ZeroParadox.NInf.naiveS_fails          -- Statement: `naiveS` is not a section: `det (naiveS (ofNat 0)) = ∞`
#check @ZeroParadox.NInf.head_also_poles       -- Statement: CONTROL: `firstBitWait` is antitone with both poles and is not `det`
#check @ZeroParadox.NInf.const0_fails          -- Statement: CONTROL: the constant `ofNat 0` is antitone and misses `det ⊥ = ⊤`
#check @ZeroParadox.NInf.constInf_fails        -- Statement: CONTROL: the constant `∞` is antitone and misses `det ⊤ = ⊥`
#check @ZeroParadox.NInf.no_nat_wait           -- Statement: CONTROL: no antitone `f : (ℕ → Bool) → ℕ` sends the tape firing exactly at `n` to `n`
#check @ZeroParadox.NInf.nat_no_top            -- Statement: CONTROL for `det_poles`: no `b : ℕ` is a top of `ℕ`, so no map into `ℕ` sends ⊥ of `ℕ → Bool` to a top
#check @ZeroParadox.NInf.tape_bot_le           -- Statement: `⊥ ≤ r` on `ℕ → Bool` with axioms `[propext]`; Mathlib's `bot_le` there carries `Classical.choice` (`NInf.mathlib_bot_le_tape`)
-- Statement: TypeTopology `TypeTopology.GenericConvergentSequence` has
-- `ℕ∞-retract-of-Cantor : funext₀ → retract ℕ∞ of (ℕ → 𝟚)`, with retraction `ℕ→𝟚-to-ℕ∞` built from
-- `force-decreasing` and section `ι` (retrieved 2026-11-04). `det` is `ℕ→𝟚-to-ℕ∞` after bitwise
-- complement: `det r` satisfies `force-decreasing`'s two defining equations at `β = !r` (the `example`
-- in `ZeroParadox/Die.lean` § XXV). `negS` is complement after `ι`, by its definition.
#check @ZeroParadox.det_eq_ofNat_iff            -- Statement: `det w = ofNat n` iff `w n = true` and `w k = false` for every `k < n`; both directions
#check @ZeroParadox.det_tapeCons_false          -- Statement: prepending `false` delays the waiting time by one: `det (tapeCons false r) = succ (det r)`
-- The bend on ⊥ of `End`: `ZeroParadox/Valuation/DepthIsWait.lean`.
#check @ZeroParadox.endVal_eq_wait              -- Statement: `endVal x = waitENat (det (tapeIso x))`. Reading: the 2-adic depth on `End` and the waiting time of its digit tape are one number, not two quantities
#check @ZeroParadox.endVal_gi                    -- Statement: `toDual ∘ endVal` is the lower adjoint of a Galois insertion (Mathlib `GaloisInsertion`), transported from `det_gi`
#check @ZeroParadox.endVal_no_lower_adjoint     -- Statement: no `g : ℕ∞ → End` has `g v ≤ x ↔ endVal x ≤ v`. Reading: a section on one side, no adjoint on the other, as for `det`
#check @ZeroParadox.endVal_not_injective        -- Statement: `endVal` is not injective. Reading: depth forgets the tape after its first nonzero digit, as halting does (the last CONTROL in `ZeroParadox/Information/TapeHalting.lean`)
#check @ZeroParadox.template_descent           -- Statement: on a `WellFoundedLT` partial order, if `f` is inflationary with upper adjoint `g`, iterating `g` from a seed reaches, in finitely many steps, the greatest fixed point of `f` at or below the seed, and stays there (`ZeroParadox/Order/AdjointTemplate.lean`). Reading: the self-map case of an adjoint descent; `det` and `endVal` map between two carriers
#check @ZeroParadox.opow_no_upper_adjoint      -- Statement: `ω ^ ·` on `Ordinal` has no upper adjoint; `opow_lower_gc`: it has the lower adjoint `y ↦ sInf {x | y ≤ ω ^ x}` (`ZeroParadox/Ordinal/CnfLogFibres.lean`)
#check @ZeroParadox.add_no_upper_adjoint       -- Statement: for `b ≠ 0`, `b + ·` on `Ordinal` has no upper adjoint; `two_mul_lower_gc`, `mul_two_lower_gc`: `2 * ·` and `· * 2` have lower adjoints (`ZeroParadox/Ordinal/NormalBand.lean` § III-b)
#check @ZeroParadox.ceil_floor_gc              -- Statement: `ceilR` is the lower adjoint of `floorR` (`ZeroParadox/Category/RoundingDie.lean`)
#check @ZeroParadox.firstRecPhi_no_upper_adjoint -- Statement: `firstRecPhi` has no upper adjoint on `ℕ → Part ℕ` (`ZeroParadox/Computability/Kleene.lean`)
#check @ZeroParadox.enat_pred_gc               -- Statement: in `ℕ∞`'s own order, `y ↦ y - 1` is the lower adjoint of `· + 1`; `enat_succ_no_upper_adjoint`: `· + 1` has no upper adjoint; `enat_pred_descent`: from `n : ℕ`, `n` steps reach 0 of `ℕ∞`, and ⊤ of `ℕ∞` is fixed (`ZeroParadox/Settheory/Model.lean`)

/-! ### § XXXI. Two copies of a motion: pairing, doubling, and the tree -/
-- Reading: Tim's rulings (2026-11-11): the doubling premise uses the interleaving pairing; doubling, a
-- fixed pole and non-degeneracy are three separate premises, each provisional. Definitions and proofs:
-- `ZeroParadox/Die.lean` § XXVI; carrier controls: `ZeroParadox/Valuation/DoublingAndTree.lean` § IX.
#check @ZeroParadox.Motion.prod                -- Statement: the lockstep pairing: UP componentwise, a step moves both coordinates
#check @ZeroParadox.Motion.aprod               -- Statement: the interleaving pairing: UP componentwise, a step moves one coordinate (Mathlib `Prod.GameAdd`)
#check @ZeroParadox.Motion.rtg_gameAdd_iff     -- Statement: reachability under `Prod.GameAdd R S` is reachability in each coordinate; both directions. Contrast: the lockstep square does not factor so (`sync_rtg_not_product`, below)
#check @ZeroParadox.Motion.StrictIso.equivCoalgIso -- Statement: isomorphisms of motions from `M` to `N` are equivalent (Mathlib `Equiv`) to isomorphisms from `M.toCoalgebra` to `N.toCoalgebra` in Mathlib's `Endofunctor.Coalgebra` category
#check @ZeroParadox.Motion.ADoubling           -- Statement: PREMISE, `M` is isomorphic to `M.aprod M`; `Doubling` is the same for `M.prod M`
#check @ZeroParadox.Motion.FixedPole           -- Statement: PREMISE, the isomorphism sends `r` to `(r, r)`
-- Statement: CONTROL: on ℕ and ℕ × ℕ with UP the identity and the empty step, `Nat.unpair` is a
-- strict isomorphism with a fixed pole at `0` and none at `1`.
open ZeroParadox.Motion in
example : ∃ e : StrictIso (ofTotal (id : ℕ → ℕ) (fun _ => rfl) (fun _ _ => False))
      (ofTotal (id : ℕ × ℕ → ℕ × ℕ) (fun _ => rfl) (fun _ _ => False)),
    e.hom.toFun = Nat.unpair ∧ FixedPole e 0 ∧ ¬ FixedPole e 1 := by
  refine ⟨{ hom := ⟨Nat.unpair, fun h => h.elim, fun x => ?_⟩,
            inv := ⟨fun p => Nat.pair p.1 p.2, fun h => h.elim, fun p => ?_⟩,
            left_inv := Nat.pair_unpair,
            right_inv := fun p => Nat.unpair_pair p.1 p.2 }, rfl, ?_, ?_⟩
  · show Part.some (Nat.unpair x) = (Part.some x).map Nat.unpair
    rw [Part.map_some]
  · show Part.some (Nat.pair p.1 p.2) = (Part.some p).map _
    rw [Part.map_some]
  · show Nat.unpair 0 = (0, 0); rfl
  · show ¬ Nat.unpair 1 = (1, 1)
    intro h
    have := congrArg Prod.fst h
    simp [Nat.unpair, Nat.sqrt] at this
#check @ZeroParadox.Motion.NonDegenerateAt     -- Statement: PREMISE, `r` reaches some `a` that does not reach `r` back
#check @ZeroParadox.Motion.tree_of_aDoubling   -- Statement: an isomorphism `M ≅ M.aprod M`, `r` reaching `e⁻¹ (r, r)`, and `NonDegenerateAt r` give a map from `Bool` words, `[]` at `r`, along which reachability is the prefix order; one way
#check @ZeroParadox.Motion.tree_of_aDoubling_pole -- Reading: if a motion doubles by interleaving, with a fixed pole at `r` and a point reachable from `r` that cannot reach `r` back, then reachability forks at every node of a copy of the binary tree rooted at `r`; one way, and the converse is not claimed
#check @ZeroParadox.sync_no_bridge             -- Reading: with the lockstep pairing in place of the interleaving one, the same three premises do not force such a tree: `endTopMotion` meets all three and carries none, its lockstep square not carrying reachability coordinatewise (`sync_rtg_not_product`)
#check @ZeroParadox.sync_rtg_not_product       -- Statement: in `endTopMotion`, ⊥ of `End` reaches itself and `topEnd`, and in the lockstep square (⊥, ⊥) does not reach (⊥, `topEnd`)
#check @ZeroParadox.Motion.ADoublingEmb        -- Statement: PREMISE, a one-to-one strict map `M.aprod M → M`; implied by `ADoubling` (`aDoublingEmb_of_aDoubling`)
#check @ZeroParadox.Motion.not_aDoublingEmb_of_finite -- Statement: non-members: every motion on a finite carrier with two distinct points
#check @ZeroParadox.Motion.fin3_not_aDoublingEmb -- Statement: non-member: `fin3Motion`
#check @ZeroParadox.Motion.fin3_doubling_control -- Reading: loop, climb and corner together do not force doubling: `fin3Motion` has all three and doubles in neither pairing
#check @ZeroParadox.endFlip_doubling_control   -- Reading: interleaving doubling with a loop and a corner and no climb, and its reachability carries the tree at ⊥ of `End`; with `unitMotion_not_corner` and the no-loop `example` below, doubling forces none of corner, loop, climb
#check @ZeroParadox.Motion.unit_doubling_degenerate -- Reading: non-degeneracy is load-bearing: `unitMotion` meets both doublings, fails only `NonDegenerate`, and carries no tree (next `example`)
-- Statement: on `unitMotion` no map from `Bool` words carries reachability as the prefix order.
example : ¬ ∃ f : List Bool → Unit, ∀ l l',
    Relation.ReflTransGen ZeroParadox.Motion.unitMotion.step (f l) (f l') ↔ l <+: l' :=
  fun ⟨f, hf⟩ => absurd ((hf [false] []).1 (.single trivial)) (by decide)
#check @ZeroParadox.Motion.unitMotion_not_corner -- Statement: the corner of `unitMotion` does not fire
-- Statement: `unitMotion` does not loop: a loop needs a step to a second point.
example : ¬ ZeroParadox.Motion.unitMotion.Loop := fun ⟨_, _, _, _, hne, _⟩ => hne rfl
#check @ZeroParadox.comb_not_aDoubling         -- Statement: `combLeMotion` (UP the identity, a step `≤` on `Comb`) does not meet `ADoubling`
#check @ZeroParadox.nn_tree                    -- Reading: doubling forces the tree without discreteness: `ℕ → ℝ≥0` doubles (`nnDouble`), ⊥ of it has no cover, it is not strongly atomic, and `BTree` embeds at ⊥
#check @ZeroParadox.comb_atomic_no_tree        -- Reading: and discreteness does not force the tree: `Comb` is strongly atomic and embeds no `BTree`
#check @ZeroParadox.epsilon0_control           -- Reading: the second point the tree theorem uses supplies only non-degeneracy; ε₀ ≠ ⊥ of `Ordinal` (`epsilon0_ne_bot`) is such a point, and `Ordinal` neither doubles nor embeds `BTree`, so naming that point ε₀ adds nothing
#check @ZeroParadox.Motion.tree_of_square     -- Statement: for any reflexive transitive `L` (no antisymmetry, no least element), a map `j` with `L (j p) (j q) ↔ L p.1 q.1 ∧ L p.2 q.2`, any root `r` with `L r (j (r, r))` and any `a` with `L r a` and not `L a r`: a map from `Bool` words, `[]` to `r`, along which `L` is the prefix order; one way
-- Statement: `square_embed_forces_btree` is the order case of `Motion.tree_of_square` (the `example` in
-- `ZeroParadox/Valuation/DoublingAndTree.lean` § IX).
#check @ZeroParadox.perfectSpace_pi_iff         -- Statement: a product `∀ n, β n` of nonempty discrete levels is perfect iff infinitely many levels are nontrivial; both directions; the case `β n = Bool` indexes the branches of the word tree above one-to-one, given `f` carrying `L` as the prefix order (`wordBranch_injective`, `wordBranch_surj` below)
#check @ZeroParadox.pi_crowded_and_cut          -- Statement: with infinitely many nontrivial levels, the branch space is perfect and no path from `[0,1]` joins two distinct points
#check @ZeroParadox.square_branches            -- Statement: under the hypotheses of `Motion.tree_of_square`, a family `c : (ℕ → Bool) → ℕ → α`, injective, with `c s 0 = r`, `L`-increasing in depth, `L`-incomparable past a first difference, and with no isolated branch: for every `s`, `n` some `c t ≠ c s` agrees with `c s` at depths `0..n` (`ZeroParadox/Order/DieBranches.lean`); one way
#check @ZeroParadox.wordBranch_injective       -- Statement: if `f` carries `L` as the prefix order on `Bool` words, `s ↦ wordBranch f s` is one-to-one
#check @ZeroParadox.wordBranch_surj            -- Statement: if `f` carries `L` as the prefix order on `Bool` words, every `L`-increasing `f (w n)` with `w n` of length `n` is the branch of exactly one `s : ℕ → Bool`
#check @ZeroParadox.wordBranch_near            -- Statement: if `f` carries `L` as the prefix order on `Bool` words, for every `s` and `n` some `t ≠ s` has a different branch agreeing with that of `s` at depths `0..n`
#check @ZeroParadox.cylinder_agree_and_branch  -- Statement: in Cantor space `ℕ → Bool`, at every `x` and depth `n`, every route in the cylinder set `PiNat.cylinder x n` agrees with `x` below `n` (that half is `PiNat.mem_cylinder_iff`, for any letter type), and there exist two of them that differ at position `n`; `cylinder_next_forced` is the `ℕ → Unit` control (`ZeroParadox/Information/AgreementPoint.lean`)
#check @ZeroParadox.range_cylResolve           -- Statement: the plays `cylResolve σ y n` over all policies `σ : List β → β` from the depth-`n` node of `y` are exactly `PiNat.cylinder y n`; a route there following `σ` from `n` is the play (`eq_cylResolve_of_followsFrom`)
#check @ZeroParadox.cylResolveMotion_isLanding_iff -- Statement: `y ↦ cylResolve σ y n` is idempotent, the UP leg of a die (`Motion.ofTotal`), whose landings are the routes following `σ` from depth `n`; two routes have the same play iff they share the depth-`n` node (`cylResolve_eq_iff`)
#check @ZeroParadox.cylSquare_iff              -- Statement: one level deeper along the letter `a`, then playing `σ`, equals playing `σ` from the node iff `a` is `σ`'s letter there; off it the play lands in a sibling cylinder set (`cylSquare_off_choice_sibling`)
#check @ZeroParadox.cylResolve_not_injective   -- Statement: for nontrivial `β`, policy to play is not injective; child to parent is not injective either (`cylinder_children_ne`), and each child is a strict subset of its parent (`cylinder_child_strict`)
#check @ZeroParadox.missed_propagates          -- Statement: if no path begins with the first `n` letters of a depth-`m` word `w`, no path begins with `w`; the pigeonhole bound is Mathlib's `Fintype.card_le_of_surjective`
#check @ZeroParadox.sqWord_branch_semiconj_cons -- Statement: the `Motion.sqWord` branch map sends prepend-`b` (`tapeCons b`) on tapes to `sqLayer b` on branches (`Function.Semiconj`)
#check @ZeroParadox.wordBranch_isClosedEmbedding -- Statement: if `f` carries `L` as the prefix order, for any T2 topology on `α`, `wordBranch f` is a closed embedding into `ℕ → α`
#check @ZeroParadox.dist_wordBranch            -- Statement: if `f` carries `L` as the prefix order, `dist (wordBranch f s) (wordBranch f t) = dist s t / 2` for `PiNat.dist`
#check @ZeroParadox.dist_wordBranch_succ       -- Statement: if `f` carries `L` as the prefix order, `dist (fun n => wordBranch f s (n + 1)) (fun n => wordBranch f t (n + 1)) = dist s t` for `PiNat.dist`
#check @ZeroParadox.padicTape_neg_one_sub      -- Statement: on ℤ_[2], `padicTape (-1 - x) = fun n => !(padicTape x n)`; beside `padicTape_two_mul` (`ZeroParadox/Valuation/DepthIsWait.lean`)
#check @ZeroParadox.padic_sqWord_branch_semiconj -- Statement: `x ↦ wordBranch (Motion.sqWord j r a) (tapeIso (padicEndHomeo x))` sends `2 * x` on ℤ_[2] to `sqLayer false` (`Function.Semiconj`)
#check @ZeroParadox.sqLayer_false_along_iff    -- Statement: under `Motion.sqWord_le_iff`'s hypotheses, `L` runs from depth `n` of the branch of `s` to depth `n + 1` of its `sqLayer false` image iff `s` is `false` below `n`; both directions
#check @ZeroParadox.swap_not_separates         -- Statement: a predicate on tapes invariant under `s ↦ fun n => !s n` holds at the all-false tape iff at the all-true tape; the swap is an order automorphism of the word tree (`map_not_prefix_automorphism`)
#check @ZeroParadox.vFlip_prefix_iff           -- Statement: the vertex flip `vFlip p` on `List (Fin 2)` preserves and reflects the prefix order (`ZeroParadox/Order/DieBranches.lean` § VII)
#check @ZeroParadox.vFlip_adj_iff              -- Statement: `vFlip p` preserves and reflects adjacency in `tree`
#check @ZeroParadox.prefixAut_bounded_fixes_nil -- Statement: a bijection of the words of length at most `n` preserving and reflecting the prefix order fixes `[]`
#check @ZeroParadox.prefixMono_fixes_nil       -- Statement: a prefix-monotone self-map of `List (Fin 2)` with `[]` in its range fixes `[]`
#check @ZeroParadox.cons_zero_moves_nil        -- Statement: CONTROL — prepend-`0` preserves and reflects the prefix order and moves `[]`
#check @ZeroParadox.no_tree_finite             -- Statement: CONTROL — on a finite carrier no `f : List Bool → α` carries any relation as the prefix order

/-! ### § XXXII. T-H3's four conjuncts, each as a motion on its own carrier -/
-- Reading: CARRIER — four carriers, each fit beside its control in `ZeroParadox/Multihomed/TH3Die.lean`;
-- the two cross-links are obstructions through maps, and no equation across carriers is stated.
#check @ZeroParadox.th3_A_fit                  -- Statement: `MachinePhase`, UP `join · c₁`: `c₀` goes UP to `c₁`, the only landing; `c₀` leaves, `c₁` steps to itself only
#check @ZeroParadox.th3_B_fit                  -- Statement: `Q₂`, OVER Mathlib's `Joined`: every step into `0` starts at `0` (`c3_irreversible`)
#check @ZeroParadox.th3_B_every_point_selfOnly -- Statement: in that path motion EVERY point of `Q₂` steps to itself only, so (B) does not single out `0`
#check @ZeroParadox.th3_C_fit                  -- Statement: UP constant at the mixture, `Th3JsdAlong` holds. Reading: a fit as DATA only; the mixture and the quantity are supplied, not computed by a die premise
#check @ZeroParadox.th3_D_climb                -- Statement: `StateSpace n`, UP projection onto `ℂ ∙ e₀`, OVER `e₀ → e₁`: the motion climbs (`t4_snap_orthogonal`); `th3_D_control` loops instead at `e₀ + e₁`
#check @ZeroParadox.th3_AB_collapse            -- Statement: a map carrying join steps to path steps in `Q₂` with `c₁ ↦ 0` sends `c₀ ↦ 0`; the ℝ control `th3_AB_control_real` carries every step
#check @ZeroParadox.th3_AD_no_upLax            -- Statement: no map `c₀ ↦ e₁`, `c₁ ↦ e₀` makes the UP square lax; `th3_AD_control` builds one at `e₀ + e₁`

/-! ### § XXXIII. The orbit family: three "doubling never lands" results as motions -/
-- Reading: CARRIER — each fit beside its control in `ZeroParadox/Multihomed/OrbitDie.lean`; only the
-- first result has the shape "never lands against lands", and no equation across carriers is stated.
#check @ZeroParadox.od_never_arrives           -- Statement: if every step into `y` starts at `y`, no other point arrives at `y` (repackages `Motion.not_noEntry_of_arrives`)
#check @ZeroParadox.od_RT_padic_fit            -- Statement: doubling on `Q₂`: `x ≠ 0` never arrives at `0` of `Q₂`; `od_halve_arrives`: every natural arrives at `0` of ℕ under halving
#check @ZeroParadox.od_RT_collapse_ring        -- Statement: a map carrying halving steps to doubling steps on any commutative ring is `0`; its proof uses the source's self-step at `0` and fork at `2 * n`, that the target step is the function `z ↦ 2 * z`, and that `z = 2 * z` forces `z = 0`. The self-step is that proof's route, not a requirement: carrying only steps between distinct points still forces `0` (the `example` after it in `ZeroParadox/Multihomed/OrbitDie.lean`); `od_RT_reverse_map` is not obstructed
#check @ZeroParadox.od_PM_same_shape           -- Statement: INVARIANT — from the image of a nonzero rational, doubling never lands on `0` of `Q₂` nor on `0` of ℝ; every `x ≠ 0` of `Q₂` is `od_RT_padic_fit`; the difference is the lifted norm order (`od_PM_fit`)
#check @ZeroParadox.od_PM_collapse             -- Statement: a step-carrying map `Q₂ → ℝ` monotone for the norm orders is `0`; the reverse is `od_PM_collapse_rev`
#check @ZeroParadox.odQ2toMarkovHom            -- Statement: a strict map from doubling on `Q₂` into the Markov step at `1/4`, balanced exactly at `0` (`od_NM_hom_balance`)

/-! ### § XXXIV. The collapse family: one lemma in two forms, six legacy results as instances -/
-- Reading: CARRIER — each instance beside its control in `ZeroParadox/Multihomed/CollapseDie.lean`;
-- each form consumes the target's step at one point, and no equation across carriers is stated.
#check @ZeroParadox.cd_collapse_in             -- Statement: IN form: every point has a path to `y` and every step into the image of `y` starts there, so a step-carrying map is constant
#check @ZeroParadox.cd_collapse_out            -- Statement: OUT form: `t` steps to every point and the image of `t` has at most one successor, so a step-carrying map is constant
#check @ZeroParadox.cd_not_injective_of_loop   -- Statement: a lax map from a looping motion into one whose landings step only to themselves is not one-to-one
#check @ZeroParadox.cd_tiz_doubling_collapse   -- Statement: a map carrying join steps of a `ZPSemilattice` to doubling on `Q₂` is `0`, its proof from A4 alone; the conclusion holds into any commutative ring from `join_idem` (the `example` after it); reversed, `cd_tiz_reverse_doubling_collapse`
#check @ZeroParadox.cd_pred_to_doubling_const  -- Statement: a semiconjugacy from `Nat.pred` to doubling on `Q₂` is `0`; the other direction, `cd_doubling_to_pred`, is not obstructed
#check @ZeroParadox.cd_realization_bridges     -- Statement: `realization_bridges_both_valuations` without `x ≠ ⊥`, which follows from `ρ x ≠ 0` (`cd_realization_bot`)
#check @ZeroParadox.cd_run_into                -- Statement: under AX-G2's shape at `I`, a run of the hom motion at `I` at time `k` is, at every time `m ≤ k`, at an object not isomorphism-free with `I`
#check @ZeroParadox.cd_pole_fans_two           -- Statement: in the reverse of `ofFun cZero` on `Miniature.Pole`, `zero` steps to two distinct points (two-way branching as distinct step-successors)
#check @ZeroParadox.cd_pole_no_three           -- Statement: `Miniature.Pole` has no three pairwise distinct points, so no three-way branching
#check @ZeroParadox.cd_shift_tower_periodic    -- Statement: every lax map from `shiftMotion c` to `ordinalTowerMotion` takes fixed points of `α ↦ ω^α` and has period `⌜c⌝`, for every code `c`

/-! ### § XXXV. The limit retraction: an approach is finite arrival or a stage closure -/
-- Reading: CARRIER — each result beside its control in `ZeroParadox/Multihomed/LimitMotion.lean`;
-- the carriers are joined only by homeomorphisms, and no equation across carriers is stated.
#check @ZeroParadox.limitRetraction            -- Statement: the limit retraction of `g` (Abate–Bedford) restricted to convergent orbits, partial: defined at `x` exactly when the orbit of `x` converges, with value a limit, chosen; the limit is unique on a Hausdorff space, which `limitMotion` assumes
#check @ZeroParadox.limitMotion                -- Statement: for continuous `g` on a Hausdorff space, UP is `limitRetraction g` and OVER is `y = g x`; without continuity UP can fail to be idempotent (`lm_jumpMap_breaks_idem`, one discontinuous map)
#check @ZeroParadox.lm_tendsto_iff_arrival_or_closure -- Statement: the orbit of `x` tends to `p` iff `x` arrives at `p` and `p` is a landing, or no stage is a fixed point and the stages have a stage closure containing `p`; exclusive (`lm_not_arrives_of_closure`)
-- Statement: in `Ordinal`'s order topology `ordinalTowerMotion` is the limit motion of `α ↦ ω^α`, and that iff
-- holds for it (the first `example` of `ZeroParadox/Multihomed/LimitMotion.lean` § V).
#check @ZeroParadox.lm_not_arrives_infty       -- Statement: under `lmScale c` on `OnePoint K` no point of `K` arrives at `∞`: adjoining `∞` adds no step into it
#check @ZeroParadox.lm_mem_iff_omegaLim        -- Statement: on a compact Hausdorff space, `p` is the value of `limitRetraction g x` iff `omegaLim g x = {p}`
#check @ZeroParadox.lmIsoOfConj                -- Statement: a homeomorphism `e` with `e ∘ g = h ∘ e` is a strict isomorphism of the limit motions of `g` and `h`
#check @ZeroParadox.lmHealedIso                -- Statement: INVERSION — on `OnePoint K`, `onePointInv` is a strict isomorphism of the limit motions of `lmScale c` and `lmScale d`, `c * d = 1`, exchanging `0` and `∞`, two distinct points
#check @ZeroParadox.lm_torn_no_hom             -- Statement: inside `K`, if `c ^ n → 0` and `1 < ‖d‖`, no strict map of limit motions from `c`-scaling to `d`-scaling is field inversion; `lmBareInvIso` is one for the bare `ofFun` motions
#check @ZeroParadox.lmDipole                   -- Statement: `p ≠ q`, `p` is the limit sink of `M` off `q`, `q` the limit sink of `N` off `p`, and `N`'s OVER is `M`'s reversed; `lm_q2_dipole` on `OnePoint ℚ_[2]`, `lm_real_dipole` the ℝ control
#check @ZeroParadox.lm_reverse_not_partner     -- Statement: `Motion.reverse` of doubling on `OnePoint ℚ_[2]` keeps UP, so `∞` is not its limit sink off `0`: it is not the dipole partner
#check @ZeroParadox.lmReadsEquiv               -- Statement: for any space, map `f` and start `x`, the continuous maps out of `OnePoint ℕ` that send `0` to `x` and carry `Option.map Nat.succ` to `f` correspond one to one to the fixed points of `f` that are limits of the orbit of `x`
#check @ZeroParadox.lm_existsUnique_reads_iff  -- Statement: on a Hausdorff space there is exactly one such map iff the orbit tends to a fixed point of `f`; CONTROLS (`example`s there): the flip of `Bool`, `lmJumpMap`, adding `a ≠ 0` on `OnePoint ℚ_[p]`
#check @ZeroParadox.lm_reads_distinct_iff      -- Statement: on a T1 space the images of `0`, `1` and the last point are pairwise distinct iff `f (f x) ≠ f x`

/-! ### § XXXVI. The bend: the overlap condition, and scaling on `OnePoint ℂ` up to the die isomorphism -/
-- Reading: CARRIER — each result beside its control in `ZeroParadox/Multihomed/BendDie.lean`;
-- `Motion.StrictIso` asks no continuity, and no equation across carriers is stated.
#check @ZeroParadox.bend_AD_obstructed_iff     -- Statement: the (A)-(D) obstruction fires iff `⟪th3E0, v⟫ ≠ 1`; it does not separate `-th3E0`, `i • th3E0` and `th3E1` (`bend_no_separation`)
#check @ZeroParadox.bend_conj_of_norm_ne_one   -- Statement: if `‖c‖ ≠ 1` and `‖d‖ ≠ 1`, a homeomorphism of `OnePoint ℂ` conjugates `lmScale c` to `lmScale d`
#check @ZeroParadox.bend_iso_of_norm_ne_one    -- Statement: if `‖c‖ ≠ 1` and `‖d‖ ≠ 1`, the limit motions of `lmScale c` and `lmScale d` are strictly isomorphic
#check @ZeroParadox.spiral_not_mobius_conj_scale -- Statement: no `g` in `GL (Fin 2) ℂ` conjugates `diag(2i, 1)` to a scalar multiple of `diag(2, 1)`; `bend_conj_of_norm_ne_one` conjugates the two scalings by a homeomorphism
#check @ZeroParadox.spiral_not_mobius_map_conj_scale -- Statement: no `g` in `GL (Fin 2) ℂ` acting on `OnePoint ℂ` conjugates `z ↦ 2iz` to `z ↦ 2z`; a matrix fixing every point is scalar (`gl2_eq_smul_one_of_forall_smul_eq_self`)
#check @ZeroParadox.bendConjIso                -- Statement: the limit motions of `lmScale c` and `lmScale (conj c)` are strictly isomorphic; `bend_iso_I_negI` is `c = i`
#check @ZeroParadox.bend_halfturn_ne_quarterturn -- Statement: the half turn and the quarter turn are not strictly isomorphic; the proof uses that the half turn squares to the identity and the quarter turn does not
#check @ZeroParadox.bend_strictIso_iff_conj_of_periodic -- Statement: for continuous `g`, `h` on Hausdorff spaces with `g^[n] = id`, `h^[m] = id` (`0 < n`, `0 < m`), the limit motions are strictly isomorphic iff some bijection conjugates `g` to `h`
#check @ZeroParadox.bendFiveIso                -- Statement: rotation by `ζ = exp(2πi/5)` and by `ζ²` are strictly isomorphic limit motions on `OnePoint ℂ`; `bend_zeta_sq_conditions` checks the conditions of Rybalkina–Sergeichuk Lemma 2.1 fail for the pair
#check @ZeroParadox.bend_orderOf_eq_of_strictIso -- Statement: on `OnePoint K`, a strict isomorphism of the limit motions of `lmScale c` and `lmScale d` forces `orderOf c = orderOf d`; `bend_thirdturn_ne_halfturn` and `bend_thirdturn_ne_quarterturn` are instances
#check @ZeroParadox.bend_strictIso_of_primitive_same -- Statement: on `OnePoint ℂ`, any two primitive `n`-th roots of unity give strictly isomorphic limit motions; `bendFiveIso`'s pair is the case `n = 5`
#check @ZeroParadox.turn_strictIso_iff_orderOf_eq -- Statement: on `OnePoint K`, `K` a nontrivially normed field with `ProperSpace K`, scalings by `ξ` of finite order and by `ξ'` give strictly isomorphic limit motions iff `orderOf ξ = orderOf ξ'` (`ZeroParadox/Multihomed/TurnOrder.lean`); same order gives the isomorphism through `turn_strictIso_of_primitive_same` and `turn_conj_pow_of_coprime`
#check @ZeroParadox.complex_periodic_classes  -- Statement: on `OnePoint ℂ` every order `n > 0` occurs (`torsionOrders_complex`, the set `torsionOrders ℂ`), and two periodic scalings are strictly isomorphic iff their orders agree
#check @ZeroParadox.tumble_pi_eq_onePointInv   -- Statement: the SU(2) matrix `tumble π` acts on `OnePoint ℂ` as `onePointInv`, `z ↦ 1/z` (`ZeroParadox/Multihomed/Tumble.lean`); `tumbleMat_mem_SU2` for every `θ`
#check @ZeroParadox.tumble_zero_eq_infty_iff   -- Statement: `tumble θ` sends `0` of ℂ to `∞` of `OnePoint ℂ` iff `θ = (2k + 1)π`; otherwise to `i tan(θ/2)` (`tumble_zero_of_cos_ne`)
#check @ZeroParadox.tumble_mapsTo_zeroInfty_iff -- Statement: `tumble θ` maps `{0 of ℂ, ∞}` into itself iff `θ = kπ`; `tumble_half_pi_not_mapsTo` is the control `θ = π/2`
#check @ZeroParadox.tumble_half_pi_not_mem     -- Statement: CONTROL — `tumble (π/2)` is not in the group generated by scalings and inversion, which lies in the set-stabilizer of `{0 of ℂ, ∞}` (`scaleInvGroup_le_stabilizer`), whose converse fails: the second `example` after `tumble_half_pi_not_mem` in `ZeroParadox/Multihomed/Tumble.lean`, the swap of the points 1 and 2 of ℂ, keeps `zeroInfty` and is not in `scaleInvGroup`; the first `example` there is the converse of `tumble_of_mem_scaleInvGroup`, membership iff `θ = kπ`
#check @ZeroParadox.powOnePoint_fibre_ncard_one_iff -- Statement: for `n ≥ 2`, the fibre of `z ↦ z ^ n` on `OnePoint ℂ` over `y` is one point iff `y` is 0 of ℂ or ∞ of `OnePoint ℂ` (`ZeroParadox/Multihomed/PowerMap.lean`); over `w ≠ 0` of ℂ it has `n` points (`pow_fibre_ncard_of_ne_zero`), one orbit of `bendTurn n` (`pow_fibre_eq_orbit_bendTurn`); `powOnePoint_one_fibre_ncard` is the control `n = 1`
#check @ZeroParadox.powOnePoint_scale_symm_iff -- Statement: `powOnePoint n ∘ lmScale c = powOnePoint n` iff `c ^ n = 1`; for `2 ≤ n`, the one-point fibres are the fixed points of every `lmScale c` with `c ≠ 0` and `c ≠ 1` (`powOnePoint_branch_iff_isFixedPt`), turn or not: the `example` after it is the control `c = 2`
#check @ZeroParadox.powOnePoint_zero_infty_iff -- Statement: for `0 < n`, `powOnePoint n x` is 0 of ℂ or ∞ of `OnePoint ℂ` iff `x` is 0 of ℂ or ∞ of `OnePoint ℂ`

/-! ### § XXXVII. Levels of the die isomorphism: strict, homeomorphic, bi-Lipschitz -/
-- Reading: CARRIER — `StrictIso` lives in `ZeroParadox/Die.lean`, the two upper levels and the three
-- controls in `ZeroParadox/DieSameness.lean`; each level extends the one before; the controls below
-- separate both steps.
#check @ZeroParadox.Motion.StrictIso           -- Statement: the bare level: strict maps both ways, mutually inverse, nothing asked of the carriers
#check @ZeroParadox.Motion.HomeoIso            -- Statement: a `StrictIso` whose two maps are continuous
#check @ZeroParadox.Motion.LipIso              -- Statement: a `HomeoIso` whose two maps are Lipschitz; continuity is a field default
#check @ZeroParadox.Motion.stillMotion_nat_rat_strict_not_homeo -- Statement: CONTROL — `ℕ` and `ℚ` with identity UP and no step: a `StrictIso`, no `HomeoIso`
#check @ZeroParadox.Motion.stillMotion_line_interval_homeo_not_lip -- Statement: CONTROL — `ℝ` and `(-1, 1)` with identity UP and no step: a `HomeoIso`, no `LipIso`
#check @ZeroParadox.Motion.scale24_not_lip     -- Statement: CONTROL — steps `x ↦ 2x` and `x ↦ 4x` on `ℝ`: a `HomeoIso` (by `x ↦ x * |x|`), no `LipIso`
#check @ZeroParadox.exists_borel_strictIso_scale -- Statement: the limit motions of `lmScale a` on `OnePoint K` and `lmScale b'` on `OnePoint L`, for nonzero multipliers of norm different from 1 on proper nontrivially normed fields in universe 0, have a `StrictIso` with both maps Borel measurable (`ZeroParadox/Givens.lean`)
#check @ZeroParadox.scale_injHom_ends          -- Statement: an injective strict map between two such motions keeps 0 and `∞` iff the two norms are on the same side of 1, and exchanges them iff they are on opposite sides; the constant map `const_infty_hom` is not injective and does neither. From 2-adic to real doubling: exchanged (`injHom_dblQ2_dblReal_exchange`)
#check @ZeroParadox.exists_borel_strictIso_dbl -- Statement: for proper nontrivially normed fields `K`, `L` in universe 0 with 2 of norm 2 or 1/2 in each: doubling on `OnePoint K` and on `OnePoint L`, as limit motions, has a `StrictIso` with both maps Borel measurable (`ZeroParadox/Givens.lean`)
#check @ZeroParadox.dblQ2_dblReal_borel_not_homeo -- Statement: doubling on `OnePoint ℚ_[2]` and on `OnePoint ℝ`, as limit motions: a `StrictIso` with both maps Borel measurable, no `HomeoIso` (`ZeroParadox/Givens.lean`); every `StrictIso` sends 0 of `ℚ_[2]` to ∞ of `OnePoint ℝ` (`strictIso_zero_to_infty`)
#check @ZeroParadox.lmHomeoIsoOfConj           -- Statement: `lmIsoOfConj` at the `HomeoIso` level; its `toStrictIso` is `lmIsoOfConj` by `rfl` (`lmHomeoIsoOfConj_toStrictIso`)
#check @ZeroParadox.padicEndHomeo              -- Statement: a homeomorphism `ℤ_[2] ≃ₜ End`, `x ↦ tapeIso.symm (padicTape x)`; it sends `2 * x` to `boundaryDouble` of the image (`padicEndHomeo_semiconj`, `ZeroParadox/Valuation/DepthIsWait.lean`). Reading: the homeomorphic level for doubling on ℤ_[2] and `boundaryDouble` on `End`, typed as a `Homeomorph` with `Function.Semiconj`, not as a `Motion.HomeoIso`
#check @ZeroParadox.bendFiveIso                -- Statement: stated at the `StrictIso` level (§ XXXVI)

/-! ### § XXXVIII. The 2-adic bend: multiplier maps on `OnePoint ℚ_[2]` up to topological conjugacy -/
-- Reading: CARRIER — each result beside its control in `ZeroParadox/Multihomed/TwoAdicBend.lean`;
-- ℂ and `ℚ_[2]` are two carriers, and no equation across them is stated.
#check @ZeroParadox.dTwist_scaleConj           -- Statement: for `‖u‖ = 1` the twist `u ^ v(z) * z` conjugates `×c` to `×(u ^ v(c) * c)` on `OnePoint ℚ_[2]`; `×2` to `×6` is `dTwist_two_six`
#check @ZeroParadox.dTwist_isometry            -- Statement: for `‖u‖ = 1` the twist is an isometry of `ℚ_[2]` for its 2-adic norm
#check @ZeroParadox.dTwist_not_two_four        -- Statement: CONTROL — no twist sends `×2` to `×4`; a fact about the construction, since `scaleConj_two_four` conjugates them
#check @ZeroParadox.scaleConj_of_norm_ne_one   -- Statement: any two multipliers with `‖c‖ ≠ 1`, `‖d‖ ≠ 1` are conjugate on `OnePoint ℚ_[2]`; `homeoIso_of_norm_ne_one` is the `HomeoIso` form
#check @ZeroParadox.scaleConj_two_not_norm_one -- Statement: CONTROL — a multiplier with `‖d‖ = 1` is not conjugate to `×2` on `OnePoint ℚ_[2]`
#check @ZeroParadox.flip_klein_units           -- Statement: the unit-inverse flip and inversion are commuting involutions of `ℚ_[2]ˣ`, four distinct elements; on `OnePoint ℚ_[2]`, `flip_klein_onePoint`
#check @ZeroParadox.flipA_fixes_shell          -- Statement: the amplitude flip fixes the unit shell pointwise; `rInv` fixes only `±1` there (`rInv_shell`)
#check @ZeroParadox.complex_four_homeoIso      -- Statement: on `OnePoint ℂ`, any two of `c`, `conj c`, `c⁻¹`, `(conj c)⁻¹` give `HomeoIso`-related limit motions
#check @ZeroParadox.conj_swaps_poles           -- Statement: every homeomorphism conjugating an expanding multiplier to a contracting one on `OnePoint K`, `K` any normed field, exchanges `0` of `K` and `∞`
#check @ZeroParadox.ContractingMultiplierConj.properSpace_of_homeo_zero_infty -- Statement: over any normed field `K`, if some homeomorphism of `OnePoint K` sends a point of `K` to `∞`, the closed balls of `K` are compact (the standard fact behind it: `ZeroParadox/Multihomed/ContractingMultiplierConj.md`, Sources); so where they are not, every homeomorphism of `OnePoint K` fixes `∞` (an `example` there) and no expanding multiplier is conjugate to a contracting one (`not_scaleConj_of_not_properSpace`)
#check @ZeroParadox.padic_two_poles            -- Statement: `×2` on `OnePoint ℚ_[2]`: `0` attracting, `∞` repelling; on `OnePoint ℂ` the roles are exchanged (`complex_two_poles`)
#check @ZeroParadox.scale_isLanding_iff        -- Statement: for `d ≠ 1` on `OnePoint K`, the landings of the limit motion of `lmScale d` are exactly `0` of `K` and `∞` of `OnePoint K`; for periodic `d` the limit retraction has a value only there (`scale_mem_limitRetraction_of_periodic`); `scale_control_one` is the control `d = 1`
#check @ZeroParadox.q2_eq_one_or_neg_one_of_pow_eq_one -- Statement: in `ℚ_[2]`, `u ^ n = 1` with `0 < n` gives `u = 1` or `u = -1`; on `OnePoint ℚ_[2]`, `q2_periodic_scale`; the control on ℂ is `complex_control_I_root`
#check @ZeroParadox.torsionOrders_q2           -- Statement: the orders of the elements of finite order of `ℚ_[2]` are `{1, 2}`, as for ℝ (`torsionOrders_real`), so each has two classes of periodic scaling (`q2_periodic_two_classes`, `real_periodic_two_classes`, `ZeroParadox/Multihomed/TurnOrder.lean`)
#check @ZeroParadox.q5_third_class             -- Statement: CONTROL — on `OnePoint ℚ_[5]` a scaling of order 4 is strictly isomorphic to neither `×1` nor `×(-1)`; order 4 from a square root of `-1` in `ℚ_[5]` (`q5_exists_sq_eq_neg_one`, Hensel; `four_mem_torsionOrders_q5`, `torsionOrders_q5_ne_q2`)
#check @ZeroParadox.q2_two_not_sq              -- Statement: no `x` of `ℚ_[2]` has `x ^ 2 = 2` (`ZeroParadox/Multihomed/PowerMap.lean`); none has `x ^ 2 = -1` (`tb_sq_ne_neg_one`)
#check @ZeroParadox.dTwist_step_no_arc        -- Statement: `dTwist 3` sends `2` to `6` in `ℚ_[2]`, chord `dist 2 6 = 1/4`, and no continuous `γ : ℝ → ℚ_[2]` joins them; on ℂ, `bendTwist_chord_lt_arc`: for `z ≠ 0` and a nonzero twist angle `α log ‖z‖`, the chord from `z` to its twist is shorter than `‖z‖ · |α log ‖z‖|` (arc length proved on the unit circle only, `arc_unitCirc`)
#check @ZeroParadox.q5_not_scaleConj_two_four -- Statement: `×2` and `×4` are not conjugate on `OnePoint ℚ_[5]`, though both have norm 1 and infinite order there (`q5_two_four_indifferent`); the germ form at `0` of `ℚ_[5]` is `q5_no_germ_two_four`; on `OnePoint ℚ_[2]` they are conjugate (`scaleConj_two_four`)
#check @ZeroParadox.residue_order_invariant   -- Statement: integers nonzero in `ℚ_[p]` whose multiplier maps are conjugate on `OnePoint ℚ_[p]` have equal order mod `p`, from `scaleConj_return_times`; the converse fails (1 and 6 at `p = 5`)
#check @ZeroParadox.UnitMultiplierConj.conj_iff -- Statement: on `ℚ_[p]`, for units `a`, `b` of `ℤ_[p]` that are not roots of unity, `x ↦ a x` and `x ↦ b x` are topologically conjugate iff `a` and `b` have equal order mod `p`; a formal proof of Fan and Fares 2011, Theorem 5.3, by another route (credits: `ZeroParadox/Multihomed/UnitMultiplierConj.md`); affine maps in `affine_conj_iff`, any two such units at `p = 2` in `conj_two`
#check @ZeroParadox.UnitMultiplierConj.scaleConj_iff -- Statement: the same condition decides conjugacy on `OnePoint ℚ_[p]`; for integers, `scaleConj_int_iff`
#check @ZeroParadox.UnitMultiplierConj.orderOf_eq_of_scaleConj -- Statement: the "only if" half on `OnePoint ℚ_[p]`, for any two nonzero elements of `ℤ_[p]`, roots of unity and multiples of `p` (order 0) included
#check @ZeroParadox.germ_return_times_iff    -- Statement: germs at `0` of `K` (nontrivially normed, closed balls compact): if `h` is continuous and injective near `0` with `h (a z) = b h z` there, the same times return `a` and `b` to `1`; `germ_return_times` is the one-way form, over any normed field, for `h` with nonzero values arbitrarily near `0`
#check @ZeroParadox.orderOf_toZMod_eq_of_germ -- Statement: such a germ at `0` of `ℚ_[p]`, for `a`, `b` in `ℤ_[p]`, forces equal order mod `p`; no inverse germ is assumed
#check @ZeroParadox.orderOf_toZMod_dvd_of_return -- Statement: one way: if all times returning `x` of `ℤ_[p]` to `1` return `y`, the order of `y` mod `p` divides that of `x`; 2 and 4 at `p = 5` are not conjugate and satisfy it (an `example`)
#check @ZeroParadox.UnitMultiplierConj.germ_conj_iff -- Statement: for units of `ℤ_[p]` that are not roots of unity, `×a` and `×b` are conjugate by a local homeomorphism at `0` of `ℚ_[p]` iff `a` and `b` have equal order mod `p`, the condition of `conj_iff`
#check @ZeroParadox.UnitMultiplierConj.translation_no_intertwiner -- Statement: over any field, for `a ≠ 1` and `b ≠ 0`, no function `e` has `e (a x + c) = e x + b` for every `x`
#check @ZeroParadox.UnitMultiplierConj.exists_separating_times -- Statement: unequal orders mod `p`: along some times the powers of one unit tend to 1 and those of the other do not
#check @ZeroParadox.UnitMultiplierConj.isOfFinOrder_of_homeo -- Statement: CONTROL: a unit multiplier conjugate on `ℚ_[p]` to a root of unity is a root of unity; `-1` and 3 at `p = 2` have equal order mod 2 and are not conjugate (an `example`)
#check @ZeroParadox.ContractingMultiplierConj.contraction_conj_iff -- Statement: on `ℚ_[p]`, for nonzero `c`, `d` with `‖c‖ < 1`, `x ↦ c x` and `x ↦ d x` are topologically conjugate iff `‖d‖ < 1`; the "if" half is Jenkins and Spallone, Proposition 7.1, for one prime and without the exponent, and the "only if" half is contained in their class statement for germs at `0` (credits: `ZeroParadox/Multihomed/ContractingMultiplierConj.md`)
#check @ZeroParadox.ContractingMultiplierConj.germ_contraction_conj_iff -- Statement: the germ form at `0` of `ℚ_[p]`: for nonzero `c`, `d` with `‖c‖ < 1`, a local homeomorphism at `0` carries `×c` to `×d` near `0` iff `‖d‖ < 1`; for `1 < ‖c‖` and any `d`, iff `1 < ‖d‖` (`germ_expansion_conj_iff`)
#check @ZeroParadox.ContractingMultiplierConj.expansion_conj_iff -- Statement: by homeomorphisms of all of `ℚ_[p]`: for `1 < ‖c‖` and any `d`, `x ↦ c x` and `x ↦ d x` are conjugate iff `1 < ‖d‖`; on `ℚ_[p]` no contraction is conjugate to an expansion (an `example`)
#check @ZeroParadox.ContractingMultiplierConj.scaleConj_iff_of_norm_ne_one -- Statement: on `OnePoint ℚ_[p]`, for `‖c‖ ≠ 1`, `×c` and `×d` are conjugate iff `‖d‖ ≠ 1`: one class (`onePointInvHomeo` carries `×c` to `×c⁻¹`, `lm_onePointInv_conj_scale`); the `HomeoIso` form is `homeoIso_padic_of_norm_ne_one`; `scaleConj_of_norm_ne_one` is the "if" half at `p = 2` (an `example`)
#check @ZeroParadox.ContractingMultiplierConj.scale_north_south_iff -- Statement: on `OnePoint K`, `K` any normed field: `‖c‖ < 1` iff, for each neighbourhood of `∞` and each of `0` of `K`, every late power of `×c` carries the complement of the first into the second, and that of `×c⁻¹` the reverse, at the same exponent, how late depending on the two; `1 < ‖c‖` iff the same with `0` of `K` and `∞` exchanged (`scale_south_north_iff`). Known for `K` with compact closed balls (Lonjou, Przytycki, Urech, arXiv:2307.01334v2, p. 11)
#check @ZeroParadox.ContractingMultiplierConj.exists_untwist -- Statement: for a homeomorphism `T` of `X`, `(n, x) ↦ (n + 1, x)` and `(n, x) ↦ (n + 1, T x)` are conjugate on `ℤ × X`, by `(n, x) ↦ (n, (T ^ n) x)`; CONTROL: with `n` held fixed, only for `T` the identity (an `example`). At `p = 5`, `×2` and `×4` are not conjugate, `×(5 * 2)` and `×(5 * 4)` are (an `example`)
-- Statement: CARRIER — two primes `p`, `q`; conjugate means by a homeomorphism from `ℚ_[p]` to `ℚ_[q]` carrying `×c` to `×d`. Credits: `ZeroParadox/Multihomed/TwoPrimes.md`.
#check @ZeroParadox.TwoPrimes.contraction_conj_iff_two -- Statement: for nonzero `c` in `ℚ_[p]`, `d` in `ℚ_[q]` with `‖c‖ < 1`: conjugate iff `‖d‖ < 1`, the two primes equal or not; for `1 < ‖c‖` and any `d`, iff `1 < ‖d‖` (`expansion_conj_iff_two`)
#check @ZeroParadox.TwoPrimes.norm_one_conj_iff_two -- Statement: for `p ≠ q` and `‖c‖ = 1`: conjugate iff `c` has finite order and `d` has the same order; CONTROL: at `p = q = 5`, `×2` is conjugate to itself and `2` has infinite order (an `example`)
#check @ZeroParadox.TwoPrimes.padic_homeo -- Statement: `ℚ_[p]` and `ℚ_[q]` are homeomorphic for any two primes; `ℤ_[p]` is homeomorphic to `ℕ → Bool` (`padicInt_homeo_cantor`)
#check @ZeroParadox.TwoPrimes.exponent_iff_two -- Statement: for `0 < ‖c‖ < 1` and `d ≠ 0`, every conjugating `e` has `‖e x‖ ≤ C ‖x‖ ^ b` near `0` for some `C` iff `b ≤ log ‖d‖ / log ‖c‖`; for one prime that is `ord d / ord c` (`exponent_iff_one_prime`)

/-! ### § XXXIX. The givens as predicates on a motion, per chart -/
-- Reading: CARRIER — each given is a `Prop`, never a class field (all but `GConnected` and `GJoined`
-- take a die `Motion`; those two take two points of a topological space), proved or refuted per
-- chart beside its control in `ZeroParadox/Givens.lean`; no equation across carriers is stated.
#check @ZeroParadox.GDiscrete                  -- Statement: some step moves, and every moving step is a cover one way or the other in a view `P`; `q2_GDiscrete` holds, `real_not_GDiscrete` fails
#check @ZeroParadox.GMinMax                    -- Statement: `p` steps only to itself and is the limit sink off `q`; `q2_GMinMax` at 0 of `ℚ_[2]` under doubling, `const_GMinMax` the control
#check @ZeroParadox.GReturnToStart             -- Statement: a sequence's tail is a run whose stage closure contains its start; `q2_arc_returnToStart` holds, `real_dbl_no_return_zero` fails for every sequence starting at 0 of ℝ
#check @ZeroParadox.given_then_fixed_destination -- Statement: a limit sink off `q`, UP unchanged along steps, a run from off `q` with no landing: the run closes at UP of its start, holds the sink there, and the start does not arrive at the sink (`¬ Arrives`). One way
#check @ZeroParadox.q2_zero_not_firstStep      -- Statement: in `lmSphN`, 0 of `ℚ_[2]` has no first step, although `q2_GDiscrete` holds
#check @ZeroParadox.two_charts_snap            -- Statement: `q2_GDiscrete` and `real_not_GDiscrete`; the `trials p hp` mass of `stepOff` is the switch on `Bool` (join `||`) and 0 on `NNReal` (join `max`); 0 of ℝ has no first step
#check @ZeroParadox.stepOff_mass               -- Statement: for every carrier `L`, no assumption beyond the `ZPSemilattice` structure, the mass of `stepOff L` is 1 if `BotHasFirstStep L` and `p ≠ 0`, and 0 otherwise (`ZeroParadox/Information/Dial.lean` § IV)
#check @ZeroParadox.zero_mass_two_causes       -- Statement: the mass of `stepOff` is 0 at `p = 0` on `Bool` (join `||`), where almost every tape never fires, and at `0 < p ≤ 1` on `NNReal` (join `max`), where almost every tape fires (`ZeroParadox/Information/Dial.lean` § IV)
#check @ZeroParadox.boolNInfL_bot_cover_and_limit -- Statement: ⊥ of `Bool × ℕ∞ᵒᵈ` has a first step (`(true, ⊥)`, its only cover, `boolNInfL_bot_cover_unique`) and is the limit (product of the discrete topology on `Bool` and the order topology on `ℕ∞ᵒᵈ`) of a strictly decreasing run of covers avoiding it (`ZeroParadox/Information/Dial.lean` § IV)
#check @ZeroParadox.boolN2_bot_cover_and_limit -- Statement: the same on `Bool × N2`, `N2` the norm image of ℤ_[2] in `ℝ≥0` (`e2 : ℕ∞ᵒᵈ ≃o N2`, `normN2_eq_e2_q2Val`): ⊥ of `Bool × N2`, `(false, 0)`, has a first step and is the limit (product of the discrete topology on `Bool` and the subspace topology of `N2` in `ℝ≥0`) of the run `n2Run`, second slot the norm of `2 ^ n` (`n2Run_eq_norm`)
#check @ZeroParadox.lintegral_wait            -- Statement: the mean of `wait` under `trials p hp` is `p⁻¹ - 1` in `ℝ≥0∞`; every `y : ℝ≥0∞` is that mean at exactly one `p ≤ 1` (`wait_mean_existsUnique`, `ZeroParadox/Information/Dial.lean` § VII)
#check @ZeroParadox.z2_GCoincidence            -- Statement: `GCoincidence` of doubling into `+1` on `ℕ∞` holds at ℤ_[2]'s 0 in the norm-lifted preorder `Preorder.lift (‖·‖)`, witness `q2Val`
#check @ZeroParadox.field_no_GCoincidence_any  -- Statement: CONTROL — the same `GCoincidence` fails at 0 of every field, any characteristic, at every source preorder
#check @ZeroParadox.doubling_counter_iff       -- Statement: on a commutative ring, a map `f` into `ℕ∞` with `f (2 * x) = f x + 1`, finite off R's 0, exists iff `2x = 0` forces `x = 0` and no nonzero point is divisible by every `2 ^ k`
#check @ZeroParadox.doubling_counter_iff_isHausdorff -- Statement: the same iff, its second condition as `IsHausdorff (Ideal.span {2}) R`
#check @ZeroParadox.doubling_counter_two_ne_zero_not_isUnit -- Statement: one way: a counter on a nontrivial commutative ring forces `2 ≠ 0` and 2 not a unit; the converse fails at `ZMod 4` and `ℤ × ℚ`
#check @ZeroParadox.q2_not_leavesByRun_zero    -- Statement: LIMIT — 0 of `ℚ_[2]` never leaves under doubling; `machine_leavesByRun` leaves `c₀`, ⊥ of `MachinePhase`

/-! ### § XL. Operators on `Ordinal`: normal functions, their derivatives, and where the Veblen ladder's closure from below stops -/
-- Reading: CARRIER — one carrier, `Ordinal`; UP for a normal map `f` is `nfp f`, its landings the values of
-- `deriv f` (the `example` after `exists_unique_nfp_eq_deriv`); each result beside its control in
-- `ZeroParadox/Ordinal/NormalBand.lean`. "Complete" has two
-- readings there, closure and generation, and the second fails at ω for finitely many derivative steps, at Γ₀ for closure from below,
-- and below ω₁ for terms built from unary and binary rules over countable index types (`OpTerm`).
#check @ZeroParadox.nfp_eq_deriv_add_one_of_band -- Statement: for normal `f`, `deriv f o < a ≤ deriv f (o + 1)` gives `nfp f a = deriv f (o + 1)`; the successor map and a map discontinuous at ω are the controls
#check @ZeroParadox.exists_unique_nfp_eq_deriv -- Statement: for normal `f`, every seed lands at `deriv f o` for exactly one `o`
-- Statement: for normal `f`, `nfp f` is idempotent, and in the motion it gives (`Motion.ofTotal`, any step
-- relation) the landings are exactly the values of `deriv f`.
example {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    (st : Ordinal.{u} → Ordinal.{u} → Prop) :
    ∃ hr : ∀ x, Ordinal.nfp f (Ordinal.nfp f x) = Ordinal.nfp f x,
      ∀ y, (ZeroParadox.Motion.ofTotal (Ordinal.nfp f) hr st).IsLanding y ↔
        y ∈ Set.range (Ordinal.deriv f) :=
  ⟨fun x => Ordinal.nfp_eq_self (Ordinal.nfp_fp hf x), fun y => by
    rw [ZeroParadox.Motion.isLanding_ofTotal_iff]
    constructor
    · intro h
      obtain ⟨o, ho, -⟩ := ZeroParadox.exists_unique_nfp_eq_deriv hf y
      exact ⟨o, ho.symm.trans h⟩
    · rintro ⟨o, rfl⟩
      exact Ordinal.nfp_eq_self (Ordinal.deriv_fp hf o)⟩
#check @ZeroParadox.nfp_veblen_band            -- Statement: the same band for every level `veblen β`, between consecutive values of `veblen (β + 1)`
#check @ZeroParadox.nfp_op_band                -- Statement: for `op` monotone in each argument, a floor base `p` whose climb from the seed `a` reaches `q` (`q ≤ nfp (op p) a`), `q` absorbing every base below it, and the seed at or below `q` (`a ≤ q`): every base in `[p, q)` lands at `q` from `a`; `band_add` (addition) is an instance; `band_mul` (multiplication) and `band_opow` (exponentiation, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`) are proved from `nfp_eq_of_sandwich` directly
#check @ZeroParadox.deriv_iterate_one_add      -- Statement: `n` derivative steps from `1 + ·` give `ω ^ n + ·`; `ω ^ ·` is no translation (`opow_ne_add`)
#check @ZeroParadox.veblen_omega0_ne_deriv_iterate -- Statement: `veblen ω` is no finite derivative iterate of `ω ^ ·`, while `veblen n` is the `n`-th (`veblen_natCast_eq_deriv_iterate`)
#check @ZeroParadox.diagonal_ne_veblen         -- Statement: the normal diagonal `x ↦ veblen x 0` is no level `veblen o`
#check @ZeroParadox.isPrincipal_veblen_gamma   -- Statement: every `Γ_ o` is principal under `veblen`; Γ₀ is the least positive one (`gamma_zero_le_of_isPrincipal_veblen`); CONTROL ε₀ is not
#check @ZeroParadox.exists_level_not_generated -- Statement: for countable atom and rule index types, some `o < ω₁` has `veblen o` the value of no `OpTerm`; with `deriv` adjoined as a rule the miss stays (`finite_levels_and_miss`)
#check @ZeroParadox.normal_closed_not_countably_generated -- Statement: the normal maps are closed under `deriv` and composition, and some normal map is the value of no `OpTerm` (unary and binary rules, countable index types); term values are closed under every unary rule (`generated_closed_un`)

/-! ### § XLI. The history tree: words in the prefix order, one-letter extension as the step -/
-- Reading: CARRIER, `List β` with the empty word as ⊥ of the prefix order; each result beside its
-- control in `ZeroParadox/Order/HistoryTree.lean`, prior art and fences in its ride-along `.md`. The
-- one-letter extension is a cover there (`prefixHist_append_covBy`, `ZeroParadox/Computability/OffsetReader.lean`).
#check @ZeroParadox.HistoryTree.hist_quine_role_unoccupied -- Statement: no word of `hist β` steps to itself only; `hist_reverse_wf` with `wf_no_selfloop` is a second route
#check @ZeroParadox.HistoryTree.hist_length_bisim -- Statement: given a letter, `List.length` carries steps to steps of `Motion.ofFun Nat.succ` and has the back clause; no point there steps to itself only (`succ_no_quine`)
#check @ZeroParadox.HistoryTree.hist_collapse_bisim -- Statement: given a letter, the constant map carries steps to steps of `pointLoop` and has the back clause; CONTROL `Empty` has it onto `pointHalt` and not `pointLoop` (`hist_empty_collapse`)
#check @ZeroParadox.HistoryTree.collapse_creates_role -- Statement: no word of `hist β` steps to itself only, and the point of `pointLoop` does
#check @ZeroParadox.HistoryTree.hist_functional_iff -- Statement: the step of `hist β` is single-valued iff `Subsingleton β`
#check @ZeroParadox.HistoryTree.isPrefix_commonPrefix_iff -- Statement: the longest common prefix is the greatest lower bound in the prefix order; CONTROL `bowtie_no_meet`, an order on `Fin 5` with no meet of `3` and `4`
#check @ZeroParadox.HistoryTree.no_upper_bound -- Statement: two words neither a prefix of the other have no common upper bound
#check @ZeroParadox.HistoryTree.transGen_hist_irrefl -- Statement: the transitive closure of the step has no self-loop; `List.flatten` carries block appends onto it, forth and back (`flatten_transGen`, `flatten_transGen_back`)
#check @ZeroParadox.HistoryTree.restore_edge_new -- Statement: appending a truncation event gives a word equal to no prefix of the old one; `dp2_tree`, two distinct words with one `replay`
#check @ZeroParadox.HistoryTree.tip_agree -- Statement: UP `tip σ N` (idempotent, `tip_idem`) and the step both raise in the prefix order; landings: length at least `N` (`tip_isLanding_iff`)
#check @ZeroParadox.HistoryTree.ff_isLanding_iff -- Statement: UP defined exactly on the prefixes of `d`, sending each to `d`, has `d` as its only landing and raises (`ff_upRaises`); given a letter, not total, for every `d` (`ff_not_total`)
#check @ZeroParadox.HistoryTree.sq_not_upRaises -- Statement: over every monoid and for every `k`, `sq k` is idempotent (`sq_idem`) and does not raise in the prefix order; CONTROL the constant map to `[]` is idempotent and lowers (`root_upLowers`)
#check @ZeroParadox.HistoryTree.rebase_stepBack -- Statement: `s ↦ q ++ s` is a one-to-one strict map of `hist β` to itself with the back clause (`rebaseHom`, `rebase_injective`)
#check @ZeroParadox.HistoryTree.squash_stepBack -- Statement: `List.flatten` is a strict map from `blocks β` to `histPlus β` with the back clause, not one-to-one (`squash_not_injective` over `Bool`, the `example` after it over every `β`)
#check @ZeroParadox.HistoryTree.hist_no_fanIn -- Statement: no word has two distinct predecessors; no fan-in iff predecessors unique (`noFanIn_iff_parent_unique`); CONTROL `bowtie_fanIn`
#check @ZeroParadox.HistoryTree.padPlay_cutWord -- Statement: `padPlay σ ∘ cutWord` is UP of `playMotion σ` and `cutWord ∘ padPlay σ` is the identity (`cutWord_padPlay`); at each depth UP is that of `cylResolveMotion` (`playMotion_up`)
#check @ZeroParadox.HistoryTree.cutWord_stepBack -- Statement: `cutWord` is a strict map to `hist β` with the back clause, one-to-one iff `Subsingleton β` (`cutWord_injective_iff`); `padPlayHom σ` has the back clause iff `Subsingleton β`, for every `σ` (`padPlay_stepBack_iff`)
#check @ZeroParadox.HistoryTree.hist_branches_iff_ontStates_embed -- Statement: the step of `hist β` is not single-valued iff `OntologicalStates` embeds in `β`, and likewise for every two-element type (`hist_branches_iff_embed_of_card_two`); MP-1's least prime is the least branching size (`branch_threshold_is_mp1_base`, `ZeroParadox/Order/HistoryAlphabet.lean`)
#check @ZeroParadox.HistoryTree.cutWord_deepen -- Statement: `cutWord` after `deepen (σ ∘ List.reverse) N` is `tip σ N` after `cutWord`; `cutWordTipHom` and `padPlayTipHom` are strict maps with words to routes to words the identity (`cutWordTip_comp_padPlayTip`); CONTROL the same `σ` on both sides fails (`ZeroParadox/Order/HistoryTip.lean` § V)
#check @ZeroParadox.HistoryTree.reverseTipIso -- Statement: `List.reverse` is a strict isomorphism from `tipMotion σ N` to the stack tree with `σ ∘ List.reverse`, and a relation isomorphism from the prefix order to the suffix order (`reversePrefixSuffix`); any two policies give strictly isomorphic `tipMotion`s (`tipMotionIso`, `ZeroParadox/Order/HistoryReverse.lean`)
#check @ZeroParadox.HistoryCode.cons_is_pushHist_step -- Statement: under `List.ofFn`, prepending a letter to a binary word is a step of `pushHist Bool`; prepending the same bit to both words keeps Hamming distance (`hammingDist_cons_same`), and the first-letter split gives `A(n+1,d,w+1) ≤ A(n,d,w+1) + A(n,d,w)` (`maxConstWeightCode_succ_le`); `A(24,10,8) ≥ 39` by `decide` (`le_maxConstWeightCode_24_10_8`, `ZeroParadox/Order/HistoryCode.lean`)

/-! ### § XLII. Translation on `OnePoint ℚ_[2]`, the parabolic element ("the gap"); scalings compared across fields; how fast orbits approach an end -/
-- Reading: CARRIER — the results are in `ZeroParadox/Valuation/RiemannSphere.lean` § XI, where the orbit
-- results and the determinant-one result sit beside an ℝ control, as does the ℝ control for
-- `add_image_ballLine_iff` (`ZeroParadox/Valuation/BallLine.lean` § VI); ℝ and `ℚ_[2]` are two carriers,
-- and no equation across them is stated. The tree-of-balls side (`BallTree.shift_fixes_axis_iff`,
-- `BallTree.aff_fixes_vertex_iff`) is indexed in `ZeroParadox/BottomCannotBe.lean` beside
-- `BallTree.parent_unique`. The `ThreeMotions` lines are in `ZeroParadox/Multihomed/ThreeMotions.lean`,
-- the `ScaleTrades` lines in `ZeroParadox/Multihomed/ScaleTrades.lean`, the `SlowOrbit` lines in
-- `ZeroParadox/Multihomed/SlowOrbit.lean`.
#check @ZeroParadox.rShift_add                 -- Statement: translations compose by adding; `rShift d` is the action of Mathlib's `upperRightHom d` (the `upperRightHom` identification `example`)
#check @ZeroParadox.rShift_fixed_iff           -- Statement: for `d ≠ 0`, `∞` is the only fixed point of `rShift d`; for `d ≠ 0`, Mathlib's `IsParabolic` holds for `upperRightHom d` (the `IsParabolic` `example`)
#check @ZeroParadox.rLens_fixed_iff            -- Statement: for `P ≠ 0`, `0` of `ℚ_[2]` is the only fixed point of `rLens P`, `rShift (-P)` conjugated by `rInv`; lens powers add (`rLens_add`)
#check @ZeroParadox.rLens_image_sBall_iff      -- Statement: for `r ≥ 0`, `rLens P` maps the closed ball of radius `r` about `0` of `ℚ_[2]` onto itself iff `‖P‖ * r < 1`, and its `rInv`-image iff `‖P‖ ≤ r` (`rLens_image_capInfty_iff`); `rShift d` the reverse, `‖d‖ ≤ r` and `‖d‖ * r < 1` (`rShift_image_sBall_iff`, `rShift_image_capInfty_iff`)
#check @ZeroParadox.q2_shift_orbit_not_to_infty -- Statement: on `OnePoint ℚ_[2]` the orbit of `0` under `rShift 1` does not tend to `∞`; on `OnePoint ℝ` the orbit of `0` under `x ↦ x + 1`, and under `x ↦ x - 1`, does (the `ℝ` control `example`)
#check @ZeroParadox.q2_shift_orbit_bounded_not_to_infty -- Statement: for every `d` and `x` of `ℚ_[2]`, the orbit of `x` under `rShift d` does not tend to `∞`; it stays in the closed ball of radius `max ‖x‖ ‖d‖` (the `example` beside it)
#check @ZeroParadox.q2_shift_orbit_pow_two_tendsto_zero -- Statement: along the steps `2 ^ k`, the orbit of `0` of `ℚ_[2]` under `rShift 1` tends to `0` of `ℚ_[2]`
#check @ZeroParadox.q2_shift_orbit_pow_two_tendsto_start -- Statement: for every `d` and `x` of `ℚ_[2]`, along the steps `2 ^ k` the orbit of `x` under `rShift d` tends to `x`
#check @ZeroParadox.ThreeMotions.padic_addOne_both_ways -- Statement: both time directions of `x ↦ x + 1` on `OnePoint ℚ_[p]`, every prime `p`: from a point of `ℚ_[p]` neither tends to `∞`, and each tends to its start along the steps `p ^ k`; on `OnePoint ℝ` both tend to `∞` from every start (`real_addOne_both_ways`); wherever `1 ≠ 0`, `∞` is the only fixed point (`addOne_isFixedPt_iff`, `ZeroParadox/Multihomed/ThreeMotions.lean`); over `ℚ_[p]` it neither attracts nor repels, in either direction (`padic_addOne_not_attracts`, `padic_addOne_not_repels`, `ZeroParadox/Multihomed/ScaleTrades.lean`)
#check @ZeroParadox.ThreeMotions.scale_three_cases -- Statement: beside it, `×c` with `c ≠ 0`, `c ≠ 1` on `OnePoint K`, `K` nontrivially normed with compact closed balls: exactly `0` of `K` and `∞` are fixed; off norm 1 one attracts and the other repels, at norm 1 neither attracts and neither repels; the distance to `0` of `K` is kept iff `‖c‖ = 1` (`scale_norm_kept_iff`, any normed field); without compact balls, that `0` of `K` attracts for `‖c‖ < 1`, and both halves for `1 < ‖c‖`, are `scale_ends_normed`
#check @ZeroParadox.ScaleTrades.scale_table -- Statement: two scalings off norm 1, over any two nontrivially normed fields with compact closed balls: from each end to the same end, attracting and repelling are kept iff the norms are on the same side of 1 and exchanged iff on opposite sides; from `0` to `∞` the other way round. CONTROL neither happens for doubling from `ℝ` to `ℚ_[3]` at `0` (`double_real_q3`)
#check @ZeroParadox.ScaleTrades.scale_inverse -- Statement: INVERSION: from `×a` to `×a⁻¹`, off norm 1, exchanged at each end and kept from `0` to `∞`; from `0` to `∞` of `×a` itself, exchanged
#check @ZeroParadox.ScaleTrades.exchanged_no_conj -- Statement: where attracting and repelling are exchanged from `p` to `q`, the second map injective and `q` not isolated, no homeomorphism carrying the first map to the second sends `p` to `q`; a homeomorphism that does carry it keeps both (`conj_kept`)
#check @ZeroParadox.ScaleTrades.forced_exchange -- Statement: for a nonzero fraction `r` with `|r| ≠ 1`, some prime `p` has attracting and repelling exchanged between `×r` over `ℝ` and over `ℚ_[p]`, at both ends; CONTROL not every prime: `2/3` (an `example`)
#check @ZeroParadox.ScaleTrades.settingStep_ends_iff -- Statement: the Beverton-Holt map, which is `×c` seen through `d ↦ 1 / (1 + d)` (`settingStep_formula`): for `c ≠ 1` it fixes exactly 1 and 0 of `K`; for every `c ≠ 0`, 1 attracts iff `‖c‖ < 1` and repels iff `1 < ‖c‖`, 0 the reverse; for `c = 2`, 1 repels over `ℝ` and attracts over `ℚ_[2]` (`settingStep_two_charts`)
#check @ZeroParadox.ScaleTrades.log_ends -- Statement: INVERSION: on `[0, ∞]` the logarithm sends `0`, `1`, `∞` to `-∞`, `0`, `+∞` and `x⁻¹` to `-log x`; 1 is the only `x` with `x⁻¹ = x`
#check @ZeroParadox.ThreeMotions.addOne_slower -- Statement: over any normed field in which `‖n‖ → ∞` (`ℝ`: `real_addOne_slower`), from every start in that field, in the coordinate `1/z`, both orbits of adding one approach `∞` more slowly than `c ^ n * x` approaches `0`, for every `‖c‖ < 1` and every `x` of the field of `c`; from `isLittleO_pow_of_ratio_tendsto`: ratios of norms tending to `L` rule out `O(c ^ n)` for `‖c‖ < L`
#check @ZeroParadox.SlowOrbit.geometric_of_hasDerivAt -- Statement: over a nontrivially normed field with ultrametric distance, if a map has a derivative at `0`, every orbit that tends to `0` has norm at most `C * r ^ n` for some `r < 1`; over any nontrivially normed field, if the derivative has norm other than 1 (`geometric_of_norm_ne_one`); CONTROL over `ℝ`, `x ↦ x / (1 + x)`, derivative 1 at `0`, sends 1 to `1 / (n + 1)` after `n` steps (`real_orbit`)
#check @ZeroParadox.SlowOrbit.not_slow_of_norm_rule -- Statement: if the norm of the image depends only on the norm, no orbit in `ℚ_[p]` tends to `0` with norm at least `c / (n + 1)` at every step, for any `c > 0`
#check @ZeroParadox.SlowOrbit.slowHomeo_rate -- Statement: for every prime `p`, a homeomorphism of `ℚ_[p]` that fixes `0` and whose orbit of 1 has norm between `1 / (n + 1)` and `p / (n + 1)`; it is not differentiable at `0` (`slowHomeo_not_differentiableAt`)
#check @ZeroParadox.ThreeMotions.circle_ne_zero_re_eq_zero_iff -- Statement: for real `r ≠ 0`, `r exp(it)` is never `0` of `ℂ`, and its real part is 0 exactly at the odd multiples of `π / 2`
#check @ZeroParadox.ThreeMotions.expGap_rate -- Statement: over `ℝ`, the gap `(1 + 1/n) ^ (n + 1) - (1 + 1/n) ^ n` divided by the orbit of 1 under `x ↦ x + 1`, read in the coordinate `1/z`, tends to `Real.exp 1`; the gap tends to 0 with ratios tending to 1, and is not `O(c ^ n)` for `‖c‖ < 1` (`expGap_slower`)
#check @ZeroParadox.shift_val_not_function     -- Statement: no `F` gives `v(x + d) = F (v x) (v d)`; for nonzero `x`, `d` with `v(x) ≠ v(d)`, `v(x + d)` is the smaller valuation (`shift_val_far`, `shift_val_near`)
#check @ZeroParadox.ffSys_swaps                -- Statement: for `f ≠ 0`, `rShift f ∘ rLens f⁻¹ ∘ rShift f` exchanges `0` of `ℚ_[2]` and `∞`, and is `x ↦ -f² · x⁻¹` on nonzero `x` (`ffSys_coe`)
#check @ZeroParadox.no_det_one_rScale_one      -- Statement: no determinant-one `g` in `GL (Fin 2) ℚ_[2]` acts as `rScale 1`, the obstruction being that `2` is not a square in `ℚ_[2]`; over `ℝ`, the determinant-one `diag(√2, √2⁻¹)` acts as `x ↦ 2 * x` (the `ℝ` control `example`); CONTROL `det_one_rScale_two`

/-! ### § XLIII. The die atlas and its universe: a chart one level up, not small at its own -/
-- Reading: the results are in `ZeroParadox/Order/AtlasDie.lean` § IV; fences in `ZeroParadox/Order/Atlas.md`.
#check @ZeroParadox.dieAtlasChart              -- Statement: the die atlas of charts in `Type u`, with UP `Motion.Hom.id` at each chart, is a chart of `MotionChart.{u + 1}`
#check @ZeroParadox.not_small_dieAtlas         -- Statement: `DieAtlas.{u}` is not `Small.{u}`
#check @ZeroParadox.not_exists_chart_equiv     -- Statement: no chart of `MotionChart.{u}` has a carrier equivalent to `DieAtlas.{u}`
#check @ZeroParadox.climb_strict               -- Statement: `climb` is injective, and no map `DieAtlas.{u} → DieAtlas.{u + 1}` is surjective

/-! ### § XLIV. One flip exchanging two dyadic solenoids in the 3-sphere -/
-- Reading: INVERSION — the results are in `ZeroParadox/Multihomed/TwoSolenoids.lean`; credits and what is
-- not proved in `ZeroParadox/Multihomed/TwoSolenoids.md`.
#check @ZeroParadox.TwoSolenoids.one_flip      -- Statement: on the unit sphere of `ℂ²`, for `1 < c`, the coordinate swap `R` conjugates `F c` to its inverse and carries the pulling set onto the pushing set; the two are disjoint, and every point off the pushing set ends up in every open set around the pulling set
#check @ZeroParadox.TwoSolenoids.pull_is_solenoid -- Statement: for `2 ≤ c` the pulling set is homeomorphic to the inverse limit of circles under squaring, `F c` acting as squaring; the pushing set likewise, with the inverse of `F c` (`push_is_solenoid`)
#check @ZeroParadox.TwoSolenoids.hopf_flipR    -- Statement: the Hopf map `(a, b) ↦ a / b` into `OnePoint ℂ` carries `R` to `onePointInv`, `z ↦ 1/z`; for `c ≠ 0` no map of `OnePoint ℂ` is covered by `F c` (`F_not_descend`)

/-! ### § XLV. The Hénon map over the 2-adic numbers -/
-- Reading: INVARIANT — the results are in `ZeroParadox/Valuation/HenonTwo.lean`; credits and what is
-- not proved in `ZeroParadox/Valuation/HenonTwo.md`.
#check @ZeroParadox.HenonTwo.shift_iff      -- Statement: for every `a`, the map `(x, y) ↦ (a - y - x², x)` on its points with bounded full orbit is conjugate, by a homeomorphism, to the shift on two-sided sequences of two symbols iff `a = c²` with `4 ≤ ‖c‖`
#check @ZeroParadox.HenonTwo.isometry_iff_not_shift -- Statement: for every `a`, the map keeps every distance between those points iff it is not conjugate there to that shift; where there are no such points the left side holds with nothing to test (`three_cases` separates that case)
#check @ZeroParadox.HenonTwo.S_isometry     -- Statement: for `‖a‖ ≤ 4` the map keeps every distance between those points; the set itself, by size: `J_four`, `J_four_empty`, `J_two_empty`, `J_small`
#check @ZeroParadox.HenonTwo.stable_not_shift -- Statement: on an R0 space, a map with a Lyapunov-stable fixed point is not conjugate, by a homeomorphism, to the two-sided shift, for any T0 alphabet with two or more symbols; `stable_not_one_sided` is the one-sided form
#check @ZeroParadox.HenonTwo.full_turn      -- Statement: for `‖c‖ = 2`, `a = c²`, four steps move a bounded point by exactly its distance from one of the four points with coordinates `±c`, twelve by at most half of it
#check @ZeroParadox.HenonTwo.F_cornerPt     -- Statement: for `a = c²`, with any `c`, one step on the points with coordinates `±c` is `quarter` of their labels, and `quarter` is a cycle of length four through the four corners (`quarter_cycle`)
#check @ZeroParadox.HenonTwo.flip_F         -- Statement: for every `a`, exchanging the two coordinates turns the map into its inverse
#check @ZeroParadox.HenonTwo.cycle_twelve   -- Statement: for `a` a square with `‖a‖ = 4`, some point returns after twelve steps and not before
#check @ZeroParadox.HenonTwo.cycle_three_iff -- Statement: for every `a`, some point returns after three steps and not before iff `a - 1` is a square; for `‖a‖ = 4` and the bounded set nonempty, iff `a` is not a square (`cycle_three_iff_not_square`)

/-! ### § XLVI. Where repeated steps settle: stability at the two ends of a scaling -/
-- Reading: INVERSION — each statement at 0 of `K` has its partner at `∞` for the inverse multiplier; the results are
-- in `ZeroParadox/Multihomed/IterationCell.lean`, credits in `ZeroParadox/Multihomed/IterationCell.md`.
#check @ZeroParadox.IterationCell.settled_iff_stable -- Statement: in a Hausdorff space, at a fixed point `q` where `f` is continuous: `f^[n] x` has one limit as `x → q`, `x ≠ q`, `n → ∞` together iff `q` is Lyapunov stable; in a uniform space, iff the iterates are equicontinuous at `q` (`stable_iff_equicontinuousAt`)
#check @ZeroParadox.IterationCell.settled_zero_iff -- Statement: 0 of `K` is settled under `lmScale a` on `OnePoint K` iff `‖a‖ ≤ 1`; `K` need not be proper
#check @ZeroParadox.IterationCell.settled_infty_iff -- Statement: the other end, `K` proper: `∞` is settled iff `1 ≤ ‖a‖`
#check @ZeroParadox.IterationCell.strictIso_dbl_settled_iff -- Statement: the doublings: every `StrictIso` from 2-adic to real doubling keeps settled and not settled at every point, and carries the settled end to the settled end: 0 of `ℚ_[2]` (`q2_dbl_cells`) to `∞` of `OnePoint ℝ` (`real_dbl_cells`)
#check @ZeroParadox.IterationCell.strictIso_scale_settled_iff -- Statement: INVARIANT: a `StrictIso` between scalings of two proper fields keeps settled and not settled, at every point
#check @ZeroParadox.IterationCell.climb_top_settled -- Statement: in an order topology, a map with `x ≤ f x` everywhere is settled at the greatest element; with `f x ≤ x` everywhere, at the least (`descend_bot_settled`); CONTROL `ceiling_control`
#check @ZeroParadox.IterationCell.int_addOne_not_settled -- Statement: CONTROL: on `OnePoint ℤ` every orbit of `x ↦ x + 1` tends to `∞`, and `∞` is not settled; the same on `OnePoint ℝ` (`real_addOne_not_settled`)
#check @ZeroParadox.IterationCell.settled_conj_iff -- Statement: INVARIANT: a homeomorphism carrying one map to the other keeps settled and not settled
#check @ZeroParadox.IterationCell.strictIso_not_settled -- Statement: CONTROL: a `StrictIso` carries `∞` of `OnePoint ℤ`, not settled under `x ↦ x + 1`, to ⊤ of `WithTop ℤ`, settled under the same step
#check @ZeroParadox.IterationCell.strict_iff -- Statement: on one proper field, `lmScale a` and `lmScale b` are strictly isomorphic as limit motions iff `a`, `b` have the same multiplicative order and `‖a‖ = 1 ↔ ‖b‖ = 1`
#check @ZeroParadox.IterationCell.bare_conj_iff -- Statement: on `OnePoint K`, `lmScale a` and `lmScale b` are conjugate by a bijection iff `a`, `b` have the same multiplicative order
#check @ZeroParadox.IterationCell.norm_needed -- Statement: CONTROL: 2 and 3 over `ℚ_[2]`: conjugate by a bijection, and no `StrictIso`; the norm clause of `strict_iff` cannot be dropped
#check @ZeroParadox.IterationCell.strict_kept_iff -- Statement: with 0 and `∞` each sent to itself, iff the orders agree and the two are settled at the same ends
#check @ZeroParadox.IterationCell.real_conj_kept_iff -- Statement: on `OnePoint ℝ`, conjugate by a homeomorphism keeping 0 and `∞` iff same sign and settled at the same ends; `real_conj_iff` with the ends free; CONTROLS `sign_needed` (2 and -2), `side_needed` (2 and 1/2)

/-! ### § XLVII. "Steps to itself only", along the step and against it -/
-- Statement: INVERSION: reversing the motion exchanges "nothing leaves" and "nothing else arrives" at every point, by
-- definition (`Iff.rfl`). For the step of a map the two together are a completely (or totally) invariant singleton, the
-- standard name. Results in `ZeroParadox/Information/ForgetConfirm.lean`, credits in
-- `ZeroParadox/Information/ForgetConfirm.md`.
#check @ZeroParadox.ForgetConfirm.reverse_selfOnlyAt_ofFun_iff -- Statement: in the reverse of `ofFun g`, `c` steps to itself only iff the fibre of `g` over `c` is `{c}`; `g` need not be one-to-one
#check @ZeroParadox.ForgetConfirm.not_reverse_selfOnlyAt_ofFun_iff -- Statement: at a fixed point `c` of `g`, that fails iff `g` sends some other point to `c`
#check @ZeroParadox.ForgetConfirm.not_reverse_selfOnlyAt_iff -- Statement: in any motion with a self-step at `c`, the role fails in the reversed motion iff some other point steps to `c`
#check @ZeroParadox.ForgetConfirm.strictIso_selfOnlyAt_iff -- Statement: INVARIANT: an isomorphism of motions keeps "steps to itself only", along the step and against it
#check @ZeroParadox.ForgetConfirm.shift_bot_selfOnly_not_reverse -- Statement: under the shift, ⊥ of `ℕ → Bool` steps to itself only, and in the reversed motion it does not
#check @ZeroParadox.ForgetConfirm.shift_selfOnlyAt_iff -- Statement: under the shift the tapes that step to themselves only are ⊥ and ⊤ of `ℕ → Bool`
#check @ZeroParadox.ForgetConfirm.complementIso -- Statement: the complement map is an isomorphism of the shift's motion with itself; it exchanges ⊥ and ⊤ of `ℕ → Bool` (the `example` after it)
#check @ZeroParadox.ForgetConfirm.reverse_shift_leavesAt -- Statement: in the reversed shift every tape of `ℕ → Bool` steps elsewhere, so none steps to itself only
#check @ZeroParadox.ForgetConfirm.map_selfOnlyAt_iff -- Statement: after a map `F` on states, `c` steps to itself only iff some step stays in the fibre over `c` and every step out of it does; no `StepCompat`
#check @ZeroParadox.ForgetConfirm.descends_iff_le_comap -- Statement: for a normal subgroup `H` of an additive group and an additive map `f`, `f` is a map on the classes iff it sends `H` into `H`
#check @ZeroParadox.ForgetConfirm.zero_class_leaves_iff -- Statement: in the image relation the class of `H` steps to another class iff `f` does not send `H` into `H`; it steps to itself for every `f`. At the closed unit ball of `ℚ_[p]` and times `c`: iff `1 < ‖c‖` (an `example`)

/-! ### § XLVIII. The corners `0`, `1`, `∞` and their twin `1/2`, `2`, `-1` -/
-- Statement: CARRIER — the count depends on the field; results in `ZeroParadox/Multihomed/CornerTwin.lean` and
-- `ZeroParadox/Multihomed/CornerCentralizer.lean`, credits and what is not proved in their ride-along `.md` files.
#check @ZeroParadox.CornerTwin.exactly_two -- Statement: over a field with `2 ≠ 0` and `3 ≠ 0`, the sets of three points carried into themselves by the three corner swaps, each swap fixing one of them, are exactly the corners and `1/2`, `2`, `-1`
#check @ZeroParadox.CornerTwin.exactly_one_char_two -- Statement: when `2 = 0`, the only such set is the corners; when `3 = 0` likewise (`exactly_one_char_three`)
#check @ZeroParadox.CornerTwin.instance_iff_closed -- Statement: in every field, a set is such a set exactly when it has three points and the three swaps carry it into itself; each swap fixing a point then follows
#check @ZeroParadox.CornerTwin.instance_iff_closed_two -- Statement: two swaps are enough: in every field, a set is such a set exactly when it has three points and `x ↦ 1 - x` and `x ↦ 1/x` carry it into itself, since `x ↦ x / (x - 1)` is made of those two (`s1i_eq`)
#check @ZeroParadox.CornerTwin.closed_s01_iff -- Statement: one swap is enough iff `0` and `1` are the only elements of the field: every set of three points that `x ↦ 1 - x` carries into itself is such a set iff every `x` is `0` or `1`; likewise `x ↦ 1/x` and `x ↦ x / (x - 1)` (`closed_s0i_iff`, `closed_s1i_iff`)
#check @ZeroParadox.CornerTwin.self_iff -- Statement: in the die motion over `ℚ` whose step applies one of the three swaps, a point steps to itself exactly at the corners and at `1/2`, `2`, `-1`
#check @ZeroParadox.CornerTwin.hSwapIso -- Statement: `x ↦ (x - 2) / (2x - 1)` is a strict isomorphism of that motion with itself, sending `∞`, `0`, `1` to `1/2`, `2`, `-1` (`hSwap_corners`)
#check @ZeroParadox.CornerTwin.twin_iff -- Statement: `Motion.semiconj_iff_exists_hom` at that relabeling: for the motion of one map `g`, it is a map of the motion to itself iff it commutes with `g`
#check @ZeroParadox.CornerTwin.no_twin_vote -- Statement: for the majority vote `x ↦ 3x² - 2x³`, no strict isomorphism sends `0` to `1/2`, `2` or `-1`; likewise doubling and squaring (`no_twin_dbl`, `no_twin_sq`), and for those two no map of motions does, one-to-one or not (the `example` after `no_twin_sq`)
#check @ZeroParadox.CornerCentralizer.centralizer_iff -- Statement: over a field with `3 ≠ 0`, a Möbius map commutes with the three corner swaps iff it acts as the identity or as `halfTurn`, `x ↦ (x - 2) / (2x - 1)`; over `ℚ` that is `hSwap` (`centralizer_rat`)
#check @ZeroParadox.CornerTwin.commutes_iff_two -- Statement: a map of the projective line to itself, of any kind, commutes with the three corner swaps exactly when it commutes with `x ↦ 1 - x` and `x ↦ 1/x`; for Möbius maps over a field with `3 ≠ 0`, `centralizer_iff_two`
#check @ZeroParadox.CornerCentralizer.centralizer_nontrivial_iff -- Statement: a Möbius map commuting with the three corner swaps and not acting as the identity exists iff `2 ≠ 0` and `3 ≠ 0`; when `3 ≠ 0`, `halfTurn` acts as the identity iff `2 = 0` (`halfTurn_trivial_iff`)
#check @ZeroParadox.CornerCentralizer.center_anharmonic -- Statement: over any field, the centre of the group of permutations of the projective line generated by the three swaps is trivial
#check @ZeroParadox.CornerCentralizer.mem_anharmonic_iff -- Statement: over any field, a permutation of the projective line is in that group iff it is the identity, one of the three swaps, the turn `x ↦ 1 / (1 - x)` or its inverse
#check @ZeroParadox.CornerCentralizer.sort_by_trace -- Statement: over any field, for a matrix acting as a member of that group other than the identity: it acts as a swap iff its trace is `0`, and as the turn or its inverse iff its trace squared is its determinant
#check @ZeroParadox.CornerCentralizer.swap_isHyperbolic -- Statement: over a linearly ordered field, every matrix acting as a swap is `Matrix.IsHyperbolic` (positive discriminant); every matrix acting as the turn or its inverse is `Matrix.IsElliptic` (negative discriminant, `turn_isElliptic`)
#check @ZeroParadox.CornerCentralizer.mobTurn_fixes_iff -- Statement: over a field with `2 ≠ 0`, the turn fixes a point of the projective line iff `-3` is a square; when `3 ≠ 0`, iff the field has a primitive cube root of unity (`mobTurn_fixes_iff_primitiveRoot`)
#check @ZeroParadox.CornerCentralizer.halfTurn_fixedBy_iff -- Statement: over a field with `3 ≠ 0`, `halfTurn` and the turn fix the same points iff `2 ≠ 0`
#check @ZeroParadox.CornerCentralizer.q2_fixed_separates -- Statement: over `ℚ_[2]`, a matrix acting as a swap fixes exactly two points, and one acting as the turn or its inverse fixes none; CONTROL: over `ℚ_[7]` the turn fixes two (`q7_fixed_not_separates`)

/-! ### § XLIX. The finite orders of Möbius maps, per field -/
-- Statement: CARRIER — which orders occur depends on the field; results in `ZeroParadox/Multihomed/MobiusOrder.lean`.
#check @ZeroParadox.MobiusOrder.mapOrder_eq_iff -- Statement: over any field, for `2 ≤ n` with `n ≠ 0` in `K`, a matrix has order exactly `n` as a map of `OnePoint K` iff its trace squared over its determinant is `2 + z + z⁻¹` for some primitive `n`-th root of unity `z` in `AlgebraicClosure K`
#check @ZeroParadox.MobiusOrder.mapOrder_four_iff_trace -- Statement: when `2 ≠ 0`, order `4` is trace squared equal to twice the determinant; order `2`, trace `0` (`mapOrder_two_iff_trace`); order `3`, when `3 ≠ 0`, trace squared equal to the determinant (`mapOrder_three_iff_trace`); order `6`, when `2 ≠ 0` and `3 ≠ 0`, to three times it (`mapOrder_six_iff_trace`)
#check @ZeroParadox.MobiusOrder.mapOrder_of_actsAsSwap -- Statement: over any field, a matrix acting as a corner swap has order `2`, and one acting as the turn or its inverse has order `3` (`mapOrder_of_actsAsTurn`)
#check @ZeroParadox.MobiusOrder.mem_mobiusOrders_iff -- Statement: when `n ≠ 0` in `K`, `n` is the order of some Möbius map over `K` iff `z + z⁻¹` is in `K` for some primitive `n`-th root of unity `z`; equally for every one (`mem_mobiusOrders_iff_forall`)
#check @ZeroParadox.MobiusOrder.mobiusOrders_q2 -- Statement: the finite orders of Möbius maps over `ℚ_[2]` are exactly `1, 2, 3, 4, 6`, and the same over `ℚ` (`mobiusOrders_rat`)
#check @ZeroParadox.MobiusOrder.mobiusOrders_real -- Statement: over `ℝ` every positive `n` is the order of a Möbius map, and over `ℂ` too (`mobiusOrders_complex`)
#check @ZeroParadox.MobiusOrder.mapOrder_eq_char -- Statement: in prime characteristic `p`, a finite order divisible by `p` is `p`, and `x ↦ x + 1` has it (`mapOrder_shift`)
#check @ZeroParadox.MobiusOrder.gauss_eight_control -- Statement: CONTROL: over `ℚ` with `i` adjoined no Möbius map has order `8`, though `x ↦ i / x` fixes exactly the two square roots of `i` in an extension holding them, and every primitive eighth root of unity there generates the same field as those two; none over `ZMod 3` either (`eight_not_mem_zmod3`)
#check @ZeroParadox.MobiusOrder.gauss_three_twelve_control -- Statement: CONTROL: over `ℚ` with `i` adjoined, order `3` occurs and order `12` does not, though a primitive cube root and a primitive twelfth root of unity in an extension generate the same field

/-! ### § L. The finite orders of Möbius maps over `ZMod p` and over `ℚ_[p]` -/
-- Statement: CARRIER — which orders occur depends on the field; results in `ZeroParadox/Multihomed/MobiusOrderPadic.lean`. `p` is prime throughout.
#check @ZeroParadox.MobiusOrderPadic.mobiusOrders_zmod -- Statement: the finite orders of Möbius maps over `ZMod p` are exactly `p`, the divisors of `p - 1` and the divisors of `p + 1`
#check @ZeroParadox.MobiusOrderPadic.mem_mobiusOrders_padic_iff -- Statement: when `p ∤ n`, `n` is the order of some Möbius map over `ℚ_[p]` iff `n ∣ p - 1` or `n ∣ p + 1`
#check @ZeroParadox.MobiusOrderPadic.self_mem_padic_iff -- Statement: `p` is the order of some Möbius map over `ℚ_[p]` iff `p < 5`
#check @ZeroParadox.MobiusOrderPadic.mobiusOrders_padic -- Statement: for `5 ≤ p`, the finite orders over `ℚ_[p]` are exactly the divisors of `p - 1` and the divisors of `p + 1`
#check @ZeroParadox.MobiusOrderPadic.mobiusOrders_q3 -- Statement: the finite orders over `ℚ_[3]` are exactly `1, 2, 3, 4, 6`
#check @ZeroParadox.MobiusOrderPadic.mem_padic_iff_mem_zmod -- Statement: when `p ∤ n`, `n` is the order of some Möbius map over `ℚ_[p]` iff it is over `ZMod p`
#check @ZeroParadox.MobiusOrderPadic.zmod_eq_padic_union_iff -- Statement: the finite orders over `ZMod p` are those over `ℚ_[p]` together with `p` iff `5 ≤ p`, and `p` is not one of those over `ℚ_[p]` iff `5 ≤ p`
#check @ZeroParadox.MobiusOrderPadic.small_primes_control -- Statement: CONTROL: orders `2`, `4`, `6` over `ℚ_[2]` and `3`, `6` over `ℚ_[3]` occur and divide neither `p - 1` nor `p + 1`

/-! ### § LI. Conjugacy classes of Möbius maps, by order -/
-- Statement: CARRIER — how many classes of an order there are depends on the field; results in `ZeroParadox/Multihomed/MobiusClasses.lean`. Conjugate means conjugate in `PGL(2, K)`, that is, by the map of a matrix over `K` (`isConj_mk_iff_smul`).
#check @ZeroParadox.MobiusClasses.isConj_mk_iff -- Statement: over any field, two matrices are conjugate as maps iff both or neither act as the identity, `trace ^ 2 / det` agrees, and, if the trace is `0`, the ratio of the determinants is a square
#check @ZeroParadox.MobiusClasses.isConj_mk_inv -- Statement: INVARIANT: over any field, every element of `PGL(2, K)` is conjugate to its inverse
#check @ZeroParadox.MobiusClasses.isConj_iff_trace_det -- Statement: over any field, two matrices outside the centre of `GL (Fin 2) K` are conjugate there iff their traces and their determinants agree
#check @ZeroParadox.MobiusClasses.card_classesOfOrder -- Statement: over any field, for `n > 2` other than the characteristic, there are `φ n / 2` classes of order `n` if `n` is the order of some Möbius map over `K`, and none if not; for every `n > 2` they are finitely many (`finite_classesOfOrder`)
#check @ZeroParadox.MobiusClasses.classesTwoEquiv -- Statement: over any field, the classes of order `2` correspond one to one to `Kˣ` modulo squares; two classes over a finite field of characteristic other than `2` (`card_classesOfOrder_two_of_odd`), one over a finite field of characteristic `2` (`card_classesOfOrder_two_of_even`)
#check @ZeroParadox.MobiusClasses.classesOfOrder_char -- Statement: in odd prime characteristic `p`, the only class of order `p` is that of `x ↦ x + 1`
#check @ZeroParadox.MobiusClasses.card_classesOfOrder_zmod -- Statement: for `p` an odd prime, the number of classes of each order over `ZMod p`: `1` for order `1`, `2` for order `2`, `1` for order `p`, `φ n / 2` for any other divisor `n` of `p - 1` or `p + 1`, `0` for the rest
#check @ZeroParadox.MobiusClasses.card_classesOfOrder_padic -- Statement: for every prime `p` and `n > 2`, over `ℚ_[p]` there are `φ n / 2` classes of order `n` if `n` is the order of some Möbius map, and none if not
#check @ZeroParadox.MobiusClasses.value_control_trace -- Statement: CONTROL: over `ZMod 3`, `x ↦ 1 / x` and `x ↦ -1 / x` have the same `trace ^ 2 / det` and are not conjugate; `diag(1, 4)` and `diag(1, 9)` over `ℚ` have determinants with a square ratio and are not conjugate (`square_control_trace`)
#check @ZeroParadox.MobiusClasses.count_control_char -- Statement: CONTROL: over `ZMod 5` there is one class of order `5`, while `φ 5 / 2 = 2`

end DieCannotBeIndex
