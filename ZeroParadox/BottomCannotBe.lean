import ZeroParadox.Multihomed.TreeObstructions
import ZeroParadox.Order.MarkovPlacement
import ZeroParadox.Multihomed.RootCutObstruction
import ZeroParadox.Multihomed.WallSpanRobust
import ZeroParadox.Computability.MarkovNuUniversal
import ZeroParadox.Order.WellFoundedObstruct
import ZeroParadox.Valuation.NuRateEdge
import ZeroParadox.Category.SeamNotColimit
import ZeroParadox.Multihomed.FloorFactsCooccur
import ZeroParadox.Multihomed.TwoFacesBot
import ZeroParadox.Category.SeamUniqueness
import ZeroParadox.Category.RootCutDegeneracy
import ZeroParadox.Valuation.ContractionRate
import ZeroParadox.Category.RootCutBinary
import ZeroParadox.Multihomed.SeamConnectorFail
import ZeroParadox.Order.MarkovContractionDual
import ZeroParadox.Order.SeamSchema
import ZeroParadox.Valuation.NuRateMatch
import ZeroParadox.Computability.RootCutTrichotomy
import ZeroParadox.Computability.ChoicePurityInvariant
import ZeroParadox.Computability.NatListRegime
import ZeroParadox.Computability.SelfApp
import ZeroParadox.Multihomed.SelfAppForkPlace
import ZeroParadox.Multihomed.SelfAppSeam
import ZeroParadox.Settheory.Wall
import ZeroParadox.Order.Snap
import ZeroParadox.Multihomed.InfoFunctor
import ZeroParadox.Valuation.PadicAttractor
import ZeroParadox.Information.Surprisal
import ZeroParadox.Information.BottomMeasure
import ZeroParadox.Valuation.TopFunctor
import ZeroParadox.Computability.Kleene
import ZeroParadox.Ordinal.Incompleteness
import ZeroParadox.Ordinal.Gentzen
import ZeroParadox.Valuation.InversionValuation
import ZeroParadox.Valuation.PlaceMetric
import ZeroParadox.Category.Category
import ZeroParadox.Valuation.FloorWitness
import ZeroParadox.Ordinal.ProofFloorCanonical
import ZeroParadox.Valuation.RiemannSphere
import ZeroParadox.Valuation.PoleCornersBridge
import ZeroParadox.Algebra.TwoZeros
import ZeroParadox.Valuation.PolePassage
import ZeroParadox.Valuation.BallLine
import ZeroParadox.Reals.ConnectedNoFirstStep
import ZeroParadox.Multihomed.HilbertDiagonal
import ZeroParadox.Reals.MarkovSpectralGap
import ZeroParadox.Category.Node4Generation
import ZeroParadox.Multihomed.TwoFacesBot
import ZeroParadox.Computability.SelfCopyReference
import ZeroParadox.Valuation.IrreversibilityProbe
import ZeroParadox.Valuation.ScaleBridge
import ZeroParadox.Multihomed.BoundaryOrder
import ZeroParadox.Order.HistoryTree
import ZeroParadox.Order.HistoryAlphabet
import ZeroParadox.Order.HistoryTip
import ZeroParadox.Order.HistoryReverse
import ZeroParadox.Valuation.InfinitudeFloor
import ZeroParadox.Valuation.KolmogorovValuation
import ZeroParadox.Multihomed.LimitMotion
import ZeroParadox.Valuation.Scale
import ZeroParadox.Information.Disjunctive
import ZeroParadox.Settheory.GraphBisim
import ZeroParadox.Settheory.HypersetOrder
import ZeroParadox.Settheory.APG
import ZeroParadox.Valuation.OneWayFlow
import ZeroParadox.Information.TapeHalting
import ZeroParadox.Valuation.TowerTape
import ZeroParadox.Information.StartBit
import ZeroParadox.Information.ForgetConfirm
import ZeroParadox.Valuation.TreeNotForced
import ZeroParadox.Valuation.DoublingAndTree
import ZeroParadox.Valuation.PadicStillPoint
import ZeroParadox.Valuation.UltrametricView
import ZeroParadox.Valuation.PadicWavelet
import ZeroParadox.Information.BottomTotality
import ZeroParadox.Information.EnsembleTape
import ZeroParadox.Valuation.PadicKoopmanVladimirov
import ZeroParadox.Givens
import ZeroParadox.Information.Dial
import ZeroParadox.Information.VoterDial
import ZeroParadox.Information.FinSuppHaar
import ZeroParadox.Settheory.ForkSchema
import ZeroParadox.Valuation.FullCopy
import ZeroParadox.Order.SnapMotion
import ZeroParadox.Information.FairCoinLadder
import ZeroParadox.Information.WalshCoin
import ZeroParadox.Information.WalshTensor
import ZeroParadox.Valuation.BallTree
import ZeroParadox.Order.Atlas
import ZeroParadox.Order.AtlasTower
import Mathlib.RingTheory.Valuation.PrimeMultiplicity
import Mathlib.Order.FixedPoints
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.Order.BoundedOrder.Basic

/-!
# Index of declarations characterizing ⊥

Curated, not exhaustive. An INDEXED name is `#check`ed, so deleting or renaming its declaration breaks
this build; a name only inside a gloss is not. `Statement:` restates what a declaration proves; `Reading:`
is interpretation, not a claim about the theorem. Where a `Reading:` asserts strength, scope or genericity
it should carry an `example` that fails to compile if it is wrong; those are the only things proved here,
and not every such `Reading:` has one yet. Sections: what ⊥ cannot be, must be, and how it is reached.
⊥ is a ROLE, not one object: the first section names its occupant per structure, or its absence.

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.
-/

section CannotBeIndex

/-! ### ROLE — ⊥ is a position in a structure (a carrier with its order, or a category); a partial order has at most one occupant, possibly none; a preorder may have several; a category's are unique up to isomorphism -/

-- Statement: in a partial order a set has at most one least element.
#check @IsLeast.unique
-- Statement: CONTROL: in a preorder several points can be least: under the `q2Val` preorder on
-- ℤ_[2] (`z2_two_views`), `1` and `-1` are both least and distinct.
example : @IsBot ℤ_[2] (Preorder.lift ZeroParadox.q2Val).toLE 1 ∧
    @IsBot ℤ_[2] (Preorder.lift ZeroParadox.q2Val).toLE (-1) ∧ (1 : ℤ_[2]) ≠ -1 := by
  have hv := ZeroParadox.z2_two_views.2.2.1
  refine ⟨fun x => (hv 1 x).2 ?_, fun x => (hv (-1) x).2 ?_, fun h => ?_⟩
  · rw [norm_one]; exact PadicInt.norm_le_one x
  · rw [norm_neg, norm_one]; exact PadicInt.norm_le_one x
  · have h2 : (2 : ℤ_[2]) = 0 := by linear_combination h
    have : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    rw [h2, norm_zero] at this; norm_num at this
-- Statement: in a category any two initial objects are isomorphic.
#check @CategoryTheory.Limits.IsInitial.uniqueUpToIso

-- Statement: in `Ordinal` under its well-order, ⊥ is `0`.
#check @Ordinal.bot_eq_zero
-- Statement: in `MachinePhase` under ZP-A's join (`machinePhaseZPS`), ⊥ is `c₀`.
example : (ZeroParadox.ZPSemilattice.bot : ZeroParadox.MachinePhase) = ZeroParadox.c₀ := rfl
-- Statement: on the tree boundary `End = ℕ → Fin 2` under pointwise max (`instZPSemilatticeEnd`), ⊥
-- is the all-zeros end `botEnd`.
example : (ZeroParadox.ZPSemilattice.bot : ZeroParadox.End) = ZeroParadox.botEnd := rfl
-- Statement: `LT ℚ_[2]` does not synthesize here. An order instance on `ℚ_[2]` in Mathlib: not
-- located as of 2026-11-25, searched: `import Mathlib` (pinned, no scope opened), synthesis of
-- `LT` / `LE` / `Preorder` on `ℚ_[2]`.
#check_failure (inferInstance : LT ℚ_[2])
-- Statement: under the norm preorder ℚ₂'s `0` is least, and the only point of norm `0`.
example : ∀ x : ℚ_[2], ‖(0 : ℚ_[2])‖ ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0) := fun x => ⟨by simp, norm_eq_zero⟩
-- Statement: and in that preorder `0` has no first step (`HasFirstStep`): below any `a` above `0` lies
-- a `c` of strictly smaller nonzero norm (`NormedField.exists_norm_lt`).
example : letI : Preorder ℚ_[2] := Preorder.lift (‖·‖); ¬ ZeroParadox.HasFirstStep (0 : ℚ_[2]) :=
  letI : Preorder ℚ_[2] := Preorder.lift (‖·‖)
  fun ⟨a, h0a, hc⟩ =>
    have ha : (0 : ℝ) < ‖a‖ := norm_zero (E := ℚ_[2]) ▸ h0a
    let ⟨c, hc0, hca⟩ := NormedField.exists_norm_lt ℚ_[2] ha
    hc (c := c) (show ‖(0 : ℚ_[2])‖ < ‖c‖ from norm_zero (E := ℚ_[2]) ▸ hc0) hca
-- Statement: the same holds in every nontrivially normed field `K : Type` (universe 0), ℝ
-- included, so at `0` the norm preorder does not separate ℚ₂ from ℝ. The order is passed with `@`:
-- a `letI` loses to ℝ's `<`.
example : (∀ (K : Type) [NontriviallyNormedField K],
      ¬ @ZeroParadox.HasFirstStep K (Preorder.lift (‖·‖ : K → ℝ)).toLT 0) ∧
    ¬ @ZeroParadox.HasFirstStep ℝ (Preorder.lift (‖·‖ : ℝ → ℝ)).toLT 0 := by
  have h : ∀ (K : Type) [NontriviallyNormedField K],
      ¬ @ZeroParadox.HasFirstStep K (Preorder.lift (‖·‖ : K → ℝ)).toLT 0 := by
    intro K _ ⟨a, h0a, hc⟩
    have ha : (0 : ℝ) < ‖a‖ := norm_zero (E := K) ▸ h0a
    obtain ⟨c, hc0, hca⟩ := NormedField.exists_norm_lt K ha
    exact hc (c := c) (show ‖(0 : K)‖ < ‖c‖ from norm_zero (E := K) ▸ hc0) hca
  exact ⟨h, h ℝ⟩
-- Statement: globally it does. ℚ₂'s norm preorder is not dense: `2 ⋖ 1`, since `‖2‖ = 1/2`,
-- `‖1‖ = 1`, and every nonzero norm is an integer power of 2 (`Padic.padicNormE.image`).
example : letI : Preorder ℚ_[2] := Preorder.lift (‖·‖); (2 : ℚ_[2]) ⋖ 1 ∧ ¬ DenselyOrdered ℚ_[2] := by
  letI : Preorder ℚ_[2] := Preorder.lift (‖·‖)
  have h2n : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by have := Padic.norm_p (p := 2); exact_mod_cast this
  have hcov : (2 : ℚ_[2]) ⋖ 1 := by
    refine ⟨?_, fun c h2 h1 => ?_⟩
    · change ‖(2 : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖
      rw [h2n, norm_one]; norm_num
    · change ‖(2 : ℚ_[2])‖ < ‖c‖ at h2
      change ‖c‖ < ‖(1 : ℚ_[2])‖ at h1
      rw [h2n] at h2
      rw [norm_one] at h1
      have hc : c ≠ 0 := by rintro rfl; rw [norm_zero] at h2; norm_num at h2
      obtain ⟨n, hn⟩ := Padic.padicNormE.image (p := 2) hc
      rw [hn] at h1 h2
      push_cast at h1 h2
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · have : (1 : ℝ) ≤ 2 ^ (-n) := one_le_zpow₀ (by norm_num) (by omega)
        linarith
      · subst hn0; simp at h1
      · have : (2 : ℝ) ^ (-n) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e : (2 : ℝ) ^ (-1 : ℤ) = 2⁻¹ := by norm_num
        rw [e] at this
        exact absurd (lt_of_lt_of_le h2 this) (lt_irrefl _)
  exact ⟨hcov, fun hd => ZeroParadox.axb1_fails_everywhere_iff_dense.mp hd 2 ⟨1, hcov⟩⟩
-- Statement: and ℝ's norm preorder is dense, as its field order is; Mathlib's `DenselyNormedField`
-- (`Real.denselyNormedField`) via `NormedField.exists_lt_norm_lt`.
example : @DenselyOrdered ℝ (Preorder.lift (‖·‖ : ℝ → ℝ)).toLT ∧ DenselyOrdered ℝ :=
  ⟨@DenselyOrdered.mk ℝ (Preorder.lift (‖·‖ : ℝ → ℝ)).toLT fun a _ h =>
    NormedField.exists_lt_norm_lt ℝ (norm_nonneg a) h, inferInstance⟩
-- Statement: ℝ has no least element, so a dense case WITH one is the non-negative reals: there `0`
-- is ⊥ of `NNReal` and has no first step (no atom above it).
example : (⊥ : NNReal) = 0 ∧ ¬ ZeroParadox.HasFirstStep (0 : NNReal) :=
  ⟨rfl, ZeroParadox.axb1_fails_everywhere_iff_dense.mp inferInstance 0⟩
-- Statement: and `NNReal` is preconnected, so no point of it, ⊥ of `NNReal` included, has a first step.
example : ∀ x : NNReal, ¬ ZeroParadox.HasFirstStep x := ZeroParadox.no_firstStep_of_preconnected
-- Reading: other chart, the valuation order, stated on ℤ_[2] (the next two lines; `addVal_bot`,
-- § POSITIVE, is `v 0 = ⊤` for an additive valuation).
-- Statement: on ℤ_[2], ℤ_[2]'s 0 included, `q2Val x ≤ q2Val y ↔ ‖y‖ ≤ ‖x‖`.
#check @ZeroParadox.q2Val_le_iff_norm_le
-- Statement: ℤ_[2]'s 0 is least in the norm preorder and greatest in the `q2Val` preorder, and doubling
-- lowers in the first and raises in the second.
#check @ZeroParadox.z2_two_views
-- Statement: along `2 ^ n` in ℤ_[2], ℤ_[2]'s 0 is no stage; by norm it is least and the greatest lower
-- bound of every tail, by `q2Val` greatest and the least upper bound of every tail.
#check @ZeroParadox.z2_double_run_zero_two_orders
-- Statement: for any two points of `ℤ_[2]`, ℤ_[2]'s 0 included, some isometric bijection of `ℤ_[2]`
-- sends the first to the second (`ZeroParadox/Valuation/UltrametricView.lean`).
#check @ZeroParadox.homog_Z2
-- Statement: and some involutive isometric bijection of `ℤ_[2]` swaps the two points.
#check @ZeroParadox.homog_Z2_swap
-- Statement: in `TopCat` the one-point space `{0} ⊆ ℚ₂` is TERMINAL (it is not initial,
-- `padic_bottom_not_initial`); `TopCat`'s initial object is the empty space
-- (`ZeroParadox/Multihomed/TreeObstructions.lean`).
#check @ZeroParadox.padic_bottom_isTerminal
-- Reading: one point, two orders, neither THE order (the next three lines).
-- Statement: the boundary model's floor is the least element of `WithBot Ordinal`.
#check @ZeroParadox.phase_floor_isBot
-- Statement: and the greatest element of `WithTop Ordinal`: the floor is ⊤ and covers nothing.
#check @ZeroParadox.phaseEquivWithTop_floor_covers_nothing
-- Statement: the map carrying ⊥ of `WithBot Ordinal` to ⊤ of `WithTop Ordinal`, fixing every `↑o`, is
-- not monotone.
#check @ZeroParadox.phaseFloorToTop_apply
-- Reading: ⊥ of `WithBot Ordinal` against 0 of `Ordinal`, in the two-chart atlas
-- (`ZeroParadox/Order/Atlas.lean`; the next five lines).
-- Statement: no morphism of the atlas carries 0, ⊥ of `Ordinal`, to ⊥ of `WithBot Ordinal`.
#check @ZeroParadox.isEmpty_hom_zero_floor
-- Statement: and none carries ⊥ of `WithBot Ordinal` to 0, ⊥ of `Ordinal`.
#check @ZeroParadox.isEmpty_hom_floor_zero
-- Statement: the two lie in one class of the equivalence relation generated by the atlas's morphisms.
-- Reading: they meet in the colimit (`ZeroParadox.Atlas.eqvGen_iff_ιColimitType`), not by a map
-- either way (the two lines above).
#check @ZeroParadox.eqvGen_zero_floor
-- Statement: at a successor-limit index `o`, every point in the class of 0 of `Ordinal` has atlas
-- rank (`ZeroParadox.rank`) below `ε_ o`.
#check @ZeroParadox.rank_lt_epsilon_of_eqvGen_zero
-- Statement: 0 of `Ordinal` and `ε_ o` lie in one class iff `o < ω`.
#check @ZeroParadox.eqvGen_zero_epsilon_iff
-- Statement: `x : ℤ_[2]` reads 0 at every level iff `x = 0`, and `x = 0` iff `q2Val x = ⊤` in `ℕ∞`
-- (`ZeroParadox/Order/AtlasTower.lean`).
#check @ZeroParadox.reads_zero_everywhere_iff
-- Statement: CARRIER. `NInf.det` sends ⊥ of `ℕ → Bool` (the all-`false` tape) to ⊤ of `NInf` and ⊤ of
-- `ℕ → Bool` to ⊥ of `NInf` (`ZeroParadox/Die.lean` § XXV).
#check @ZeroParadox.NInf.det_poles
-- Statement: INVARIANT within one `ZPSemilattice` structure (carrier and join): the join-identity
-- `∀ x, join S x = x` holds exactly of `S = bot`.
#check @ZeroParadox.da2_bottom_characterization
-- Statement: in a `SemilatticeSup` with ⊥ of `α`, the join map `x ↦ x ⊔ a` is the identity iff `a` is
-- ⊥ of `α` (`ZeroParadox/Order/SnapMotion.lean`).
#check @ZeroParadox.joinMap_eq_id_iff
-- Statement: control, one carrier with two structures has two occupants: on `Bool`, join `||` has ⊥
-- `false` and join `&&` has ⊥ `true`.
example :
    @ZeroParadox.ZPSemilattice.bot Bool
        ⟨(· || ·), false, Bool.or_assoc, Bool.or_comm, Bool.or_self, Bool.false_or⟩ ≠
      @ZeroParadox.ZPSemilattice.bot Bool
        ⟨(· && ·), true, Bool.and_assoc, Bool.and_comm, Bool.and_self, Bool.true_and⟩ :=
  Bool.false_ne_true
-- Reading: the next two controls make the other readings false.
-- Statement: control, the role can be unoccupied: ℤ has no least element.
example : ¬ ∃ b : ℤ, IsBot b := fun ⟨b, h⟩ => by have := h (b - 1); omega
-- Statement: control, occupying a bottom singles out no value: every ordinal is ⊥ of its own `Set.Ici`.
example : ∀ o : Ordinal, ((⊥ : Set.Ici o) : Ordinal) = o := fun _ => rfl

/-! ### ⊥-interpretations do not unify across the μ/ν root -/

-- Statement: no strictly monotone map ℝ → Ordinal exists.
-- Reading: supporting infrastructure, not a ⊥-exclusion on its own.
#check @ZeroParadox.no_strictMono_real_to_ordinal
-- Statement: `<` on ℝ is not well-founded.
#check @ZeroParadox.real_carrier_not_wellFounded
-- Statement: on the standard simplex, `p ≤ q` in the componentwise order forces `p = q` — an antichain.
#check @ZeroParadox.simplex_antichain
-- Statement: `{0} ⊆ ℚ₂` as a `TopCat` object admits no initial-object structure (it is terminal, § ROLE).
#check @ZeroParadox.padic_bottom_not_initial
-- Statement: both the Kleisli and Hilbert floors are initial, and `Fin 0 ≃ StateSpace 0` is empty.
#check @ZeroParadox.split_kleisli_vs_hilbert
-- Statement: the Kleisli floor is initial, and `Fin 0 ≃ {0} ⊆ ℚ₂` is empty.
#check @ZeroParadox.split_kleisli_vs_padic
-- Statement: `Cofix → Fix` is empty for the identity polynomial functor.
#check @ZeroParadox.root_cut_no_map_nu_to_mu
-- Statement: that emptiness, plus any two maps `Fix → Cofix` being equal.
#check @ZeroParadox.root_cut_strict_asymmetric

/-! ### a strictly increasing map into `Ordinal` exists only from a well-founded relation -/

-- Statement: if `r` is not well-founded, no `f : S → Ordinal` is strictly increasing along `r`.
#check @ZeroParadox.no_faithful_span_to_ordinal_and_descending
-- Statement: the converse biconditional — such an `f` into `Ordinal` of `S`'s own universe exists iff `r` is well-founded.
#check @ZeroParadox.faithful_iff_descending

/-! ### the two faces at `selfApp`'s fixed points: a generic subsingleton and one equivalence -/

-- Statement: the equivalences `{x // selfApp x = x} ≃ PUnit` form a subsingleton.
-- Reading: GENERIC — indexed to fence a misreading, not to carry one. `Subsingleton (α ≃ PUnit)`
-- holds of every type, so this says nothing about ⊥ on its own; the source calls it "the generic
-- singleton iso". The `example` below is the refutation of any stronger reading.
#check @ZeroParadox.faces_iso_unique
example (α : Type) : Subsingleton (α ≃ PUnit) := inferInstance
-- Statement: an equivalence `{x // selfApp x = x} ≃ PUnit`.
-- Reading: THIS is the declaration carrying the coincidence of the two faces as objects, and that
-- coincidence is real at ⊥. Its content comes from the assumed class fields `unique_fp` /
-- `fixed_bot`, not from the theorem above.
#check @ZeroParadox.selfApp_face_equiv_punit

/-! ### the Markov interpretation cannot be a single ordered or unique point -/

-- Statement: for `2 ≤ n`, `[Nonempty (Fin n)]` and EVERY chain `f`, some stationary distribution of
-- `f` is neither least nor greatest in the simplex.
#check @ZeroParadox.stationary_attractor_no_order_placement
-- Statement: a doubly-stochastic `Fin 4` chain other than the pure chain exists whose stationary
-- distribution is not unique.
#check @ZeroParadox.markov_node_no_universal_property
-- Statement: so stationarity under doubly-stochastic `Fin 4` chains is not subsingleton-valued.
#check @ZeroParadox.doublyStochastic_stationary_not_subsingleton

/-! ### the doubling orbit from `x ≠ 0` never lands on the p-adic floor, and does not match `markovRate` -/

-- Statement: for `x ≠ 0` in ℚ₂, `2ⁿ * x ≠ 0` at every finite `n` — the orbit never lands on ℚ₂'s 0.
-- Reading: other chart, the 2-adic metric: the same orbit converges to that 0
-- (`doubling_orbit_tendsto_zero`, § DYNAMICS). Reached in the limit, never at a finite step.
#check @ZeroParadox.padic_orbit_never_reaches_zero
-- Statement: for `x ≠ 0`, no reindexing `φ : ℕ → ℕ` matches the p-adic rate to `markovRate`, the
-- constant `0` distance of a chain started at its absorbing state (`ZeroParadox/Valuation/NuRateEdge.lean`),
-- at every step. From `x = 0` the two agree; that file's scope fence: the mismatch is set by the starts.
#check @ZeroParadox.no_rate_conjugacy
-- Statement: for `x ≠ 0`, indeed no single pair of indices makes those two rates agree.
#check @ZeroParadox.no_rate_orderIso

/-! ### categorical floor and seam exclusions -/

-- Statement: `fD_functor.obj 1` is not a zero object.
#check @ZeroParadox.leaf_not_isZero
-- Statement: `(0 : ℕ)` admits no terminal-object structure.
-- Reading: GENERIC — its own source calls this a poset triviality, not a framework-specific fact.
#check @ZeroParadox.nat_zero_not_terminal
-- Statement: the Kleisli floor `fC_functor.obj 0` is not a zero object.
#check @ZeroParadox.kleisli_bottom_not_zero
-- Statement: `{0} ⊆ ℚ₂` as a `TopCat` object is not a zero object.
#check @ZeroParadox.padic_bottom_not_zero
-- Statement: in a `ZPSemilattice` with no top, under ZP-A's order `le`, `bot ≤ x` for all `x` while
-- `x ≤ bot` fails for some — least, not greatest.
#check @ZeroParadox.zpa_bot_not_greatest
-- Statement: control, the no-top hypothesis carries it: on `Unit` (`trivialZPSemilattice`) `bot` is
-- also greatest.
example : letI := ZeroParadox.trivialZPSemilattice
    ∀ x : Unit, ZeroParadox.ZPSemilattice.le x ZeroParadox.ZPSemilattice.bot := fun _ => rfl

/-! ### μ/ν fork: the least fixed point is empty, or does not match the greatest -/

-- Statement: `Fix ≃ Cofix` is empty for the identity polynomial functor.
#check @ZeroParadox.idPF_no_seam
-- Statement: and for the binary one.
#check @ZeroParadox.binPF_no_seam
-- Statement: the `W`-type of the trichotomy functor is empty.
#check @ZeroParadox.strict_fix_isEmpty
-- Statement: `Fix idPF_Coalgebra.Obj` is empty, proved with no axioms at all
-- (`ZeroParadox/Computability/ChoicePurityInvariant.lean`, its `#print axioms` record).
#check @ZeroParadox.fix_isEmpty_constructive
-- Statement: `fixToCofix` is not surjective.
#check @ZeroParadox.fixToCofix_not_surjective

/-! ### orbits: ℚ₂ norm-one multipliers, the swap chain, balanced Markov starts -/

-- Statement: in ℚ₂, for `‖u‖ = 1` and `x ≠ 0`, the orbit `uⁿ * x` does not converge to 0.
#check @ZeroParadox.unit_orbit_not_tendsto_zero
-- Statement: the swap chain's orbit from `e0vec` converges to no limit.
#check @ZeroParadox.swap_orbit_not_convergent
-- Statement: for `x ≠ 0` and balanced `v₀`, the p-adic orbit stays norm-positive and the
-- `markovStep (1/4)` orbit stays balanced — that one chain, not Markov orbits generally.
#check @ZeroParadox.padic_markov_no_orbit_correspondence

/-! ### the seam and floor: the role is not transported, and no cross-setting map is exhibited -/

-- Statement: the Hilbert floor is a zero object while the p-adic floor admits no initial structure.
#check @ZeroParadox.seam_role_not_transported
-- Statement: no binary cofan of `fD_functor.obj 1` with itself has `fD_functor.obj 0` as a colimit
-- apex.
#check @ZeroParadox.seam_not_mu_colimit_apex
-- Statement: for `constPF Unit` the QPF seam `qpfSeam Unit` is the canonical bijection, no
-- `Fix ≃ Cofix` exists for the recursive `idPF_Coalgebra`, the lattice seam is the identity
-- equivalence, and the `selfApp` fixed points are `{bot}`.
-- Reading: this records that no cross-setting map was EXHIBITED — an open "none given", not a no-go.
-- The `IsEmpty` conjunct above is about `Fix ≃ Cofix`, not about any cross-setting map type.
#check @ZeroParadox.no_cross_setting_map
-- Statement: `(1 : ℕ) ⟶ (0 : ℕ)` is empty.
#check @ZeroParadox.isEmpty_hom_one_to_zero
-- Statement: in a `ZPCategory`, an object not isomorphic to the initial admits no map into it.
-- Reading: this IS the class field AX-G2, a named structural commitment, not a consequence derived
-- from one — the `example` below closes it by `rfl`. Same fence as `unique_fp` below.
#check @ZeroParadox.t3_unreachability
example : @ZeroParadox.t3_unreachability = @ZeroParadox.ZPCategory.ax_g2 := rfl
-- Statement: rose trees over a partially-well-ordered preorder are partially well ordered.
-- Reading: this is the labeled Kruskal tree theorem; attribution in `ZeroParadox/Ordinal/Kruskal.md`.
-- Indexed as a SCOPE FENCE — a well-quasi-order is not a descent to a bottom, so the "canonical
-- floor 0" claim does not reach here.
#check @ZeroParadox.kruskal_is_wqo_not_descent

/-! ### POSITIVE — ⊥ as the fixed point where operation and result coincide -/

-- Statement: a FIELD of the `AbstractSelfApp` class — every `selfApp` fixed point equals `bot`,
-- assumed of the action, not derived.
-- Reading: the framework calls this coincidence of input and output "concurrency".
#check @ZeroParadox.AbstractSelfApp.unique_fp
-- Statement: `bot` is a fixed point of `selfApp`, AND is both below and above every fixed point.
-- Reading: only the GREATEST bound uses `unique_fp`. The least is `bot_le x`, which discards the
-- fixed-point hypothesis entirely — a bare `ZPSemilattice` fact. So the two-sided coincidence is one
-- triviality conjoined with one assumption, not two consequences. Same for the line below.
#check @ZeroParadox.selfApp_fixed_point_is_seam
-- Statement: the same two bounds WITHOUT the existence conjunct — every `selfApp` fixed point is
-- both `≥ bot` and `≤ bot`.
#check @ZeroParadox.selfApp_bot_is_both_extremal
-- Statement: `¬(p ↔ ¬p)` — logical negation has no fixed point.
-- Reading: RE-PROVED here, not imported — `ZeroParadox/Settheory/Wall.lean` gives a three-line term
-- proof. The standard name is Lean core's `iff_not_self`, and the two are the SAME type despite the
-- differing binder display; the equality `example` below settles that. Cite the core lemma and read
-- this one as a local restatement, not a distinct result.
-- The contrast that makes the coincidence above meaningful; the fixed-point-free map (Lawvere).
-- ⚠ Do NOT read it as "involutions have no fixed point" — the negation-on-ℤ `example` below is
-- one that does.
#check @ZeroParadox.negation_no_fixedpoint
-- Binder annotation is not part of a type, so the re-proof and the core lemma are one statement.
example : @ZeroParadox.negation_no_fixedpoint = @iff_not_self := rfl
-- Negation on ℤ carries BOTH conjuncts the ⚠ above needs: it is an involution, and it has a fixed
-- point. Exhibited rather than asserted, so neither half rests on the comment.
example (x : ℤ) : (fun y : ℤ => -y) ((fun y : ℤ => -y) x) = x := neg_neg x
example : (fun x : ℤ => -x) (0 : ℤ) = 0 := rfl

/-! ### POSITIVE — narrow uniqueness and infinite width, paired at ⊥ as a criterion (Reading below) -/

-- Statement: in ℚ₂, `q2SelfMem x` forces `x = 0` — at most one such point. [NARROW]
#check @ZeroParadox.q2_unique_fp
-- Statement: and `0` is one — `q2SelfMem 0`. Existence is this declaration, not the one above.
#check @ZeroParadox.q2_zero_is_fixed
-- Statement: in ℚ₂, the intersection of the nested balls is exactly `{0}`. [NARROW]
#check @ZeroParadox.fB_bottom_is_limit
-- Statement: indexed by `ℤ` (`ballLine`, `ZeroParadox/Valuation/BallLine.lean`), the same balls continue
-- upward and their union is all of ℚ₂.
-- Reading: the other end of that line from `{0}`.
#check @ZeroParadox.iUnion_ballLine
-- Statement: `x ↦ 2 ^ n * x` maps `ballLine 0` bijectively onto `ballLine n`; a scaling, no inversion
-- (`ZeroParadox/Valuation/FullCopy.lean`).
#check @ZeroParadox.ball_copy
-- Statement: in `TopCat`, `{0} ⊆ ℚ₂` with its inclusion cone is a limit of the ball tower `fB_functor`.
#check @ZeroParadox.floorConeIsLimit
-- Statement: that space is also terminal in `TopCat`; the proof uses only that it has one point, not the
-- limit above.
#check @ZeroParadox.padic_bottom_isTerminal
-- Statement: the partial circulation exceeds every bound `M`. [WIDE, infinite measure]
#check @ZeroParadox.t2_diverges
-- Statement: surprisal exceeds every bound `M` — the same shape over a different function; this
-- declaration is literally `l_inf`. [WIDE, measure]
#check @ZeroParadox.info_bottom_diverges
-- Statement: in ℚ₂, for `‖c‖ < 1`, every orbit `cⁿ * x` converges to 0. [WIDE, infinite reach]
#check @ZeroParadox.contraction_orbit_tendsto_zero
-- Reading: narrow and reach hold of the SAME point 0 in ℚ₂ — `q2_unique_fp`'s unique point is
-- `contraction_orbit_tendsto_zero`'s limit. That pairing is the framework's 0=∞ signature. It is a
-- criterion, not a theorem, and the measure aspect lives in a different construction (ZPC), so the
-- three are assembled across carriers rather than proved of one.

-- Statement: `(∀ x, join S x = x) ↔ S = bot` — exactly one element plays the ⊥ role. [NARROW]
#check @ZeroParadox.da2_bottom_characterization
-- Statement: the initial object maps to every object by exactly one morphism. [NARROW]
#check @ZeroParadox.t2_universal_constituent
-- Statement: in any additively-valued ring, `v 0 = ⊤`. [WIDE, measure; subsumes the p-adic case]
-- Reading: CITED, not ZP-proved — the proof body is `v.map_zero`, i.e. Mathlib's
-- `AddValuation.map_zero`. Indexed for the ⊥-reading of `⊤`, not as a result of this framework.
#check @ZeroParadox.addVal_bot
-- Statement: the `cnfToZp2` images of the ω-tower stages below ε₀ converge to ℤ_[2]'s 0. [WIDE, reach]
#check @ZeroParadox.tower_converges_to_zero
-- Statement: read by `q2Val`, those images are ⊤ of `ℕ∞` at stage 0, `n` at stage `n ≥ 1`, and tend
-- to ⊤, which is `q2Val` of ℤ_[2]'s 0 (`q2Val_bot`; `ZeroParadox/Valuation/PolePassage.lean`).
#check @ZeroParadox.arc_q2Val

/-! ### INVERSION — the symmetry linking the narrow and wide poles -/

-- Statement: `(·⁻¹)` maps `{x ≠ 0 ∣ n ≤ v₂ x}` onto `{x ≠ 0 ∣ v₂ x ≤ -n}`.
-- Reading: the inversion symmetry of the tower. ⚠ It is ℤ-valued and carries NO literal 0=∞
-- content — 0 is the excluded centre, and the source file disclaims that reading.
#check @ZeroParadox.inversion_reverses_filtration
-- Statement: on the shells of the ball line, `(·⁻¹)` maps `ballLine n \ ballLine (n + 1)`, the nonzero
-- points of valuation `n`, onto `ballLine (-n) \ ballLine (-n + 1)`.
-- Reading: INVERSION on the ball line; 0 is fixed by inversion in ℚ₂ (`inv_zero`), and the exchange
-- of 0 with ∞ is `rInv` on `Sphere` (`sphere_exchange`), not this map.
#check @ZeroParadox.ballLine_inv_shell
-- Statement: `rInv x ∈ Ninf n` iff `x ∈ ballLine n`, for every `x` of `ℚ_[2]`, 0 included; `Ninf n` is
-- level `n` at ∞ of `Sphere`, the points with `2 ^ n ≤ sNorm`, ∞ included (`ZeroParadox/Valuation/FullCopy.lean`).
#check @ZeroParadox.rInv_mem_Ninf_iff
-- Statement: for rational `x ≠ 0`, the one orbit `2ⁿx` converges to 0 in ℚ₂ AND diverges to ∞ in ℝ.
-- Reading: this is where the literal 0=∞ content lives — one orbit, two place-views.
#check @ZeroParadox.doubling_place_dichotomy
-- Statement: `rInvHomeo` sends `0` to `∞` and `∞` to `0` on `OnePoint ℚ₂`.
#check @ZeroParadox.rInv_swaps
-- Statement: EXCHANGE, with an order: in the order lifted along the extended norm `sNorm`, `0` is
-- least and `∞` greatest, `0 ≠ ∞`, and `rInv` swaps them; two distinct points, not the coincidence.
#check @ZeroParadox.sphere_exchange
-- Statement: `rInv` reverses that order.
#check @ZeroParadox.rInv_reverses
-- Statement: a conjunction whose first component is the DISEQUALITY of the floor pole and the
-- infinity pole; inversion exchanging them, and `Infinite ℚ_[2]`, follow in the same declaration.
-- ⚠ `rInv_swaps` above states two equations and nothing else, so cite THIS one wherever the
-- distinctness is what a sentence leans on.
#check @ZeroParadox.point_and_field_at_the_poles
-- Statement: that inversion is a homeomorphism of the sphere.
#check @ZeroParadox.rInvHomeo
-- Statement: `0` of `ℚ_[2]` and `∞` are distinct, `rInvHomeo` exchanges them, and a property
-- invariant under `rInvHomeo` holds at one iff at the other.
#check @ZeroParadox.rInv_invariant_poles_iff
-- Statement: adjoin a new zero to a commutative semiring `R` and keep the old one; in the wheel of fractions,
-- at the image of a submonoid `S` of `R`, the two and their reciprocals are `ends S (p, b)`,
-- `p` in `Pole`, and the reciprocal swaps `p` and fixes `b`. The four are distinct iff `0` of `R`
-- is not in `S`: `ends_injective` (`ZeroParadox/Algebra/TwoZeros.lean`).
#check @ZeroParadox.TwoZeros.winv_ends
-- Reading: the pole ⊥ = 0 = ∞ is a CHART claim, not a point identity, and `rInv_swaps` above is only
-- its INVERSION witness (two points exchanged, and distinct). The other two witnesses follow.
-- Statement: COINCIDENCE — in any `InfinitudeFloor`, the complexity at the floor is `⊤ : ℕ∞`.
#check @ZeroParadox.infinitude_forces_infinite_complexity
-- Statement: DRIFT — in any `InfinitudeFloorInversion`, the members tend to the floor while their
-- complexities tend to `⊤ : ℕ∞`. It carries no `cx floor = ⊤`, so it is not the coincidence witness.
#check @ZeroParadox.pole_inversion
-- Statement: no continuous path in `Sphere` runs from 0 of `ℚ_[2]` to ∞ of `Sphere`
-- (`ZeroParadox/Valuation/PolePassage.lean`).
-- Reading: CARRIER — `rInv` exchanges those two points (`sphere_exchange`) and no path joins them.
#check @ZeroParadox.no_path_zero_infty
-- Statement: control, on `OnePoint ℝ` ∞ lies in the connected component of 0 of ℝ.
#check @ZeroParadox.real_zero_infty_connected
#check @ZeroParadox.lm_q2_dipole            -- Statement: on `OnePoint ℚ_[2]`, doubling and halving limit motions form a dipole with poles `0` of `ℚ_[2]` and `∞`, two distinct points (`ZeroParadox/Multihomed/LimitMotion.lean` § VI)
#check @ZeroParadox.lm_fieldLine_is_members -- Statement: the doubling orbit of `2` is the member sequence of `q2InfinitudeFloor`, whose floor `0` of `ℚ_[2]` is doubling's limit sink off `∞`, with complexity `⊤` there
#check @ZeroParadox.sVal_rInv -- Statement: on `OnePoint ℚ_[2]`, `sVal (rInv p) = negE (sVal p)` at every point `p`, `0` of `ℚ_[2]` and `∞` included (`ZeroParadox/Valuation/RiemannSphere.lean` § X)
#check @ZeroParadox.q2_zero_min_eq_max -- Statement: `0` of `ℚ_[2]` steps only to itself under doubling and its reverse and has least norm; the field line `2 ^ (n + 1)` tends to it, is never it, and climbs in `cxQ2` through finite values to `cxQ2 0`, their supremum and the greatest value (`ZeroParadox/Multihomed/LimitMotion.lean` § VII)
-- Reading: the min face is the step fixed point (0 of `ℚ_[2]` steps only to itself), not least norm;
-- how least norm and greatest `cxQ2` relate is the `Reading:` on this theorem in
-- `ZeroParadox/Multihomed/LimitMotion.lean` § VII.
-- Statement: in every `InfinitudeFloor`, `cx floor = ⊤` of `ℕ∞`, its code `encENat ⊤` is `[false]`, and
-- for an optimal `U` that code has `plainK` below ⊤ (`ZeroParadox/Valuation/KolmogorovValuation.lean` § V).
#check @ZeroParadox.floor_cx_top_code_finite
-- Reading: at the floor of an `InfinitudeFloor`, ⊤ of `ℕ∞` in the valuation, a constant in description
-- length; reading the two as Tim's "simultaneously minimally and maximally complex" is interpretation.
-- Statement: Mathlib's `IsInitial.op` — the opposite of an initial object is terminal.
-- Reading: CITED, not ZP-proved; attribution is the point. Passing to `Cᵒᵖ` is the categorical face
-- of inversion, swapping the μ-bottom to a terminal object.
#check @CategoryTheory.Limits.IsInitial.op
-- Statement: Mathlib's `IsZero.op` — a zero object `X` of `C` gives a zero object `op X` of `Cᵒᵖ`.
-- Reading: the seam is self-dual under `op`, the fixed centre of the inversion.
#check @CategoryTheory.Limits.IsZero.op
-- Statement: Mathlib's `hasZeroObject_op` — if `C` has a zero object, so does `Cᵒᵖ`.
#check @CategoryTheory.Limits.hasZeroObject_op
-- Reading: PRIOR-ART RECORD, do NOT rebuild. "Order-reversal swaps ⊥ and ⊤" is two Mathlib facts,
-- applied to an order isomorphism `α ≃o βᵒᵈ` into an order dual: `OrderIso.map_bot` sends ⊥ of `α` to
-- ⊤ of `β`, and `OrderIso.map_top` sends ⊤ of `α` to ⊥ of `β` (both below, with the Boolean-algebra
-- complement as the instance). The three inversions share no single buildable type, so their
-- "unification" is a schema, not a theorem.
-- Statement: Mathlib's `OrderIso.map_bot`: for `[LE α]`, `[PartialOrder β]`, `[OrderBot α]` and
-- `[OrderBot β]`, an order isomorphism `α ≃o β` sends ⊥ of `α` to ⊥ of `β`.
#check @OrderIso.map_bot
-- Statement: in a Boolean algebra `α`, `⊥ᶜ = ⊤`, as `OrderIso.map_bot` applied to the order-reversing
-- `OrderIso.compl α : α ≃o αᵒᵈ`.
example {α : Type*} [BooleanAlgebra α] : (⊥ : α)ᶜ = ⊤ :=
  congrArg OrderDual.ofDual ((OrderIso.compl α).map_bot)
-- Statement: Mathlib's `OrderIso.map_top`: an order isomorphism `α ≃o β` between orders with a
-- greatest element sends ⊤ of `α` to ⊤ of `β`.
#check @OrderIso.map_top
-- Statement: the other half, `⊤ᶜ = ⊥`, as `OrderIso.map_top` applied to `OrderIso.compl α`.
example {α : Type*} [BooleanAlgebra α] : (⊤ : α)ᶜ = ⊥ :=
  congrArg OrderDual.ofDual ((OrderIso.compl α).map_top)
-- Statement: Mathlib's `compl_bot`: `⊥ᶜ = ⊤` in any Heyting algebra, the general home of that fact.
#check @compl_bot

/-! ### SELF-REFERENCE — the diagonal fixed point

The cross-field routing, and its Lawvere / Yanofsky attribution, live in
`ZeroParadox/DiagonalFixedPoint.lean`. This section indexes only the ⊥-facing declarations. -/

-- Statement: under `[KleeneStructure]`, any Quine atom `q` satisfies `q = bot`. The statement has no
-- Kleene clause; the quine-atom property is a hypothesis, and what the class supplies is the
-- inherited `AFAStructure.bot_self_mem`.
-- Reading: this theorem does not carry the self-EXECUTING reading; where that reading sits, and what
-- `KleeneStructure` adds, is the `da1_closed_concrete` entry of
-- `ZeroParadox/Computability/ComputationCannotBe.lean` § IV.
#check @ZeroParadox.kleene_quine_is_bot
-- Statement: some code `c` is a computational quine.
#check @ZeroParadox.computational_quine_exists
-- Statement: for a computational quine `c`, `eval c n = eval c (encode c + n)` — the Gödel number is
-- *a* period of the evaluation.
-- Reading: ⚠ not *the* period. It is not shown least, and a constant code is periodic with every
-- period, so this does not tie index to function. A periodicity fact, not a diagonal identity.
#check @ZeroParadox.quine_period_is_goedel
-- Statement: a Kleene-periodic code exists AND a least ordinal with `ω^α = α` exists.
-- Reading: the ordinal conjunct is a least fixed point. The code conjunct is witnessed in the proof
-- by a computational quine (`quine_period_is_goedel`), but as stated every constant code meets it
-- (the `example` below), so the statement carries no diagonal content on the code side. The
-- conjunction is not an identification.
#check @ZeroParadox.both_fixed_points_exist
-- Statement: every constant code `Code.const k` satisfies `both_fixed_points_exist`'s code conjunct.
example (k : ℕ) : ∀ n, Nat.Partrec.Code.eval (Nat.Partrec.Code.const k) n =
    Nat.Partrec.Code.eval (Nat.Partrec.Code.const k) (Encodable.encode (Nat.Partrec.Code.const k) + n) :=
  fun _ => by simp [Nat.Partrec.Code.eval_const]
-- Statement: a finite-dimensional `X : ModuleCat ℂ` with `X ≅ X ⊞ X` is the zero object.
-- Reading: the OTHER sub-sense of self — self-similarity under the biproduct diagonal, as opposed to
-- the Kleene sense of a code applied to its own index.
#check @ZeroParadox.biprod_diagonal_only_zero
-- Statement: the free ℂ-module on ℕ is self-similar under that diagonal — `X ≅ X ⊞ X` — because
-- ℵ₀ + ℵ₀ = ℵ₀. Standard name: the absorbing object that the Eilenberg–Mazur swindle uses.
#check @ZeroParadox.freeNat_biprod_self
-- Statement: and it is not finite over ℂ, so it sits outside the theorem above. The exclusion is
-- proved, not asserted in a docstring.
#check @ZeroParadox.freeNat_not_finite
-- Statement: and it is NOT the zero object. So the finiteness hypothesis carries the theorem rather
-- than decorating it — the counterexample is exhibited, not asserted.
#check @ZeroParadox.freeNat_not_isZero
-- Statement: the seam satisfies `seam ≅ seam ⊞ seam` and is a zero object.
#check @ZeroParadox.seam_is_diagonal_fixpoint
-- Statement: a type `α : Type` (universe 0) is infinite iff it carries a self-map that is one-to-one, not onto, and has
-- exactly one fixed point (`SelfCopyRef`).
#check @ZeroParadox.infinite_iff_exists_selfCopyRef
-- Statement: the same for a type in every universe.
#check @ZeroParadox.infinite_iff_exists_selfCopyRef_univ
-- Statement: `boundaryDouble` on the tree boundary `End` is such a map (`SelfCopyRef boundaryDouble`).
-- That its one fixed point is the all-zeros end `botEnd`, ⊥ of `End` (§ ROLE), is the next two lines.
#check @ZeroParadox.boundaryDouble_selfCopyRef
-- Statement: `boundaryDouble botEnd = botEnd`.
#check @ZeroParadox.boundaryDouble_botEnd
-- Statement: every fixed point of `boundaryDouble` is `botEnd`.
#check @ZeroParadox.boundaryDouble_unique_fp
-- Statement: on a nonempty type, every self-map with a unique fixed point is non-injective
-- iff the type has exactly two points.
#check @ZeroParadox.unique_fp_not_injective_iff
-- Statement: on a `ValBridge` carrier, `scale` (which fixes `bot`) is onto iff the carrier has one point.
#check @ZeroParadox.scale_surjective_iff
-- Statement: `omegaLoop` and `omegaPair` are bisimilar (`Same`), and after deleting self-loops they
-- are not.
#check @ZeroParadox.MemGraph.dropLoops_not_same
-- Statement: keeping only arrows from accessible members preserves `Same`.
#check @ZeroParadox.MemGraph.wfPart_same
-- Statement: and sends `omegaPair` to a graph `Same` as `empty`.
#check @ZeroParadox.MemGraph.wfPart_omegaPair
-- Statement: any membership graph `A` whose one-step wrap (`x ↦ {x}`, `MemGraph.wrap`) is `Same` as
-- `A` is `Same` as `omegaLoop`; no AFA is assumed.
-- Reading: the AFA form is Aczel 1988, p. 19: "AFA implies that there is at most one solution to
-- the equation [x = {x}], namely Ω".
#check @ZeroParadox.MemGraph.same_omegaLoop_of_wrap_same
-- Reading: `omegaLoop` and `omegaPair` draw Ω and `empty` draws ∅. Ω = {Ω} is AFA's Quine atom, the
-- shape the Quine atom (CC-2) gives ⊥ of a `ZPSemilattice`; in the `QuineAtomHost` toy on `Fin 3`
-- (`ZeroParadox/Settheory/QuineHost.lean` § VII) Ω is the toy's `bot`. `dropLoops_not_same` and
-- `wfPart_omegaPair` are about Ω's drawings; `wfPart_same` is the general fact, for any two `Same`
-- graphs, and `same_omegaLoop_of_wrap_same` is about every graph `Same` as its wrap. A declaration
-- linking these drawings to the toy was not located as of 2026-10-21, searched as follows: grep of
-- `ZeroParadox/` for `MemGraph.` and `omegaLoop` (four files, no declaration in them taking both a
-- `MemGraph` and a `QuineAtomHost`) and of `QuineHost.lean` for `MemGraph`, `omegaLoop`, `omegaPair`
-- (no hit).
-- Statement: `Same A omegaLoop` iff every node reached from the root, the root included, has a
-- member (Aczel 1988, Prop. 1.4).
#check @ZeroParadox.MemGraph.same_omegaLoop_iff
-- Statement: CONTROL: `flipLoops`, an involution exchanging no-member and self-only-member nodes,
-- does not preserve `Same`. Reading: INVERSION of ∅ and Ω, defined on drawings, not on sets.
#check @ZeroParadox.MemGraph.flipLoops_not_same
-- Statement: every quiver has exactly one decoration into every `DecorationUniverse U`.
-- Reading: existence and uniqueness for an abstract `U`, not an AFA model (`APG.lean` header).
#check @ZeroParadox.existsUnique_decoration
-- Statement: ONE WAY: a vertex not accessible for `ChildRel` is decorated ⊥ of `U`.
#check @ZeroParadox.decoration_eq_bot_of_not_acc
-- Statement: CONTROL: the fan's root is accessible and still decorated ⊥ of `U` by every decoration.
-- Reading: decorated ⊥ of `U` does not mean non-well-founded; the converse above fails.
#check @ZeroParadox.fan_root_acc_and_eq_bot
-- Reading: a self-referential ⊥ says nothing about what is above it (no `BTree` in `Comb`).
#check @ZeroParadox.comb_quine_and_no_tree
-- Reading: two inside one, everywhere, forces forks; at ⊥ only it holds in every carrier (`poleCellDouble`).
#check @ZeroParadox.square_embed_forces_btree
-- Reading: why the pole ⊥ = 0 = ∞ is a chart claim, not a point identity: ⊥ = ⊤ collapses a bounded order.
#check @ZeroParadox.pole_identity_collapses
-- Reading: the 0 ↔ ∞ exchange is independent of the tree: `Set ℕ` carries both.
#check @ZeroParadox.setNat_exchange_tree
-- Reading: and `Fin 3` carries the exchange without the tree.
#check @ZeroParadox.fin3_exchange_no_tree

/-! ### GENERATION — the floor generates its first step -/

-- Statement: `epsilonZero = nfp (ω^·) 0`, with `0` the ⊥ of `Ordinal` (§ ROLE).
-- Reading: CITED, not ZP-proved — a one-line wrapper on Mathlib's `Ordinal.epsilon_zero_eq_nfp`
-- (`SetTheory/Ordinal/Veblen.lean`). `epsilonZero_le_fixedPoint` and `epsilonZero_eq_iSup` below
-- are wrappers in the same sense.
#check @ZeroParadox.epsilonZero_eq_nfp
-- Statement: `ω^b = b → epsilonZero ≤ b` — ε₀ is below every fixed point of `ω^·`. Wraps Mathlib's
-- `Ordinal.epsilon_zero_le_of_omega0_opow_le`, which assumes the weaker `ω^b ≤ b`.
#check @ZeroParadox.epsilonZero_le_fixedPoint
-- Statement: `ω ^ 0 ≠ 0` — the ⊥ of `Ordinal` is not a fixed point of `ω^·`.
-- Reading: the base is fed in and is not itself a fixed point of the closure it seeds.
#check @ZeroParadox.bot_is_not_a_step
-- Statement: Mathlib's Kleene fixed-point theorem: for ωScott-continuous `f`, `lfp f = ⨆ₙ fⁿ(⊥)`.
-- Reading: CITED prior art for generation, do NOT rebuild. ⚠ `Ordinal` is NOT an instance of it —
-- the theorem needs `[CompleteLattice α]`, which `Ordinal` does not carry. A shared SHAPE across
-- structures, never an instance-of relation. (Monotonicity is NOT the obstruction: `Ordinal →o
-- Ordinal` is inhabited, below.)
#check @fixedPoints.lfp_eq_sSup_iterate
noncomputable example : Ordinal.{0} →o Ordinal.{0} :=
  ⟨fun a => Ordinal.omega0 ^ a, fun _ _ h => Ordinal.opow_le_opow_right Ordinal.omega0_pos h⟩
-- Statement: the ordinal form that does hold — `⨆ n, f^[n] a = nfp f a`.
#check @Ordinal.iSup_iterate_eq_nfp
-- Statement: and ε₀ as that supremum — `epsilonZero = ⨆ n, fundamentalSeq n`.
#check @ZeroParadox.epsilonZero_eq_iSup
-- Reading: generation pairs with the μ side (build up from ⊥) and its dual is reach on the ν side
-- (flow down to ⊥). So generation being absent on the ν-bottoms is the μ/ν fork, not a gap — they
-- carry reach instead.
-- Statement: given a compatible family `f : (n : ℕ) → Fin n → P`, there is a UNIQUE `g : ℕ → P`
-- agreeing with every stage.
-- Reading: that universal property is what makes ℕ the colimit of the `Fin`-chain.
#check @ZeroParadox.node4_generates_nat
-- Reading: Adámek's initial-algebra colimit is not located in Mathlib as of 2026-08-08; what is
-- there is Lambek's lemma, indexed below.
-- Statement: the structure map of an initial algebra is an isomorphism (Lambek).
#check @CategoryTheory.Endofunctor.Algebra.Initial.str_isIso
-- Statement: with initiality as explicit data (`IsInitialAlgebra`), `strInv ≫ I.str = 𝟙`; measured
-- `[propext, Quot.sound]`, where `Algebra.Initial.str_isIso` reports `Classical.choice`.
#check @ZeroParadox.IsInitialAlgebra.strInv_str
-- Statement: and `I.str ≫ strInv = 𝟙`, the other half; measured `[propext, Quot.sound]`.
#check @ZeroParadox.IsInitialAlgebra.str_strInv
-- Statement: the dual for an explicit terminal coalgebra (`IsTerminalCoalgebra`), `T.str ≫ strInv = 𝟙`;
-- measured `[propext, Quot.sound]`.
#check @ZeroParadox.IsTerminalCoalgebra.str_strInv
-- Statement: and `strInv ≫ T.str = 𝟙`; measured `[propext, Quot.sound]`.
#check @ZeroParadox.IsTerminalCoalgebra.strInv_str

/-! ### DYNAMICS — how ⊥ is approached and departed -/

-- Statement: `c₀ ≠ c₁`, `c₁ ≠ c₀`, and `join c₀ c₁ = c₁`.
-- Reading: the state advance off `c₀`, ⊥ of `MachinePhase`. The statement constrains the SHAPE of a
-- transition, not that one occurs (`tsnap_holds_but_nothing_moves`, `ZeroParadox/Order/SnapCannotBe.lean`).
#check @ZeroParadox.t_snap_derived
-- Statement: for `x ≼ y` with `x ≠ y`, no join returns `y` to `x`.
-- Reading: a GENERIC semilattice no-return lemma. It mentions neither ⊥ nor the snap; the snap
-- instantiates it. The irreversibility reading is the application, not the statement.
#check @ZeroParadox.t_snap_irreversible
-- Statement: for `0 < n`, `fC_functor.obj n ⟶ fC_functor.obj 0` is empty.
#check @ZeroParadox.fC_no_return
-- Statement: the predecessor orbit from any `n` reaches ℕ's 0 in finitely many steps. [μ]
#check @ZeroParadox.pred_orbit_reaches_floor
-- Statement: the doubling orbit converges to ℚ₂'s 0 in the 2-adic metric. [ν]
#check @ZeroParadox.doubling_orbit_tendsto_zero
-- Statement: for `X` not isomorphic to the initial, and given `⊥ ⟶ X`, the hom `X ⟶ ⊥` is still
-- empty.
-- Reading: a one-line consequence of `t3_unreachability` — the same no-incoming fact under the
-- irreversibility reading rather than the unreachability one. Not new content. ⚠ NOT definitionally
-- equal: `t4` carries an extra unused `⊥ ⟶ X` binder, so `@t4 = @t3 := rfl` does not typecheck.
#check @ZeroParadox.t4_chains_forward_only
-- Statement: the relaxation operator of `fullMix` is not injective.
-- Reading: information is lost, so the relaxation cannot be reversed. ⚠ FENCE: a fact about `fullMix`,
-- not about every chain.
#check @ZeroParadox.fullMix_not_injective
-- Statement: an eigenmode with `|λ| < 1` has `‖(T f)^[m] v‖ → 0`.
#check @ZeroParadox.tendsto_norm_iterate_zero
-- Statement: for `α ≥ 0`, `n ≥ 1` and a primitive character `φ` of `ZMod (p ^ n)`, `vladimirov α` sends
-- the trivial character `paChar n 0` to `0` and `paChar n φ` to `vladLam p α n` times itself, pointwise
-- on ℤ_[p], and `1 ≤ vladLam p α n` (`ZeroParadox/Valuation/PadicStillPoint.lean` § V).
#check @ZeroParadox.vladimirov_gap
-- Statement: for `α ≥ 0`, `vladLam p α n` tends to `∞` as `n → ∞`.
#check @ZeroParadox.vladLam_tendsto_atTop
-- Statement: CONTROL, for `n ≥ 1`, `vladLam p (-1) n = 1`.
#check @ZeroParadox.vladLam_neg_one
-- Statement: CONTROL, for `α < 0`, `vladLam p α` is bounded above.
#check @ZeroParadox.vladLam_bounded_of_neg
-- Reading: eigen-equations on characters only; completeness of the characters in `L²(ℤ_p)` is not
-- claimed here (§ V header of `ZeroParadox/Valuation/PadicStillPoint.lean`).
-- Statement: for primitive `φ`, `paChar n φ` integrates over `{‖z‖ ≤ p^(-j)}` to `p^(-j)` if `n ≤ j`,
-- else to `0` (`ZeroParadox/Valuation/PadicBallWave.lean`).
#check @ZeroParadox.paChar_ball_integral_tradeoff
-- Statement: every `χ : AddChar ℤ_[p] ℂ` integrates over `{‖z‖ ≤ p^(-j)}` to `p^(-j)` if `χ = 1` there,
-- else to `0`; no continuity, no primitivity (`ZeroParadox/Valuation/PadicBallWave.lean`).
#check @ZeroParadox.addChar_ball_integral
-- Statement: for every `φ`, the same integral of `paChar n φ` is `p^(-j)` if `charLevel n φ ≤ j`, else `0`.
#check @ZeroParadox.paChar_ball_integral_level
-- Statement: every continuous `χ : AddChar ℤ_[p] ℂ` is `paChar j φ` for some `j` and `φ`.
#check @ZeroParadox.continuous_addChar_eq_paChar
-- Statement: on `paCharHom n φ`, the level of a continuous character equals `charLevel n φ`.
#check @ZeroParadox.contLevel_paCharHom
-- Statement: for primitive `φ`, `j < n` and any centre `a`, `vladimirov α` sends `paChar n φ` restricted
-- to `nodeBall j a` to the level-`n` eigenvalue `vladLam p α n` times itself, pointwise on ℤ_[p]
-- (`ZeroParadox/Valuation/PadicWavelet.lean`).
#check @ZeroParadox.vladimirov_kozWavelet
-- Statement: an isometry `T` of ℤ_[p] is measure-preserving for `haarZp`
-- (`ZeroParadox/Valuation/PadicKoopmanVladimirov.lean`).
#check @ZeroParadox.isometry_measurePreserving
-- Statement: for every isometry `T` of ℤ_[p], `vladimirov α (f ∘ T) = (vladimirov α f) ∘ T` as
-- functions.
#check @ZeroParadox.vladimirov_isometry_commute

/-! ### ⊥ of `End` — one tape read as depth and as width, and the one-way flow -/

-- Statement: the covers of ⊥ of `End` in ZP-A's order are exactly the unit vectors `unitEnd k`.
#check @ZeroParadox.covers_bot_iff
-- Statement: every neighbourhood `U ∈ 𝓝 botEnd` holds infinitely many covers of ⊥ of `End`.
-- Reading: infinitely many first steps at every scale, not one first step.
#check @ZeroParadox.nhds_botEnd_covers_infinite
-- Statement: fixed points of `boundaryDouble` are `{botEnd}`; its ranges nest, meet in `{botEnd}`.
-- Statement: and the covers are its orbit from `unitEnd 0`, the `k`-th in range `k`, not `k + 1`.
-- Reading: CONCURRENT, not alternatives: one map gives the nested depth and the width at once.
#check @ZeroParadox.cells_concurrent
-- Statement: ⊥ the glb of non-⊥ members (`hglb`) and `BotHasFirstStep L` give a non-linear order.
-- Reading: the glb condition and a first step together force branching; each alone has a linear
-- control. `End`'s depth meets the glb condition (`end_glb_unitEnd`), and so does a finite carrier
-- (`diamond_meets_hglb`), so depth is sufficient for it, not required.
#check @ZeroParadox.branching_forced
-- Statement: CONTROL, finite `Bool × Bool` meets `hmem`, `hglb` and `BotHasFirstStep`, and embeds
-- neither `End` nor the binary tree `BTree`.
#check @ZeroParadox.diamond_meets_hglb
-- Statement: no order embedding `End ↪o Comb`, where ⊥ of `Comb` is the glb of non-⊥ members
-- (`comb_depth`) with a first step, infinitely many atoms and `IsStronglyAtomic`.
-- Reading: infinitely many first steps and depth do not force forks above ⊥.
#check @ZeroParadox.comb_no_End
-- Statement: an independent `a : ℕ → L` gives `BTree ↪o L` with root at ⊥ of `L`; one way, one
-- direction of Chakir–Pouzet, arXiv:0812.2300, Thm 1.4.
-- Reading: self-similarity is a hypothesis, not a consequence of the glb, first-step and atom
-- hypotheses at ⊥, or of strong atomicity of the whole order, all of which `Comb` meets.
#check @ZeroParadox.btree_embeds_of_independent
-- Statement: in ZP-A's order, depth at every element and `IsStronglyAtomic` give `BTree ↪o L` with
-- root at ⊥ of `L`; one way, `End` embeds the tree and fails depth at its top (`end_top_no_depth`).
-- Reading: a pole within every pole (depth at every point), with strong atomicity, forces forks
-- everywhere, one way; depth only at ⊥ does not (`comb_no_End`).
#check @ZeroParadox.zp_btree_embeds_of_hereditary_depth
-- Statement: `d (boundaryDouble x) = d x + 1` and `d = 0` where `x 0 ≠ 0` force `d = endVal`.
#check @ZeroParadox.depth_forced_everywhere
-- Statement: `endVal x = waitENat (det (tapeIso x))`, the first `true` on the digit tape, in `ℕ∞`.
-- Reading: depth and width are one tape read two ways, not two separate facts.
#check @ZeroParadox.endVal_eq_wait
-- Statement: `padicEndHomeo (2 * x) = boundaryDouble (padicEndHomeo x)`, for the homeomorphism
-- `padicEndHomeo : ℤ_[2] ≃ₜ End` (`ZeroParadox/Valuation/DepthIsWait.lean`).
#check @ZeroParadox.padicEndHomeo_semiconj
-- Statement: `endVal (padicEndHomeo x) = q2Val x`.
#check @ZeroParadox.endVal_padicEndHomeo
-- Statement: the Haar mass of `padicTape ⁻¹' {w | det w = ofNat n}` in ℤ_[2] equals the `trials 2⁻¹`
-- mass of `{w | det w = ofNat n}` (`ZeroParadox/Information/PoleWithinEnsemble.lean`).
#check @ZeroParadox.haarZp_padicTape_det_eq_trials
-- Statement: `padicTape` carries `haarZp` on ℤ_[2] to `fairTape` (same file, § XI).
#check @ZeroParadox.padicTape_measurePreserving
-- Statement: under `haarZp` on ℤ_[2] the `±1` digit functions `x ↦ sgnCoord i (padicTape x)` are
-- orthonormal (`ZeroParadox/Information/FairCoinLadder.lean` § E).
#check @ZeroParadox.padic_sgnDigit_orthonormal
-- Statement: under `haarZp` on ℤ_[2] the Walsh products `x ↦ walsh S (padicTape x)`, `S` a finite set
-- of digits, are orthonormal (`ZeroParadox/Information/WalshCoin.lean`).
#check @ZeroParadox.padic_walsh_orthonormal
-- Statement: every real function of the depth-`n` residue `toZModPow n x` is a combination of the `2 ^ n`
-- Walsh products over digits below `n`, as functions on ℤ_[2] (same file, § F).
#check @ZeroParadox.exists_walsh_expansion
-- Statement: `walsh S ∘ padicTape` is constant on every depth-`n` cell of ℤ_[2] iff `S ⊆ range n`
-- (same file, § G).
#check @ZeroParadox.walsh_padicTape_cell_iff
-- Statement: the coordinate of `f` at `T` in `walshCellBasis n` is the `haarZp` integral of
-- `f (toZModPow n x) * walsh T (padicTape x)` (same file, § G).
#check @ZeroParadox.walshCellBasis_repr_eq_integral
-- Statement: for any measure `μ` on ℤ_[2], the same coordinate formula with `μ` in place of `haarZp`
-- holds for every `f` and `T` iff the Walsh products over digits below `n` are orthonormal under `μ`
-- (same file, § G).
#check @ZeroParadox.walshCellBasis_repr_eq_integral_iff_orthonormal
-- Statement: for any measure `μ` on ℤ_[2], the same coordinate formula holds iff
-- `∫ f (toZModPow n x) ∂μ = ∫ f (toZModPow n x) ∂haarZp` for every `f : ZMod (2 ^ n) → ℝ`
-- (same file, § G).
#check @ZeroParadox.walshCellBasis_repr_eq_integral_iff_integral_comp_toZModPow_eq
-- Statement: for `S ⊆ range n`, `walsh S (wordTape w)` is `levelEquiv n` of the pure tensor with
-- `levelSign` at the levels in `S`, `levelOne` elsewhere (`ZeroParadox/Information/WalshTensor.lean`).
#check @ZeroParadox.walsh_eq_levelEquiv_tprod
-- Statement: the `(w, p)` entry of `levelHadamard n`, read through `levelEquiv n`, is
-- `∏ i, hadamardPM (w i) (p i)` (same file).
#check @ZeroParadox.levelHadamard_matrix
-- Statement: `walshCellBasis n S (wordResidue n w)` is `levelEquiv n` of the pure tensor with
-- `levelSign` at the levels in `S`, `levelOne` elsewhere (same file).
#check @ZeroParadox.walshCellBasis_wordResidue
-- Statement: CONTROL: `bellIndicator`, the indicator of `{00, 11}` at depth `2`, is not `levelEquiv 2`
-- of any pure tensor (same file).
#check @ZeroParadox.bellIndicator_not_pure
-- Statement: `walsh S (wordTape (levelFlip T w)) = (-1) ^ |S ∩ T| * walsh S (wordTape w)` (same file, § E).
#check @ZeroParadox.walsh_wordTape_levelFlip
-- Statement: a real function on depth-`n` words that is an eigenvector of every single-level flip is a
-- scalar multiple of a Walsh product (same file, § E).
#check @ZeroParadox.eq_smul_walsh_of_levelFlip_eigen
-- Statement: pulling back along `levelFlip T` is `PiTensorProduct.map` of `swapLin` at the levels in `T`
-- and the identity elsewhere (same file, § E).
#check @ZeroParadox.levelFlip_pullback_eq_map
-- Statement: pulling back along the vertex flip `vertexFlipAt0` is not `PiTensorProduct.map` of any
-- family of linear maps (same file, § E).
#check @ZeroParadox.vertexFlipAt0_not_map
-- Statement: flipping every letter sends `wordResidue n w` to `-1 - wordResidue n w` (same file, § E).
#check @ZeroParadox.wordResidue_flipAll
-- Statement: a bijection of depth-`n` words acts factorwise (its pullback is `PiTensorProduct.map` of
-- a family of linear maps) iff it is a level flip (same file, § F).
#check @ZeroParadox.actsFactorwise_iff_levelFlip_of_bijective
-- Statement: a tree automorphism of the depth-`n` words acts factorwise iff it is a level flip (same
-- file, § F).
#check @ZeroParadox.IsTreeAut.actsFactorwise_iff
-- Statement: in a star-ordered `ℝ`-algebra, a CHSH tuple whose `A` pair or `B` pair commutes has CHSH
-- combination `≤ 2` (`ZeroParadox/State/QubitCHSH.lean`, § I-b).
#check @ZeroParadox.chsh_le_two_of_comm
-- Statement: a CHSH combination not `≤ 2` forces both pairs to fail to commute (same file, § I-b).
#check @ZeroParadox.not_comm_of_chsh_not_le_two
-- Statement: for a unit `v` and diagonal `±1` observables, the CHSH quadratic form at `v` is the integral
-- of the pointwise CHSH combination under the Born weights `bornPMF v` (same file, § I-b).
#check @ZeroParadox.diagonal_chsh_eq_integral
-- Statement: `zxOp`, the CHSH combination of `pauliZR` and `pauliXR = hadamard pauliZR hadamard` on each
-- letter, is not `≤ 2` (`ZeroParadox/Information/WalshTensor.lean`, § G).
#check @ZeroParadox.zxOp_not_le_two
-- Statement: each word indicator against each column of `hadN n` has squared inner product `1` against
-- column squared norm `2 ^ n` (mutually unbiased bases; same file, § H).
#check @ZeroParadox.word_walsh_unbiased
-- Statement: for `f ≠ 0`, `2 ^ n ≤` the support size of `f` times that of `hadN n *ᵥ f` (Donoho–Stark;
-- same file, § H).
#check @ZeroParadox.walsh_uncertainty
-- Statement: every graph automorphism of `tree` fixes `root` (`ZeroParadox/Valuation/PadicTree.lean`).
#check @ZeroParadox.treeIso_fixes_root
-- Statement: `tree` embeds in a tree in which every vertex has exactly three neighbours, the tree of
-- closed balls of `ℚ_[2]` (`ZeroParadox/Valuation/BallTree.lean`, § IV; `EmbedsInThreeRegularTree`).
#check @ZeroParadox.BallTree.embedsInThreeRegularTree
-- Statement: `z ↦ 2 z` sends `ball 0 0`, the image of `root`, to `ball 1 0 ≠ ball 0 0` (same file, § VI).
#check @ZeroParadox.BallTree.scale_moves_root
-- Statement: `z ↦ -1 - z` fixes `ball 0 0` and exchanges `ball 1 0` and `ball 1 1` (same file, § VII).
#check @ZeroParadox.BallTree.comp_fixes_root_swaps
-- Statement: every vertex of `BTgraph` has neighbour set in bijection with the projective line over
-- the field with two elements (same file, § X).
#check @ZeroParadox.BallTree.neighborSet_equiv_projLine
-- Statement: CONTROL: in the rooted `tree`, `root` has two neighbours (same file, § X).
#check @ZeroParadox.BallTree.tree_root_nbrs_equiv
-- Statement: automorphisms fixing `ball 0 0` realize all six permutations of its three neighbours
-- (same file, § XII).
#check @ZeroParadox.BallTree.stabiliser_acts_fully
-- Statement: CONTROL: every automorphism of `tree` is an involution on `root`'s neighbours (§ XII).
#check @ZeroParadox.BallTree.tree_root_nbr_involutive
-- Statement: each vertex of `BTgraph` has exactly one neighbour containing it (same file, § XV).
#check @ZeroParadox.BallTree.parent_unique
-- Statement: inversion does not commute with that parent map at `ball 0 0` (same file, § XV).
#check @ZeroParadox.BallTree.invIso_breaks_parent
-- Statement: `ball n a` and `ball (n + m) a` are at distance `m.natAbs` (same file, § XVI; the lower
-- bound is `level_diff_le_dist`, from `level_diff_le_length`; the upper is the walk `upWalk`).
#check @ZeroParadox.BallTree.dist_ball_ball
-- Statement: for `‖c‖ = 2 ^ (-m)`, `z ↦ c z` moves every vertex at least `m.natAbs` and moves each
-- `ball n 0` exactly that far, to `ball (n + m) 0` (same file, § XVI; `level_aff`).
#check @ZeroParadox.BallTree.aff_translation_length
-- Statement: for `‖c‖ = 2 ^ (-m)`, `z ↦ c z + b` fixes some vertex iff `m = 0` (same file, § XVI).
#check @ZeroParadox.BallTree.aff_fixes_vertex_iff
-- Statement: `z ↦ z + d` fixes `ball k 0` iff `‖d‖ ≤ 2 ^ (-k)` (same file, § XVI).
#check @ZeroParadox.BallTree.shift_fixes_axis_iff
-- Statement: for `c ≠ 0`, `x ↦ c x` maps `ballLine n` onto `ballLine (n + c.valuation)`
-- (`ZeroParadox/Valuation/BallLine.lean` § VI).
#check @ZeroParadox.mul_image_ballLine
-- Statement: `x ↦ x + d` maps `ballLine n` onto itself iff `d ∈ ballLine n` (same § VI); the ℝ control,
-- a nonzero translation moving every closed ball about 0 of ℝ, is in `ZeroParadox/Valuation/RiemannSphere.lean` § XI.
#check @ZeroParadox.add_image_ballLine_iff
-- Statement: ⊥ of `End` goes to ⊥ of `ℕ → Bool`, waiting time ⊤ of `NInf`, depth ⊤ of `ℕ∞`.
-- Statement: ⊤ of `End` goes to ⊤ of `ℕ → Bool`, waiting time ⊥ of `NInf`, depth `0`.
#check @ZeroParadox.depth_wait_poles
-- Statement: the digit-tape run of `x` never halts iff `x = botEnd` iff `endVal x = ⊤`.
-- Reading: COINCIDENCE: never halting and infinite depth are one point, ⊥ of `End`.
#check @ZeroParadox.endVal_not_terminates_iff
-- Statement: every `boundaryDouble`-orbit tends to `botEnd`; only `botEnd` has an infinite backward one.
-- Reading: forward-attracting AND backward-repelling, one map.
#check @ZeroParadox.one_way_flow
-- Statement: for `x ≠ botEnd`, no iterate `boundaryDouble^[n] x` is `botEnd`.
-- Reading: with `one_way_flow`, ⊥ of `End` is reached in the limit, never at a finite step.
#check @ZeroParadox.iterate_boundaryDouble_ne_bot
-- Statement: for `x ≠ botEnd`, the `endVal x`-th undo-step `(shiftEnd 1)^[m] x` has no preimage.
#check @ZeroParadox.backward_orbit_exits
-- Statement: every fixed point of `localPush v` is `localBotEnd v`.
#check @ZeroParadox.localPush_unique_fp
-- Statement: there are infinitely many distinct local floors `localBotEnd v`.
-- Reading: ⊥ of `End` is one local floor among infinitely many, not the only one.
#check @ZeroParadox.localFloors_infinite
-- Reading: the ordinal chart has the same shape with a finite reach: under `log ω`, 0, ⊥ of
-- `Ordinal`, and each epsilon number absorb their cell at a finite step (`basin_iff`,
-- `cell_unique_fixed`, `ZeroParadox/Ordinal/CnfLogFibres.lean` § V), where ⊥ of `End` is reached
-- only in the limit (`iterate_boundaryDouble_ne_bot`). A Reading only; no theorem links the carriers.
-- Statement: every tower member is a local floor: `localMember v n = localBotEnd (v ++ 0ⁿ ++ [1])`.
#check @ZeroParadox.localMember_is_floor
-- Statement: no order isomorphism `End ≃o (ℕ → Fin 3)`.
-- Reading: digit width is an order invariant, not a choice of presentation.
#check @ZeroParadox.no_orderIso_end_fin3
-- Statement: along an order isomorphism, the least elements have covers of the same cardinality.
-- Reading: INVARIANT: the cover count of a least element, not a choice of presentation.
#check @ZeroParadox.coversOf_least_card
-- Statement: ⊥ of `End` has infinitely many covers, the `unitEnd k`.
#check @ZeroParadox.end_coversOf_infinite
-- Statement: along an order isomorphism, the least element of one side has infinitely many covers iff
-- the least element of the other does; both directions.
#check @ZeroParadox.coversOf_least_infinite
-- Statement: for every node `v`, `prependEnd v` is injective and carries `boundaryFloor []` into
-- `boundaryFloor v`, floor to floor, member `n` to member `n`, with `localCx v (prependEnd v y)` equal
-- to `localCx [] y` (`ZeroParadox/Valuation/LocalFloor.lean`); not onto (CONTROL `example` there).
#check @ZeroParadox.boundaryFloor_transport
-- Statement: `localCx v (prependEnd v y) = endVal y`, the one-line core of `boundaryFloor_transport`.
#check @ZeroParadox.localCx_prependEnd
-- Statement: the `InfinitudeFloorInversion End`: floor `botEnd`, members `unitEnd k`, `cx := endVal`.
-- Reading: CARRIER for `pole_inversion` (§ INVERSION) at ⊥ of `End`.
#check @ZeroParadox.cellsFloorInversion
-- Statement: the subtape of `localBotEnd v` after `v` is ⊥ of `ℕ → Bool`, with `det` ⊤ of `NInf`.
#check @ZeroParadox.localFloor_subtape_pole_limit
-- Statement: for `v = u ++ [1]`, that subtape wait is ⊤ of `NInf` and the whole tape's run halts.
-- Reading: CARRIER: the local floor is the never-firing pole of its subtape and a firing tape
-- globally; chart-relative, not a point identity.
#check @ZeroParadox.localFloor_two_charts_limit
-- Statement: `towerTape v` packs the `localPush v`-orbit of a seed into one end, a closed embedding.
#check @ZeroParadox.towerTape_isClosedEmbedding
-- Statement: the orbit of `localMember v 0` tends to `localBotEnd v`; `localCx` is `n` at step `n`,
-- ⊤ of `ℕ∞` at the floor. Limit form: `tower_pole_within_pole_limit`.
-- Reading: a pole within a pole; no identity of ⊥ of a `ZPSemilattice` with any tape is stated.
#check @ZeroParadox.tower_pole_within_pole
-- Statement: a tape `ℕ → Bool` has a first `true` iff it is not ⊥ of `ℕ → Bool`; both directions.
-- Reading: the start bit (Tim, 2026-11-15, magic bytes; `ZeroParadox/Information/StartBit.lean`).
#check @ZeroParadox.exists_startBit_iff
-- Statement: a tape has a last `true` iff it is not ⊥ of `ℕ → Bool` and is eventually `false`.
-- Reading: the end bit.
#check @ZeroParadox.exists_lastBit_iff
-- Statement: the eventually-`false` tapes are `⋃ k, shiftTape k ⁻¹' {⊥}`, ⊥ of `ℕ → Bool`.
#check @ZeroParadox.eventuallyFalse_eq_iUnion_shift
-- Statement: they are the local floors `localBotEnd v` read through `tapeIso`; the subtape of each
-- after `v` is ⊥ of `ℕ → Bool` (`localFloor_subtape_pole_limit`, above).
-- Reading: returning to a floor is one set.
#check @ZeroParadox.eventuallyFalse_eq_range_localFloor
-- Statement: that set is countable.
#check @ZeroParadox.eventuallyFalse_countable
-- Statement: if `0 < p ≤ 1`, that set is `trials p hp`-null.
#check @ZeroParadox.trials_eventuallyFalse_null
-- Statement: CONTROL, at `p = 0` that set has `trials 0 hp` measure one.
#check @ZeroParadox.trials_zero_eventuallyFalse
-- Statement: under a per-stage coin `q` with `Summable q`, that set has measure one (first
-- Borel-Cantelli); a constant coin is `trials` (`fadingTrials_const`).
#check @ZeroParadox.fadingTrials_eventuallyFalse
-- Statement: null under every constant coin `0 < p ≤ 1`, measure one under every summable coin.
-- Reading: CARRIER, returning to a floor as a family indexed by the coin, never a union.
#check @ZeroParadox.returning_two_charts
-- Statement: under the shift, ⊥ of `ℕ → Bool` steps to itself only; in the reversed motion it does not.
#check @ZeroParadox.ForgetConfirm.shift_bot_selfOnly_not_reverse
-- Statement: under the shift the tapes that step to themselves only are ⊥ and ⊤ of `ℕ → Bool`.
#check @ZeroParadox.ForgetConfirm.shift_selfOnlyAt_iff
-- Statement: the complement map is an isomorphism of the shift's motion with itself; it exchanges those two (the `example`
-- after it).
#check @ZeroParadox.ForgetConfirm.complementIso
-- Statement: in a partial order, a least point is reached only from itself under a map iff it is fixed and the
-- map never lands on it from off it.
#check @ZeroParadox.floor_reachedOnlyFromItself_iff
-- Statement: in a product of nontrivial types, agreeing with a point `c` on `S` implies being `c` iff `S` is every
-- coordinate; at ⊥ of `ℕ → Bool`, `false` at every position of `S` confirms that tape iff `S` is every position.
#check @ZeroParadox.ForgetConfirm.agree_on_imp_eq_iff
-- Statement: with no condition on the types: iff every factor outside `S` has at most one element.
#check @ZeroParadox.ForgetConfirm.agree_on_imp_eq_iff_subsingleton

/-! ### The infinitude in two charts: content and self -/

-- Reading: COINCIDENCE, two charts of one tape; the entries below, the Reading at the end.
-- Statement: Mathlib's `sub_self`: in any additive group, `x - x = 0`.
#check @sub_self
-- Statement: in ℤ_[2], every `x` has self-difference ℤ_[2]'s 0, and that 0 has additive valuation ⊤
-- under the 2-adic multiplicity valuation `AddValuation ℤ_[2] ℕ∞` (`addVal_bot`, § POSITIVE).
example (x : ℤ_[2]) : x - x = 0 ∧ multiplicity_addValuation PadicInt.prime_p (x - x) = ⊤ :=
  ⟨sub_self x, by rw [sub_self]; exact ZeroParadox.addVal_bot _⟩
-- Statement: Mathlib's `dist_eq_norm`: in a seminormed additive commutative group,
-- `dist a b = ‖a - b‖`, so every comparison of two points is the norm of their difference, measured
-- from 0.
#check @dist_eq_norm
-- Statement: a tape `ℕ → Bool` is disjunctive when every finite word occurs in it infinitely often.
#check @ZeroParadox.Disjunctive
-- Statement: control, the all-false tape is not disjunctive.
#check @ZeroParadox.allFalse_not_disjunctive
-- Statement: a tape equal to its own shift by some `a > 0` is not disjunctive.
#check @ZeroParadox.not_disjunctive_of_periodic
-- Statement: in `ℕ → Bool` under the pointwise order, ⊥ is the all-false tape.
example : (⊥ : ℕ → Bool) = fun _ => false := rfl
-- Statement: reading a tape as the set of positions holding `true`, `t ⁻¹' {true}`, sends `≤` to
-- `⊆`, is one-to-one, and sends a tape to `∅` iff it is ⊥ of `ℕ → Bool`.
example : (∀ a b : ℕ → Bool, a ≤ b → a ⁻¹' {true} ⊆ b ⁻¹' {true}) ∧
    Function.Injective (fun t : ℕ → Bool => t ⁻¹' {true}) ∧
    ∀ t : ℕ → Bool, t ⁻¹' {true} = ∅ ↔ t = ⊥ := by
  refine ⟨fun a b h n (hn : a n = true) => show b n = true from Bool.le_iff_imp.mp (h n) hn,
    fun a b h => funext fun n => ?_, fun t => ⟨fun h => funext fun n => ?_, ?_⟩⟩
  · have := congrArg (n ∈ ·) h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_iff_iff] at this
    revert this; cases a n <;> cases b n <;> decide
  · have : n ∉ t ⁻¹' {true} := h ▸ Set.notMem_empty n
    cases ht : t n
    · rfl
    · exact absurd ht this
  · rintro rfl; exact Set.eq_empty_of_forall_notMem fun n h => Bool.false_ne_true h
-- Statement: some order embedding of `ℕ → Bool` into `Set ℕ` exists; the type names no map (the
-- term is built from the preimage map above, which therefore also reflects `⊆` to `≤`).
example : (ℕ → Bool) ↪o Set ℕ :=
  OrderEmbedding.ofMapLEIff (fun t : ℕ → Bool => t ⁻¹' {true}) fun a b =>
    ⟨fun h _ => Bool.le_iff_imp.mpr fun hn => h hn,
      fun h n (hn : a n = true) => show b n = true from Bool.le_iff_imp.mp (h n) hn⟩
-- Statement: Mathlib's `Set.preimage_boolIndicator_true`, the inverse direction: the tape
-- `s.boolIndicator` read back this way is `s`.
#check @Set.preimage_boolIndicator_true
-- Statement: Mathlib neighbour: a bounded simple order with decidable equality is
-- order-isomorphic to `Bool`.
#check @IsSimpleOrder.orderIsoBool
-- Statement: Mathlib neighbour: a complete atomic Boolean algebra is order-isomorphic to the sets
-- of its atoms.
#check @CompleteAtomicBooleanAlgebra.toSetOfIsAtom
-- Statement: under pointwise exclusive-or, every tape's self-difference is the all-false tape, so
-- a tape read against itself is never disjunctive.
example (x : ℕ → Bool) : (fun n => xor (x n) (x n)) = (fun _ => false) ∧
    ¬ ZeroParadox.Disjunctive (fun n => xor (x n) (x n)) := by
  have h : (fun n => xor (x n) (x n)) = (fun _ => false) := funext fun n => Bool.xor_self (x n)
  exact ⟨h, h ▸ ZeroParadox.allFalse_not_disjunctive⟩
-- Statement: read against the all-false tape, a tape is itself, so `champ` read that way is
-- disjunctive.
example : ZeroParadox.Disjunctive (fun n => xor (ZeroParadox.champ n) false) := by
  simpa only [Bool.xor_false] using ZeroParadox.champ_disjunctive
-- Reading: COINCIDENCE, Tim's reading: one tape, two charts, neither denied. Content chart: read
-- against the reference all-false tape, ⊥ of `ℕ → Bool`, a tape is itself, and a disjunctive one
-- carries every code word (`code_occurs_of_disjunctive`). Self chart: read against itself it is that
-- all-false tape; in ℤ_[2] the self-difference is ℤ_[2]'s 0, of additive valuation ⊤ (the same point
-- read in ℚ_[2] is the floor of `q2InfinitudeFloor`, `cx = ⊤` there by
-- `infinitude_forces_infinite_complexity`, `ZeroParadox/Valuation/InfinitudeFloor.lean`).
-- Reading: CHART claim, not a point identity. Tim, 2026-11-12: "simultaneously minimally and maximally
-- complex". Witnesses, each a theorem in its own carrier: `q2_zero_min_eq_max`
-- (`ZeroParadox/Multihomed/LimitMotion.lean` § VII), the asymptote: 0 of `ℚ_[2]` steps only to itself
-- under doubling, and `cxQ2` at it is the supremum of the finite values along the field line
-- `2 ^ (n + 1)`, which tends to it and never reaches it, and along every approach
-- (`cx_zero_eq_iSup_of_tendsto`); `tape_totality_two_faces` (next section), minimal as the law, maximal
-- as almost every member, ⊥ of `ℕ → Bool` a non-random limit of them. `z2_two_views` (§ ROLE), ℤ_[2]'s
-- 0 least in the norm preorder and greatest in the `q2Val` preorder, is one order read backwards, a
-- change of coordinates, not two characterizations in the sense of `epsilon0_min_eq_max`. Reading
-- least as minimally complex is interpretation. Across every chart at once is Tim's commitment, and
-- so is either face for ⊥ of a `ZPSemilattice`, whose class defines no complexity; no equation with
-- any one tape is stated, and disjunctive is the weaker, proved property
-- (`ZeroParadox/Information/Disjunctive.lean`).

/-! ### One ensemble, two faces: the law and its members -/

-- Statement: one ensemble, `fairTape`: exactly one coin attains binary entropy `log 2` (that `log 2`
-- bounds it everywhere is `law_two_faces` below, not this theorem; its `trials` is
-- `fairTape`, `trials_eq_fairTape_of_maxEntropy`, not a conjunct); for each prefix-free decoder `D`,
-- almost every tape is incompressible for `D`; ⊥ of `ℕ → Bool` is not Martin-Löf random for it and
-- is in the closure of its random firing tapes.
#check @ZeroParadox.tape_totality_two_faces
-- Statement: CONTROL, a two-element set holding ⊥ of `ℕ → Bool` and a random tape is `fairTape`-null
-- (`fairTape_singleton_null`).
-- Reading: CARRIER, the two-element null set above is not the content of the reading below.
#check @ZeroParadox.both_faces_in_null_set
-- Reading: COINCIDENCE, in the tape chart: minimal as the law (one condition), maximal as almost every
-- member, the all-false tape inside as a limit. Tim, 2026-11-15: "Could we restate bottom as being both
-- minimal and maximal as being the totality of all of its representations?" Across charts the
-- totality is a family indexed by chart, never a union of occupants (§ ROLE). "Minimal" is "fixed by
-- one condition", not a measured complexity of the measure.
-- Statement: exactly one `p : NNReal` has `binEntropy p = log 2`, and `binEntropy q ≤ log 2` for every real `q`.
-- Reading: the law is minimal in description (one condition fixes it) and maximal in entropy; no
-- description length is measured.
#check @ZeroParadox.law_two_faces
#check @ZeroParadox.ensemble_vs_tape -- Statement: for an optimal `U`, the full cube of length-`n` strings is within one constant of `K(n)` both ways, every Martin-Löf random fair tape's prefix map, for every `c`, exceeds `K(n) + c` at some `n`, and ⊥ of `ℕ → Bool`'s prefix map is within one constant both ways (`ZeroParadox/Information/EnsembleTape.lean`)
#check @ZeroParadox.fairTape_depthSupport_plainSetComplexity -- Statement: for an optimal `U`, the depth-`n` support of `fairTape` (length-`n` strings of nonzero prefix-cylinder mass), which is the full cube (`depthSupport_fairTape`), has plain set complexity within one constant of `K(n)` both ways (`ZeroParadox/Information/EnsembleTape.lean` § VI)
#check @ZeroParadox.trials_depthSupport_plainSetComplexity -- Statement: for an optimal `U` and `0 < p < 1`, the depth-`n` support of `trials p hp`, which is the full cube (`depthSupport_trials_of_pos_of_lt_one`), has plain set complexity within one constant of `K(n)` both ways (`ZeroParadox/Information/EnsembleTape.lean` § VI)
#check @ZeroParadox.bot_support_three -- Statement: the support of `trials p hp` is `{⊥}` of `ℕ → Bool` at `p = 0`, all of `ℕ → Bool` for `0 < p < 1`, and `{⊤}` of `ℕ → Bool` at `p = 1` (`ZeroParadox/Information/PoleWithinEnsemble.lean`)
#check @ZeroParadox.bot_MLRandom_trials_zero -- Statement: ⊥ of `ℕ → Bool` is Martin-Löf random for `trials 0 hp`, the point mass at it (`ZeroParadox/Information/EnsembleTape.lean` § VI)
#check @ZeroParadox.avoidsTests_of_atom_of_null -- Statement: for every measure `μ` on `ℕ → Bool` and every test class each of whose intersections `⋂ m, U m` is `μ`-null, a point of positive `μ`-mass avoids every test in it; one way; strictly wider than the level-bounded class (CONTROL: under `fairTape`, `U m = univ` for `m ≤ 1` and `∅` after, `ZeroParadox/Information/EnsembleTape.lean` § VI)
#check @ZeroParadox.avoidsTests_of_atom -- Statement: for every measure `μ` on `ℕ → Bool` and every test class whose members satisfy the level bound `μ (U m) ≤ 2⁻ᵐ`, a point of positive `μ`-mass avoids every test in it; one way; derived from `avoidsTests_of_atom_of_null`; `MLRandom_of_atom` is its case at `MLTest μ` (CONTROL: the constant test at `{w}`, without the level bound, catches `w`, `ZeroParadox/Information/EnsembleTape.lean` § VI)
#check @ZeroParadox.MLRandom_of_atom -- Statement: for every measure `μ` on `ℕ → Bool`, no hypothesis on `μ`, a point of positive `μ`-mass is Martin-Löf random for `μ` in the corpus's blind-test sense (the proof uses only each level's bound `μ (U m) ≤ 2⁻ᵐ`; the test enumeration does not consult `μ`, so for a non-computable `μ` this is not the notion of Shen, Uspensky and Vereshchagin); every tape is random for its own point mass (a reach witness, not a control); `bot_MLRandom_trials_zero` is its case at ⊥ of `ℕ → Bool` under `trials 0 hp`; the converse of `MLRandom_of_atom` fails (CONTROL `example`, `ZeroParadox/Information/EnsembleTape.lean` § VI); derived from `avoidsTests_of_atom`
#check @ZeroParadox.top_MLRandom_trials_one -- Statement: ⊤ of `ℕ → Bool` is Martin-Löf random for `trials 1 hp`, the point mass at it; the case of `MLRandom_of_atom` at the all-true tape, ⊤ of `ℕ → Bool` (`ZeroParadox/Information/EnsembleTape.lean` § VI)
#check @ZeroParadox.map_complement_trials -- Statement: the complement map `w ↦ fun n => !(w n)` pushes `trials p hp` forward to `trials (1 - p)`, every `p ≤ 1`; it sends ⊥ of `ℕ → Bool` to ⊤ of `ℕ → Bool` and the point mass at the one to the point mass at the other, fixes `fairTape`, and for `p ≠ 1/2` does not preserve `trials p hp` (CONTROL `example`, `ZeroParadox/Information/EnsembleTape.lean` § VI): it preserves the law, a free flip, only at `p = 1/2` (`xorOffset_measurePreserving_iff`, the `example` below). Reading: (ruling 49) the `not` acts on the readout, a ruler flip
-- Statement: the complement map is `xorOffset ⊤` (`ZeroParadox/Information/Dial.lean` § X), so its
-- preservation of `trials p hp` iff `p = 1/2` is also `xorOffset_measurePreserving_iff` at `t = ⊤`.
example : ⇑(ZeroParadox.xorOffset ⊤) = fun (w : ℕ → Bool) n => !(w n) := by
  funext w n; rw [ZeroParadox.xorOffset_apply]; cases w n <;> rfl

/-! ### The dial: the chance of changing state as the parameter `p` of `trials p hp` -/

-- Statement: a tape never fires iff it is ⊥ of `ℕ → Bool`, the all-`false` tape.
#check @ZeroParadox.tape_never_fires_iff
-- Statement: the `trials p hp` mass of "some stage fires" is 0 at `p = 0` and 1 at every `0 < p ≤ 1`.
#check @ZeroParadox.dial_fire_jump
-- Statement: that mass, clamped to `fireMass p` on all of `NNReal`, is not continuous at `p = 0`.
#check @ZeroParadox.fireMass_not_continuousAt_zero
-- Statement: the mass of "some stage below `n` fires", `fireWithin n`, is monotone in `p`.
#check @ZeroParadox.fireWithin_mono
-- Statement: if `φ : Bool → L` sends `false` to ⊥ of `L` and `true` to a point other than ⊥ of `L`,
-- every image run `φ ∘ slotRun w` is ⊥ of `L` at stage 0; for `trials 0 hp`-almost every tape it is
-- ⊥ of `L` at every stage; for `0 < p ≤ 1`, for almost every tape it is somewhere not ⊥ of `L`.
-- Forward maps only.
#check @ZeroParadox.dial_jump_into_L
-- Statement: for every carrier `L`, no assumption beyond the `ZPSemilattice` structure, the `trials p hp`
-- mass of `stepOff L` (the tape fires and its run steps off ⊥ of `L` to a cover) is 1 if ⊥ of `L` has a
-- first step and `p ≠ 0`, else 0.
#check @ZeroParadox.stepOff_mass
-- Statement: one way: on a densely ordered linear order with a least element that mass is 0 at every `p`;
-- `W_not_firstStep` and `W_not_dense` show the converse fails.
#check @ZeroParadox.dense_stepOff_mass_zero
-- Statement: the mass of `stepOff` is 0 at `p = 0` on `Bool` (join `||`), where almost every tape never
-- fires, and at `0 < p ≤ 1` on `NNReal` (join `max`), where almost every tape fires.
#check @ZeroParadox.zero_mass_two_causes
-- Statement: ⊥ of `Bool × ℕ∞ᵒᵈ` (product order) has a first step, the cover `(true, ⊥)`, and is the
-- greatest lower bound and limit (product of the discrete topology on `Bool` and the order topology on
-- `ℕ∞ᵒᵈ`) of a strictly decreasing run of covers avoiding it.
#check @ZeroParadox.boolNInfL_bot_cover_and_limit
-- Statement: `normN2 x = e2 (toDual (q2Val x))` for every `x : ℤ_[2]`, where `normN2` is the 2-adic norm onto
-- its image `N2 ⊆ ℝ≥0` and `e2 : ℕ∞ᵒᵈ ≃o N2`; 0 of ℤ_[2] goes to ⊥ of `N2`, 0 of `ℝ≥0` (`normN2_zero`).
#check @ZeroParadox.normN2_eq_e2_q2Val
-- Statement: the same on the 2-adic norms: ⊥ of `Bool × N2`, `(false, 0)`, has a first step and is the greatest
-- lower bound and limit (product of the discrete topology on `Bool` and the subspace topology of `N2` in `ℝ≥0`)
-- of the strictly decreasing run of covers `n2Run`, second slot the norm of `2 ^ n`.
#check @ZeroParadox.boolN2_bot_cover_and_limit
-- Statement: if ⊥ of `L` has a first step and the stage chances `q n` sum to ∞, then for
-- `fadingTrials q hq`-almost every tape some `φ` makes the run `φ ∘ firedRun w hw` step off ⊥ of `L`
-- to a cover. One way.
#check @ZeroParadox.schedule_snap_ae
-- Statement: the mean of `wait + 1` under `trials p hp` is `p⁻¹` in `ℝ≥0∞`, every `p ≤ 1`, ⊤ at `p = 0`.
#check @ZeroParadox.lintegral_wait_succ
-- Statement: for `1 ≤ x`, `(x⁻¹).toNNReal = 0` iff `x = ⊤`; at `p = 0` the mean of `wait + 1` is ⊤ and
-- almost every tape never fires; ⊥ of `ℕ → Bool` has wait ⊤ of `ℕ∞`.
#check @ZeroParadox.wait_chart_top
-- Statement: the mean of `wait` under `trials p hp` is `p⁻¹ - 1` in `ℝ≥0∞`: for `0 < p`, the geometric
-- distribution's mean `(1 - p)/p`; at `p = 0`, ⊤ of `ℝ≥0∞`, where Mathlib's `geometricMeasure 0` is
-- `Measure.dirac 0`, mean 0.
#check @ZeroParadox.lintegral_wait
-- Statement: every `y : ℝ≥0∞`, ⊤ included, is the mean of `wait` at exactly one `p ≤ 1`.
#check @ZeroParadox.wait_mean_existsUnique
-- Statement: `unpack`, the columns of a tape along `Nat.pairEquiv`, is measure preserving from
-- `trials p hp` to the product of countably many copies of `trials p hp`.
#check @ZeroParadox.unpack_measurePreserving
-- Statement: for `p ≤ 1`, `binEntropy p > 0` iff `0 < p < 1`.
#check @ZeroParadox.dial_entropy_pos_iff
-- Statement: `binEntropy p > 0` implies ⊥ of `ℕ → Bool` is in the support of `trials p hp`; one way.
#check @ZeroParadox.bot_mem_support_of_entropy_pos
-- Statement: if `0 < p < 1`, every tape is in the support of `trials p hp` and its singleton is null.
#check @ZeroParadox.trials_support_null
-- Statement: if `binEntropy p > 0`, "some stage fires" has mass 1, and every tape, ⊥ of `ℕ → Bool`
-- among them, is in the support and null.
#check @ZeroParadox.dial_pinned_faces
-- Statement: `xorOffset t` (pointwise `xor` with `t`) sends ⊥ of `ℕ → Bool` to `t` and `t` to ⊥ of
-- `ℕ → Bool`, and is its own inverse.
#check @ZeroParadox.xorOffset_bot
-- Statement: for `p ≤ 1`, `xorOffset t` preserves `trials p hp` iff `t` is ⊥ of `ℕ → Bool` or `p = 1/2`.
#check @ZeroParadox.xorOffset_measurePreserving_iff
-- Statement: a probability measure on `ℕ → Bool` preserved by every translation `xorOffset t` is a Haar
-- measure of the Cantor group; one way.
#check @ZeroParadox.isAddHaarMeasure_of_forall_xorOffset
-- Statement: `fairTape` is a Haar measure of the Cantor group `ℕ → Bool`.
#check @ZeroParadox.fairTape_isAddHaarMeasure
-- Statement: a probability measure on `ℕ → Bool` preserved by every translation `xorOffset t` is
-- `fairTape`; one way.
#check @ZeroParadox.eq_fairTape_of_forall_xorOffset
-- Statement: a probability measure on `ℕ → Bool` is preserved by every translation `xorOffset t` iff it
-- is `fairTape`; both directions. ⊥ of `ℕ → Bool` stays the least tape in the pointwise order (`bot_le`).
#check @ZeroParadox.forall_xorOffset_measurePreserving_iff
-- Statement: a probability measure on `ℕ → Bool` is preserved by every finitely supported translation
-- `xorOffset t` iff it is `fairTape`; both directions (`ZeroParadox/Information/FinSuppHaar.lean`).
#check @ZeroParadox.forall_finite_support_xorOffset_iff
-- Statement: a probability measure on `ℕ → Bool` is preserved by the flip of each single coordinate
-- iff it is `fairTape`; both directions (`ZeroParadox/Information/FinSuppHaar.lean`).
#check @ZeroParadox.forall_coordFlip_iff
-- Statement: on a state space whose single points are measurable (`MeasurableSingletonClass`), under
-- the law of the Markov chain with a supplied Markov kernel `K` started at `x₀`, almost every run
-- leaves `x₀` iff `K x₀` gives positive mass to leaving; the `ZPSemilattice` case
-- starts at ⊥ of `L` (the `example` closing `ZeroParadox/Information/Dial.lean` § XI).
#check @ZeroParadox.ae_leaves_iff
-- Statement: for measurable `f`, a supplied Markov kernel `K` lumps to `L` along `f` iff from every
-- start the observed run has the law of the `L`-chain from the observed start; both directions
-- (`ZeroParadox/Information/Dial.lean` § XII).
#check @ZeroParadox.lumps_iff_runLaw_map
-- Statement: if `K` lumps to `L` along measurable `f`, from every initial probability law `μ` the
-- observed run has the law of the `L`-chain from `μ.map f`; one way.
#check @ZeroParadox.chainLaw_map_of_lumps
-- Statement: one step of the lazy two-site voter model with coupling `κ`, read through the agreement
-- bit, is `slotKernel κ hκ` (the dial at `p = κ`): disagreement in `false`, agreement in the absorbing
-- `true`; through XOR it is that kernel with both states swapped by `not` (`voter_map_xorBit`); the
-- whole run through the agreement bit is the `slotKernel κ hκ` run (an `example`, through
-- `lumps_iff_runLaw_map`) (`ZeroParadox/Information/VoterDial.lean`).
#check @ZeroParadox.voter_map_agreeBit
-- Statement: from `(false, true)`, and from `(true, false)` (`voter_reaches_agreement'`), the probability
-- of ever agreeing is 0 if `κ = 0` and 1 otherwise; at `κ = 1` the synchronous update swaps the pair in
-- one step from either disagreeing start (CONTROL `example`s there).
#check @ZeroParadox.voter_reaches_agreement
-- Statement: the same from `(true, false)`.
#check @ZeroParadox.voter_reaches_agreement'
-- Statement: from `(false, true)`, and from `(true, false)` (`voter_stay_eq_trials'`, `voter_stay_pow'`),
-- the run stays through `k` transitions with the `trials κ hκ` mass of the length-`k` cylinder of ⊥ of
-- `ℕ → Bool`, `(1 - κ) ^ k` (`voter_stay_pow`).
#check @ZeroParadox.voter_stay_eq_trials
-- Statement: the same from `(true, false)`.
#check @ZeroParadox.voter_stay_eq_trials'
-- Statement: for every Markov kernel `K` on a carrier with measurable singletons and every start `x₀`,
-- the sum over `k` of the probability of staying at `x₀` through `k` transitions is `(K x₀ {x₀}ᶜ)⁻¹`
-- in `ℝ≥0∞`; from an agreeing voter start it is ⊤ of `ℝ≥0∞` for every `κ` (CONTROL `example`,
-- `ZeroParadox/Information/VoterDial.lean`).
#check @ZeroParadox.runLaw_tsum_stay
-- Statement: from `(false, true)`, and from `(true, false)` (`voter_tsum_stay'`), the sum over `k` of
-- the probability of staying through `k` transitions is `κ⁻¹` in `ℝ≥0∞`, the case of `runLaw_tsum_stay`
-- at leave-weight `κ`; ⊤ of `ℝ≥0∞` at `κ = 0` and 1 at `κ = 1` (the `example`s there); `κ⁻¹` is the
-- mean of `wait + 1` under `trials κ hκ` (`lintegral_wait_succ`), read through `voter_stay_eq_trials`
-- (`ZeroParadox/Information/VoterDial.lean`).
#check @ZeroParadox.voter_tsum_stay
-- Statement: the same from `(true, false)`.
#check @ZeroParadox.voter_tsum_stay'
-- Statement: on a finite carrier with measurable singletons, if the Markov kernel `K` is reversible
-- w.r.t. the initial probability law, every measurable observer with measurable singletons on its target
-- puts equal mass on `{(a, b, c)}` and `{(c, b, a)}` at times 0, 1, 2 (the full law at every window of
-- consecutive times is `chainLaw_window_map_reverse`).
#check @ZeroParadox.chainLaw_coarse3_reverse
-- Statement: the rotation of `Fin 4` is reversible w.r.t. no probability measure and lumps along parity
-- to the swap of `Bool`, which is reversible w.r.t. the counting measure on `Bool`.
-- Reading: coarse-graining can erase an arrow.
#check @ZeroParadox.a4_direction_erased
-- Statement: on a finite carrier with measurable singletons, if the Markov kernel `K` is reversible
-- w.r.t. the initial probability law `μ`, every measurable observer, lumpable or not, with measurable
-- singletons on its target puts, for every `n`, equal mass on `{a}` and `{a ∘ Fin.rev}` at times
-- 0, …, n.
#check @ZeroParadox.chainLaw_coarseN_reverse
-- Statement: on a finite carrier with measurable singletons, if the Markov kernel `K` is reversible
-- w.r.t. the initial probability law `μ`, then for every measurable observer, every start `t` and every
-- `n`, the law of the observed window at times t, …, t + n equals the law of its reversal, as measures.
#check @ZeroParadox.chainLaw_window_map_reverse
-- Statement: both directions: `rot4` is reversible w.r.t. no probability measure and lumps along parity
-- to the swap of `Bool`, which is reversible w.r.t. some probability measure; and, with every premise of
-- `chainLaw_window_map_reverse`, its statement.
-- Reading: coarse-graining can erase an arrow, and from a reversible start it creates none, in any
-- window of consecutive times.
#check @ZeroParadox.coarse_graining_trade
-- Statement: the rotation on `ZMod 4` is reversible w.r.t. no probability measure, lumps along `zoom 1`
-- (forget the top binary digit) to the flip on `ZMod 2`, reversible w.r.t. the uniform law
-- (`ZeroParadox/Information/Dial.lean` § XIV; `parity4_eq_zoom`: `parity4 x` decides whether `zoom 1 x = 1`).
-- Reading: zooming out is coarse-graining; on this tower the rotation's arrow is erased only at the
-- single-digit level.
#check @ZeroParadox.zoom_last_step_erases_arrow
-- Statement: from `ZMod (2^(n+3))` to `ZMod (2^(n+2))` the rotation lumps to the rotation, and on neither
-- side is it reversible w.r.t. any probability measure.
#check @ZeroParadox.zoom_preserves_rot_arrow
-- Statement: from the uniform law on `ZMod (2^(n+1))`, the ±1 walk read through `zoom n` is the ±1 walk
-- on `ZMod (2^n)`, reversible w.r.t. the image law, every window equal in law to its reversal.
#check @ZeroParadox.zoom_symWalk_trade
-- Statement: doubling on ℤ_[2] lumps along `PadicInt.toZModPow n` to doubling on `ZMod (2^n)`.
#check @ZeroParadox.padic_doubling_lumps
-- Statement: at every `x : ℚ_[2]`, 0 of `ℚ_[2]` included (both sides ⊤ of `ℕ∞`), `cxQ2 x` is the number of
-- gaps of `n2Real` (`N2` read in ℝ) of length at least `‖x‖`; the amount missing, `spanGap`, is a separate
-- quantity (`spanGap_scaled_n2Real`) (`ZeroParadox/Information/Dial.lean` § XIII).
#check @ZeroParadox.cxQ2_eq_gap_count
-- Statement: on the fixed-ratio ladder scaled by `t > 0`, at every level, the gap count equals
-- `log₂ (1 / remaining) + log₂ t`.
#check @ZeroParadox.ladder_count_eq_log
-- Statement: for positive summable gaps, a constant `c` with count = `log₂ (1 / remaining) + c` at every
-- level exists iff the gaps are `gapLadder t` for some `t > 0`; controls in `ZeroParadox/Information/Dial.lean`
-- § XIII drop summability (constant 1) and positivity (all 0).
#check @ZeroParadox.log_law_iff_ladder
-- Statement: CONTROL, on the gaps `1/((n+1)(n+2))` no constant `c` gives count = `log₂ (1 / remaining) + c`.
#check @ZeroParadox.harm_no_log_law
-- Statement: for nonzero `x : ℤ_[2]`, `Int.log 2 ‖x‖ = -x.valuation` and `q2Val x = (-Int.log 2 ‖x‖).toNat`
-- (`ZeroParadox/Information/Dial.lean` § XV); on `N2`, `Int.log 2` of `e2 (toDual n)` is `-n`
-- (`log2_e2_toDual_coe`); `q2_log2_norm` for `ℚ_[2]`.
#check @ZeroParadox.z2_log2_norm
-- Statement: the gap `n2GapInt n` is the band `[2 ^ (-(n+1)), 2 ^ (-n))` without its left end; for nonzero
-- `x : ℚ_[2]`, `cxQ2 x` is the number of band indices `k` with `Int.log 2 ‖x‖ ≤ k < 0`
-- (`cxQ2_eq_log2Band_count`).
#check @ZeroParadox.n2GapInt_eq_log2Band

/-! ### The givens at the die level: given (a) as a chart claim (least in ℤ_[2]'s norm preorder, greatest at its image in `ℕ∞`), and a limit -/

-- Statement: 0 of `ℚ_[2]` steps only to itself under doubling and is its limit sink off ∞
-- (`ZeroParadox/Givens.lean` § II-4).
#check @ZeroParadox.q2_GMinMax
-- Statement: some map of motions, doubling on ℤ_[2] to `+1` on `ℕ∞`, sends ℤ_[2]'s 0 (least in the
-- norm preorder, stepping only to itself) to a point greatest in `ℕ∞` and stepping only to itself,
-- and sends no other point there. The proof's map is `q2Val` (`q2ValHom`), sending 0 to ⊤ of `ℕ∞`.
-- Reading: COINCIDENCE; on any characteristic-0 field (universe 0) a map of the same shape, doubling into
-- `+1` on `ℕ∞`, fails (`field_no_GCoincidence`), and on every field (`field_no_GCoincidence_any`).
#check @ZeroParadox.z2_GCoincidence
-- Statement: on every field, any characteristic, `GCoincidence` of doubling into `+1` on `ℕ∞` fails
-- at the field's 0; on a commutative ring a map `f` into `ℕ∞` with `f (2 * x) = f x + 1`, finite off
-- R's 0, exists iff `2x = 0` forces `x = 0` and no nonzero point is divisible by every `2 ^ k`
-- (`doubling_counter_iff`; the second condition as `IsHausdorff`, `doubling_counter_iff_isHausdorff`).
#check @ZeroParadox.field_no_GCoincidence_any
-- Statement: no run of doubling from 0 of `ℚ_[2]` leaves it at the first step (`¬ GLeavesByRun`).
-- Reading: CARRIER, departure is supplied by another chart: a run leaves `c₀`, ⊥ of `MachinePhase`
-- (`machine_leavesByRun`, `ZeroParadox/Givens.lean` § V).
#check @ZeroParadox.q2_not_leavesByRun_zero

/-! ### The history tree: rooted at ⊥ of the prefix order, collapsing, given a letter, onto the one-point loop -/

-- Statement: no word of `hist β`, the empty word (⊥ of the prefix order) included, steps to itself only
-- (`ZeroParadox/Order/HistoryTree.lean` § II).
#check @ZeroParadox.HistoryTree.hist_quine_role_unoccupied
-- Statement: given a letter, the constant map onto `pointLoop` carries steps to steps and has the back
-- clause; `List.length` onto `Motion.ofFun Nat.succ` does the same (`hist_length_bisim`).
#check @ZeroParadox.HistoryTree.hist_collapse_bisim
-- Statement: no word of `hist β` steps to itself only, and the point of `pointLoop` does; no point of
-- `Motion.ofFun Nat.succ` does (`succ_no_quine`).
-- Reading: CARRIER, the role is occupied in the collapse and not in the tree.
#check @ZeroParadox.HistoryTree.collapse_creates_role
-- Statement: for finite `β`, the step of `hist β` is single-valued iff `β` has at most one element (`ZeroParadox/Order/HistoryAlphabet.lean`).
#check @ZeroParadox.HistoryTree.hist_functional_iff_card_le_one
-- Statement: words of length `n` correspond one to one with the routes following `σ ∘ List.reverse` from
-- depth `n` (`ZeroParadox/Order/HistoryTip.lean`).
#check @ZeroParadox.HistoryTree.wordsEquivFollows
-- Statement: `List.reverse` is a relation isomorphism from the prefix order to the suffix order; the empty
-- word, ⊥ of both, is its own reverse (`ZeroParadox/Order/HistoryReverse.lean`).
#check @ZeroParadox.HistoryTree.reversePrefixSuffix

end CannotBeIndex
