import ZeroParadox.Valuation.RiemannSphere
import ZeroParadox.Category.ExcludedMiddleBridge
import ZeroParadox.Category.ChoiceSymmetry

set_option maxHeartbeats 400000

/-!
# Chart selection at the pole: free on the built sphere; one selector for every inhabited predicate gives excluded middle

## Engineer's Take

We were running this comparison backwards. The poles do not require choice. The selection of a pole, zero
or infinity or not selected yet, is what acts as a representation of choice itself.

---

## Formal Overview (AI-assisted)

This file tests the reading that *"choice is which way you view the zero/infinity split"*.
- **§ I.a:** on `OnePoint X` with a point `x₀`, one function selects the floor end from the pair `{∞, x₀}`, with no axioms.
  **§ I.b** is the case `Sphere = OnePoint ℚ_[2]`, where `rInv` swaps the ends. The naive reading is refuted there.
- **§ II:** excluded middle follows from ONE function that selects from EVERY inhabited predicate on `Bool`. That
  principle (`UniformChartSelection`, by definition `ChoiceFragment`) is a hypothesis. The family `poleAdmissible p`, for
  undecided `p` too, has a selector with no axioms (`poleAdmissible_selector`).
- **§ III:** the gap between the two, and what would close it.
-/

namespace ZeroParadox

open OnePoint

/-! ## § I.a — The generic pole: selection is free

`X` is an arbitrary type with a designated floor `x₀`; nothing here mentions `ℚ_[2]`. These statements are axiom-free and
elementary, not new. What they show is about the framework's own pole: selecting an end of it costs nothing. -/

/-- **The pole discriminator.** Answers "am I at `∞` or at an affine point?" by a constructor match. It does *not*
answer "is this affine point the floor?", which asks for a decision of `x = x₀`; the selector does not use one. -/
def isInftyG {X : Type*} : OnePoint X → Bool
  | (∞ : OnePoint X) => true
  | OnePoint.some _ => false

@[simp] theorem isInftyG_infty {X : Type*} : isInftyG (∞ : OnePoint X) = true := rfl

@[simp] theorem isInftyG_coe {X : Type*} (x : X) : isInftyG (OnePoint.some x) = false := rfl

/-- The discriminator separates the two poles: the machine-checked content of "you can tell which chart
you are in, from inside". -/
theorem isInftyG_separates {X : Type*} (x₀ : X) :
    isInftyG (∞ : OnePoint X) ≠ isInftyG (OnePoint.some x₀) :=
  fun h => Bool.noConfusion h

/-- **The two poles are distinct** — not a metric or valuative fact, a constructor fact. Proved *through*
the discriminator, which is the point: the ends are distinct precisely because something computable tells
them apart. -/
theorem infty_ne_floorG {X : Type*} (x₀ : X) : (∞ : OnePoint X) ≠ OnePoint.some x₀ :=
  fun h => isInftyG_separates x₀ (congrArg isInftyG h)

/-- **The pole orbit**: the two-element set `{∞, x₀}` that an inversion would exchange. -/
def poleOrbitG {X : Type*} (x₀ : X) : Set (OnePoint X) := {(∞ : OnePoint X), OnePoint.some x₀}

/-- **The selector.** Picks the floor end of the pole orbit: sends `∞` to `some x₀` and fixes every
affine point (in particular the floor itself). Total, computable, a single constructor match — no choice,
no decidable equality on `X`. -/
def poleSelectG {X : Type*} (x₀ : X) (s : OnePoint X) : OnePoint X :=
  if isInftyG s then OnePoint.some x₀ else s

@[simp] theorem poleSelectG_infty {X : Type*} (x₀ : X) :
    poleSelectG x₀ (∞ : OnePoint X) = OnePoint.some x₀ := rfl

@[simp] theorem poleSelectG_coe {X : Type*} (x₀ x : X) :
    poleSelectG x₀ (OnePoint.some x) = OnePoint.some x := rfl

/-- **Proposition (§ I.a) — the selector lands in the orbit.** Infrastructure for
`chart_selection_is_freeG`, which is the section's Theorem. -/
theorem poleSelectG_mem_orbit {X : Type*} (x₀ : X) {s : OnePoint X} (hs : s ∈ poleOrbitG x₀) :
    poleSelectG x₀ s ∈ poleOrbitG x₀ := by
  rcases hs with h | h <;> subst h
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- **Proposition (§ I.a) — the selector is constant on the pole orbit.** Both ends are sent to the same
chart, so the selection is well defined on the orbit as an unordered pair: it does not depend on which
representative you are handed. Axiom-free, and the substantive half of `chart_selection_is_freeG`, which
is the section's Theorem. -/
theorem poleSelectG_constant_on_orbit {X : Type*} (x₀ : X) {s t : OnePoint X}
    (hs : s ∈ poleOrbitG x₀) (ht : t ∈ poleOrbitG x₀) :
    poleSelectG x₀ s = poleSelectG x₀ t := by
  rcases hs with h | h <;> subst h <;> rcases ht with h | h <;> subst h <;> rfl

/-- `Statement:` (§ I.a) for `x₀ : X`, one function maps the pole orbit `{∞, x₀}` into itself and is constant on it.
`Reading:` any subset with a known member has such a function, a constant one; `poleSelectG` also fixes every
affine point. This refutes the naive reading, that taking the pole as the floor is itself an act of choice,
for the one-point compactification of every `X` with a point `x₀`. -/
theorem chart_selection_is_freeG {X : Type*} (x₀ : X) :
    ∃ f : OnePoint X → OnePoint X,
      (∀ s ∈ poleOrbitG x₀, f s ∈ poleOrbitG x₀) ∧
      (∀ s ∈ poleOrbitG x₀, ∀ t ∈ poleOrbitG x₀, f s = f t) :=
  ⟨poleSelectG x₀, fun _ hs => poleSelectG_mem_orbit x₀ hs, fun _ hs _ ht =>
    poleSelectG_constant_on_orbit x₀ hs ht⟩

/-- `Statement:` the swap of `∞` and `some x₀` on the pole orbit `{∞, x₀}` of `OnePoint X`, by the
constructor match `isInftyG`. -/
def poleOrbitSwapG {X : Type*} (x₀ : X) : ↥(poleOrbitG x₀) → ↥(poleOrbitG x₀) := fun s =>
  if isInftyG s.1 then ⟨OnePoint.some x₀, Or.inr rfl⟩ else ⟨∞, Or.inl rfl⟩

/-- `Statement:` the swap fixes neither point of the pole orbit `{∞, x₀}`. -/
theorem poleOrbitSwapG_ne {X : Type*} (x₀ : X) (s : ↥(poleOrbitG x₀)) :
    poleOrbitSwapG x₀ s ≠ s := by
  intro h
  have h' := congrArg Subtype.val h
  rcases s with ⟨s, hs⟩
  rcases hs with e | e <;> subst e
  · exact infty_ne_floorG x₀ h'.symm
  · exact infty_ne_floorG x₀ h'

/-- `Statement:` a self-map of the pole orbit agrees with the swap at every point iff it fixes no point.
`Reading:` an elementary fact about two points, not new here. On paper: Mangel and Rijke,
arXiv:2301.10011v1, p. 5, the uniqueness step in the proof of Proposition 11. In Lean, for
permutations of `Fin 2`: google-deepmind/formal-papers@147a587f,
`Equiv.Perm.mem_derangements_fin_two_iff`; in Agda, for the swap of any two-element type:
UniMath/agda-unimath@6ccc9c78, `compute-swap-2-Element-Type` and
`has-no-fixed-points-swap-2-Element-Type` (sources read, not elaborated here). -/
theorem forall_eq_poleOrbitSwapG_iff {X : Type*} (x₀ : X)
    (f : ↥(poleOrbitG x₀) → ↥(poleOrbitG x₀)) :
    (∀ s, f s = poleOrbitSwapG x₀ s) ↔ ∀ s, f s ≠ s := by
  refine ⟨fun h s hs => poleOrbitSwapG_ne x₀ s ((h s).symm.trans hs), fun h s => ?_⟩
  have key : ∀ t : ↥(poleOrbitG x₀), t ≠ s → t = poleOrbitSwapG x₀ s := by
    rcases s with ⟨s, hs⟩
    rintro ⟨t, ht⟩ hne
    rcases hs with e | e <;> subst e <;> rcases ht with e | e <;> subst e
    · exact absurd rfl hne
    · rfl
    · rfl
    · exact absurd rfl hne
  exact key (f s) (h s)

-- Statement: CONTROL: on three points the map is not determined: two self-maps, neither with a fixed
-- point, that differ.
example : ∃ f g : Option Bool → Option Bool, (∀ x, f x ≠ x) ∧ (∀ x, g x ≠ x) ∧ f ≠ g :=
  ⟨fun | .none => .some true | .some true => .some false | .some false => .none,
    fun | .none => .some false | .some false => .some true | .some true => .none,
    fun | .none => nofun | .some true => nofun | .some false => nofun,
    fun | .none => nofun | .some true => nofun | .some false => nofun,
    fun h => nomatch congrFun h .none⟩

/-- `Statement:` footprint-attribution control for § I.b's `poleOrbitSwap_no_invariant_section` (its
conclusion holds): on the pole orbit of any `OnePoint X`, no section of the quotient by the swap is
fixed by the swap. -/
theorem poleOrbitSwapG_no_invariant_section {X : Type*} (x₀ : X) :
    ¬ ∃ s : Quot (SwapRel (poleOrbitSwapG x₀)) → ↥(poleOrbitG x₀),
      (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, poleOrbitSwapG x₀ (s q) = s q :=
  swapRel_no_invariant_section _ (poleOrbitSwapG_ne x₀) ⟨∞, Or.inl rfl⟩

/-! ## § I.b — Instantiation at the framework's built pole

`Sphere = OnePoint ℚ_[2]`, floor `OnePoint.some (0 : ℚ_[2])`, exchanged by `rInv` (`rInv_swaps`).
Every statement below measures `[propext, Classical.choice, Quot.sound]`, the footprint of **`ℚ_[2]`**
(the type `Padic` already reports it), not of selection: § I.a, the carrier abstracted, is
axiom-free, the swap included (`poleOrbitSwapG_no_invariant_section`). "Invariant" has two senses
below: `poleSelect_rInv_invariant` is under PRECOMPOSITION, `poleSelect (rInv s) = poleSelect s`;
`poleOrbitSwap_no_invariant_section` denies it under POSTCOMPOSITION, `poleOrbitSwap (s q) = s q`.
Both hold: the selector is constant on the orbit, and `rInv` moves the point it selects
(`poleOrbitSwap_ne`). -/

/-- The floor of the built sphere. `noncomputable` because `(0 : ℚ_[2])` is. -/
noncomputable def floorPole : Sphere := OnePoint.some (0 : ℚ_[2])

/-- The pole orbit of the built sphere: `{∞, 0}`. -/
noncomputable def poleOrbit : Set Sphere := poleOrbitG (0 : ℚ_[2])

/-- The chart selector at the built pole, picking the floor end. -/
noncomputable def poleSelect : Sphere → Sphere := poleSelectG (0 : ℚ_[2])

/-- **The two poles of the built sphere are distinct.** -/
theorem infty_ne_floor : (∞ : Sphere) ≠ floorPole := infty_ne_floorG _

/-- **Theorem (§ I.b) — selection at the built pole is free.** The instantiation of
`chart_selection_is_freeG`. Its classical footprint is inherited from `ℚ_[2]`; see the section header. -/
theorem chart_selection_is_free :
    ∃ f : Sphere → Sphere,
      (∀ s ∈ poleOrbit, f s ∈ poleOrbit) ∧
      (∀ s ∈ poleOrbit, ∀ t ∈ poleOrbit, f s = f t) :=
  chart_selection_is_freeG (0 : ℚ_[2])

/-- **The `rInv` connection.** The orbit really is the `rInv`-orbit of the pole — `rInv` exchanges the two
ends (`rInv_swaps`) — and the selector is `rInv`-invariant there. So the involution that exchanges
`0` and `∞` imposes no selection cost. -/
theorem poleSelect_rInv_invariant {s : Sphere} (hs : s ∈ poleOrbit) :
    poleSelect (rInv s) = poleSelect s := by
  rcases hs with h | h <;> subst h
  · rw [rInv_infty]; rfl
  · rw [rInv_zero]; rfl

/-- `Statement:` `rInv` restricted to the pole orbit `{∞, 0}` of `Sphere`. -/
noncomputable def poleOrbitSwap : ↥poleOrbit → ↥poleOrbit := fun s =>
  ⟨rInv s.1, by
    rcases s.2 with h | h
    · rw [h, rInv_infty]; exact Or.inr rfl
    · rw [h, rInv_zero]; exact Or.inl rfl⟩

/-- `Statement:` `rInv` fixes neither point of the pole orbit: on `{∞, 0}` it is a swap with no fixed
point. -/
theorem poleOrbitSwap_ne (s : ↥poleOrbit) : poleOrbitSwap s ≠ s := by
  intro h
  have h' := congrArg Subtype.val h
  rcases s with ⟨s, hs⟩
  rcases hs with e | e <;> subst e
  · exact infty_ne_floor (by simpa [poleOrbitSwap, floorPole] using h'.symm)
  · exact infty_ne_floor (by simp [poleOrbitSwap] at h')

/-- `Statement:` `rInv` on the pole orbit is § I.a's swap at `x₀ = 0`: it fixes neither point
(`poleOrbitSwap_ne`), and only the swap does that (`forall_eq_poleOrbitSwapG_iff`). -/
theorem poleOrbitSwap_eq_poleOrbitSwapG : poleOrbitSwap = poleOrbitSwapG (0 : ℚ_[2]) :=
  funext ((forall_eq_poleOrbitSwapG_iff (0 : ℚ_[2]) poleOrbitSwap).2 poleOrbitSwap_ne)

/-- `Statement:` no section of the quotient of the pole orbit by `rInv` is fixed by `rInv`
(`swapRel_no_invariant_section`, `ZeroParadox/Category/ChoiceSymmetry.lean` § I). -/
theorem poleOrbitSwap_no_invariant_section :
    ¬ ∃ s : Quot (SwapRel poleOrbitSwap) → ↥poleOrbit,
      (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, poleOrbitSwap (s q) = s q :=
  swapRel_no_invariant_section poleOrbitSwap poleOrbitSwap_ne ⟨∞, Or.inl rfl⟩

-- Statement: the same theorem, from § I.a's at `x₀ = 0` through `poleOrbitSwap_eq_poleOrbitSwapG`.
example : ¬ ∃ s : Quot (SwapRel poleOrbitSwap) → ↥poleOrbit,
    (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, poleOrbitSwap (s q) = s q := by
  rw [poleOrbitSwap_eq_poleOrbitSwapG]
  exact poleOrbitSwapG_no_invariant_section (0 : ℚ_[2])

-- Statement: the two points of the pole orbit have one class in that quotient.
example (s : ↥poleOrbit) :
    Quot.mk (SwapRel poleOrbitSwap) (poleOrbitSwap s) = Quot.mk _ s :=
  swapRel_mk_eq poleOrbitSwap s

/-! ## § II — What gives excluded middle: one selector for every inhabited predicate

A predicate on `Chart` says which of two charts are admissible. Selecting from one predicate with a known admissible
chart costs nothing, whether or not the predicate is decided. `UniformChartSelection` asks for more: one function that
takes the predicate as input and selects from every inhabited one, so equal predicates get equal charts. That gives
excluded middle (Diaconescu). It is a hypothesis of `em_of_uniformChartSelection`, and
`Classical.choice` supplies it (`uniformChartSelection_of_classical`). Nothing proved in this section mentions `OnePoint`. -/

/-- A **chart label** at an abstract two-ended pole: one bit, `true` = the `∞` end, `false` = the floor
end. The abstract shadow of `isInftyG`. -/
abbrev Chart : Type := Bool

/-- `Statement:` the predicate admitting the `true` chart only. No declaration links it to `OnePoint X`. -/
def builtChartAdmissible : Chart → Prop := fun b => b = true

instance builtChartAdmissible_decidable : DecidablePred builtChartAdmissible :=
  fun b => inferInstanceAs (Decidable (b = true))

/-- `Statement:` an inhabited decidable predicate on `Chart` has the witness `if S true then true else false`.
`Reading:` the witness uses the decision as well as the predicate; § I is not an instance of it. -/
theorem select_of_decidable (S : Chart → Prop) [DecidablePred S] (h : ∃ b, S b) :
    ∃ b, S b ∧ (b = if S true then true else false) := by
  by_cases ht : S true
  · exact ⟨true, ht, by simp [ht]⟩
  · obtain ⟨b, hb⟩ := h
    cases b with
    | true => exact absurd hb ht
    | false => exact ⟨false, hb, by simp [ht]⟩

/-- `Statement:` the `true` chart is admissible outright, and the `false` chart exactly when `p` holds. -/
def poleAdmissible (p : Prop) : Chart → Prop := fun b => b = true ∨ p

/-- `Statement:` for every `p`, some chart is admissible. -/
theorem poleAdmissible_nonempty (p : Prop) : ∃ b, poleAdmissible p b :=
  ⟨true, Or.inl rfl⟩

-- Statement: the predicate admitting `true` only is the member of the family at `p := False`.
example : ∀ b, builtChartAdmissible b ↔ poleAdmissible False b := fun _ => (or_iff_left id).symm

/-- `Statement:` one function of the predicate selects an admissible chart from every `poleAdmissible p`.
`Reading:` it always answers `true`; an undecided `p` costs nothing here. -/
theorem poleAdmissible_selector :
    ∃ ch : (Chart → Prop) → Chart, ∀ p, poleAdmissible p (ch (poleAdmissible p)) :=
  ⟨fun _ => true, fun _ => Or.inl rfl⟩

/-- `Statement:` if one function of the predicate selects from every `poleAdmissible p` and from every
mirror image `b = false ∨ p`, excluded middle holds.
`Reading:` Diaconescu's argument, as in `em_of_choiceFragment`, on the two families it uses. In Rocq, on partitions of
`bool`: `representative_boolean_partition_imp_excluded_middle` (`theories/Logic/ClassicalFacts.v`,
rocq-prover/stdlib@831c10c4; source read, not run). -/
theorem em_of_selector_and_mirror
    (h : ∃ ch : (Chart → Prop) → Chart, ∀ p, poleAdmissible p (ch (poleAdmissible p)) ∧
      (ch (fun b => b = false ∨ p) = false ∨ p)) : ExcludedMiddle := by
  obtain ⟨ch, h⟩ := h
  intro p
  obtain ⟨h1 | hp, h2 | hq⟩ := h p
  · refine Or.inr fun hp => ?_
    have e : poleAdmissible p = fun b => b = false ∨ p :=
      funext fun _ => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    rw [e] at h1
    exact Bool.noConfusion (h1.symm.trans h2)
  · exact Or.inl hq
  · exact Or.inl hp
  · exact Or.inl hp

/-- `Statement:` one function selects an admissible chart from every inhabited predicate on `Chart`. By
definition this is `ChoiceFragment` (`ZeroParadox/Category/ExcludedMiddleBridge.lean`). A hypothesis below. -/
def UniformChartSelection : Prop := ChoiceFragment

theorem uniformChartSelection_iff_choiceFragment :
    UniformChartSelection ↔ ChoiceFragment := Iff.rfl

/-- `Statement:` uniform chart selection gives excluded middle: Diaconescu (1975), by `em_of_choiceFragment`.
`Reading:` selecting from the family `poleAdmissible p` alone is free (`poleAdmissible_selector`). -/
theorem em_of_uniformChartSelection (h : UniformChartSelection) : ExcludedMiddle :=
  em_of_choiceFragment h

/-- **The assumption is non-vacuous** — Lean's `Classical.choice` supplies a uniform selector — so § II is
a real implication and not one with an unsatisfiable hypothesis. Classical by construction; that is the
source end of the arrow. -/
theorem uniformChartSelection_of_classical : UniformChartSelection :=
  choiceFragment_of_classical

/-- `Statement:` `builtChartAdmissible` admits `true` and does not admit `false`. -/
theorem builtChart_selection_settled :
    builtChartAdmissible true ∧ ¬ builtChartAdmissible false :=
  ⟨rfl, by simp [builtChartAdmissible]⟩

/-! ## § III — The gap

**Proved.** At the pole `{∞, x₀}`, and so at `Sphere`, selection is free (`chart_selection_is_freeG`). One selector for
every inhabited predicate on `Chart` gives excluded middle (`em_of_uniformChartSelection`).
**The gap** is that demand for every inhabited predicate: the family `poleAdmissible p`, for undecided `p` too, still has a free
selector (`poleAdmissible_selector`). At the built pole the ends are told apart by constructor (`isInftyG`).
**What would close it.** (a) First, a pole where a uniform `Bool` test for the ends gives excluded middle: `Part Unit`, by
`em_of_poleDiscriminator` (`ZeroParadox/Valuation/PoleRegistration.lean`). Second, a proof that such a pole is the
framework's ⊥, with a reason to ask for one selector: open (§ V there). (b) Stating the reading as conditional on
`UniformChartSelection`, a commitment. Only (b) is available today. -/

end ZeroParadox

/-! ## Axiom Purity Check

Three groups, deliberately separated (see the § I.b header).

**Group A — § I.a, generic carrier.** Expected: no axioms (or `propext` at worst). These carry the
negative finding: selection at a two-ended pole is free.

**Group B — § I.b, the same content instantiated at `ℚ_[2]`.** Expected classical: the type `Padic` reports the three
axioms by itself (printed below), and `rInv`'s `x = 0` case split needs `Classical.propDecidable`. Group A is the control
showing this footprint belongs to the carrier, not to selection.

**Group C — § II.** `em_of_uniformChartSelection` and `em_of_selector_and_mirror` are choice-free;
`uniformChartSelection_of_classical` uses `Classical.choice`, by design. -/

section PurityCheck
open ZeroParadox

-- Group A — § I.a, the finding. Selection at a generic two-ended pole.
#print axioms infty_ne_floorG
#print axioms isInftyG
#print axioms isInftyG_separates
#print axioms poleSelectG
#print axioms poleSelectG_mem_orbit
#print axioms poleSelectG_constant_on_orbit
#print axioms chart_selection_is_freeG
#print axioms poleOrbitSwapG
#print axioms poleOrbitSwapG_ne
#print axioms forall_eq_poleOrbitSwapG_iff
#print axioms poleOrbitSwapG_no_invariant_section

-- Group B — § I.b, instantiated at `ℚ_[2]`; footprint inherited from the carrier.
#print axioms Padic
#print axioms floorPole
#print axioms poleSelect
#print axioms infty_ne_floor
#print axioms chart_selection_is_free
#print axioms poleSelect_rInv_invariant
#print axioms poleOrbitSwap
#print axioms poleOrbitSwap_ne
#print axioms poleOrbitSwap_eq_poleOrbitSwapG
#print axioms poleOrbitSwap_no_invariant_section

-- Group C — § II.
#print axioms builtChartAdmissible_decidable
#print axioms select_of_decidable
#print axioms builtChart_selection_settled
#print axioms poleAdmissible_nonempty
#print axioms poleAdmissible_selector
#print axioms em_of_selector_and_mirror
#print axioms uniformChartSelection_iff_choiceFragment
#print axioms em_of_uniformChartSelection
#print axioms uniformChartSelection_of_classical

end PurityCheck
