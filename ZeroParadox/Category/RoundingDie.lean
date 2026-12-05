-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): rounding the reals onto the integers and free-group word reduction as die UP legs; nearest rounding is an UP outside the nucleus class, floor and nearest rounding share landings with different collapses, and non-idempotent controls are no UP at all. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Die
import ZeroParadox.Category.DieNucleus
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# Rounding and word reduction as die UP legs

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ 0 a total map is an UP only if idempotent; § I floor, ceiling and nearest rounding on ℝ; § II free
reduction of words; controls are non-idempotent one-step maps. Long form: `RoundingDie.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Motion

/-! ### § 0. The converse of `ofTotal` -/

/-- `Statement:` if `M.up x = Part.some (f x)` for every `x`, then `f` is idempotent. -/
theorem idem_of_up_eq_some {α : Type*} (f : α → α) (M : Motion α)
    (h : ∀ x, M.up x = Part.some (f x)) : ∀ x, f (f x) = f x := by
  intro x
  have hx := M.up_idem x (f x) (by rw [h]; exact Part.mem_some _)
  rw [h, Part.mem_some_iff] at hx
  exact hx.symm

/-! ### § I. Rounding ℝ onto ℤ -/

/-- `Statement:` `x ↦ ⌊x⌋`, as a map `ℝ → ℝ`. -/
noncomputable def floorR (x : ℝ) : ℝ := (⌊x⌋ : ℝ)
/-- `Statement:` `x ↦ ⌈x⌉`, as a map `ℝ → ℝ`. -/
noncomputable def ceilR (x : ℝ) : ℝ := (⌈x⌉ : ℝ)
/-- `Statement:` `x ↦ round x` (nearest integer, halves up), as a map `ℝ → ℝ`. -/
noncomputable def roundR (x : ℝ) : ℝ := (round x : ℝ)

/-- `Statement:` `floorR` is idempotent. -/
theorem floorR_idem (x : ℝ) : floorR (floorR x) = floorR x := by
  simp only [floorR, Int.floor_intCast]
/-- `Statement:` `ceilR` is idempotent. -/
theorem ceilR_idem (x : ℝ) : ceilR (ceilR x) = ceilR x := by
  simp only [ceilR, Int.ceil_intCast]
/-- `Statement:` `roundR` is idempotent. -/
theorem roundR_idem (x : ℝ) : roundR (roundR x) = roundR x := by
  simp only [roundR, round_intCast]

/-- `Statement:` the motion on ℝ with UP `floorR` and step relation `st`. -/
noncomputable def floorMotion (st : ℝ → ℝ → Prop) : Motion ℝ := ofTotal floorR floorR_idem st
/-- `Statement:` the motion on ℝ with UP `ceilR` and step relation `st`. -/
noncomputable def ceilMotion (st : ℝ → ℝ → Prop) : Motion ℝ := ofTotal ceilR ceilR_idem st
/-- `Statement:` the motion on ℝ with UP `roundR` and step relation `st`. -/
noncomputable def roundMotion (st : ℝ → ℝ → Prop) : Motion ℝ := ofTotal roundR roundR_idem st

/-- `Statement:` the landings of `floorMotion st` are the integers. -/
theorem floor_isLanding_iff (st : ℝ → ℝ → Prop) (y : ℝ) :
    (floorMotion st).IsLanding y ↔ ∃ n : ℤ, (n : ℝ) = y := by
  rw [floorMotion, isLanding_ofTotal_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨n, hn⟩ => hn ▸ by simp [floorR]⟩

/-- `Statement:` the landings of `ceilMotion st` are the integers. -/
theorem ceil_isLanding_iff (st : ℝ → ℝ → Prop) (y : ℝ) :
    (ceilMotion st).IsLanding y ↔ ∃ n : ℤ, (n : ℝ) = y := by
  rw [ceilMotion, isLanding_ofTotal_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨n, hn⟩ => hn ▸ by simp [ceilR]⟩

/-- `Statement:` the landings of `roundMotion st` are the integers. -/
theorem round_isLanding_iff (st : ℝ → ℝ → Prop) (y : ℝ) :
    (roundMotion st).IsLanding y ↔ ∃ n : ℤ, (n : ℝ) = y := by
  rw [roundMotion, isLanding_ofTotal_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨n, hn⟩ => hn ▸ by simp [roundR]⟩

/-- `Statement:` `floorR (1 / 2) = 0`. -/
theorem floor_half : floorR (1 / 2) = 0 := by
  rw [floorR, Int.floor_eq_zero_iff.2 (by constructor <;> norm_num)]; simp
/-- `Statement:` `ceilR (1 / 2) = 1`. -/
theorem ceil_half : ceilR (1 / 2) = 1 := by
  rw [ceilR, show ⌈(1 / 2 : ℝ)⌉ = 1 from Int.ceil_eq_iff.2 (by norm_num)]; simp
/-- `Statement:` `roundR (2 / 5) = 0`. -/
theorem round_twoFifths : roundR (2 / 5) = 0 := by
  rw [roundR, round_eq, Int.floor_eq_zero_iff.2 (by constructor <;> norm_num)]; simp
/-- `Statement:` `roundR (3 / 5) = 1`. -/
theorem round_threeFifths : roundR (3 / 5) = 1 := by
  rw [roundR, round_eq, show ⌊(3 / 5 : ℝ) + 1 / 2⌋ = 1 from Int.floor_eq_iff.2 (by norm_num)]; simp

/-- `Statement:` the UP of `floorMotion st` lowers. -/
theorem floor_upLowers (st : ℝ → ℝ → Prop) : (floorMotion st).UpLowers := by
  intro x y hy
  rw [floorMotion, ofTotal, Part.mem_some_iff] at hy
  subst hy; exact Int.floor_le x

/-- `Statement:` the UP of `floorMotion st` does not raise. -/
theorem floor_not_upRaises (st : ℝ → ℝ → Prop) : ¬ (floorMotion st).UpRaises := by
  intro h
  have := h (1 / 2) _ (Part.mem_some (floorR (1 / 2)))
  rw [floor_half] at this; norm_num at this

/-- `Statement:` the UP of `ceilMotion st` raises. -/
theorem ceil_upRaises (st : ℝ → ℝ → Prop) : (ceilMotion st).UpRaises := by
  intro x y hy
  rw [ceilMotion, ofTotal, Part.mem_some_iff] at hy
  subst hy; exact Int.le_ceil x

/-- `Statement:` the UP of `ceilMotion st` does not lower. -/
theorem ceil_not_upLowers (st : ℝ → ℝ → Prop) : ¬ (ceilMotion st).UpLowers := by
  intro h
  have := h (1 / 2) _ (Part.mem_some (ceilR (1 / 2)))
  rw [ceil_half] at this; norm_num at this

/-- `Statement:` the UP of `roundMotion st` neither raises nor lowers. -/
theorem round_not_upRaises_not_upLowers (st : ℝ → ℝ → Prop) :
    ¬ (roundMotion st).UpRaises ∧ ¬ (roundMotion st).UpLowers := by
  constructor
  · intro h
    have := h (2 / 5) _ (Part.mem_some (roundR (2 / 5)))
    rw [round_twoFifths] at this; norm_num at this
  · intro h
    have := h (3 / 5) _ (Part.mem_some (roundR (3 / 5)))
    rw [round_threeFifths] at this; norm_num at this

/-- `Statement:` `ceilR` is monotone. -/
theorem ceilR_mono : Monotone ceilR := fun _ _ h => Int.cast_le.2 (Int.ceil_mono h)

/-- `Statement:` `ceilR` as a Mathlib `Nucleus` on ℝ. -/
noncomputable def ceilNucleus : Nucleus ℝ where
  toFun := ceilR
  map_inf' x y := by
    rcases le_total x y with h | h
    · rw [inf_of_le_left h, inf_of_le_left (ceilR_mono h)]
    · rw [inf_of_le_right h, inf_of_le_right (ceilR_mono h)]
  idempotent' x := (ceilR_idem x).le
  le_apply' x := Int.le_ceil x

/-- `Statement:` `ofNucleus ceilNucleus st = ceilMotion st`, by `rfl`. -/
theorem ofNucleus_ceil (st : ℝ → ℝ → Prop) : ofNucleus ceilNucleus st = ceilMotion st := rfl

/-- `Statement:` no `Nucleus ℝ` has `ofNucleus` UP equal to the UP of `roundMotion st`. -/
theorem round_not_nucleus (st : ℝ → ℝ → Prop) :
    ¬ ∃ n : Nucleus ℝ, ∀ x, (roundMotion st).up x = (ofNucleus n st).up x := by
  rintro ⟨n, hn⟩
  apply (round_not_upRaises_not_upLowers st).1
  intro x y hy
  rw [hn] at hy
  exact ofNucleus_upRaises n st x y hy

/-- `Statement:` `floorMotion st` and `roundMotion st` have the same landings; the kernel of
`floorR` relates `2 / 5` and `3 / 5`, and the kernel of `roundR` does not. -/
theorem floor_round_same_landings_different_collapse (st : ℝ → ℝ → Prop) :
    (∀ y, (floorMotion st).IsLanding y ↔ (roundMotion st).IsLanding y) ∧
    (Setoid.ker floorR).r (2 / 5) (3 / 5) ∧ ¬ (Setoid.ker roundR).r (2 / 5) (3 / 5) := by
  refine ⟨fun y => by rw [floor_isLanding_iff, round_isLanding_iff], ?_, ?_⟩
  · show floorR (2 / 5) = floorR (3 / 5)
    rw [floorR, floorR, Int.floor_eq_zero_iff.2 (by constructor <;> norm_num),
      Int.floor_eq_zero_iff.2 (by constructor <;> norm_num)]
  · show ¬ roundR (2 / 5) = roundR (3 / 5)
    rw [round_twoFifths, round_threeFifths]; norm_num

/-- `Statement:` `x ↦ -x` is a `StrictIso` from `floorMotion` to `ceilMotion`, both with empty step
relation. -/
noncomputable def negFloorCeilIso :
    StrictIso (floorMotion (fun _ _ => False)) (ceilMotion (fun _ _ => False)) where
  hom := ⟨fun x => -x, fun h => h.elim, fun x => by
    show Part.some (ceilR (-x)) = (Part.some (floorR x)).map (fun x => -x)
    rw [Part.map_some, ceilR, floorR, Int.ceil_neg, Int.cast_neg]⟩
  inv := ⟨fun x => -x, fun h => h.elim, fun x => by
    show Part.some (floorR (-x)) = (Part.some (ceilR x)).map (fun x => -x)
    rw [Part.map_some, ceilR, floorR, Int.floor_neg, Int.cast_neg]⟩
  left_inv x := neg_neg x
  right_inv x := neg_neg x

/-- `Statement:` `ceilR` is the lower adjoint of `floorR`: `ceilR y ≤ x ↔ y ≤ floorR x` (Mathlib
`Int.gc_ceil_coe` composed with `Int.gc_coe_floor`). -/
theorem ceil_floor_gc : GaloisConnection ceilR floorR :=
  Int.gc_ceil_coe.compose Int.gc_coe_floor

-- Statement: `roundR`'s map is the upper adjoint of `y ↦ ⌈y⌉ - 1/2`: `round_gc`,
-- `ZeroParadox/Order/AdjointTemplate.lean` § V.

/-- `Statement:` CONTROL, `x ↦ ⌊x⌋ + 1` is not idempotent. -/
theorem shiftFloor_not_idem : ¬ ∀ x : ℝ, floorR (floorR x + 1) + 1 = floorR x + 1 := by
  intro h
  have := h 0
  simp [floorR] at this

/-- `Statement:` CONTROL, no motion on ℝ has UP `x ↦ ⌊x⌋ + 1`. -/
theorem shiftFloor_not_up :
    ¬ ∃ M : Motion ℝ, ∀ x, M.up x = Part.some (floorR x + 1) :=
  fun ⟨M, hM⟩ => shiftFloor_not_idem (idem_of_up_eq_some _ M hM)

/-! ### § II. Free reduction of words -/

section NF
variable {α : Type*} [DecidableEq α]

/-- `Statement:` the motion on `List (α × Bool)` with UP `FreeGroup.reduce` and step relation `st`. -/
def nfMotion (st : List (α × Bool) → List (α × Bool) → Prop) : Motion (List (α × Bool)) :=
  ofTotal FreeGroup.reduce (fun _ => FreeGroup.reduce.idem) st

/-- `Statement:` the landings of `nfMotion st` are the reduced words (`FreeGroup.IsReduced`). -/
theorem nf_isLanding_iff (st : List (α × Bool) → List (α × Bool) → Prop) (L : List (α × Bool)) :
    (nfMotion st).IsLanding L ↔ FreeGroup.IsReduced L := by
  rw [nfMotion, isLanding_ofTotal_iff, FreeGroup.isReduced_iff_reduce_eq]

/-- `Statement:` the landings of `nfMotion st` are the words `g.toWord` of `g : FreeGroup α`. -/
theorem nf_isLanding_iff_toWord (st : List (α × Bool) → List (α × Bool) → Prop)
    (L : List (α × Bool)) :
    (nfMotion st).IsLanding L ↔ ∃ g : FreeGroup α, g.toWord = L := by
  rw [nfMotion, isLanding_ofTotal_iff]
  exact ⟨fun h => ⟨FreeGroup.mk L, by rw [FreeGroup.toWord_mk, h]⟩,
    fun ⟨g, hg⟩ => hg ▸ FreeGroup.reduce_toWord g⟩

/-- `Statement:` the UP of `nfMotion st` lowers in the order `a ≤ b` iff `FreeGroup.Red b a`. -/
theorem nf_upLowers_red (st : List (α × Bool) → List (α × Bool) → Prop) :
    @UpLowers _ (nfMotion st) ⟨fun a b => FreeGroup.Red b a⟩ := by
  intro x y hy
  rw [nfMotion, ofTotal, Part.mem_some_iff] at hy
  subst hy; exact FreeGroup.reduce.red

/-- `Statement:` the UP of `nfMotion st` lowers in the order by word length. -/
theorem nf_upLowers_length (st : List (α × Bool) → List (α × Bool) → Prop) :
    @UpLowers _ (nfMotion st) ⟨fun a b => a.length ≤ b.length⟩ := by
  intro x y hy
  rw [nfMotion, ofTotal, Part.mem_some_iff] at hy
  subst hy; exact FreeGroup.Red.length_le FreeGroup.reduce.red

/-- `Statement:` two words have the same `FreeGroup.reduce` iff they give the same `FreeGroup.mk`. -/
theorem nf_ker_iff (L₁ L₂ : List (α × Bool)) :
    (Setoid.ker (FreeGroup.reduce (α := α))).r L₁ L₂ ↔ FreeGroup.mk L₁ = FreeGroup.mk L₂ :=
  ⟨FreeGroup.reduce.exact, FreeGroup.reduce.sound⟩

end NF

/-- `Statement:` over `Bool`, the UP of `nfMotion st` does not raise in the order
`a ≤ b` iff `FreeGroup.Red b a`. -/
theorem nf_not_upRaises_red (st : List (Bool × Bool) → List (Bool × Bool) → Prop) :
    ¬ @UpRaises _ (nfMotion st) ⟨fun a b => FreeGroup.Red b a⟩ := by
  intro h
  have := h [(true, true), (true, false)] _ (Part.mem_some _)
  change FreeGroup.Red (FreeGroup.reduce [(true, true), (true, false)]) [(true, true), (true, false)]
    at this
  have hr : FreeGroup.reduce [(true, true), (true, false)] = [] := by decide
  rw [hr, FreeGroup.Red.nil_iff] at this
  exact List.cons_ne_nil _ _ this

/-- `Statement:` CONTROL, cancel only the first adjacent inverse pair of a word. -/
def cancelFirstPair : List (Bool × Bool) → List (Bool × Bool)
  | (a, b) :: (c, d) :: t => if a = c ∧ b = !d then t else (a, b) :: cancelFirstPair ((c, d) :: t)
  | l => l

/-- `Statement:` the word `[(true, true), (true, true), (true, false), (true, false)]`. -/
def nfControlWord : List (Bool × Bool) := [(true, true), (true, true), (true, false), (true, false)]

/-- `Statement:` `cancelFirstPair` sends `nfControlWord` to `[(true, true), (true, false)]`, and that
to `[]`. -/
theorem cancelFirstPair_controlWord :
    cancelFirstPair nfControlWord = [(true, true), (true, false)] ∧
      cancelFirstPair (cancelFirstPair nfControlWord) = [] := by
  decide

/-- `Statement:` CONTROL, `cancelFirstPair` is not idempotent. -/
theorem cancelFirstPair_not_idem : ¬ ∀ L, cancelFirstPair (cancelFirstPair L) = cancelFirstPair L := by
  intro h
  have := h nfControlWord
  rw [cancelFirstPair_controlWord.2, cancelFirstPair_controlWord.1] at this
  exact absurd this (by decide)

/-- `Statement:` CONTROL, no motion has UP `cancelFirstPair`. -/
theorem cancelFirstPair_not_up :
    ¬ ∃ M : Motion (List (Bool × Bool)), ∀ x, M.up x = Part.some (cancelFirstPair x) :=
  fun ⟨M, hM⟩ => cancelFirstPair_not_idem (idem_of_up_eq_some _ M hM)

-- Statement: iterating `cancelFirstPair` to its fixed point gives `FreeGroup.reduce` on
-- `nfControlWord`.
example : FreeGroup.reduce nfControlWord = cancelFirstPair (cancelFirstPair nfControlWord) := by
  decide

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
-- `Classical.choice` is carried by the definitions `floorR`, `ceilR`, `roundR` and `nfMotion`
-- already (source not traced further); `idem_of_up_eq_some` and the `cancelFirstPair` controls
-- are at most `[propext]`.
#print axioms idem_of_up_eq_some
#print axioms floorR
#print axioms ceilR
#print axioms roundR
#print axioms floorR_idem
#print axioms ceilR_idem
#print axioms roundR_idem
#print axioms floorMotion
#print axioms ceilMotion
#print axioms roundMotion
#print axioms floor_isLanding_iff
#print axioms ceil_isLanding_iff
#print axioms round_isLanding_iff
#print axioms floor_half
#print axioms ceil_half
#print axioms round_twoFifths
#print axioms round_threeFifths
#print axioms floor_upLowers
#print axioms floor_not_upRaises
#print axioms ceil_upRaises
#print axioms ceil_not_upLowers
#print axioms round_not_upRaises_not_upLowers
#print axioms ceilR_mono
#print axioms ceilNucleus
#print axioms ofNucleus_ceil
#print axioms round_not_nucleus
#print axioms floor_round_same_landings_different_collapse
#print axioms negFloorCeilIso
#print axioms ceil_floor_gc
#print axioms shiftFloor_not_idem
#print axioms shiftFloor_not_up
#print axioms nfMotion
#print axioms nf_isLanding_iff
#print axioms nf_isLanding_iff_toWord
#print axioms nf_upLowers_red
#print axioms nf_upLowers_length
#print axioms nf_ker_iff
#print axioms nf_not_upRaises_red
#print axioms cancelFirstPair
#print axioms nfControlWord
#print axioms cancelFirstPair_controlWord
#print axioms cancelFirstPair_not_idem
#print axioms cancelFirstPair_not_up
end PurityCheck
