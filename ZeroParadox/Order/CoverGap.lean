-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): covers in an order lifted along a map are the gaps in its value set; the 2-adic norm order, the real absolute-value order, and ℝ with one point adjoined just above 0. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Givens
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-!
# Covers are gaps in the value set: the 2-adic norm order, the real absolute-value order, and ℝ with one adjoined point

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

§ I covers in a lifted order; § II its 2-adic and real instances (`ZeroParadox/Givens.lean` § II-1);
§ III `RD`, ℝ plus one point just above 0; § IV the mirror pair at 0. Long form: `CoverGap.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ### § I. Covers in a lifted order -/

/-- `Statement:` in the preorder lifted along `f` into a linear order, `a ⋖ b` iff `f a < f b` and no
value `f c` lies strictly between them. -/
theorem lift_covBy_iff {α β : Type*} [LinearOrder β] (f : α → β) (a b : α) :
    @CovBy α (Preorder.lift f).toLT a b ↔ f a < f b ∧ ∀ c, ¬ (f a < f c ∧ f c < f b) :=
  ⟨fun h => ⟨h.1, fun c hc => h.2 (c := c) hc.1 hc.2⟩,
    fun h => ⟨h.1, fun c h1 h2 => h.2 c ⟨h1, h2⟩⟩⟩

-- Statement: CONTROL, a constant map lifts to an order with no cover.
example (a b : Bool) : ¬ @CovBy Bool (Preorder.lift (fun _ : Bool => (0 : ℕ))).toLT a b :=
  fun h => lt_irrefl _ ((lift_covBy_iff _ a b).1 h).1

-- Statement: CONTROL, `f` need not be injective: under `![0, 0, 1]` on `Fin 3`, both 0 and 1 are
-- covered by 2.
example : @CovBy (Fin 3) (Preorder.lift ![0, 0, 1]).toLT 0 2 ∧
    @CovBy (Fin 3) (Preorder.lift ![0, 0, 1]).toLT 1 2 :=
  ⟨(lift_covBy_iff _ _ _).2 ⟨by decide, by decide⟩, (lift_covBy_iff _ _ _).2 ⟨by decide, by decide⟩⟩

/-! ### § II. The two absolute values -/

/-- `Statement:` in the order on `ℚ_[2]` lifted along the norm, `2 * x ⋖ x` for nonzero `x`
(through `q2_norm_gap`; the sphere form is `q2_double_covBy`). -/
theorem q2_norm_lift_covBy_double (x : ℚ_[2]) (hx : x ≠ 0) :
    @CovBy ℚ_[2] (Preorder.lift (fun y : ℚ_[2] => ‖y‖)).toLT (2 * x) x := by
  have h2n : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn : ‖(2 : ℚ_[2]) * x‖ = 2⁻¹ * ‖x‖ := by rw [norm_mul, h2n]
  refine (lift_covBy_iff (fun y : ℚ_[2] => ‖y‖) _ _).2 ⟨?_, fun c hc => ?_⟩
  · show ‖(2 : ℚ_[2]) * x‖ < ‖x‖
    rw [hn]; linarith
  · obtain ⟨h1, h2⟩ := hc
    have h1' : ‖(2 : ℚ_[2]) * x‖ < ‖c‖ := h1
    have h2' : ‖c‖ < ‖x‖ := h2
    have := q2_norm_gap (mul_ne_zero two_ne_zero hx) h1'
    rw [hn] at this; linarith

/-- `Statement:` in the order on `ℝ` lifted along the absolute value, no pair is a cover. -/
theorem real_abs_lift_no_covBy (a b : ℝ) :
    ¬ @CovBy ℝ (Preorder.lift (fun x : ℝ => |x|)).toLT a b := by
  intro h
  obtain ⟨hab, hn⟩ := (lift_covBy_iff _ a b).1 h
  have hab' : |a| < |b| := hab
  have hm : 0 ≤ (|a| + |b|) / 2 := by positivity
  refine hn ((|a| + |b|) / 2) ⟨?_, ?_⟩
  · show |a| < |(|a| + |b|) / 2|
    rw [abs_of_nonneg hm]; linarith
  · show |(|a| + |b|) / 2| < |b|
    rw [abs_of_nonneg hm]; linarith

/-- `Statement:` in the order on `ℚ_[2]` lifted along the norm, 0 of `ℚ_[2]` is covered by nothing
(the sphere form is `q2_zero_not_firstStep`). -/
theorem q2_norm_zero_no_cover (y : ℚ_[2]) :
    ¬ @CovBy ℚ_[2] (Preorder.lift (fun y : ℚ_[2] => ‖y‖)).toLT 0 y := by
  intro h
  obtain ⟨h0, hn⟩ := (lift_covBy_iff _ 0 y).1 h
  have h0' : ‖(0 : ℚ_[2])‖ < ‖y‖ := h0
  rw [norm_zero] at h0'
  have h2n : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have hy2 : ‖(2 : ℚ_[2]) * y‖ = 2⁻¹ * ‖y‖ := by rw [norm_mul, h2n]
  refine hn (2 * y) ⟨?_, ?_⟩
  · show ‖(0 : ℚ_[2])‖ < ‖(2 : ℚ_[2]) * y‖
    rw [norm_zero, hy2]; positivity
  · show ‖(2 : ℚ_[2]) * y‖ < ‖y‖
    rw [hy2]; linarith

#check @q2_norm_gap      -- Statement: no 2-adic norm lies strictly between `‖x‖` and `2 * ‖x‖`, `x ≠ 0`
#check @real_norm_dense  -- Statement: between any two positive reals lies a real absolute value

/-! ### § III. `RD`: the reals with one point adjoined just above 0 -/

/-- `Statement:` the subtype of `ℝ ×ₗ Bool` holding every `(r, false)` and the one point `(0, true)`. -/
abbrev RD : Type := {p : ℝ ×ₗ Bool // (ofLex p).2 = false ∨ (ofLex p).1 = 0}

/-- `Statement:` the real `r` in `RD`, as `(r, false)`. -/
def RD.emb (r : ℝ) : RD := ⟨toLex (r, false), Or.inl rfl⟩

/-- `Statement:` the adjoined point `(0, true)` of `RD`. -/
def RD.delta : RD := ⟨toLex ((0 : ℝ), true), Or.inr rfl⟩

/-- `Statement:` the order of `RD` is lexicographic. -/
theorem RD.lt_iff (a b : RD) :
    a < b ↔ (ofLex a.1).1 < (ofLex b.1).1 ∨
      ((ofLex a.1).1 = (ofLex b.1).1 ∧ (ofLex a.1).2 < (ofLex b.1).2) :=
  Prod.Lex.lt_iff

/-- `Statement:` `RD.emb` is strictly monotone and reflects `<`. -/
theorem RD.emb_lt_emb (r s : ℝ) : RD.emb r < RD.emb s ↔ r < s := by
  rw [RD.lt_iff]
  simp [RD.emb]

-- Statement: in Mathlib's `ℝ ×ₗ Bool`, every `(x, false)` is covered by `(x, true)`
-- (`Prod.Lex.toLex_covBy_toLex_iff`); `RD` keeps that pair only at `x = 0`.
example (x : ℝ) : toLex (x, false) ⋖ toLex (x, true) :=
  Prod.Lex.toLex_covBy_toLex_iff.2 (Or.inl ⟨rfl, by decide⟩)

/-- `Statement:` in `RD`, `emb 0 ⋖ delta`: the `ℝ ×ₗ Bool` cover at 0, restricted along the subtype
embedding (`CovBy.of_image`). -/
theorem zero_covBy_delta : RD.emb 0 ⋖ RD.delta :=
  CovBy.of_image (OrderEmbedding.subtype _)
    (Prod.Lex.toLex_covBy_toLex_iff.2 (Or.inl ⟨rfl, by decide⟩))

/-- `Statement:` in `RD`, `delta` is covered by nothing. -/
theorem delta_covers_nothing_above (b : RD) : ¬ RD.delta ⋖ b := by
  obtain ⟨p, hb⟩ := b
  intro h
  have hlt := (RD.lt_iff _ _).1 h.1
  simp only [RD.delta, ofLex_toLex] at hlt
  have hx : 0 < (ofLex p).1 := by
    rcases hlt with h' | ⟨-, h'⟩
    · exact h'
    · exact absurd h' (by simp)
  refine h.2 (c := RD.emb ((ofLex p).1 / 2)) ?_ ?_
  · exact (RD.lt_iff _ _).2 (Or.inl (by simp only [RD.delta, RD.emb, ofLex_toLex]; linarith))
  · exact (RD.lt_iff _ _).2 (Or.inl (by simp only [RD.emb, ofLex_toLex]; linarith))

/-- `Statement:` the only covering pair in `RD` is `emb 0 ⋖ delta`. -/
theorem rd_unique_cover (a b : RD) (h : a ⋖ b) : a = RD.emb 0 ∧ b = RD.delta := by
  obtain ⟨p, ha⟩ := a
  obtain ⟨q, hb⟩ := b
  rcases (RD.lt_iff _ _).1 h.1 with hxy | ⟨e, hst⟩
  · exfalso
    refine h.2 (c := RD.emb (((ofLex p).1 + (ofLex q).1) / 2))
      ((RD.lt_iff _ _).2 (Or.inl ?_)) ((RD.lt_iff _ _).2 (Or.inl ?_))
    · simp only [RD.emb, ofLex_toLex]; linarith
    · simp only [RD.emb, ofLex_toLex]; linarith
  · have hs : (ofLex p).2 = false := by
      revert hst; cases (ofLex p).2 <;> cases (ofLex q).2 <;> simp
    have ht : (ofLex q).2 = true := by
      revert hst; cases (ofLex p).2 <;> cases (ofLex q).2 <;> simp
    have hy : (ofLex q).1 = 0 := hb.resolve_left (by rw [ht]; simp)
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · show p = toLex ((0 : ℝ), false)
      rw [← toLex_ofLex p]; congr 1; exact Prod.ext (e.trans hy) hs
    · show q = toLex ((0 : ℝ), true)
      rw [← toLex_ofLex q]; congr 1; exact Prod.ext hy ht

-- Statement: CONTROL, take the upper point to be the real 1/2 instead of the adjoined one: no cover.
example : ¬ RD.emb 0 ⋖ RD.emb (1 / 2) := fun h =>
  h.2 (c := RD.emb (1 / 4)) ((RD.emb_lt_emb _ _).2 (by norm_num))
    ((RD.emb_lt_emb _ _).2 (by norm_num))

-- Statement: read in the dual order, the same pair is a cover onto `emb 0` from the adjoined side.
example : OrderDual.toDual RD.delta ⋖ OrderDual.toDual (RD.emb 0) := zero_covBy_delta.toDual

-- Statement: in `ℝ` itself 0 has no first step (`axb1_fails_everywhere_iff_dense`), ordered fields
-- refuse a least positive element (`f_snap_impossible`), and `ℝ` carries no `UpAndOver`.
example : ¬ HasFirstStep (0 : ℝ) := axb1_fails_everywhere_iff_dense.1 inferInstance 0
example : ¬ ∃ e : ℝ, 0 < e ∧ ¬ ∃ d : ℝ, 0 < d ∧ d < e := f_snap_impossible
example : IsEmpty (UpAndOver ℝ) := UpAndOver.isEmpty_of_denselyOrdered
-- Reading: CARRIER, a one-point discretization: adjoining `delta` puts one cover into `ℝ`, at 0, and
-- leaves the order dense everywhere else (`rd_unique_cover`). `delta` carries no arithmetic.

/-! ### § IV. The mirror pair at 0 -/

/-- `Statement:` in the norm order on `ℚ_[2]`, 0 of `ℚ_[2]` has no first step; in `RD`, `emb 0` has
one, and it is the only cover of `RD`. -/
theorem cover_at_zero_mirror :
    ¬ @HasFirstStep ℚ_[2] (Preorder.lift (fun y : ℚ_[2] => ‖y‖)).toLT 0 ∧
      HasFirstStep (RD.emb 0) ∧ ∀ a b : RD, a ⋖ b → a = RD.emb 0 ∧ b = RD.delta :=
  ⟨fun ⟨y, hy⟩ => q2_norm_zero_no_cover y hy, ⟨_, zero_covBy_delta⟩, rd_unique_cover⟩
-- Reading: CARRIER. The 2-adic norm order has a cover at every doubling step off 0
-- (`q2_norm_lift_covBy_double`) and none at 0; `RD` has one at 0 and none anywhere else.

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms lift_covBy_iff
#print axioms q2_norm_lift_covBy_double
#print axioms real_abs_lift_no_covBy
#print axioms q2_norm_zero_no_cover
#print axioms RD
#print axioms RD.emb
#print axioms RD.delta
#print axioms RD.lt_iff
#print axioms RD.emb_lt_emb
#print axioms zero_covBy_delta
#print axioms delta_covers_nothing_above
#print axioms rd_unique_cover
#print axioms cover_at_zero_mirror
end PurityCheck
