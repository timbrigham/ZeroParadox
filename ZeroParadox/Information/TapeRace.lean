-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the pointwise join of two tapes has the earlier first hitting time, and its run is Mathlib's race `Computation.orElse` of the two runs; on `End` the join has the minimum depth; the meet has no such law. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.TapeHalting
import Mathlib.Tactic

/-!
# The join of two tapes is the race of their runs

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I the meet `ninfMin` on `NInf`; § II join of tapes, earlier hitting time, `<|>` of runs; § III the
same on `End` with depth; § IV controls on the meet. Long form: `TapeRace.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open NInf OrderDual

/-! ### § I. The meet on `NInf` -/

/-- `Statement:` the pointwise `&&` of two elements of `NInf`. -/
def ninfMin (x y : NInf) : NInf :=
  ⟨fun n => x.1 n && y.1 n, fun i h => by
    simp only [Bool.and_eq_true] at h ⊢; exact ⟨x.2 i h.1, y.2 i h.2⟩⟩

/-- `Statement:` `x` with its first entry dropped, `n ↦ x (n + 1)`. -/
def ninfShift (x : NInf) : NInf := ⟨fun n => x.1 (n + 1), fun _ h => x.2 _ h⟩

/-- `Statement:` if `x` is `true` at 0, `succ (ninfShift x) = x`. -/
theorem succ_ninfShift (x : NInf) (h : x.1 0 = true) : succ (ninfShift x) = x :=
  ext fun i => by cases i with
    | zero => exact h.symm
    | succ j => rfl

/-- `Statement:` if `x` is `false` at 0, `x = ofNat 0`. -/
theorem eq_ofNat_zero_of (x : NInf) (h : x.1 0 = false) : x = ofNat 0 :=
  ext fun i => by rw [false_ge x h i (Nat.zero_le i)]; simp [ofNat]

/-- `Statement:` `toComp (ofNat 0)` is `Computation.pure ()`. -/
theorem toComp_ofNat_zero : toComp (ofNat 0) = Computation.pure () :=
  Subtype.ext (funext fun n => by
    show (bif decide (n < 0) then none else some ()) = some ()
    simp)

/-- `Statement:` `ninfMin (ofNat 0) y = ofNat 0`. -/
theorem ninfMin_ofNat_zero_left (y : NInf) : ninfMin (ofNat 0) y = ofNat 0 :=
  ext fun i => by simp [ninfMin, ofNat]

/-- `Statement:` `ninfMin x (ofNat 0) = ofNat 0`. -/
theorem ninfMin_ofNat_zero_right (x : NInf) : ninfMin x (ofNat 0) = ofNat 0 :=
  ext fun i => by simp [ninfMin, ofNat]

/-- `Statement:` `ninfMin (succ x) (succ y) = succ (ninfMin x y)`. -/
theorem ninfMin_succ (x y : NInf) : ninfMin (succ x) (succ y) = succ (ninfMin x y) :=
  ext fun i => by cases i <;> rfl

/-- `Statement:` `ninfMin x y ≤ x`. -/
theorem ninfMin_le_left (x y : NInf) : ninfMin x y ≤ x := by
  rw [le_def]; intro i h; simp only [ninfMin, Bool.and_eq_true] at h; exact h.1

/-- `Statement:` `ninfMin x y ≤ y`. -/
theorem ninfMin_le_right (x y : NInf) : ninfMin x y ≤ y := by
  rw [le_def]; intro i h; simp only [ninfMin, Bool.and_eq_true] at h; exact h.2

/-- `Statement:` `z ≤ x` and `z ≤ y` give `z ≤ ninfMin x y`; with the two lemmas above, `ninfMin` is
the greatest lower bound in `NInf`. -/
theorem le_ninfMin {z x y : NInf} (hx : z ≤ x) (hy : z ≤ y) : z ≤ ninfMin x y := by
  rw [le_def] at *; intro i h
  show (x.1 i && y.1 i) = true
  rw [hx i h, hy i h]; rfl

/-! ### § II. Join of tapes, earlier hitting time, race of runs -/

/-- `Statement:` the first hitting time of the pointwise join of two tapes is `ninfMin` of theirs. -/
theorem det_sup (r r' : ℕ → Bool) : det (r ⊔ r') = ninfMin (det r) (det r') := ext fun n => by
  show detSeq (r ⊔ r') n = (detSeq r n && detSeq r' n)
  apply Bool.eq_iff_iff.2
  rw [Bool.and_eq_true, detSeq_eq_true_iff, detSeq_eq_true_iff, detSeq_eq_true_iff]
  simp only [Pi.sup_apply, Bool.sup_eq_bor, Bool.or_eq_false_iff]
  exact ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩,
    fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩

/-- `Statement:` the run of `ninfMin x y` is Mathlib's `toComp x <|> toComp y`
(`Computation.orElse`). -/
theorem toComp_ninfMin (x y : NInf) : toComp (ninfMin x y) = (toComp x <|> toComp y) := by
  apply Computation.eq_of_bisim
    (fun c₁ c₂ => ∃ x y : NInf, c₁ = toComp (ninfMin x y) ∧ c₂ = (toComp x <|> toComp y))
  · rintro s s' ⟨x, y, rfl, rfl⟩
    cases hx : x.1 0 with
    | false =>
      rw [eq_ofNat_zero_of x hx, ninfMin_ofNat_zero_left, toComp_ofNat_zero,
        Computation.ret_orElse]
      rfl
    | true =>
      cases hy : y.1 0 with
      | false =>
        rw [eq_ofNat_zero_of y hy, ninfMin_ofNat_zero_right, toComp_ofNat_zero,
          ← succ_ninfShift x hx, toComp_succ, Computation.orElse_pure]
        rfl
      | true =>
        rw [← succ_ninfShift x hx, ← succ_ninfShift y hy, ninfMin_succ, toComp_succ, toComp_succ,
          toComp_succ, Computation.orElse_think, Computation.destruct_think,
          Computation.destruct_think]
        exact ⟨_, _, rfl, rfl⟩
  · exact ⟨x, y, rfl, rfl⟩

/-- `Statement:` the run of the first hitting time of `r ⊔ r'` is the `<|>` of the two runs. -/
theorem toComp_det_sup (r r' : ℕ → Bool) :
    toComp (det (r ⊔ r')) = (toComp (det r) <|> toComp (det r')) := by
  rw [det_sup, toComp_ninfMin]

/-! ### § III. On `End` -/

/-- `Statement:` on `End`, `endVal (x ⊔ y) = min (endVal x) (endVal y)` (from `endVal_gc`). -/
theorem endVal_sup (x y : End) : endVal (x ⊔ y) = min (endVal x) (endVal y) := by
  have h := congrArg ofDual (endVal_gc.l_sup (a₁ := x) (a₂ := y))
  exact (by simpa using h : endVal (x ⊔ y) = endVal x ⊓ endVal y)

/-- `Statement:` for `x y : End`: `x ≤ y` gives `endVal y ≤ endVal x`; the join has the minimum
`endVal`; the run of the join's digit tape is the `<|>` of the two runs; the run of `x`'s digit tape
halts at step `n` iff `endVal x = n`; and it never halts iff `endVal x = ⊤`. `Reading:` width, the
pointwise order on tapes, and depth, the waiting time, in one statement: join is minimum is race. -/
theorem one_tape_width_depth (x y : End) :
    (x ≤ y → endVal y ≤ endVal x) ∧
    endVal (x ⊔ y) = min (endVal x) (endVal y) ∧
    toComp (det (tapeIso (x ⊔ y))) = (toComp (det (tapeIso x)) <|> toComp (det (tapeIso y))) ∧
    (∀ n : ℕ, Computation.Results (toComp (det (tapeIso x))) () n ↔ endVal x = n) ∧
    (¬ (toComp (det (tapeIso x))).Terminates ↔ endVal x = ⊤) := by
  refine ⟨fun h => endVal_antitone h, endVal_sup x y, ?_, fun n => endVal_results_iff x n, ?_⟩
  · rw [tapeIso.map_sup, toComp_det_sup]
  · rw [(endVal_not_terminates_iff x).1, (endVal_not_terminates_iff x).2]

/-! ### § IV. Controls -/

/-- `Statement:` CONTROL, the tapes firing only at 0 and only at 1 each halt, and the run of their
pointwise meet, ⊥ of `ℕ → Bool`, does not. -/
theorem meet_not_max :
    (toComp (det fun k => decide (k = 0))).Terminates ∧
    (toComp (det fun k => decide (k = 1))).Terminates ∧
    ¬ (toComp (det ((fun k => decide (k = 0)) ⊓ fun k => decide (k = 1)))).Terminates := by
  refine ⟨(toComp_det_terminates_iff _).2 ⟨0, rfl⟩, (toComp_det_terminates_iff _).2 ⟨1, rfl⟩, ?_⟩
  rw [toComp_det_terminates_iff]
  rintro ⟨k, hk⟩
  simp only [Pi.inf_apply, Bool.inf_eq_band, Bool.and_eq_true, decide_eq_true_eq] at hk
  omega

/-- `Statement:` CONTROL, at that pair the run of the meet differs from the `<|>` of the two runs. -/
theorem race_is_join_not_meet :
    toComp (det ((fun k => decide (k = 0)) ⊓ fun k => decide (k = 1))) ≠
      (toComp (det fun k => decide (k = 0)) <|> toComp (det fun k => decide (k = 1))) := by
  intro h
  have := meet_not_max.2.2
  rw [h, ← toComp_det_sup] at this
  exact this ((toComp_det_terminates_iff _).2 ⟨0, by simp⟩)

-- Statement: CONTROL, ⊥ of `ℕ → Bool` is an identity for the `<|>`: its run never halts.
example (r : ℕ → Bool) : toComp (det (⊥ ⊔ r)) = toComp (det r) := by
  rw [toComp_det_sup, det_poles.1]
  exact (toComp_infty ▸ Computation.empty_orElse _ :)

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
-- `Classical.choice` enters only through `endVal` (`endVal_sup`, `one_tape_width_depth`) and
-- through `race_is_join_not_meet`; the tape and `NInf` statements carry at most
-- `[propext, Quot.sound]`.
#print axioms ninfMin
#print axioms ninfShift
#print axioms succ_ninfShift
#print axioms eq_ofNat_zero_of
#print axioms toComp_ofNat_zero
#print axioms ninfMin_ofNat_zero_left
#print axioms ninfMin_ofNat_zero_right
#print axioms ninfMin_succ
#print axioms ninfMin_le_left
#print axioms ninfMin_le_right
#print axioms le_ninfMin
#print axioms det_sup
#print axioms toComp_ninfMin
#print axioms toComp_det_sup
#print axioms endVal_sup
#print axioms one_tape_width_depth
#print axioms meet_not_max
#print axioms race_is_join_not_meet
end PurityCheck
