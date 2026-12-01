-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the floor base-2 logarithm of the 2-adic norm is minus the 2-adic valuation, on all of ℤ_[2] with 0 sent to ⊥ of `WithBot ℤ`; it loses nothing on the 2-adic norm image and is lossy on ℝ. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.Dial
import Mathlib.Tactic

/-!
# The rounded 2-adic norm is minus the valuation

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I `log2WithBot ‖x‖` is minus `q2Val x` on all of ℤ_[2], with its range; § II lossless on the
2-adic norm image `N2`, lossy on ℝ (controls). Long form: `RoundedNorm.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open OrderDual Set

/-! ### § I. The identity -/

/-- `Statement:` ⊤ of `ℕ∞` goes to ⊥ of `WithBot ℤ`, and `n` to `-n`. -/
noncomputable def negENat (e : ℕ∞) : WithBot ℤ :=
  if e = ⊤ then ⊥ else ((-(e.toNat : ℤ) : ℤ) : WithBot ℤ)

/-- `Statement:` `negENat ⊤ = ⊥`. -/
theorem negENat_top : negENat ⊤ = ⊥ := by simp [negENat]

/-- `Statement:` `negENat n = -n` for `n : ℕ`. -/
theorem negENat_coe (n : ℕ) : negENat (n : ℕ∞) = ((-(n : ℤ) : ℤ) : WithBot ℤ) := by
  simp [negENat]

/-- `Statement:` `negENat` is strictly antitone. -/
theorem negENat_strictAnti : StrictAnti negENat := by
  intro a b hab
  induction b using ENat.recTopCoe with
  | top =>
    induction a using ENat.recTopCoe with
    | top => exact absurd hab (lt_irrefl _)
    | coe m => rw [negENat_top, negENat_coe]; exact WithBot.bot_lt_coe _
  | coe n =>
    induction a using ENat.recTopCoe with
    | top => exact absurd hab (not_lt.2 le_top)
    | coe m =>
      rw [negENat_coe, negENat_coe]
      have : m < n := by exact_mod_cast hab
      exact WithBot.coe_lt_coe.2 (by omega)

/-- `Statement:` `negENat e ≤ 0`. -/
theorem negENat_le_zero (e : ℕ∞) : negENat e ≤ 0 := by
  induction e using ENat.recTopCoe with
  | top => rw [negENat_top]; exact bot_le
  | coe n => rw [negENat_coe]; exact WithBot.coe_le_coe.2 (by omega)

/-- `Statement:` `log2WithBot` of `e2 (toDual e)` is `negENat e`, for every `e : ℕ∞`, ⊤ included. -/
theorem log2WithBot_e2 (e : ℕ∞) :
    log2WithBot ((e2 (toDual e) : NNReal) : ℝ) = negENat e := by
  induction e using ENat.recTopCoe with
  | top =>
    rw [e2_toDual_top, negENat_top]
    show log2WithBot (((0 : NNReal)) : ℝ) = ⊥
    simp [log2WithBot]
  | coe n =>
    have hpos : (0 : ℝ) < ((e2 (toDual (n : ℕ∞)) : NNReal) : ℝ) := by
      rw [e2_toDual_coe]; simp only; positivity
    simp only [log2WithBot, hpos, ↓reduceIte]
    rw [log2_e2_toDual_coe, negENat_coe]

/-- `Statement:` for every `x : ℤ_[2]`, 0 of ℤ_[2] included, `log2WithBot ‖x‖ = negENat (q2Val x)`;
at 0 both sides are ⊥ of `WithBot ℤ`. -/
theorem log2WithBot_norm_eq (x : ℤ_[2]) : log2WithBot ‖x‖ = negENat (q2Val x) := by
  have h := congrArg (fun y : N2 => ((y : NNReal) : ℝ)) (normN2_eq_e2_q2Val x)
  simp only [normN2, coe_nnnorm] at h
  rw [h, log2WithBot_e2]

/-- `Statement:` for nonzero `x : ℚ_[2]`, `Int.log 2 ‖x‖ = WithZero.log (Padic.mulValuation x)`. -/
theorem log2_norm_eq_log_mulValuation {x : ℚ_[2]} (hx : x ≠ 0) :
    Int.log 2 ‖x‖ = WithZero.log (Padic.mulValuation x) := by
  rw [Padic.norm_eq_zpow_log_mulValuation hx]
  exact Int.log_zpow (R := ℝ) (b := 2) (by norm_num) _

/-- `Statement:` the range of `x ↦ log2WithBot ‖x‖` over ℤ_[2] is `Iic 0` in `WithBot ℤ`. -/
theorem range_log2WithBot_norm :
    Set.range (fun x : ℤ_[2] => log2WithBot ‖x‖) = Set.Iic (0 : WithBot ℤ) := by
  ext a
  simp only [mem_range, mem_Iic]
  constructor
  · rintro ⟨x, rfl⟩
    rw [log2WithBot_norm_eq]; exact negENat_le_zero _
  · intro ha
    induction a using WithBot.recBotCoe with
    | bot => exact ⟨0, by rw [log2WithBot_norm_eq, q2Val_bot, negENat_top]⟩
    | coe k =>
      have hk : k ≤ 0 := WithBot.coe_le_coe.1 ha
      refine ⟨((2 : ℕ) : ℤ_[2]) ^ (-k).toNat, ?_⟩
      have hn := PadicInt.norm_p_pow (p := 2) ((-k).toNat)
      have hpos : (0 : ℝ) < ‖((2 : ℕ) : ℤ_[2]) ^ (-k).toNat‖ := by rw [hn]; positivity
      simp only [log2WithBot, hpos, ↓reduceIte]
      rw [hn]
      have h := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) (-((-k).toNat : ℤ))
      push_cast at h ⊢
      rw [h]
      exact WithBot.coe_eq_coe.2 (by omega)

/-! ### § II. Lossless on the 2-adic image, lossy on ℝ -/

/-- `Statement:` on `N2`, `y ↦ log2WithBot y` is strictly monotone. -/
theorem log2WithBot_strictMono_N2 :
    StrictMono (fun y : N2 => log2WithBot ((y : NNReal) : ℝ)) := by
  intro a b hab
  have h1 := log2WithBot_e2 (ofDual (e2.symm a))
  have h2 := log2WithBot_e2 (ofDual (e2.symm b))
  simp only [toDual_ofDual, OrderIso.apply_symm_apply] at h1 h2
  simp only
  rw [h1, h2]
  have : e2.symm a < e2.symm b := e2.symm.strictMono hab
  exact negENat_strictAnti (OrderDual.ofDual_lt_ofDual.2 this)

/-- `Statement:` for `y : N2` other than ⊥ of `N2`, `2 ^ Int.log 2 y = y` and
`Int.log 2 y = Int.clog 2 y`. -/
theorem n2_rung_slot (y : N2) (hy : y ≠ ⊥) :
    (2 : ℝ) ^ Int.log 2 ((y : NNReal) : ℝ) = ((y : NNReal) : ℝ) ∧
      Int.log 2 ((y : NNReal) : ℝ) = Int.clog 2 ((y : NNReal) : ℝ) := by
  obtain ⟨r, hr | ⟨n, rfl⟩⟩ := y
  · exact absurd (Subtype.ext hr) hy
  · have h : (((2⁻¹ : NNReal) ^ n : NNReal) : ℝ) = ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
      push_cast; rw [zpow_neg, zpow_natCast, inv_pow]
    simp only
    rw [h, Int.log_zpow (R := ℝ) (b := 2) (by norm_num),
      Int.clog_zpow (R := ℝ) (b := 2) (by norm_num)]
    exact ⟨by push_cast; rfl, rfl⟩

/-- `Statement:` `Int.log 2 (3 / 2) = 0` in ℝ. -/
theorem real_log2_three_halves : Int.log 2 (3 / 2 : ℝ) = 0 :=
  (mem_log2Band_iff (by norm_num) 0).1 (by rw [log2Band]; norm_num)

/-- `Statement:` `Int.clog 2 (3 / 2) = 1` in ℝ. -/
theorem real_clog2_three_halves : Int.clog 2 (3 / 2 : ℝ) = 1 := by
  rw [← Int.neg_log_inv_eq_clog]
  have : Int.log 2 ((3 / 2 : ℝ)⁻¹) = -1 :=
    (mem_log2Band_iff (by norm_num) (-1)).1 (by rw [log2Band]; norm_num)
  rw [this]; rfl

/-- `Statement:` CONTROL for `n2_rung_slot`: at `3 / 2` in ℝ, `2 ^ Int.log 2 (3 / 2) ≠ 3 / 2` and
`Int.log 2 (3 / 2) ≠ Int.clog 2 (3 / 2)`. -/
theorem real_rung_slot_fails :
    (2 : ℝ) ^ Int.log 2 (3 / 2 : ℝ) ≠ 3 / 2 ∧ Int.log 2 (3 / 2 : ℝ) ≠ Int.clog 2 (3 / 2 : ℝ) := by
  rw [real_log2_three_halves, real_clog2_three_halves]; norm_num

/-- `Statement:` CONTROL for `log2WithBot_strictMono_N2`: `log2WithBot` is not injective on the
positive reals (1 and 3 / 2). -/
theorem real_log2WithBot_not_injective : ¬ Set.InjOn log2WithBot (Set.Ioi 0) := by
  intro h
  have h1 : log2WithBot 1 = log2WithBot (3 / 2) := by
    have a1 : (0:ℝ) < 1 := by norm_num
    have a2 : (0:ℝ) < 3 / 2 := by norm_num
    simp only [log2WithBot, a1, a2, ↓reduceIte, real_log2_three_halves]; simp
  have := h (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioi 0) h1
  norm_num at this

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
-- Every footprint is `[propext, Classical.choice, Quot.sound]`; the definition `negENat` already
-- carries it (source not traced further).
#print axioms negENat
#print axioms negENat_top
#print axioms negENat_coe
#print axioms negENat_strictAnti
#print axioms negENat_le_zero
#print axioms log2WithBot_e2
#print axioms log2WithBot_norm_eq
#print axioms log2_norm_eq_log_mulValuation
#print axioms range_log2WithBot_norm
#print axioms log2WithBot_strictMono_N2
#print axioms n2_rung_slot
#print axioms real_log2_three_halves
#print axioms real_clog2_three_halves
#print axioms real_rung_slot_fails
#print axioms real_log2WithBot_not_injective
end PurityCheck
