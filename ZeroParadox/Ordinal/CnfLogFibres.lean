-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the fibres of B6's log-depth `cnfLogDepth` below ε₀ are the half-open tower intervals; it is P8's tower rank minus one, so `cnf_log_encode` is half of `cnf_encode`, is not injective, and has no left inverse. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Ordinal.B6_CanonicalCNF
import Mathlib.Tactic

/-!
# The fibres of the ordinal log-depth encoding

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I the fibres of `cnfLogDepth` are the tower intervals; § II `cnfRank = cnfLogDepth + 1`; § III no
left inverse, and the retraction onto the tower. Long form: `CnfLogFibres.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Ordinal

/-! ### § I. Fibres -/

/-- `Statement:` the ω-tower stage `(ω^·)^[n] 0` in `Ordinal`. -/
noncomputable abbrev omegaTower (n : ℕ) : Ordinal := (fun a => ω ^ a)^[n] 0

/-- `Statement:` for every ordinal `α`, `(Ordinal.log ω)^[m] α = 0 ↔ α < omegaTower (m + 1)`. -/
theorem iterate_log_eq_zero_iff (m : ℕ) (α : Ordinal) :
    (fun a => Ordinal.log ω a)^[m] α = 0 ↔ α < omegaTower (m + 1) := by
  induction m generalizing α with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add, omegaTower, Function.iterate_one,
      Ordinal.opow_zero]
    exact (Order.lt_one_iff).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases eq_or_ne α 0 with rfl | h0
    · rw [Ordinal.log_zero_right]
      constructor <;> intro _
      · show (0 : Ordinal) < (fun a => ω ^ a)^[m + 1 + 1] 0
        rw [Function.iterate_succ_apply']; exact Ordinal.opow_pos _ Ordinal.omega0_pos
      · show (0 : Ordinal) < (fun a => ω ^ a)^[m + 1] 0
        rw [Function.iterate_succ_apply']; exact Ordinal.opow_pos _ Ordinal.omega0_pos
    · show _ ↔ α < (fun a => ω ^ a)^[m + 1 + 1] 0
      rw [Function.iterate_succ_apply', Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 h0]

/-- `Statement:` `cnfLogDepth α = n ↔ omegaTower n ≤ α ∧ α < omegaTower (n + 1)`. -/
theorem cnfLogDepth_eq_iff (α : {α : Ordinal // α < ε₀}) (n : ℕ) :
    cnfLogDepth α = n ↔ omegaTower n ≤ α.1 ∧ α.1 < omegaTower (n + 1) := by
  unfold cnfLogDepth
  rw [Nat.find_eq_iff, iterate_log_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    cases n with
    | zero => exact zero_le
    | succ k =>
      have := h2 k (Nat.lt_succ_self k)
      rw [iterate_log_eq_zero_iff] at this
      exact not_lt.1 this
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun m hm h => ?_⟩
    rw [iterate_log_eq_zero_iff] at h
    have hmono : omegaTower (m + 1) ≤ omegaTower n := tower_monotone (by omega)
    exact absurd (lt_of_lt_of_le h hmono) (not_lt.2 h1)

/-- `Statement:` `cnfLogDepth (towerOrd k) = k`; the equality form of `k_le_cnfLogDepth`. -/
theorem cnfLogDepth_towerOrd (k : ℕ) : cnfLogDepth (towerOrd k) = k := by
  rw [cnfLogDepth_eq_iff]
  refine ⟨le_rfl, ?_⟩
  show (fun a => ω ^ a)^[k] 0 < (fun a => ω ^ a)^[k + 1] 0
  rw [Function.iterate_succ_apply']
  exact self_lt_omega0_opow (iterate_omega0_opow_lt_epsilon_zero k)

/-! ### § II. Against P8 -/

/-- `Statement:` `cnfRank α = cnfLogDepth α + 1`. -/
theorem cnfRank_eq_cnfLogDepth_succ (α : {α : Ordinal // α < ε₀}) :
    cnfRank α = cnfLogDepth α + 1 := by
  unfold cnfRank
  rw [Nat.find_eq_iff]
  have hs := Nat.find_spec (logDepthExists α.1 α.2)
  rw [iterate_log_eq_zero_iff] at hs
  refine ⟨hs, fun m hm h => ?_⟩
  cases m with
  | zero => exact absurd h (not_lt.2 (zero_le))
  | succ k =>
    have hk : k < cnfLogDepth α := by unfold cnfLogDepth at *; omega
    have := Nat.find_min (logDepthExists α.1 α.2) hk
    rw [iterate_log_eq_zero_iff] at this
    exact this h

/-- `Statement:` `cnf_encode α = 2 * cnf_log_encode α`. -/
theorem cnf_encode_eq_two_mul (α : {α : Ordinal // α < ε₀}) :
    cnf_encode α = 2 * cnf_log_encode α := by
  rw [cnf_encode, cnf_log_encode, cnfRank_eq_cnfLogDepth_succ, pow_succ, mul_comm]

/-! ### § III. Not injective; the retraction onto the tower -/

/-- `Statement:` `(1 : Ordinal) < ε₀`. -/
theorem one_lt_epsilon0_ord : (1 : Ordinal) < ε₀ := by
  exact_mod_cast Ordinal.natCast_lt_epsilon 1 0

/-- `Statement:` `(2 : Ordinal) < ε₀`. -/
theorem two_lt_epsilon0_ord : (2 : Ordinal) < ε₀ := by
  exact_mod_cast Ordinal.natCast_lt_epsilon 2 0

/-- `Statement:` `cnf_log_encode` sends 1 and 2 to the same point of ℤ_[2] (both have log-depth 1). -/
theorem cnf_log_encode_one_eq_two :
    cnf_log_encode ⟨1, one_lt_epsilon0_ord⟩ = cnf_log_encode ⟨2, two_lt_epsilon0_ord⟩ := by
  have h1 : cnfLogDepth ⟨1, one_lt_epsilon0_ord⟩ = 1 := by
    rw [cnfLogDepth_eq_iff]
    refine ⟨by simp [omegaTower], ?_⟩
    show (1 : Ordinal) < (fun a => ω ^ a)^[2] 0
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Ordinal.opow_zero,
      Ordinal.opow_one]
    exact Ordinal.one_lt_omega0
  have h2 : cnfLogDepth ⟨2, two_lt_epsilon0_ord⟩ = 1 := by
    rw [cnfLogDepth_eq_iff]
    refine ⟨?_, ?_⟩
    · show (fun a => ω ^ a)^[1] 0 ≤ (2 : Ordinal)
      simp only [Function.iterate_one, Ordinal.opow_zero]; exact one_le_two
    · show (2 : Ordinal) < (fun a => ω ^ a)^[2] 0
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Ordinal.opow_zero,
        Ordinal.opow_one]
      exact_mod_cast Ordinal.natCast_lt_omega0 2
  rw [cnf_log_encode, cnf_log_encode, h1, h2]

/-- `Statement:` `cnf_log_encode` is not injective. -/
theorem cnf_log_encode_not_injective : ¬ Function.Injective cnf_log_encode := by
  intro h
  have := congrArg Subtype.val (h cnf_log_encode_one_eq_two)
  exact absurd this (by norm_num)

/-- `Statement:` `cnf_log_encode` has no left inverse. -/
theorem cnf_log_encode_no_left_inverse :
    ¬ ∃ g : ℤ_[2] → {α : Ordinal // α < ε₀}, Function.LeftInverse g cnf_log_encode :=
  fun ⟨_, hg⟩ => cnf_log_encode_not_injective hg.injective

/-- `Statement:` CONTROL, `cnf_encode` is not injective either (same pair). -/
theorem cnf_encode_not_injective : ¬ Function.Injective cnf_encode := by
  intro h
  have hc : cnf_encode ⟨1, one_lt_epsilon0_ord⟩ = cnf_encode ⟨2, two_lt_epsilon0_ord⟩ := by
    rw [cnf_encode_eq_two_mul, cnf_encode_eq_two_mul, cnf_log_encode_one_eq_two]
  have := congrArg Subtype.val (h hc)
  exact absurd this (by norm_num)

/-- `Statement:` the 2-adic valuation of `cnf_log_encode α` is `cnfLogDepth α`. -/
theorem valuation_cnf_log_encode (α : {α : Ordinal // α < ε₀}) :
    (cnf_log_encode α).valuation = cnfLogDepth α := by
  have two_val : (2 : ℤ_[2]).valuation = 1 := by
    rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from Nat.cast_ofNat.symm]
    exact PadicInt.valuation_p
  rw [cnf_log_encode, PadicInt.valuation_pow, two_val, mul_one]

/-- `Statement:` `x ↦ towerOrd x.valuation`, from ℤ_[2] to the ordinals below ε₀. -/
noncomputable def cnfLogBack (x : ℤ_[2]) : {α : Ordinal // α < ε₀} := towerOrd x.valuation

/-- `Statement:` on tower stages, `cnfLogBack` inverts `cnf_log_encode`. -/
theorem cnfLogBack_on_tower (k : ℕ) : cnfLogBack (cnf_log_encode (towerOrd k)) = towerOrd k := by
  rw [cnfLogBack, valuation_cnf_log_encode, cnfLogDepth_towerOrd]

/-- `Statement:` for every `α` below ε₀, `cnfLogBack (cnf_log_encode α) ≤ α < omegaTower (v + 1)`,
where `v` is the valuation of `cnf_log_encode α`: the tower stage at or below `α`. -/
theorem cnfLogBack_is_floor (α : {α : Ordinal // α < ε₀}) :
    (cnfLogBack (cnf_log_encode α)).1 ≤ α.1 ∧
      α.1 < omegaTower ((cnf_log_encode α).valuation + 1) := by
  rw [cnfLogBack, valuation_cnf_log_encode]
  exact (cnfLogDepth_eq_iff α _).1 rfl

/-- `Statement:` the range of `cnf_log_encode` is `{2 ^ n | n : ℕ}`. -/
theorem range_cnf_log_encode :
    Set.range cnf_log_encode = Set.range (fun n : ℕ => (2 : ℤ_[2]) ^ n) := by
  ext x; constructor
  · rintro ⟨α, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨towerOrd n, by rw [cnf_log_encode, cnfLogDepth_towerOrd]⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
-- Every footprint is `[propext, Classical.choice, Quot.sound]`; the definition `omegaTower`, over
-- Mathlib's `Ordinal`, already carries it.
#print axioms omegaTower
#print axioms iterate_log_eq_zero_iff
#print axioms cnfLogDepth_eq_iff
#print axioms cnfLogDepth_towerOrd
#print axioms cnfRank_eq_cnfLogDepth_succ
#print axioms cnf_encode_eq_two_mul
#print axioms one_lt_epsilon0_ord
#print axioms two_lt_epsilon0_ord
#print axioms cnf_log_encode_one_eq_two
#print axioms cnf_log_encode_not_injective
#print axioms cnf_log_encode_no_left_inverse
#print axioms cnf_encode_not_injective
#print axioms valuation_cnf_log_encode
#print axioms cnfLogBack
#print axioms cnfLogBack_on_tower
#print axioms cnfLogBack_is_floor
#print axioms range_cnf_log_encode
end PurityCheck
