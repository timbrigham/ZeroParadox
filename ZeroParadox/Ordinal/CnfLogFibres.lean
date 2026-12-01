-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the fibres of B6's log-depth `cnfLogDepth` below ε₀ are the half-open tower intervals; it is P8's tower rank minus one, so `cnf_log_encode` is half of `cnf_encode`, is not injective, and has no left inverse; § IV relativizes the descent to every ordinal floor. Curated results indexed in ZeroParadox/MANIFEST.md.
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
left inverse, and the retraction onto the tower; § IV the descent to every floor `f`, its exact
depth, and why it stops at 0 of `Ordinal` and at ε₀. Long form: `CnfLogFibres.md`.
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

/-! ### § IV. Every floor: the descent to `f`, its exact depth, and why it stops there -/

universe u

/-- `Statement:` the ω-tower stage `(ω^·)^[n] (succ f)`, seeded just above the floor `f`. -/
noncomputable abbrev omegaTowerAbove (f : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  (fun a => ω ^ a)^[n] (Order.succ f)

/-- `Statement:` `omegaTowerAbove f (j + 1) = ω ^ omegaTowerAbove f j`. -/
theorem omegaTowerAbove_succ (f : Ordinal.{u}) (j : ℕ) :
    omegaTowerAbove f (j + 1) = ω ^ omegaTowerAbove f j :=
  Function.iterate_succ_apply' _ _ _

/-- `Statement:` `0 < omegaTowerAbove f n`. -/
theorem omegaTowerAbove_pos (f : Ordinal.{u}) (n : ℕ) : 0 < omegaTowerAbove f n := by
  cases n with
  | zero => exact lt_of_le_of_lt zero_le (Order.lt_succ f)
  | succ k => rw [omegaTowerAbove_succ]; exact opow_pos _ omega0_pos

/-- `Statement:` for every floor `f` and ordinal `α`,
`(Ordinal.log ω)^[m] α ≤ f ↔ α < omegaTowerAbove f m`. -/
theorem iterate_log_le_iff_lt_omegaTowerAbove (f : Ordinal.{u}) (m : ℕ) (α : Ordinal.{u}) :
    (fun a => log ω a)^[m] α ≤ f ↔ α < omegaTowerAbove f m := by
  induction m generalizing α with
  | zero => exact (Order.lt_succ_iff).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, omegaTowerAbove_succ]
    rcases eq_or_ne α 0 with rfl | h0
    · rw [log_zero_right]
      exact ⟨fun _ => opow_pos _ omega0_pos, fun _ => omegaTowerAbove_pos f m⟩
    · exact (lt_opow_iff_log_lt one_lt_omega0 h0).symm

/-- `Statement:` CONTROL, at the floor 0 of `Ordinal` this is `iterate_log_eq_zero_iff` (§ I). -/
example (m : ℕ) (α : Ordinal) :
    (fun a => log ω a)^[m] α = 0 ↔ α < omegaTower (m + 1) := by
  rw [← nonpos_iff_eq_zero, iterate_log_le_iff_lt_omegaTowerAbove, omegaTower,
    Function.iterate_succ_apply]
  simp [omegaTowerAbove]

/-- `Statement:` every fixed point `e` of `ω^·` (an epsilon number) is fixed by `Ordinal.log ω`. -/
theorem log_omega0_eq_self_of_opow_eq {e : Ordinal.{u}} (he : ω ^ e = e) : log ω e = e := by
  conv_lhs => rw [← he]
  exact log_opow one_lt_omega0 _

/-- `Statement:` the instance at ε₁: `log ω ε₁ = ε₁`. -/
example : log ω (epsilon 1 : Ordinal) = epsilon 1 := log_omega0_eq_self_of_opow_eq (omega0_opow_epsilon 1)

/-- `Statement:` for nonzero `e`, `log ω e = e ↔ ω ^ e = e`: the nonzero fixed points of
`Ordinal.log ω` are exactly the epsilon numbers. ε₀, ⊥ of `Set.Ici ε₀`, satisfies both sides; at
0, ⊥ of `Ordinal`, the left side holds and the right fails (`log_omega0_fixes_zero_and_epsilon0`),
which is what the hypothesis `e ≠ 0` excludes. -/
theorem log_omega0_eq_self_iff_opow_eq {e : Ordinal.{u}} (h0 : e ≠ 0) :
    log ω e = e ↔ ω ^ e = e :=
  ⟨fun he => le_antisymm (by have h1 := opow_log_le_self ω h0; rwa [he] at h1)
    (right_le_opow e one_lt_omega0), log_omega0_eq_self_of_opow_eq⟩

/-- `Statement:` `log ω 0 = 0 ∧ ω ^ 0 ≠ 0 ∧ log ω ε₀ = ε₀ ∧ ω ^ ε₀ = ε₀` in `Ordinal`. At 0, ⊥ of
`Ordinal`, the first is Mathlib's convention (`Ordinal.log_zero_right`) and 0 is not fixed by `ω^·`
(`bot_is_not_a_step`); at ε₀ the third follows from the fourth (`log_omega0_eq_self_of_opow_eq`). -/
theorem log_omega0_fixes_zero_and_epsilon0 :
    log ω (0 : Ordinal.{u}) = 0 ∧ ω ^ (0 : Ordinal.{u}) ≠ 0 ∧
    log ω (epsilon 0 : Ordinal.{u}) = epsilon 0 ∧ ω ^ (epsilon 0 : Ordinal.{u}) = epsilon 0 :=
  ⟨log_zero_right _, by simp, log_omega0_eq_self_of_opow_eq (omega0_opow_epsilon 0),
    omega0_opow_epsilon 0⟩

/-- `Statement:` for every fixed point `e` of `ω^·` and `e ≤ α`, every iterate
`(Ordinal.log ω)^[m] α` is at least `e`. -/
theorem le_iterate_log_of_opow_eq {e : Ordinal.{u}} (he : ω ^ e = e) (m : ℕ) (α : Ordinal.{u})
    (h : e ≤ α) : e ≤ (fun a => log ω a)^[m] α := by
  induction m generalizing α with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ ((log_omega0_eq_self_of_opow_eq he).symm.le.trans (log_mono_right _ h))

/-- `Statement:` the instance `e = ε₀` of `le_iterate_log_of_opow_eq`. -/
theorem epsilon0_le_iterate_log (m : ℕ) (α : Ordinal.{u}) (h : epsilon 0 ≤ α) :
    epsilon 0 ≤ (fun a => log ω a)^[m] α :=
  le_iterate_log_of_opow_eq (omega0_opow_epsilon 0) m α h

/-- `Statement:` so for `ε₀ ≤ α`, an iterate is at or below ε₀ exactly when it equals ε₀. -/
example (m : ℕ) (α : Ordinal) (h : epsilon 0 ≤ α) :
    (fun a => log ω a)^[m] α ≤ epsilon 0 ↔ (fun a => log ω a)^[m] α = epsilon 0 :=
  ⟨fun hle => le_antisymm hle (epsilon0_le_iterate_log m α h), le_of_eq⟩

/-- `Statement:` every `α < nfp (ω^·) (succ f)` has some `m` with `(Ordinal.log ω)^[m] α ≤ f`. -/
theorem exists_iterate_log_le_of_lt_nfp (f α : Ordinal.{u})
    (h : α < nfp (fun a => ω ^ a) (Order.succ f)) :
    ∃ m, (fun a => log ω a)^[m] α ≤ f := by
  obtain ⟨n, hn⟩ := lt_nfp_iff.1 h
  exact ⟨n, (iterate_log_le_iff_lt_omegaTowerAbove f n α).2 hn⟩

/-- `Statement:` at the floor ε₀ the bound `nfp (ω^·) (succ ε₀)` is ε₁. -/
example : nfp (fun a => ω ^ a) (Order.succ (epsilon 0 : Ordinal)) = epsilon 1 := by
  rw [Order.succ_eq_add_one, ← epsilon_add_one_eq_nfp, zero_add]

/-- `Statement:` `succ f < ω ^ succ f` for every ordinal `f`. -/
theorem succ_lt_omega0_opow_succ (f : Ordinal.{u}) : Order.succ f < ω ^ Order.succ f := by
  have hpos : (0 : Ordinal.{u}) < ω ^ f := opow_pos _ omega0_pos
  have h1 : Order.succ f ≤ ω ^ f + 1 :=
    Order.succ_le_of_lt (lt_of_le_of_lt (right_le_opow f one_lt_omega0) (lt_add_one _))
  have h2 : ω ^ f + 1 ≤ ω ^ f * 2 := by
    rw [show (2 : Ordinal.{u}) = 1 + 1 from (one_add_one_eq_two).symm, mul_add, mul_one]
    exact add_le_add (le_refl _) (Order.one_le_iff_pos.2 hpos)
  have h3 : ω ^ f * 2 < ω ^ f * ω :=
    mul_lt_mul_of_pos_left (by exact_mod_cast natCast_lt_omega0 2) hpos
  rw [Order.succ_eq_add_one] at h1 ⊢
  rw [opow_add_one]
  exact lt_of_le_of_lt (h1.trans h2) h3

/-- `Statement:` `n ↦ omegaTowerAbove f n` is strictly increasing. -/
theorem omegaTowerAbove_strictMono (f : Ordinal.{u}) : StrictMono (omegaTowerAbove f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => rw [omegaTowerAbove_succ]; exact succ_lt_omega0_opow_succ f
  | succ k ih =>
    calc omegaTowerAbove f (k + 1) = ω ^ omegaTowerAbove f k := omegaTowerAbove_succ f k
      _ < ω ^ omegaTowerAbove f (k + 1) := (isNormal_opow one_lt_omega0).strictMono ih
      _ = omegaTowerAbove f (k + 1 + 1) := (omegaTowerAbove_succ f (k + 1)).symm

/-- `Statement:` `omegaTowerAbove f n < nfp (ω^·) (succ f)`. -/
theorem omegaTowerAbove_lt_nfp (f : Ordinal.{u}) (n : ℕ) :
    omegaTowerAbove f n < nfp (fun a => ω ^ a) (Order.succ f) :=
  lt_of_lt_of_le (omegaTowerAbove_strictMono f (Nat.lt_succ_self n)) (iterate_le_nfp _ _ _)

/-- `Statement:` for every floor `f` and ordinal `α`,
`(∃ m, (Ordinal.log ω)^[m] α ≤ f) ↔ α < nfp (ω^·) (succ f)`: below that fixed point finitely many
logs reach `f` or below, and at or above it no finite number does. -/
theorem exists_iterate_log_le_iff_lt_nfp (f α : Ordinal.{u}) :
    (∃ m, (fun a => log ω a)^[m] α ≤ f) ↔ α < nfp (fun a => ω ^ a) (Order.succ f) :=
  ⟨fun ⟨m, hm⟩ => ((iterate_log_le_iff_lt_omegaTowerAbove f m α).1 hm).trans
    (omegaTowerAbove_lt_nfp f m), exists_iterate_log_le_of_lt_nfp f α⟩

/-- `Statement:` `n` iterations of `Ordinal.log ω` leave `omegaTowerAbove f n` above `f`, and
`n + 1` bring it to `f` or below. -/
theorem iterate_log_omegaTowerAbove (f : Ordinal.{u}) (n : ℕ) :
    ¬ (fun a => log ω a)^[n] (omegaTowerAbove f n) ≤ f ∧
      (fun a => log ω a)^[n + 1] (omegaTowerAbove f n) ≤ f := by
  rw [iterate_log_le_iff_lt_omegaTowerAbove, iterate_log_le_iff_lt_omegaTowerAbove]
  exact ⟨lt_irrefl _, omegaTowerAbove_strictMono f (Nat.lt_succ_self n)⟩

/-- `Statement:` the least `m` with `(Ordinal.log ω)^[m] α ≤ f`, for `α < nfp (ω^·) (succ f)`. -/
noncomputable def cellLogDepth (f : Ordinal.{u})
    (α : {α : Ordinal.{u} // α < nfp (fun a => ω ^ a) (Order.succ f)}) : ℕ :=
  Nat.find (exists_iterate_log_le_of_lt_nfp f α.1 α.2)

/-- `Statement:` `cellLogDepth f (omegaTowerAbove f n) = n + 1`. -/
theorem cellLogDepth_omegaTowerAbove (f : Ordinal.{u}) (n : ℕ) :
    cellLogDepth f ⟨omegaTowerAbove f n, omegaTowerAbove_lt_nfp f n⟩ = n + 1 := by
  unfold cellLogDepth
  rw [Nat.find_eq_iff]
  refine ⟨(iterate_log_omegaTowerAbove f n).2, fun m hm h => ?_⟩
  rw [iterate_log_le_iff_lt_omegaTowerAbove] at h
  exact absurd h (not_lt.2 ((omegaTowerAbove_strictMono f).monotone (Nat.lt_succ_iff.1 hm)))

/-- `Statement:` `cellLogDepth f α = 0 ↔ α ≤ f`. -/
theorem cellLogDepth_eq_zero_iff (f : Ordinal.{u})
    (α : {α : Ordinal.{u} // α < nfp (fun a => ω ^ a) (Order.succ f)}) :
    cellLogDepth f α = 0 ↔ α.1 ≤ f := by
  unfold cellLogDepth
  rw [Nat.find_eq_zero]
  rfl

/-- `Statement:` `cellLogDepth f α = n + 1 ↔ omegaTowerAbove f n ≤ α < omegaTowerAbove f (n + 1)`. -/
theorem cellLogDepth_eq_succ_iff (f : Ordinal.{u})
    (α : {α : Ordinal.{u} // α < nfp (fun a => ω ^ a) (Order.succ f)}) (n : ℕ) :
    cellLogDepth f α = n + 1 ↔ omegaTowerAbove f n ≤ α.1 ∧ α.1 < omegaTowerAbove f (n + 1) := by
  unfold cellLogDepth
  rw [Nat.find_eq_iff]
  simp only [iterate_log_le_iff_lt_omegaTowerAbove, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 n (Nat.lt_succ_self n), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun m hm => le_trans ((omegaTowerAbove_strictMono f).monotone
      (Nat.lt_succ_iff.1 hm)) h1⟩

/-- `Statement:` `cellLogDepth f` is not injective: `succ f` and `succ (succ f)` both have depth 1.
At the floor 0 of `Ordinal` the pair is 1 and 2, as in `cnf_log_encode_one_eq_two` (§ III). -/
theorem cellLogDepth_not_injective (f : Ordinal.{u}) : ¬ Function.Injective (cellLogDepth f) := by
  intro hinj
  have h1 : Order.succ f < omegaTowerAbove f 1 := omegaTowerAbove_strictMono f Nat.zero_lt_one
  have h2 : Order.succ (Order.succ f) < omegaTowerAbove f 1 := by
    have hl : Order.IsSuccLimit (omegaTowerAbove f 1) := by
      rw [omegaTowerAbove_succ]
      exact isSuccLimit_opow_left isSuccLimit_omega0 (omegaTowerAbove_pos f 0).ne'
    exact hl.succ_lt h1
  have hlt := omegaTowerAbove_lt_nfp f 1
  have e1 : cellLogDepth f ⟨Order.succ f, h1.trans hlt⟩ = 0 + 1 :=
    (cellLogDepth_eq_succ_iff f _ 0).2 ⟨le_rfl, h1⟩
  have e2 : cellLogDepth f ⟨Order.succ (Order.succ f), h2.trans hlt⟩ = 0 + 1 :=
    (cellLogDepth_eq_succ_iff f _ 0).2 ⟨Order.le_succ _, h2⟩
  have := congrArg Subtype.val (hinj (e1.trans e2.symm))
  exact (Order.lt_succ (Order.succ f)).ne this

/-- `Statement:` at the floor 0 of `Ordinal` the witnesses `succ 0` and `succ (succ 0)` are 1 and 2. -/
example : Order.succ (0 : Ordinal) = 1 ∧ Order.succ (Order.succ (0 : Ordinal)) = 2 := by
  simp only [Order.succ_eq_add_one, zero_add, one_add_one_eq_two, and_self]

/-- `Statement:` `cellLogDepth f` is surjective onto ℕ. -/
theorem cellLogDepth_surjective (f : Ordinal.{u}) : Function.Surjective (cellLogDepth f) := by
  intro n
  cases n with
  | zero =>
    exact ⟨⟨f, (Order.lt_succ f).trans_le (le_nfp _ _)⟩, (cellLogDepth_eq_zero_iff f _).2 le_rfl⟩
  | succ k => exact ⟨_, cellLogDepth_omegaTowerAbove f k⟩

/-- `Statement:` for every floor `f`, the range of `α ↦ 2 ^ cellLogDepth f α` in ℤ_[2] is
`{2 ^ n | n : ℕ}`. INVARIANT over floors is only `cellLogDepth_surjective`, at 0 of `Ordinal` and
at ε₀ alike; the fibres vary with `f` (`cellLogDepth_eq_succ_iff`). -/
theorem range_two_pow_cellLogDepth (f : Ordinal.{u}) :
    Set.range (fun α => (2 : ℤ_[2]) ^ cellLogDepth f α) = Set.range (fun n : ℕ => (2 : ℤ_[2]) ^ n) :=
  (cellLogDepth_surjective f).range_comp (fun n : ℕ => (2 : ℤ_[2]) ^ n)

/-- `Statement:` the ordinal 1 has depth 1 at the floor 0 of `Ordinal` and depth 0 at the floor 1:
the fibres of `cellLogDepth f` depend on `f`. -/
example :
    cellLogDepth 0 ⟨1, by simpa [omegaTowerAbove] using omegaTowerAbove_lt_nfp (0 : Ordinal) 0⟩ = 1 ∧
    cellLogDepth 1 ⟨1, (Order.lt_succ (1 : Ordinal)).trans_le (le_nfp _ _)⟩ = 0 := by
  refine ⟨(cellLogDepth_eq_succ_iff 0 _ 0).2 ⟨by simp [omegaTowerAbove], ?_⟩,
    (cellLogDepth_eq_zero_iff 1 _).2 le_rfl⟩
  simp [omegaTowerAbove]

/-- `Statement:` at the floor 0 of `Ordinal`, `nfp (ω^·) (succ 0) = ε₀`, so the domain of
`cellLogDepth 0` is § I's domain `α < ε₀`. It is the `n = 0` case of `ordinalCornerStep_iterate`
(`ZeroParadox/Order/UpAndOver.lean`), which this file does not import. At the floor ε₀, ⊥ of
`Set.Ici ε₀`, the bound is ε₁ (the `example` after `exists_iterate_log_le_of_lt_nfp`). -/
theorem nfp_opow_succ_zero_eq_epsilon0 :
    nfp (fun a => ω ^ a) (Order.succ (0 : Ordinal.{u})) = ε₀ := by
  have hm := (isNormal_opow (a := ω) one_lt_omega0).strictMono.monotone
  refine le_antisymm (nfp_le_fp hm (Order.succ_le_of_lt (epsilon_pos 0))
    (omega0_opow_epsilon 0).le) ?_
  rw [epsilon_zero_eq_nfp]
  exact nfp_monotone hm (Order.le_succ 0)

/-- `Statement:` `omegaTowerAbove 0 n = omegaTower (n + 1)`: at the floor 0 of `Ordinal` the § IV
tower is § I's tower shifted by one stage. -/
theorem omegaTowerAbove_zero (n : ℕ) :
    omegaTowerAbove (0 : Ordinal.{u}) n = omegaTower.{u} (n + 1) := by
  simp [omegaTower, omegaTowerAbove, Function.iterate_succ_apply]

/-- `Statement:` for every `α < ε₀`, `cellLogDepth 0 α = cnfLogDepth α`: at the floor 0 of
`Ordinal`, § IV's depth is § I's log-depth. -/
theorem cellLogDepth_zero_eq_cnfLogDepth (α : {α : Ordinal.{u} // α < ε₀}) :
    cellLogDepth 0 ⟨α.1, α.2.trans_eq nfp_opow_succ_zero_eq_epsilon0.symm⟩ = cnfLogDepth α := by
  rcases hn : cellLogDepth 0 ⟨α.1, α.2.trans_eq nfp_opow_succ_zero_eq_epsilon0.symm⟩ with _ | n
  · rw [cellLogDepth_eq_zero_iff] at hn
    symm
    rw [cnfLogDepth_eq_iff]
    simp only [omegaTower, Function.iterate_zero, id_eq, zero_add, Function.iterate_one,
      opow_zero]
    exact ⟨zero_le, lt_of_le_of_lt hn zero_lt_one⟩
  · rw [cellLogDepth_eq_succ_iff, omegaTowerAbove_zero, omegaTowerAbove_zero] at hn
    symm
    exact (cnfLogDepth_eq_iff α _).2 hn

/-- `Statement:` for every `α < ε₀`, `cnf_log_encode α = 2 ^ cellLogDepth 0 α` in ℤ_[2]: § III's
encoding is § IV's `α ↦ 2 ^ cellLogDepth f α` at the floor 0 of `Ordinal`. -/
theorem cnf_log_encode_eq_two_pow_cellLogDepth_zero (α : {α : Ordinal.{u} // α < ε₀}) :
    cnf_log_encode α =
      (2 : ℤ_[2]) ^ cellLogDepth 0 ⟨α.1, α.2.trans_eq nfp_opow_succ_zero_eq_epsilon0.symm⟩ := by
  rw [cellLogDepth_zero_eq_cnfLogDepth, cnf_log_encode]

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
#print axioms omegaTowerAbove
#print axioms omegaTowerAbove_succ
#print axioms omegaTowerAbove_pos
#print axioms iterate_log_le_iff_lt_omegaTowerAbove
#print axioms log_omega0_eq_self_of_opow_eq
#print axioms log_omega0_fixes_zero_and_epsilon0
#print axioms le_iterate_log_of_opow_eq
#print axioms epsilon0_le_iterate_log
#print axioms exists_iterate_log_le_of_lt_nfp
#print axioms succ_lt_omega0_opow_succ
#print axioms omegaTowerAbove_strictMono
#print axioms omegaTowerAbove_lt_nfp
#print axioms exists_iterate_log_le_iff_lt_nfp
#print axioms iterate_log_omegaTowerAbove
#print axioms cellLogDepth
#print axioms cellLogDepth_omegaTowerAbove
#print axioms cellLogDepth_eq_zero_iff
#print axioms cellLogDepth_eq_succ_iff
#print axioms cellLogDepth_not_injective
#print axioms cellLogDepth_surjective
#print axioms range_two_pow_cellLogDepth
#print axioms log_omega0_eq_self_iff_opow_eq
#print axioms nfp_opow_succ_zero_eq_epsilon0
#print axioms omegaTowerAbove_zero
#print axioms cellLogDepth_zero_eq_cnfLogDepth
#print axioms cnf_log_encode_eq_two_pow_cellLogDepth_zero
end PurityCheck
