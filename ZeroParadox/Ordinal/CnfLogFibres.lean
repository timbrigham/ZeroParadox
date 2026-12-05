-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the fibres of B6's log-depth `cnfLogDepth` below ε₀ are the half-open tower intervals; it is P8's tower rank minus one, so `cnf_log_encode` is half of `cnf_encode`, is not injective, and has no left inverse; § IV relativizes the descent to every ordinal floor; § V: one `log ω` step is infinite-to-one, and each of its fixed points absorbs exactly its cell. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Ordinal.B6_CanonicalCNF
import Mathlib.Tactic
import ZeroParadox.Order.AdjointTemplate

/-!
# The fibres of the ordinal log-depth encoding

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I fibres of `cnfLogDepth`; § II `cnfRank = cnfLogDepth + 1`; § III no left inverse, the retraction
onto the tower; § IV the descent to every floor `f` and its depth; § V one `log ω` step: infinite
fibres, the fixed points of `log ω` and their basins. Long form: `CnfLogFibres.md`.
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

/-! ### § V. One step: the fibres of `log ω`, its fixed points, and their basins -/

/-- `Statement:` for `β ≠ 0`, the fibre (preimage) of `log ω` over `β` is `[ω ^ β, ω ^ (β + 1))`. -/
theorem log_fibre_eq_Ico {β : Ordinal.{u}} (hβ : β ≠ 0) :
    {α : Ordinal.{u} | log ω α = β} = Set.Ico (ω ^ β) (ω ^ (β + 1)) := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  rcases eq_or_ne α 0 with rfl | h0
  · rw [log_zero_right]
    constructor
    · intro h; exact absurd h.symm hβ
    · rintro ⟨h, _⟩
      exact absurd (le_antisymm h zero_le) (opow_pos _ omega0_pos).ne'
  · exact log_eq_iff one_lt_omega0 h0 β

/-- `Statement:` the fibre of `log ω` over `0` is `Set.Iio ω`, 0 of `Ordinal` included. -/
theorem log_fibre_zero : {α : Ordinal.{u} | log ω α = 0} = Set.Iio ω := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  rcases eq_or_ne α 0 with rfl | h0
  · simp [log_zero_right, omega0_pos]
  · rw [log_eq_iff one_lt_omega0 h0 0]
    simp only [opow_zero, zero_add, opow_one]
    exact ⟨fun h => h.2, fun h => ⟨Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0), h⟩⟩

/-- `Statement:` 0 of `Ordinal` lies in the fibre over `β` iff `β = 0`. -/
example (β : Ordinal.{u}) : (0 : Ordinal.{u}) ∈ {α | log ω α = β} ↔ β = 0 := by
  simp only [Set.mem_ofPred_eq, log_zero_right]; exact eq_comm

/-- `Statement:` `log ω (ω ^ β * (n + 1)) = β` for every `n : ℕ`. -/
theorem log_opow_mul_natSucc (β : Ordinal.{u}) (n : ℕ) :
    log ω (ω ^ β * ((n : Ordinal.{u}) + 1)) = β := by
  rw [log_opow_mul one_lt_omega0 β (by exact_mod_cast Nat.succ_ne_zero n)]
  rw [log_eq_zero (by exact_mod_cast natCast_lt_omega0 (n + 1)), add_zero]

/-- `Statement:` every fibre of `log ω` is `Set.Infinite`: `log ω` is infinite-to-one. -/
theorem log_fibre_infinite (β : Ordinal.{u}) : {α : Ordinal.{u} | log ω α = β}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ω ^ β * ((n : Ordinal.{u}) + 1)) (fun a b h => ?_)
    (fun n => log_opow_mul_natSucc β n)
  have h' := mul_left_cancel₀ (opow_pos β omega0_pos).ne' h
  have h'' : (a + 1 : ℕ) = b + 1 := by exact_mod_cast h'
  omega

/-- `Statement:` every fibre of `ω^·` is `Set.Subsingleton`: the up-step is one-to-one. -/
theorem opow_fibre_subsingleton (γ : Ordinal.{u}) :
    {α : Ordinal.{u} | ω ^ α = γ}.Subsingleton := by
  rintro a ha b hb
  exact (isNormal_opow one_lt_omega0).strictMono.injective (ha.trans hb.symm)

/-- `Statement:` `log ω` is a left inverse of `ω^·` and is not injective. -/
example : Function.LeftInverse (fun α : Ordinal.{u} => log ω α) (fun α => ω ^ α) ∧
    ¬ Function.Injective (fun α : Ordinal.{u} => log ω α) := by
  refine ⟨fun α => log_opow one_lt_omega0 α, fun h => ?_⟩
  have := h (show log ω (1 : Ordinal.{u}) = log ω 2 by
    rw [log_one_right, log_eq_zero (by exact_mod_cast natCast_lt_omega0 2)])
  exact absurd this (by norm_num)

/-- `Statement:` CONTROL, `Order.succ` on `Ordinal` has subsingleton fibres, empty over 0, so not
every fibre is infinite. -/
example : (∀ β : Ordinal.{u}, {α : Ordinal.{u} | Order.succ α = β}.Subsingleton) ∧
    {α : Ordinal.{u} | Order.succ α = 0} = ∅ ∧
    ¬ ∀ β : Ordinal.{u}, {α : Ordinal.{u} | Order.succ α = β}.Infinite := by
  have hsub : ∀ β : Ordinal.{u}, {α : Ordinal.{u} | Order.succ α = β}.Subsingleton :=
    fun β a ha b hb => Order.succ_injective (ha.trans hb.symm)
  refine ⟨hsub, ?_, fun h => h 0 (hsub 0).finite⟩
  ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact (Order.bot_lt_succ α).ne'

/-- `Statement:` every `β` has a pre-step strictly above it: `β < ω ^ β * 2` and
`log ω (ω ^ β * 2) = β`. -/
theorem exists_prestep_above (β : Ordinal.{u}) : ∃ α, β < α ∧ log ω α = β := by
  refine ⟨ω ^ β * 2, ?_, ?_⟩
  · have hp : 0 < ω ^ β := opow_pos β omega0_pos
    calc β ≤ ω ^ β := right_le_opow β one_lt_omega0
      _ = ω ^ β * 1 := (mul_one _).symm
      _ < ω ^ β * 2 := (mul_lt_mul_iff_right₀ hp).2 one_lt_two
  · simpa [one_add_one_eq_two] using log_opow_mul_natSucc β 1

/-- `Statement:` from every `β` a strictly increasing `c : ℕ → Ordinal` with `c 0 = β` and
`log ω (c (n + 1)) = c n`. -/
theorem backward_chain (β : Ordinal.{u}) :
    ∃ c : ℕ → Ordinal.{u}, c 0 = β ∧ StrictMono c ∧ ∀ n, log ω (c (n + 1)) = c n := by
  refine ⟨fun n => (fun x => ω ^ x * 2)^[n] β, rfl, ?_, fun n => ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    have hp : 0 < ω ^ ((fun x => ω ^ x * 2)^[n] β) := opow_pos _ omega0_pos
    calc _ ≤ ω ^ ((fun x => ω ^ x * 2)^[n] β) := right_le_opow _ one_lt_omega0
      _ = ω ^ ((fun x => ω ^ x * 2)^[n] β) * 1 := (mul_one _).symm
      _ < _ := (mul_lt_mul_iff_right₀ hp).2 one_lt_two
  · show log ω ((fun x => ω ^ x * 2)^[n + 1] β) = (fun x => ω ^ x * 2)^[n] β
    rw [Function.iterate_succ_apply']
    simpa [one_add_one_eq_two] using log_opow_mul_natSucc ((fun x => ω ^ x * 2)^[n] β) 1

/-- `Statement:` the fixed points of `log ω` are 0 of `Ordinal` and the epsilon numbers; the `e ≠ 0`
case is `log_omega0_eq_self_iff_opow_eq` (§ IV). -/
theorem log_fixed_iff (e : Ordinal.{u}) : log ω e = e ↔ e = 0 ∨ ω ^ e = e := by
  rcases eq_or_ne e 0 with rfl | h0
  · simp [log_zero_right]
  · rw [log_omega0_eq_self_iff_opow_eq h0]; simp [h0]

/-- `Statement:` the same in Mathlib's `Function.IsFixedPt`. -/
example (e : Ordinal.{u}) : Function.IsFixedPt (fun a => log ω a) e ↔ e = 0 ∨ ω ^ e = e :=
  log_fixed_iff e

/-- `Statement:` `log_omega0_eq_self_of_opow_eq` (§ IV) is Mathlib's
`Function.IsFixedPt.to_leftInverse` at `log ω ∘ ω^· = id`. -/
example {e : Ordinal.{u}} (he : ω ^ e = e) : Function.IsFixedPt (fun a => log ω a) e :=
  Function.IsFixedPt.to_leftInverse (f := fun a => ω ^ a) he (fun a => log_opow one_lt_omega0 a)

/-- `Statement:` `ω ^ ·` has no upper adjoint: `ω ^ 0 = 1` moves ⊥ of `Ordinal`
(`no_upper_adjoint_of_moves_bot`). -/
theorem opow_no_upper_adjoint :
    ¬ ∃ g : Ordinal.{u} → Ordinal.{u}, GaloisConnection (fun a => ω ^ a) g :=
  no_upper_adjoint_of_moves_bot (by simp)

/-- `Statement:` so `log ω` is not an upper adjoint of `ω ^ ·`. -/
example : ¬ GaloisConnection (fun a : Ordinal.{u} => ω ^ a) (fun a => log ω a) :=
  fun h => opow_no_upper_adjoint ⟨_, h⟩

/-- `Statement:` `ω ^ ·` has the lower adjoint `y ↦ sInf {x | y ≤ ω ^ x}`
(`exists_lower_adjoint_of_wellFoundedLT`). -/
theorem opow_lower_gc :
    GaloisConnection (fun y => sInf {x | y ≤ ω ^ x}) (fun a : Ordinal.{u} => ω ^ a) :=
  exists_lower_adjoint_of_wellFoundedLT (isNormal_opow one_lt_omega0).monotone
    fun y => ⟨y, (isNormal_opow one_lt_omega0).strictMono.le_apply⟩

/-- `Statement:` at a fixed point `e` of `log ω`, every iterate from `α ≥ e` stays `≥ e`. -/
theorem le_iterate_log_of_log_fixed {e : Ordinal.{u}} (he : log ω e = e) (m : ℕ)
    (α : Ordinal.{u}) (h : e ≤ α) : e ≤ (fun a => log ω a)^[m] α := by
  induction m generalizing α with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (he.symm.le.trans (log_mono_right _ h))

/-- `Statement:` for a fixed point `e` of `log ω` and `e ≤ α < nfp (ω^·) (succ e)`, some iterate
`(log ω)^[m] α` equals `e`. -/
theorem exists_iterate_log_eq {e : Ordinal.{u}} (he : log ω e = e) (α : Ordinal.{u})
    (h1 : e ≤ α) (h2 : α < nfp (fun a => ω ^ a) (Order.succ e)) :
    ∃ m, (fun a => log ω a)^[m] α = e := by
  obtain ⟨m, hm⟩ := exists_iterate_log_le_of_lt_nfp e α h2
  exact ⟨m, le_antisymm hm (le_iterate_log_of_log_fixed he m α h1)⟩

/-- `Statement:` once `(log ω)^[m] α = e` with `e` fixed, `(log ω)^[m + k] α = e` for every `k`. -/
theorem iterate_log_stays {e : Ordinal.{u}} (he : log ω e = e) (α : Ordinal.{u}) (m : ℕ)
    (hm : (fun a => log ω a)^[m] α = e) (k : ℕ) : (fun a => log ω a)^[m + k] α = e := by
  rw [add_comm, Function.iterate_add_apply, hm]
  exact Function.iterate_fixed he k

/-- `Statement:` for a fixed point `e` of `log ω` and `e ≤ α`,
`(∃ m, (log ω)^[m] α = e) ↔ α < nfp (ω^·) (succ e)`. -/
theorem basin_iff {e : Ordinal.{u}} (he : log ω e = e) (α : Ordinal.{u}) (h1 : e ≤ α) :
    (∃ m, (fun a => log ω a)^[m] α = e) ↔ α < nfp (fun a => ω ^ a) (Order.succ e) :=
  ⟨fun ⟨m, hm⟩ => (exists_iterate_log_le_iff_lt_nfp e α).1 ⟨m, hm.le⟩,
    exists_iterate_log_eq he α h1⟩

/-- `Statement:` every fixed point `x` of `log ω` with `e ≤ x < nfp (ω^·) (succ e)` is `e`. -/
theorem cell_unique_fixed {e : Ordinal.{u}} (x : Ordinal.{u}) (h1 : e ≤ x)
    (h2 : x < nfp (fun a => ω ^ a) (Order.succ e)) (hx : log ω x = x) : x = e := by
  rcases (log_fixed_iff x).1 hx with rfl | hfix
  · exact (le_antisymm h1 zero_le).symm
  · by_contra hne
    have hlt : e < x := lt_of_le_of_ne h1 (Ne.symm hne)
    have := nfp_le_fp (isNormal_opow one_lt_omega0).strictMono.monotone
      (Order.succ_le_of_lt hlt) hfix.le
    exact absurd h2 (not_lt.2 this)

/-- `Statement:` for a fixed point `e` of `log ω`, `log ω` restricted to a self-map of `Set.Ici e`. -/
noncomputable def logIci {e : Ordinal.{u}} (he : log ω e = e) (x : Set.Ici e) : Set.Ici e :=
  ⟨log ω x.1, he.symm.le.trans (log_mono_right _ x.2)⟩

/-- `Statement:` `logIci he` fixes ⊥ of `Set.Ici e`. -/
theorem logIci_bot {e : Ordinal.{u}} (he : log ω e = e) : Function.IsFixedPt (logIci he) ⊥ :=
  Subtype.ext he

/-- `Statement:` every `x` of `Set.Ici e` below `nfp (ω^·) (succ e)` has an `m` with
`(logIci he)^[m + k] x = ⊥` for every `k`. -/
theorem logIci_reaches_bot {e : Ordinal.{u}} (he : log ω e = e) (x : Set.Ici e)
    (h2 : x.1 < nfp (fun a => ω ^ a) (Order.succ e)) :
    ∃ m, ∀ k, (logIci he)^[m + k] x = ⊥ := by
  have hcomm : ∀ n (y : Set.Ici e), ((logIci he)^[n] y).1 = (fun a => log ω a)^[n] y.1 := by
    intro n; induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  obtain ⟨m, hm⟩ := exists_iterate_log_eq he x.1 x.2 h2
  exact ⟨m, fun k => Subtype.ext (by rw [hcomm]; exact iterate_log_stays he x.1 m hm k)⟩

/-- `Statement:` at the floor 0, ⊥ of `Ordinal`: every `α < ε₀` reaches 0 and stays. -/
example (α : Ordinal.{u}) (h : α < ε₀) : ∃ m, ∀ k, (fun a => log ω a)^[m + k] α = 0 := by
  have he : log ω (0 : Ordinal.{u}) = 0 := log_zero_right _
  obtain ⟨m, hm⟩ := exists_iterate_log_eq he α zero_le
    (h.trans_eq nfp_opow_succ_zero_eq_epsilon0.symm)
  exact ⟨m, iterate_log_stays he α m hm⟩

/-- `Statement:` at the floor ε₀, ⊥ of `Set.Ici ε₀`: every `ε₀ ≤ α < ε₁` reaches ε₀ and stays. -/
example (α : Ordinal.{u}) (h1 : ε₀ ≤ α) (h2 : α < epsilon 1) :
    ∃ m, ∀ k, (fun a => log ω a)^[m + k] α = ε₀ := by
  have he : log ω (ε₀ : Ordinal.{u}) = ε₀ :=
    log_omega0_eq_self_of_opow_eq (omega0_opow_epsilon 0)
  have hn : nfp (fun a => ω ^ a) (Order.succ (epsilon 0 : Ordinal.{u})) = epsilon 1 := by
    rw [Order.succ_eq_add_one, ← epsilon_add_one_eq_nfp, zero_add]
  obtain ⟨m, hm⟩ := exists_iterate_log_eq he α h1 (h2.trans_eq hn.symm)
  exact ⟨m, iterate_log_stays he α m hm⟩

/-- `Statement:` `log ω` has infinitely many fixed points (the `ε_n`, `n : ℕ`). -/
example : {e : Ordinal.{u} | log ω e = e}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (epsilon (n : Ordinal.{u})))
    (fun a b h => by exact_mod_cast (veblen_right_strictMono 1).injective h)
    (fun n => log_omega0_eq_self_of_opow_eq (omega0_opow_epsilon _))

/-- `Statement:` CONTROL, floor 1 (`log ω 1 = 0`): from 2, with `1 ≤ 2 < nfp (ω^·) (succ 1)`, no
iterate equals 1. -/
example : (1 : Ordinal.{u}) ≤ 2 ∧ (2 : Ordinal.{u}) < nfp (fun a => ω ^ a) (Order.succ 1) ∧
    ∀ m, (fun a => log ω a)^[m] (2 : Ordinal.{u}) ≠ 1 := by
  have hs : Order.succ (1 : Ordinal.{u}) = 2 := by
    rw [Order.succ_eq_add_one, one_add_one_eq_two]
  refine ⟨one_le_two, ?_, ?_⟩
  · have := (succ_lt_omega0_opow_succ (1 : Ordinal.{u})).trans
      (omegaTowerAbove_lt_nfp (1 : Ordinal.{u}) 1)
    rw [hs] at this ⊢
    exact this
  · have h2 : log ω (2 : Ordinal.{u}) = 0 := log_eq_zero (by exact_mod_cast natCast_lt_omega0 2)
    intro m
    cases m with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply, h2, Function.iterate_fixed (log_zero_right _)]
      exact zero_ne_one

/-- `Statement:` CONTROL, floor ω (`log ω ω = 1`): from `ω ^ 2 ≥ ω` no iterate equals ω. -/
example : ω ≤ (ω ^ (2 : Ordinal.{u}) : Ordinal.{u}) ∧
    ∀ m, (fun a => log ω a)^[m] (ω ^ (2 : Ordinal.{u}) : Ordinal.{u}) ≠ ω := by
  have h2 : log ω (2 : Ordinal.{u}) = 0 := log_eq_zero (by exact_mod_cast natCast_lt_omega0 2)
  have hlt : (ω : Ordinal.{u}) < ω ^ (2 : Ordinal.{u}) := by
    have := (isNormal_opow (a := (ω : Ordinal.{u})) one_lt_omega0).strictMono
      (show (1 : Ordinal.{u}) < 2 from one_lt_two)
    simpa using this
  refine ⟨hlt.le, ?_⟩
  intro m
  rcases m with _ | _ | k
  · exact hlt.ne'
  · simp only [zero_add, Function.iterate_one, log_opow one_lt_omega0]
    exact (by exact_mod_cast natCast_lt_omega0 2 : (2 : Ordinal.{u}) < ω).ne
  · simp only [Function.iterate_succ_apply, log_opow one_lt_omega0, h2]
    rw [Function.iterate_fixed (log_zero_right _)]
    exact omega0_pos.ne

/-- `Statement:` at the two control floors some starts do land: one step of `log ω` takes ω to 1
and `ω ^ ω` to ω. -/
example : (fun a : Ordinal.{u} => log ω a)^[1] ω = 1 ∧
    (fun a : Ordinal.{u} => log ω a)^[1] (ω ^ ω) = ω := by
  simp only [Function.iterate_one]
  exact ⟨by simpa using log_opow one_lt_omega0 (1 : Ordinal.{u}), log_opow one_lt_omega0 ω⟩

/-- `Statement:` at every floor `f` not fixed by `log ω`, the start `succ f` lies in
`[f, nfp (ω^·) (succ f))` and no iterate of `log ω` from it equals `f`. -/
example (f : Ordinal.{u}) (hf : log ω f ≠ f) :
    ∃ α, f ≤ α ∧ α < nfp (fun a => ω ^ a) (Order.succ f) ∧
      ∀ m, (fun a => log ω a)^[m] α ≠ f := by
  have hf0 : f ≠ 0 := by rintro rfl; exact hf (log_zero_right _)
  have hfix : ω ^ f ≠ f := fun h => hf (log_omega0_eq_self_of_opow_eq h)
  refine ⟨Order.succ f, Order.le_succ f, ?_, ?_⟩
  · simpa [omegaTowerAbove] using omegaTowerAbove_lt_nfp f 0
  have hlt1 : log ω (Order.succ f) < Order.succ f := by
    refine lt_of_le_of_ne (log_le_self _ _) fun h => ?_
    rcases (log_fixed_iff _).1 h with h0 | h1
    · exact Order.succ_ne_bot f h0
    · exact (succ_lt_omega0_opow_succ f).ne' h1
  have hne : log ω (Order.succ f) ≠ f := by
    intro h
    have h1 : ω ^ f ≤ Order.succ f := by
      have := opow_log_le_self ω (Order.succ_ne_bot f)
      rwa [h] at this
    have h2 : f ≤ ω ^ f := right_le_opow f one_lt_omega0
    rcases h1.lt_or_eq with h3 | h3
    · exact hfix (le_antisymm (Order.lt_succ_iff.1 h3) h2)
    · have hl : Order.IsSuccLimit (ω ^ f) := isSuccLimit_opow_left isSuccLimit_omega0 hf0
      exact Order.not_isSuccLimit_succ f (h3 ▸ hl)
  have hltf : log ω (Order.succ f) < f :=
    lt_of_le_of_ne (Order.lt_succ_iff.1 hlt1) hne
  have hiter : ∀ m (x : Ordinal.{u}), (fun a => log ω a)^[m] x ≤ x := by
    intro m; induction m with
    | zero => intro x; exact le_rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply]; exact (ih _).trans (log_le_self _ _)
  intro m
  cases m with
  | zero => exact (Order.lt_succ f).ne'
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact ((hiter k _).trans_lt hltf).ne

/-- `Statement:` at every floor `f`, fixed by `log ω` or not, if some iterate `(log ω)^[m] α`
equals `f` then `α < nfp (ω^·) (succ f)`: `basin_iff`'s forward direction, without its hypothesis. -/
theorem lt_nfp_of_iterate_log_eq (f α : Ordinal.{u})
    (h : ∃ m, (fun a => log ω a)^[m] α = f) : α < nfp (fun a => ω ^ a) (Order.succ f) :=
  (exists_iterate_log_le_iff_lt_nfp f α).1 (h.imp fun _ hm => hm.le)

/-- `Statement:` for every floor `f` with `log ω f ≠ f`, the start `succ f` satisfies
`f ≤ succ f < nfp (ω^·) (succ f)` and `(log ω)^[m] (succ f) ≠ f` for every `m`. -/
theorem iterate_log_succ_ne_of_log_ne (f : Ordinal.{u}) (hf : log ω f ≠ f) :
    f ≤ Order.succ f ∧ Order.succ f < nfp (fun a => ω ^ a) (Order.succ f) ∧
      ∀ m, (fun a => log ω a)^[m] (Order.succ f) ≠ f := by
  have hf0 : f ≠ 0 := by rintro rfl; exact hf (log_zero_right _)
  have hfix : ω ^ f ≠ f := fun h => hf (log_omega0_eq_self_of_opow_eq h)
  refine ⟨Order.le_succ f, ?_, ?_⟩
  · simpa [omegaTowerAbove] using omegaTowerAbove_lt_nfp f 0
  have hlt1 : log ω (Order.succ f) < Order.succ f := by
    refine lt_of_le_of_ne (log_le_self _ _) fun h => ?_
    rcases (log_fixed_iff _).1 h with h0 | h1
    · exact Order.succ_ne_bot f h0
    · exact (succ_lt_omega0_opow_succ f).ne' h1
  have hne : log ω (Order.succ f) ≠ f := by
    intro h
    have h1 : ω ^ f ≤ Order.succ f := by
      have := opow_log_le_self ω (Order.succ_ne_bot f)
      rwa [h] at this
    have h2 : f ≤ ω ^ f := right_le_opow f one_lt_omega0
    rcases h1.lt_or_eq with h3 | h3
    · exact hfix (le_antisymm (Order.lt_succ_iff.1 h3) h2)
    · have hl : Order.IsSuccLimit (ω ^ f) := isSuccLimit_opow_left isSuccLimit_omega0 hf0
      exact Order.not_isSuccLimit_succ f (h3 ▸ hl)
  have hltf : log ω (Order.succ f) < f :=
    lt_of_le_of_ne (Order.lt_succ_iff.1 hlt1) hne
  have hiter : ∀ m (x : Ordinal.{u}), (fun a => log ω a)^[m] x ≤ x := by
    intro m; induction m with
    | zero => intro x; exact le_rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply]; exact (ih _).trans (log_le_self _ _)
  intro m
  cases m with
  | zero => exact (Order.lt_succ f).ne'
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact ((hiter k _).trans_lt hltf).ne

/-- `Statement:` for every floor `f`, every `α` with `f ≤ α < nfp (ω^·) (succ f)` has some iterate
`(log ω)^[m] α = f` iff `log ω f = f`. -/
theorem log_fixed_iff_cell_lands (f : Ordinal.{u}) :
    (∀ α, f ≤ α → α < nfp (fun a => ω ^ a) (Order.succ f) →
        ∃ m, (fun a => log ω a)^[m] α = f) ↔ log ω f = f := by
  refine ⟨fun h => ?_, fun hf α h1 h2 => exists_iterate_log_eq hf α h1 h2⟩
  by_contra hf
  obtain ⟨h1, h2, h3⟩ := iterate_log_succ_ne_of_log_ne f hf
  obtain ⟨m, hm⟩ := h _ h1 h2
  exact h3 m hm

/-- `Statement:` CONTROLS, floors 1 and ω are not fixed by `log ω`, so some start in each cell
never lands; ε₁ and 0 of `Ordinal` are fixed, so every start in each cell lands. -/
example :
    ¬ (∀ α, (1 : Ordinal.{u}) ≤ α → α < nfp (fun a => ω ^ a) (Order.succ 1) →
        ∃ m, (fun a => log ω a)^[m] α = 1) ∧
    ¬ (∀ α, (ω : Ordinal.{u}) ≤ α → α < nfp (fun a => ω ^ a) (Order.succ ω) →
        ∃ m, (fun a => log ω a)^[m] α = ω) ∧
    (∀ α, (epsilon 1 : Ordinal.{u}) ≤ α →
        α < nfp (fun a => ω ^ a) (Order.succ (epsilon 1)) →
        ∃ m, (fun a => log ω a)^[m] α = epsilon 1) ∧
    (∀ α, (0 : Ordinal.{u}) ≤ α → α < nfp (fun a => ω ^ a) (Order.succ 0) →
        ∃ m, (fun a => log ω a)^[m] α = 0) := by
  have h1 : log ω (1 : Ordinal.{u}) ≠ 1 := by rw [log_one_right]; exact zero_ne_one
  have hω : log ω (ω : Ordinal.{u}) ≠ ω := by
    have h := log_opow one_lt_omega0 (1 : Ordinal.{u})
    rw [opow_one] at h; rw [h]; exact one_lt_omega0.ne
  exact ⟨fun h => h1 ((log_fixed_iff_cell_lands 1).1 h),
    fun h => hω ((log_fixed_iff_cell_lands ω).1 h),
    (log_fixed_iff_cell_lands _).2 (log_omega0_eq_self_of_opow_eq (omega0_opow_epsilon 1)),
    (log_fixed_iff_cell_lands 0).2 (log_zero_right _)⟩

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
#print axioms log_fibre_eq_Ico
#print axioms log_fibre_zero
#print axioms log_opow_mul_natSucc
#print axioms log_fibre_infinite
#print axioms opow_fibre_subsingleton
#print axioms exists_prestep_above
#print axioms backward_chain
#print axioms log_fixed_iff
#print axioms opow_no_upper_adjoint
#print axioms opow_lower_gc
#print axioms le_iterate_log_of_log_fixed
#print axioms exists_iterate_log_eq
#print axioms iterate_log_stays
#print axioms basin_iff
#print axioms cell_unique_fixed
#print axioms logIci
#print axioms logIci_bot
#print axioms logIci_reaches_bot
#print axioms lt_nfp_of_iterate_log_eq
#print axioms iterate_log_succ_ne_of_log_ne
#print axioms log_fixed_iff_cell_lands
end PurityCheck
