import ZeroParadox.Ordinal.CnfBridge
import ZeroParadox.Valuation.PricedPadicInterface
import Mathlib.Tactic

/-!
# The ω-tower's 2-adic collapse as eventual divisibility on ℕ (the ℕ restatement is choice-free; the `ℤ_[2]` bridges are not)

A restatement on `ℕ` of STATEMENT-CARRIED `tower_converges_to_zero` (`ZeroParadox/Ordinal/Gentzen.lean`,
`ZeroParadox/Category/ChoiceCannotBe.md`), as eventual divisibility by every power of 2, with
`v2nat` (`ZeroParadox/Valuation/PricedPadicInterface.lean`), the 2-adic count on positive naturals
(0 at 0 by convention, as `padicValNat`; the valuation into `ℕ∞` is `v2`, with `v2 0 = ⊤` by `v2_bot`).
§ I is the restatement, § II the bridge back to `ℤ_[2]` (it carries `Classical.choice`), § III controls. § IV
does the same for `cnfToZp2_valuation_unbounded` and `synVal_tower_eq_valuation`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open ONote

/-! ## § I. The restatement on ℕ -/

/-- `Statement:` doubling a nonzero `q` raises the 2-adic count by one:
`v2nat (2 * q) (2 * q) = v2nat q q + 1`. -/
theorem v2nat_two_mul (q : ℕ) (hq : q ≠ 0) : v2nat (2 * q) (2 * q) = v2nat q q + 1 := by
  have e : v2nat (2 * q) (2 * q) = v2nat (2 * q) ((2 * q - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
  rw [e, v2nat_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (2 * q) % 2 = 1)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * q = 0)), show (2 * q) / 2 = q from by omega,
    v2nat_stable (2 * q - 1) q (by omega)]

/-- `Statement:` an odd number has 2-adic count 0. -/
theorem v2nat_odd (m : ℕ) : v2nat (2 * m + 1) (2 * m + 1) = 0 := by
  rw [v2nat_succ, ite_eq_left_of_eq_true _ _ (eq_true (by omega : (2 * m + 1) % 2 = 1))]

/-- `Statement:` `v2nat (2 ^ n) (2 ^ n) = n`. -/
theorem v2nat_two_pow (n : ℕ) : v2nat (2 ^ n) (2 ^ n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_comm, v2nat_two_mul _ (Nat.two_pow_pos n).ne', ih]

/-- `Statement:` `cnfToZp2`'s recursion (`ZeroParadox/Ordinal/Gentzen.lean`) on `ℕ`:
`0 ↦ 0` and `ω^e · n + a ↦ 2 ^ (v2nat (cnfToNat e) + 1) · n + cnfToNat a`. -/
def cnfToNat : ONote → ℕ
  | 0 => 0
  | oadd e n a => 2 ^ (v2nat (cnfToNat e) (cnfToNat e) + 1) * (n : ℕ) + cnfToNat a

/-- `Statement:` stage `n + 1` of ZP-N's ω-tower maps to `2 ^ (n + 1)`. -/
theorem cnfToNat_tower_succ (n : ℕ) : cnfToNat (tower (n + 1)) = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show 2 ^ (v2nat (cnfToNat (tower (n + 1))) (cnfToNat (tower (n + 1))) + 1) * ((1 : ℕ+) : ℕ)
        + 0 = _
      rw [ih, v2nat_two_pow]
      show 2 ^ (n + 1 + 1) * 1 + 0 = _
      rw [Nat.mul_one, Nat.add_zero]

/-- `Statement:` the `n`-th tower stage's image has 2-adic count `n`; the `ℕ` form of
`cnfToZp2_tower_valuation`. -/
theorem v2nat_cnfToNat_tower (n : ℕ) :
    v2nat (cnfToNat (tower n)) (cnfToNat (tower n)) = n := by
  cases n with
  | zero => rfl
  | succ n => rw [cnfToNat_tower_succ, v2nat_two_pow]

/-- `Statement:` for every `k` there is `N` with `2 ^ k` dividing the image of every tower stage
from `N` on. -/
theorem dyadicCollapse :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ k ∣ cnfToNat (tower n) := by
  intro k
  refine ⟨k, fun n hn => ?_⟩
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
      rw [cnfToNat_tower_succ]
      exact Nat.pow_dvd_pow 2 hn

/-- `Statement:` `dyadicCollapse`'s statement as a bare proposition (statement control). -/
def dyadicCollapseStatement : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ k ∣ cnfToNat (tower n)

example : dyadicCollapseStatement := dyadicCollapse

/-! ## § II. The bridge to `ℤ_[2]` -/

/-- `Statement:` `v2nat m m = padicValNat 2 m`. -/
theorem v2nat_eq_padicValNat (m : ℕ) : v2nat m m = padicValNat 2 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · rfl
      · rw [v2nat_two_mul q hq.ne', ih q (by omega), padicValNat.mul (by decide) hq.ne',
          padicValNat.self (by decide)]
        omega
    · rw [v2nat_odd, padicValNat.eq_zero_of_not_dvd]
      omega

/-- `Statement:` the `ℤ_[2]` valuation of `natToZ2 m` is `v2nat m m`. -/
theorem natToZ2_valuation (m : ℕ) : (natToZ2 m).valuation = v2nat m m := by
  rw [v2nat_eq_padicValNat]
  have h := Padic.valuation_natCast (p := 2) m
  have h2 := PadicInt.valuation_coe (p := 2) (m : ℤ_[2])
  push_cast at h2
  unfold natToZ2
  omega

/-- `Statement:` for every normal-form notation `x`, `natToZ2 (cnfToNat x.1) = cnfToZp2 x`. -/
theorem cnfToNat_natToZ2 (x : NONote) : natToZ2 (cnfToNat x.1) = cnfToZp2 x := by
  obtain ⟨o, h⟩ := x
  induction o with
  | zero => exact Nat.cast_zero
  | oadd e n a ihe iha =>
      have he := ihe h.fst
      have ha := iha h.snd
      show ((2 ^ (v2nat (cnfToNat e) (cnfToNat e) + 1) * (n : ℕ) + cnfToNat a : ℕ) : ℤ_[2]) =
        (2 : ℤ_[2]) ^ ((cnfToZp2 ⟨e, h.fst⟩).valuation + 1) * (n : ℤ_[2]) + cnfToZp2 ⟨a, h.snd⟩
      rw [← he, ← ha, natToZ2_valuation]
      unfold natToZ2
      push_cast
      rfl

/-- `Statement:` `tower_converges_to_zero`'s statement, proved from `dyadicCollapse` through
`cnfToNat_natToZ2`, `towerNONote_val` and `PadicInt.norm_int_le_pow_iff_dvd`. -/
theorem tendsto_of_dyadicCollapse :
    Filter.Tendsto (fun n => cnfToZp2 (towerNONote n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N, hN⟩ := dyadicCollapse k
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right, ← cnfToNat_natToZ2, towerNONote_val]
  have hd : ((2 : ℕ) : ℤ) ^ k ∣ ((cnfToNat (tower n) : ℕ) : ℤ) := by exact_mod_cast hN n hn
  have := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := (cnfToNat (tower n) : ℤ)) (n := k)).2 hd
  rw [Int.cast_natCast, zpow_neg, zpow_natCast] at this
  unfold natToZ2
  refine lt_of_le_of_lt this ?_
  rw [← inv_pow]
  push_cast
  simpa [one_div] using hk

/-- `Statement:` `tower_converges_to_zero`'s statement as a bare proposition (statement control). -/
def towerConvergesStatement : Prop :=
  Filter.Tendsto (fun n => cnfToZp2 (towerNONote n)) Filter.atTop (nhds 0)

example : towerConvergesStatement := tendsto_of_dyadicCollapse

/-! ## § III. Controls -/

-- Statement: CONTROL, the constant sequence `1` does not collapse: `2 ^ 1` does not divide `1`.
example : ¬ ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ k ∣ (1 : ℕ) := fun h => by
  obtain ⟨N, hN⟩ := h 1
  exact absurd (hN N le_rfl) (by decide)

-- Statement: CONTROL, off the tower the count does not follow the notation order: ω (tower stage 2)
-- maps to `4`, of 2-adic count 2; ω + 1 is above it (`ONote.cmp`, order on normal forms by
-- `ONote.cmp_compares`) and maps to `6`, of 2-adic count 1, as under `cnfToZp2`
-- (`ZeroParadox/Ordinal/CnfBridge.lean` § I).
example : cnfToNat (tower 2) = 4 ∧ v2nat 4 4 = 2 ∧
    ONote.cmp (tower 2) (oadd (oadd 0 1 0) 1 (oadd 0 1 0)) = .lt ∧
    cnfToNat (oadd (oadd 0 1 0) 1 (oadd 0 1 0)) = 6 ∧ v2nat 6 6 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## § IV. Valuation growth and the tower identity on ℕ

Restatements of STATEMENT-CARRIED `cnfToZp2_valuation_unbounded` (`ZeroParadox/Ordinal/Gentzen.lean`)
and `synVal_tower_eq_valuation` (`ZeroParadox/Ordinal/CnfBridge.lean`). Both read the count `v2nat`,
`0` at `0`, as `PadicInt.valuation` does; the controls below show `v2`'s `ℕ∞` reading (`v2_bot`). -/

/-- `Statement:` for every `k` some notation's image has 2-adic count at least `k`; the `ℕ` form of
`cnfToZp2_valuation_unbounded`, quantified over `ONote` (normal form not required). -/
theorem cnfToNat_valuation_unbounded :
    ∀ k : ℕ, ∃ x : ONote, k ≤ v2nat (cnfToNat x) (cnfToNat x) :=
  fun k => ⟨tower k, ge_of_eq (v2nat_cnfToNat_tower k)⟩

/-- `Statement:` `cnfToNat_valuation_unbounded`'s statement as a bare proposition (statement control). -/
def cnfToNatUnboundedStatement : Prop :=
  ∀ k : ℕ, ∃ x : ONote, k ≤ v2nat (cnfToNat x) (cnfToNat x)

example : cnfToNatUnboundedStatement := cnfToNat_valuation_unbounded

/-- `Statement:` the same proposition quantified over `NONote` (statement control for the
quantifier: its `#print axioms` is the measurement). -/
def cnfToNatUnboundedNFStatement : Prop :=
  ∀ k : ℕ, ∃ α : NONote, k ≤ v2nat (cnfToNat α.1) (cnfToNat α.1)

/-- `Statement:` on each tower stage the syntactic depth equals the 2-adic count of the `ℕ` image;
the `ℕ` form of `synVal_tower_eq_valuation`. -/
theorem synVal_tower_eq_v2nat (n : ℕ) :
    synVal (tower n) = v2nat (cnfToNat (tower n)) (cnfToNat (tower n)) := by
  rw [synVal_tower, v2nat_cnfToNat_tower]

/-- `Statement:` `synVal_tower_eq_v2nat`'s statement as a bare proposition (statement control). -/
def synValTowerStatement : Prop :=
  ∀ n : ℕ, synVal (tower n) = v2nat (cnfToNat (tower n)) (cnfToNat (tower n))

example : synValTowerStatement := synVal_tower_eq_v2nat

/-- `Statement:` for every normal-form notation `x`,
`(cnfToZp2 x).valuation = v2nat (cnfToNat x.1) (cnfToNat x.1)`. -/
theorem cnfToZp2_valuation_eq_v2nat (x : NONote) :
    (cnfToZp2 x).valuation = v2nat (cnfToNat x.1) (cnfToNat x.1) := by
  rw [← cnfToNat_natToZ2, natToZ2_valuation]

/-- `Statement:` `cnfToZp2_valuation_unbounded`'s statement, proved from `v2nat_cnfToNat_tower`
through `cnfToZp2_valuation_eq_v2nat` at the stages `towerNONote k`. -/
theorem cnfToZp2_valuation_unbounded_of_nat :
    ∀ k : ℕ, ∃ α : NONote, k ≤ (cnfToZp2 α).valuation := fun k =>
  ⟨towerNONote k, ge_of_eq (by rw [cnfToZp2_valuation_eq_v2nat, towerNONote_val,
    v2nat_cnfToNat_tower])⟩

/-- `Statement:` `cnfToZp2_valuation_unbounded`'s statement implies `cnfToNat_valuation_unbounded`'s. -/
theorem cnfToNat_valuation_unbounded_of_zp2
    (h : ∀ k : ℕ, ∃ α : NONote, k ≤ (cnfToZp2 α).valuation) :
    ∀ k : ℕ, ∃ x : ONote, k ≤ v2nat (cnfToNat x) (cnfToNat x) := fun k => by
  obtain ⟨α, hα⟩ := h k
  exact ⟨α.1, by rwa [cnfToZp2_valuation_eq_v2nat] at hα⟩

/-- `Statement:` `synVal_tower_eq_valuation`'s statement, proved from `synVal_tower_eq_v2nat`. -/
theorem synVal_tower_eq_valuation_of_nat (n : ℕ) :
    synVal (towerNONote n).1 = (cnfToZp2 (towerNONote n)).valuation := by
  rw [cnfToZp2_valuation_eq_v2nat, towerNONote_val, synVal_tower_eq_v2nat]

-- Statement: CONTROL, the zero convention: at the zero notation `v2nat` gives `0`, while `v2`, the
-- `ℕ∞` valuation, gives `⊤` (`v2_bot`), so `synVal_tower_eq_v2nat` at `n = 0` fails in `v2`'s reading.
example : v2nat (cnfToNat (tower 0)) (cnfToNat (tower 0)) = 0 ∧
    ((synVal (tower 0) : ℕ) : ℕ∞) ≠ v2 (cnfToNat (tower 0)) := by
  refine ⟨rfl, ?_⟩
  show ((0 : ℕ) : ℕ∞) ≠ v2 0
  rw [v2_bot]
  exact ENat.natCast_ne_top 0

-- Statement: CONTROL, in `v2`'s reading the unbounded statement is witnessed by the zero notation
-- alone, at every `k`.
example : ∀ k : ℕ, ∃ x : ONote, (k : ℕ∞) ≤ v2 (cnfToNat x) := fun k =>
  ⟨0, by rw [show cnfToNat 0 = 0 from rfl, v2_bot]; exact le_top⟩

-- Statement: CONTROL, a map `ONote → ℕ` with odd values has 2-adic count bounded by 0.
example : ¬ ∀ k : ℕ, ∃ x : ONote, k ≤ v2nat (2 * cnfToNat x + 1) (2 * cnfToNat x + 1) := fun h => by
  obtain ⟨x, hx⟩ := h 1
  rw [v2nat_odd] at hx
  omega

-- Statement: CONTROL, off the tower the identity fails: at ω + 1, `synVal` is 2 and the count is 1.
example : synVal (oadd (oadd 0 1 0) 1 (oadd 0 1 0)) = 2 ∧
    v2nat (cnfToNat (oadd (oadd 0 1 0) 1 (oadd 0 1 0)))
      (cnfToNat (oadd (oadd 0 1 0) 1 (oadd 0 1 0))) = 1 := ⟨rfl, rfl⟩

end ZeroParadox

section PurityCheck
open ZeroParadox
#print axioms v2nat_two_mul
#print axioms v2nat_odd
#print axioms v2nat_two_pow
#print axioms cnfToNat
#print axioms cnfToNat_tower_succ
#print axioms v2nat_cnfToNat_tower
#print axioms dyadicCollapse
#print axioms dyadicCollapseStatement
#print axioms v2nat_eq_padicValNat
#print axioms natToZ2_valuation
#print axioms cnfToNat_natToZ2
#print axioms tendsto_of_dyadicCollapse
#print axioms towerConvergesStatement
#print axioms cnfToNat_valuation_unbounded
#print axioms cnfToNatUnboundedStatement
#print axioms cnfToNatUnboundedNFStatement
#print axioms synVal_tower_eq_v2nat
#print axioms synValTowerStatement
#print axioms cnfToZp2_valuation_eq_v2nat
#print axioms cnfToZp2_valuation_unbounded_of_nat
#print axioms cnfToNat_valuation_unbounded_of_zp2
#print axioms synVal_tower_eq_valuation_of_nat
end PurityCheck
