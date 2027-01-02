-- multiplication maps on `ℚ_[p]` and `ℚ_[q]` for two primes, possibly equal: `ℤ_[p]` and its units are homeomorphic to `ℕ → Bool`, `ℚ_[p] ≃ₜ ℚ_[q]`; for nonzero `c`, `d` with `‖c‖ < 1`, `×c` and `×d` are conjugate iff `‖d‖ < 1` (the "if" half Jenkins and Spallone, arXiv:1011.2451v1, Proposition 7.1, p. 26, without its exponent); the expanding case; for `‖c‖ = 1` and `p ≠ q`, conjugate iff `c` has finite order and `d` has the same order; for nonzero `c`, `d` with `‖c‖ < 1`, the exponents `b` with `‖e x‖ ≤ C ‖x‖ ^ b` near `0`, for every conjugating `e`, are those at most `log ‖d‖ / log ‖c‖`.
import ZeroParadox.Multihomed.ContractingMultiplierConj
import Mathlib.Tactic

/-!
# Multipliers on `ℚ_[p]` and `ℚ_[q]` up to topological conjugacy

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Two primes `p`, `q`, possibly equal. The "if" half of § III is a known result of Jenkins and Spallone. Credits, search, and
two points in that paper to compare with §§ IV-V: `TwoPrimes.md`.
-/

set_option maxHeartbeats 400000

open Topology Filter ZeroParadox.UnitMultiplierConj ZeroParadox.ContractingMultiplierConj

namespace ZeroParadox.TwoPrimes

/-! ## § I. `ℤ_[p]` and its units are homeomorphic to `ℕ → Bool` -/

section Cantor

/-- `Statement:` let `X` be compact, nonempty and homeomorphic to `n` copies of itself by `a`.
    If the copies of copies separate points (`R k x y` reads "`x`, `y` agree to depth `k`"), then `X` is
    homeomorphic to the sequences in `Fin n`. -/
theorem homeo_digits {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {n : ℕ}
    (a : Fin n × X ≃ₜ X) (R : ℕ → X → X → Prop) (h0 : ∀ x y, R 0 x y)
    (hs : ∀ k i x y, R k x y → R (k + 1) (a (i, x)) (a (i, y)))
    (hR : ∀ x y, (∀ k, R k x y) → x = y) : Nonempty (X ≃ₜ (ℕ → Fin n)) := by
  let T : X → X := fun x => (a.symm x).2
  let f : X → ℕ → Fin n := fun x k => (a.symm (T^[k] x)).1
  have hT : Continuous T := continuous_snd.comp a.symm.continuous
  have hf : Continuous f := continuous_pi fun k =>
    continuous_fst.comp (a.symm.continuous.comp (hT.iterate k))
  have hinj : ∀ k x y, f x = f y → R k x y := by
    intro k
    induction k with
    | zero => exact fun x y _ => h0 x y
    | succ k ih =>
      intro x y h
      have h1 := hs k (a.symm x).1 _ _ (ih (T x) (T y) (funext fun j => congrFun h (j + 1)))
      have h2 : (a.symm x).1 = (a.symm y).1 := congrFun h 0
      have h3 : a ((a.symm x).1, T x) = x := a.apply_symm_apply x
      have h4 : a ((a.symm x).1, T y) = y := by rw [h2]; exact a.apply_symm_apply y
      rwa [h3, h4] at h1
  have hne : ∀ k (s : ℕ → Fin n), {x | ∀ j < k, f x j = s j}.Nonempty := by
    intro k
    induction k with
    | zero => exact fun s => ⟨Classical.arbitrary X, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      intro s
      obtain ⟨x, hx⟩ := ih fun j => s (j + 1)
      refine ⟨a (s 0, x), fun j hj => ?_⟩
      cases j with
      | zero => show (a.symm (a (s 0, x))).1 = s 0; rw [a.symm_apply_apply]
      | succ j =>
        show (a.symm (T^[j] (a.symm (a (s 0, x))).2)).1 = s (j + 1)
        rw [a.symm_apply_apply]; exact hx j (by omega)
  have hsurj : Function.Surjective f := fun s => by
    have hcl : ∀ k, IsClosed {x | ∀ j < k, f x j = s j} := fun k => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp hf) continuous_const
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => {x | ∀ j < k, f x j = s j}) (fun k x hx j hj => hx j (by omega))
      (fun k => hne k s) (hcl 0).isCompact hcl
    exact ⟨x, funext fun j => Set.mem_iInter.1 hx (j + 1) j (by omega)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨fun x y h => hR x y fun k => hinj k x y h, hsurj⟩) hf⟩

-- Statement: CONTROL, the separation of points is used: `Bool` is one copy of itself and is not
-- homeomorphic to the sequences in `Fin 1`.
example : Nonempty (Fin 1 × Bool ≃ₜ Bool) ∧ ¬ Nonempty (Bool ≃ₜ (ℕ → Fin 1)) :=
  ⟨⟨Homeomorph.uniqueProd (Fin 1) Bool⟩, fun ⟨e⟩ =>
    Bool.false_ne_true (e.injective (Subsingleton.elim _ _))⟩

/-- `Statement:` `m + 1` copies of `ℕ → Bool` are homeomorphic to `ℕ → Bool`, by a map that keeps
    agreement to depth `k`, and raises it by one if there are at least two copies: a prefix code. -/
theorem exists_prefix_code (m : ℕ) : ∃ a : Fin (m + 1) × (ℕ → Bool) ≃ₜ (ℕ → Bool),
    ∀ k i x y, (∀ j < k, x j = y j) → (∀ j < k, a (i, x) j = a (i, y) j) ∧
      (m ≠ 0 → ∀ j < k + 1, a (i, x) j = a (i, y) j) := by
  induction m with
  | zero =>
    refine ⟨Homeomorph.uniqueProd (Fin 1) _, fun k i x y h => ⟨h, fun h0 => absurd rfl h0⟩⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    let con : Bool → (ℕ → Bool) → ℕ → Bool := fun b x k => Nat.casesOn k b x
    have hcon : ∀ b, Continuous (con b) := fun b => continuous_pi fun k => by
      cases k with
      | zero => exact continuous_const
      | succ k => exact continuous_apply k
    have hci : ∀ {b b' x y}, con b x = con b' y → b = b' ∧ x = y := fun h =>
      ⟨congrFun h 0, funext fun k => congrFun h (k + 1)⟩
    let f : Fin (m + 1 + 1) × (ℕ → Bool) → ℕ → Bool := fun z =>
      Fin.cases (motive := fun _ => ℕ → Bool) (con false z.2) (fun i => con true (a (i, z.2))) z.1
    have hf : Continuous f := continuous_prod_of_discrete_left.2 fun i => by
      cases i using Fin.cases with
      | zero => exact hcon false
      | succ i => exact (hcon true).comp (a.continuous.comp (by fun_prop))
    have hb : Function.Bijective f := by
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ h
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact Prod.ext rfl (hci h).2
          | succ j => exact absurd (hci h).1 Bool.false_ne_true
        | succ i =>
          cases j using Fin.cases with
          | zero => exact absurd (hci h).1.symm Bool.false_ne_true
          | succ j =>
            have h1 := Prod.ext_iff.1 (a.injective (hci h).2)
            exact Prod.ext (congrArg Fin.succ h1.1) h1.2
      · intro y
        have hy : con (y 0) (fun k => y (k + 1)) = y := funext fun k => by cases k <;> rfl
        cases h : y 0 with
        | false => exact ⟨(0, fun k => y (k + 1)), by rw [h] at hy; exact hy⟩
        | true =>
          obtain ⟨⟨i, x⟩, hx⟩ := a.surjective fun k => y (k + 1)
          refine ⟨(i.succ, x), ?_⟩
          show con true (a (i, x)) = y
          rw [hx, ← h]; exact hy
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, fun k i x y h => ?_⟩
    have key : ∀ j < k + 1, f (i, x) j = f (i, y) j := fun j hj => by
      cases i using Fin.cases with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact h j (by omega)
      | succ i =>
        cases j with
        | zero => rfl
        | succ j => exact (ha k i x y h).1 j (by omega)
    exact ⟨fun j hj => key j (by omega), fun _ => key⟩

/-- `Statement:` finitely many copies of `ℕ → Bool`, at least one, are homeomorphic to `ℕ → Bool`. -/
theorem finite_prod_homeo_cantor (Q : Type*) [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
    [Nonempty Q] : Nonempty (Q × (ℕ → Bool) ≃ₜ (ℕ → Bool)) := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.card Q = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Nat.card_pos).symm⟩
  obtain ⟨a, -⟩ := exists_prefix_code m
  exact ⟨(((Finite.equivFin Q).trans (finCongr hm)).toHomeomorphOfDiscrete.prodCongr (.refl _)).trans a⟩

-- Statement: CONTROL, "at least one" is used.
example : ¬ Nonempty (Fin 0 × (ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
  fun ⟨e⟩ => (e.symm fun _ => true).1.elim0

/-- `Statement:` for `2 ≤ n` the sequences in `Fin n` are homeomorphic to `ℕ → Bool`. -/
theorem digits_homeo_cantor {n : ℕ} (hn : 2 ≤ n) : Nonempty ((ℕ → Fin n) ≃ₜ (ℕ → Bool)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨a, ha⟩ := exists_prefix_code (m + 1)
  obtain ⟨e⟩ := homeo_digits a (fun k x y => ∀ j < k, x j = y j)
    (fun _ _ j hj => absurd hj (Nat.not_lt_zero j))
    (fun k i x y h => (ha k i x y h).2 m.succ_ne_zero) fun x y h => funext fun j => h (j + 1) j (by omega)
  exact ⟨e.symm⟩

-- Statement: CONTROL, `2 ≤ n` is used.
example : ¬ Nonempty ((ℕ → Fin 1) ≃ₜ (ℕ → Bool)) := fun ⟨e⟩ =>
  Bool.false_ne_true (congrFun (e.symm.injective (Subsingleton.elim (e.symm fun _ => false)
    (e.symm fun _ => true))) 0)

variable (p : ℕ) [Fact p.Prime]

/-- `Statement:` `ℤ_[p]` is homeomorphic to `ℕ → Bool`: base `p` digits, then a prefix code. -/
theorem padicInt_homeo_cantor : Nonempty (ℤ_[p] ≃ₜ (ℕ → Bool)) := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hmem : ∀ x : ℤ_[p], x ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ (p : ℤ_[p]) ∣ x := fun x => by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  let f : Fin p × ℤ_[p] → ℤ_[p] := fun z => ((z.1 : ℕ) : ℤ_[p]) + p * z.2
  have hf : Continuous f := continuous_prod_of_discrete_left.2 fun i => by fun_prop
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have h' : ((i : ℕ) : ℤ_[p]) + p * x = ((j : ℕ) : ℤ_[p]) + p * y := h
      have h1 : (i : ℕ) = j := (PadicInt.existsUnique_mem_range (f (i, x))).unique
        ⟨i.2, (hmem _).2 ⟨x, by show _ + _ - _ = _; ring⟩⟩
        ⟨j.2, (hmem _).2 ⟨y, by show _ + _ - _ = _; rw [h']; ring⟩⟩
      rw [h1] at h'
      exact Prod.ext (Fin.ext h1) (mul_left_cancel₀ hp0 (add_left_cancel h'))
    · intro x
      obtain ⟨n, hn, h⟩ := PadicInt.exists_mem_range x
      obtain ⟨z, hz⟩ := (hmem _).1 h
      exact ⟨(⟨n, hn⟩, z), by show (n : ℤ_[p]) + p * z = x; rw [← hz]; ring⟩
  obtain ⟨e⟩ := homeo_digits (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf)
    (fun k x y => (p : ℤ_[p]) ^ k ∣ x - y) (fun _ _ => by simp)
    (fun k i x y h => by
      show _ ∣ ((i : ℕ) : ℤ_[p]) + p * x - (((i : ℕ) : ℤ_[p]) + p * y)
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ h)
    (fun x y h => PadicInt.ext_of_toZModPow.1 fun k => by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton]
      exact h k)
  obtain ⟨d⟩ := digits_homeo_cantor (Fact.out : p.Prime).two_le
  exact ⟨e.trans d⟩

/-- `Statement:` for `s ≠ 0` the units congruent to `1` mod `p ^ s` are homeomorphic to `ℕ → Bool`. -/
theorem oneModPow_homeo_cantor {s : ℕ} (hs : s ≠ 0) : Nonempty (oneModPow p s ≃ₜ (ℕ → Bool)) := by
  obtain ⟨b, -⟩ := padicInt_homeo_oneModPow (p := p) hs
  obtain ⟨z⟩ := padicInt_homeo_cantor p
  exact ⟨b.symm.trans z⟩

/-- `Statement:` the units of `ℤ_[p]` are homeomorphic to `ℕ → Bool`. -/
theorem units_homeo_cantor : Nonempty (ℤ_[p]ˣ ≃ₜ (ℕ → Bool)) := by
  have hH : IsOpen (oneModPow p 1 : Set ℤ_[p]ˣ) := isOpen_oneModPow 1
  obtain ⟨f, -⟩ := exists_coset_homeo _ hH
  have := QuotientGroup.discreteTopology hH
  have : Finite (ℤ_[p]ˣ ⧸ oneModPow p 1) := Subgroup.quotient_finite_of_isOpen _ hH
  obtain ⟨z⟩ := oneModPow_homeo_cantor p one_ne_zero
  obtain ⟨c⟩ := finite_prod_homeo_cantor (ℤ_[p]ˣ ⧸ oneModPow p 1)
  exact ⟨f.trans (((Homeomorph.refl _).prodCongr z).trans c)⟩

/-- `Statement:` the units of `ℤ_[p]` and of `ℤ_[q]` are homeomorphic, for any two primes. -/
theorem units_homeo (q : ℕ) [Fact q.Prime] : Nonempty (ℤ_[p]ˣ ≃ₜ ℤ_[q]ˣ) := by
  obtain ⟨e⟩ := units_homeo_cantor p
  obtain ⟨f⟩ := units_homeo_cantor q
  exact ⟨e.trans f.symm⟩

end Cantor

/-! ## § II. From the units to the field -/

section Polar
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- `Statement:` a continuous map of polar coordinates that keeps the exponent extends by `0 ↦ 0` to a
    continuous map from `ℚ_[p]` to `ℚ_[q]`. -/
theorem exists_continuous_polar {Φ : ℤ × ℤ_[p]ˣ → ℤ × ℤ_[q]ˣ} (hΦ : Continuous Φ)
    (h1 : ∀ y, (Φ y).1 = y.1) :
    ∃ g : ℚ_[p] → ℚ_[q], Continuous g ∧ g 0 = 0 ∧ ∀ y, g (polar y) = polar (Φ y) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  let g : ℚ_[p] → ℚ_[q] := Function.extend polar (polar ∘ Φ) fun _ => 0
  have g0 : g 0 = 0 := Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => polar_ne y hy
  have gp : ∀ y, g (polar y) = polar (Φ y) := polar_injective.extend_apply _ _
  refine ⟨g, continuous_iff_continuousAt.2 fun x => ?_, g0, gp⟩
  by_cases hx : x = 0
  · subst hx
    refine Metric.continuousAt_iff.2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt q hε
    refine ⟨(p : ℝ) ^ (-((M : ℤ) - 1)), zpow_pos (by linarith) _, fun {x} hx => ?_⟩
    rw [g0, dist_zero_right]
    rw [dist_zero_right] at hx
    by_cases h0 : x = 0
    · rw [h0, g0, norm_zero]; exact hε
    · obtain ⟨y, rfl⟩ := exists_polar h0
      rw [norm_polar, zpow_lt_zpow_iff_right₀ hp1] at hx
      rw [gp, norm_polar, h1]
      exact (zpow_le_zpow_right₀ hq1.le (by omega)).trans_lt hM
  · obtain ⟨y, rfl⟩ := exists_polar hx
    rw [← isOpenEmbedding_polar.continuousAt_iff, show g ∘ polar = polar ∘ Φ from funext gp]
    exact (isOpenEmbedding_polar.continuous.comp hΦ).continuousAt

-- Statement: CONTROL, keeping the exponent is used: the constant map to `(0, 1)` has no such extension.
example : ¬ ∃ g : ℚ_[p] → ℚ_[q], Continuous g ∧ g 0 = 0 ∧ ∀ y, g (polar y) = polar (0, 1) := by
  rintro ⟨g, hg, g0, gp⟩
  have h1 : Tendsto (fun n : ℕ => g ((p : ℚ_[p]) ^ n)) atTop (𝓝 (g 0)) := (hg.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
  have h2 : ∀ n : ℕ, g ((p : ℚ_[p]) ^ n) = polar (0, 1) := fun n => by
    rw [← gp ((n : ℤ), 1)]; simp [polar]
  simp only [h2, g0] at h1
  exact polar_ne _ (tendsto_nhds_unique tendsto_const_nhds h1)

/-- `Statement:` a homeomorphism of the units extends to one of the fields: `p ^ n * u ↦ q ^ n * φ u`,
    and `0 ↦ 0`. -/
theorem exists_homeo_polar (φ : ℤ_[p]ˣ ≃ₜ ℤ_[q]ˣ) :
    ∃ e : ℚ_[p] ≃ₜ ℚ_[q], e 0 = 0 ∧ ∀ n u, e (polar (n, u)) = polar (n, φ u) := by
  let Φ := (Homeomorph.refl ℤ).prodCongr φ
  obtain ⟨g, hg, g0, gp⟩ := exists_continuous_polar Φ.continuous fun _ => rfl
  obtain ⟨g', hg', g0', gp'⟩ := exists_continuous_polar Φ.symm.continuous fun _ => rfl
  refine ⟨{ toFun := g, invFun := g', left_inv := fun x => ?_, right_inv := fun x => ?_,
            continuous_toFun := hg, continuous_invFun := hg' }, g0, fun n u => gp (n, u)⟩
  · by_cases hx : x = 0
    · rw [hx, g0, g0']
    · obtain ⟨y, rfl⟩ := exists_polar hx
      rw [gp, gp', Φ.symm_apply_apply]
  · by_cases hx : x = 0
    · rw [hx, g0', g0]
    · obtain ⟨y, rfl⟩ := exists_polar hx
      rw [gp', gp, Φ.apply_symm_apply]

variable (p q) in
/-- `Statement:` `ℚ_[p]` and `ℚ_[q]` are homeomorphic, for any two primes. -/
theorem padic_homeo : Nonempty (ℚ_[p] ≃ₜ ℚ_[q]) := by
  obtain ⟨φ⟩ := units_homeo p q
  obtain ⟨e, -⟩ := exists_homeo_polar φ
  exact ⟨e⟩

/-! ## § III. Contractions and expansions -/

variable (p q) in
/-- `Statement:` some homeomorphism from `ℚ_[p]` to `ℚ_[q]` carries `×p` to `×q`. -/
theorem exists_homeo_prime_prime :
    ∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e ((p : ℚ_[p]) * x) = (q : ℚ_[q]) * e x := by
  obtain ⟨φ⟩ := units_homeo p q
  obtain ⟨e, e0, he⟩ := exists_homeo_polar φ
  have hpp : ∀ (r : ℕ) [Fact r.Prime], (r : ℚ_[r]) = polar (1, (1 : ℤ_[r]ˣ)) := fun r _ => by
    simp [polar]
  refine ⟨e, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, mul_zero, e0, mul_zero]
  · obtain ⟨⟨n, u⟩, rfl⟩ := exists_polar hx
    rw [hpp p, hpp q, polar_mul_polar, he, he, polar_mul_polar, one_mul, one_mul]

/-- `Statement:` for nonzero `c` in `ℚ_[p]` and `d` in `ℚ_[q]` with `‖c‖ < 1`, `×c` and `×d` are conjugate
    by a homeomorphism iff `‖d‖ < 1`. The "if" half is Jenkins and Spallone, arXiv:1011.2451v1,
    Proposition 7.1, p. 26, without the exponent. -/
theorem contraction_conj_iff_two {c : ℚ_[p]} {d : ℚ_[q]} (hc : c ≠ 0) (hd : d ≠ 0) (h : ‖c‖ < 1) :
    (∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e (c * x) = d * e x) ↔ ‖d‖ < 1 := by
  refine ⟨fun ⟨e, he⟩ => norm_lt_one_of_semiconj (c := c) (d := d) e.continuous.continuousAt
    (frequently_ne_of_injOn univ_mem e.injective.injOn) (.of_forall he) h, fun h' => ?_⟩
  obtain ⟨e, he⟩ := exists_homeo_prime_mul hc h
  obtain ⟨g, hg⟩ := exists_homeo_prime_prime p q
  obtain ⟨f, hf⟩ := exists_homeo_prime_mul hd h'
  refine ⟨(e.symm.trans g).trans f, fun x => ?_⟩
  show f (g (e.symm _)) = _ * f (g (e.symm x))
  rw [← hf, ← hg]; congr 2; rw [e.symm_apply_eq, he, e.apply_symm_apply]

-- Statement: CONTROL, neither nonzero hypothesis can be dropped: with exactly one of `c`, `d` equal to `0`
-- there is no conjugacy, though both norms can be below 1.
example {c : ℚ_[p]} {d : ℚ_[q]} (h : c = 0 ∧ d ≠ 0 ∨ c ≠ 0 ∧ d = 0) :
    ¬ ∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e (c * x) = d * e x := by
  rintro ⟨e, he⟩
  have h0 := he 0
  have h1 := he 1
  rcases h with ⟨rfl, hd⟩ | ⟨hc, rfl⟩
  · rw [zero_mul] at h0 h1
    exact zero_ne_one (e.injective (mul_left_cancel₀ hd (h0.symm.trans h1)))
  · rw [zero_mul] at h0 h1
    exact hc (by simpa using e.injective (h1.trans h0.symm))

/-- `Statement:` for `1 < ‖c‖` and any `d`, `×c` on `ℚ_[p]` and `×d` on `ℚ_[q]` are conjugate iff
    `1 < ‖d‖`. -/
theorem expansion_conj_iff_two {c : ℚ_[p]} {d : ℚ_[q]} (h : 1 < ‖c‖) :
    (∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e (c * x) = d * e x) ↔ 1 < ‖d‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
  by_cases hd : d = 0
  · refine iff_of_false (fun ⟨e, he⟩ => hc ?_) (by rw [hd, norm_zero]; exact zero_le_one.not_gt)
    have h1 := he 1
    have h0 := he 0
    rw [hd, zero_mul] at h0 h1
    simpa using e.injective (h1.trans h0.symm)
  have hc' : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  rw [← inv_lt_one₀ (norm_pos_iff.2 hd), ← norm_inv,
    ← contraction_conj_iff_two (inv_ne_zero hc) (inv_ne_zero hd) hc']
  refine exists_congr fun e => ⟨fun he x => ?_, fun he x => ?_⟩
  · rw [eq_inv_mul_iff_mul_eq₀ hd, ← he, mul_inv_cancel_left₀ hc]
  · rw [← inv_mul_eq_iff_eq_mul₀ hd, ← he, inv_mul_cancel_left₀ hc]

end Polar

/-! ## § IV. Norm one: two different primes leave only the roots of unity -/

section NormOne
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- `Statement:` the `(p - 1)`-th power of a unit of `ℤ_[p]` is congruent to `1` mod `p`. -/
theorem pow_sub_one_mem (a : ℤ_[p]ˣ) : a ^ (p - 1) ∈ oneModPow p 1 := by
  rw [mem_oneModPow_one, Units.val_pow_eq_pow_val, map_pow]
  exact ZMod.pow_card_sub_one_eq_one (a.isUnit.map PadicInt.toZMod).ne_zero

/-- `Statement:` `u ≡ 1` mod `p` gives `u ^ p ^ n → 1`. -/
theorem tendsto_pow_prime_pow {u : ℤ_[p]ˣ} (h : u ∈ oneModPow p 1) :
    Tendsto (fun n : ℕ => u ^ p ^ n) atTop (𝓝 1) := fun V hV => by
  obtain ⟨s, hs⟩ := exists_oneModPow_subset hV
  rw [mem_map]
  filter_upwards [eventually_ge_atTop s] with n hn
  exact hs (oneModPow_anti (by omega) (pow_prime_pow_mem_oneModPow h n))

-- Statement: CONTROL, `u ≡ 1` is used: for odd `p` the powers of `-1` stay at `-1`.
example (hp : p ≠ 2) : ¬ Tendsto (fun n : ℕ => (-1 : ℤ_[p]ˣ) ^ p ^ n) atTop (𝓝 1) := fun h => by
  simp only [(((Fact.out : p.Prime).odd_of_ne_two hp).pow).neg_one_pow] at h
  have h1 := congrArg (fun u : ℤ_[p]ˣ => (u : ℤ_[p])) (tendsto_nhds_unique tendsto_const_nhds h)
  norm_num at h1

/-- `Statement:` the units of `ℤ_[p]` carry the topology of `ℚ_[p]`. -/
theorem isInducing_units : IsInducing fun u : ℤ_[p]ˣ => ((u : ℤ_[p]) : ℚ_[p]) :=
  (PadicInt.isOpenEmbedding_coe.comp (Units.isOpenEmbedding_val (R := ℤ_[p]))).isInducing

/-- `Statement:` for `p ≠ q`, if a homeomorphism from `ℚ_[p]` to `ℚ_[q]` carries `×a` to `×b`, `a` and `b`
    units, then both have `(p - 1) * (q - 1)`-th power `1`. -/
theorem pow_eq_one_of_conj (hpq : p ≠ q) {a : ℤ_[p]ˣ} {b : ℤ_[q]ˣ} (e : ℚ_[p] ≃ₜ ℚ_[q])
    (he : ∀ x, e (((a : ℤ_[p]) : ℚ_[p]) * x) = ((b : ℤ_[q]) : ℚ_[q]) * e x) :
    a ^ ((p - 1) * (q - 1)) = 1 ∧ b ^ ((p - 1) * (q - 1)) = 1 := by
  have hit : ∀ (m : ℕ) x,
      e ((((a ^ m : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * x) = (((b ^ m : ℤ_[q]ˣ) : ℤ_[q]) : ℚ_[q]) * e x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', Units.val_mul, Units.val_mul, PadicInt.coe_mul, PadicInt.coe_mul,
        mul_assoc, he, ih, mul_assoc]
  set M := (p - 1) * (q - 1) with hM
  have hA : a ^ M ∈ oneModPow p 1 := by rw [hM, pow_mul]; exact pow_mem (pow_sub_one_mem a) _
  have hB : b ^ M ∈ oneModPow q 1 := by
    rw [hM, mul_comm, pow_mul]; exact pow_mem (pow_sub_one_mem b) _
  have h1 : Tendsto (fun n : ℕ => (b ^ M) ^ p ^ n) atTop (𝓝 1) := by
    refine isInducing_units.tendsto_nhds_iff.2 ?_
    have h2 := (isInducing_units.tendsto_nhds_iff.1 (tendsto_pow_prime_pow hA)).mul_const (e.symm 1)
    refine ((e.continuous.tendsto _).comp h2).congr' (.of_forall fun n => ?_) |>.trans ?_
    · show e ((((a ^ M) ^ p ^ n : ℤ_[p]ˣ) : ℤ_[p]) * _) = (((b ^ M) ^ p ^ n : ℤ_[q]ˣ) : ℤ_[q])
      rw [← pow_mul, hit, e.apply_symm_apply, mul_one, pow_mul]
    · simp
  have h2 : b ^ M = 1 := eq_one_of_forall_mem_oneModPow fun s => by
    obtain ⟨n, hn, hns⟩ := ((h1.eventually ((isOpen_oneModPow s).mem_nhds (one_mem _))).and
      (eventually_ge_atTop s)).exists
    have h3 : (b ^ M) ^ q ^ n ∈ oneModPow q s :=
      oneModPow_anti (by omega) (pow_prime_pow_mem_oneModPow hB n)
    obtain ⟨k, l, hkl⟩ := Nat.isCoprime_iff_coprime.2
      (((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).2 hpq).pow n n)
    rw [← zpow_one (b ^ M), ← hkl, zpow_add, mul_comm k, mul_comm l, zpow_mul, zpow_mul, zpow_natCast,
      zpow_natCast]
    exact (oneModPow q s).mul_mem ((oneModPow q s).zpow_mem hn k) ((oneModPow q s).zpow_mem h3 l)
  refine ⟨Units.ext (PadicInt.ext ?_), h2⟩
  have h3 := hit M 1
  rw [h2] at h3
  simpa using e.injective (h3.trans (by simp : _ = e 1))

/-- `Statement:` for `p ≠ q` and `‖c‖ = 1`, if a homeomorphism from `ℚ_[p]` to `ℚ_[q]` carries `×c` to
    `×d`, then `c` and `d` have finite order, and the same order. -/
theorem orderOf_eq_of_conj_norm_one (hpq : p ≠ q) {c : ℚ_[p]} {d : ℚ_[q]} (hc : ‖c‖ = 1)
    (h : ∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e (c * x) = d * e x) :
    IsOfFinOrder c ∧ IsOfFinOrder d ∧ orderOf c = orderOf d := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ y, e.symm (d * y) = c * e.symm y := fun y => by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have hd : ‖d‖ = 1 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact ((expansion_conj_iff_two h).1 ⟨e.symm, he'⟩).ne' hc
    · exact (norm_lt_one_of_semiconj (c := d) (d := c) e.symm.continuous.continuousAt
        (frequently_ne_of_injOn univ_mem e.symm.injective.injOn) (.of_forall he') h).ne hc
  obtain ⟨a, rfl⟩ : ∃ a : ℤ_[p]ˣ, ((a : ℤ_[p]) : ℚ_[p]) = c := ⟨_, PadicInt.mkUnits_eq hc⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[q]ˣ, ((b : ℤ_[q]) : ℚ_[q]) = d := ⟨_, PadicInt.mkUnits_eq hd⟩
  obtain ⟨h1, h2⟩ := pow_eq_one_of_conj hpq e he
  have hM : 0 < (p - 1) * (q - 1) := Nat.mul_pos
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt)
  have hit : ∀ (n : ℕ) x,
      e (((a : ℤ_[p]) : ℚ_[p]) ^ n * x) = ((b : ℤ_[q]) : ℚ_[q]) ^ n * e x := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_assoc, he, ih, mul_assoc]
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨_, hM, by exact_mod_cast congrArg (fun u : ℤ_[p]ˣ => ((u : ℤ_[p]) : ℚ_[p])) h1⟩,
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, hM, by exact_mod_cast congrArg (fun u : ℤ_[q]ˣ => ((u : ℤ_[q]) : ℚ_[q])) h2⟩,
    orderOf_eq_orderOf_iff.2 fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [h] using (hit n (e.symm 1)).symm
  · simpa [h] using hit n 1

/-- `Statement:` for a unit `a` of `ℤ_[p]` of finite order, the units are homeomorphic to
    `(ℕ → Bool) × ⟨a⟩`, with multiplication by `a` acting on the second factor only. -/
theorem exists_homeo_prod_zpowers {a : ℤ_[p]ˣ} (ha : IsOfFinOrder a) :
    ∃ F : ℤ_[p]ˣ ≃ₜ (ℕ → Bool) × Subgroup.zpowers a,
      ∀ u, F (a * u) = ((F u).1, ⟨a, Subgroup.mem_zpowers a⟩ * (F u).2) := by
  have hfin : Finite (Subgroup.zpowers a) := ha.finite_zpowers
  obtain ⟨s, hs⟩ := exists_oneModPow_subset (p := p)
    (((Set.toFinite (Subgroup.zpowers a : Set ℤ_[p]ˣ)).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (by simp : (1 : ℤ_[p]ˣ) ∈ ((Subgroup.zpowers a : Set ℤ_[p]ˣ) \ {1})ᶜ))
  let H := oneModPow p (s + 1)
  have hdis : Disjoint H (Subgroup.zpowers a) := Subgroup.disjoint_def.2 fun {x} hx hx' => by
    by_contra h1
    exact hs (oneModPow_anti s.le_succ hx) ⟨hx', h1⟩
  let L := H ⊔ Subgroup.zpowers a
  have hL : IsOpen (L : Set ℤ_[p]ˣ) := Subgroup.isOpen_mono le_sup_left (isOpen_oneModPow (s + 1))
  obtain ⟨z⟩ := oneModPow_homeo_cantor p s.succ_ne_zero
  have : CompactSpace H := z.symm.compactSpace
  let f : H × Subgroup.zpowers a → L := fun y =>
    ⟨y.1 * y.2, L.mul_mem (le_sup_left (a := H) y.1.2) (le_sup_right (a := H) y.2.2)⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hb : Function.Bijective f :=
    ⟨fun x y h => Subgroup.mul_injective_of_disjoint hdis (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨y, hy, w, hw, rfl⟩ := Subgroup.mem_sup.1 hx
      exact ⟨(⟨y, hy⟩, ⟨w, hw⟩), rfl⟩⟩
  let m : H × Subgroup.zpowers a ≃ₜ L :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf
  have hm : ∀ y, ((m y : L) : ℤ_[p]ˣ) = y.1 * y.2 := fun _ => rfl
  obtain ⟨g, hg⟩ := exists_coset_homeo L hL
  have := QuotientGroup.discreteTopology hL
  have : Finite (ℤ_[p]ˣ ⧸ L) := Subgroup.quotient_finite_of_isOpen _ hL
  obtain ⟨c⟩ := finite_prod_homeo_cantor (ℤ_[p]ˣ ⧸ L)
  let aL : L := ⟨a, le_sup_right (a := H) (Subgroup.mem_zpowers a)⟩
  have hma : ∀ l : L, m.symm (aL * l) = ((m.symm l).1, ⟨a, Subgroup.mem_zpowers a⟩ * (m.symm l).2) := by
    intro l
    rw [m.symm_apply_eq]
    refine Subtype.ext ?_
    have h1 := hm (m.symm l)
    rw [m.apply_symm_apply] at h1
    rw [hm]
    show a * (l : ℤ_[p]ˣ) = _ * (a * _)
    rw [h1, mul_left_comm]
  refine ⟨(g.trans ((Homeomorph.refl _).prodCongr (m.symm.trans (z.prodCongr (.refl _))))).trans
    ((Homeomorph.prodAssoc _ _ _).symm.trans (c.prodCongr (.refl _))), fun u => ?_⟩
  show (c ((g (aL * u)).1, z (m.symm (g (aL * u)).2).1), (m.symm (g (aL * u)).2).2) =
    (c ((g u).1, z (m.symm (g u).2).1), _ * (m.symm (g u).2).2)
  rw [hg, hma]

/-- `Statement:` for units `a` of `ℤ_[p]` and `b` of `ℤ_[q]` of the same finite order, `×a` on `ℚ_[p]` and
    `×b` on `ℚ_[q]` are conjugate by a homeomorphism; `p = q` is allowed. -/
theorem exists_homeo_of_orderOf_eq_two {a : ℤ_[p]ˣ} {b : ℤ_[q]ˣ} (ha : IsOfFinOrder a)
    (h : orderOf a = orderOf b) :
    ∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e (((a : ℤ_[p]) : ℚ_[p]) * x) = ((b : ℤ_[q]) : ℚ_[q]) * e x := by
  have hb : IsOfFinOrder b := orderOf_pos_iff.1 (h ▸ ha.orderOf_pos)
  have : Finite (Subgroup.zpowers a) := ha.finite_zpowers
  have : Finite (Subgroup.zpowers b) := hb.finite_zpowers
  obtain ⟨F, hF⟩ := exists_homeo_prod_zpowers ha
  obtain ⟨G, hG⟩ := exists_homeo_prod_zpowers hb
  have hgen : ∀ {A : Type} [Group A] (x : A) (y : Subgroup.zpowers x),
      y ∈ Subgroup.zpowers (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) := by
    rintro A _ x ⟨_, n, rfl⟩
    exact ⟨n, Subtype.ext (by simp)⟩
  let σ : Subgroup.zpowers a ≃* Subgroup.zpowers b := mulEquivOfOrderOfEq (hgen a) (hgen b)
    (by rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, h])
  have hσ : σ ⟨a, Subgroup.mem_zpowers a⟩ = ⟨b, Subgroup.mem_zpowers b⟩ :=
    mulEquivOfOrderOfEq_apply_gen _ _ _
  let φ : ℤ_[p]ˣ ≃ₜ ℤ_[q]ˣ :=
    (F.trans ((Homeomorph.refl _).prodCongr σ.toEquiv.toHomeomorphOfDiscrete)).trans G.symm
  have hφ : ∀ u, φ (a * u) = b * φ u := fun u => by
    have h1 : ∀ v, G (φ v) = ((F v).1, σ (F v).2) := fun v => G.apply_symm_apply _
    apply G.injective
    rw [hG, h1, h1, hF, map_mul, hσ]
  obtain ⟨e, e0, he⟩ := exists_homeo_polar φ
  have hmul : ∀ (r : ℕ) [Fact r.Prime] (c : ℤ_[r]ˣ) (n : ℤ) (u : ℤ_[r]ˣ),
      ((c : ℤ_[r]) : ℚ_[r]) * polar (n, u) = polar (n, c * u) := fun r _ c n u => by
    simp only [polar, Units.val_mul, PadicInt.coe_mul]; ring
  refine ⟨e, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, mul_zero, e0, mul_zero]
  · obtain ⟨⟨n, u⟩, rfl⟩ := exists_polar hx
    rw [hmul, he, he, hmul, hφ]

/-- `Statement:` for `p ≠ q` and `‖c‖ = 1`, `×c` on `ℚ_[p]` and `×d` on `ℚ_[q]` are conjugate by a
    homeomorphism iff `c` has finite order and `d` has the same order. -/
theorem norm_one_conj_iff_two (hpq : p ≠ q) {c : ℚ_[p]} {d : ℚ_[q]} (hc : ‖c‖ = 1) :
    (∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e (c * x) = d * e x) ↔ IsOfFinOrder c ∧ orderOf c = orderOf d := by
  refine ⟨fun h => have h1 := orderOf_eq_of_conj_norm_one hpq hc h; ⟨h1.1, h1.2.2⟩, fun ⟨h1, h2⟩ => ?_⟩
  have h3 : IsOfFinOrder d := orderOf_pos_iff.1 (h2 ▸ h1.orderOf_pos)
  obtain ⟨a, rfl⟩ : ∃ a : ℤ_[p]ˣ, ((a : ℤ_[p]) : ℚ_[p]) = c := ⟨_, PadicInt.mkUnits_eq hc⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[q]ˣ, ((b : ℤ_[q]) : ℚ_[q]) = d := ⟨_, PadicInt.mkUnits_eq h3.norm_eq_one⟩
  have hinj : ∀ (r : ℕ) [Fact r.Prime] (u : ℤ_[r]ˣ), orderOf ((u : ℤ_[r]) : ℚ_[r]) = orderOf u :=
    fun r _ u => orderOf_injective ((PadicInt.Coe.ringHom (p := r) : ℤ_[r] →* ℚ_[r]).comp (Units.coeHom _))
      (fun _ _ h => Units.ext (PadicInt.ext h)) u
  rw [hinj, hinj] at h2
  exact exists_homeo_of_orderOf_eq_two (orderOf_pos_iff.1 (hinj p a ▸ h1.orderOf_pos)) h2

/-- `Statement:` in `ℚ_[p]` and in `ℚ_[q]`, `-1` has norm 1 and is not `1`, and `×(-1)` and `×(-1)` are conjugate by
    a homeomorphism that takes `0` to `0`; any two primes. -/
theorem neg_one_conj (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    ‖(-1 : ℚ_[p])‖ = 1 ∧ (-1 : ℚ_[p]) ≠ 1 ∧ ‖(-1 : ℚ_[q])‖ = 1 ∧ (-1 : ℚ_[q]) ≠ 1 ∧
      ∃ e : ℚ_[p] ≃ₜ ℚ_[q], e 0 = 0 ∧ ∀ x, e (-1 * x) = -1 * e x := by
  have h2 : ∀ (r : ℕ) [Fact r.Prime], orderOf (-1 : ℤ_[r]ˣ) = 2 := fun r _ =>
    orderOf_eq_prime (by simp) fun h => by
      have h1 : (-1 : ℤ_[r]) = 1 := by simpa using congrArg Units.val h
      norm_num at h1
  obtain ⟨e, he⟩ := exists_homeo_of_orderOf_eq_two (p := p) (q := q) (a := -1) (b := -1)
    (orderOf_pos_iff.1 (by rw [h2]; norm_num)) (by rw [h2, h2])
  have he' : ∀ x, e (-1 * x) = -1 * e x := fun x => by simpa using he x
  refine ⟨by simp, by norm_num, by simp, by norm_num, e, ?_, he'⟩
  have h0 := he' 0
  rw [mul_zero, neg_one_mul] at h0
  exact self_eq_neg.1 h0

/-- `Statement:` `2` has infinite order in `ℚ_[p]`. -/
theorem not_isOfFinOrder_two : ¬ IsOfFinOrder (2 : ℚ_[p]) := fun h => by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 : 2 ^ n = 1 := by exact_mod_cast h1
  exact (Nat.one_lt_two_pow hn.ne').ne' h2

/-- `Statement:` `5` is prime, as `ℚ_[5]` needs; local to this file. -/
local instance tpFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `Statement:` `‖2‖ = 1` in `ℚ_[5]`. -/
theorem norm_two_five : ‖(2 : ℚ_[5])‖ = 1 := by
  exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 5) (n := 2)).2 (by norm_num)

-- Statement: CONTROL, `p ≠ q` is used: at `p = q = 5`, `2` has norm 1 and infinite order, and `×2` is
-- conjugate to itself.
example : ‖(2 : ℚ_[5])‖ = 1 ∧ ¬ IsOfFinOrder (2 : ℚ_[5]) ∧
    ∃ e : ℚ_[5] ≃ₜ ℚ_[5], ∀ x, e (2 * x) = 2 * e x :=
  ⟨norm_two_five, not_isOfFinOrder_two, .refl _, fun _ => rfl⟩

-- Statement: CONTROL, `‖c‖ = 1` is used: `×p` and `×q` are conjugate, and `p` has infinite order.
example : (∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e ((p : ℚ_[p]) * x) = (q : ℚ_[q]) * e x) ∧
    ¬ IsOfFinOrder (p : ℚ_[p]) :=
  ⟨exists_homeo_prime_prime p q, fun h => Padic.norm_p_lt_one.ne h.norm_eq_one⟩

-- Statement: CONTROL, finite order is used: `2` in `ℚ_[5]` and `2` in `ℚ_[3]` have the same `orderOf`,
-- namely 0, and are not conjugate.
example : orderOf (2 : ℚ_[5]) = orderOf (2 : ℚ_[3]) ∧
    ¬ ∃ e : ℚ_[5] ≃ₜ ℚ_[3], ∀ x, e (2 * x) = 2 * e x :=
  ⟨by rw [orderOf_eq_zero not_isOfFinOrder_two, orderOf_eq_zero not_isOfFinOrder_two],
    fun h => not_isOfFinOrder_two ((norm_one_conj_iff_two (by norm_num) norm_two_five).1 h).1⟩

-- Statement: CONTROL, equal orders are used: for `p ≠ q`, `×1` and `×(-1)` are not conjugate.
example (hpq : p ≠ q) : ¬ ∃ e : ℚ_[p] ≃ₜ ℚ_[q], ∀ x, e (1 * x) = -1 * e x := fun h => by
  have h1 := ((norm_one_conj_iff_two hpq norm_one).1 h).2
  rw [orderOf_one, eq_comm, orderOf_eq_one_iff] at h1
  norm_num at h1

end NormOne

/-! ## § V. How fast a conjugacy shrinks near `0` -/

section Exponent
variable {K L E F : Type*} [NormedField K] [NormedField L]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace L F]
  {c : K} {d : L} {h : E → F}

/-- `Statement:` a map carrying `c •` to `d •`, `c` and `d` nonzero, carries `c ^ n •` to `d ^ n •` for every integer `n`. -/
theorem semiconj_zpow_smul (hc : c ≠ 0) (hd : d ≠ 0) (H : ∀ x, h (c • x) = d • h x) (n : ℤ) (x : E) :
    h (c ^ n • x) = d ^ n • h x := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one₀ hc, mul_smul, ih, H, smul_smul, ← zpow_add_one₀ hd]
  | pred n ih =>
    have h1 : h (c⁻¹ • x) = d⁻¹ • h x := by
      rw [eq_inv_smul_iff₀ hd, ← H, smul_inv_smul₀ hc]
    rw [zpow_sub_one₀ hc, mul_smul, ih, h1, smul_smul, ← zpow_sub_one₀ hd]

/-- `Statement:` let closed balls of `E` be compact, `0 < ‖c‖ < 1` and `d ≠ 0`. A continuous `h` that vanishes only at `0` and
    carries `c •` to `d •` has `‖h x‖` between two positive multiples of `‖x‖ ^ (log ‖d‖ / log ‖c‖)`, for every `x ≠ 0`. -/
theorem exists_two_sided_bound [ProperSpace E] (hc : c ≠ 0) (hc1 : ‖c‖ < 1) (hd : d ≠ 0) (hh : Continuous h)
    (h0 : ∀ x, h x = 0 ↔ x = 0) (H : ∀ x, h (c • x) = d • h x) :
    ∃ A > 0, ∃ B > 0, ∀ x ≠ 0, A * ‖x‖ ^ (Real.log ‖d‖ / Real.log ‖c‖) ≤ ‖h x‖ ∧
      ‖h x‖ ≤ B * ‖x‖ ^ (Real.log ‖d‖ / Real.log ‖c‖) := by
  set a := Real.log ‖d‖ / Real.log ‖c‖ with ha
  have c0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have d0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hcd : ‖c‖ ^ a = ‖d‖ := by
    rw [Real.rpow_def_of_pos c0, ha, mul_div_cancel₀ _ (Real.log_neg c0 hc1).ne, Real.exp_log d0]
  let S : Set E := {x | ‖c‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : E) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => by simpa using hx.2
  let g : E → ℝ := fun x => ‖h x‖ / ‖x‖ ^ a
  have hg : ContinuousOn g S := fun x hx => by
    have hx0 : 0 < ‖x‖ := c0.trans_le hx.1
    exact ((hh.norm.continuousAt).div (continuous_norm.continuousAt.rpow_const (.inl hx0.ne'))
      (Real.rpow_pos_of_pos hx0 a).ne').continuousWithinAt
  have gpos : ∀ x ≠ 0, 0 < g x := fun x hx =>
    div_pos (norm_pos_iff.2 (mt (h0 x).1 hx)) (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) a)
  have gper : ∀ (n : ℤ) (x : E), g (c ^ n • x) = g x := fun n x => by
    show ‖h _‖ / _ = ‖h x‖ / _
    have h1 : (‖c‖ ^ n) ^ a = ‖d‖ ^ n := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul c0.le, mul_comm, Real.rpow_mul c0.le, hcd, Real.rpow_intCast]
    rw [semiconj_zpow_smul hc hd H, norm_smul, norm_smul, norm_zpow, norm_zpow,
      Real.mul_rpow (zpow_nonneg c0.le n) (norm_nonneg x), h1, mul_div_mul_left _ _ (zpow_pos d0 n).ne']
  have hit : ∀ x ≠ (0 : E), ∃ n : ℤ, c ^ n • x ∈ S := fun x hx => by
    obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 hx) (one_lt_inv₀ c0 |>.2 hc1)
    refine ⟨n + 1, ?_, ?_⟩
    · rw [norm_smul, norm_zpow, zpow_add_one₀ c0.ne']
      rw [inv_zpow] at h1
      have := (inv_lt_iff_one_lt_mul₀ (zpow_pos c0 n)).1 h1
      nlinarith
    · rw [norm_smul, norm_zpow]
      rw [inv_zpow] at h2
      calc _ ≤ ‖c‖ ^ (n + 1) * (‖c‖ ^ (n + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left h2 (zpow_nonneg c0.le _)
        _ = 1 := mul_inv_cancel₀ (zpow_pos c0 _).ne'
  by_cases hE : ∃ x : E, x ≠ 0
  · obtain ⟨x0, hx0⟩ := hE
    obtain ⟨n0, hn0⟩ := hit x0 hx0
    have sne : ∀ x ∈ S, x ≠ 0 := fun x hx => norm_pos_iff.1 (c0.trans_le hx.1)
    obtain ⟨y, hy, hmin⟩ := hS.exists_isMinOn ⟨_, hn0⟩ hg
    obtain ⟨z, hz, hmax⟩ := hS.exists_isMaxOn ⟨_, hn0⟩ hg
    refine ⟨g y, gpos y (sne y hy), g z, gpos z (sne z hz), fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hit x hx
    have hx' := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) a
    have h1 : g y ≤ g x := gper n x ▸ hmin hn
    have h2 : g x ≤ g z := gper n x ▸ hmax hn
    exact ⟨(le_div_iff₀ hx').1 h1, (div_le_iff₀ hx').1 h2⟩
  · exact ⟨1, one_pos, 1, one_pos, fun x hx => absurd ⟨x, hx⟩ hE⟩

/-- `Statement:` for such an `h`, with `E` not a single point, `‖h x‖ ≤ C ‖x‖ ^ b` near `0` for some `C` iff
    `b ≤ log ‖d‖ / log ‖c‖`. -/
theorem bound_near_zero_iff [ProperSpace E] [Nontrivial E] (hc : c ≠ 0) (hc1 : ‖c‖ < 1) (hd : d ≠ 0)
    (hh : Continuous h) (h0 : ∀ x, h x = 0 ↔ x = 0) (H : ∀ x, h (c • x) = d • h x) (b : ℝ) :
    (∃ C, ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ C * ‖x‖ ^ b) ↔ b ≤ Real.log ‖d‖ / Real.log ‖c‖ := by
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_two_sided_bound hc hc1 hd hh h0 H
  set a := Real.log ‖d‖ / Real.log ‖c‖
  constructor
  · rintro ⟨C, hC⟩
    by_contra! hab
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have t1 : Tendsto (fun n : ℕ => c ^ n • x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1).smul_const x
    have t2 : Tendsto (fun n : ℕ => C * ‖c ^ n • x‖ ^ (b - a)) atTop (𝓝 0) := by
      have := (t1.norm.rpow_const (p := b - a) (.inr (sub_pos.2 hab).le)).const_mul C
      simpa [Real.zero_rpow (sub_pos.2 hab).ne'] using this
    refine absurd (ge_of_tendsto t2 ((t1.eventually hC).mono fun n hn => ?_)) (not_le.2 hA)
    have hy : c ^ n • x ≠ 0 := smul_ne_zero (pow_ne_zero n hc) hx
    have py := norm_pos_iff.2 hy
    have h1 := (hAB _ hy).1.trans hn
    rw [Real.rpow_sub py, ← mul_div_assoc]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos py a)).2 h1
  · intro hab
    refine ⟨B, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos] with x hx
    by_cases hx0 : x = 0
    · rw [(h0 x).2 hx0, norm_zero]; positivity
    · exact (hAB x hx0).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hx0) (by simpa using hx) hab) hB.le)

-- Statement: CONTROL, "vanishes only at `0`" is used: the zero map carries `c •` to `d •` for all `c`, `d`, and satisfies
-- the bound for every `b`, so no real number `r` is the largest.
example (r : ℝ) : ¬ ∀ b : ℝ, (∃ C : ℝ, ∀ᶠ x : ℝ in 𝓝 0, ‖(0 : ℝ)‖ ≤ C * ‖x‖ ^ b) ↔ b ≤ r := fun h =>
  absurd ((h (r + 1)).1 ⟨0, by simp⟩) (by linarith)

end Exponent

section ExponentPadic
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- `Statement:` for `‖c‖ < 1`, a homeomorphism from `ℚ_[p]` to `ℚ_[q]` carrying `×c` to `×d` is `0` at `0` and nowhere else. -/
theorem conj_eq_zero_iff {c : ℚ_[p]} {d : ℚ_[q]} (hc1 : ‖c‖ < 1) (e : ℚ_[p] ≃ₜ ℚ_[q])
    (he : ∀ x, e (c * x) = d * e x) (x : ℚ_[p]) : e x = 0 ↔ x = 0 := by
  have hd1 : ‖d‖ < 1 := ContractingMultiplierConj.norm_lt_one_of_semiconj (c := c) (d := d)
    e.continuous.continuousAt (ContractingMultiplierConj.frequently_ne_of_injOn univ_mem e.injective.injOn)
    (.of_forall he) hc1
  have h1 := he 0
  rw [mul_zero] at h1
  have h2 : (1 - d) * e 0 = 0 := by linear_combination h1
  have h3 : e 0 = 0 := (mul_eq_zero.1 h2).resolve_left fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hd1; exact lt_irrefl _ hd1
  exact ⟨fun h => e.injective (h.trans h3.symm), fun h => h ▸ h3⟩

/-- `Statement:` for `0 < ‖c‖ < 1` and `d ≠ 0`, every homeomorphism `e` from `ℚ_[p]` to `ℚ_[q]` carrying `×c` to `×d` has
    `‖e x‖ ≤ C ‖x‖ ^ b` near `0` for some `C` iff `b ≤ log ‖d‖ / log ‖c‖`. -/
theorem exponent_iff_two {c : ℚ_[p]} {d : ℚ_[q]} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) (hd : d ≠ 0)
    (e : ℚ_[p] ≃ₜ ℚ_[q]) (he : ∀ x, e (c * x) = d * e x) (b : ℝ) :
    (∃ C, ∀ᶠ x in 𝓝 0, ‖e x‖ ≤ C * ‖x‖ ^ b) ↔ b ≤ Real.log ‖d‖ / Real.log ‖c‖ :=
  bound_near_zero_iff (E := ℚ_[p]) (F := ℚ_[q]) hc hc1 hd e.continuous (conj_eq_zero_iff hc1 e he) he b

/-- `Statement:` that quotient is `(ord d * log q) / (ord c * log p)`, `ord` the valuation. -/
theorem log_norm_div_log_norm {c : ℚ_[p]} {d : ℚ_[q]} (hc : c ≠ 0) (hd : d ≠ 0) :
    Real.log ‖d‖ / Real.log ‖c‖ =
      (d.valuation * Real.log q) / (c.valuation * Real.log p) := by
  rw [Padic.norm_eq_zpow_neg_valuation hc, Padic.norm_eq_zpow_neg_valuation hd, Real.log_zpow,
    Real.log_zpow]
  push_cast
  rw [neg_mul, neg_mul, neg_div_neg_eq]

/-- `Statement:` for one prime, the largest such `b` is `ord d / ord c`. -/
theorem exponent_iff_one_prime {c d : ℚ_[p]} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) (hd : d ≠ 0)
    (e : ℚ_[p] ≃ₜ ℚ_[p]) (he : ∀ x, e (c * x) = d * e x) (b : ℝ) :
    (∃ C, ∀ᶠ x in 𝓝 0, ‖e x‖ ≤ C * ‖x‖ ^ b) ↔ b ≤ (d.valuation : ℝ) / c.valuation := by
  have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne'
  rw [exponent_iff_two hc hc1 hd e he, log_norm_div_log_norm hc hd, mul_div_mul_right _ _ hp]

/-- `Statement:` CONTROL, the order of the quotient matters: at `c = p ^ 2`, `d = p`, conjugating homeomorphisms exist, and none
    satisfies the bound near `0` with exponent `ord c / ord d`, which is `2`. -/
theorem exponent_control_sq : (∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e ((p : ℚ_[p]) ^ 2 * x) = p * e x) ∧
    ∀ e : ℚ_[p] ≃ₜ ℚ_[p], (∀ x, e ((p : ℚ_[p]) ^ 2 * x) = p * e x) →
      ¬ ∃ C, ∀ᶠ x in 𝓝 0, ‖e x‖ ≤ C * ‖x‖ ^
        ((((p : ℚ_[p]) ^ 2).valuation : ℝ) / (p : ℚ_[p]).valuation) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have h2 : ‖(p : ℚ_[p]) ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp1 two_ne_zero
  refine ⟨(ContractingMultiplierConj.contraction_conj_iff (pow_ne_zero 2 hp0) hp0 h2).2 hp1,
    fun e he h => ?_⟩
  have h3 := (exponent_iff_one_prime (pow_ne_zero 2 hp0) h2 hp0 e he _).1 h
  rw [Padic.valuation_pow, Padic.valuation_p] at h3
  norm_num at h3

-- Statement: CONTROL, `‖c‖ < 1` is used: at `c = d = 1` the quotient is `0`, and the identity satisfies the bound with `b = 1`.
example : Real.log ‖(1 : ℚ_[p])‖ / Real.log ‖(1 : ℚ_[p])‖ = 0 ∧
    ∃ C : ℝ, ∀ᶠ x : ℚ_[p] in 𝓝 0, ‖Homeomorph.refl ℚ_[p] x‖ ≤ C * ‖x‖ ^ (1 : ℝ) :=
  ⟨by simp, 1, .of_forall fun x => by simp⟩

/-- `Statement:` CONTROL, the logarithms of the primes are used: conjugating homeomorphisms from `×3` on `ℚ_[3]` to `×2` on
    `ℚ_[2]` exist, and none satisfies the bound near `0` with exponent `1`, the quotient of the valuations in either order. -/
theorem exponent_control_three_two : (∃ e : ℚ_[3] ≃ₜ ℚ_[2], ∀ x, e (3 * x) = 2 * e x) ∧
    ∀ e : ℚ_[3] ≃ₜ ℚ_[2], (∀ x, e (3 * x) = 2 * e x) →
      ¬ ∃ C, ∀ᶠ x in 𝓝 0, ‖e x‖ ≤ C * ‖x‖ ^ (1 : ℝ) := by
  have h3 : ((3 : ℕ) : ℚ_[3]) = 3 := by norm_num
  have h2 : ((2 : ℕ) : ℚ_[2]) = 2 := by norm_num
  have n3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by rw [← h3, Padic.norm_p]; norm_num
  have n2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by rw [← h2, Padic.norm_p]; norm_num
  refine ⟨by simpa only [h3, h2] using exists_homeo_prime_prime 3 2, fun e he h => ?_⟩
  have h1 := (exponent_iff_two (by norm_num) (by rw [n3]; norm_num) (by norm_num) e he 1).1 h
  rw [n3, n2, Real.log_inv, Real.log_inv, neg_div_neg_eq, one_le_div (Real.log_pos (by norm_num))] at h1
  exact absurd h1 (not_le.2 (Real.log_lt_log (by norm_num) (by norm_num)))

end ExponentPadic

end ZeroParadox.TwoPrimes

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.TwoPrimes
#print axioms homeo_digits
#print axioms exists_prefix_code
#print axioms finite_prod_homeo_cantor
#print axioms digits_homeo_cantor
#print axioms padicInt_homeo_cantor
#print axioms oneModPow_homeo_cantor
#print axioms units_homeo_cantor
#print axioms units_homeo
#print axioms exists_continuous_polar
#print axioms exists_homeo_polar
#print axioms padic_homeo
#print axioms exists_homeo_prime_prime
#print axioms contraction_conj_iff_two
#print axioms expansion_conj_iff_two
#print axioms pow_sub_one_mem
#print axioms tendsto_pow_prime_pow
#print axioms isInducing_units
#print axioms pow_eq_one_of_conj
#print axioms orderOf_eq_of_conj_norm_one
#print axioms exists_homeo_prod_zpowers
#print axioms exists_homeo_of_orderOf_eq_two
#print axioms norm_one_conj_iff_two
#print axioms neg_one_conj
#print axioms not_isOfFinOrder_two
#print axioms tpFactPrimeFive
#print axioms norm_two_five
#print axioms semiconj_zpow_smul
#print axioms exists_two_sided_bound
#print axioms bound_near_zero_iff
#print axioms conj_eq_zero_iff
#print axioms exponent_iff_two
#print axioms log_norm_div_log_norm
#print axioms exponent_iff_one_prime
#print axioms exponent_control_sq
#print axioms exponent_control_three_two
end PurityCheck
