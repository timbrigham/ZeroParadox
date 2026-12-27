-- for nonzero `c`, `d` in `ℚ_[p]` with `‖c‖ < 1`, `x ↦ c x` and `x ↦ d x` are conjugate by a homeomorphism of `ℚ_[p]` iff `‖d‖ < 1`: a formal proof of a known result, the one-prime case of Jenkins and Spallone, arXiv:1011.2451v1, Proposition 7.1, without its growth exponent; the expanding case; on `OnePoint ℚ_[p]`, one class off norm 1; the contrast with norm 1 at `p = 5`.
import ZeroParadox.Multihomed.UnitMultiplierConj
import Mathlib.Tactic

/-!
# Contracting and expanding multipliers on `ℚ_[p]` up to topological conjugacy

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

A formal proof of a known result, Jenkins and Spallone, arXiv:1011.2451v1, Proposition 7.1, p. 26, for
one prime and without the exponent. Scope, source, search: `ContractingMultiplierConj.md`.
-/

set_option maxHeartbeats 400000

open Topology Filter ZeroParadox.UnitMultiplierConj

namespace ZeroParadox.ContractingMultiplierConj

/-! ## § I. The unit shell is homeomorphic to any positive number of copies of itself -/

section Shell
variable {p : ℕ} [Fact p.Prime]

/-- `Statement:` a multiple of `p` in `ℤ_[p]` has norm below 1. -/
theorem norm_prime_mul_lt_one (z : ℤ_[p]) : ‖(p : ℤ_[p]) * z‖ < 1 :=
  (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_mul_right _ _)

/-- `Statement:` `ℤ_[p]` is the unit shell and a smaller copy of `ℤ_[p]`. -/
theorem units_sum_padicInt_homeo : Nonempty (ℤ_[p]ˣ ⊕ ℤ_[p] ≃ₜ ℤ_[p]) := by
  let f : ℤ_[p]ˣ ⊕ ℤ_[p] → ℤ_[p] := Sum.elim (fun u => (u : ℤ_[p])) (fun z => (p : ℤ_[p]) * z)
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hf : Continuous f := Units.continuous_val.sumElim (by fun_prop)
  have hb : Function.Bijective f := by
    constructor
    · rintro (u | z) (v | w) h
      · exact congrArg _ (Units.ext h)
      · have h1 := norm_prime_mul_lt_one w
        rw [← show (u : ℤ_[p]) = p * w from h, PadicInt.norm_units] at h1
        exact absurd h1 (lt_irrefl _)
      · have h1 := norm_prime_mul_lt_one z
        rw [show (p : ℤ_[p]) * z = v from h, PadicInt.norm_units] at h1
        exact absurd h1 (lt_irrefl _)
      · exact congrArg _ (mul_left_cancel₀ hp0 h)
    · intro x
      rcases (PadicInt.norm_le_one x).lt_or_eq with h | h
      · obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd x).1 h
        exact ⟨.inr z, hz.symm⟩
      · obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.2 h
        exact ⟨.inl u, hu⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf⟩

/-- `Statement:` for `s ≠ 0`, the units congruent to `1` mod `p ^ s` are a copy of `ℤ_[p]`, by
    `z ↦ 1 + p ^ s * z`. -/
theorem padicInt_homeo_oneModPow {s : ℕ} (hs : s ≠ 0) : Nonempty (ℤ_[p] ≃ₜ oneModPow p s) := by
  have hp0 : (p : ℤ_[p]) ^ s ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hu : ∀ z : ℤ_[p], IsUnit (1 + (p : ℤ_[p]) ^ s * z) := fun z => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      (PadicInt.mem_nonunits.2 (norm_prime_mul_lt_one (-((p : ℤ_[p]) ^ m * z))))
    convert h using 1; rw [Nat.succ_eq_add_one]; ring
  let f : ℤ_[p] → oneModPow p s := fun z =>
    ⟨(hu z).unit, by rw [mem_oneModPow, IsUnit.unit_spec, add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk
      ((Units.isOpenEmbedding_val (R := ℤ_[p])).isEmbedding.continuous_iff.2 ?_) _
    show Continuous fun z => (((hu z).unit : ℤ_[p]ˣ) : ℤ_[p])
    simp only [IsUnit.unit_spec]; fun_prop
  have hb : Function.Bijective f := by
    constructor
    · intro z w h
      have h1 : 1 + (p : ℤ_[p]) ^ s * z = 1 + (p : ℤ_[p]) ^ s * w :=
        congrArg (fun x : oneModPow p s => ((x : ℤ_[p]ˣ) : ℤ_[p])) h
      exact mul_left_cancel₀ hp0 (add_left_cancel h1)
    · rintro ⟨u, h⟩
      obtain ⟨z, hz⟩ := mem_oneModPow.1 h
      refine ⟨z, Subtype.ext (Units.ext ?_)⟩
      show 1 + (p : ℤ_[p]) ^ s * z = u
      linear_combination -hz
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf⟩

/-- `Statement:` `m + 1` copies of a space are `m` copies and one more. -/
theorem fin_succ_prod_homeo (m : ℕ) (X : Type*) [TopologicalSpace X] :
    Nonempty (Fin (m + 1) × X ≃ₜ (Fin m × X) ⊕ X) :=
  ⟨(((finSumFinEquiv (m := m) (n := 1)).symm.toHomeomorphOfDiscrete).prodCongr (.refl X)).trans
    (Homeomorph.sumProdDistrib.trans
      ((Homeomorph.refl _).sumCongr (Homeomorph.uniqueProd (Fin 1) X)))⟩

/-- `Statement:` the unit shell is homeomorphic to two disjoint copies of itself. -/
theorem units_homeo_sum_self : Nonempty (ℤ_[p]ˣ ≃ₜ ℤ_[p]ˣ ⊕ ℤ_[p]ˣ) := by
  obtain ⟨s⟩ := units_sum_padicInt_homeo (p := p)
  obtain ⟨b⟩ := padicInt_homeo_oneModPow (p := p) one_ne_zero
  have hH : IsOpen (oneModPow p 1 : Set ℤ_[p]ˣ) := isOpen_oneModPow 1
  obtain ⟨f, -⟩ := exists_coset_homeo _ hH
  have := QuotientGroup.discreteTopology hH
  have : Finite (ℤ_[p]ˣ ⧸ oneModPow p 1) := Subgroup.quotient_finite_of_isOpen _ hH
  obtain ⟨m, hm⟩ : ∃ m, Nat.card (ℤ_[p]ˣ ⧸ oneModPow p 1) = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Nat.card_pos).symm⟩
  let q : (ℤ_[p]ˣ ⧸ oneModPow p 1) ≃ Fin (m + 1) := (Finite.equivFin _).trans (finCongr hm)
  obtain ⟨c⟩ := fin_succ_prod_homeo m ℤ_[p]
  let g : ℤ_[p]ˣ ≃ₜ (Fin m × ℤ_[p]) ⊕ ℤ_[p] :=
    f.trans ((q.toHomeomorphOfDiscrete.prodCongr b.symm).trans c)
  exact ⟨g.trans (((Homeomorph.refl _).sumCongr (s.symm.trans (Homeomorph.sumComm _ _))).trans
    ((Homeomorph.sumAssoc _ _ _).symm.trans (g.symm.sumCongr (.refl _))))⟩

/-- `Statement:` the unit shell is homeomorphic to `k + 1` disjoint copies of itself. -/
theorem units_homeo_fin_prod (k : ℕ) : Nonempty (ℤ_[p]ˣ ≃ₜ Fin (k + 1) × ℤ_[p]ˣ) := by
  induction k with
  | zero => exact ⟨(Homeomorph.uniqueProd (Fin 1) _).symm⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨d⟩ := units_homeo_sum_self (p := p)
    obtain ⟨c⟩ := fin_succ_prod_homeo (k + 1) ℤ_[p]ˣ
    exact ⟨d.trans ((e.sumCongr (.refl _)).trans c.symm)⟩

end Shell

/-! ## § II. Untwisting -/

/-- `Statement:` for any homeomorphism `T` of any space `X`, a homeomorphism of `ℤ × X` that keeps the
    integer carries `(n, x) ↦ (n + 1, x)` to `(n, x) ↦ (n + 1, T x)`; it applies `T ^ n` at `n`.
    `Reading:` once the index moves, `T` is a choice of coordinates. -/
theorem exists_untwist {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    ∃ f : ℤ × X ≃ₜ ℤ × X, (∀ y, (f y).1 = y.1) ∧
      ∀ n x, f (n + 1, x) = (n + 1, T (f (n, x)).2) := by
  refine ⟨{ Equiv.prodShear (Equiv.refl ℤ) (fun n => (T ^ n).toEquiv) with
            continuous_toFun := continuous_prod_of_discrete_left.2 fun n =>
              continuous_const.prodMk (T ^ n).continuous
            continuous_invFun := continuous_prod_of_discrete_left.2 fun n =>
              continuous_const.prodMk (T ^ n).symm.continuous }, fun _ => rfl, fun n x => ?_⟩
  show (n + 1, (T ^ (n + 1)) x) = (n + 1, T ((T ^ n) x))
  rw [add_comm n 1, zpow_add, zpow_one]; rfl

-- Statement: CONTROL, the index held fixed: `(n, x) ↦ (n, x)` is carried to `(n, x) ↦ (n, T x)` only
-- for `T` the identity.
example {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (f : ℤ × X ≃ₜ ℤ × X)
    (h : ∀ n x, f (n, x) = ((f (n, x)).1, T (f (n, x)).2)) (x : X) : T x = x := by
  have h1 := h (f.symm (0, x)).1 (f.symm (0, x)).2
  rw [Prod.mk.eta, f.apply_symm_apply] at h1
  exact (congrArg Prod.snd h1).symm

/-! ## § III. The classification on `ℚ_[p]` -/

section Field
variable {p : ℕ} [Fact p.Prime]

/-- `Statement:` in polar coordinates multiplication adds the exponents and multiplies the units. -/
theorem polar_mul_polar (x y : ℤ × ℤ_[p]ˣ) :
    polar x * polar y = polar (x.1 + y.1, x.2 * y.2) := by
  simp only [polar, Units.val_mul, PadicInt.coe_mul, zpow_add₀ (natCast_prime_ne_zero (p := p))]
  ring

/-- `Statement:` for `c ≠ 0` with `‖c‖ < 1`, some homeomorphism of `ℚ_[p]` conjugates `x ↦ p x` to
    `x ↦ c x`. -/
theorem exists_homeo_prime_mul {c : ℚ_[p]} (hc : c ≠ 0) (h : ‖c‖ < 1) :
    ∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e ((p : ℚ_[p]) * x) = c * e x := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨⟨K, u⟩, rfl⟩ := exists_polar hc
  have hK : 0 < K := by
    rw [norm_polar, zpow_lt_one_iff_right₀ hp1] at h; simpa using h
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = ((k + 1 : ℕ) : ℤ) := ⟨(K - 1).toNat, by omega⟩
  obtain ⟨θ⟩ := units_homeo_fin_prod (p := p) k
  obtain ⟨f, hf1, hf⟩ :=
    exists_untwist ((Homeomorph.refl (Fin (k + 1))).prodCongr (Homeomorph.mulLeft u))
  let R : ℤ × (Fin (k + 1) × ℤ_[p]ˣ) ≃ₜ ℤ × ℤ_[p]ˣ := (Homeomorph.prodAssoc ℤ _ _).symm.trans
    ((Int.divModEquiv (k + 1)).symm.toHomeomorphOfDiscrete.prodCongr (.refl _))
  have hR : ∀ y, R y = (y.1 * ((k + 1 : ℕ) : ℤ) + (y.2.1 : ℕ), y.2.2) := fun y => by
    show ((Int.divModEquiv (k + 1)).symm (y.1, y.2.1), y.2.2) = _
    simp [Int.divModEquiv]
  let Φ : ℤ × ℤ_[p]ˣ ≃ₜ ℤ × ℤ_[p]ˣ := ((Homeomorph.refl ℤ).prodCongr θ).trans (f.trans R)
  have hΦ : ∀ n g, Φ (n, g) =
      (n * ((k + 1 : ℕ) : ℤ) + ((f (n, θ g)).2.1 : ℕ), (f (n, θ g)).2.2) := fun n g => by
    show R (f (n, θ g)) = _
    rw [hR, hf1]
  have hstep : ∀ n g, Φ (1 + n, g) = (((k + 1 : ℕ) : ℤ) + (Φ (n, g)).1, u * (Φ (n, g)).2) :=
    fun n g => by
      rw [hΦ, hΦ, add_comm 1 n, hf]
      exact Prod.ext (by
        show (n + 1) * ((k + 1 : ℕ) : ℤ) + ((f (n, θ g)).2.1 : ℕ) = _ + (_ + _); ring) rfl
  have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  have hdiv : ∀ x, (Φ x).1 / ((k + 1 : ℕ) : ℤ) = x.1 := fun ⟨n, g⟩ => by
    rw [hΦ, add_comm, Int.add_mul_ediv_right _ _ hk.ne', Int.ediv_eq_zero_of_lt (by positivity)
      (by exact_mod_cast (f (n, θ g)).2.1.2), zero_add]
  have hg : ∀ M : ℤ, ∃ m : ℤ, ∀ x, m ≤ x.1 → M ≤ (Φ x).1 := fun M => ⟨|M|, fun x hx => by
    rw [← hdiv x, Int.le_ediv_iff_mul_le hk] at hx
    exact (le_abs_self M).trans ((le_mul_of_one_le_right (abs_nonneg M) (by omega)).trans hx)⟩
  have hg' : ∀ M : ℤ, ∃ m : ℤ, ∀ x, m ≤ x.1 → M ≤ (Φ.symm x).1 := fun M =>
    ⟨M * ((k + 1 : ℕ) : ℤ), fun x hx => by
      rw [← hdiv (Φ.symm x), Φ.apply_symm_apply]; exact (Int.le_ediv_iff_mul_le hk).2 hx⟩
  refine ⟨{ toFun := extendZero Φ
            invFun := extendZero Φ.symm
            left_inv := extendZero_extendZero Φ.symm_apply_apply
            right_inv := extendZero_extendZero Φ.apply_symm_apply
            continuous_toFun := continuous_extendZero Φ.continuous hg
            continuous_invFun := continuous_extendZero Φ.symm.continuous hg' }, fun x => ?_⟩
  show extendZero Φ _ = _ * extendZero Φ x
  by_cases hx : x = 0
  · rw [hx, mul_zero, extendZero_zero, mul_zero]
  · obtain ⟨⟨n, g⟩, rfl⟩ := exists_polar hx
    have hpp : (p : ℚ_[p]) = polar (1, (1 : ℤ_[p]ˣ)) := by simp [polar]
    rw [hpp, polar_mul_polar, extendZero_polar, extendZero_polar, polar_mul_polar, one_mul, hstep]

/-- `Statement:` a map `e` between two normed fields, onto and continuous at `0`, with
    `e (c * x) = d * e x` for every `x`, carries a contracting multiplier to a contracting one. -/
theorem norm_lt_one_of_semiconj {K L : Type*} [NormedField K] [NormedField L] {c : K} {d : L}
    {e : K → L} (he0 : ContinuousAt e 0) (hs : Function.Surjective e)
    (he : ∀ x, e (c * x) = d * e x) (hc : ‖c‖ < 1) : ‖d‖ < 1 := by
  have hit : ∀ (n : ℕ) x, e (c ^ n * x) = d ^ n * e x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ', mul_assoc, he, ih, pow_succ', mul_assoc]
  have ht : ∀ y, Tendsto (fun n : ℕ => d ^ n * y) atTop (𝓝 (e 0)) := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    have h1 : Tendsto (fun n : ℕ => c ^ n * x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const x
    exact (he0.tendsto.comp h1).congr fun n => hit n x
  have h0 : e 0 = 0 := tendsto_nhds_unique (ht 0) (by simp only [mul_zero]; exact tendsto_const_nhds)
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (by simpa [h0] using ht 1)

/-- `Statement:` for nonzero `c`, `d` in `ℚ_[p]` with `‖c‖ < 1`, `x ↦ c x` and `x ↦ d x` are conjugate
    by a homeomorphism of `ℚ_[p]` iff `‖d‖ < 1`. The "if" half is Jenkins and Spallone,
    arXiv:1011.2451v1, Proposition 7.1, p. 26, for one prime and without the exponent. -/
theorem contraction_conj_iff {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (h : ‖c‖ < 1) :
    (∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e (c * x) = d * e x) ↔ ‖d‖ < 1 := by
  refine ⟨fun ⟨e, he⟩ => norm_lt_one_of_semiconj e.continuous.continuousAt e.surjective he h,
    fun h' => ?_⟩
  obtain ⟨e, he⟩ := exists_homeo_prime_mul hc h
  obtain ⟨f, hf⟩ := exists_homeo_prime_mul hd h'
  refine ⟨e.symm.trans f, fun x => ?_⟩
  show f (e.symm _) = _ * f (e.symm x)
  rw [← hf]; congr 1; rw [e.symm_apply_eq, he, e.apply_symm_apply]

/-- `Statement:` the other direction of the motion: for `1 < ‖c‖`, `x ↦ c x` and `x ↦ d x` are
    conjugate by a homeomorphism of `ℚ_[p]` iff `1 < ‖d‖`. -/
theorem expansion_conj_iff {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (h : 1 < ‖c‖) :
    (∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e (c * x) = d * e x) ↔ 1 < ‖d‖ := by
  have hinv : ∀ {a : ℚ_[p]}, a ≠ 0 → (‖a⁻¹‖ < 1 ↔ 1 < ‖a‖) := fun ha => by
    rw [norm_inv, inv_lt_one₀ (norm_pos_iff.2 ha)]
  rw [← hinv hd, ← contraction_conj_iff (inv_ne_zero hc) (inv_ne_zero hd) ((hinv hc).2 h)]
  refine exists_congr fun e => ⟨fun he x => ?_, fun he x => ?_⟩
  · rw [eq_inv_mul_iff_mul_eq₀ hd, ← he, mul_inv_cancel_left₀ hc]
  · rw [← inv_mul_eq_iff_eq_mul₀ hd, ← he, inv_mul_cancel_left₀ hc]

-- Statement: on `ℚ_[p]` contractions and expansions are two classes: no homeomorphism carries one to
-- the other.
example {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (h : ‖c‖ < 1) (h' : 1 < ‖d‖) :
    ¬ ∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e (c * x) = d * e x := fun he =>
  lt_asymm h' ((contraction_conj_iff hc hd h).1 he)

/-! ## § IV. On `OnePoint ℚ_[p]` -/

/-- `Statement:` any two multipliers with `‖c‖ ≠ 1`, `‖d‖ ≠ 1` satisfy `ScaleConj c d` on
    `OnePoint ℚ_[p]`, every prime `p`: `z ↦ z⁻¹` joins the two classes of § III. -/
theorem scaleConj_padic_of_norm_ne_one {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (hc1 : ‖c‖ ≠ 1)
    (hd1 : ‖d‖ ≠ 1) : ScaleConj c d hc hd := by
  have key : ∀ {c : ℚ_[p]} (hc : c ≠ 0), ‖c‖ ≠ 1 →
      ScaleConj (p : ℚ_[p]) c natCast_prime_ne_zero hc := fun {c} hc h => by
    rcases h.lt_or_gt with h1 | h1
    · obtain ⟨e, he⟩ := exists_homeo_prime_mul hc h1
      exact scaleConj_of_homeo _ _ e he
    · obtain ⟨e, he⟩ := exists_homeo_prime_mul (inv_ne_zero hc)
        (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1)
      exact scaleConj_trans (scaleConj_of_homeo natCast_prime_ne_zero (inv_ne_zero hc) e he)
        (scaleConj_congr rfl (inv_inv c) (scaleConj_inv c⁻¹ (inv_ne_zero hc)))
  exact scaleConj_trans (scaleConj_symm (key hc hc1)) (key hd hd1)

-- Statement: `scaleConj_of_norm_ne_one` (`ZeroParadox/Multihomed/TwoAdicBend.lean`) is the case `p = 2`.
example {c d : ℚ_[2]} (hc : c ≠ 0) (hd : d ≠ 0) (hc1 : ‖c‖ ≠ 1) (hd1 : ‖d‖ ≠ 1) :
    ScaleConj c d hc hd := scaleConj_padic_of_norm_ne_one hc hd hc1 hd1

/-- `Statement:` on `OnePoint K`, `K` a nontrivially normed field with compact closed balls, conjugate
    multipliers have norm 1 together. -/
theorem norm_eq_one_iff_of_scaleConj {K : Type*} [NontriviallyNormedField K] [ProperSpace K]
    {c d : K} {hc : c ≠ 0} {hd : d ≠ 0} (h : ScaleConj c d hc hd) : ‖c‖ = 1 ↔ ‖d‖ = 1 := by
  have key : ∀ {c d : K} {hc : c ≠ 0} {hd : d ≠ 0}, ScaleConj c d hc hd → ‖c‖ < 1 → ‖d‖ ≠ 1 := by
    rintro c d hc hd ⟨e, he⟩ h1 h2
    have hA := attracting_conj e he (tb_zero_attracting hc h1)
    by_cases hd1 : d = 1
    · subst hd1
      have h3 := he (OnePoint.some 1)
      have h4 : ∀ y : OnePoint K, lmScale (1 : K) hd y = y := fun y => by
        induction y using OnePoint.rec with
        | infty => rfl
        | coe y => rw [lm_scale_some, one_mul]
      rw [h4, lm_scale_some, mul_one] at h3
      have h5 : c = 1 := OnePoint.coe_injective (e.injective h3)
      rw [h5, norm_one] at h1; exact lt_irrefl _ h1
    · rcases tb_fixed_cases hd hd1 hA.1 with h3 | h3 <;> rw [h3] at hA
      · exact tb_zero_not_attracting_of_norm_one hd h2 hA
      · exact (scale_infty_neither_of_norm_one hd h2).1 hA
  have key' : ∀ {c d : K} {hc : c ≠ 0} {hd : d ≠ 0}, ScaleConj c d hc hd → ‖d‖ = 1 → ‖c‖ = 1 := by
    intro c d hc hd h h2
    by_contra h1
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact key h h1 h2
    · exact key (scaleConj_trans (scaleConj_symm (scaleConj_inv c hc)) h)
        (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1) h2
  exact ⟨key' (scaleConj_symm h), key' h⟩

/-- `Statement:` for `‖c‖ ≠ 1`, `×c` and `×d` satisfy `ScaleConj` on `OnePoint ℚ_[p]` iff `‖d‖ ≠ 1`. -/
theorem scaleConj_iff_of_norm_ne_one {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (hc1 : ‖c‖ ≠ 1) :
    ScaleConj c d hc hd ↔ ‖d‖ ≠ 1 :=
  ⟨fun h h1 => hc1 ((norm_eq_one_iff_of_scaleConj h).2 h1), scaleConj_padic_of_norm_ne_one hc hd hc1⟩

end Field

/-! ## § V. The shell fixed against the shell moved, at `p = 5` -/

section Five

/-- `Statement:` `5` is prime, as `ℚ_[5]` needs; local to this file. -/
local instance cmFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `Statement:` in `ℚ_[5]`, `5 * m` for an integer `m` has norm below 1. -/
theorem q5_norm_five_mul_lt_one (m : ℤ) : ‖(5 : ℚ_[5]) * m‖ < 1 := by
  have h5 : ‖(5 : ℚ_[5])‖ < 1 := by exact_mod_cast Padic.norm_p_lt_one (p := 5)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one m)).trans_lt h5

-- Statement: the shell moved: `×5` and `×10` are conjugate on `ℚ_[5]`, though `10 = 5 * 2` and `2` has
-- order 4 mod 5.
example : (∃ e : ℚ_[5] ≃ₜ ℚ_[5], ∀ x, e (5 * x) = 10 * e x) ∧ orderOf (2 : ZMod 5) = 4 := by
  refine ⟨(contraction_conj_iff (by norm_num) (by norm_num) ?_).2 ?_, ?_⟩
  · simpa using q5_norm_five_mul_lt_one 1
  · have := q5_norm_five_mul_lt_one 2; norm_num at this; exact this
  · exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

-- Statement: the same two unit parts, 2 and 4, of orders 4 and 2 mod 5. Shell fixed: `×2` and `×4` are
-- not conjugate on `ℚ_[5]`, the order mod `p` deciding (`conj_iff`). Shell moved: `×(5 * 2)` and
-- `×(5 * 4)` are conjugate.
-- Reading: turning is an invariant while the shell stays put, and a choice of coordinates once it moves.
example : (¬ ∃ e : ℚ_[5] ≃ₜ ℚ_[5], ∀ x, e (2 * x) = 4 * e x) ∧
    ∃ e : ℚ_[5] ≃ₜ ℚ_[5], ∀ x, e (5 * 2 * x) = 5 * 4 * e x := by
  refine ⟨fun ⟨e, he⟩ => q5_not_scaleConj_two_four (scaleConj_of_homeo _ _ e he),
    (contraction_conj_iff (by norm_num) (by norm_num) ?_).2 ?_⟩
  · exact_mod_cast q5_norm_five_mul_lt_one 2
  · exact_mod_cast q5_norm_five_mul_lt_one 4

end Five

end ZeroParadox.ContractingMultiplierConj

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.ContractingMultiplierConj
#print axioms norm_prime_mul_lt_one
#print axioms units_sum_padicInt_homeo
#print axioms padicInt_homeo_oneModPow
#print axioms fin_succ_prod_homeo
#print axioms units_homeo_sum_self
#print axioms units_homeo_fin_prod
#print axioms exists_untwist
#print axioms polar_mul_polar
#print axioms exists_homeo_prime_mul
#print axioms norm_lt_one_of_semiconj
#print axioms contraction_conj_iff
#print axioms expansion_conj_iff
#print axioms scaleConj_padic_of_norm_ne_one
#print axioms norm_eq_one_iff_of_scaleConj
#print axioms scaleConj_iff_of_norm_ne_one
#print axioms cmFactPrimeFive
#print axioms q5_norm_five_mul_lt_one
end PurityCheck
