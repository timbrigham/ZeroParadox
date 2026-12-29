-- for nonzero `c`, `d` in `ℚ_[p]` with `‖c‖ < 1`, `x ↦ c x` and `x ↦ d x` are conjugate by a homeomorphism of `ℚ_[p]` iff `‖d‖ < 1`, and by a local homeomorphism at `0` under the same condition: a formal proof of known results of Jenkins and Spallone, arXiv:1011.2451v1, the "if" half Proposition 7.1 for one prime and without its growth exponent, the "only if" half contained in their class statement for germs at `0` (p. 1); the expanding case; on `OnePoint ℚ_[p]`, one class off norm 1; the contrast with norm 1 at `p = 5`; on `OnePoint K`, any normed field `K`, north-south dynamics off norm 1 (known on the projective line, which `OnePoint K` is when the closed balls of `K` are compact: Lonjou, Przytycki, Urech, arXiv:2307.01334v2, p. 11).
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

A formal proof of known results of Jenkins and Spallone, arXiv:1011.2451v1 (Proposition 7.1, p. 26, and
the classes of p. 1), for multiplier maps, one prime. Credits, search: `ContractingMultiplierConj.md`.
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

/-- `Statement:` for `s ≠ 0`, `z ↦ 1 + p ^ s * z` is a homeomorphism of `ℤ_[p]` onto the units
    congruent to `1` mod `p ^ s`. -/
theorem padicInt_homeo_oneModPow {s : ℕ} (hs : s ≠ 0) :
    ∃ f : ℤ_[p] ≃ₜ oneModPow p s, ∀ z, ((f z : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ s * z := by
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
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf,
    fun z => (hu z).unit_spec⟩

/-- `Statement:` `m + 1` copies of a space are `m` copies and one more. -/
theorem fin_succ_prod_homeo (m : ℕ) (X : Type*) [TopologicalSpace X] :
    Nonempty (Fin (m + 1) × X ≃ₜ (Fin m × X) ⊕ X) :=
  ⟨(((finSumFinEquiv (m := m) (n := 1)).symm.toHomeomorphOfDiscrete).prodCongr (.refl X)).trans
    (Homeomorph.sumProdDistrib.trans
      ((Homeomorph.refl _).sumCongr (Homeomorph.uniqueProd (Fin 1) X)))⟩

/-- `Statement:` the unit shell is homeomorphic to two disjoint copies of itself. -/
theorem units_homeo_sum_self : Nonempty (ℤ_[p]ˣ ≃ₜ ℤ_[p]ˣ ⊕ ℤ_[p]ˣ) := by
  obtain ⟨s⟩ := units_sum_padicInt_homeo (p := p)
  obtain ⟨b, -⟩ := padicInt_homeo_oneModPow (p := p) one_ne_zero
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

/-- `Statement:` for any homeomorphism `T` of any space `X`, the map `(n, x) ↦ (n, (T ^ n) x)` is a
    homeomorphism of `ℤ × X` and carries `(n, x) ↦ (n + 1, x)` to `(n, x) ↦ (n + 1, T x)`.
    `Reading:` once the index moves, `T` is a choice of coordinates. -/
theorem exists_untwist {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    ∃ f : ℤ × X ≃ₜ ℤ × X, (∀ y, f y = (y.1, (T ^ y.1) y.2)) ∧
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
  obtain ⟨f, hf0, hf⟩ :=
    exists_untwist ((Homeomorph.refl (Fin (k + 1))).prodCongr (Homeomorph.mulLeft u))
  have hf1 : ∀ y, (f y).1 = y.1 := fun y => by rw [hf0]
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

/-- `Statement:` let `e` be a map between two normed spaces, continuous at `0`, with values other than
    `e 0` at points arbitrarily near `0`. If `e (c • x) = d • e x` for `x` near `0` and `‖c‖ < 1`, then
    `‖d‖ < 1`. -/
theorem norm_lt_one_of_semiconj {K L E F : Type*} [NormedField K] [NormedField L]
    [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace L F] {c : K} {d : L}
    {e : E → F} (he0 : ContinuousAt e 0) (hne : ∃ᶠ x in 𝓝 0, e x ≠ e 0)
    (he : ∀ᶠ x in 𝓝 0, e (c • x) = d • e x) (hc : ‖c‖ < 1) : ‖d‖ < 1 := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 he
  have hit : ∀ (n : ℕ) {x : E}, dist x 0 < r → e (c ^ n • x) = d ^ n • e x := fun n x hx => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, hb, ih, pow_succ', mul_smul]
      rw [dist_zero_right] at hx ⊢
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg x) (pow_le_one₀ (norm_nonneg c) hc.le)).trans_lt hx
  obtain ⟨x, hx, hxr⟩ := (hne.and_eventually (Metric.ball_mem_nhds 0 hr)).exists
  have h1 : Tendsto (fun n : ℕ => c ^ n • x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul_const x
  have h2 : Tendsto (fun n : ℕ => d ^ n • (e x - e 0)) atTop (𝓝 0) := by
    rw [← sub_self (e 0)]
    refine ((he0.tendsto.comp h1).sub_const (e 0)).congr fun n => ?_
    have h0 := hit n (x := 0) (by simpa using hr)
    rw [smul_zero] at h0
    rw [smul_sub, ← hit n hxr, ← h0]; rfl
  have h3 := h2.norm.mul_const ‖e x - e 0‖⁻¹
  simp only [norm_smul, norm_pow, norm_zero, zero_mul,
    mul_inv_cancel_right₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))] at h3
  exact (le_abs_self _).trans_lt (tendsto_pow_atTop_nhds_zero_iff.1 h3)

/-- `Statement:` a map injective near a point `a` that is not isolated takes values other than its
    value at `a` at points arbitrarily near `a`. -/
theorem frequently_ne_of_injOn {X Y : Type*} [TopologicalSpace X] {a : X} [(𝓝[≠] a).NeBot] {e : X → Y}
    {U : Set X} (hU : U ∈ 𝓝 a) (hi : Set.InjOn e U) : ∃ᶠ x in 𝓝 a, e x ≠ e a :=
  ((frequently_iff_neBot.2 ‹_› : ∃ᶠ x in 𝓝 a, x ≠ a).and_eventually hU).mono
    fun _ hx he => hx.1 (hi hx.2 (mem_of_mem_nhds hU) he)

/-- `Statement:` for nonzero `c`, `d` in `ℚ_[p]` with `‖c‖ < 1`, `x ↦ c x` and `x ↦ d x` are conjugate
    by a homeomorphism of `ℚ_[p]` iff `‖d‖ < 1`. The "if" half is Jenkins and Spallone,
    arXiv:1011.2451v1, Proposition 7.1, p. 26, for one prime and without the exponent; for the "only if"
    half see `germ_contraction_conj_iff`. -/
theorem contraction_conj_iff {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (h : ‖c‖ < 1) :
    (∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e (c * x) = d * e x) ↔ ‖d‖ < 1 := by
  refine ⟨fun ⟨e, he⟩ => norm_lt_one_of_semiconj (c := c) (d := d) e.continuous.continuousAt
    (frequently_ne_of_injOn univ_mem e.injective.injOn) (.of_forall he) h, fun h' => ?_⟩
  obtain ⟨e, he⟩ := exists_homeo_prime_mul hc h
  obtain ⟨f, hf⟩ := exists_homeo_prime_mul hd h'
  refine ⟨e.symm.trans f, fun x => ?_⟩
  show f (e.symm _) = _ * f (e.symm x)
  rw [← hf]; congr 1; rw [e.symm_apply_eq, he, e.apply_symm_apply]

-- Statement: CONTROL, both nonzero hypotheses are used, here and in `germ_contraction_conj_iff`: with
-- exactly one of `c`, `d` equal to `0`, no local homeomorphism at `0` carries `×c` to `×d` near `0`, so
-- no homeomorphism of `ℚ_[p]` carries `×c` to `×d`.
example {c d : ℚ_[p]} (h : c = 0 ∧ d ≠ 0 ∨ c ≠ 0 ∧ d = 0) :
    (¬ ∃ e : OpenPartialHomeomorph ℚ_[p] ℚ_[p], 0 ∈ e.source ∧ ∀ᶠ z in 𝓝 0, e (c * z) = d * e z) ∧
      ¬ ∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e (c * x) = d * e x := by
  refine (fun hg => ⟨hg, fun ⟨e, he⟩ => hg ⟨e.toOpenPartialHomeomorph, trivial, .of_forall he⟩⟩) ?_
  rintro ⟨e, h0, he⟩
  refine frequently_ne_of_injOn (e.open_source.mem_nhds h0) e.injOn ?_
  have h1 := he.self_of_nhds
  rw [mul_zero] at h1
  rcases h with ⟨rfl, hd⟩ | ⟨hc, rfl⟩
  · filter_upwards [he] with z hz
    rw [zero_mul, h1] at hz
    exact not_not.2 (mul_left_cancel₀ hd hz).symm
  · have hm : Tendsto (fun z : ℚ_[p] => c⁻¹ * z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul c⁻¹).tendsto 0
    filter_upwards [hm.eventually he] with z hz
    rw [mul_inv_cancel_left₀ hc, zero_mul] at hz
    rw [zero_mul] at h1
    exact not_not.2 (hz.trans h1.symm)

/-- `Statement:` the other direction of the motion: for `1 < ‖c‖` and any `d`, `x ↦ c x` and
    `x ↦ d x` are conjugate by a homeomorphism of `ℚ_[p]` iff `1 < ‖d‖`. -/
theorem expansion_conj_iff {c d : ℚ_[p]} (h : 1 < ‖c‖) :
    (∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e (c * x) = d * e x) ↔ 1 < ‖d‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
  by_cases hd : d = 0
  · refine iff_of_false (fun ⟨e, he⟩ => hc ?_) (by rw [hd, norm_zero]; exact zero_le_one.not_gt)
    have h1 := e.injective ((he 1).trans (by rw [hd, zero_mul, zero_mul] : _ = d * e 0) |>.trans (he 0).symm)
    simpa using h1
  have hinv : ∀ {a : ℚ_[p]}, a ≠ 0 → (‖a⁻¹‖ < 1 ↔ 1 < ‖a‖) := fun ha => by
    rw [norm_inv, inv_lt_one₀ (norm_pos_iff.2 ha)]
  rw [← hinv hd, ← contraction_conj_iff (inv_ne_zero hc) (inv_ne_zero hd) ((hinv hc).2 h)]
  refine exists_congr fun e => ⟨fun he x => ?_, fun he x => ?_⟩
  · rw [eq_inv_mul_iff_mul_eq₀ hd, ← he, mul_inv_cancel_left₀ hc]
  · rw [← inv_mul_eq_iff_eq_mul₀ hd, ← he, inv_mul_cancel_left₀ hc]

-- Statement: on `ℚ_[p]` contractions and expansions are two classes: no homeomorphism carries one to
-- the other.
example {c d : ℚ_[p]} (h : ‖c‖ < 1) (h' : 1 < ‖d‖) :
    ¬ ∃ e : ℚ_[p] ≃ₜ ℚ_[p], ∀ x, e (c * x) = d * e x := fun ⟨e, he⟩ =>
  lt_asymm h ((expansion_conj_iff h').1
    ⟨e.symm, fun x => by rw [e.symm_apply_eq, he, e.apply_symm_apply]⟩)

/-- `Statement:` the germ form at `0` of `ℚ_[p]`: for nonzero `c`, `d` with `‖c‖ < 1`, a local
    homeomorphism `e` at `0` with `e (c z) = d (e z)` near `0` exists iff `‖d‖ < 1`. This is the relation
    of Jenkins and Spallone, for multiplier maps: p. 1, the contracting maps form one class. -/
theorem germ_contraction_conj_iff {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (h : ‖c‖ < 1) :
    (∃ e : OpenPartialHomeomorph ℚ_[p] ℚ_[p], 0 ∈ e.source ∧ ∀ᶠ z in 𝓝 0, e (c * z) = d * e z) ↔
      ‖d‖ < 1 := by
  refine ⟨fun ⟨e, h0, he⟩ => norm_lt_one_of_semiconj (c := c) (d := d) (e.continuousAt h0)
    (frequently_ne_of_injOn (e.open_source.mem_nhds h0) e.injOn) he h, fun h' => ?_⟩
  obtain ⟨e, he⟩ := (contraction_conj_iff hc hd h).2 h'
  exact ⟨e.toOpenPartialHomeomorph, trivial, .of_forall he⟩

/-- `Statement:` a map with `h (c • z) = d • h z` near `0` has `h (c⁻¹ • z) = d⁻¹ • h z` near `0`, for
    any `c` and `d`, with Lean's `0⁻¹ = 0`. No norm: each scaling of `E` is continuous. -/
theorem eventually_semiconj_inv {K L E F : Type*} [Field K] [Field L] [TopologicalSpace E]
    [AddCommGroup E] [Module K E] [ContinuousConstSMul K E] [AddCommGroup F] [Module L F] {c : K} {d : L} {h : E → F}
    (H : ∀ᶠ z in 𝓝 0, h (c • z) = d • h z) : ∀ᶠ z in 𝓝 0, h (c⁻¹ • z) = d⁻¹ • h z := by
  have hm : Tendsto (fun z : E => c⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul c⁻¹).tendsto (0 : E)
  by_cases hc : c = 0
  · have h0 := H.self_of_nhds
    subst hc
    filter_upwards [H] with z hz
    rw [smul_zero] at h0
    rw [zero_smul] at hz
    rw [inv_zero, zero_smul]
    by_cases hd : d = 0
    · rw [h0, hd, inv_zero, zero_smul, zero_smul]
    · rw [← smul_right_injective F hd (h0.symm.trans hz), eq_inv_smul_iff₀ hd]; exact h0.symm
  by_cases hd : d = 0
  · filter_upwards [(hm.comp hm).eventually H] with z hz
    simp only [Function.comp_apply, smul_inv_smul₀ hc] at hz
    rw [hz, hd, inv_zero, zero_smul, zero_smul]
  · filter_upwards [hm.eventually H] with z hz
    rw [smul_inv_smul₀ hc] at hz
    rw [hz, inv_smul_smul₀ hd]

-- Statement: the expanding companion of `norm_lt_one_of_semiconj`, for the same maps `e`: `1 < ‖c‖` gives
-- `1 < ‖d‖`; in particular `d ≠ 0`.
example {K L E F : Type*} [NormedField K] [NormedField L] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace L F] {c : K} {d : L} {e : E → F} (he0 : ContinuousAt e 0)
    (hne : ∃ᶠ x in 𝓝 0, e x ≠ e 0) (he : ∀ᶠ x in 𝓝 0, e (c • x) = d • e x) (hc : 1 < ‖c‖) :
    1 < ‖d‖ := by
  have hd : d ≠ 0 := by
    rintro rfl
    refine hne ?_
    have h0 := he.self_of_nhds
    have hm : Tendsto (fun z : E => c⁻¹ • z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul c⁻¹).tendsto (0 : E)
    filter_upwards [hm.eventually he] with z hz
    rw [smul_inv_smul₀ (norm_pos_iff.1 (one_pos.trans hc)), zero_smul] at hz
    rw [smul_zero, zero_smul] at h0
    exact not_not.2 (hz.trans h0.symm)
  have h1 := norm_lt_one_of_semiconj he0 hne (eventually_semiconj_inv he)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
  rwa [norm_inv, inv_lt_one₀ (norm_pos_iff.2 hd)] at h1

/-- `Statement:` the germ form at `0` of `ℚ_[p]` for `1 < ‖c‖` and any `d`: such a local homeomorphism
    exists iff `1 < ‖d‖`. -/
theorem germ_expansion_conj_iff {c d : ℚ_[p]} (h : 1 < ‖c‖) :
    (∃ e : OpenPartialHomeomorph ℚ_[p] ℚ_[p], 0 ∈ e.source ∧ ∀ᶠ z in 𝓝 0, e (c * z) = d * e z) ↔
      1 < ‖d‖ := by
  refine ⟨fun ⟨e, h0, he⟩ => ?_, fun h' => ?_⟩
  · have hc : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have hd : d ≠ 0 := fun hd => by
      have hm : Tendsto (fun z : ℚ_[p] => c * z) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul c).tendsto 0
      obtain ⟨z, hz, h1, h2⟩ := ((frequently_ne_of_injOn (e := id) univ_mem (Set.injOn_id _)).and_eventually
        (he.and (hm.eventually (e.open_source.mem_nhds h0)))).exists
      have h3 := he.self_of_nhds
      rw [hd, zero_mul] at h1 h3
      rw [mul_zero] at h3
      exact hz ((mul_eq_zero.1 (e.injOn h2 h0 (h1.trans h3.symm))).resolve_left
        (norm_pos_iff.1 (one_pos.trans h)))
    have h1 := norm_lt_one_of_semiconj (c := c⁻¹) (d := d⁻¹) (e.continuousAt h0)
      (frequently_ne_of_injOn (e.open_source.mem_nhds h0) e.injOn) (eventually_semiconj_inv (c := c) (d := d) he) hc
    rwa [norm_inv, inv_lt_one₀ (norm_pos_iff.2 hd)] at h1
  · obtain ⟨e, he⟩ := (expansion_conj_iff h).2 h'
    exact ⟨e.toOpenPartialHomeomorph, trivial, .of_forall he⟩

/-! ## § IV. On `OnePoint ℚ_[p]`, and on `OnePoint K` -/

/-- `Statement:` any two multipliers with `‖c‖ ≠ 1`, `‖d‖ ≠ 1` satisfy `ScaleConj c d` on
    `OnePoint ℚ_[p]`, every prime `p`. The type does not name the map; the one built joins the two
    classes of § III through `onePointInvHomeo` (`lm_onePointInv_conj_scale`). -/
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

/-- `Statement:` for `‖c‖ ≠ 1`, `‖d‖ ≠ 1`, the limit motions of `lmScale c` and `lmScale d` on
    `OnePoint ℚ_[p]` are related by a `Motion.HomeoIso`, every prime `p`. -/
theorem homeoIso_padic_of_norm_ne_one {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (hc1 : ‖c‖ ≠ 1)
    (hd1 : ‖d‖ ≠ 1) :
    Nonempty (Motion.HomeoIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
      (limitMotion (lmScale d hd) (lmScale d hd).continuous)) :=
  scaleConj_homeoIso (scaleConj_padic_of_norm_ne_one hc hd hc1 hd1)

/-- `Statement:` if some homeomorphism of `OnePoint K` sends a point of `K`, `0` for one, to `∞`, the
    closed balls of `K` are compact, over any normed field `K`. -/
theorem properSpace_of_homeo_zero_infty {K : Type*} [NormedField K] {a : K}
    {e : OnePoint K ≃ₜ OnePoint K} (h : e (OnePoint.some a) = OnePoint.infty) : ProperSpace K := by
  by_cases hK : ∃ x : K, 1 < ‖x‖
  · let _ : NontriviallyNormedField K := { ‹NormedField K› with non_trivial := hK }
    have ha : a + 1 ≠ a := by simp
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 fun h1 : e (OnePoint.some (a + 1)) = OnePoint.infty =>
      ha (OnePoint.coe_injective (e.injective (h1.trans h.symm)))
    have h1 : Disjoint (𝓝 (OnePoint.some (a + 1))) (𝓝 (OnePoint.some a)) := by
      rw [OnePoint.nhds_coe_eq, OnePoint.nhds_coe_eq, disjoint_map OnePoint.coe_injective]
      exact disjoint_nhds_nhds.2 ha
    rw [← disjoint_map e.injective, e.map_nhds_eq, e.map_nhds_eq, h, ← hw] at h1
    have h2 := disjoint_comap (m := ((↑) : K → OnePoint K)) h1
    rw [OnePoint.comap_coe_nhds, OnePoint.comap_coe_nhds_infty] at h2
    obtain ⟨s, ⟨-, hs⟩, hsw⟩ := (hasBasis_coclosedCompact.disjoint_iff_right).1 h2
    rw [compl_compl] at hsw
    have := hs.locallyCompactSpace_of_mem_nhds_of_addGroup hsw
    exact ProperSpace.of_locallyCompactSpace K
  · have o0 : IsOpen ({a} : Set K) := Metric.isOpen_singleton_iff.2 ⟨1, one_pos, fun y hy => by
      by_contra h0
      rw [dist_eq_norm] at hy
      exact hK ⟨(y - a)⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 (sub_ne_zero.2 h0))).2 hy⟩⟩
    have o1 : IsOpen ({OnePoint.infty} : Set (OnePoint K)) := by
      simpa [Set.image_singleton, h] using e.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ o0)
    have : CompactSpace K := ⟨by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff, Set.image_univ, ← OnePoint.compl_infty]
      exact o1.isClosed_compl.isCompact⟩
    infer_instance

-- Statement: over a normed field whose closed balls are not all compact, every homeomorphism of
-- `OnePoint K` fixes `∞`.
example {K : Type*} [NormedField K] (hK : ¬ ProperSpace K) (e : OnePoint K ≃ₜ OnePoint K) :
    e OnePoint.infty = OnePoint.infty := by
  obtain ⟨x, hx⟩ := e.surjective OnePoint.infty
  induction x using OnePoint.rec with
  | infty => exact hx
  | coe a => exact absurd (properSpace_of_homeo_zero_infty hx) hK

/-- `Statement:` over a normed field whose closed balls are not all compact, no expanding multiplier
    is conjugate to a contracting one on `OnePoint K`; over `ℚ_[p]` every one is
    (`scaleConj_padic_of_norm_ne_one`). -/
theorem not_scaleConj_of_not_properSpace {K : Type*} [NormedField K] (hK : ¬ ProperSpace K) {c d : K}
    (hc : c ≠ 0) (hd : d ≠ 0) (h1 : 1 < ‖c‖) (h2 : ‖d‖ < 1) : ¬ ScaleConj c d hc hd :=
  fun ⟨e, he⟩ => hK (properSpace_of_homeo_zero_infty (conj_swaps_poles hc hd h1 h2 e he).2)

/-- `Statement:` `×c` undoes `×c⁻¹` on `OnePoint K`, over any normed field. -/
theorem scale_apply_inv_apply {K : Type*} [NormedField K] {c : K} (hc : c ≠ 0) (x : OnePoint K) :
    lmScale c hc (lmScale c⁻¹ (inv_ne_zero hc) x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => rw [lm_scale_some, lm_scale_some, mul_inv_cancel_left₀ hc]

/-- `Statement:` `ScaleConj c d` gives `ScaleConj c⁻¹ d⁻¹`, over any normed field. -/
theorem scaleConj_inv_inv {K : Type*} [NormedField K] {c d : K} {hc : c ≠ 0} {hd : d ≠ 0}
    (h : ScaleConj c d hc hd) : ScaleConj c⁻¹ d⁻¹ (inv_ne_zero hc) (inv_ne_zero hd) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x => (lmScale d hd).injective (by rw [← he, scale_apply_inv_apply, scale_apply_inv_apply])⟩

/-- `Statement:` on `OnePoint K`, `K` any normed field, conjugate multipliers have norm 1 together. -/
theorem norm_eq_one_iff_of_scaleConj {K : Type*} [NormedField K]
    {c d : K} {hc : c ≠ 0} {hd : d ≠ 0} (h : ScaleConj c d hc hd) : ‖c‖ = 1 ↔ ‖d‖ = 1 := by
  by_cases hK : ∃ x : K, 1 < ‖x‖
  swap
  · have hn : ∀ {x : K}, x ≠ 0 → ‖x‖ = 1 := fun {x} hx => by
      refine le_antisymm (not_lt.1 fun h => hK ⟨x, h⟩) (not_lt.1 fun h => hK ⟨x⁻¹, ?_⟩)
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hx)).2 h
    exact iff_of_true (hn hc) (hn hd)
  let _ : NontriviallyNormedField K := { ‹NormedField K› with non_trivial := hK }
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
      · have := properSpace_of_homeo_zero_infty h3
        exact (scale_infty_neither_of_norm_one hd h2).1 hA
  have key' : ∀ {c d : K} {hc : c ≠ 0} {hd : d ≠ 0}, ScaleConj c d hc hd → ‖d‖ = 1 → ‖c‖ = 1 := by
    intro c d hc hd h h2
    by_contra h1
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact key h h1 h2
    · exact key (scaleConj_inv_inv h) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1)
        (by rw [norm_inv, h2, inv_one])
  exact ⟨key' (scaleConj_symm h), key' h⟩

-- Statement: where the closed balls of `K` are not all compact, conjugate multipliers on `OnePoint K` have
-- norm below 1 together, and above 1 together.
example {K : Type*} [NormedField K] (hK : ¬ ProperSpace K) {c d : K} {hc : c ≠ 0} {hd : d ≠ 0}
    (h : ScaleConj c d hc hd) : (‖c‖ < 1 ↔ ‖d‖ < 1) ∧ (1 < ‖c‖ ↔ 1 < ‖d‖) := by
  have h1 := norm_eq_one_iff_of_scaleConj h
  have h2 := fun a b => not_scaleConj_of_not_properSpace hK hc hd a b h
  have h3 := fun a b => not_scaleConj_of_not_properSpace hK hd hc a b (scaleConj_symm h)
  grind

/-- `Statement:` for `‖c‖ ≠ 1`, `×c` and `×d` satisfy `ScaleConj` on `OnePoint ℚ_[p]` iff `‖d‖ ≠ 1`. -/
theorem scaleConj_iff_of_norm_ne_one {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0) (hc1 : ‖c‖ ≠ 1) :
    ScaleConj c d hc hd ↔ ‖d‖ ≠ 1 :=
  ⟨fun h h1 => hc1 ((norm_eq_one_iff_of_scaleConj h).2 h1), scaleConj_padic_of_norm_ne_one hc hd hc1⟩

end Field

/-! ### North-south dynamics: neighbourhoods of `0` of `K` and of `∞`, uniformly

The dynamics is known for `K` with compact closed balls: Lonjou, Przytycki and Urech, arXiv:2307.01334v2,
p. 11 (`ContractingMultiplierConj.md`, Sources). -/

section NorthSouth
variable {K : Type*} [NormedField K] {c : K}

/-- `Statement:` the `n`-th power of `×c` carries the complement of `V` into `U` iff the `n`-th power of
    `×c⁻¹` carries the complement of `U` into `V`: one inclusion, read from either end. -/
theorem scale_mapsTo_iff_inv (hc : c ≠ 0) (n : ℕ) (U V : Set (OnePoint K)) :
    Set.MapsTo (lmScale c hc)^[n] Vᶜ U ↔ Set.MapsTo (lmScale c⁻¹ (inv_ne_zero hc))^[n] Uᶜ V := by
  have h1 := Function.LeftInverse.iterate (scale_apply_inv_apply hc) n
  have h2 := h1.rightInverse_of_surjective ((lmScale c⁻¹ (inv_ne_zero hc)).surjective.iterate n)
  exact ⟨fun h y hy => by_contra fun hv => hy (by simpa only [h1 y] using h hv),
    fun h y hy => by_contra fun hu => hy (by simpa only [h2 y] using h hu)⟩

/-- `Statement:` `‖c‖ < 1` iff, for all neighbourhoods `U` of `0` of `K` and `V` of `∞`, every late power
    of `×c` carries the complement of `V` into `U`, and at the same exponent that of `×c⁻¹` carries the
    complement of `U` into `V`. -/
theorem scale_north_south_iff (hc : c ≠ 0) :
    (∀ U ∈ 𝓝 (OnePoint.some (0 : K)), ∀ V ∈ 𝓝 (OnePoint.infty : OnePoint K), ∀ᶠ n : ℕ in atTop,
      Set.MapsTo (lmScale c hc)^[n] Vᶜ U ∧ Set.MapsTo (lmScale c⁻¹ (inv_ne_zero hc))^[n] Uᶜ V) ↔
      ‖c‖ < 1 := by
  refine ⟨fun H => ?_, fun h U hU V hV => ?_⟩
  · have h1 : ({OnePoint.some 1}ᶜ : Set (OnePoint K)) ∈ 𝓝 OnePoint.infty :=
      isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty 1).symm
    have h2 : Tendsto (fun n => (lmScale c hc)^[n] (OnePoint.some 1)) atTop (𝓝 (OnePoint.some 0)) :=
      fun U hU => (H U hU _ h1).mono fun n hn => hn.1 (by simp)
    simp only [lm_scale_iterate_some, mul_one] at h2
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1
      (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2)
  · obtain ⟨W, hWV, hWo, hW⟩ := mem_nhds_iff.1 hV
    have hU' := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).eventually
      ((((OnePoint.isOpen_iff_of_mem hW).1 hWo).2.isVonNBounded K hU').eventually_nhds_zero
        (mem_of_mem_nhds hU'))] with n hn
    refine (and_iff_left_of_imp (scale_mapsTo_iff_inv hc n U V).1).2 fun y hy => ?_
    induction y using OnePoint.rec with
    | infty => exact absurd (hWV hW) hy
    | coe x => rw [lm_scale_iterate_some]; exact hn fun hx => hy (hWV hx)

/-- `Statement:` the other chart: `1 < ‖c‖` iff, for all neighbourhoods `U` of `0` of `K` and `V` of `∞`,
    every late power of `×c` carries the complement of `U` into `V`, and at the same exponent that of
    `×c⁻¹` carries the complement of `V` into `U`; how late depends on `U` and `V`. -/
theorem scale_south_north_iff (hc : c ≠ 0) :
    (∀ U ∈ 𝓝 (OnePoint.some (0 : K)), ∀ V ∈ 𝓝 (OnePoint.infty : OnePoint K), ∀ᶠ n : ℕ in atTop,
      Set.MapsTo (lmScale c hc)^[n] Uᶜ V ∧ Set.MapsTo (lmScale c⁻¹ (inv_ne_zero hc))^[n] Vᶜ U) ↔
      1 < ‖c‖ := by
  have h := scale_north_south_iff (inv_ne_zero hc)
  simp only [inv_inv, norm_inv, inv_lt_one₀ (norm_pos_iff.2 hc)] at h
  exact (forall₂_congr fun U _ => forall₂_congr fun V _ =>
    eventually_congr (.of_forall fun n => and_comm)).trans h

-- Statement: Definition 4.8 of Lonjou, Przytycki and Urech holds of `×c` for `K` with compact closed balls
-- and `‖c‖ < 1`: the space is Hausdorff, exactly `0` of `K` and `∞` are fixed, and one power serves both
-- inclusions. For `1 < ‖c‖`, exchange the two points (`scale_south_north_iff`).
example [ProperSpace K] (hc : c ≠ 0) (h : ‖c‖ < 1) : T2Space (OnePoint K) ∧
    (∀ x, Function.IsFixedPt (lmScale c hc) x ↔ x = OnePoint.some 0 ∨ x = OnePoint.infty) ∧
    ∀ U V : Set (OnePoint K), IsOpen U → IsOpen V → OnePoint.some 0 ∈ U → OnePoint.infty ∈ V →
      ∃ n : ℕ, Set.MapsTo (lmScale c hc)^[n] Vᶜ U ∧
        Set.MapsTo (lmScale c⁻¹ (inv_ne_zero hc))^[n] Uᶜ V :=
  ⟨inferInstance, scale_isFixedPt_iff hc fun h1 => by rw [h1, norm_one] at h; exact lt_irrefl _ h,
    fun _ _ hU hV h0 hi =>
      ((scale_north_south_iff hc).2 h _ (hU.mem_nhds h0) _ (hV.mem_nhds hi)).exists⟩

-- Statement: the pointwise form follows: off `∞` every orbit of `×c` tends to `0` of `K`, and off `0` every
-- orbit of `×c⁻¹` tends to `∞`.
example (hc : c ≠ 0) (h : ‖c‖ < 1) :
    (∀ x ≠ OnePoint.infty, Tendsto (fun n => (lmScale c hc)^[n] x) atTop (𝓝 (OnePoint.some 0))) ∧
    ∀ x ≠ OnePoint.some 0,
      Tendsto (fun n => (lmScale c⁻¹ (inv_ne_zero hc))^[n] x) atTop (𝓝 OnePoint.infty) :=
  ⟨fun x hx U hU => ((scale_north_south_iff hc).2 h U hU {x}ᶜ
      (isOpen_compl_singleton.mem_nhds hx.symm)).mono fun _ hn => hn.1 (by simp),
    fun x hx V hV => ((scale_north_south_iff hc).2 h {x}ᶜ
      (isOpen_compl_singleton.mem_nhds hx.symm) V hV).mono fun _ hn => hn.2 (by simp)⟩

end NorthSouth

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
-- Reading: with the shell fixed, off the roots of unity, the order mod `p` decides, not the unit itself
-- (2 and 3 at `p = 5` are conjugate, on `ℚ_[5]` by `conj_iff` and on `OnePoint ℚ_[5]` by an `example` of
-- `UnitMultiplierConj.lean`). With the shell moving, turning is a choice of coordinates.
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
#print axioms frequently_ne_of_injOn
#print axioms contraction_conj_iff
#print axioms expansion_conj_iff
#print axioms germ_contraction_conj_iff
#print axioms eventually_semiconj_inv
#print axioms germ_expansion_conj_iff
#print axioms scaleConj_padic_of_norm_ne_one
#print axioms homeoIso_padic_of_norm_ne_one
#print axioms properSpace_of_homeo_zero_infty
#print axioms not_scaleConj_of_not_properSpace
#print axioms scale_apply_inv_apply
#print axioms scaleConj_inv_inv
#print axioms norm_eq_one_iff_of_scaleConj
#print axioms scaleConj_iff_of_norm_ne_one
#print axioms scale_mapsTo_iff_inv
#print axioms scale_north_south_iff
#print axioms scale_south_north_iff
#print axioms cmFactPrimeFive
#print axioms q5_norm_five_mul_lt_one
end PurityCheck
