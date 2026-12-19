-- the order ladder of BendDie over any nontrivially normed field `K` with `ProperSpace K`: two periodic scalings `z ↦ c z` on `OnePoint K` give strictly isomorphic limit motions iff `orderOf c` agrees, and the orders of the elements of finite order per field: ℝ and `ℚ_[2]` have `{1, 2}`, ℂ every positive order, `ℚ_[5]` has 4 among its orders (its full set is not computed).
import ZeroParadox.Multihomed.TwoAdicBend
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Turn orders: the die isomorphism of periodic scalings over a normed field

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

Formal Overview (AI-assisted), citations and prior art: the ride-along `TurnOrder.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ## § I. Multiplication by `u` against multiplication by `u ^ i` in a commutative group -/

/-- `Statement:` in a commutative group, if `i` is coprime to `orderOf u`, some bijection `E` has
    `E (u * a) = u ^ i * E a` for every `a`. -/
theorem turn_conj_pow_of_coprime {G : Type*} [CommGroup G] (u : G) {i : ℕ}
    (hc : (orderOf u).Coprime i) : ∃ E : G ≃ G, ∀ a, E (u * a) = u ^ i * E a := by
  classical
  let H := Subgroup.zpowers u
  have hcH : (Nat.card H).Coprime i := by rwa [Nat.card_zpowers]
  let P := powCoprime hcH
  let q : G → G := fun a => (QuotientGroup.mk (s := H) a : G ⧸ H).out
  have hmk : ∀ a, (QuotientGroup.mk (s := H) (q a) : G ⧸ H) = QuotientGroup.mk a :=
    fun a => QuotientGroup.out_eq' _
  have hq : ∀ a, (q a)⁻¹ * a ∈ H := fun a => QuotientGroup.eq.1 (hmk a)
  have hqmul : ∀ a (h : G), h ∈ H → q (a * h) = q a := by
    intro a h hh
    have : (QuotientGroup.mk (s := H) (a * h) : G ⧸ H) = QuotientGroup.mk a := by
      rw [QuotientGroup.eq]
      have : (a * h)⁻¹ * a = h⁻¹ := by group
      rw [this]; exact H.inv_mem hh
    simp only [q, this]
  have hqq : ∀ a (h : G), h ∈ H → q (q a * h) = q a := by
    intro a h hh
    rw [hqmul _ _ hh]
    simp only [q, hmk]
  let r : G → H := fun a => ⟨(q a)⁻¹ * a, hq a⟩
  have hr : ∀ a (h : H), r (q a * h) = h := by
    intro a h
    apply Subtype.ext
    show (q (q a * h))⁻¹ * (q a * h) = h
    rw [hqq _ _ h.2]; group
  let E : G → G := fun a => q a * (P (r a) : G)
  let E' : G → G := fun a => q a * (P.symm (r a) : G)
  have hrq : ∀ a, q a * (r a : G) = a := fun a => by
    show q a * ((q a)⁻¹ * a) = a
    group
  refine ⟨⟨E, E', fun a => ?_, fun a => ?_⟩, fun a => ?_⟩
  · show q (E a) * (P.symm (r (E a)) : G) = a
    have h1 : q (E a) = q a := hqq a _ (P (r a)).2
    have h2 : r (E a) = P (r a) := hr a _
    rw [h1, h2, Equiv.symm_apply_apply, hrq]
  · show q (E' a) * (P (r (E' a)) : G) = a
    have h1 : q (E' a) = q a := hqq a _ (P.symm (r a)).2
    have h2 : r (E' a) = P.symm (r a) := hr a _
    rw [h1, h2, Equiv.apply_symm_apply, hrq]
  · show q (u * a) * (P (r (u * a)) : G) = u ^ i * (q a * (P (r a) : G))
    have hu : u ∈ H := Subgroup.mem_zpowers u
    have h1 : q (u * a) = q a := by rw [mul_comm]; exact hqmul a u hu
    have h2 : r (u * a) = ⟨u, hu⟩ * r a := by
      apply Subtype.ext
      show (q (u * a))⁻¹ * (u * a) = u * ((q a)⁻¹ * a)
      rw [h1]; exact mul_left_comm _ _ _
    rw [h1, h2, powCoprime_apply, powCoprime_apply, mul_pow]
    simp only [Subgroup.coe_mul, Subgroup.coe_pow]
    exact mul_left_comm _ _ _

/-! ## § II. Same order, same class, over any nontrivially normed field with `ProperSpace` -/

section Field
variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- `Statement:` for `0 < n`, two primitive `n`-th roots of unity `ξ`, `ξ'` in `K` give strictly
    isomorphic limit motions of `lmScale ξ` and `lmScale ξ'` on `OnePoint K`. -/
theorem turn_strictIso_of_primitive_same {n : ℕ} (hn : 0 < n) {ξ ξ' : K}
    (h : IsPrimitiveRoot ξ n) (h' : IsPrimitiveRoot ξ' n) (h0 : ξ ≠ 0) (h0' : ξ' ≠ 0) :
    Nonempty (Motion.StrictIso (limitMotion (lmScale ξ h0) (lmScale ξ h0).continuous)
      (limitMotion (lmScale ξ' h0') (lmScale ξ' h0').continuous)) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one h'.pow_eq_one
  have hic : i.Coprime n := (h.pow_iff_coprime hn i).1 (hi ▸ h')
  let u : Kˣ := Units.mk0 ξ h0
  have hu : orderOf u = n := by
    rw [← orderOf_units]; exact h.eq_orderOf.symm
  obtain ⟨E, hE⟩ := turn_conj_pow_of_coprime u (i := i) (by rw [hu]; exact hic.symm)
  let F : K → K := fun z => if hz : z = 0 then 0 else (E (Units.mk0 z hz) : K)
  let F' : K → K := fun z => if hz : z = 0 then 0 else (E.symm (Units.mk0 z hz) : K)
  have lef : ∀ z, F' (F z) = z := by
    intro z
    by_cases hz : z = 0
    · simp [F, F', hz]
    · have hne : (E (Units.mk0 z hz) : K) ≠ 0 := Units.ne_zero _
      simp [F, F', hz, hne]
  have rig : ∀ z, F (F' z) = z := by
    intro z
    by_cases hz : z = 0
    · simp [F, F', hz]
    · have hne : (E.symm (Units.mk0 z hz) : K) ≠ 0 := Units.ne_zero _
      simp [F, F', hz, hne]
  let FE : K ≃ K := ⟨F, F', lef, rig⟩
  have hF : ∀ z, F (ξ * z) = ξ' * F z := by
    intro z
    by_cases hz : z = 0
    · simp [F, hz]
    · have hξz : ξ * z ≠ 0 := mul_ne_zero h0 hz
      have hmk : Units.mk0 (ξ * z) hξz = u * Units.mk0 z hz := by ext; simp [u]
      simp only [F, hξz, hz, ↓reduceDIte, hmk, hE, Units.val_mul, Units.val_pow_eq_pow_val]
      rw [← hi]; simp [u]
  refine (bend_strictIso_iff_conj_of_periodic _ _ hn hn
    (bend_scale_iterate_eq_self h0 h.pow_eq_one)
    (bend_scale_iterate_eq_self h0' h'.pow_eq_one)).2
    ⟨(Equiv.optionCongr FE : OnePoint K ≃ OnePoint K), ?_⟩
  intro x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show OnePoint.some (F (ξ * z)) = OnePoint.some (ξ' * F z); rw [hF]

-- Statement: `bend_strictIso_of_primitive_same` (`ZeroParadox/Multihomed/BendDie.lean`) is the case
-- `K = ℂ`.
example {n : ℕ} (hn : 0 < n) {ξ ξ' : ℂ} (h : IsPrimitiveRoot ξ n) (h' : IsPrimitiveRoot ξ' n)
    (h0 : ξ ≠ 0) (h0' : ξ' ≠ 0) :
    Nonempty (Motion.StrictIso (limitMotion (lmScale ξ h0) (lmScale ξ h0).continuous)
      (limitMotion (lmScale ξ' h0') (lmScale ξ' h0').continuous)) :=
  turn_strictIso_of_primitive_same hn h h' h0 h0'

/-- `Statement:` for `ξ ≠ 0` of finite order and any `ξ' ≠ 0` in `K`, the limit motions of
    `lmScale ξ` and `lmScale ξ'` on `OnePoint K` are strictly isomorphic iff
    `orderOf ξ = orderOf ξ'`. -/
theorem turn_strictIso_iff_orderOf_eq {ξ ξ' : K} (h0 : ξ ≠ 0) (h0' : ξ' ≠ 0)
    (hf : IsOfFinOrder ξ) :
    Nonempty (Motion.StrictIso (limitMotion (lmScale ξ h0) (lmScale ξ h0).continuous)
      (limitMotion (lmScale ξ' h0') (lmScale ξ' h0').continuous)) ↔ orderOf ξ = orderOf ξ' := by
  refine ⟨bend_orderOf_eq_of_strictIso h0 h0', fun he => ?_⟩
  have h' : IsPrimitiveRoot ξ' (orderOf ξ) := by rw [he]; exact IsPrimitiveRoot.orderOf ξ'
  exact turn_strictIso_of_primitive_same hf.orderOf_pos (IsPrimitiveRoot.orderOf ξ) h' h0 h0'

end Field

/-! ## § III. The orders of elements of finite order, per field -/

/-- `Statement:` the set of orders of the elements of finite order of a field `K`. -/
def torsionOrders (K : Type*) [Field K] : Set ℕ := {n | ∃ u : K, IsOfFinOrder u ∧ orderOf u = n}

/-- `Statement:` `-1` has finite order in every ring. -/
theorem turn_negOne_isOfFinOrder {R : Type*} [Ring R] : IsOfFinOrder (-1 : R) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by norm_num⟩

/-- `Statement:` the torsion orders of ℝ are exactly `{1, 2}`. -/
theorem torsionOrders_real : torsionOrders ℝ = {1, 2} := by
  ext n
  simp only [torsionOrders, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 := hu.orderOf_pos
    have h2 : orderOf u ≤ 2 := LinearOrderedRing.orderOf_le_two
    omega
  · rintro (rfl | rfl)
    · exact ⟨1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩, orderOf_one⟩
    · refine ⟨-1, turn_negOne_isOfFinOrder, ?_⟩
      rw [orderOf_neg_one, ringChar.eq_zero]; norm_num

/-- `Statement:` the torsion orders of `ℚ_[2]` are exactly `{1, 2}`. -/
theorem torsionOrders_q2 : torsionOrders ℚ_[2] = {1, 2} := by
  have hneg : orderOf (-1 : ℚ_[2]) = 2 := by rw [orderOf_neg_one, ringChar.eq_zero]; norm_num
  ext n
  simp only [torsionOrders, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases q2_eq_one_or_neg_one_of_pow_eq_one hu.orderOf_pos (pow_orderOf_eq_one u) with rfl | rfl
    · left; exact orderOf_one
    · right; exact hneg
  · rintro (rfl | rfl)
    · exact ⟨1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩, orderOf_one⟩
    · exact ⟨-1, turn_negOne_isOfFinOrder, hneg⟩

/-- `Statement:` the torsion orders of ℂ are exactly the positive naturals. -/
theorem torsionOrders_complex : torsionOrders ℂ = {n | 0 < n} := by
  ext n
  simp only [torsionOrders, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu.orderOf_pos
  · intro hn
    have hp := Complex.isPrimitiveRoot_exp n hn.ne'
    exact ⟨_, hp.isOfFinOrder hn.ne', hp.eq_orderOf.symm⟩

/-- `Statement:` `5` is prime, as the instance `ℚ_[5]` needs; local to this file. -/
local instance turnFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `Statement:` `ℚ_[5]` contains a square root of `-1` (Hensel's lemma, `hensels_lemma`, from the
    approximate root `2` of `X ^ 2 + 1` in `ℤ_[5]`). -/
theorem q5_exists_sq_eq_neg_one : ∃ z : ℚ_[5], z ^ 2 = -1 := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have h5 : ‖(5 : ℤ_[5])‖ = 5⁻¹ := by
    have := PadicInt.norm_p (p := 5); exact_mod_cast this
  have h4 : ‖(4 : ℤ_[5])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have : ‖((4 : ℤ) : ℤ_[5])‖ < 1 := by exact_mod_cast h
    rw [PadicInt.norm_int_lt_one_iff_dvd] at this
    norm_num at this
  have ha : Polynomial.aeval (2 : ℤ_[5]) F = 5 := by simp [F]; norm_num
  have hd : Polynomial.aeval (2 : ℤ_[5]) (Polynomial.derivative F) = 4 := by
    simp [F, map_ofNat]; norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := 2) (by rw [ha, hd, h5, h4]; norm_num)
  refine ⟨(z : ℚ_[5]), ?_⟩
  have h0 : z ^ 2 + 1 = 0 := by simpa [F] using hz
  have h' : ((z ^ 2 + 1 : ℤ_[5]) : ℚ_[5]) = 0 := by rw [h0]; simp
  push_cast at h'
  linear_combination h'

/-- `Statement:` `4` is a torsion order of `ℚ_[5]`. -/
theorem four_mem_torsionOrders_q5 : 4 ∈ torsionOrders ℚ_[5] := by
  obtain ⟨z, hz⟩ := q5_exists_sq_eq_neg_one
  have hne : (-1 : ℚ_[5]) ≠ 1 := by
    intro h; have := congrArg (fun x : ℚ_[5] => x + 1) h; norm_num at this
  have hord : orderOf z = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := z)
      (by rw [pow_one, hz]; exact hne)
      (by rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hz]; norm_num)
    simpa using this
  exact ⟨z, (orderOf_pos_iff).1 (by rw [hord]; norm_num), hord⟩

/-- `Statement:` CONTROL: the torsion orders of `ℚ_[5]` and of `ℚ_[2]` differ. -/
theorem torsionOrders_q5_ne_q2 : torsionOrders ℚ_[5] ≠ torsionOrders ℚ_[2] := by
  intro h
  have := four_mem_torsionOrders_q5
  rw [h, torsionOrders_q2] at this
  simp at this

/-! ## § IV. The die classes of periodic scalings, per field -/

/-- `Statement:` on `OnePoint ℝ`, every scaling by `c` of finite order is strictly isomorphic (as a
    limit motion) to `×1` or to `×(-1)`, and those two are not strictly isomorphic. -/
theorem real_periodic_two_classes :
    (∀ (c : ℝ) (hc : c ≠ 0), IsOfFinOrder c →
      Nonempty (Motion.StrictIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
        (limitMotion (lmScale (1 : ℝ) one_ne_zero) (lmScale _ _).continuous)) ∨
      Nonempty (Motion.StrictIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
        (limitMotion (lmScale (-1 : ℝ) (by norm_num)) (lmScale _ _).continuous))) ∧
    ¬ Nonempty (Motion.StrictIso
        (limitMotion (lmScale (1 : ℝ) one_ne_zero) (lmScale _ _).continuous)
        (limitMotion (lmScale (-1 : ℝ) (by norm_num)) (lmScale _ _).continuous)) := by
  have hneg : orderOf (-1 : ℝ) = 2 := by rw [orderOf_neg_one, ringChar.eq_zero]; norm_num
  refine ⟨fun c hc hf => ?_, ?_⟩
  · have hmem : orderOf c ∈ torsionOrders ℝ := ⟨c, hf, rfl⟩
    rw [torsionOrders_real] at hmem
    rcases hmem with h1 | h2
    · left; rw [turn_strictIso_iff_orderOf_eq hc _ hf, orderOf_one]; exact h1
    · right; rw [turn_strictIso_iff_orderOf_eq hc _ hf, hneg]; exact h2
  · rw [turn_strictIso_iff_orderOf_eq _ _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩), orderOf_one, hneg]
    norm_num

/-- `Statement:` the same two-class statement on `OnePoint ℚ_[2]`. -/
theorem q2_periodic_two_classes :
    (∀ (c : ℚ_[2]) (hc : c ≠ 0), IsOfFinOrder c →
      Nonempty (Motion.StrictIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
        (limitMotion (lmScale (1 : ℚ_[2]) one_ne_zero) (lmScale _ _).continuous)) ∨
      Nonempty (Motion.StrictIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
        (limitMotion (lmScale (-1 : ℚ_[2]) (by norm_num)) (lmScale _ _).continuous))) ∧
    ¬ Nonempty (Motion.StrictIso
        (limitMotion (lmScale (1 : ℚ_[2]) one_ne_zero) (lmScale _ _).continuous)
        (limitMotion (lmScale (-1 : ℚ_[2]) (by norm_num)) (lmScale _ _).continuous)) := by
  have hneg : orderOf (-1 : ℚ_[2]) = 2 := by rw [orderOf_neg_one, ringChar.eq_zero]; norm_num
  refine ⟨fun c hc hf => ?_, ?_⟩
  · have hmem : orderOf c ∈ torsionOrders ℚ_[2] := ⟨c, hf, rfl⟩
    rw [torsionOrders_q2] at hmem
    rcases hmem with h1 | h2
    · left; rw [turn_strictIso_iff_orderOf_eq hc _ hf, orderOf_one]; exact h1
    · right; rw [turn_strictIso_iff_orderOf_eq hc _ hf, hneg]; exact h2
  · rw [turn_strictIso_iff_orderOf_eq _ _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩), orderOf_one, hneg]
    norm_num

/-- `Statement:` on `OnePoint ℂ`, for every `n > 0` some scaling by `c ≠ 0` has order `n`, and two
    scalings of finite order are strictly isomorphic iff their orders agree. -/
theorem complex_periodic_classes :
    (∀ n : ℕ, 0 < n → ∃ c : ℂ, c ≠ 0 ∧ IsOfFinOrder c ∧ orderOf c = n) ∧
    (∀ (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0), IsOfFinOrder c →
      (Nonempty (Motion.StrictIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
        (limitMotion (lmScale d hd) (lmScale d hd).continuous)) ↔ orderOf c = orderOf d)) := by
  refine ⟨fun n hn => ?_, fun c d hc hd hf => turn_strictIso_iff_orderOf_eq hc hd hf⟩
  have hmem : n ∈ torsionOrders ℂ := by rw [torsionOrders_complex]; exact hn
  obtain ⟨u, hu, rfl⟩ := hmem
  refine ⟨u, ?_, hu, rfl⟩
  rintro rfl
  have := hu.orderOf_pos
  rw [orderOf_eq_zero_iff'.2] at this
  · exact lt_irrefl _ this
  · intro m hm h; rw [zero_pow hm.ne'] at h; exact zero_ne_one h

/-- `Statement:` CONTROL on `OnePoint ℚ_[5]`: some scaling by `c` has order 4, and it is strictly
    isomorphic to neither `×1` nor `×(-1)`. -/
theorem q5_third_class :
    ∃ (c : ℚ_[5]) (hc : c ≠ 0), IsOfFinOrder c ∧ orderOf c = 4 ∧
      ¬ Nonempty (Motion.StrictIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
        (limitMotion (lmScale (1 : ℚ_[5]) one_ne_zero) (lmScale _ _).continuous)) ∧
      ¬ Nonempty (Motion.StrictIso (limitMotion (lmScale c hc) (lmScale c hc).continuous)
        (limitMotion (lmScale (-1 : ℚ_[5]) (by norm_num)) (lmScale _ _).continuous)) := by
  have hneg : orderOf (-1 : ℚ_[5]) = 2 := by rw [orderOf_neg_one, ringChar.eq_zero]; norm_num
  obtain ⟨c, hf, hc4⟩ := four_mem_torsionOrders_q5
  have hc : c ≠ 0 := by
    rintro rfl
    have := hf.orderOf_pos
    rw [orderOf_eq_zero_iff'.2] at this
    · exact lt_irrefl _ this
    · intro m hm h; rw [zero_pow hm.ne'] at h; exact zero_ne_one h
  refine ⟨c, hc, hf, hc4, ?_, ?_⟩
  · rw [turn_strictIso_iff_orderOf_eq _ _ hf, hc4, orderOf_one]; norm_num
  · rw [turn_strictIso_iff_orderOf_eq _ _ hf, hc4, hneg]; norm_num

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms turn_conj_pow_of_coprime
#print axioms turn_strictIso_of_primitive_same
#print axioms turn_strictIso_iff_orderOf_eq
#print axioms torsionOrders
#print axioms turn_negOne_isOfFinOrder
#print axioms torsionOrders_real
#print axioms torsionOrders_q2
#print axioms torsionOrders_complex
#print axioms turnFactPrimeFive
#print axioms q5_exists_sq_eq_neg_one
#print axioms four_mem_torsionOrders_q5
#print axioms torsionOrders_q5_ne_q2
#print axioms real_periodic_two_classes
#print axioms q2_periodic_two_classes
#print axioms complex_periodic_classes
#print axioms q5_third_class
end PurityCheck
