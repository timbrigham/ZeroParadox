-- finite orders of Möbius maps over `ZMod p` and over `ℚ_[p]`, `p` prime: over `ZMod p`, exactly `p` and the divisors of `p - 1` and of `p + 1`; over `ℚ_[p]`, an `n` not divisible by `p` occurs iff it divides `p - 1` or `p + 1`, and `p` itself occurs iff `p < 5`; so for `p ≥ 5` the list over `ℚ_[p]` is those divisors. Over `ℚ_[3]` the list is `1, 2, 3, 4, 6`, where `9` and `12` are ruled out separately. Controls.
import ZeroParadox.Multihomed.MobiusOrder
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The finite orders of Möbius maps over `ZMod p` and over `ℚ_[p]`

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

The set `mobiusOrders K` of `ZeroParadox/Multihomed/MobiusOrder.lean`, for `K = ZMod p` and `K = ℚ_[p]`: which
positive `n` are the order of a Möbius map, and how the two lists compare.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.MobiusOrderPadic

open ZeroParadox.MobiusOrder

/-! ## § I. Sums `w + w⁻¹` in characteristic `p` -/

section Finite
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

/-- `Statement:` in a field of prime characteristic `p`, for `w ≠ 0`: the `p`-th power fixes `w + w⁻¹` iff `w ^ (p - 1) = 1` or `w ^ (p + 1) = 1`. -/
theorem sum_pow_char_iff {w : k} (h0 : w ≠ 0) :
    (w + w⁻¹) ^ p = w + w⁻¹ ↔ w ^ (p - 1) = 1 ∨ w ^ (p + 1) = 1 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  rw [add_pow_char, inv_pow, ← sub_eq_zero (a := w ^ (p - 1)), ← sub_eq_zero (a := w ^ (p + 1)), ← mul_eq_zero,
    ← sub_eq_zero, ← mul_right_inj' (pow_ne_zero p h0), mul_zero, hq, Nat.add_sub_cancel]
  have e : w ^ (q + 1) * (w ^ (q + 1) + (w ^ (q + 1))⁻¹ - (w + w⁻¹)) = (w ^ q - 1) * (w ^ (q + 1 + 1) - 1) := by
    field_simp; ring
  rw [e]

/-- `Statement:` in a field of prime characteristic `p`, for a primitive `n`-th root of unity `w` with `0 < n`: `w + w⁻¹` comes from `ZMod p` iff `n ∣ p - 1` or `n ∣ p + 1`. -/
theorem sum_mem_zmod_iff {n : ℕ} (hn : 0 < n) {w : k} (hw : IsPrimitiveRoot w n) :
    (∃ c : ZMod p, ZMod.castHom dvd_rfl k c = w + w⁻¹) ↔ n ∣ p - 1 ∨ n ∣ p + 1 := by
  rw [← hw.pow_eq_one_iff_dvd, ← hw.pow_eq_one_iff_dvd, ← sum_pow_char_iff (hw.ne_zero hn.ne')]
  constructor
  · rintro ⟨c, hc⟩; rw [← hc, ← map_pow, ZMod.pow_card]
  · intro h
    have hb : w + w⁻¹ ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).2 h
    exact (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) k).fieldRange) hb

end Finite

/-! ## § II. The orders over `ZMod p` -/

section Divisors
variable {p : ℕ} [Fact p.Prime]

/-- `Statement:` for `p` prime, `p` divides no divisor of `p - 1` or of `p + 1`. -/
theorem not_dvd_of_dvd {n : ℕ} (h : n ∣ p - 1 ∨ n ∣ p + 1) : ¬ p ∣ n := fun hp => by
  have h2 := (Fact.out : p.Prime).two_le
  rcases h with h | h
  · have := Nat.le_of_dvd (by omega) (hp.trans h); omega
  · have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right dvd_rfl).1 (hp.trans h)); omega

end Divisors

section ZMod
variable (p : ℕ) [Fact p.Prime]

/-- `Statement:` for `p` prime and `p ∤ n`: `n` occurs over `ZMod p` iff `n ∣ p - 1` or `n ∣ p + 1`. -/
theorem mem_mobiusOrders_zmod_iff {n : ℕ} (hp : ¬ p ∣ n) :
    n ∈ mobiusOrders (ZMod p) ↔ n ∣ p - 1 ∨ n ∣ p + 1 := by
  have h0 : ((n : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hp (dvd_zero p))
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have e : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) = ZMod.castHom dvd_rfl _ := Subsingleton.elim _ _
  rw [mem_mobiusOrders_iff h0, e]
  constructor
  · rintro ⟨z, hz, hx⟩; exact (sum_mem_zmod_iff hn hz).1 hx
  · intro h; obtain ⟨z, hz⟩ := exists_root h0; exact ⟨z, hz, (sum_mem_zmod_iff hn hz).2 h⟩

/-- `Statement:` for `p` prime, the finite orders of Möbius maps over `ZMod p` are exactly `p`, the divisors of `p - 1` and the divisors of `p + 1`. -/
theorem mobiusOrders_zmod : mobiusOrders (ZMod p) = {n | n = p ∨ n ∣ p - 1 ∨ n ∣ p + 1} := by
  ext n
  by_cases hp : p ∣ n
  · refine ⟨fun h => Or.inl (by_contra fun hn => not_mem_of_char p hp hn h), ?_⟩
    rintro (rfl | h)
    exacts [char_mem_mobiusOrders n, absurd hp (not_dvd_of_dvd h)]
  · rw [mem_mobiusOrders_zmod_iff p hp, Set.mem_ofPred_eq, or_iff_right (a := n = p) (by rintro rfl; exact hp dvd_rfl)]

end ZMod

/-! ## § III. Reduction modulo `p` -/

section Reduction

/-- `Statement:` a ring homomorphism from a domain to a field in which `n ≠ 0` sends a primitive `n`-th root of unity to a primitive `n`-th root of unity. -/
theorem primitiveRoot_map {A k : Type*} [CommRing A] [IsDomain A] [Field k] (f : A →+* k) {n : ℕ} (h0 : (n : k) ≠ 0)
    {z : A} (hz : IsPrimitiveRoot z n) : IsPrimitiveRoot (f z) n := by
  have : NeZero (n : k) := ⟨h0⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => h0 (by rw [e, Nat.cast_zero])
  rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic n f]
  exact (hz.isRoot_cyclotomic hn).map

/-- `Statement:` for a ring homomorphism `f` from a domain to a field: two roots of one polynomial with the same image, where the derivative at the first has nonzero image, are equal. -/
theorem root_unique {A k : Type*} [CommRing A] [IsDomain A] [Field k] (f : A →+* k) (F : Polynomial A) {a b : A}
    (ha : F.eval a = 0) (hb : F.eval b = 0) (hab : f a = f b) (hd : f (F.derivative.eval a) ≠ 0) : a = b := by
  obtain ⟨c, hc⟩ := F.binomExpansion a (b - a)
  rw [add_sub_cancel, ha, hb] at hc
  have h : (b - a) * (F.derivative.eval a + c * (b - a)) = 0 := by linear_combination -hc
  rcases mul_eq_zero.1 h with h | h
  · exact (sub_eq_zero.1 h).symm
  · refine absurd ?_ hd
    have := congrArg f h
    rwa [map_add, map_mul, map_sub, hab, sub_self, mul_zero, add_zero, map_zero] at this

variable (p : ℕ) [Fact p.Prime]

/-- `Statement:` the integral closure of `ℤ_[p]` in `AlgebraicClosure ℚ_[p]`. -/
abbrev PadicIntegral : Type := integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p])

/-- `Statement:` for `p` prime, `PadicIntegral p` has a ring homomorphism to some field of characteristic `p`. -/
theorem exists_reduction : ∃ (k : Type) (_ : Field k) (_ : CharP k p), Nonempty (PadicIntegral p →+* k) := by
  have : FaithfulSMul ℤ_[p] (PadicIntegral p) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => by
    have h' := congrArg (algebraMap (PadicIntegral p) (AlgebraicClosure ℚ_[p])) h
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]] at h'
    exact Subtype.val_injective ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective h')
  obtain ⟨M, hM, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := PadicIntegral p)
    (IsLocalRing.maximalIdeal ℤ_[p])
  let _ : Field (PadicIntegral p ⧸ M) := Ideal.Quotient.field M
  refine ⟨PadicIntegral p ⧸ M, inferInstance, ?_, ⟨Ideal.Quotient.mk M⟩⟩
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem,
    ← map_natCast (algebraMap ℤ_[p] (PadicIntegral p)), ← Ideal.mem_comap, ← Ideal.under_def, ← hl.over,
    PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

variable {p} {k : Type*} [Field k] [CharP k p]

/-- `Statement:` every ring homomorphism from `ℤ_[p]` to a field of characteristic `p` is reduction to `ZMod p` followed by the inclusion of `ZMod p`. -/
theorem hom_eq_toZMod (f : ℤ_[p] →+* k) (y : ℤ_[p]) : f y = ZMod.castHom dvd_rfl k (PadicInt.toZMod y) := by
  have key : ∀ x ∈ IsLocalRing.maximalIdeal ℤ_[p], f x = 0 := fun x hx => by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx
    obtain ⟨u, rfl⟩ := hx
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have h1 := key _ (PadicInt.sub_zmodRepr_mem y)
  have h2 : PadicInt.toZMod (y - (y.zmodRepr : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact PadicInt.sub_zmodRepr_mem y
  rw [map_sub, map_natCast, sub_eq_zero] at h1 h2
  rw [h1, h2, map_natCast]

/-- `Statement:` under a ring homomorphism from `ℤ_[p]` to a field of characteristic `p`, `y` goes to `0` iff `p ∣ y`. -/
theorem hom_eq_zero_iff (f : ℤ_[p] →+* k) (y : ℤ_[p]) : f y = 0 ↔ (p : ℤ_[p]) ∣ y := by
  rw [hom_eq_toZMod, map_eq_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

end Reduction

/-! ## § IV. Lifting a residue: the polynomial `D_p - X` -/

section Lift
variable (p : ℕ)

/-- `Statement:` the Dickson polynomial `D_p` less `X`, over the integers; `D_p` sends `x + x⁻¹` to `x ^ p + x⁻¹ ^ p`. -/
noncomputable def liftPoly : Polynomial ℤ := Polynomial.dickson 1 1 p - Polynomial.X

/-- `Statement:` in a commutative ring, `liftPoly p` at `x + y` with `x * y = 1` is `x ^ p + y ^ p - (x + y)`. -/
theorem liftPoly_sum {R : Type*} [CommRing R] {x y : R} (h : x * y = 1) :
    ((liftPoly p).map (Int.castRingHom R)).eval (x + y) = x ^ p + y ^ p - (x + y) := by
  rw [liftPoly, Polynomial.map_sub, Polynomial.map_dickson, map_one, Polynomial.map_X, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.dickson_one_one_eval_add_inv x y h]

variable [Fact p.Prime]

/-- `Statement:` over a commutative ring of prime characteristic `p`, `liftPoly p` is `X ^ p - X` and its derivative is `-1`. -/
theorem liftPoly_char (R : Type*) [CommRing R] [CharP R p] :
    (liftPoly p).map (Int.castRingHom R) = Polynomial.X ^ p - Polynomial.X ∧
      ((liftPoly p).map (Int.castRingHom R)).derivative = -1 := by
  have e : (liftPoly p).map (Int.castRingHom R) = Polynomial.X ^ p - Polynomial.X := by
    rw [liftPoly, Polynomial.map_sub, Polynomial.map_dickson, map_one, Polynomial.dickson_one_one_charP,
      Polynomial.map_X]
  refine ⟨e, ?_⟩
  rw [e, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X, CharP.cast_eq_zero]
  simp

/-- `Statement:` under a ring homomorphism `f` to a commutative ring of prime characteristic `p`, the derivative of `liftPoly p` at any element goes to `-1`. -/
theorem liftPoly_derivative {A R : Type*} [CommRing A] [CommRing R] [CharP R p] (f : A →+* R) (a : A) :
    f (((liftPoly p).map (Int.castRingHom A)).derivative.eval a) = -1 := by
  rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, Polynomial.map_map,
    RingHom.ext_int (f.comp _) (Int.castRingHom R), (liftPoly_char p R).2]
  simp

/-- `Statement:` for `p` prime, every `c` in `ZMod p` is the residue of a root of `liftPoly p` in `ℤ_[p]`. -/
theorem exists_lift (c : ZMod p) : ∃ y : ℤ_[p], ((liftPoly p).map (Int.castRingHom ℤ_[p])).eval y = 0 ∧
    PadicInt.toZMod y = c := by
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) c
  have small : ∀ x : ℤ_[p], ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := fun x => by
    rw [← PadicInt.mem_nonunits, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  have h1 : ‖((liftPoly p).map (Int.castRingHom ℤ_[p])).eval a‖ < 1 := by
    rw [small, ← Polynomial.eval_map_apply, Polynomial.map_map,
      RingHom.ext_int (PadicInt.toZMod.comp _) (Int.castRingHom (ZMod p)), (liftPoly_char p _).1]
    simp
  have h2 : ‖((liftPoly p).map (Int.castRingHom ℤ_[p])).derivative.eval a‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    rw [small, liftPoly_derivative p] at h
    exact one_ne_zero (neg_eq_zero.1 h)
  obtain ⟨y, hy, hya, -⟩ := hensels_lemma (F := (liftPoly p).map (Int.castRingHom ℤ_[p])) (a := a)
    (by rw [Polynomial.coe_aeval_eq_eval, h2]; simpa using h1)
  rw [Polynomial.coe_aeval_eq_eval] at hy hya
  rw [h2, small, map_sub, sub_eq_zero] at hya
  exact ⟨y, hy, hya⟩

end Lift

/-! ## § V. The orders over `ℚ_[p]` -/

section Padic
variable {p : ℕ} [Fact p.Prime]

/-- `Statement:` for a primitive `n`-th root of unity `z` in `AlgebraicClosure ℚ_[p]`, `0 < n`: if `z + z⁻¹` is in `ℚ_[p]`, it is in `ℤ_[p]`. -/
theorem sum_mem_padicInt {n : ℕ} (hn : 0 < n) {z : AlgebraicClosure ℚ_[p]} (hz : IsPrimitiveRoot z n)
    (h : ∃ x : ℚ_[p], algebraMap _ _ x = z + z⁻¹) : ∃ y : ℤ_[p], algebraMap _ _ y = z + z⁻¹ := by
  obtain ⟨x, hx⟩ := h
  have hi : IsIntegral ℤ (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) x) := by
    rw [hx]; exact (hz.isIntegral hn).add (hz.inv.isIntegral hn)
  have hi' : IsIntegral ℤ x := (isIntegral_algHom_iff
    ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).toIntAlgHom) (algebraMap ℚ_[p] _).injective).1 hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hi'.tower_top (A := ℤ_[p]))
  exact ⟨y, by rw [← hx, ← hy, ← IsScalarTower.algebraMap_apply]⟩

/-- `Statement:` for `p` prime, `p ∤ n` and a primitive `n`-th root of unity `z` in `AlgebraicClosure ℚ_[p]`: `z + z⁻¹` is in `ℚ_[p]` iff `n ∣ p - 1` or `n ∣ p + 1`. -/
theorem sum_mem_padic_iff {n : ℕ} (hp : ¬ p ∣ n) {z : AlgebraicClosure ℚ_[p]} (hz : IsPrimitiveRoot z n) :
    (∃ x : ℚ_[p], algebraMap _ _ x = z + z⁻¹) ↔ n ∣ p - 1 ∨ n ∣ p + 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hp (dvd_zero p))
  have hz0 : z ≠ 0 := hz.ne_zero hn.ne'
  obtain ⟨k, _, _, ⟨f⟩⟩ := exists_reduction p
  let Z : PadicIntegral p := ⟨z, (hz.isIntegral hn).tower_top⟩
  let Y : PadicIntegral p := ⟨z⁻¹, (hz.inv.isIntegral hn).tower_top⟩
  have hZY : Z * Y = 1 := Subtype.ext (mul_inv_cancel₀ hz0)
  have hZ : IsPrimitiveRoot Z n := IsPrimitiveRoot.of_map_of_injective (f := algebraMap (PadicIntegral p) _)
    (show IsPrimitiveRoot z n from hz) Subtype.val_injective
  have hw : IsPrimitiveRoot (f Z) n := primitiveRoot_map f (by rwa [Ne, CharP.cast_eq_zero_iff k p]) hZ
  have hY : f Y = (f Z)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, hZY, map_one])
  have hs : f (Z + Y) = f Z + (f Z)⁻¹ := by rw [map_add, hY]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := sum_mem_padicInt hn hz h
    have e : algebraMap ℤ_[p] (PadicIntegral p) y = Z + Y := Subtype.ext hy
    refine (sum_mem_zmod_iff hn hw).1 ⟨PadicInt.toZMod y, ?_⟩
    rw [← hs, ← e]; exact (hom_eq_toZMod (f.comp (algebraMap _ _)) y).symm
  · intro h
    obtain ⟨c, hc⟩ := (sum_mem_zmod_iff hn hw).2 h
    obtain ⟨y, hy, rfl⟩ := exists_lift p c
    have hroot : ((liftPoly p).map (Int.castRingHom (PadicIntegral p))).eval (Z + Y) = 0 := by
      rw [liftPoly_sum p hZY, sub_eq_zero]
      apply Subtype.ext
      change z ^ p + z⁻¹ ^ p = z + z⁻¹
      rw [inv_pow]
      rcases h with h | h
      · have h1 := (hz.pow_eq_one_iff_dvd _).2 h
        have h2 : z ^ p = z := by
          rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero, h1, one_mul]
        rw [h2]
      · have h1 := (hz.pow_eq_one_iff_dvd _).2 h
        have h2 : z ^ p = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h1])
        rw [h2, inv_inv, add_comm]
    have hroot' : ((liftPoly p).map (Int.castRingHom (PadicIntegral p))).eval (algebraMap ℤ_[p] (PadicIntegral p) y) = 0 := by
      rw [← RingHom.ext_int ((algebraMap ℤ_[p] (PadicIntegral p)).comp (Int.castRingHom _)) (Int.castRingHom _),
        ← Polynomial.map_map, Polynomial.eval_map_apply, hy, map_zero]
    have e : Z + Y = algebraMap ℤ_[p] (PadicIntegral p) y := by
      refine root_unique f _ hroot hroot' ?_ (by rw [liftPoly_derivative p]; exact neg_ne_zero.2 one_ne_zero)
      rw [hs, ← hc]; exact (hom_eq_toZMod (f.comp (algebraMap _ _)) y).symm
    refine ⟨(y : ℚ_[p]), ?_⟩
    have e' := congrArg (algebraMap (PadicIntegral p) (AlgebraicClosure ℚ_[p])) e
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]] at e'
    exact e'.symm

variable (p)

open Classical in
/-- `Statement:` for `p` prime and `p ∤ n`: `n` occurs over `ℚ_[p]` iff `n ∣ p - 1` or `n ∣ p + 1`. -/
theorem mem_mobiusOrders_padic_iff {n : ℕ} (hp : ¬ p ∣ n) :
    n ∈ mobiusOrders ℚ_[p] ↔ n ∣ p - 1 ∨ n ∣ p + 1 := by
  have h0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hp (dvd_zero p))
  rw [mem_mobiusOrders_iff h0]
  constructor
  · rintro ⟨z, hz, hx⟩; exact (sum_mem_padic_iff hp hz).1 hx
  · intro h; obtain ⟨z, hz⟩ := exists_root h0; exact ⟨z, hz, (sum_mem_padic_iff hp hz).2 h⟩

open Classical in
/-- `Statement:` for every prime `p`, each divisor of `p - 1` and each divisor of `p + 1` occurs over `ℚ_[p]`. -/
theorem divisors_subset_padic : {n | n ∣ p - 1 ∨ n ∣ p + 1} ⊆ mobiusOrders ℚ_[p] :=
  fun _ h => (mem_mobiusOrders_padic_iff p (not_dvd_of_dvd h)).2 h

open Classical in
/-- `Statement:` for every prime `p`, an `n` that occurs over `ℚ_[p]` and is not divisible by `p` divides `p - 1` or `p + 1`. -/
theorem dvd_of_mem_padic {n : ℕ} (h : n ∈ mobiusOrders ℚ_[p]) (hp : ¬ p ∣ n) : n ∣ p - 1 ∨ n ∣ p + 1 :=
  (mem_mobiusOrders_padic_iff p hp).1 h

open Classical in
/-- `Statement:` for `p` prime, `p` occurs over `ℚ_[p]` iff `p < 5`. -/
theorem self_mem_padic_iff : p ∈ mobiusOrders ℚ_[p] ↔ p < 5 := by
  have pp : p.Prime := Fact.out
  constructor
  · intro h
    obtain ⟨z, hz, hx⟩ := (mem_mobiusOrders_iff (Nat.cast_ne_zero.2 pp.ne_zero)).1 h
    have hz0 : z ≠ 0 := hz.ne_zero pp.ne_zero
    obtain ⟨k, _, _, ⟨f⟩⟩ := exists_reduction p
    have inj : Function.Injective (algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p])) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p]]
      exact (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective.comp Subtype.val_injective
    have hk : ∀ j : ℕ, ∃ u : ℤ_[p], algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p]) (p * u) =
        (1 - z ^ (j + 1)) * (1 - z⁻¹ ^ (j + 1)) := by
      intro j
      obtain ⟨y, hy⟩ := sum_mem_padicInt pp.pos hz hx
      obtain ⟨v, hv⟩ := sum_pow_mem (algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p])).range hz0 ⟨y, hy⟩ (j + 1)
      let Z : PadicIntegral p := ⟨z, (hz.isIntegral pp.pos).tower_top⟩
      let Y : PadicIntegral p := ⟨z⁻¹, (hz.inv.isIntegral pp.pos).tower_top⟩
      have one : ∀ W : PadicIntegral p, W ^ p = 1 → f W = 1 := fun W hW => by
        have : (f W - 1) ^ p = 0 := by rw [sub_pow_char, ← map_pow, hW, map_one, one_pow, sub_self]
        exact sub_eq_zero.1 (pow_eq_zero_iff pp.ne_zero |>.1 this)
      have h1 : f Z = 1 := one Z (Subtype.ext hz.pow_eq_one)
      have h2 : f Y = 1 := one Y (Subtype.ext hz.inv.pow_eq_one)
      have e : algebraMap ℤ_[p] (PadicIntegral p) (2 - v) = (1 - Z ^ (j + 1)) * (1 - Y ^ (j + 1)) := by
        apply Subtype.ext
        change algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p]) (2 - v) = (1 - z ^ (j + 1)) * (1 - z⁻¹ ^ (j + 1))
        rw [map_sub, hv, map_ofNat, inv_pow]; field_simp; ring
      obtain ⟨u, hu⟩ := (hom_eq_zero_iff (f.comp (algebraMap ℤ_[p] (PadicIntegral p))) (2 - v)).1 (by
        rw [RingHom.comp_apply, e, map_mul, map_sub, map_pow, h1]; simp)
      exact ⟨u, by rw [← hu]; exact congrArg Subtype.val e⟩
    choose u hu using hk
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := pp.pos; omega⟩
    have hprod : (p : ℤ_[p]) ^ q * ∏ j ∈ Finset.range q, u j = (p : ℤ_[p]) ^ 2 := by
      apply inj
      have a := (hq ▸ hz : IsPrimitiveRoot z (q + 1)).prod_one_sub_pow_eq_order
      have b := (hq ▸ hz.inv : IsPrimitiveRoot z⁻¹ (q + 1)).prod_one_sub_pow_eq_order
      have c : ∏ j ∈ Finset.range q, ((p : ℤ_[p]) * u j) = (p : ℤ_[p]) ^ q * ∏ j ∈ Finset.range q, u j := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [← c, map_prod, Finset.prod_congr rfl fun j _ => hu j, Finset.prod_mul_distrib, a, b, map_pow, map_natCast,
        sq, show ((p : ℕ) : AlgebraicClosure ℚ_[p]) = q + 1 by rw [← Nat.cast_succ]; exact congrArg _ hq]
    have hle : q ≤ 2 := (pow_dvd_pow_iff (Nat.cast_ne_zero.2 pp.ne_zero) PadicInt.prime_p.not_isUnit).1 ⟨_, hprod.symm⟩
    omega
  · intro h
    have := pp.two_le
    have h4 : p ≠ 4 := by rintro rfl; revert pp; decide
    rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
    exacts [two_mem_mobiusOrders, three_mem_mobiusOrders]

open Classical in
/-- `Statement:` for `p` prime with `5 ≤ p`, the finite orders of Möbius maps over `ℚ_[p]` are exactly the divisors of `p - 1` and the divisors of `p + 1`. -/
theorem mobiusOrders_padic (h5 : 5 ≤ p) : mobiusOrders ℚ_[p] = {n | n ∣ p - 1 ∨ n ∣ p + 1} := by
  refine Set.Subset.antisymm (fun n hn => dvd_of_mem_padic p hn fun hp => ?_) (divisors_subset_padic p)
  exact absurd ((self_mem_padic_iff p).1 (mem_mobiusOrders_of_dvd hn hp)) (by omega)

end Padic

/-! ## § VI. The orders over `ℚ_[3]` -/

section Three

/-- `Statement:` `x ^ 3 - 3 x + 1` has no root in `ℤ_[3]`. -/
theorem padicInt_three_no_root_nine (y : ℤ_[3]) : y ^ 3 - 3 * y + 1 ≠ 0 := fun h => by
  have e := congrArg (PadicInt.toZModPow (p := 3) 2) h
  rw [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] at e
  revert e; generalize PadicInt.toZModPow (p := 3) 2 y = r; revert r; decide

/-- `Statement:` `3` is not a square in `ℤ_[3]`. -/
theorem padicInt_three_no_root_twelve (y : ℤ_[3]) : y ^ 2 ≠ 3 := fun h => by
  have e := congrArg (PadicInt.toZModPow (p := 3) 2) h
  rw [map_pow, map_ofNat] at e
  revert e; generalize PadicInt.toZModPow (p := 3) 2 y = r; revert r; decide

open Classical in
/-- `Statement:` the finite orders of Möbius maps over `ℚ_[3]` are exactly `1, 2, 3, 4, 6`. -/
theorem mobiusOrders_q3 : mobiusOrders ℚ_[3] = {1, 2, 3, 4, 6} := by
  have inj : Function.Injective (algebraMap ℤ_[3] (AlgebraicClosure ℚ_[3])) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[3] ℚ_[3]]
    exact (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])).injective.comp Subtype.val_injective
  have int : ∀ n ∈ mobiusOrders ℚ_[3], ∃ z : AlgebraicClosure ℚ_[3], IsPrimitiveRoot z n ∧
      ∃ y : ℤ_[3], algebraMap _ _ y = z + z⁻¹ := fun n hn => by
    obtain ⟨z, hz, hx⟩ := (mem_mobiusOrders_iff (Nat.cast_ne_zero.2 hn.1.ne')).1 hn
    exact ⟨z, hz, sum_mem_padicInt hn.1 hz hx⟩
  have h9 : 9 ∉ mobiusOrders ℚ_[3] := fun h => by
    obtain ⟨z, hz, y, hy⟩ := int 9 h
    exact padicInt_three_no_root_nine y (inj (by
      rw [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero, hy, sum_nine hz]))
  have h12 : 12 ∉ mobiusOrders ℚ_[3] := fun h => by
    obtain ⟨z, hz, y, hy⟩ := int 12 h
    exact padicInt_three_no_root_twelve y (inj (by rw [map_pow, hy, sum_twelve hz, map_ofNat]))
  have small : ∀ m, m ∣ 3 - 1 ∨ m ∣ 3 + 1 → m = 1 ∨ m = 2 ∨ m = 4 := fun m h => by
    have : m ≤ 4 := by rcases h with h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
    interval_cases m <;> revert h <;> decide
  apply Set.Subset.antisymm
  · intro n hn
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      have hm : ¬ 3 ∣ m := fun ⟨l, hl⟩ => h9 (mem_mobiusOrders_of_dvd hn ⟨l, by rw [hl]; ring⟩)
      rcases small m (dvd_of_mem_padic 3 (mem_mobiusOrders_of_dvd hn (Dvd.intro_left 3 rfl)) hm) with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hn h12
    · rcases small n (dvd_of_mem_padic 3 hn h3) with rfl | rfl | rfl <;> simp
  · rintro n (rfl | rfl | rfl | rfl | rfl)
    exacts [one_mem_mobiusOrders, two_mem_mobiusOrders, three_mem_mobiusOrders, (four_six_mem two_ne_zero).1,
      (four_six_mem two_ne_zero).2 three_ne_zero]

end Three

/-! ## § VII. The two lists compared -/

section Link
variable (p : ℕ) [Fact p.Prime]

open Classical in
/-- `Statement:` for every prime `p` and every `n` with `p ∤ n`: `n` occurs over `ℚ_[p]` iff it occurs over `ZMod p`. -/
theorem mem_padic_iff_mem_zmod {n : ℕ} (hp : ¬ p ∣ n) : n ∈ mobiusOrders ℚ_[p] ↔ n ∈ mobiusOrders (ZMod p) := by
  rw [mem_mobiusOrders_padic_iff p hp, mem_mobiusOrders_zmod_iff p hp]

open Classical in
/-- `Statement:` for every prime `p`: the finite orders over `ZMod p` are those over `ℚ_[p]` together with `p` iff `5 ≤ p`; and `p` is not among those over `ℚ_[p]` iff `5 ≤ p`. -/
theorem zmod_eq_padic_union_iff : (mobiusOrders (ZMod p) = mobiusOrders ℚ_[p] ∪ {p} ↔ 5 ≤ p) ∧
    (p ∉ mobiusOrders ℚ_[p] ↔ 5 ≤ p) := by
  refine ⟨⟨fun h => ?_, fun h5 => ?_⟩, by rw [self_mem_padic_iff, not_lt]⟩
  · by_contra h5
    have pp : p.Prime := Fact.out
    have h6 : 6 ∈ mobiusOrders (ZMod p) := h ▸ Or.inl ((four_six_mem two_ne_zero).2 three_ne_zero)
    have := pp.two_le
    have h4 : p ≠ 4 := by rintro rfl; revert pp; decide
    have hd : p ∣ 6 := by rcases (by omega : p = 2 ∨ p = 3) with e | e <;> rw [e] <;> norm_num
    exact not_mem_of_char p hd (by omega) h6
  · rw [mobiusOrders_zmod, mobiusOrders_padic p h5]
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; tauto

open Classical in
/-- `Statement:` for `p` prime with `5 ≤ p`, the finite orders of Möbius maps over `ZMod p` are those over `ℚ_[p]` and `p`, and `p` is not one of those over `ℚ_[p]`. -/
theorem zmod_eq_padic_union (h5 : 5 ≤ p) :
    mobiusOrders (ZMod p) = mobiusOrders ℚ_[p] ∪ {p} ∧ p ∉ mobiusOrders ℚ_[p] :=
  ⟨(zmod_eq_padic_union_iff p).1.2 h5, (zmod_eq_padic_union_iff p).2.2 h5⟩

end Link

/-! ## § VIII. CONTROLS: what fails when a hypothesis is dropped, and two lists computed -/

section Controls

/-- `Statement:` `7` is prime, as an instance local to this file. -/
local instance mopFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

open Classical in
/-- `Statement:` the finite orders of Möbius maps over `ℚ_[7]` are exactly `1, 2, 3, 4, 6, 8`, and over `ZMod 7` exactly those and `7`. -/
theorem mobiusOrders_seven : mobiusOrders ℚ_[7] = {1, 2, 3, 4, 6, 8} ∧
    mobiusOrders (ZMod 7) = {1, 2, 3, 4, 6, 7, 8} := by
  have h : mobiusOrders ℚ_[7] = {1, 2, 3, 4, 6, 8} := by
    rw [mobiusOrders_padic 7 (by norm_num)]
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have : n ≤ 8 := by rcases h with h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
      interval_cases n <;> revert h <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  refine ⟨h, ?_⟩
  rw [(zmod_eq_padic_union 7 (by norm_num)).1, h]
  ext n; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

open Classical in
/-- `Statement:` CONTROL for `mobiusOrders_padic` without `5 ≤ p`: over `ℚ_[2]` orders `2`, `4` and `6` occur and divide neither `1` nor `3`; over `ℚ_[3]` orders `3` and `6` occur and divide neither `2` nor `4`. -/
theorem small_primes_control :
    (∀ n ∈ ({2, 4, 6} : Set ℕ), n ∈ mobiusOrders ℚ_[2] ∧ ¬ (n ∣ 2 - 1 ∨ n ∣ 2 + 1)) ∧
      ∀ n ∈ ({3, 6} : Set ℕ), n ∈ mobiusOrders ℚ_[3] ∧ ¬ (n ∣ 3 - 1 ∨ n ∣ 3 + 1) := by
  rw [mobiusOrders_q2, mobiusOrders_q3]
  constructor
  · rintro n (rfl | rfl | rfl) <;> exact ⟨by simp, by decide⟩
  · rintro n (rfl | rfl) <;> exact ⟨by simp, by decide⟩

open Classical in
/-- `Statement:` CONTROL for `zmod_eq_padic_union` without `5 ≤ p`: at `p = 2` and at `p = 3` the equality fails, and `p` occurs over `ℚ_[p]`. -/
example : (mobiusOrders (ZMod 2) ≠ mobiusOrders ℚ_[2] ∪ {2} ∧ 2 ∈ mobiusOrders ℚ_[2]) ∧
    (mobiusOrders (ZMod 3) ≠ mobiusOrders ℚ_[3] ∪ {3} ∧ 3 ∈ mobiusOrders ℚ_[3]) :=
  ⟨⟨fun h => absurd ((zmod_eq_padic_union_iff 2).1.1 h) (by norm_num), two_mem_mobiusOrders⟩,
    fun h => absurd ((zmod_eq_padic_union_iff 3).1.1 h) (by norm_num), three_mem_mobiusOrders⟩

open Classical in
/-- `Statement:` CONTROL for `mem_padic_iff_mem_zmod` without `p ∤ n`: `4` and `6` occur over `ℚ_[2]` and not over `ZMod 2`, and `6` occurs over `ℚ_[3]` and not over `ZMod 3`. -/
example : (4 ∈ mobiusOrders ℚ_[2] ∧ 4 ∉ mobiusOrders (ZMod 2)) ∧ (6 ∈ mobiusOrders ℚ_[2] ∧ 6 ∉ mobiusOrders (ZMod 2)) ∧
    (6 ∈ mobiusOrders ℚ_[3] ∧ 6 ∉ mobiusOrders (ZMod 3)) := by
  rw [mobiusOrders_q2, mobiusOrders_q3]
  exact ⟨⟨by simp, not_mem_of_char 2 (by norm_num) (by norm_num)⟩,
    ⟨by simp, not_mem_of_char 2 (by norm_num) (by norm_num)⟩, by simp, not_mem_of_char 3 (by norm_num) (by norm_num)⟩

open Classical in
/-- `Statement:` CONTROL for `mem_padic_iff_mem_zmod` without `p ∤ n`, the other way: for `p` prime with `5 ≤ p`, `p` occurs over `ZMod p` and not over `ℚ_[p]`. -/
example (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : p ∈ mobiusOrders (ZMod p) ∧ p ∉ mobiusOrders ℚ_[p] :=
  ⟨char_mem_mobiusOrders p, (zmod_eq_padic_union p h5).2⟩

open Classical in
/-- `Statement:` CONTROL for `mem_mobiusOrders_zmod_iff`, `mem_mobiusOrders_padic_iff`, `sum_mem_padic_iff` and `dvd_of_mem_padic` without `p ∤ n`: `3` occurs over `ZMod 3` and over `ℚ_[3]`, where `z + z⁻¹ = -1` for every primitive cube root of unity `z`, and `3` divides neither `2` nor `4`. -/
example : 3 ∈ mobiusOrders (ZMod 3) ∧ 3 ∈ mobiusOrders ℚ_[3] ∧
    (∀ z : AlgebraicClosure ℚ_[3], IsPrimitiveRoot z 3 → algebraMap ℚ_[3] _ (-1) = z + z⁻¹) ∧
    ¬ (3 ∣ 3 - 1 ∨ 3 ∣ 3 + 1) :=
  ⟨three_mem_mobiusOrders, three_mem_mobiusOrders, fun z hz => by rw [sum_three hz, map_neg, map_one], by decide⟩

/-- `Statement:` CONTROL for `not_dvd_of_dvd` without `p` prime: at `p = 1`, `1` divides `1 + 1`, and `1 ∣ 1`. -/
example : (1 ∣ 1 - 1 ∨ 1 ∣ 1 + 1) ∧ 1 ∣ 1 := by decide

/-- `Statement:` CONTROL for `sum_pow_char_iff` without `w ≠ 0`: in `ZMod 3`, the cube fixes `0 + 0⁻¹`, and neither `0 ^ 2` nor `0 ^ 4` is `1`. -/
example : ((0 : ZMod 3) + 0⁻¹) ^ 3 = 0 + 0⁻¹ ∧ ¬ ((0 : ZMod 3) ^ (3 - 1) = 1 ∨ (0 : ZMod 3) ^ (3 + 1) = 1) := by
  rw [inv_zero]; decide

/-- `Statement:` CONTROL for `sum_mem_zmod_iff` without `0 < n`: in `ZMod 3`, `0` is a primitive `0`-th root of unity in Mathlib's sense, `0 + 0⁻¹` is in `ZMod 3`, and `0` divides neither `2` nor `4`. -/
example : IsPrimitiveRoot (0 : ZMod 3) 0 ∧ (∃ c : ZMod 3, ZMod.castHom dvd_rfl (ZMod 3) c = 0 + 0⁻¹) ∧
    ¬ (0 ∣ 3 - 1 ∨ 0 ∣ 3 + 1) := by
  refine ⟨⟨pow_zero _, fun l hl => ?_⟩, ⟨0, by simp⟩, by decide⟩
  rcases Nat.eq_zero_or_pos l with rfl | h
  · exact dvd_rfl
  · rw [zero_pow h.ne'] at hl; exact absurd hl zero_ne_one

/-- `Statement:` CONTROL for `primitiveRoot_map` without `n ≠ 0` in the field: `-1` is a primitive second root of unity in `ℤ`, and its image in `ZMod 2` is not one. -/
example : IsPrimitiveRoot (-1 : ℤ) 2 ∧ ¬ IsPrimitiveRoot (Int.castRingHom (ZMod 2) (-1)) 2 :=
  ⟨IsPrimitiveRoot.neg_one 0 (by norm_num), fun h => h.ne_one (by norm_num) (by decide)⟩

/-- `Statement:` CONTROL for `root_unique` without the derivative condition: `1` and `-1` are roots of `X ^ 2 - 1` over `ℤ` with the same image in `ZMod 2`, where the derivative at `1` has image `0`. -/
example : (Polynomial.X ^ 2 - 1 : Polynomial ℤ).eval 1 = 0 ∧ (Polynomial.X ^ 2 - 1 : Polynomial ℤ).eval (-1) = 0 ∧
    Int.castRingHom (ZMod 2) 1 = Int.castRingHom (ZMod 2) (-1) ∧
    Int.castRingHom (ZMod 2) ((Polynomial.X ^ 2 - 1 : Polynomial ℤ).derivative.eval 1) = 0 := by
  refine ⟨by simp, by simp, by decide, ?_⟩
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow_succ, Nat.cast_one, Int.reduceAdd,
    eq_intCast, Int.cast_ofNat, pow_one, Polynomial.derivative_one, sub_zero, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, mul_one]
  decide

/-- `Statement:` CONTROL for `root_unique` without equal images: `0` and `1` are roots of `X ^ 2 - X` over `ℤ`, where the derivative at `0` has nonzero image in `ZMod 2`. -/
example : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).eval 0 = 0 ∧
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).eval 1 = 0 ∧
    Int.castRingHom (ZMod 2) ((Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).derivative.eval 0) ≠ 0 := by
  refine ⟨by simp, by simp, ?_⟩
  simp

/-- `Statement:` CONTROL for `liftPoly_sum` without `x * y = 1`: over `ℤ` with `p = 2` and `x = y = 0`, the left side is `-2` and the right side is `0`. -/
example : ((liftPoly 2).map (Int.castRingHom ℤ)).eval ((0 : ℤ) + 0) = -2 ∧ (0 : ℤ) ^ 2 + 0 ^ 2 - (0 + 0) = 0 := by
  constructor
  · simp [liftPoly]
  · norm_num

/-- `Statement:` CONTROL for `liftPoly_char` and `liftPoly_derivative` without characteristic `p`: over `ℤ`, `liftPoly 2` is not `X ^ 2 - X`, and its derivative at `1` is not `-1`. -/
example : (liftPoly 2).map (Int.castRingHom ℤ) ≠ Polynomial.X ^ 2 - Polynomial.X ∧
    ((liftPoly 2).map (Int.castRingHom ℤ)).derivative.eval 1 ≠ -1 := by
  constructor
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp [liftPoly] at this
  · simp [liftPoly]

/-- `Statement:` CONTROL for `sum_mem_padicInt` without `0 < n`: `3⁻¹` in `AlgebraicClosure ℚ_[3]` is a primitive `0`-th root of unity in Mathlib's sense (of infinite order), and `3⁻¹ + 3` is in `ℚ_[3]` and not in `ℤ_[3]`. -/
example : IsPrimitiveRoot (3⁻¹ : AlgebraicClosure ℚ_[3]) 0 ∧
    (∃ x : ℚ_[3], algebraMap _ (AlgebraicClosure ℚ_[3]) x = 3⁻¹ + 3⁻¹⁻¹) ∧
    ¬ ∃ y : ℤ_[3], algebraMap _ (AlgebraicClosure ℚ_[3]) y = 3⁻¹ + 3⁻¹⁻¹ := by
  refine ⟨⟨pow_zero _, fun l hl => ?_⟩, ⟨3⁻¹ + 3⁻¹⁻¹, by rw [inv_inv, map_add, map_inv₀, map_ofNat, inv_inv]⟩, ?_⟩
  · rw [inv_pow, inv_eq_one] at hl
    have h : 3 ^ l = 1 := by exact_mod_cast hl
    rw [zero_dvd_iff]
    exact (Nat.pow_eq_one.1 h).resolve_left (by norm_num)
  · rintro ⟨y, hy⟩
    have inj : Function.Injective (algebraMap ℤ_[3] (AlgebraicClosure ℚ_[3])) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[3] ℚ_[3]]
      exact (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])).injective.comp Subtype.val_injective
    have h : 3 * y = 1 + 9 := inj (by rw [map_mul, hy, map_add, map_one, map_ofNat, map_ofNat]; norm_num)
    have e := congrArg (PadicInt.toZMod (p := 3)) h
    rw [map_mul, map_add, map_one, map_ofNat, map_ofNat] at e
    revert e; generalize PadicInt.toZMod (p := 3) y = r; revert r; decide

/-- `Statement:` CONTROL for `hom_eq_zero_iff` and `hom_eq_toZMod` without characteristic `p`: the inclusion of `ℤ_[3]` in `ℚ_[3]` does not send `3` to `0`, though `3 ∣ 3` and the residue of `3` is `0`. -/
example : PadicInt.Coe.ringHom (3 : ℤ_[3]) ≠ 0 ∧ (3 : ℤ_[3]) ∣ 3 ∧ PadicInt.toZMod (3 : ℤ_[3]) = 0 :=
  ⟨by rw [map_ofNat]; exact three_ne_zero, dvd_rfl, by rw [map_ofNat]; decide⟩

end Controls

end ZeroParadox.MobiusOrderPadic

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox.MobiusOrderPadic
#print axioms sum_pow_char_iff
#print axioms sum_mem_zmod_iff
#print axioms not_dvd_of_dvd
#print axioms mem_mobiusOrders_zmod_iff
#print axioms mobiusOrders_zmod
#print axioms primitiveRoot_map
#print axioms root_unique
#print axioms PadicIntegral
#print axioms exists_reduction
#print axioms hom_eq_toZMod
#print axioms hom_eq_zero_iff
#print axioms liftPoly
#print axioms liftPoly_sum
#print axioms liftPoly_char
#print axioms liftPoly_derivative
#print axioms exists_lift
#print axioms sum_mem_padicInt
#print axioms sum_mem_padic_iff
#print axioms mem_mobiusOrders_padic_iff
#print axioms divisors_subset_padic
#print axioms dvd_of_mem_padic
#print axioms self_mem_padic_iff
#print axioms mobiusOrders_padic
#print axioms padicInt_three_no_root_nine
#print axioms padicInt_three_no_root_twelve
#print axioms mobiusOrders_q3
#print axioms mem_padic_iff_mem_zmod
#print axioms zmod_eq_padic_union_iff
#print axioms zmod_eq_padic_union
#print axioms mopFactPrimeSeven
#print axioms mobiusOrders_seven
#print axioms small_primes_control
end PurityCheck
