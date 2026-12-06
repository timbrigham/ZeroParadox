-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): plain and conditional Kolmogorov complexity against an `InfinitudeFloor` complexity `cx` on ℕ, with computability of `cx` an explicit hypothesis; the bound from object to `cx` holds, the bound back fails on an infinite fibre of `cx`, and both hold along `2 ^ k`. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Valuation.InfinitudeFloor
import ZeroParadox.Valuation.PricedPadicInterface
import ZeroParadox.Ordinal.DyadicCollapse
import KolmogorovMathlib.Complexity.Properties
import KolmogorovMathlib.Complexity.Incompressibility
import KolmogorovMathlib.Complexity.NatComplexity
import KolmogorovMathlib.Foundation.NatEncoding
import Mathlib.Tactic

/-!
# Kolmogorov complexity against the complexity-floor valuation

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Computability of `cx` is a hypothesis, never a class field. Long form, controls and prior art:
`ZeroParadox/Valuation/KolmogorovValuation.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Kolmogorov

/-! ### § I. A bit-string code for `ℕ∞` -/

/-- `Statement:` the code of `x : ℕ∞`: `[false]` at `⊤`, `true :: Nat.bits x.toNat` elsewhere. -/
def encENat (x : ℕ∞) : BitString := if x = ⊤ then [false] else true :: Nat.bits x.toNat

/-- `Statement:` the decoder: `true :: w` reads as `decodeBits w`, every other string as `⊤`. -/
def decENat : BitString → ℕ∞
  | true :: w => (decodeBits w : ℕ∞)
  | _ => ⊤

/-- `Statement:` `encENat ⊤ = [false]`. -/
theorem encENat_top : encENat ⊤ = [false] := by simp [encENat]

/-- `Statement:` `decENat` is a left inverse of `encENat`. -/
theorem decENat_encENat (x : ℕ∞) : decENat (encENat x) = x := by
  induction x using ENat.recTopCoe with
  | top => simp [encENat, decENat]
  | coe k => simp [encENat, decENat, decodeBits_natBits]

/-- `Statement:` `encENat` is injective. -/
theorem encENat_injective : Function.Injective encENat :=
  Function.LeftInverse.injective decENat_encENat

/-! ### § II. The 2-adic valuation on ℕ as an `InfinitudeFloor`, computably -/

/-- `Statement:` one halving step on `(current, count)`: halve and count while even and nonzero. -/
def v2Step (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 ∧ p.1 ≠ 0 then (p.1 / 2, p.2 + 1) else p

/-- `Statement:` `v2Step` is primitive recursive. -/
theorem v2Step_primrec : Primrec v2Step := by
  unfold v2Step
  refine Primrec.ite ?_ ?_ Primrec.id
  · exact PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0))
      (PrimrecPred.not (Primrec.eq.comp Primrec.fst (Primrec.const 0)))
  · exact Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
      (Primrec.succ.comp Primrec.snd)

/-- `Statement:` `f` iterations of `v2Step` from `(m, c)` count `c + v2nat m f`. -/
theorem v2Step_iterate_snd (f m c : ℕ) : (v2Step^[f] (m, c)).2 = c + v2nat m f := by
  induction f generalizing m c with
  | zero => simp [v2nat]
  | succ f ih =>
    rw [Function.iterate_succ_apply, v2nat_succ]
    by_cases h1 : m % 2 = 1
    · have hs : v2Step (m, c) = (m, c) := by simp [v2Step]; omega
      rw [hs, Function.iterate_fixed hs]
      simp [h1]
    · by_cases h0 : m = 0
      · subst h0
        have hs : v2Step (0, c) = (0, c) := by simp [v2Step]
        rw [hs, Function.iterate_fixed hs]
        simp
      · have hs : v2Step (m, c) = (m / 2, c + 1) := by simp [v2Step]; omega
        rw [hs, ih]
        simp only [h1, h0, ↓reduceIte]
        omega

/-- `Statement:` `n ↦ v2nat n n` is computable. -/
theorem v2nat_diag_computable : Computable (fun n : ℕ => v2nat n n) := by
  have hp : Primrec (fun n : ℕ => (v2Step^[n] (n, 0)).2) :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const 0))
      (v2Step_primrec.comp₂ Primrec₂.right))
  exact hp.to_comp.of_eq (fun n => by rw [v2Step_iterate_snd]; simp)

/-- `Statement:` `v2 (2 ^ k) = k` in `ℕ∞` (from `v2nat_two_pow`, `ZeroParadox/Ordinal/DyadicCollapse.lean`). -/
theorem v2_two_pow (k : ℕ) : v2 (2 ^ k) = (k : ℕ∞) := by
  have hne : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  simp only [v2, hne, ↓reduceIte, v2nat_two_pow]

/-- `Statement:` ℕ with floor `0` of ℕ, `cx := v2`, members `2 ^ (n + 1)`, is an `InfinitudeFloor`.
A `def`, not an `instance`. -/
@[reducible] def natV2InfinitudeFloor : InfinitudeFloor ℕ where
  floor := 0
  cx := v2
  member := fun n => 2 ^ (n + 1)
  cx_member_strictMono := by
    intro a b h
    show v2 (2 ^ (a + 1)) < v2 (2 ^ (b + 1))
    rw [v2_two_pow, v2_two_pow]
    exact_mod_cast Nat.add_lt_add_right h 1
  cx_floor_eq_iSup := by
    show v2 0 = ⨆ n, v2 (2 ^ (n + 1))
    simp only [v2_bot, v2_two_pow]
    symm
    rw [iSup_eq_top]
    intro b hb
    lift b to ℕ using hb.ne
    exact ⟨b, by exact_mod_cast Nat.lt_succ_self b⟩

/-- `Statement:` `n ↦ encENat (v2 n)` is computable. -/
theorem v2_code_computable :
    Computable (fun n : ℕ => encENat (natV2InfinitudeFloor.cx n)) := by
  refine Computable.of_eq (f := fun n : ℕ =>
      bif n == 0 then [false] else true :: Nat.bits (v2nat n n)) ?_ ?_
  · exact Computable.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp
      (Computable.const _)
      (Computable.list_cons.comp (Computable.const true)
        (natBits_computable.comp v2nat_diag_computable))
  · intro n
    show _ = encENat (v2 n)
    by_cases h : n = 0
    · subst h; simp [encENat, v2]
    · simp [encENat, v2, h]

/-- `Statement:` the fibre of `v2` over `0` of `ℕ∞` is infinite (it holds every odd number). -/
theorem v2_fibre_zero_infinite : (natV2InfinitudeFloor.cx ⁻¹' {0}).Infinite := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    simp at h; omega
  refine Set.infinite_of_injective_forall_mem hinj (fun k => ?_)
  show v2 (2 * k + 1) = 0
  simp only [v2, show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, v2nat_odd, Nat.cast_zero]

/-! ### § III. From the object to `cx`: bounded, under the computability hypothesis -/

/-- `Statement:` for an `InfinitudeFloor ℕ` whose code `n ↦ encENat (cx n)` is computable (a
hypothesis) and an optimal `U`, some `c` has `plainK U (encENat (cx n)) ≤ plainKNat U n + c` for all
`n`, the floor `0` of ℕ included.
`Reading:` the arrow runs from the object to its valuation; the reverse arrow is § IV. -/
theorem plainK_cx_code_le (I : InfinitudeFloor ℕ) (hcx : Computable fun n => encENat (I.cx n))
    (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, plainK U (encENat (I.cx n)) ≤ plainKNat U n + (c : ℕ∞) :=
  plainKNat_invariance U hU (fun n => encENat (I.cx n)) (fun w => encENat (I.cx (decodeBits w)))
    (hcx.comp decodeBits_computable) (fun n => by simp [decodeBits_natBits])

/-- `Statement:` CONTROL, for an optimal `U` some `g : ℕ → BitString` has no `c` with
`plainK U (g n) ≤ plainKNat U n + c` for all `n`. -/
theorem exists_code_not_le_plainKNat (U : Map) (hU : isOptimalConditional U) :
    ∃ g : ℕ → BitString, ¬ ∃ c : ℕ, ∀ n, plainK U (g n) ≤ plainKNat U n + (c : ℕ∞) := by
  refine ⟨fun n => (exists_incompressible_string U [] (2 * n)).choose, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  set n := c0 + c + 1
  have hlo := (exists_incompressible_string U [] (2 * n)).choose_spec.2
  have hhi := hc n
  have hb : plainKNat U n ≤ ((n + c0 : ℕ) : ℕ∞) := by
    have := hc0 (Nat.bits n)
    calc plainKNat U n ≤ ((Nat.bits n).length : ℕ∞) + c0 := this
      _ ≤ (n : ℕ∞) + c0 := by gcongr; exact_mod_cast length_natBits_le n
      _ = ((n + c0 : ℕ) : ℕ∞) := by push_cast; rfl
  have : ((2 * n : ℕ) : ℕ∞) ≤ ((n + c0 + c : ℕ) : ℕ∞) := by
    calc ((2 * n : ℕ) : ℕ∞) ≤ _ := hlo
      _ ≤ plainKNat U n + c := hhi
      _ ≤ ((n + c0 : ℕ) : ℕ∞) + c := by gcongr
      _ = ((n + c0 + c : ℕ) : ℕ∞) := by push_cast; rfl
  have := ENat.natCast_le_natCast.mp this
  omega

/-! ### § IV. From `cx` back to the object: unbounded on an infinite fibre -/

/-- `Statement:` if a fibre of `cx` is infinite then, for an optimal `U`, no `c` has
`plainKNat U n ≤ plainK U (encENat (cx n)) + c` for all `n`. No computability hypothesis. -/
theorem not_plainKNat_le_cx_code (I : InfinitudeFloor ℕ) (v : ℕ∞) (hfib : (I.cx ⁻¹' {v}).Infinite)
    (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, plainKNat U n ≤ plainK U (encENat (I.cx n)) + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  let e := hfib.natEmbedding
  have hinj : Function.Injective (fun k : ℕ => Nat.bits (e k : ℕ)) :=
    natBits_injective.comp (Subtype.val_injective.comp e.injective)
  obtain ⟨k, hk⟩ := exists_complex_injective hinj U (programLength (encENat v) + c0 + c)
  have hv : I.cx (e k : ℕ) = v := (e k).2
  have h1 := hc (e k : ℕ)
  rw [hv] at h1
  have hle : plainK U (Nat.bits (e k : ℕ)) ≤ ((programLength (encENat v) + c0 + c : ℕ) : ℕ∞) :=
    calc plainK U (Nat.bits (e k : ℕ)) = plainKNat U (e k : ℕ) := rfl
      _ ≤ plainK U (encENat v) + c := h1
      _ ≤ ((programLength (encENat v) : ℕ∞) + c0) + c := by gcongr; exact hc0 _
      _ = ((programLength (encENat v) + c0 + c : ℕ) : ℕ∞) := by push_cast; rfl
  exact (not_le.2 hk) hle

/-- `Statement:` a map whose every output begins `false :: false`. -/
def codeAvoidingMap : Map := fun p => Part.some (false :: false :: p.1)

/-- `Statement:` CONTROL, under `codeAvoidingMap` every code `encENat x` has `plainK` equal to `⊤`, so
the bound back from `v2` holds with `c = 0`. -/
theorem codeAvoiding_reverse_holds :
    ∃ c : ℕ, ∀ n : ℕ, plainKNat codeAvoidingMap n ≤
      plainK codeAvoidingMap (encENat (natV2InfinitudeFloor.cx n)) + (c : ℕ∞) := by
  have htop : ∀ x : ℕ∞, plainK codeAvoidingMap (encENat x) = ⊤ := by
    intro x
    unfold plainK
    rw [condK_eq_top_iff]
    rintro ⟨p, hp⟩
    simp only [codeAvoidingMap, Part.mem_some_iff] at hp
    unfold encENat at hp
    split_ifs at hp <;> simp at hp
  refine ⟨0, fun n => ?_⟩
  rw [htop]
  simp

/-! ### § V. The floor: `cx = ⊤` there, and its code has finite complexity -/

/-- `Statement:` in every `InfinitudeFloor`, `cx floor = ⊤`, its code is `[false]`, and for an
optimal `U` that code has `plainK` below `⊤`. No computability hypothesis.
`Reading:` at the floor the valuation reads `⊤` while the description of that reading is one bit;
Tim's "simultaneously minimally and maximally complex" (2026-11-12) read with two different
measures as the two faces is interpretation, not this theorem. -/
theorem floor_cx_top_code_finite {α : Type*} (I : InfinitudeFloor α) (U : Map)
    (hU : isOptimalConditional U) :
    I.cx I.floor = ⊤ ∧ encENat (I.cx I.floor) = [false] ∧
      plainK U (encENat (I.cx I.floor)) ≠ ⊤ := by
  have h : I.cx I.floor = ⊤ := infinitude_forces_infinite_complexity (I := I) α
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  exact ⟨h, by rw [h, encENat_top], ne_top_of_le_natCast_add (hc0 _)⟩

/-! ### § VI. The conditional chart -/

open Classical in
/-- `Statement:` for any map `D`, condition `y` and `L : ℕ`, the strings `x` with
`condK D x y ≤ L` form a finite set. -/
theorem finite_setOf_condK_le_cond (D : Map) (y : BitString) (L : ℕ) :
    {x | condK D x y ≤ (L : ℕ∞)}.Finite := by
  refine (compressibleWords D y L).finite_toSet.subset ?_
  intro x (hx : condK D x y ≤ (L : ℕ∞))
  rw [Finset.mem_coe, compressibleWords, Finset.mem_filter]
  refine ⟨?_, hx⟩
  have h_K_lt : condK D x y < (L + 1 : ENat) :=
    lt_of_le_of_lt hx (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self L))
  obtain ⟨len_enat, h_mem_len, h_val_lt⟩ := (sInf_lt_iff).mp h_K_lt
  obtain ⟨p, hp_prod, rfl⟩ := h_mem_len
  have h_len_le : programLength p ≤ L := by
    have : (programLength p : ENat) < (L + 1 : ENat) := h_val_lt
    exact ENat.natCast_lt_natCast.mp this |> Nat.lt_succ_iff.mp
  rw [generatedWords, List.mem_toFinset, List.mem_filterMap]
  exact ⟨p, mem_programsLe L p h_len_le, progToOut_eq_some.mpr hp_prod⟩

/-- `Statement:` under the computability hypothesis and an optimal `U`, some `c` bounds
`condK U (encENat (cx n)) (Nat.bits n)` for all `n`. -/
theorem condK_cx_code_given_object_le (I : InfinitudeFloor ℕ)
    (hcx : Computable fun n => encENat (I.cx n)) (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, condK U (encENat (I.cx n)) (Nat.bits n) ≤ (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_comp U hU (fun w => encENat (I.cx (decodeBits w)))
    (hcx.comp decodeBits_computable)
  exact ⟨c, fun n => by simpa [decodeBits_natBits] using hc (Nat.bits n)⟩

/-- `Statement:` if a fibre of `cx` is infinite then, for EVERY `U : Map`, no `c` bounds
`condK U (Nat.bits n) (encENat (cx n))` for all `n`. -/
theorem not_condK_object_given_cx_code_le (I : InfinitudeFloor ℕ) (v : ℕ∞)
    (hfib : (I.cx ⁻¹' {v}).Infinite) (U : Map) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, condK U (Nat.bits n) (encENat (I.cx n)) ≤ (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  let e := hfib.natEmbedding
  have hinj : Function.Injective (fun k : ℕ => Nat.bits (e k : ℕ)) :=
    natBits_injective.comp (Subtype.val_injective.comp e.injective)
  refine Set.not_infinite.mpr (finite_setOf_condK_le_cond U (encENat v) c) ?_
  refine Set.infinite_of_injective_forall_mem hinj (fun k => ?_)
  have hv : I.cx (e k : ℕ) = v := (e k).2
  have h1 := hc (e k : ℕ)
  rw [hv] at h1
  exact h1

/-- `Statement:` for `v2` and an optimal `U`: the plain bound from object to code holds, the plain
bound back fails, the conditional bound of the code given the object holds, and the conditional
bound of the object given the code fails. -/
theorem v2_kolmogorov_one_way (U : Map) (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ n, plainK U (encENat (v2 n)) ≤ plainKNat U n + (c : ℕ∞)) ∧
    (¬ ∃ c : ℕ, ∀ n, plainKNat U n ≤ plainK U (encENat (v2 n)) + (c : ℕ∞)) ∧
    (∃ c : ℕ, ∀ n, condK U (encENat (v2 n)) (Nat.bits n) ≤ (c : ℕ∞)) ∧
    (¬ ∃ c : ℕ, ∀ n, condK U (Nat.bits n) (encENat (v2 n)) ≤ (c : ℕ∞)) :=
  ⟨plainK_cx_code_le natV2InfinitudeFloor v2_code_computable U hU,
   not_plainKNat_le_cx_code natV2InfinitudeFloor 0 v2_fibre_zero_infinite U hU,
   condK_cx_code_given_object_le natV2InfinitudeFloor v2_code_computable U hU,
   not_condK_object_given_cx_code_le natV2InfinitudeFloor 0 v2_fibre_zero_infinite U⟩

/-! ### § VII. Both bounds along `2 ^ k` -/

/-- `Statement:` for an optimal `U` some `c` has, for every `k`, both
`plainKNat U (2 ^ k) ≤ plainKNat U k + c` and `plainKNat U k ≤ plainKNat U (2 ^ k) + c`.
`Reading:` both arrows run on this chain because `k ↦ 2 ^ k` is a computable section of the
valuation (`v2nat_two_pow`). -/
theorem plainKNat_two_pow_within_const (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ k : ℕ, plainKNat U (2 ^ k) ≤ plainKNat U k + (c : ℕ∞) ∧
      plainKNat U k ≤ plainKNat U (2 ^ k) + (c : ℕ∞) := by
  have hpow : Computable (fun n : ℕ => 2 ^ n) := Computable.pow2
  obtain ⟨c1, h1⟩ := plainKNat_invariance U hU (fun k => Nat.bits (2 ^ k))
    (fun w => Nat.bits (2 ^ decodeBits w)) (natBits_computable.comp (hpow.comp decodeBits_computable))
    (fun n => by simp [decodeBits_natBits])
  obtain ⟨c2, h2⟩ := plainKNat_invariance U hU (fun n => Nat.bits (v2nat n n))
    (fun w => Nat.bits (v2nat (decodeBits w) (decodeBits w)))
    (natBits_computable.comp (v2nat_diag_computable.comp decodeBits_computable))
    (fun n => by simp [decodeBits_natBits])
  refine ⟨max c1 c2, fun k => ⟨?_, ?_⟩⟩
  · exact (h1 k).trans (by gcongr; exact_mod_cast le_max_left c1 c2)
  · have := h2 (2 ^ k)
    rw [v2nat_two_pow] at this
    exact this.trans (by gcongr; exact_mod_cast le_max_right c1 c2)

/-! ### § VIII. The four bounds for any code map `g : ℕ → BitString` -/

/-- `Statement:` for a computable `g : ℕ → BitString` (a hypothesis) and an optimal `U`, some `c` has
`plainK U (g n) ≤ plainKNat U n + c` for all `n`; `plainK_cx_code_le` is the case
`g n = encENat (cx n)`. -/
theorem plainK_code_le_plainKNat (g : ℕ → BitString) (hg : Computable g)
    (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, plainK U (g n) ≤ plainKNat U n + (c : ℕ∞) :=
  plainKNat_invariance U hU g (fun w => g (decodeBits w)) (hg.comp decodeBits_computable)
    (fun n => by simp [decodeBits_natBits])

/-- `Statement:` CONTROL, for an optimal `U` the choice-built map of `exists_code_not_le_plainKNat`
is not computable and breaks the bound of `plainK_code_le_plainKNat`, so that theorem's
computability hypothesis cannot be dropped. -/
example (U : Map) (hU : isOptimalConditional U) :
    ∃ g : ℕ → BitString, ¬ Computable g ∧
      ¬ ∃ c : ℕ, ∀ n : ℕ, plainK U (g n) ≤ plainKNat U n + (c : ℕ∞) := by
  obtain ⟨g, hg⟩ := exists_code_not_le_plainKNat U hU
  exact ⟨g, fun hc => hg (plainK_code_le_plainKNat g hc U hU), hg⟩

/-- `Statement:` if a fibre of `g : ℕ → BitString` is infinite then, for an optimal `U`, no `c` has
`plainKNat U n ≤ plainK U (g n) + c` for all `n`. No computability hypothesis. -/
theorem not_plainKNat_le_plainK_code (g : ℕ → BitString) (v : BitString)
    (hfib : (g ⁻¹' {v}).Infinite) (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, plainKNat U n ≤ plainK U (g n) + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  let e := hfib.natEmbedding
  have hinj : Function.Injective (fun k : ℕ => Nat.bits (e k : ℕ)) :=
    natBits_injective.comp (Subtype.val_injective.comp e.injective)
  obtain ⟨k, hk⟩ := exists_complex_injective hinj U (programLength v + c0 + c)
  have hv : g (e k : ℕ) = v := (e k).2
  have h1 := hc (e k : ℕ)
  rw [hv] at h1
  have hle : plainK U (Nat.bits (e k : ℕ)) ≤ ((programLength v + c0 + c : ℕ) : ℕ∞) :=
    calc plainK U (Nat.bits (e k : ℕ)) = plainKNat U (e k : ℕ) := rfl
      _ ≤ plainK U v + c := h1
      _ ≤ ((programLength v : ℕ∞) + c0) + c := by gcongr; exact hc0 _
      _ = ((programLength v + c0 + c : ℕ) : ℕ∞) := by push_cast; rfl
  exact (not_le.2 hk) hle

/-- `Statement:` `not_plainKNat_le_cx_code` is the case `g n = encENat (cx n)` of
`not_plainKNat_le_plainK_code`, at the string `encENat v`. -/
example (I : InfinitudeFloor ℕ) (v : ℕ∞) (hfib : (I.cx ⁻¹' {v}).Infinite) (U : Map)
    (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, plainKNat U n ≤ plainK U (encENat (I.cx n)) + (c : ℕ∞) :=
  not_plainKNat_le_plainK_code (fun n => encENat (I.cx n)) (encENat v)
    (hfib.mono fun n hn => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn ⊢
      rw [hn]) U hU

/-- `Statement:` CONTROL, the constant map `n ↦ encENat 0` is not `encENat ∘ cx` for the `cx` of any
`InfinitudeFloor ℕ` (that `cx` takes the value `0` everywhere would contradict
`cx_member_strictMono`), and `not_plainKNat_le_plainK_code` applies to it. -/
example (U : Map) (hU : isOptimalConditional U) :
    (¬ ∃ I : InfinitudeFloor ℕ, I.cx = fun _ => 0) ∧
      ¬ ∃ c : ℕ, ∀ n : ℕ, plainKNat U n ≤ plainK U ((fun _ => encENat 0) n) + (c : ℕ∞) := by
  refine ⟨?_, not_plainKNat_le_plainK_code _ (encENat 0) (by simpa using Set.infinite_univ) U hU⟩
  rintro ⟨I, hI⟩
  have h := I.cx_member_strictMono (show (0 : ℕ) < 1 by norm_num)
  simp [hI] at h

/-- `Statement:` for a computable `g : ℕ → BitString` (a hypothesis) and an optimal `U`, some `c`
bounds `condK U (g n) (Nat.bits n)` for all `n`; `condK_cx_code_given_object_le` is the case
`g n = encENat (cx n)`. -/
theorem condK_code_given_object_le (g : ℕ → BitString) (hg : Computable g)
    (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, condK U (g n) (Nat.bits n) ≤ (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_comp U hU (fun w => g (decodeBits w)) (hg.comp decodeBits_computable)
  exact ⟨c, fun n => by simpa [decodeBits_natBits] using hc (Nat.bits n)⟩

/-- `Statement:` if a fibre of `g : ℕ → BitString` is infinite then, for EVERY `U : Map`, no `c`
bounds `condK U (Nat.bits n) (g n)` for all `n`. -/
theorem not_condK_object_given_code_le (g : ℕ → BitString) (v : BitString)
    (hfib : (g ⁻¹' {v}).Infinite) (U : Map) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, condK U (Nat.bits n) (g n) ≤ (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  let e := hfib.natEmbedding
  have hinj : Function.Injective (fun k : ℕ => Nat.bits (e k : ℕ)) :=
    natBits_injective.comp (Subtype.val_injective.comp e.injective)
  refine Set.not_infinite.mpr (finite_setOf_condK_le_cond U v c) ?_
  refine Set.infinite_of_injective_forall_mem hinj (fun k => ?_)
  have hv : g (e k : ℕ) = v := (e k).2
  have h1 := hc (e k : ℕ)
  rw [hv] at h1
  exact h1

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms encENat
#print axioms decENat
#print axioms v2Step
#print axioms codeAvoidingMap
#print axioms encENat_top
#print axioms decENat_encENat
#print axioms encENat_injective
#print axioms v2Step_primrec
#print axioms v2Step_iterate_snd
#print axioms v2nat_diag_computable
#print axioms v2_two_pow
#print axioms natV2InfinitudeFloor
#print axioms v2_code_computable
#print axioms v2_fibre_zero_infinite
#print axioms plainK_cx_code_le
#print axioms exists_code_not_le_plainKNat
#print axioms not_plainKNat_le_cx_code
#print axioms codeAvoiding_reverse_holds
#print axioms floor_cx_top_code_finite
#print axioms finite_setOf_condK_le_cond
#print axioms condK_cx_code_given_object_le
#print axioms not_condK_object_given_cx_code_le
#print axioms v2_kolmogorov_one_way
#print axioms plainKNat_two_pow_within_const
#print axioms plainK_code_le_plainKNat
#print axioms not_plainKNat_le_plainK_code
#print axioms condK_code_given_object_le
#print axioms not_condK_object_given_code_le
end PurityCheck
