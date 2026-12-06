-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): uses of the bound that a computable map raises plain Kolmogorov complexity by at most a constant: the complexity per bit of a computable chain of strings and the bound over any `Primcodable` carrier; and, through the library's `not_computable_unbounded_lowerBound` instead, the absence of a computable unbounded valuation below Kolmogorov complexity. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.BrudnoBridge
import ZeroParadox.Valuation.KolmogorovValuation
import ZeroParadox.Valuation.TreeNotForced
import KolmogorovMathlib.Complexity.Properties
import KolmogorovMathlib.Complexity.NatComplexity
import KolmogorovMathlib.Complexity.Uncomputability
import KolmogorovMathlib.Foundation.NatEncoding
import Mathlib.Tactic

/-!
# Computable maps and Kolmogorov complexity: uses of the invariance bound

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Corollaries of SUV Theorems 3 and 6, no novelty claimed. Long form, controls and prior art:
`ZeroParadox/Valuation/KolmogorovComputableBounds.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Kolmogorov MeasureTheory Filter

/-! ### § I. Complexity per bit along a computable chain of strings -/

/-- `Statement:` for a computable `g : ℕ → BitString` (a hypothesis) with `n ≤ |g n|` and an optimal
`U`, `(plainK U (g n)).toNat / |g n|` does not tend to `1`. -/
theorem computable_chain_ratio_not_one (U : Map) (hU : isOptimalConditional U)
    (g : ℕ → BitString) (hg : Computable g) (hlen : ∀ n, n ≤ (g n).length) :
    ¬ Tendsto (fun n : ℕ => ((plainK U (g n)).toNat : ℝ) / (g n).length) atTop (nhds 1) := by
  intro ht
  obtain ⟨c, hc⟩ := plainK_code_le_plainKNat g hg U hU
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  have hev : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) < ((plainK U (g N)).toNat : ℝ) / (g N).length :=
    ht.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  set m := N0 + c + c0 + 8 with hm
  set k := 2 * m with hk
  have hlb : ∀ j, (Nat.bits (2 ^ j)).length = j + 1 := fun j => by
    rw [Nat.size_eq_bits_len, Nat.size_pow]
  have hub : plainK U (g (2 ^ k)) ≤ ((k + 1 + c0 + c : ℕ) : ℕ∞) := by
    calc plainK U (g (2 ^ k)) ≤ plainKNat U (2 ^ k) + c := hc _
      _ ≤ (((Nat.bits (2 ^ k)).length : ℕ∞) + c0) + c := by gcongr; exact hc0 _
      _ = ((k + 1 + c0 + c : ℕ) : ℕ∞) := by rw [hlb]; push_cast; rfl
  have hfin : (plainK U (g (2 ^ k))).toNat ≤ k + 1 + c0 + c :=
    (ENat.toNat_le_toNat hub (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  have hmm : m < 2 ^ m := Nat.lt_two_pow_self
  have hsq : 2 ^ k = 2 ^ m * 2 ^ m := by rw [hk, two_mul, pow_add]
  have hbig : 2 * (k + 1 + c0 + c) < 2 ^ k := by
    rw [hsq]
    have h1 : m * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hmm.le hmm.le
    have h2 : 2 * (k + 1 + c0 + c) < m * m := by rw [hk]; nlinarith
    omega
  have hkpos : k < 2 ^ k := Nat.lt_two_pow_self
  have hN : N0 ≤ 2 ^ k := by omega
  have hlt := hN0 _ hN
  have hL : 2 ^ k ≤ (g (2 ^ k)).length := hlen _
  have hpos : (0 : ℝ) < ((g (2 ^ k)).length : ℝ) := by
    have : 0 < 2 ^ k := by positivity
    exact_mod_cast lt_of_lt_of_le this hL
  rw [lt_div_iff₀ hpos] at hlt
  have h3 : ((plainK U (g (2 ^ k))).toNat : ℝ) ≤ (k + 1 + c0 + c : ℕ) := by exact_mod_cast hfin
  have h4 : ((2 * (k + 1 + c0 + c) : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hbig
  have h5 : ((2 ^ k : ℕ) : ℝ) ≤ ((g (2 ^ k)).length : ℝ) := by exact_mod_cast hL
  push_cast at h3 h4 h5 hlt
  linarith

/-- `Statement:` for an optimal `U`, `(plainK U (Nat.bits (2 ^ n))).toNat / |Nat.bits (2 ^ n)|`
does not tend to `1`. -/
theorem two_pow_ratio_not_one (U : Map) (hU : isOptimalConditional U) :
    ¬ Tendsto (fun n : ℕ => ((plainK U (Nat.bits (2 ^ n))).toNat : ℝ) / (Nat.bits (2 ^ n)).length)
      atTop (nhds 1) := by
  refine computable_chain_ratio_not_one U hU (fun n => Nat.bits (2 ^ n)) ?_ ?_
  · exact natBits_computable.comp
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id).to_comp
  · intro n
    rw [Nat.size_eq_bits_len, Nat.size_pow]; omega

/-- `Statement:` for an optimal `U` and a `MLRandom` tape `w` of the fair coin, the ratio for
`n ↦ cantorPrefix w n` tends to `1` and that map is not computable. -/
theorem MLRandom_prefix_not_computable (U : Map) (hU : isOptimalConditional U)
    {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) :
    Tendsto (fun n : ℕ => ((plainK U (_root_.cantorPrefix w n)).toNat : ℝ) /
        (_root_.cantorPrefix w n).length) atTop (nhds 1) ∧
      ¬ Computable (fun n : ℕ => _root_.cantorPrefix w n) := by
  have hl : ∀ n, (_root_.cantorPrefix w n).length = n := fun n => by simp [_root_.cantorPrefix]
  have ht : Tendsto (fun n : ℕ => ((plainK U (_root_.cantorPrefix w n)).toNat : ℝ) /
      (_root_.cantorPrefix w n).length) atTop (nhds 1) := by
    simpa only [hl] using brudno_fair_of_MLRandom U hU hw
  exact ⟨ht, fun hc => computable_chain_ratio_not_one U hU _ hc (fun n => (hl n).ge) ht⟩

/-! ### § II. The bound over a `Primcodable` carrier -/

/-- `Statement:` for a `Primcodable` carrier, a computable `g : α → BitString` (a hypothesis) and an
optimal `U`, some `c` has `plainK U (g a) ≤ plainKNat U (encode a) + c` for all `a`. -/
theorem plainK_code_le_encode {α : Type*} [Primcodable α] (g : α → BitString) (hg : Computable g)
    (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ a : α, plainK U (g a) ≤ plainKNat U (Encodable.encode a) + (c : ℕ∞) := by
  let f : BitString → BitString := fun s =>
    Option.casesOn (Encodable.decode (α := α) (decodeBits s)) [] (fun a => g a)
  have hf : Computable f :=
    Computable.option_casesOn (Computable.decode.comp decodeBits_computable)
      (Computable.const []) (hg.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := plainK_map_le U hU f hf
  refine ⟨c, fun a => ?_⟩
  have := hc (Nat.bits (Encodable.encode a))
  simpa [f, plainKNat, decodeBits_natBits, Encodable.encodek] using this

/-- `Statement:` for an `Encodable` carrier, an injective `e : ℕ → α` with `g (e k) = v` for all `k`
and an optimal `U`, no `c` has `plainKNat U (encode a) ≤ plainK U (g a) + c` for all `a`. -/
theorem not_encode_le_code_of_injective {α : Type*} [Encodable α] (g : α → BitString)
    (e : ℕ → α) (he : Function.Injective e) (v : BitString) (hv : ∀ k, g (e k) = v)
    (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ a : α, plainKNat U (Encodable.encode a) ≤ plainK U (g a) + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  have hinj : Function.Injective (fun k : ℕ => Nat.bits (Encodable.encode (e k))) :=
    natBits_injective.comp (Encodable.encode_injective.comp he)
  obtain ⟨k, hk⟩ := exists_complex_injective hinj U (programLength v + c0 + c)
  have h1 := hc (e k)
  rw [hv] at h1
  have hle : plainK U (Nat.bits (Encodable.encode (e k))) ≤
      ((programLength v + c0 + c : ℕ) : ℕ∞) :=
    calc plainK U (Nat.bits (Encodable.encode (e k))) = plainKNat U (Encodable.encode (e k)) := rfl
      _ ≤ plainK U v + c := h1
      _ ≤ ((programLength v : ℕ∞) + c0) + c := by gcongr; exact hc0 _
      _ = ((programLength v + c0 + c : ℕ) : ℕ∞) := by push_cast; rfl
  exact (not_le.2 hk) hle

/-- `Statement:` `Comb ≃ Option (ℕ ⊕ ℕ)`: `⊥` of `Comb` to `none`, `atom k` to `some (inl k)`,
`mem n` to `some (inr n)`. -/
def combEquiv : Comb ≃ Option (ℕ ⊕ ℕ) where
  toFun
    | .bot => none
    | .atom k => some (.inl k)
    | .mem n => some (.inr n)
  invFun
    | none => .bot
    | some (.inl k) => .atom k
    | some (.inr n) => .mem n
  left_inv x := by cases x <;> rfl
  right_inv o := by rcases o with _ | k | n <;> rfl

/-- `Statement:` the `Primcodable` structure on `Comb` transported along `combEquiv`. -/
instance combPrimcodable : Primcodable Comb := Primcodable.ofEquiv _ combEquiv

/-- `Statement:` `x ↦ encENat (combCx x)` is computable. -/
theorem combCx_code_computable : Computable (fun x : Comb => encENat (combCx x)) := by
  let h : Option (ℕ ⊕ ℕ) → BitString := fun o =>
    Option.casesOn o [false] (fun s => Sum.casesOn s (fun _ => [true]) (fun n => true :: Nat.bits n))
  have hh : Computable h := by
    refine Computable.option_casesOn Computable.id (Computable.const [false]) ?_
    refine Computable₂.mk ?_
    exact Computable.sumCasesOn Computable.snd (Computable.const [true]).to₂
      ((Computable.list_cons.comp (Computable.const true)
        (natBits_computable.comp Computable.snd))).to₂
  have he : Computable (combEquiv : Comb → Option (ℕ ⊕ ℕ)) := Primrec.of_equiv.to_comp
  refine (hh.comp he).of_eq ?_
  intro x
  rcases x with _ | k | n
  · simp [h, combEquiv, combCx, encENat]
  · simp [h, combEquiv, combCx, encENat]
  · simp [h, combEquiv, combCx, encENat]

/-- `Statement:` for an optimal `U`, some `c` has
`plainK U (encENat (combCx x)) ≤ plainKNat U (encode x) + c` for all `x : Comb`, and no `c` has the
reverse bound for all `x`. -/
theorem comb_kolmogorov_one_way (U : Map) (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ x : Comb,
      plainK U (encENat (combCx x)) ≤ plainKNat U (Encodable.encode x) + (c : ℕ∞)) ∧
    ¬ ∃ c : ℕ, ∀ x : Comb,
      plainKNat U (Encodable.encode x) ≤ plainK U (encENat (combCx x)) + (c : ℕ∞) :=
  ⟨plainK_code_le_encode _ combCx_code_computable U hU,
   not_encode_le_code_of_injective _ Comb.atom (fun _ _ h => by cases h; rfl) (encENat 0)
     (fun _ => rfl) U hU⟩

/-- `Statement:` CONTROL, `combFloor.cx` is `combCx` (an `InfinitudeFloor Comb`). -/
example : combFloor.cx = combCx := rfl

/-- `Statement:` CONTROL, at `α = ℕ` with the injective computable `g = Nat.bits` the reverse bound
holds with `c = 0`: the constant fibre `hv` is load-bearing in `not_encode_le_code_of_injective`. -/
example (U : Map) : ∃ c : ℕ, ∀ a : ℕ,
    plainKNat U (Encodable.encode a) ≤ plainK U (Nat.bits a) + (c : ℕ∞) :=
  ⟨0, fun a => by simp [plainKNat]⟩

/-- `Statement:` CONTROL, at `α = ℕ` some `g : ℕ → BitString` (choice-built, not computable) breaks
the bound of `plainK_code_le_encode`, so its computability hypothesis cannot be dropped. -/
example (U : Map) (hU : isOptimalConditional U) : ∃ g : ℕ → BitString,
    ¬ ∃ c : ℕ, ∀ a : ℕ, plainK U (g a) ≤ plainKNat U (Encodable.encode a) + (c : ℕ∞) := by
  simpa using exists_code_not_le_plainKNat U hU

/-! ### § III. A computable `InfinitudeFloor ℕ` valuation is not below Kolmogorov complexity -/

/-- `Statement:` for an `InfinitudeFloor ℕ`, every `M` has some `n` with `M < (cx n).toNat`. -/
theorem cx_toNat_unbounded (I : InfinitudeFloor ℕ) : ∀ M : ℕ, ∃ n, M < (I.cx n).toNat := by
  have hfin : ∀ k, I.cx (I.member k) = ((I.cx (I.member k)).toNat : ℕ∞) := fun k =>
    (ENat.natCast_toNat (member_cx_lt_top (I := I) k).ne).symm
  have hsm : StrictMono (fun k => (I.cx (I.member k)).toNat) := by
    intro a b hab
    have h : I.cx (I.member a) < I.cx (I.member b) := I.cx_member_strictMono hab
    show (I.cx (I.member a)).toNat < (I.cx (I.member b)).toNat
    rw [hfin a, hfin b] at h
    exact_mod_cast h
  intro M
  exact ⟨I.member (M + 1), lt_of_lt_of_le (Nat.lt_succ_self M) (hsm.id_le (M + 1))⟩

/-- `Statement:` for an `InfinitudeFloor ℕ` with `n ↦ (cx n).toNat` computable (a hypothesis) and an
optimal `U`, no `c` has `(cx n).toNat ≤ plainKNat U n + c` for all `n`. -/
theorem not_cx_le_plainKNat (I : InfinitudeFloor ℕ) (hcx : Computable fun n => (I.cx n).toNat)
    (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, ((I.cx n).toNat : ℕ∞) ≤ plainKNat U n + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  apply not_computable_unbounded_lowerBound U hU
  refine ⟨fun n => (I.cx n).toNat - c, ?_, ?_, ?_⟩
  · exact (Primrec.nat_sub.to_comp.comp hcx (Computable.const c))
  · intro n
    have h := hc n
    rcases eq_or_ne (plainKNat U n) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · lift plainKNat U n to ℕ using htop with k hk
      have : (I.cx n).toNat ≤ k + c := by exact_mod_cast h
      exact_mod_cast (by omega : (I.cx n).toNat - c ≤ k)
  · intro M
    obtain ⟨n, hn⟩ := cx_toNat_unbounded I (M + c)
    exact ⟨n, show M < (I.cx n).toNat - c by omega⟩

/-- `Statement:` for an optimal `U`, no `c` has `(v2 n).toNat ≤ plainKNat U n + c` for all `n`. -/
theorem v2_not_le_plainKNat (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, ((v2 n).toNat : ℕ∞) ≤ plainKNat U n + (c : ℕ∞) := by
  refine not_cx_le_plainKNat natV2InfinitudeFloor (v2nat_diag_computable.of_eq fun n => ?_) U hU
  show v2nat n n = (v2 n).toNat
  by_cases h : n = 0
  · subst h; simp [v2, v2nat]
  · simp [v2, h]

/-- `Statement:` CONTROL, the constant map `_ ↦ 0` is computable and satisfies the bound with
`c = 0`, and no `InfinitudeFloor ℕ` has `(cx n).toNat = 0` for all `n`. -/
example (U : Map) : Computable (fun _ : ℕ => (0 : ℕ)) ∧
    (∃ c : ℕ, ∀ n : ℕ, (((0 : ℕ) : ℕ∞)) ≤ plainKNat U n + (c : ℕ∞)) ∧
    ¬ ∃ I : InfinitudeFloor ℕ, ∀ n, (I.cx n).toNat = 0 :=
  ⟨Computable.const 0, ⟨0, fun _ => by simp⟩, fun ⟨I, hI⟩ => by
    obtain ⟨n, hn⟩ := cx_toNat_unbounded I 0
    rw [hI n] at hn
    exact lt_irrefl 0 hn⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms computable_chain_ratio_not_one
#print axioms two_pow_ratio_not_one
#print axioms MLRandom_prefix_not_computable
#print axioms plainK_code_le_encode
#print axioms not_encode_le_code_of_injective
#print axioms combEquiv
#print axioms combPrimcodable
#print axioms combCx_code_computable
#print axioms comb_kolmogorov_one_way
#print axioms cx_toNat_unbounded
#print axioms not_cx_le_plainKNat
#print axioms v2_not_le_plainKNat
end PurityCheck
