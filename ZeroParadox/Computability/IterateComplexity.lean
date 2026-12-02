-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): conditional Kolmogorov complexity of the `n`-th iterate of a computable step given its start, bounded by the complexity of `n`; and the four pole corners acting letterwise on bit strings, where the bound back holds exactly for the two bijective corners. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Valuation.KolmogorovValuation
import ZeroParadox.Valuation.PoleCorners
import KolmogorovMathlib.Complexity.Properties
import KolmogorovMathlib.Complexity.Incompressibility
import KolmogorovMathlib.Complexity.NatComplexity
import KolmogorovMathlib.Foundation.NatEncoding
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-!
# Iterates add at most the information of their step count; the pole corners on bit strings

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

Computability of every step is a hypothesis. Long form, controls and prior art:
`ZeroParadox/Computability/IterateComplexity.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Kolmogorov

/-! ### § I. The iterate bound -/

/-- `Statement:` for a computable `f : σ → σ`, `(n, y) ↦ f^[n] y` is computable. -/
theorem computable_iterate {σ : Type*} [Primcodable σ] {f : σ → σ} (hf : Computable f) :
    Computable₂ (fun (n : ℕ) (y : σ) => f^[n] y) := by
  have h : Computable (fun p : ℕ × σ =>
      Nat.rec (motive := fun _ => σ) p.2 (fun _ IH => f IH) p.1) :=
    Computable.nat_rec Computable.fst Computable.snd (hf.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨n, y⟩ := p
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

/-- `Statement:` the map running `U` on `(p, [])`, reading the output `m` as the step count
`decodeBits m`, and returning that iterate of `f` from the condition `y`. -/
def iterateDecomp (U : Map) (f : BitString → BitString) : Map :=
  fun q => (U (q.1, [])).map (fun m => f^[decodeBits m] q.2)

/-- `Statement:` if `U` is partial recursive and `f` computable, `iterateDecomp U f` is partial
recursive. -/
theorem iterateDecomp_isDecompressor (U : Map) (hU : isDecompressor U) (f : BitString → BitString)
    (hf : Computable f) : isDecompressor (iterateDecomp U f) := by
  have hg : Computable₂ (fun (q : BitString × BitString) (m : BitString) => f^[decodeBits m] q.2) :=
    ((computable_iterate hf).comp (decodeBits_computable.comp Computable.snd)
      (Computable.snd.comp Computable.fst)).to₂
  exact Partrec.map (hU.comp (Computable.pair Computable.fst (Computable.const []))) hg

/-- `Statement:` for an optimal `U` and a computable `f : BitString → BitString` (a hypothesis), some
`c` has `condK U (f^[n] x) x ≤ plainKNat U n + c` for all `n` and `x`. -/
theorem condK_iterate_le (U : Map) (hU : isOptimalConditional U) (f : BitString → BitString)
    (hf : Computable f) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : BitString), condK U (f^[n] x) x ≤ plainKNat U n + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := hU.2 (iterateDecomp U f) (iterateDecomp_isDecompressor U hU.1 f hf)
  refine ⟨c, fun n x => (hc _ x).trans ?_⟩
  gcongr
  unfold plainKNat plainK condK
  apply sInf_le_sInf
  rintro l ⟨p, hp, rfl⟩
  refine ⟨p, ?_, rfl⟩
  have := Part.mem_map (fun m => f^[decodeBits m] x) hp
  simp only [decodeBits_natBits] at this
  exact this

/-- `Statement:` for a carrier `α` coded by computable `enc : α → BitString` with computable left
inverse `dec` (hypotheses), a computable `f : α → α` and an optimal `U`, some `c` has
`condK U (enc (f^[n] x)) (enc x) ≤ plainKNat U n + c` for all `n` and `x`. -/
theorem condK_iterate_le_of_code {α : Type*} [Primcodable α] (enc : α → BitString)
    (dec : BitString → α) (henc : Computable enc) (hdec : Computable dec)
    (hde : ∀ a, dec (enc a) = a) (f : α → α) (hf : Computable f) (U : Map)
    (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : α), condK U (enc (f^[n] x)) (enc x) ≤ plainKNat U n + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_iterate_le U hU (fun w => enc (f (dec w))) (henc.comp (hf.comp hdec))
  have key : ∀ (m : ℕ) (y : α), (fun w => enc (f (dec w)))^[m] (enc y) = enc (f^[m] y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      simp [hde]
  exact ⟨c, fun n x => by rw [← key]; exact hc n (enc x)⟩

/-- `Statement:` for every inhabited `Primcodable` carrier `α`, a computable `f : α → α` and an
optimal `U`, some `c` has `condK U (Nat.bits (encode (f^[n] x))) (Nat.bits (encode x)) ≤
plainKNat U n + c` for all `n` and `x`: `condK_iterate_le_of_code` at `enc := Nat.bits ∘ encode`
with the left inverse `s ↦ (decode (decodeBits s)).getD default`. -/
example {α : Type*} [Primcodable α] [Inhabited α] (f : α → α) (hf : Computable f) (U : Map)
    (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : α),
      condK U (Nat.bits (Encodable.encode (f^[n] x))) (Nat.bits (Encodable.encode x))
        ≤ plainKNat U n + (c : ℕ∞) :=
  condK_iterate_le_of_code (fun a => Nat.bits (Encodable.encode a))
    (fun s => (Encodable.decode (α := α) (decodeBits s)).getD default)
    (natBits_computable.comp Computable.encode)
    (Computable.option_getD (Computable.decode.comp decodeBits_computable)
      (Computable.const default))
    (fun a => by simp [decodeBits_natBits, Encodable.encodek]) f hf U hU

/-- `Statement:` the same bound on every `Primcodable` carrier `α`, with no inhabitant assumed: on a
nonempty carrier the left inverse uses an inhabitant as its default, and on an empty one the bound
holds vacuously. -/
example {α : Type*} [Primcodable α] (f : α → α) (hf : Computable f) (U : Map)
    (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : α),
      condK U (Nat.bits (Encodable.encode (f^[n] x))) (Nat.bits (Encodable.encode x))
        ≤ plainKNat U n + (c : ℕ∞) := by
  by_cases h : Nonempty α
  · obtain ⟨a⟩ := h
    exact condK_iterate_le_of_code (fun a => Nat.bits (Encodable.encode a))
      (fun s => (Encodable.decode (α := α) (decodeBits s)).getD a)
      (natBits_computable.comp Computable.encode)
      (Computable.option_getD (Computable.decode.comp decodeBits_computable)
        (Computable.const a))
      (fun a => by simp [decodeBits_natBits, Encodable.encodek]) f hf U hU
  · exact ⟨0, fun _ x => (h ⟨x⟩).elim⟩

/-! ### § II. Step count against the bound; controls -/

/-- `Statement:` for an optimal `U` and a computable `f`, some `c` has
`condK U (f^[n] x) x ≤ Nat.size n + c` for all `n` and `x` (`Nat.size n`, the binary length of `n`). -/
theorem condK_iterate_le_size (U : Map) (hU : isOptimalConditional U) (f : BitString → BitString)
    (hf : Computable f) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : BitString), condK U (f^[n] x) x ≤ (Nat.size n : ℕ∞) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_iterate_le U hU f hf
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  refine ⟨c + c0, fun n x => (hc n x).trans ?_⟩
  have h1 : plainKNat U n ≤ (Nat.size n : ℕ∞) + c0 := by
    show plainK U (Nat.bits n) ≤ _
    simpa [Nat.size_eq_bits_len] using hc0 (Nat.bits n)
  calc plainKNat U n + c ≤ ((Nat.size n : ℕ∞) + c0) + c := by gcongr
    _ = (Nat.size n : ℕ∞) + ((c + c0 : ℕ) : ℕ∞) := by push_cast; ring

/-- `Statement:` for every `C : ℕ` some `n` has `Nat.size n + C < n`. -/
theorem exists_size_add_lt (C : ℕ) : ∃ n : ℕ, Nat.size n + C < n := by
  refine ⟨2 ^ (C + 3), ?_⟩
  rw [Nat.size_pow]
  have h1 : C < 2 ^ C := Nat.lt_two_pow_self
  have h2 : 2 ^ (C + 3) = 8 * 2 ^ C := by ring
  omega

/-- `Statement:` for an optimal `U` and a computable `f`, for every margin `C` some step count `n` has
`condK U (f^[n] x) x + C ≤ n` for every start `x`. -/
theorem condK_iterate_add_le_steps (U : Map) (hU : isOptimalConditional U)
    (f : BitString → BitString) (hf : Computable f) :
    ∀ C : ℕ, ∃ n : ℕ, ∀ x : BitString, condK U (f^[n] x) x + (C : ℕ∞) ≤ (n : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_iterate_le_size U hU f hf
  intro C
  obtain ⟨n, hn⟩ := exists_size_add_lt (c + C)
  refine ⟨n, fun x => ?_⟩
  have hx := hc n x
  calc condK U (f^[n] x) x + C ≤ ((Nat.size n : ℕ∞) + c) + C := by gcongr
    _ =((Nat.size n + c + C : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ n := by exact_mod_cast (by omega : Nat.size n + c + C ≤ n)

/-- `Statement:` for the successor on ℕ coded by `Nat.bits`, from `0`, the conditional complexity of
the `n`-th iterate given the start equals `plainKNat U n`, for every `U`. -/
theorem condK_succ_iterate_zero (U : Map) (n : ℕ) :
    condK U (Nat.bits (Nat.succ^[n] 0)) (Nat.bits 0) = plainKNat U n := by
  have h : Nat.succ^[n] 0 = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  rw [h, natBits_zero]
  rfl

/-- `Statement:` CONTROL, for every `U : Map` no `c` has
`condK U (Nat.bits (Nat.succ^[n] x)) (Nat.bits x) ≤ c` for all `n` and `x`. -/
theorem not_condK_succ_iterate_bounded (U : Map) :
    ¬ ∃ c : ℕ, ∀ n x : ℕ, condK U (Nat.bits (Nat.succ^[n] x)) (Nat.bits x) ≤ (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := exists_plainKNat_gt U c
  have h := hc n 0
  rw [condK_succ_iterate_zero] at h
  exact (not_le.2 hn) h

/-- `Statement:` CONTROL, for an optimal `U` some `f : BitString → BitString` has no `c` with
`condK U (f^[n] x) x ≤ plainKNat U n + c` for all `n` and `x`. -/
theorem exists_step_not_condK_iterate_le (U : Map) (hU : isOptimalConditional U) :
    ∃ f : BitString → BitString,
      ¬ ∃ c : ℕ, ∀ (n : ℕ) (x : BitString), condK U (f^[n] x) x ≤ plainKNat U n + (c : ℕ∞) := by
  refine ⟨fun x => (exists_incompressible_string U x x.length).choose, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  let x : BitString := List.replicate (c0 + c + 2) false
  have hlo := (exists_incompressible_string U x x.length).choose_spec.2
  have hhi := hc 1 x
  simp only [Function.iterate_one] at hhi
  have h1 : plainKNat U 1 ≤ ((1 + c0 : ℕ) : ℕ∞) :=
    calc plainKNat U 1 ≤ ((Nat.bits 1).length : ℕ∞) + c0 := hc0 _
      _ ≤ ((1 : ℕ) : ℕ∞) + c0 := by gcongr; exact_mod_cast length_natBits_le 1
      _ = ((1 + c0 : ℕ) : ℕ∞) := by push_cast; rfl
  have hle : ((x.length : ℕ) : ℕ∞) ≤ ((1 + c0 + c : ℕ) : ℕ∞) :=
    calc ((x.length : ℕ) : ℕ∞) ≤ condK U (exists_incompressible_string U x x.length).choose x := hlo
      _ ≤ plainKNat U 1 + c := hhi
      _ ≤ ((1 + c0 : ℕ) : ℕ∞) + c := by gcongr
      _ = ((1 + c0 + c : ℕ) : ℕ∞) := by push_cast; rfl
  have h2 := ENat.natCast_le_natCast.mp hle
  simp only [x, List.length_replicate] at h2
  omega

/-- `Statement:` CONTROL, the step of `exists_step_not_condK_iterate_le` is not computable, so the
computability hypothesis of `condK_iterate_le` cannot be dropped. -/
example (U : Map) (hU : isOptimalConditional U) :
    ∃ f : BitString → BitString, ¬ Computable f ∧
      ¬ ∃ c : ℕ, ∀ (n : ℕ) (x : BitString), condK U (f^[n] x) x ≤ plainKNat U n + (c : ℕ∞) := by
  obtain ⟨f, hf⟩ := exists_step_not_condK_iterate_le U hU
  exact ⟨f, fun hc => hf (condK_iterate_le U hU f hc), hf⟩

/-- `Statement:` the successor on ℕ coded by `Nat.bits` is an instance of `condK_iterate_le_of_code`,
and from `0` the bound is met with equality, `condK_succ_iterate_zero`. -/
example (U : Map) (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ (n x : ℕ),
      condK U (Nat.bits (Nat.succ^[n] x)) (Nat.bits x) ≤ plainKNat U n + (c : ℕ∞)) ∧
    ∀ n : ℕ, condK U (Nat.bits (Nat.succ^[n] 0)) (Nat.bits 0) = plainKNat U n :=
  ⟨condK_iterate_le_of_code Nat.bits decodeBits natBits_computable decodeBits_computable
    decodeBits_natBits Nat.succ Computable.succ U hU, condK_succ_iterate_zero U⟩

/-! ### § III. Both bounds under a computable left inverse -/

/-- `Statement:` for computable `g : ℕ → BitString` and `h : BitString → ℕ` with `h (g n) = n`
(hypotheses) and an optimal `U`, some `c` has, for all `n`, `plainK U (g n) ≤ plainKNat U n + c` and
`plainKNat U n ≤ plainK U (g n) + c`. -/
theorem plainK_code_within_const_of_leftInverse (g : ℕ → BitString) (hg : Computable g)
    (h : BitString → ℕ) (hh : Computable h) (hgh : ∀ n, h (g n) = n) (U : Map)
    (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, plainK U (g n) ≤ plainKNat U n + (c : ℕ∞) ∧
      plainKNat U n ≤ plainK U (g n) + (c : ℕ∞) := by
  obtain ⟨c1, h1⟩ := plainK_code_le_plainKNat g hg U hU
  obtain ⟨c2, h2⟩ := plainK_map_le U hU (fun w => Nat.bits (h w)) (natBits_computable.comp hh)
  refine ⟨max c1 c2, fun n => ⟨(h1 n).trans (by gcongr; exact_mod_cast le_max_left c1 c2), ?_⟩⟩
  have h3 := h2 (g n)
  simp only [hgh] at h3
  exact h3.trans (by gcongr; exact_mod_cast le_max_right c1 c2)

/-- `Statement:` for a computable `g : ℕ → BitString` and an optimal `U`: the bound from `n` to `g n`
holds; under any computable left inverse of `g` the bound back holds; on any infinite fibre of `g` the
bound back fails. -/
theorem code_bridge_cases (g : ℕ → BitString) (hg : Computable g) (U : Map)
    (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ n, plainK U (g n) ≤ plainKNat U n + (c : ℕ∞)) ∧
    (∀ h : BitString → ℕ, Computable h → (∀ n, h (g n) = n) →
      ∃ c : ℕ, ∀ n, plainKNat U n ≤ plainK U (g n) + (c : ℕ∞)) ∧
    (∀ v : BitString, (g ⁻¹' {v}).Infinite →
      ¬ ∃ c : ℕ, ∀ n, plainKNat U n ≤ plainK U (g n) + (c : ℕ∞)) := by
  refine ⟨plainK_code_le_plainKNat g hg U hU, fun h hh hgh => ?_,
    fun v hv => not_plainKNat_le_plainK_code g v hv U hU⟩
  obtain ⟨c, hc⟩ := plainK_code_within_const_of_leftInverse g hg h hh hgh U hU
  exact ⟨c, fun n => (hc n).2⟩

/-- `Statement:` the two branches of `code_bridge_cases`: `Nat.bits` (left inverse `decodeBits`) has
the bound back; the constant map `_ ↦ []` (one infinite fibre) does not. -/
example (U : Map) (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ n, plainKNat U n ≤ plainK U (Nat.bits n) + (c : ℕ∞)) ∧
    ¬ ∃ c : ℕ, ∀ n, plainKNat U n ≤ plainK U ((fun _ : ℕ => ([] : BitString)) n) + (c : ℕ∞) :=
  ⟨(code_bridge_cases Nat.bits natBits_computable U hU).2.1 decodeBits decodeBits_computable
      decodeBits_natBits,
    (code_bridge_cases (fun _ => []) (Computable.const _) U hU).2.2 []
      (by simpa using Set.infinite_univ)⟩

/-- `Statement:` CONTROL, the left-inverse branch of `code_bridge_cases` where the bound back is not
definitional: for an optimal `U`, `g n = List.replicate n false` with left inverse `List.length` gives
some `c` with `plainKNat U n ≤ plainK U (List.replicate n false) + c` for all `n`. -/
example (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n, plainKNat U n ≤ plainK U (List.replicate n false) + (c : ℕ∞) :=
  (code_bridge_cases (fun n => List.replicate n false)
      ((Primrec.list_map (f := List.range) (g := fun _ _ => false) Primrec.list_range
        (Primrec.const false)).to_comp.of_eq (fun n => by simp [List.map_const']))
      U hU).2.1 List.length Primrec.list_length.to_comp (fun n => List.length_replicate)

/-! ### § IV. The four pole corners on bit strings -/

/-- `Statement:` `zero ↦ false`, `infty ↦ true`. -/
def poleBit : Pole → Bool
  | .zero => false
  | .infty => true

/-- `Statement:` `false ↦ zero`, `true ↦ infty`. -/
def bitPole : Bool → Pole
  | false => .zero
  | true => .infty

/-- `Statement:` `f : Pole → Pole` applied letterwise to a bit string, reading `false` as `zero` and
`true` as `infty`. -/
def cornerWord (f : Pole → Pole) : BitString → BitString :=
  List.map (fun b => poleBit (f (bitPole b)))

/-- `Statement:` `cornerWord f` is computable, for every `f : Pole → Pole`. -/
theorem cornerWord_computable (f : Pole → Pole) : Computable (cornerWord f) := by
  exact (Primrec.list_map (f := fun w : BitString => w) (g := fun _ b => poleBit (f (bitPole b)))
    Primrec.id ((Primrec.dom_bool (fun b => poleBit (f (bitPole b)))).comp Primrec.snd).to₂).to_comp

/-- `Statement:` `cornerWord Pole.cornerId w = w`. -/
theorem cornerWord_cornerId (w : BitString) : cornerWord Pole.cornerId w = w := by
  have h : (fun b => poleBit (Pole.cornerId (bitPole b))) = id := funext fun b => by cases b <;> rfl
  unfold cornerWord
  rw [h, List.map_id]

/-- `Statement:` `cornerWord Pole.swap (cornerWord Pole.swap w) = w`. -/
theorem cornerWord_swap_swap (w : BitString) :
    cornerWord Pole.swap (cornerWord Pole.swap w) = w := by
  have h : (fun b => poleBit (Pole.swap (bitPole b))) ∘ (fun b => poleBit (Pole.swap (bitPole b))) =
      id := funext fun b => by cases b <;> rfl
  unfold cornerWord
  rw [List.map_map, h, List.map_id]

/-- `Statement:` `cornerWord Pole.cornerZero w = List.replicate w.length false`. -/
theorem cornerWord_cornerZero (w : BitString) :
    cornerWord Pole.cornerZero w = List.replicate w.length false := by
  have h : (fun b => poleBit (Pole.cornerZero (bitPole b))) = fun _ => false := funext fun _ => rfl
  unfold cornerWord
  rw [h, List.map_const']

/-- `Statement:` `cornerWord Pole.cornerInfty w = List.replicate w.length true`. -/
theorem cornerWord_cornerInfty (w : BitString) :
    cornerWord Pole.cornerInfty w = List.replicate w.length true := by
  have h : (fun b => poleBit (Pole.cornerInfty (bitPole b))) = fun _ => true := funext fun _ => rfl
  unfold cornerWord
  rw [h, List.map_const']

/-- `Statement:` for an optimal `U` and `b : Bool`, no `c` has
`plainK U w ≤ plainK U (List.replicate w.length b) + c` for all `w`. -/
theorem not_plainK_le_plainK_replicate (b : Bool) (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ w : BitString, plainK U w ≤ plainK U (List.replicate w.length b) + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  have hrepN : Computable (fun n : ℕ => List.replicate n b) :=
    (Primrec.list_map (f := List.range) (g := fun _ _ => b) Primrec.list_range
      (Primrec.const b)).to_comp.of_eq (fun n => by simp [List.map_const'])
  have hrep : Computable (fun w : BitString => List.replicate (2 ^ decodeBits w) b) :=
    hrepN.comp (Computable.pow2.comp decodeBits_computable)
  obtain ⟨c1, hc1⟩ := plainKNat_invariance U hU (fun k => List.replicate (2 ^ k) b)
    (fun w => List.replicate (2 ^ decodeBits w) b) hrep (fun n => by simp [decodeBits_natBits])
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  obtain ⟨w, hwlen, hwK⟩ := exists_incompressible_string U [] (2 ^ (c + c0 + c1 + 1))
  have hk : plainKNat U (c + c0 + c1 + 1) ≤ ((c + c0 + c1 + 1 + c0 : ℕ) : ℕ∞) :=
    calc plainKNat U (c + c0 + c1 + 1) ≤ ((Nat.bits (c + c0 + c1 + 1)).length : ℕ∞) + c0 := hc0 _
      _ ≤ ((c + c0 + c1 + 1 : ℕ) : ℕ∞) + c0 := by gcongr; exact_mod_cast length_natBits_le _
      _ = _ := by push_cast; rfl
  have hle : ((2 ^ (c + c0 + c1 + 1) : ℕ) : ℕ∞) ≤ ((c + c0 + c1 + 1 + c0 + c1 + c : ℕ) : ℕ∞) :=
    calc ((2 ^ (c + c0 + c1 + 1) : ℕ) : ℕ∞) ≤ plainK U w := hwK
      _ ≤ plainK U (List.replicate w.length b) + c := hc w
      _ = plainK U (List.replicate (2 ^ (c + c0 + c1 + 1)) b) + c := by rw [hwlen]
      _ ≤ (plainKNat U (c + c0 + c1 + 1) + c1) + c := by gcongr; exact hc1 _
      _ ≤ (((c + c0 + c1 + 1 + c0 : ℕ) : ℕ∞) + c1) + c := by gcongr
      _ = _ := by push_cast; rfl
  have h := ENat.natCast_le_natCast.mp hle
  have h2 : c + c0 + c1 < 2 ^ (c + c0 + c1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (c + c0 + c1 + 1) = 2 * 2 ^ (c + c0 + c1) := by ring
  omega

/-- `Statement:` for every `f : Pole → Pole` and an optimal `U`: some `c` has
`plainK U (cornerWord f w) ≤ plainK U w + c` for all `w`; and some `c` has
`plainK U w ≤ plainK U (cornerWord f w) + c` for all `w` iff `f` is bijective. -/
theorem pole_corner_kolmogorov (f : Pole → Pole) (U : Map) (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ w : BitString, plainK U (cornerWord f w) ≤ plainK U w + (c : ℕ∞)) ∧
    ((∃ c : ℕ, ∀ w : BitString, plainK U w ≤ plainK U (cornerWord f w) + (c : ℕ∞)) ↔
      Function.Bijective f) := by
  refine ⟨plainK_map_le U hU (cornerWord f) (cornerWord_computable f), ?_⟩
  rcases Pole.four_corners_exhaustive f with rfl | rfl | rfl | rfl
  · refine iff_of_false ?_ (fun hb => Pole.cornerZero_not_injective hb.1)
    simp_rw [cornerWord_cornerZero]
    exact not_plainK_le_plainK_replicate false U hU
  · refine iff_of_false ?_ (fun hb => Pole.cornerInfty_not_injective hb.1)
    simp_rw [cornerWord_cornerInfty]
    exact not_plainK_le_plainK_replicate true U hU
  · exact iff_of_true ⟨0, fun w => by rw [cornerWord_cornerId]; exact le_self_add⟩
      Pole.cornerId_bijective
  · refine iff_of_true ?_ Pole.swap_bijective
    obtain ⟨c, hc⟩ := plainK_map_le U hU (cornerWord Pole.swap) (cornerWord_computable _)
    exact ⟨c, fun w => by simpa [cornerWord_swap_swap] using hc (cornerWord Pole.swap w)⟩

/-- `Statement:` with `Pole.reversibility_split`: the bound back holds for `cornerWord Pole.cornerId`
and `cornerWord Pole.swap` and fails for `cornerWord Pole.cornerZero` and `cornerWord Pole.cornerInfty`. -/
example (U : Map) (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ w, plainK U w ≤ plainK U (cornerWord Pole.cornerId w) + (c : ℕ∞)) ∧
    (∃ c : ℕ, ∀ w, plainK U w ≤ plainK U (cornerWord Pole.swap w) + (c : ℕ∞)) ∧
    (¬ ∃ c : ℕ, ∀ w, plainK U w ≤ plainK U (cornerWord Pole.cornerZero w) + (c : ℕ∞)) ∧
    ¬ ∃ c : ℕ, ∀ w, plainK U w ≤ plainK U (cornerWord Pole.cornerInfty w) + (c : ℕ∞) :=
  ⟨(pole_corner_kolmogorov _ U hU).2.2 Pole.reversibility_split.1,
   (pole_corner_kolmogorov _ U hU).2.2 Pole.reversibility_split.2.1,
   fun h => Pole.reversibility_split.2.2.1 ((pole_corner_kolmogorov _ U hU).2.1 h).1,
   fun h => Pole.reversibility_split.2.2.2 ((pole_corner_kolmogorov _ U hU).2.1 h).1⟩

/-- `Statement:` CONTROL, every fibre of `cornerWord Pole.cornerZero` is finite, so
`not_plainKNat_le_plainK_code` (an infinite fibre) is not what fails the bound back here. -/
example (v : BitString) : (cornerWord Pole.cornerZero ⁻¹' {v}).Finite :=
  (List.finite_length_eq Bool v.length).subset fun w hw => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    show w.length = v.length
    rw [← hw, cornerWord, List.length_map]

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms computable_iterate
#print axioms iterateDecomp
#print axioms iterateDecomp_isDecompressor
#print axioms condK_iterate_le
#print axioms condK_iterate_le_of_code
#print axioms condK_iterate_le_size
#print axioms exists_size_add_lt
#print axioms condK_iterate_add_le_steps
#print axioms condK_succ_iterate_zero
#print axioms not_condK_succ_iterate_bounded
#print axioms exists_step_not_condK_iterate_le
#print axioms plainK_code_within_const_of_leftInverse
#print axioms code_bridge_cases
#print axioms poleBit
#print axioms bitPole
#print axioms cornerWord
#print axioms cornerWord_computable
#print axioms cornerWord_cornerId
#print axioms cornerWord_swap_swap
#print axioms cornerWord_cornerZero
#print axioms cornerWord_cornerInfty
#print axioms not_plainK_le_plainK_replicate
#print axioms pole_corner_kolmogorov
end PurityCheck
