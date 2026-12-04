-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): plain Kolmogorov complexity of the full cube of length-`n` bit strings (the ensemble at depth `n`) against that of `n`, both directions, beside the prefix map of one fair-coin tape: a Martin-Löf random tape breaks the bound, the constant tapes keep it, and an `InfinitudeFloor ℕ` carrying a tape's prefixes inherits the tape's side. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Information.BrudnoBridge
import ZeroParadox.Information.BottomTotality
import ZeroParadox.Valuation.KolmogorovValuation
import KolmogorovMathlib.AlgorithmicStatistics.StrongModels.PlainProfile
import KolmogorovMathlib.AlgorithmicStatistics.TwoPart.CurveRealization
import KolmogorovMathlib.AlgorithmicStatistics.TwoPart.DescriptionShift
import KolmogorovMathlib.AlgorithmicStatistics.TwoPart.ModelsToSets2
import KolmogorovMathlib.Complexity.Properties
import KolmogorovMathlib.Complexity.NatComplexity
import KolmogorovMathlib.Foundation.NatEncoding
import Mathlib.Tactic

/-!
# The ensemble at depth `n` against one tape's prefix

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

§ I the full cube `stringsOfLength n` against `K(n)`, both ways; § II constant tapes; § III one random tape;
§ IV an `InfinitudeFloor ℕ` carrying a tape; § V joint; § VI the cube as `fairTape`'s depth-`n` support. Long form: `EnsembleTape.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Kolmogorov Kolmogorov.CodedFiniteDistribution MeasureTheory Filter

/-! ### § I. The full cube, both directions -/

/-- `Statement:` for an optimal `U`, some `c` has `plainSetComplexity U (stringsOfLength n) ≤ K(n) + c`
for all `n`. -/
theorem fullCube_plainSetComplexity_le (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, plainSetComplexity U (stringsOfLength n) (codedStringsOfLength_nonempty n) ≤
      plainKNat U n + (c : ℕ∞) := by
  have hg : Computable (fun n : ℕ =>
      canonicalUniformCodeOfList (canonicalFinsetList (stringsOfLength n))) :=
    canonicalUniformCodeOfList_computable.comp
      ((canonicalFinsetList_toFinset_primrec.comp allStrings_primrec).to_comp.of_eq (fun _ => rfl))
  obtain ⟨c, hc⟩ := plainK_code_le_plainKNat _ hg U hU
  refine ⟨c, fun n => ?_⟩
  have h := hc n
  rw [canonicalUniformCodeOfList_canonicalFinsetList _ (codedStringsOfLength_nonempty n)] at h
  exact h

/-- `Statement:` the first entry of the canonical listing of `stringsOfLength n` has length `n`. -/
theorem length_headI_canonicalFinsetList_stringsOfLength (n : ℕ) :
    (canonicalFinsetList (stringsOfLength n)).headI.length = n := by
  have hpos : 0 < (canonicalFinsetList (stringsOfLength n)).length := by
    rw [length_canonicalFinsetList, card_stringsOfLength]; positivity
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_pos hpos
  have ha : a ∈ canonicalFinsetList (stringsOfLength n) := by rw [hl]; simp
  rw [hl, List.headI_cons]
  exact (mem_stringsOfLength n a).mp (mem_canonicalFinsetList.mp ha)

/-- `Statement:` for an optimal `U`, some `c` has `K(n) ≤ plainSetComplexity U (stringsOfLength n) + c`
for all `n`. -/
theorem plainKNat_le_fullCube_plainSetComplexity (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, plainKNat U n ≤
      plainSetComplexity U (stringsOfLength n) (codedStringsOfLength_nonempty n) + (c : ℕ∞) := by
  have hf : Computable (fun t : BitString =>
      Nat.bits (((decodeDistributionData t).map CodedDistributionEntry.point).headI.length)) :=
    natBits_computable.comp (Primrec.list_length.comp (Primrec.list_headI.comp
      (Primrec.list_map decodeDistributionData_primrec
        (entry_point_primrec.comp Primrec.snd).to₂))).to_comp
  obtain ⟨c, hc⟩ := plainK_map_le U hU _ hf
  refine ⟨c, fun n => ?_⟩
  have h := hc (codedUniformOn (stringsOfLength n) (codedStringsOfLength_nonempty n)).code
  rw [dataPoints_codedUniformOn, length_headI_canonicalFinsetList_stringsOfLength] at h
  exact h

/-- `Statement:` CONTROL, the constant map sending every `n` to the code of the depth-`0` cube breaks
the bound of `plainKNat_le_fullCube_plainSetComplexity` (`not_plainKNat_le_plainK_code`). -/
example (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, plainKNat U n ≤ plainK U ((fun _ : ℕ =>
      (codedUniformOn (stringsOfLength 0) (codedStringsOfLength_nonempty 0)).code) n) + (c : ℕ∞) :=
  not_plainKNat_le_plainK_code _
    (codedUniformOn (stringsOfLength 0) (codedStringsOfLength_nonempty 0)).code
    (by simpa using Set.infinite_univ (α := ℕ)) U hU

/-- `Statement:` the full cube at depth `n` has `2 ^ n` members (`card_stringsOfLength`). -/
example (n : ℕ) : (stringsOfLength n).card = 2 ^ n := card_stringsOfLength n

/-! ### § II. The constant tapes -/

/-- `Statement:` the length-`n` prefix of the constant tape at `b` is `n` copies of `b`. -/
theorem cantorPrefix_const (b : Bool) (n : ℕ) :
    _root_.cantorPrefix (fun _ => b) n = List.replicate n b := by
  simp [_root_.cantorPrefix, List.ofFn_const]

/-- `Statement:` the prefix map of the constant tape at `b` is computable. -/
theorem const_prefix_computable (b : Bool) :
    Computable (fun n : ℕ => _root_.cantorPrefix (fun _ => b) n) := by
  refine (Primrec.list_replicate.comp Primrec.id (Primrec.const b)).to_comp.of_eq ?_
  intro n; simp [cantorPrefix_const]

/-- `Statement:` for an optimal `U` and the constant tape at `b`, some `c` has, for all `n`, both
`K(prefix n) ≤ K(n) + c` and `K(n) ≤ K(prefix n) + c`. -/
theorem const_prefix_within_const (U : Map) (hU : isOptimalConditional U) (b : Bool) :
    ∃ c : ℕ, ∀ n : ℕ,
      plainK U (_root_.cantorPrefix (fun _ => b) n) ≤ plainKNat U n + (c : ℕ∞) ∧
      plainKNat U n ≤ plainK U (_root_.cantorPrefix (fun _ => b) n) + (c : ℕ∞) := by
  obtain ⟨c1, h1⟩ := plainK_code_le_plainKNat _ (const_prefix_computable b) U hU
  obtain ⟨c2, h2⟩ := plainK_map_le U hU (fun s : BitString => Nat.bits s.length)
    (natBits_computable.comp Computable.list_length)
  refine ⟨max c1 c2, fun n => ⟨(h1 n).trans (by gcongr; exact_mod_cast le_max_left _ _), ?_⟩⟩
  have h := h2 (List.replicate n b)
  rw [List.length_replicate] at h
  rw [cantorPrefix_const]
  exact h.trans (by gcongr; exact_mod_cast le_max_right _ _)

/-- `Statement:` for an optimal `U`, the all-false tape is computable, and some `c` has, for all `k`,
`K(prefix (2 ^ k)) ≤ K(k) + c` and `K(k) ≤ K(prefix (2 ^ k)) + c`: at length `n = 2 ^ k` the prefix
is within one constant of `plainKNat U k`, through `const_prefix_within_const` and
`plainKNat_two_pow_within_const`. -/
example (U : Map) (hU : isOptimalConditional U) :
    Computable (fun _ : ℕ => false) ∧ ∃ c : ℕ, ∀ k : ℕ,
      plainK U (_root_.cantorPrefix (fun _ => false) (2 ^ k)) ≤ plainKNat U k + (c : ℕ∞) ∧
      plainKNat U k ≤ plainK U (_root_.cantorPrefix (fun _ => false) (2 ^ k)) + (c : ℕ∞) := by
  obtain ⟨c1, h1⟩ := const_prefix_within_const U hU false
  obtain ⟨c2, h2⟩ := plainKNat_two_pow_within_const U hU
  refine ⟨Computable.const false, c1 + c2, fun k => ⟨?_, ?_⟩⟩
  · calc _ ≤ plainKNat U (2 ^ k) + (c1 : ℕ∞) := (h1 (2 ^ k)).1
      _ ≤ (plainKNat U k + c2) + c1 := by gcongr; exact (h2 k).1
      _ = plainKNat U k + ((c1 + c2 : ℕ) : ℕ∞) := by push_cast; ring
  · calc plainKNat U k ≤ plainKNat U (2 ^ k) + (c2 : ℕ∞) := (h2 k).2
      _ ≤ (plainK U (_root_.cantorPrefix (fun _ => false) (2 ^ k)) + c1) + c2 := by
          gcongr; exact (h1 (2 ^ k)).2
      _ = _ := by push_cast; ring

/-! ### § III. One Martin-Löf random tape -/

/-- `Statement:` for an optimal `U` and a Martin-Löf random fair tape `w`, no `c` has
`K(w↾n) ≤ K(n) + c` for all `n`. No computability hypothesis. -/
theorem MLRandom_prefix_breaks_bridge (U : Map) (hU : isOptimalConditional U)
    {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, plainK U (_root_.cantorPrefix w n) ≤ plainKNat U n + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := plainK_le_length U hU
  have ht := brudno_fair_of_MLRandom U hU hw
  have hev : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) < ((plainK U (_root_.cantorPrefix w N)).toNat : ℝ) / N :=
    ht.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  set m := N0 + c + c0 + 8 with hm
  set k := 2 * m with hk
  have hlen : (Nat.bits (2 ^ k)).length = k + 1 := by
    rw [Nat.size_eq_bits_len, Nat.size_pow]
  have hub : plainK U (_root_.cantorPrefix w (2 ^ k)) ≤ ((k + 1 + c0 + c : ℕ) : ℕ∞) := by
    calc plainK U (_root_.cantorPrefix w (2 ^ k)) ≤ plainKNat U (2 ^ k) + c := hc _
      _ ≤ (((Nat.bits (2 ^ k)).length : ℕ∞) + c0) + c := by
          gcongr; exact hc0 _
      _ = ((k + 1 + c0 + c : ℕ) : ℕ∞) := by rw [hlen]; push_cast; rfl
  have hfin : (plainK U (_root_.cantorPrefix w (2 ^ k))).toNat ≤ k + 1 + c0 + c := by
    have := (ENat.toNat_le_toNat hub (ENat.natCast_ne_top _))
    exact this.trans_eq (ENat.toNat_natCast _)
  have hmm : m < 2 ^ m := Nat.lt_two_pow_self
  have hsq : 2 ^ k = 2 ^ m * 2 ^ m := by rw [hk, two_mul, pow_add]
  have hbig : 2 * (k + 1 + c0 + c) < 2 ^ k := by
    rw [hsq]
    have h1 : m * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hmm.le hmm.le
    have h2 : 2 * (k + 1 + c0 + c) < m * m := by
      rw [hk]; nlinarith
    omega
  have hN : N0 ≤ 2 ^ k := by omega
  have hlt := hN0 _ hN
  have hpos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  rw [lt_div_iff₀ (by exact_mod_cast hpos)] at hlt
  have : ((plainK U (_root_.cantorPrefix w (2 ^ k))).toNat : ℝ) ≤ (k + 1 + c0 + c : ℕ) := by
    exact_mod_cast hfin
  have hb : ((2 * (k + 1 + c0 + c) : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hbig
  push_cast at hb this hlt
  linarith

/-! ### § IV. An `InfinitudeFloor ℕ` carrying a tape -/

/-- `Statement:` appending `true` to `l` and reading the result as a little-endian number gives back
`l ++ [true]` under `Nat.bits`. -/
theorem natBits_decodeBits_append_true (l : List Bool) :
    Nat.bits (decodeBits (l ++ [true])) = l ++ [true] := by
  induction l with
  | nil => decide
  | cons b l ih =>
    have hne : decodeBits (l ++ [true]) ≠ 0 := by
      intro h; have := congrArg Nat.bits h; rw [ih] at this; simp at this
    have hbit : decodeBits ((b :: l) ++ [true]) = Nat.bit b (decodeBits (l ++ [true])) := by
      cases b <;> simp [decodeBits, Nat.bit]
    rw [hbit, Nat.bits_append_bit _ _ (fun h => absurd h hne), ih]
    rfl

/-- `Statement:` `v2` at even `n`; at odd `n` the number whose little-endian bits are `w↾(n / 2)`
followed by `true`. -/
def tapeCx (w : ℕ → Bool) (n : ℕ) : ℕ∞ :=
  if n % 2 = 1 then (decodeBits (_root_.cantorPrefix w (n / 2) ++ [true]) : ℕ∞) else v2 n

/-- `Statement:` ℕ with floor `0` of ℕ, `cx := tapeCx w`, members `2 ^ (n + 1)`, is an
`InfinitudeFloor`; floor and members are even, where `tapeCx w` is `v2`. A `def`, not an `instance`. -/
@[reducible] def tapeInfinitudeFloor (w : ℕ → Bool) : InfinitudeFloor ℕ where
  floor := 0
  cx := tapeCx w
  member := fun n => 2 ^ (n + 1)
  cx_member_strictMono := by
    intro a b h
    have he : ∀ n, (2 ^ (n + 1)) % 2 = 0 := fun n => by
      rw [pow_succ]; simp
    show tapeCx w (2 ^ (a + 1)) < tapeCx w (2 ^ (b + 1))
    simp only [tapeCx, he, zero_ne_one, ↓reduceIte]
    exact natV2InfinitudeFloor.cx_member_strictMono h
  cx_floor_eq_iSup := by
    have he : ∀ n, (2 ^ (n + 1)) % 2 = 0 := fun n => by
      rw [pow_succ]; simp
    show tapeCx w 0 = ⨆ n, tapeCx w (2 ^ (n + 1))
    simp only [tapeCx, he, Nat.zero_mod, zero_ne_one, ↓reduceIte]
    exact natV2InfinitudeFloor.cx_floor_eq_iSup

/-- `Statement:` the code of `tapeCx w` at `2 * m + 1` is `true :: (w↾m ++ [true])`. -/
theorem tapeCx_code_odd (w : ℕ → Bool) (m : ℕ) :
    encENat (tapeCx w (2 * m + 1)) = true :: (_root_.cantorPrefix w m ++ [true]) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [tapeCx, h1, h2, ↓reduceIte, encENat, ENat.natCast_ne_top, ENat.toNat_natCast]
  rw [natBits_decodeBits_append_true]

/-- `Statement:` for an optimal `U`, if the code of `tapeInfinitudeFloor w` meets the bound
`K(code (cx n)) ≤ K(n) + c` for some `c`, then the prefix map of `w` meets `K(w↾n) ≤ K(n) + c'` for
some `c'`. -/
theorem prefix_bound_of_tapeFloor_bound (U : Map) (hU : isOptimalConditional U) (w : ℕ → Bool)
    (h : ∃ c : ℕ, ∀ n : ℕ,
      plainK U (encENat ((tapeInfinitudeFloor w).cx n)) ≤ plainKNat U n + (c : ℕ∞)) :
    ∃ c : ℕ, ∀ n : ℕ, plainK U (_root_.cantorPrefix w n) ≤ plainKNat U n + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c1, h1⟩ := plainK_map_le U hU (fun s : BitString => s.tail.take (s.length - 2))
    (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 2))
      Primrec.list_tail).to_comp
  obtain ⟨c2, h2⟩ := plainK_code_le_plainKNat (fun m => Nat.bits (2 * m + 1))
    (natBits_computable.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp) U hU
  refine ⟨c1 + c + c2, fun m => ?_⟩
  have hrec := h1 (encENat (tapeCx w (2 * m + 1)))
  rw [tapeCx_code_odd] at hrec
  have hs : (true :: (_root_.cantorPrefix w m ++ [true])).tail.take
      ((true :: (_root_.cantorPrefix w m ++ [true])).length - 2) = _root_.cantorPrefix w m := by
    simp
  rw [hs] at hrec
  have hb := hc (2 * m + 1)
  have hc2 : plainKNat U (2 * m + 1) ≤ plainKNat U m + c2 := h2 m
  calc plainK U (_root_.cantorPrefix w m)
      ≤ plainK U (true :: (_root_.cantorPrefix w m ++ [true])) + c1 := hrec
    _ = plainK U (encENat ((tapeInfinitudeFloor w).cx (2 * m + 1))) + c1 := by
        rw [← tapeCx_code_odd]; rfl
    _ ≤ (plainKNat U (2 * m + 1) + c) + c1 := by gcongr
    _ ≤ ((plainKNat U m + c2) + c) + c1 := by gcongr
    _ = plainKNat U m + ((c1 + c + c2 : ℕ) : ℕ∞) := by push_cast; ring

/-- `Statement:` the code of `tapeInfinitudeFloor w` is computable iff the prefix map of `w` is. -/
theorem tapeFloor_code_computable_iff (w : ℕ → Bool) :
    Computable (fun n => encENat ((tapeInfinitudeFloor w).cx n)) ↔
      Computable (fun n : ℕ => _root_.cantorPrefix w n) := by
  constructor
  · intro hc
    have hr : Computable (fun s : BitString => s.tail.take (s.length - 2)) :=
      (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 2))
        Primrec.list_tail).to_comp
    have hodd : Computable (fun m : ℕ => 2 * m + 1) :=
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
    refine (hr.comp (hc.comp hodd)).of_eq (fun m => ?_)
    show (encENat (tapeCx w (2 * m + 1))).tail.take ((encENat (tapeCx w (2 * m + 1))).length - 2) = _
    rw [tapeCx_code_odd]
    simp
  · intro hp
    refine Computable.of_eq (f := fun n : ℕ =>
        bif n % 2 == 1 then true :: (_root_.cantorPrefix w (n / 2) ++ [true])
        else encENat (natV2InfinitudeFloor.cx n)) ?_ ?_
    · exact Computable.cond
        (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
          (Primrec.const 1)).to_comp
        (Computable.list_cons.comp (Computable.const true)
          ((Primrec.list_append.to_comp).comp
            (hp.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)
            (Computable.const [true])))
        v2_code_computable
    · intro n
      by_cases h : n % 2 = 1
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have h2 : (2 * m + 1) / 2 = m := by omega
        show _ = encENat (tapeCx w (2 * m + 1))
        rw [tapeCx_code_odd]
        simp [h, h2]
      · show _ = encENat (tapeCx w n)
        simp [h, tapeCx]
        rfl

/-- `Statement:` for an optimal `U` and a Martin-Löf random fair tape `w`, the code of
`tapeInfinitudeFloor w` breaks the bound `K(code (cx n)) ≤ K(n) + c` for every `c`, and is not
computable. -/
theorem tapeFloor_breaks_bridge (U : Map) (hU : isOptimalConditional U)
    {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) :
    (¬ ∃ c : ℕ, ∀ n : ℕ,
        plainK U (encENat ((tapeInfinitudeFloor w).cx n)) ≤ plainKNat U n + (c : ℕ∞)) ∧
      ¬ Computable (fun n => encENat ((tapeInfinitudeFloor w).cx n)) := by
  have hbreak : ¬ ∃ c : ℕ, ∀ n : ℕ,
      plainK U (encENat ((tapeInfinitudeFloor w).cx n)) ≤ plainKNat U n + (c : ℕ∞) :=
    fun h => MLRandom_prefix_breaks_bridge U hU hw (prefix_bound_of_tapeFloor_bound U hU w h)
  exact ⟨hbreak, fun hcomp => hbreak (plainK_cx_code_le (tapeInfinitudeFloor w) hcomp U hU)⟩

/-- `Statement:` for every optimal `U` some `InfinitudeFloor ℕ` has a code that breaks the bound of
`plainK_cx_code_le` and is not computable. -/
theorem exists_infinitudeFloor_breaks_bridge (U : Map) (hU : isOptimalConditional U) :
    ∃ I : InfinitudeFloor ℕ, (¬ ∃ c : ℕ, ∀ n : ℕ,
        plainK U (encENat (I.cx n)) ≤ plainKNat U n + (c : ℕ∞)) ∧
      ¬ Computable (fun n => encENat (I.cx n)) := by
  obtain ⟨w, hw⟩ := exists_MLRandom (1 / 2) (by norm_num)
  exact ⟨tapeInfinitudeFloor w, tapeFloor_breaks_bridge U hU hw⟩

/-- `Statement:` CONTROL, at ⊥ of `ℕ → Bool` the code of `tapeInfinitudeFloor` is computable, so
`plainK_cx_code_le` applies to it. -/
example : Computable (fun n => encENat ((tapeInfinitudeFloor (⊥ : ℕ → Bool)).cx n)) :=
  (tapeFloor_code_computable_iff ⊥).2 (const_prefix_computable false)

/-- `Statement:` CONTROL, `natV2InfinitudeFloor` with `cx` set to `⊤` at every odd point is still an
`InfinitudeFloor ℕ`: the class constrains `cx` only at the floor and at the members. -/
example : InfinitudeFloor ℕ :=
  { floor := 0
    cx := fun n => if n % 2 = 1 then ⊤ else v2 n
    member := fun n => 2 ^ (n + 1)
    cx_member_strictMono := by
      intro a b h
      have he : ∀ n, (2 ^ (n + 1)) % 2 = 0 := fun n => by rw [pow_succ]; simp
      simp only [he, zero_ne_one, ↓reduceIte]
      exact natV2InfinitudeFloor.cx_member_strictMono h
    cx_floor_eq_iSup := by
      have he : ∀ n, (2 ^ (n + 1)) % 2 = 0 := fun n => by rw [pow_succ]; simp
      simp only [he, Nat.zero_mod, zero_ne_one, ↓reduceIte]
      exact natV2InfinitudeFloor.cx_floor_eq_iSup }

/-! ### § V. The joint statement -/

/-- `Statement:` for an optimal `U`: the full cube's plain set complexity is within one constant of
`K(n)` both ways; every Martin-Löf random fair tape's prefix map, for every `c`, breaks
`K(w↾n) ≤ K(n) + c` at some `n`; the prefix map of ⊥ of `ℕ → Bool` is within one constant of
`K(n)` both ways; and ⊥ of `ℕ → Bool` is not Martin-Löf random for the fair coin. -/
theorem ensemble_vs_tape (U : Map) (hU : isOptimalConditional U) :
    (∃ c : ℕ, ∀ n : ℕ,
      plainSetComplexity U (stringsOfLength n) (codedStringsOfLength_nonempty n) ≤
          plainKNat U n + (c : ℕ∞) ∧
        plainKNat U n ≤
          plainSetComplexity U (stringsOfLength n) (codedStringsOfLength_nonempty n) + (c : ℕ∞)) ∧
    (∀ w : ℕ → Bool, MLRandom (trials (1 / 2) (by norm_num)) w →
      ¬ ∃ c : ℕ, ∀ n : ℕ, plainK U (_root_.cantorPrefix w n) ≤ plainKNat U n + (c : ℕ∞)) ∧
    (∃ c : ℕ, ∀ n : ℕ,
      plainK U (_root_.cantorPrefix (⊥ : ℕ → Bool) n) ≤ plainKNat U n + (c : ℕ∞) ∧
        plainKNat U n ≤ plainK U (_root_.cantorPrefix (⊥ : ℕ → Bool) n) + (c : ℕ∞)) ∧
    ¬ MLRandom (trials (1 / 2) (by norm_num)) (⊥ : ℕ → Bool) := by
  obtain ⟨c1, h1⟩ := fullCube_plainSetComplexity_le U hU
  obtain ⟨c2, h2⟩ := plainKNat_le_fullCube_plainSetComplexity U hU
  refine ⟨⟨max c1 c2, fun n => ⟨(h1 n).trans (by gcongr; exact_mod_cast le_max_left _ _),
      (h2 n).trans (by gcongr; exact_mod_cast le_max_right _ _)⟩⟩,
    fun w hw => MLRandom_prefix_breaks_bridge U hU hw, const_prefix_within_const U hU false, ?_⟩
  exact bot_not_MLRandom (1 / 2) (by norm_num) (by norm_num)

/-! ### § VI. The cube as the depth-`n` support of `fairTape` -/

/-- `Statement:` the depth-`n` support of a measure `μ` on `ℕ → Bool`: the length-`n` strings whose
prefix cylinder has nonzero `μ`-mass. -/
noncomputable def depthSupport (μ : Measure (ℕ → Bool)) (n : ℕ) : Finset BitString := by
  classical exact (stringsOfLength n).filter (fun s => μ (prefixCyl s) ≠ 0)

/-- `Statement:` the depth-`n` support of `fairTape` is the full cube `stringsOfLength n`. -/
theorem depthSupport_fairTape (n : ℕ) : depthSupport fairTape n = stringsOfLength n := by
  unfold depthSupport
  exact Finset.filter_true_of_mem fun s _ => by
    rw [fairTape_prefixCyl]; exact pow_ne_zero _ (by norm_num)

/-- `Statement:` for an optimal `U`, some `c` has, for all `n`, the plain set complexity of the
depth-`n` support of `fairTape` within `c` of `K(n)` both ways. -/
theorem fairTape_depthSupport_plainSetComplexity (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, ∀ h : (depthSupport fairTape n).Nonempty,
      plainSetComplexity U (depthSupport fairTape n) h ≤ plainKNat U n + (c : ℕ∞) ∧
        plainKNat U n ≤ plainSetComplexity U (depthSupport fairTape n) h + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := (ensemble_vs_tape U hU).1
  refine ⟨c, fun n => ?_⟩
  rw [depthSupport_fairTape]
  intro _
  exact hc n

/-- `Statement:` if `0 < p < 1`, the depth-`n` support of `trials p hp` is the full cube
`stringsOfLength n`. -/
theorem depthSupport_trials_of_pos_of_lt_one (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) : depthSupport (trials p hp) n = stringsOfLength n := by
  unfold depthSupport
  refine Finset.filter_true_of_mem fun s _ h => ?_
  refine (trials_cyl_pos p hp hp0 hp1 (fun i => s.getD i false) s.length).ne'
    (measure_mono_null (show PiNat.cylinder _ s.length ⊆ prefixCyl s from fun y hy i hi => ?_) h)
  rw [PiNat.mem_cylinder_iff.1 hy i hi]
  simp [List.getD_eq_getElem?_getD, hi]

/-- `Statement:` for an optimal `U` and `0 < p < 1`, some `c` has, for all `n`, the plain set
complexity of the depth-`n` support of `trials p hp` within `c` of `K(n)` both ways. -/
theorem trials_depthSupport_plainSetComplexity (U : Map) (hU : isOptimalConditional U)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : ℕ, ∀ n : ℕ, ∀ h : (depthSupport (trials p hp) n).Nonempty,
      plainSetComplexity U (depthSupport (trials p hp) n) h ≤ plainKNat U n + (c : ℕ∞) ∧
        plainKNat U n ≤ plainSetComplexity U (depthSupport (trials p hp) n) h + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := (ensemble_vs_tape U hU).1
  refine ⟨c, fun n => ?_⟩
  rw [depthSupport_trials_of_pos_of_lt_one p hp hp0 hp1]
  intro _
  exact hc n

/-- `Statement:` CONTROL, the depth-`n` support of `trials 0 hp`, the point mass at ⊥ of `ℕ → Bool`
(`trials_zero_eq_dirac`), is the single string of `n` copies of `false`. -/
theorem depthSupport_trials_zero (hp : (0 : NNReal) ≤ 1) (n : ℕ) :
    depthSupport (trials 0 hp) n = {List.replicate n false} := by
  ext s
  simp only [depthSupport, Finset.mem_filter, mem_stringsOfLength, Finset.mem_singleton,
    trials_zero_eq_dirac, Measure.dirac_apply]
  constructor
  · rintro ⟨hlen, hne⟩
    by_cases hmem : (⊥ : ℕ → Bool) ∈ prefixCyl s
    · rw [List.eq_replicate_iff]
      refine ⟨hlen, fun b hb => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := hmem i hi
      simpa using this.symm
    · exact absurd (Set.indicator_of_notMem hmem _) hne
  · rintro rfl
    refine ⟨List.length_replicate .., ?_⟩
    rw [Set.indicator_of_mem (show (⊥ : ℕ → Bool) ∈ prefixCyl _ from fun i hi => by simp)]
    simp

/-- `Statement:` CONTROL, for an optimal `U` the depth-`n` support of `trials 0 hp` also has plain
set complexity within one constant of `K(n)` both ways, so this bound does not separate `trials 0 hp`
from `fairTape`; their members do (`ensemble_vs_tape`, second and third conjuncts). -/
example (U : Map) (hU : isOptimalConditional U) (hp : (0 : NNReal) ≤ 1) :
    ∃ c : ℕ, ∀ n : ℕ, ∀ h : (depthSupport (trials 0 hp) n).Nonempty,
      plainSetComplexity U (depthSupport (trials 0 hp) n) h ≤ plainKNat U n + (c : ℕ∞) ∧
        plainKNat U n ≤ plainSetComplexity U (depthSupport (trials 0 hp) n) h + (c : ℕ∞) := by
  have hg : Computable (fun n : ℕ => canonicalUniformCodeOfList [List.replicate n false]) :=
    canonicalUniformCodeOfList_computable.comp (Computable.list_cons.comp
      (Primrec.list_replicate.comp Primrec.id (Primrec.const false)).to_comp (Computable.const []))
  obtain ⟨c1, h1⟩ := plainK_code_le_plainKNat _ hg U hU
  have hf : Computable (fun t : BitString =>
      Nat.bits (((decodeDistributionData t).map CodedDistributionEntry.point).headI.length)) :=
    natBits_computable.comp (Primrec.list_length.comp (Primrec.list_headI.comp
      (Primrec.list_map decodeDistributionData_primrec
        (entry_point_primrec.comp Primrec.snd).to₂))).to_comp
  obtain ⟨c2, h2⟩ := plainK_map_le U hU _ hf
  refine ⟨max c1 c2, fun n => ?_⟩
  rw [depthSupport_trials_zero]
  intro hne
  have hlist : canonicalFinsetList {List.replicate n false} = [List.replicate n false] := by
    unfold canonicalFinsetList; exact Finset.sort_singleton _ _
  have hcode : canonicalUniformCodeOfList [List.replicate n false] =
      (codedUniformOn {List.replicate n false} hne).code := by
    rw [← hlist, canonicalUniformCodeOfList_canonicalFinsetList]
  constructor
  · have := h1 n
    rw [hcode] at this
    exact this.trans (by gcongr; exact_mod_cast le_max_left _ _)
  · have h := h2 (codedUniformOn {List.replicate n false} hne).code
    rw [dataPoints_codedUniformOn, hlist] at h
    simp only [List.headI_cons, List.length_replicate] at h
    exact h.trans (add_le_add le_rfl (by exact_mod_cast le_max_right c1 c2))

/-- `Statement:` for every measure `μ` on `ℕ → Bool` and every class `𝒯` of tests each of whose
intersections `⋂ m, U m` is `μ`-null, a point of positive `μ`-mass avoids every test in `𝒯`
(`AvoidsTests`, `ZeroParadox/Information/CrossingTrials.lean`). One way. -/
theorem avoidsTests_of_atom_of_null (μ : Measure (ℕ → Bool)) (𝒯 : (ℕ → Set (ℕ → Bool)) → Prop)
    (h𝒯 : ∀ U, 𝒯 U → μ (⋂ m, U m) = 0) (w : ℕ → Bool) (hw : 0 < μ {w}) :
    AvoidsTests 𝒯 w := fun U hU hmem =>
  hw.ne' (le_antisymm ((measure_mono (Set.singleton_subset_iff.2 hmem)).trans (h𝒯 U hU).le) zero_le)

/-- `Statement:` CONTROL for `avoidsTests_of_atom_of_null`, the null class is strictly wider than the
level-bounded one below: under `fairTape` the test `U m = univ` for `m ≤ 1`, `∅` after, has a null
intersection and breaks the level bound at level 1. -/
example : fairTape (⋂ m : ℕ, if m ≤ 1 then (Set.univ : Set (ℕ → Bool)) else ∅) = 0 ∧
    ¬ ∀ m : ℕ, fairTape (if m ≤ 1 then (Set.univ : Set (ℕ → Bool)) else ∅) ≤ (2⁻¹ : ENNReal) ^ m := by
  refine ⟨?_, fun h => ?_⟩
  · have he : (⋂ m : ℕ, if m ≤ 1 then (Set.univ : Set (ℕ → Bool)) else ∅) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => by simpa using Set.mem_iInter.1 hx 2
    rw [he]; exact measure_empty
  · have h1 := h 1
    simp only [le_refl, ite_true, measure_univ] at h1
    norm_num at h1

/-- `Statement:` under the zero measure every test meets the level bound, so there the null class and
the level-bounded class coincide. -/
example (U : ℕ → Set (ℕ → Bool)) (m : ℕ) :
    (0 : Measure (ℕ → Bool)) (U m) ≤ (2⁻¹ : ENNReal) ^ m := by simp

/-- `Statement:` under the zero measure a test has a null intersection iff it meets the level bound,
both sides holding for every test. -/
example (U : ℕ → Set (ℕ → Bool)) :
    (0 : Measure (ℕ → Bool)) (⋂ m, U m) = 0 ↔
      ∀ m, (0 : Measure (ℕ → Bool)) (U m) ≤ (2⁻¹ : ENNReal) ^ m := by
  simp

/-- `Statement:` for every measure `μ` on `ℕ → Bool` and every class `𝒯` of tests whose members
satisfy the level bound `μ (U m) ≤ 2⁻ᵐ` at every level `m`, a point of positive `μ`-mass avoids every
test in `𝒯`: the level bound makes each intersection `μ`-null (`avoidsTests_of_atom_of_null`). One
way: that a point avoiding every such test has positive mass is not claimed. -/
theorem avoidsTests_of_atom (μ : Measure (ℕ → Bool)) (𝒯 : (ℕ → Set (ℕ → Bool)) → Prop)
    (h𝒯 : ∀ U, 𝒯 U → ∀ m, μ (U m) ≤ (2⁻¹ : ENNReal) ^ m) (w : ℕ → Bool) (hw : 0 < μ {w}) :
    AvoidsTests 𝒯 w := by
  refine avoidsTests_of_atom_of_null μ 𝒯 (fun U hU => ?_) w hw
  have ht : Tendsto (fun m : ℕ => (2⁻¹ : ENNReal) ^ m) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto' ht fun m =>
    (measure_mono (Set.iInter_subset _ m)).trans (h𝒯 U hU m)) zero_le

/-- `Statement:` CONTROL for `avoidsTests_of_atom`, a test class without the level bound: the constant
test `U m = {w}` catches `w`, and under `Measure.dirac w` it breaks the level bound at level 1. -/
example (w : ℕ → Bool) :
    ¬ AvoidsTests (fun U => U = fun _ => ({w} : Set (ℕ → Bool))) w ∧
    ¬ ∀ U, (U = fun _ : ℕ => ({w} : Set (ℕ → Bool))) →
      ∀ m, Measure.dirac w (U m) ≤ (2⁻¹ : ENNReal) ^ m := by
  refine ⟨fun h => h _ rfl (Set.mem_iInter.2 fun _ => rfl), fun h => ?_⟩
  have := h _ rfl 1
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton w)] at this
  norm_num at this

/-- `Statement:` the constant test at `{w}` breaks the level bound under every measure `μ` with
`μ {w} > 0`, not only under `Measure.dirac w`. -/
example (μ : Measure (ℕ → Bool)) (w : ℕ → Bool) (hw : 0 < μ {w}) :
    ¬ ∀ m : ℕ, μ ({w} : Set (ℕ → Bool)) ≤ (2⁻¹ : ENNReal) ^ m := by
  intro h
  have ht : Tendsto (fun m : ℕ => (2⁻¹ : ENNReal) ^ m) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact hw.ne' (le_antisymm (ge_of_tendsto' ht h) zero_le)

/-- `Statement:` for every measure `μ` on `ℕ → Bool`, a point of positive `μ`-mass is Martin-Löf random
for `μ` in the corpus's blind-test sense (`MLTest` does not consult `μ`): the case `MLTest μ` of
`avoidsTests_of_atom`. Sources and scope against the literature: `EnsembleTape.md`. -/
theorem MLRandom_of_atom (μ : Measure (ℕ → Bool)) (w : ℕ → Bool) (hw : 0 < μ {w}) :
    MLRandom μ w :=
  avoidsTests_of_atom μ (MLTest μ) (fun _ hU => hU.1) w hw

/-- `Statement:` the same for the library's `Kolmogorov.IsMartinLofRandom`, through
`isMartinLofRandom_of_MLRandom`. -/
theorem isMartinLofRandom_of_atom (μ : Measure (ℕ → Bool)) (w : ℕ → Bool) (hw : 0 < μ {w}) :
    Kolmogorov.IsMartinLofRandom μ w :=
  isMartinLofRandom_of_MLRandom (MLRandom_of_atom μ w hw)

/-- `Statement:` ⊥ of `ℕ → Bool` is Martin-Löf random for `trials 0 hp`, the point mass at it
(`trials_zero_eq_dirac`); the atom case of `MLRandom_of_atom`. -/
theorem bot_MLRandom_trials_zero (hp : (0 : NNReal) ≤ 1) : MLRandom (trials 0 hp) (⊥ : ℕ → Bool) :=
  MLRandom_of_atom _ _ (by rw [trials_zero_eq_dirac, Measure.dirac_apply_of_mem (Set.mem_singleton _)]; exact one_pos)

/-- `Statement:` ⊤ of `ℕ → Bool` is Martin-Löf random for `trials 1 hp`, the point mass at it
(`trials_one_eq_dirac`); the atom case of `MLRandom_of_atom`. -/
theorem top_MLRandom_trials_one (hp : (1 : NNReal) ≤ 1) : MLRandom (trials 1 hp) (⊤ : ℕ → Bool) :=
  MLRandom_of_atom _ _ (by rw [trials_one_eq_dirac, Measure.dirac_apply_of_mem (Set.mem_singleton _)]; exact one_pos)

set_option linter.deprecated false in
/-- `Statement:` the complement map on tapes, `w ↦ fun n => !(w n)`, pushes `trials p hp` forward to
`trials (1 - p)`, every `p ≤ 1`, and sends ⊥ of `ℕ → Bool` (all-false) to ⊤ of `ℕ → Bool`
(all-true). The same map is `xorOffset ⊤` (`ZeroParadox/Information/Dial.lean` § X): it preserves the
law, a free flip, only at `p = 1/2` (`xorOffset_measurePreserving_iff`; the CONTROL below).
`Reading:` (ruling 49) the `not` acts on the readout, a ruler flip. -/
theorem map_complement_trials (p : NNReal) (hp : p ≤ 1) :
    Measure.map (fun w n => !(w n)) (trials p hp) = trials (1 - p) tsub_le_self := by
  unfold trials
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_of_finite _)]
  congr 1; funext i
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, PMF.toMeasure_apply_fintype,
    PMF.toMeasure_apply_fintype, Fintype.sum_bool, Fintype.sum_bool]
  by_cases h1 : true ∈ s <;> by_cases h0 : false ∈ s <;>
    simp [h1, h0, PMF.bernoulli_apply, ENNReal.coe_sub, tsub_tsub_cancel_of_le hp, add_comm]

/-- `Statement:` the complement map sends ⊥ of `ℕ → Bool` to ⊤ of `ℕ → Bool`. -/
example : (fun w : ℕ → Bool => fun n => !(w n)) ⊥ = ⊤ := by funext n; rfl

/-- `Statement:` and the point mass at ⊥ of `ℕ → Bool` to the point mass at ⊤ of `ℕ → Bool`: the case
`p = 0` of `map_complement_trials`, through `trials_zero_eq_dirac` and `trials_one_eq_dirac`. -/
example : Measure.map (fun w : ℕ → Bool => fun n => !(w n)) (Measure.dirac ⊥) = Measure.dirac ⊤ := by
  rw [← trials_zero_eq_dirac zero_le_one, map_complement_trials, ← trials_one_eq_dirac le_rfl]
  congr 1; simp

/-- `Statement:` at `p = 1/2` the fair coin is invariant under the complement map. -/
example : Measure.map (fun w n => !(w n)) fairTape = fairTape := by
  rw [show fairTape = trials (1 / 2) (by norm_num) from rfl, map_complement_trials]
  congr 1
  rw [show (1 : NNReal) = 1 / 2 + 1 / 2 by norm_num]; simp

/-- `Statement:` CONTROL, for `p ≠ 1/2` the complement map does not preserve `trials p hp`: the two
laws give stage 0 the masses `1 - p` and `p` (`trials_fires`). -/
example (p : NNReal) (hp : p ≤ 1) (hp2 : p ≠ 1 / 2) :
    Measure.map (fun w n => !(w n)) (trials p hp) ≠ trials p hp := by
  intro h
  rw [map_complement_trials] at h
  have e := congrArg (fun μ : Measure (ℕ → Bool) => μ (fires 0)) h
  simp only [trials_fires] at e
  have e' : 1 - p = p := by exact_mod_cast e
  apply hp2
  apply NNReal.eq
  have h3 := congrArg (fun x : NNReal => (x : ℝ)) e'
  rw [NNReal.coe_sub hp] at h3
  push_cast at h3 ⊢
  linarith

/-- `Statement:` CONTROL, for `0 < p`, ⊥ of `ℕ → Bool` has `trials p hp`-mass 0 (`trials_bot_null`) and
is not Martin-Löf random for it (`bot_not_MLRandom`): the atom hypothesis is load-bearing there. -/
example (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    trials p hp {(⊥ : ℕ → Bool)} = 0 ∧ ¬ MLRandom (trials p hp) (⊥ : ℕ → Bool) :=
  ⟨trials_bot_null p hp hp0, bot_not_MLRandom p hp hp0⟩

/-- `Statement:` CONTROL, the converse of `MLRandom_of_atom` fails: some tape is Martin-Löf random for
`fairTape` and has `fairTape`-mass 0. -/
example : ∃ w : ℕ → Bool, MLRandom fairTape w ∧ fairTape {w} = 0 := by
  obtain ⟨w, hw⟩ := exists_MLRandom (1/2) (by norm_num)
  exact ⟨w, hw, fairTape_singleton_null w⟩

/-- `Statement:` REACH witness, not a control: every tape `w`, with no computability hypothesis, is
Martin-Löf random for its own point mass `Measure.dirac w` (`MLRandom_of_atom` at mass 1). -/
example (w : ℕ → Bool) : MLRandom (Measure.dirac w) w :=
  MLRandom_of_atom _ _ (by rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)]; exact one_pos)

/-- `Statement:` CONTROL, under the zero measure no point is Martin-Löf random: the constant test
`U m = univ` has measure 0 at every level. -/
example (w : ℕ → Bool) : ¬ MLRandom (0 : Measure (ℕ → Bool)) w := by
  intro h
  refine h (fun _ => Set.univ) ⟨fun m => by simp, fun _ => some [], Computable.const _, fun m => ?_⟩
    (by simp)
  ext x
  simp [prefixCyl]

/-- `Statement:` CONTROL, the two depth-`n` supports have `2 ^ n` and `1` members. -/
example (hp : (0 : NNReal) ≤ 1) (n : ℕ) :
    (depthSupport fairTape n).card = 2 ^ n ∧ (depthSupport (trials 0 hp) n).card = 1 := by
  rw [depthSupport_fairTape, depthSupport_trials_zero, card_stringsOfLength,
    Finset.card_singleton]
  exact ⟨rfl, rfl⟩

/-- `Statement:` CONTROL, the depth-`n` support of the zero measure is empty. -/
example (n : ℕ) : depthSupport (0 : Measure (ℕ → Bool)) n = ∅ := by
  unfold depthSupport; simp

/-- `Statement:` CONTROL, the depth-`n` support of `trials 1 hp`, the point mass at ⊤ of `ℕ → Bool`
(`trials_one_eq_dirac`), is the single string of `n` copies of `true`. -/
example (hp : (1 : NNReal) ≤ 1) (n : ℕ) :
    depthSupport (trials 1 hp) n = {List.replicate n true} := by
  ext s
  simp only [depthSupport, Finset.mem_filter, mem_stringsOfLength, Finset.mem_singleton,
    trials_one_eq_dirac, Measure.dirac_apply]
  constructor
  · rintro ⟨hlen, hne⟩
    by_cases hmem : (⊤ : ℕ → Bool) ∈ prefixCyl s
    · rw [List.eq_replicate_iff]
      refine ⟨hlen, fun b hb => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := hmem i hi
      simpa using this
    · exact absurd (Set.indicator_of_notMem hmem _) hne
  · rintro rfl
    refine ⟨List.length_replicate .., ?_⟩
    rw [Set.indicator_of_mem (show (⊤ : ℕ → Bool) ∈ prefixCyl _ from fun i hi => by simp)]
    simp

/-- `Statement:` CONTROL, the length-`n` prefix of ⊥ of `ℕ → Bool`, `n` copies of `false`, lies in
the depth-`n` support of `fairTape`. -/
example (n : ℕ) : List.replicate n false ∈ depthSupport fairTape n := by
  rw [depthSupport_fairTape]; exact (mem_stringsOfLength n _).2 (List.length_replicate ..)

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms fullCube_plainSetComplexity_le
#print axioms length_headI_canonicalFinsetList_stringsOfLength
#print axioms plainKNat_le_fullCube_plainSetComplexity
#print axioms cantorPrefix_const
#print axioms const_prefix_computable
#print axioms const_prefix_within_const
#print axioms MLRandom_prefix_breaks_bridge
#print axioms natBits_decodeBits_append_true
#print axioms tapeCx
#print axioms tapeInfinitudeFloor
#print axioms tapeCx_code_odd
#print axioms prefix_bound_of_tapeFloor_bound
#print axioms tapeFloor_code_computable_iff
#print axioms tapeFloor_breaks_bridge
#print axioms exists_infinitudeFloor_breaks_bridge
#print axioms ensemble_vs_tape
#print axioms depthSupport
#print axioms depthSupport_fairTape
#print axioms fairTape_depthSupport_plainSetComplexity
#print axioms depthSupport_trials_of_pos_of_lt_one
#print axioms trials_depthSupport_plainSetComplexity
#print axioms depthSupport_trials_zero
#print axioms avoidsTests_of_atom_of_null
#print axioms avoidsTests_of_atom
#print axioms MLRandom_of_atom
#print axioms isMartinLofRandom_of_atom
#print axioms bot_MLRandom_trials_zero
#print axioms top_MLRandom_trials_one
#print axioms map_complement_trials
end PurityCheck
