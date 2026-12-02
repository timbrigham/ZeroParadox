-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): conservation of information under computable maps with random input: a computable map of a coin's bits and a start adds, beyond the start, at most the bits' complexity; copying a Martin-Löf random fair tape's bits breaks every bound `K(t) + c`, while firing a computable step once per success stays within the binary length of `t`. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Computability.IterateComplexity
import ZeroParadox.Information.EnsembleTape
import ZeroParadox.Valuation.KolmogorovComputableBounds
import Mathlib.Tactic

/-!
# Conservation of information under computable maps with random input

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

§ I the two-argument map bound; § II the copy; § III the clock and the joint statement; § IV the
ensemble at depth `t`. Long form, directions, controls and prior art: `ConservationRandomInput.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Kolmogorov

/-! ### § I. A computable map of read bits and start -/

/-- `Statement:` for an optimal `U` and a computable two-argument `F`, some `c` has
`condK U (F s x) x ≤ condK U s x + c` for all `s` and `x`. -/
theorem condK_read_le_condK (U : Map) (hU : isOptimalConditional U)
    (F : BitString → BitString → BitString)
    (hF : Computable (fun q : BitString × BitString => F q.1 q.2)) :
    ∃ c : ℕ, ∀ s x : BitString, condK U (F s x) x ≤ condK U s x + (c : ℕ∞) := by
  let D : Map := fun q => (U q).map (fun s => F s q.2)
  have hD : isDecompressor D :=
    Partrec.map hU.1
      (hF.comp (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))).to₂
  obtain ⟨c, hc⟩ := hU.2 D hD
  refine ⟨c, fun s x => (hc _ x).trans ?_⟩
  gcongr
  unfold condK
  apply sInf_le_sInf
  rintro l ⟨p, hp, rfl⟩
  exact ⟨p, Part.mem_map (fun s => F s x) hp, rfl⟩

/-- `Statement:` for an optimal `U` and a computable two-argument `F`, some `c` has
`condK U (F s x) x ≤ plainK U s + c` for all `s` and `x`. -/
theorem condK_read_le_plainK (U : Map) (hU : isOptimalConditional U)
    (F : BitString → BitString → BitString)
    (hF : Computable (fun q : BitString × BitString => F q.1 q.2)) :
    ∃ c : ℕ, ∀ s x : BitString, condK U (F s x) x ≤ plainK U s + (c : ℕ∞) := by
  obtain ⟨c1, h1⟩ := condK_read_le_condK U hU F hF
  obtain ⟨c2, h2⟩ := condK_le_plainK U hU
  refine ⟨c1 + c2, fun s x => ?_⟩
  calc condK U (F s x) x ≤ condK U s x + c1 := h1 s x
    _ ≤ (plainK U s + c2) + c1 := by gcongr; exact h2 s x
    _ = plainK U s + ((c1 + c2 : ℕ) : ℕ∞) := by push_cast; ring

/-- `Statement:` CONTROL, for an optimal `U` and a Martin-Löf random fair tape `w`, the
non-computable map `(s, x) ↦ w↾|s|` breaks the bound of `condK_read_le_condK`: no `c` has
`condK U (w↾|s|) x ≤ condK U s x + c` for all `s` and `x`. -/
example (U : Map) (hU : isOptimalConditional U)
    {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) :
    ¬ ∃ c : ℕ, ∀ s x : BitString,
      condK U (_root_.cantorPrefix w s.length) x ≤ condK U s x + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c2, h2⟩ := const_prefix_within_const U hU false
  refine MLRandom_prefix_breaks_bridge U hU hw ⟨c + c2, fun n => ?_⟩
  have h := hc (_root_.cantorPrefix (fun _ => false) n) []
  rw [cantorPrefix_const, List.length_replicate, ← cantorPrefix_const] at h
  calc plainK U (_root_.cantorPrefix w n)
      ≤ plainK U (_root_.cantorPrefix (fun _ => false) n) + c := h
    _ ≤ (plainKNat U n + c2) + c := by gcongr; exact (h2 n).1
    _ = plainKNat U n + ((c + c2 : ℕ) : ℕ∞) := by push_cast; ring

/-! ### § II. The copy -/

/-- `Statement:` the start `x` followed by the first `t` bits of the tape `w`. -/
def tapeCopyState (w : ℕ → Bool) (t : ℕ) (x : BitString) : BitString :=
  x ++ _root_.cantorPrefix w t

/-- `Statement:` for an optimal `U`, some `c` has `condK U s x ≤ condK U (x ++ s) x + c` for all `s`
and `x`. -/
theorem condK_le_condK_append (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ s x : BitString, condK U s x ≤ condK U (x ++ s) x + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_read_le_condK U hU (fun y x => y.drop x.length)
    ((Primrec.list_drop.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst).to_comp)
  exact ⟨c, fun s x => by simpa using hc (x ++ s) x⟩

/-- `Statement:` for an optimal `U` and a fixed `x`, some `c` (depending on `x`) has
`plainK U s ≤ condK U (x ++ s) x + c` for all `s`. -/
theorem plainK_le_condK_append (U : Map) (hU : isOptimalConditional U) (x : BitString) :
    ∃ c : ℕ, ∀ s : BitString, plainK U s ≤ condK U (x ++ s) x + (c : ℕ∞) := by
  let D : Map := fun q => (U (q.1, x)).map (fun y => y.drop x.length)
  have hD : isDecompressor D :=
    Partrec.map (hU.1.comp (Computable.pair Computable.fst (Computable.const x)))
      ((Primrec.list_drop.comp (Primrec.const x.length) Primrec.snd).to_comp).to₂
  obtain ⟨c, hc⟩ := hU.2 D hD
  refine ⟨c, fun s => (hc s []).trans ?_⟩
  gcongr
  unfold condK
  apply sInf_le_sInf
  rintro l ⟨p, hp, rfl⟩
  refine ⟨p, ?_, rfl⟩
  have := Part.mem_map (fun y : BitString => y.drop x.length) hp
  simpa [D] using this

/-- `Statement:` CONTROL, for an optimal `U` no single `c` serves every start: no `c` has
`plainK U s ≤ condK U (x ++ s) x + c` for all `s` and `x` (at `x = s` the left side is unbounded and
the right side is bounded). -/
example (U : Map) (hU : isOptimalConditional U) :
    ¬ ∃ c : ℕ, ∀ s x : BitString, plainK U s ≤ condK U (x ++ s) x + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c0, h0⟩ := condK_self U hU
  obtain ⟨c1, h1⟩ := condK_map_le U hU (fun y => y ++ y)
    (Primrec.list_append.comp Primrec.id Primrec.id).to_comp
  obtain ⟨s, -, hs⟩ := exists_incompressible_string U [] (c + c0 + c1 + 1)
  have hle : plainK U s ≤ ((c + c0 + c1 : ℕ) : ℕ∞) := by
    calc plainK U s ≤ condK U (s ++ s) s + c := hc s s
      _ ≤ (condK U s s + c1) + c := by gcongr; exact h1 s s
      _ ≤ ((c0 : ℕ∞) + c1) + c := by gcongr; exact h0 s
      _ = ((c + c0 + c1 : ℕ) : ℕ∞) := by push_cast; ring
  have : ((c + c0 + c1 + 1 : ℕ) : ℕ∞) ≤ ((c + c0 + c1 : ℕ) : ℕ∞) := hs.trans hle
  exact absurd (by exact_mod_cast this) (by omega : ¬ (c + c0 + c1 + 1 ≤ c + c0 + c1))

/-- `Statement:` for an optimal `U` and a fixed `x`, some `c` has, for every tape `w` and every `t`,
`condK U (tapeCopyState w t x) x ≤ plainK U (w↾t) + c` and
`plainK U (w↾t) ≤ condK U (tapeCopyState w t x) x + c`. -/
theorem copy_within_const (U : Map) (hU : isOptimalConditional U) (x : BitString) :
    ∃ c : ℕ, ∀ (w : ℕ → Bool) (t : ℕ),
      condK U (tapeCopyState w t x) x ≤ plainK U (_root_.cantorPrefix w t) + (c : ℕ∞) ∧
      plainK U (_root_.cantorPrefix w t) ≤ condK U (tapeCopyState w t x) x + (c : ℕ∞) := by
  obtain ⟨c1, h1⟩ := condK_read_le_plainK U hU (fun s x => x ++ s)
    ((Computable.list_append.comp Computable.snd Computable.fst))
  obtain ⟨c2, h2⟩ := plainK_le_condK_append U hU x
  refine ⟨max c1 c2, fun w t => ⟨(h1 _ x).trans (by gcongr; exact_mod_cast le_max_left _ _), ?_⟩⟩
  unfold tapeCopyState
  exact (h2 _).trans (by gcongr; exact_mod_cast le_max_right _ _)

/-- `Statement:` for an optimal `U`, a Martin-Löf random fair tape `w` and every `x`, no `c` has
`condK U (tapeCopyState w t x) x ≤ K(t) + c` for all `t`. -/
theorem MLRandom_copy_breaks_count (U : Map) (hU : isOptimalConditional U)
    {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) (x : BitString) :
    ¬ ∃ c : ℕ, ∀ t : ℕ, condK U (tapeCopyState w t x) x ≤ plainKNat U t + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c2, h2⟩ := plainK_le_condK_append U hU x
  refine MLRandom_prefix_breaks_bridge U hU hw ⟨c + c2, fun t => ?_⟩
  calc plainK U (_root_.cantorPrefix w t) ≤ condK U (tapeCopyState w t x) x + c2 := h2 _
    _ ≤ (plainKNat U t + c) + c2 := by gcongr; exact hc t
    _ = plainKNat U t + ((c + c2 : ℕ) : ℕ∞) := by push_cast; ring

/-- `Statement:` CONTROL, for an optimal `U` and ⊥ of `ℕ → Bool` (the all-false tape), some `c` has
`condK U (tapeCopyState ⊥ t x) x ≤ K(t) + c` for all `t` and `x`. -/
theorem bot_copy_within_count (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ (t : ℕ) (x : BitString),
      condK U (tapeCopyState (⊥ : ℕ → Bool) t x) x ≤ plainKNat U t + (c : ℕ∞) := by
  obtain ⟨c1, h1⟩ := condK_read_le_plainK U hU (fun s x => x ++ s)
    ((Computable.list_append.comp Computable.snd Computable.fst))
  obtain ⟨c2, h2⟩ := const_prefix_within_const U hU false
  refine ⟨c1 + c2, fun t x => ?_⟩
  calc condK U (tapeCopyState ⊥ t x) x ≤ plainK U (_root_.cantorPrefix (fun _ => false) t) + c1 :=
        h1 _ x
    _ ≤ (plainKNat U t + c2) + c1 := by gcongr; exact (h2 t).1
    _ = plainKNat U t + ((c1 + c2 : ℕ) : ℕ∞) := by push_cast; ring

/-- `Statement:` for an optimal `U` and a tape `w` whose prefix map `n ↦ w↾n` is computable, some `c`
(depending on `w`) has `condK U (tapeCopyState w t x) x ≤ K(t) + c` for all `t` and `x`. -/
theorem copy_within_count_of_computable (U : Map) (hU : isOptimalConditional U) (w : ℕ → Bool)
    (hw : Computable (fun n : ℕ => _root_.cantorPrefix w n)) :
    ∃ c : ℕ, ∀ (t : ℕ) (x : BitString),
      condK U (tapeCopyState w t x) x ≤ plainKNat U t + (c : ℕ∞) := by
  obtain ⟨c1, h1⟩ := condK_read_le_plainK U hU (fun s x => x ++ s)
    ((Computable.list_append.comp Computable.snd Computable.fst))
  obtain ⟨c2, h2⟩ := plainK_code_le_plainKNat _ hw U hU
  refine ⟨c1 + c2, fun t x => ?_⟩
  calc condK U (tapeCopyState w t x) x ≤ plainK U (_root_.cantorPrefix w t) + c1 := h1 _ x
    _ ≤ (plainKNat U t + c2) + c1 := by gcongr; exact h2 t
    _ = plainKNat U t + ((c1 + c2 : ℕ) : ℕ∞) := by push_cast; ring

/-- `Statement:` CONTROL, for an optimal `U` a Martin-Löf random fair tape fails the hypothesis of
`copy_within_count_of_computable`: its prefix map is not computable (`MLRandom_prefix_not_computable`). -/
example (U : Map) (hU : isOptimalConditional U) {w : ℕ → Bool}
    (hw : MLRandom (trials (1 / 2) (by norm_num)) w) :
    ¬ Computable (fun n : ℕ => _root_.cantorPrefix w n) :=
  (MLRandom_prefix_not_computable U hU hw).2

/-- `Statement:` the copy separates tapes: different depth-`t` prefixes give different copy states. -/
example (w w' : ℕ → Bool) (t : ℕ) (x : BitString)
    (h : _root_.cantorPrefix w t ≠ _root_.cantorPrefix w' t) :
    tapeCopyState w t x ≠ tapeCopyState w' t x :=
  fun he => h (List.append_cancel_left he)

/-! ### § III. The clock, and one tape under both couplings -/

/-- `Statement:` for an optimal `U` and a computable `f`, one `c` serves every count function
`N : (ℕ → Bool) → ℕ → ℕ`, computable or not, every tape `w`, every `t` and every `x`:
`condK U (f^[N w t] x) x ≤ K(N w t) + c` (`condK_iterate_le` at `n := N w t`). -/
example (U : Map) (hU : isOptimalConditional U) (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ (N : (ℕ → Bool) → ℕ → ℕ) (w : ℕ → Bool) (t : ℕ) (x : BitString),
      condK U (f^[N w t] x) x ≤ plainKNat U (N w t) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_iterate_le U hU f hf
  exact ⟨c, fun N w t x => hc (N w t) x⟩

/-- `Statement:` the number of `true` among the first `t` bits of the tape `w`. -/
def tapeSuccesses (w : ℕ → Bool) (t : ℕ) : ℕ := (_root_.cantorPrefix w t).count true

/-- `Statement:` `tapeSuccesses w t ≤ t`. -/
theorem tapeSuccesses_le (w : ℕ → Bool) (t : ℕ) : tapeSuccesses w t ≤ t := by
  unfold tapeSuccesses
  have := List.count_le_length (a := true) (l := _root_.cantorPrefix w t)
  simpa [_root_.cantorPrefix] using this

/-- `Statement:` the clock state is a function of the count: tapes with equal success counts at
depth `t` give equal states. -/
example (f : BitString → BitString) (w w' : ℕ → Bool) (t : ℕ) (x : BitString)
    (h : tapeSuccesses w t = tapeSuccesses w' t) :
    f^[tapeSuccesses w t] x = f^[tapeSuccesses w' t] x := by
  rw [h]

/-- `Statement:` for an optimal `U`, a computable `f` and a Martin-Löf random fair tape `w`: some `c`
has `condK U (f^[tapeSuccesses w t] x) x ≤ Nat.size t + c` for all `t` and `x`; and for every `x` no
`c` has `condK U (tapeCopyState w t x) x ≤ K(t) + c` for all `t`. -/
theorem clock_vs_copy (U : Map) (hU : isOptimalConditional U) (f : BitString → BitString)
    (hf : Computable f) {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) :
    (∃ c : ℕ, ∀ (t : ℕ) (x : BitString),
      condK U (f^[tapeSuccesses w t] x) x ≤ (Nat.size t : ℕ∞) + (c : ℕ∞)) ∧
    ∀ x : BitString,
      ¬ ∃ c : ℕ, ∀ t : ℕ, condK U (tapeCopyState w t x) x ≤ plainKNat U t + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_iterate_le_size U hU f hf
  refine ⟨⟨c, fun t x => (hc _ x).trans ?_⟩, MLRandom_copy_breaks_count U hU hw⟩
  gcongr
  exact Nat.size_le_size (tapeSuccesses_le w t)

/-- `Statement:` for an optimal `U`, a Martin-Löf random fair tape `w` and every `x`, no `c` has
`condK U (tapeCopyState w t x) x ≤ Nat.size t + c` for all `t`. -/
theorem MLRandom_copy_breaks_size (U : Map) (hU : isOptimalConditional U)
    {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) (x : BitString) :
    ¬ ∃ c : ℕ, ∀ t : ℕ, condK U (tapeCopyState w t x) x ≤ (Nat.size t : ℕ∞) + (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨c2, h2⟩ := plainK_le_condK_append U hU x
  have ht := brudno_fair_of_MLRandom U hU hw
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 2 : ℝ) < ((plainK U (_root_.cantorPrefix w N)).toNat : ℝ) / N :=
    ht.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
  set m := N0 + c + c2 + 8 with hm
  set k := 2 * m with hk
  have hub : plainK U (_root_.cantorPrefix w (2 ^ k)) ≤ ((k + 1 + c + c2 : ℕ) : ℕ∞) := by
    calc plainK U (_root_.cantorPrefix w (2 ^ k))
        ≤ condK U (tapeCopyState w (2 ^ k) x) x + c2 := h2 _
      _ ≤ ((Nat.size (2 ^ k) : ℕ∞) + c) + c2 := by gcongr; exact hc _
      _ = ((k + 1 + c + c2 : ℕ) : ℕ∞) := by rw [Nat.size_pow]; push_cast; ring
  have hfin : (plainK U (_root_.cantorPrefix w (2 ^ k))).toNat ≤ k + 1 + c + c2 := by
    have := (ENat.toNat_le_toNat hub (ENat.natCast_ne_top _))
    exact this.trans_eq (ENat.toNat_natCast _)
  have hmm : m < 2 ^ m := Nat.lt_two_pow_self
  have hsq : 2 ^ k = 2 ^ m * 2 ^ m := by rw [hk, two_mul, pow_add]
  have hbig : 2 * (k + 1 + c + c2) < 2 ^ k := by
    rw [hsq]
    have h1 : m * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hmm.le hmm.le
    have h2 : 2 * (k + 1 + c + c2) < m * m := by
      rw [hk]; nlinarith
    omega
  have hN : N0 ≤ 2 ^ k := by omega
  have hlt := hN0 _ hN
  have hpos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  rw [lt_div_iff₀ (by exact_mod_cast hpos)] at hlt
  have : ((plainK U (_root_.cantorPrefix w (2 ^ k))).toNat : ℝ) ≤ (k + 1 + c + c2 : ℕ) := by
    exact_mod_cast hfin
  have hb : ((2 * (k + 1 + c + c2) : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hbig
  push_cast at hb this hlt
  linarith

/-- `Statement:` for an optimal `U`, a computable `f` and a Martin-Löf random fair tape `w`, against
the one bound `Nat.size t + c`: some `c` has `condK U (f^[tapeSuccesses w t] x) x ≤ Nat.size t + c`
for all `t` and `x`; and for every `x` no `c` has `condK U (tapeCopyState w t x) x ≤ Nat.size t + c`
for all `t`. -/
theorem clock_vs_copy_size (U : Map) (hU : isOptimalConditional U) (f : BitString → BitString)
    (hf : Computable f) {w : ℕ → Bool} (hw : MLRandom (trials (1 / 2) (by norm_num)) w) :
    (∃ c : ℕ, ∀ (t : ℕ) (x : BitString),
      condK U (f^[tapeSuccesses w t] x) x ≤ (Nat.size t : ℕ∞) + (c : ℕ∞)) ∧
    ∀ x : BitString,
      ¬ ∃ c : ℕ, ∀ t : ℕ, condK U (tapeCopyState w t x) x ≤ (Nat.size t : ℕ∞) + (c : ℕ∞) :=
  ⟨(clock_vs_copy U hU f hf hw).1, MLRandom_copy_breaks_size U hU hw⟩

/-! ### § IV. The ensemble at depth `t` -/

/-- `Statement:` for an optimal `U`, some `c` has, for every `t` and `x`, a bit string `s` of length
`t` with `t ≤ condK U (x ++ s) x + c`. -/
theorem ensemble_copy_has_heavy_branch (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ (t : ℕ) (x : BitString), ∃ s : BitString, s.length = t ∧
      (t : ℕ∞) ≤ condK U (x ++ s) x + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_le_condK_append U hU
  refine ⟨c, fun t x => ?_⟩
  obtain ⟨s, hs, hlo⟩ := exists_incompressible_string U x t
  exact ⟨s, hs, hlo.trans (hc s x)⟩

/-- `Statement:` CONTROL for § IV on the clock: for an optimal `U` and a computable `f`, one `c` has
`condK U (f^[tapeSuccesses w t] x) x ≤ Nat.size t + c` for every tape `w`, every `t` and every `x`. -/
example (U : Map) (hU : isOptimalConditional U) (f : BitString → BitString) (hf : Computable f) :
    ∃ c : ℕ, ∀ (t : ℕ) (x : BitString) (w : ℕ → Bool),
      condK U (f^[tapeSuccesses w t] x) x ≤ (Nat.size t : ℕ∞) + (c : ℕ∞) := by
  obtain ⟨c, hc⟩ := condK_iterate_le_size U hU f hf
  refine ⟨c, fun t x w => (hc _ x).trans ?_⟩
  gcongr
  exact Nat.size_le_size (tapeSuccesses_le w t)

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms condK_read_le_condK
#print axioms condK_read_le_plainK
#print axioms tapeCopyState
#print axioms condK_le_condK_append
#print axioms plainK_le_condK_append
#print axioms copy_within_const
#print axioms MLRandom_copy_breaks_count
#print axioms bot_copy_within_count
#print axioms copy_within_count_of_computable
#print axioms tapeSuccesses
#print axioms tapeSuccesses_le
#print axioms clock_vs_copy
#print axioms MLRandom_copy_breaks_size
#print axioms clock_vs_copy_size
#print axioms ensemble_copy_has_heavy_branch
end PurityCheck
