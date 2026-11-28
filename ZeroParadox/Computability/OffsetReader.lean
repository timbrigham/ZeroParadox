-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the offset reader (decode a program from the tape at offset `k` with `gapDecode`, run it with `codeStep`), its law at every fixed offset, its run as a valid trace, and the prefix (history) order on machine runs. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Computability.GapDecoder
import ZeroParadox.Computability.UniversalChoiceFree
import ZeroParadox.Computability.Occurrence
import Mathlib.Tactic

/-!
# The offset reader: a program read off a tape at an offset, and the history order on its runs

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I the reader `readAt` and its law at a fixed offset; § II its run as a `Motion.IsRun`; § III every
code at some offset, almost surely; § IV the two dial variants; § V the prefix (history) order.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open MeasureTheory Filter Nat.Partrec Nat.Partrec.Code

/-! ### § I. The reader at a fixed offset

`Reading:` the configuration in Tim's mapping (2026-11-28): tape = any tape, head = the offset `k`,
rule = one fixed decoder (`gapDecode`, a choice, `ZeroParadox/Computability/GapDecoder.lean`) and one
fixed stepper (`codeStep`, `ZeroParadox/Computability/UniversalChoiceFree.lean`). The time offset is
the left shift `shiftTape k`, a symmetry of every coin (`trials_map_shift`). Prior art: Shen,
Uspensky, Vereshchagin § 4.1 (`trials_gapDecode_pos`). -/

/-- `Statement:` the code `gapDecode` reads from the subtape of `w` starting at offset `k`. -/
noncomputable def readAt (k : ℕ) (w : ℕ → Bool) : Option Code := gapDecode (shiftTape k w)

/-- `Statement:` `gapDecode w = some c` iff, for some `f`, `w` is `true` at `f` and `false` below
it, `true` at `f + 1 + encode c`, and `false` strictly between; both directions. -/
theorem gapDecode_eq_some_iff (w : ℕ → Bool) (c : Code) :
    gapDecode w = some c ↔ ∃ f, (w f = true ∧ ∀ i < f, w i = false) ∧
      w (f + 1 + Encodable.encode c) = true ∧ ∀ i < Encodable.encode c, w (f + 1 + i) = false := by
  unfold gapDecode
  constructor
  · intro h
    by_cases hw : ∃ k, w k = true
    · simp only [hw, ↓reduceDIte] at h
      by_cases hg : ∃ j, w (Nat.find hw + 1 + j) = true
      · simp only [hg, ↓reduceDIte, Option.some.injEq] at h
        have hj : Nat.find hg = Encodable.encode c := by rw [← h, Denumerable.encode_ofNat]
        refine ⟨Nat.find hw, ⟨Nat.find_spec hw, fun i hi => ?_⟩, ?_, fun i hi => ?_⟩
        · simpa using Nat.find_min hw hi
        · rw [← hj]; exact Nat.find_spec hg
        · simpa using Nat.find_min hg (hj ▸ hi)
      · simp only [hg, ↓reduceDIte] at h; cases h
    · simp only [hw, ↓reduceDIte] at h; cases h
  · rintro ⟨f, ⟨hf, hlt⟩, hj, hjlt⟩
    have hw : ∃ k, w k = true := ⟨f, hf⟩
    have hfind : Nat.find hw = f :=
      (Nat.find_eq_iff hw).2 ⟨hf, fun i hi => by simp [hlt i hi]⟩
    have hg : ∃ j, w (Nat.find hw + 1 + j) = true := ⟨Encodable.encode c, hfind ▸ hj⟩
    simp only [hw, hg, ↓reduceDIte, Option.some.injEq]
    have : Nat.find hg = Encodable.encode c :=
      (Nat.find_eq_iff hg).2 ⟨hfind ▸ hj, fun i hi => by rw [hfind, hjlt i hi]; simp⟩
    rw [this, Denumerable.ofNat_encode]

/-- `Statement:` the event `{w | gapDecode w = some c}` is measurable. -/
theorem measurableSet_gapDecode_eq_some (c : Code) :
    MeasurableSet {w : ℕ → Bool | gapDecode w = some c} := by
  have hc : ∀ n b, MeasurableSet {w : ℕ → Bool | w n = b} := fun n b => by
    have h := (measurable_pi_apply n : Measurable fun w : ℕ → Bool => w n)
      (measurableSet_singleton b)
    exact h
  have e : {w : ℕ → Bool | gapDecode w = some c} = ⋃ f,
      (({w | w f = true} ∩ ⋂ i ∈ Finset.range f, {w : ℕ → Bool | w i = false}) ∩
        ({w | w (f + 1 + Encodable.encode c) = true} ∩
          ⋂ i ∈ Finset.range (Encodable.encode c), {w : ℕ → Bool | w (f + 1 + i) = false})) := by
    ext w; simp [gapDecode_eq_some_iff]
  rw [e]
  exact MeasurableSet.iUnion fun f =>
    ((hc _ _).inter (Finset.measurableSet_biInter _ fun i _ => hc i false)).inter
      ((hc _ _).inter (Finset.measurableSet_biInter _ fun i _ => hc _ false))

/-- `Statement:` for every `p ≤ 1`, offset `k` and code `c`, the `trials p hp`-mass of the tapes
read as `c` at offset `k` is the mass of `{w | gapDecode w = some c}`, which does not mention `k`. -/
theorem trials_readAt_eq (p : NNReal) (hp : p ≤ 1) (k : ℕ) (c : Code) :
    trials p hp {w | readAt k w = some c} = trials p hp {w | gapDecode w = some c} := by
  have h := congrArg (fun μ : Measure (ℕ → Bool) => μ {w | gapDecode w = some c})
    (trials_map_shift p hp k)
  rw [Measure.map_apply (measurable_shiftTape k) (measurableSet_gapDecode_eq_some c)] at h
  exact h

/-- `Statement:` if `0 < p < 1`, at every offset `k` every code `c` is read with positive
`trials p hp`-mass. -/
theorem trials_readAt_pos (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c : Code) : 0 < trials p hp {w | readAt k w = some c} := by
  rw [trials_readAt_eq p hp k c]
  exact trials_gapDecode_pos p hp hp0 hp1 c

-- Statement: CONTROL, the all-false tape, ⊥ of `ℕ → Bool` in the pointwise order, reads no program
--   at any offset; the all-true tape, ⊤ of `ℕ → Bool`, reads `Code.zero` at every offset.
example (k : ℕ) : readAt k (⊥ : ℕ → Bool) = Option.none ∧ readAt k (⊤ : ℕ → Bool) = some Code.zero :=
  ⟨gapDecode_poles.1, gapDecode_poles.2⟩

-- Statement: CONTROL, `0 < p` is load-bearing: at `p = 0` almost every tape reads nothing at every
--   offset (`trials 0 hp` is the Dirac mass at ⊥ of `ℕ → Bool`, `trials_zero_eq_dirac`).
example (hp : (0 : NNReal) ≤ 1) : trials 0 hp {w | ∀ k, readAt k w = Option.none} = 1 := by
  rw [trials_zero_eq_dirac]
  exact Measure.dirac_apply_of_mem fun _ => gapDecode_poles.1

-- Statement: CONTROL, `p < 1` is load-bearing: at `p = 1`, at every offset `Code.succ` is read on a
--   `trials 1 hp`-null set.
example (hp : (1 : NNReal) ≤ 1) (k : ℕ) : trials 1 hp {w | readAt k w = some Code.succ} = 0 := by
  rw [trials_one_eq_dirac, Measure.dirac_apply, Set.indicator_of_notMem]
  show ¬ readAt k ⊤ = some Code.succ
  rw [show readAt k ⊤ = some Code.zero from gapDecode_poles.2]
  simp

/-! ### § II. The run of the code read -/

/-- `Statement:` running `t + 1` steps is one `codeStep` after `t` steps. -/
theorem codeRun_succ_eq_step (t : ℕ) (s : CodeState) :
    codeRun (t + 1) s = codeStep (codeRun t s) :=
  codeRun_add t 1 s

/-- `Statement:` for every state `s`, `t ↦ codeRun t s` is a run of `Motion.ofFun codeStep`. -/
theorem codeRun_isRun (s : CodeState) : (Motion.ofFun codeStep).IsRun (fun t => codeRun t s) :=
  fun t => codeRun_succ_eq_step t s

/-- `Statement:` every run `r` of `Motion.ofFun codeStep` is `t ↦ codeRun t (r 0)`. -/
theorem isRun_codeStep_eq {r : ℕ → CodeState} (hr : (Motion.ofFun codeStep).IsRun r) :
    r = fun t => codeRun t (r 0) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : r (t + 1) = codeStep (r t) := hr t
    rw [h, ih, codeRun_succ_eq_step]

/-- `Statement:` the reader's configurations: if offset `k` reads `c`, the run of `codeStep` from
`ev c n halt`; `none` if nothing is read. -/
noncomputable def readerRun (k n : ℕ) (w : ℕ → Bool) : Option (ℕ → CodeState) :=
  (readAt k w).map fun c t => codeRun t (.ev c n .halt)

/-- `Statement:` if offset `k` of `w` reads `c`, the reader's configurations `r` form a run of
`Motion.ofFun codeStep` starting at `ev c n halt`, and `r` reaches `done x` iff `x ∈ eval c n`. -/
theorem readerRun_isRun (k n : ℕ) (w : ℕ → Bool) (c : Code) (hc : readAt k w = some c) :
    ∃ r, readerRun k n w = some r ∧ (Motion.ofFun codeStep).IsRun r ∧ r 0 = .ev c n .halt ∧
      ∀ x, (∃ t, r t = .done x) ↔ x ∈ eval c n :=
  ⟨_, by simp [readerRun, hc], codeRun_isRun _, rfl, codeRun_halts_iff c n⟩

/-- `Statement:` `codeStep` as a step function: `none` exactly at `done`. -/
def codeStepOpt : CodeState → Option CodeState
  | .ev c n k => some (codeStep (.ev c n k))
  | .ret v k => some (codeStep (.ret v k))
  | .done _ => Option.none

/-- `Statement:` `b ∈ codeStepOpt a` gives `codeStep a = b`. -/
theorem codeStep_of_mem_codeStepOpt {a b : CodeState} (h : b ∈ codeStepOpt a) :
    codeStep a = b := by
  cases a with
  | ev c n k => exact Option.some_inj.1 h
  | ret v k => exact Option.some_inj.1 h
  | done v => cases h

/-- `Statement:` `s` reaches `done x` under `codeStepOpt` (`StateTransition.Reaches`) iff some
`codeRun t s` is `done x`; both directions. -/
theorem codeStepOpt_reaches_done_iff (s : CodeState) (x : ℕ) :
    StateTransition.Reaches codeStepOpt s (.done x) ↔ ∃ t, codeRun t s = .done x := by
  constructor
  · intro h
    suffices H : ∀ b, StateTransition.Reaches codeStepOpt s b → ∃ t, codeRun t s = b from H _ h
    intro b hb
    induction hb with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, by rw [codeRun_succ_eq_step, ht]; exact codeStep_of_mem_codeStepOpt hbc⟩
  · rintro ⟨t, ht⟩
    induction t generalizing s with
    | zero =>
      have hs : s = .done x := ht
      subst hs
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      cases s with
      | done v => exact ih (.done v) ht
      | ev c n k => exact Relation.ReflTransGen.head rfl (ih _ ht)
      | ret v k => exact Relation.ReflTransGen.head rfl (ih _ ht)

/-- `Statement:` `done x` is a value of `StateTransition.eval codeStepOpt` (UP of
`runMotion codeStepOpt`) at `ev c n halt` iff `x ∈ eval c n`; both directions. -/
theorem mem_eval_codeStepOpt_iff (c : Code) (n x : ℕ) :
    CodeState.done x ∈ StateTransition.eval codeStepOpt (.ev c n .halt) ↔ x ∈ eval c n := by
  rw [StateTransition.mem_eval, codeStepOpt_reaches_done_iff, codeRun_halts_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

-- Statement: CONTROL, the two run forms differ on a halting code: `Code.zero` on input `0` has a run
--   of `Motion.ofFun codeStep` from `ev zero 0 halt` (it stutters at `done 0`), and no run of
--   `runMotion codeStepOpt` starts there (`runMotion_run_diverges`: an infinite run of `runMotion`
--   never halts).
example : (Motion.ofFun codeStep).IsRun (fun t => codeRun t (.ev .zero 0 .halt)) ∧
    ¬ ∃ r, (runMotion codeStepOpt).IsRun r ∧ r 0 = .ev .zero 0 .halt := by
  refine ⟨codeRun_isRun _, ?_⟩
  rintro ⟨r, hr, h0⟩
  apply (runMotion_run_diverges codeStepOpt hr).2
  rw [h0]
  exact Part.dom_iff_mem.2 ⟨_, (mem_eval_codeStepOpt_iff _ _ 0).2 (Part.mem_some 0)⟩

-- Reading: the stepper is the corpus's `codeStep`, not Mathlib's `Code.eval`, because a run needs
--   configurations: `Code.eval` returns only the value. The trace form is
--   `Motion.IsRun` (`ZeroParadox/Die.lean` § VI): with the total step `codeStep` every program has a
--   run, unique (`isRun_codeStep_eq`), and a halting one stutters at `done`; halting itself is
--   arrival at `done` in `runMotion codeStepOpt` (`mem_eval_codeStepOpt_iff`), the form the control
--   above shows `IsRun` of `runMotion` misses. Uniqueness is because the step is a FUNCTION, not
--   because of the stutter. "Execution := a valid trace exists" is a candidate definition only, not
--   adopted here (Tim's ruling, pending).

/-! ### § III. Every program at some offset, almost surely -/

/-- `Statement:` for `fairTape`-almost every `w`, every code `c` is read at infinitely many
offsets `k`. -/
theorem reads_every_code_ae :
    ∀ᵐ w ∂fairTape, ∀ c : Code, ∃ᶠ k in atTop, readAt k w = some c := by
  filter_upwards [fairTape_disjunctive_ae] with w hw c
  refine (hw (Encodable.encode c + 2) fun i => gapWitness (Encodable.encode c) i).mono
    fun k hk => ?_
  show gapDecode (shiftTape k w) = some c
  rw [gapDecode_of_mem_cyl _ _ (fun i hi => hk ⟨i, hi⟩), Denumerable.ofNat_encode]

/-- `Statement:` if `0 < p < 1`, at each fixed offset `k` the mass of reading `c` is below one. -/
theorem trials_readAt_lt_one (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ)
    (c : Code) : trials p hp {w | readAt k w = some c} < 1 := by
  obtain ⟨c', hne⟩ : ∃ c', c' ≠ c := by
    by_cases h : c = Code.zero
    · exact ⟨Code.succ, by rw [h]; exact Code.noConfusion⟩
    · exact ⟨Code.zero, fun e => h e.symm⟩
  have hmeas : ∀ d, MeasurableSet {w : ℕ → Bool | readAt k w = some d} := fun d =>
    measurable_shiftTape k (measurableSet_gapDecode_eq_some d)
  have hdisj : Disjoint {w : ℕ → Bool | readAt k w = some c} {w | readAt k w = some c'} :=
    Set.disjoint_left.2 fun w h h' => hne (Option.some.inj (h'.symm.trans h))
  have hsum : trials p hp {w | readAt k w = some c} + trials p hp {w | readAt k w = some c'} ≤ 1 := by
    rw [← measure_union hdisj (hmeas c')]
    exact prob_le_one
  calc trials p hp {w | readAt k w = some c}
      < trials p hp {w | readAt k w = some c} + trials p hp {w | readAt k w = some c'} :=
        ENNReal.lt_add_right (measure_ne_top _ _)
          (trials_readAt_pos p hp hp0 hp1 k c').ne'
    _ ≤ 1 := hsum

-- Statement: for the fair coin and any code `c`: almost every tape reads `c` at some offset, and at
--   each fixed offset the mass of reading `c` is below one.
example (c : Code) : (∀ᵐ w ∂fairTape, ∃ k, readAt k w = some c) ∧
    ∀ k, fairTape {w | readAt k w = some c} < 1 :=
  ⟨reads_every_code_ae.mono fun _ hw => (hw c).exists,
    fun k => trials_readAt_lt_one _ _ (by norm_num) (by norm_num) k c⟩
-- Reading: the fence. An offset chosen AFTER seeing the tape (the first `k` reading `c`) is a
--   function of the tape, not a fixed `k`; `trials_readAt_eq` and `trials_readAt_pos` are about fixed
--   offsets and say nothing about it, and the tape read from such an offset starts with `c` by
--   construction. The almost-sure statement rests on disjunctiveness (`fairTape_disjunctive_ae`,
--   `ZeroParadox/Information/Disjunctive.lean`), the law at a fixed offset on `trials_map_shift`.

-- Statement: CONTROL, at `p = 1` no offset of ⊤ of `ℕ → Bool` reads `Code.succ`, so the almost-sure
--   form fails for `trials 1 hp` (the Dirac mass at ⊤, `trials_one_eq_dirac`).
example (k : ℕ) : readAt k (⊤ : ℕ → Bool) ≠ some Code.succ := by
  rw [show readAt k ⊤ = some Code.zero from gapDecode_poles.2]
  simp

/-! ### § IV. The two dial variants -/

/-- `Statement:` offset `k` of `w` reads `c` iff the waiting computation of the subtape from `k`
halts at some step `f` and, after it, `w` has `encode c` falses and then a `true`; both
directions. -/
theorem readAt_eq_some_iff_results (k : ℕ) (w : ℕ → Bool) (c : Code) :
    readAt k w = some c ↔ ∃ f, Computation.Results (NInf.toComp (NInf.det (shiftTape k w))) () f ∧
      w (k + (f + 1 + Encodable.encode c)) = true ∧
      ∀ i < Encodable.encode c, w (k + (f + 1 + i)) = false := by
  show gapDecode (shiftTape k w) = some c ↔ _
  rw [gapDecode_eq_some_iff]
  simp only [toComp_det_results_iff]
  rfl

/-- `Statement:` the waiting computation of the subtape from `k` halts at step `0` iff `w k = true`;
both directions. -/
theorem firstRead_results_iff (k : ℕ) (w : ℕ → Bool) :
    Computation.Results (NInf.toComp (NInf.det (shiftTape k w))) () 0 ↔ w k = true := by
  rw [toComp_det_results_iff]
  simp [shiftTape]

/-- `Statement:` for every `p ≤ 1` and offset `k`, the `trials p hp`-mass of the tapes whose
waiting computation from `k` halts at step `0` is `p`. -/
theorem trials_firstRead (p : NNReal) (hp : p ≤ 1) (k : ℕ) :
    trials p hp {w | Computation.Results (NInf.toComp (NInf.det (shiftTape k w))) () 0} = p := by
  have e : {w : ℕ → Bool | Computation.Results (NInf.toComp (NInf.det (shiftTape k w))) () 0} =
      fires k := by
    ext w; exact firstRead_results_iff k w
  rw [e, trials_fires]

-- Statement: one way: if offset `k` reads a code, the subtape from `k` is not ⊥ of `ℕ → Bool`
--   (`exists_startBit_iff`) and its waiting computation terminates.
example (k : ℕ) (w : ℕ → Bool) (c : Code) (h : readAt k w = some c) :
    shiftTape k w ≠ ⊥ ∧ (NInf.toComp (NInf.det (shiftTape k w))).Terminates := by
  obtain ⟨f, ⟨hf, -⟩, -⟩ := (gapDecode_eq_some_iff _ c).1 h
  exact ⟨(exists_startBit_iff _).1 ⟨f, hf⟩, (toComp_det_terminates_iff _).2 ⟨f, hf⟩⟩
-- Statement: CONTROL, the converse fails: the tape `true` only at `0` fires at offset `0` and reads
--   nothing there (no second `true`).
example : (NInf.toComp (NInf.det (shiftTape 0 fun i => decide (i = 0)))).Terminates ∧
    readAt 0 (fun i => decide (i = 0)) = Option.none := by
  refine ⟨(toComp_det_terminates_iff _).2 ⟨0, rfl⟩, ?_⟩
  cases h : readAt 0 (fun i => decide (i = 0)) with
  | none => rfl
  | some c =>
    obtain ⟨f, -, hj, -⟩ := (gapDecode_eq_some_iff _ c).1 h
    simp [shiftTape] at hj
-- Statement: CONTROL, reading does not force firing AT `k`: the tape `true` only at `1` and `2`
--   reads a code at offset `0`, and its waiting computation from `0` does not halt at step `0`.
example : (∃ c, readAt 0 (fun i => decide (i = 1 ∨ i = 2)) = some c) ∧
    ¬ Computation.Results
      (NInf.toComp (NInf.det (shiftTape 0 fun i => decide (i = 1 ∨ i = 2)))) () 0 := by
  refine ⟨⟨Denumerable.ofNat Code 0, ?_⟩, ?_⟩
  · rw [show readAt 0 (fun i => decide (i = 1 ∨ i = 2)) =
        gapDecode (shiftTape 0 fun i => decide (i = 1 ∨ i = 2)) from rfl, gapDecode_eq_some_iff]
    refine ⟨1, ⟨by decide, fun i hi => ?_⟩, ?_, fun i hi => ?_⟩
    · interval_cases i; decide
    · simp [shiftTape, Denumerable.encode_ofNat]
    · simp [Denumerable.encode_ofNat] at hi
  · rw [firstRead_results_iff]; decide
-- Reading: two candidate dials, both built, related, neither chosen (ruling 130; which is THE dial
--   is Tim's call). (i) The coin chooses WHICH program: the law `c ↦ trials p hp {readAt k w = some c}`
--   (`trials_readAt_eq`, `trials_readAt_pos`). (ii) Halting on the first read: the waiting
--   computation from `k` halts at step `0` with mass `p` (`trials_firstRead`), the firing at `k`;
--   in the slot chart, `toComp_det_results_iff_slotRun` (`ZeroParadox/Information/TapeHalting.lean`).
--   Three events at `k`: (A) firing exactly at `k`, halting at step `0`; (B) halting at some step
--   from `k` (`Terminates`); (C) reading a code. Directions: (C) ⇒ (B) (the first `example` above);
--   (A) ⇒ (B) (`Computation.Results.terminates`). Neither (C) ⇒ (A) (the tape `true` only at `1` and `2`, control just
--   above) nor (A) ⇒ (C) (the tape `true` only at `0`, which fires at `0` and reads nothing; its
--   control). Exact relation (`readAt_eq_some_iff_results`, both directions): reading `c` at `k` is
--   the waiting computation from `k` halting at its first firing `f` (WHEN, any `f`, not only `0`),
--   followed by a gap of `encode c` falses and a `true` (WHAT).

/-! ### § V. The history (prefix) order on machine runs -/

/-- `Statement:` lists of `α`, ordered by prefix (`<+:`). -/
def PrefixHist (α : Type*) := List α

instance (α : Type*) : PartialOrder (PrefixHist α) where
  le a b := List.IsPrefix (a : List α) (b : List α)
  le_refl a := List.prefix_refl (a : List α)
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := h1.eq_of_length (le_antisymm h1.length_le h2.length_le)

instance (α : Type*) : OrderBot (PrefixHist α) where
  bot := ([] : List α)
  bot_le _ := List.nil_prefix

/-- `Statement:` appending one entry is a cover in the prefix order. -/
theorem prefixHist_append_covBy {α : Type*} (l : List α) (a : α) :
    @CovBy (PrefixHist α) _ l (l ++ [a]) := by
  constructor
  · refine lt_of_le_of_ne (α := PrefixHist α) (List.prefix_append l [a]) ?_
    intro h; have := congrArg List.length h; simp at this
  · intro c h1 h2
    have a1 : l <+: (c : List α) := le_of_lt (α := PrefixHist α) h1
    have b1 : l ≠ c := ne_of_lt (α := PrefixHist α) h1
    have a2 : (c : List α) <+: l ++ [a] := le_of_lt (α := PrefixHist α) h2
    have b2 : (c : List α) ≠ l ++ [a] := ne_of_lt (α := PrefixHist α) h2
    have l1 : l.length < List.length (α := α) c :=
      lt_of_le_of_ne a1.length_le (fun e => b1 (a1.eq_of_length e))
    have l2 : List.length (α := α) c < (l ++ [a]).length :=
      lt_of_le_of_ne a2.length_le (fun e => b2 (a2.eq_of_length e))
    simp at l2; omega

/-- `Statement:` `l` is a valid partial run of `f`: each consecutive pair `(a, b)` has `f a = some b`. -/
def ValidHist {σ : Type*} (f : σ → Option σ) (l : List σ) : Prop :=
  l.IsChain fun a b => b ∈ f a

/-- `Statement:` if `l` is a valid partial run of `f` with last entry `x`, `l ++ [a]` is valid iff
`f x = some a`; both directions. -/
theorem validHist_append_iff {σ : Type*} (f : σ → Option σ) {l : List σ} {x : σ}
    (hx : l.getLast? = some x) (hl : ValidHist f l) (a : σ) :
    ValidHist f (l ++ [a]) ↔ f x = some a := by
  unfold ValidHist
  rw [List.isChain_append]
  constructor
  · rintro ⟨-, -, h⟩
    exact h x hx a rfl
  · intro h
    refine ⟨hl, List.isChain_singleton a, fun y hy z hz => ?_⟩
    rw [hx] at hy
    cases hy
    cases hz
    exact h

/-- `Statement:` a valid partial run `l` of `f` with last entry `x` has at most one valid one-step
extension, and has one iff `f x ≠ none`; each extension covers `l` in the prefix order. -/
theorem validHist_extend {σ : Type*} (f : σ → Option σ) {l : List σ} {x : σ}
    (hx : l.getLast? = some x) (hl : ValidHist f l) :
    (∀ a b, ValidHist f (l ++ [a]) → ValidHist f (l ++ [b]) → a = b) ∧
    ((∃ a, ValidHist f (l ++ [a])) ↔ f x ≠ Option.none) ∧
    ∀ a, ValidHist f (l ++ [a]) → @CovBy (PrefixHist σ) _ l (l ++ [a]) := by
  refine ⟨fun a b ha hb => ?_, ⟨fun ⟨a, ha⟩ h => ?_, fun h => ?_⟩,
    fun a _ => prefixHist_append_covBy l a⟩
  · rw [validHist_append_iff f hx hl] at ha hb
    exact Option.some_inj.1 (ha.symm.trans hb)
  · rw [validHist_append_iff f hx hl, h] at ha
    cases ha
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨a, (validHist_append_iff f hx hl a).2 ha⟩

-- Statement: the empty history is ⊥ of the prefix order, every one-entry history is a valid
--   partial run of every `f`, and it covers the empty history.
example {σ : Type*} (f : σ → Option σ) (a : σ) :
    ((⊥ : PrefixHist σ) : List σ) = [] ∧ ValidHist f [a] ∧ @CovBy (PrefixHist σ) _ ⊥ [a] :=
  ⟨rfl, List.isChain_singleton a, prefixHist_append_covBy [] a⟩
-- Statement: at ⊥ of the prefix order the step function constrains nothing: for EVERY `f` on `Bool`,
--   the empty history has two valid covers, `[false]` and `[true]`, neither a prefix of the other.
example (f : Bool → Option Bool) :
    ValidHist f [false] ∧ ValidHist f [true] ∧
    @CovBy (PrefixHist Bool) _ ⊥ [false] ∧ @CovBy (PrefixHist Bool) _ ⊥ [true] ∧
    ¬ ([false] : List Bool) <+: [true] ∧ ¬ ([true] : List Bool) <+: [false] := by
  refine ⟨List.isChain_singleton _, List.isChain_singleton _, prefixHist_append_covBy [] _,
    prefixHist_append_covBy [] _, ?_, ?_⟩ <;> decide
-- Statement: above ⊥ of the prefix order, with a FIXED start configuration `x`, any two valid partial
--   runs of `f` starting at `x` are comparable: one is a prefix of the other.
example {σ : Type*} (f : σ → Option σ) (x : σ) (l₁ l₂ : List σ) (h₁ : ValidHist f l₁)
    (h₂ : ValidHist f l₂) (e₁ : l₁.head? = some x) (e₂ : l₂.head? = some x) :
    l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  induction l₁ generalizing x l₂ with
  | nil => simp at e₁
  | cons a t ih =>
    cases l₂ with
    | nil => simp at e₂
    | cons b u =>
      simp only [List.head?_cons, Option.some.injEq] at e₁ e₂
      subst e₁; subst e₂
      cases t with
      | nil => exact Or.inl ⟨u, rfl⟩
      | cons c t' =>
        cases u with
        | nil => exact Or.inr ⟨c :: t', rfl⟩
        | cons d u' =>
          obtain ⟨hac, ht⟩ := List.isChain_cons_cons.1 h₁
          obtain ⟨had, hu⟩ := List.isChain_cons_cons.1 h₂
          obtain rfl : c = d := Option.some_inj.1 ((Option.mem_def.1 hac).symm.trans had)
          rcases ih c (c :: u') ht hu rfl rfl with ⟨s, hs⟩ | ⟨s, hs⟩
          · exact Or.inl ⟨s, by rw [List.cons_append, hs]⟩
          · exact Or.inr ⟨s, by rw [List.cons_append, hs]⟩
-- Reading: the history order has two faces. At the empty history, ⊥ of the prefix order, there is no
--   last configuration, so `f` constrains nothing and the first step fans out, one valid cover per
--   configuration: the first step is a choice of start (the two `example`s above). Above it, a
--   history with a last configuration has at most one valid extension, exactly one unless halted
--   (`validHist_extend`), so from a fixed start the valid histories form a chain (the `example` just
--   above). The snap's shape IN THIS CHART is the cover above ⊥ of the prefix order, the one step the
--   function does not determine. No `=` is stated between the empty history and ⊥ of any other
--   carrier (`c₀`, ⊥ of `MachinePhase`; ⊥ of `ℕ → Bool`; ε₀ of `Ordinal`), as in
--   `ZeroParadox/Category/IgnoranceSeam.lean` § VII.

-- Statement: CONTROL, a configuration repeat: under the self-loop `() ↦ some ()` on `Unit` the history
--   `[()]` extends to `[(), ()]`, a cover in the prefix order, while the configuration does not move.
example : ValidHist (fun _ : Unit => some ()) [(), ()] ∧
    @CovBy (PrefixHist Unit) _ [()] [(), ()] ∧ (fun _ : Unit => some ()) () = some () :=
  ⟨List.isChain_pair.2 rfl, prefixHist_append_covBy [()] (), rfl⟩

-- Statement: CONTROL, a halted last configuration has no valid extension: under `_ ↦ none`, no
--   `[x, a]` is valid.
example {σ : Type*} (x a : σ) : ¬ ValidHist (fun _ : σ => (Option.none : Option σ)) [x, a] :=
  fun h => by cases List.isChain_pair.1 h

-- Statement: CONTROL, the function is load-bearing: under the always-true RELATION on `Bool`, the
--   history `[false]` has two distinct valid one-step extensions.
example : List.IsChain (fun _ _ : Bool => True) [false, false] ∧
    List.IsChain (fun _ _ : Bool => True) [false, true] ∧ [false, false] ≠ [false, true] :=
  ⟨List.isChain_pair.2 trivial, List.isChain_pair.2 trivial, by decide⟩
-- Reading: INVARIANT at ⊥ of the prefix order, CARRIER above it. On digit streams every history has
--   two upper covers, `w ++ [false]` and `w ++ [true]` (`ZeroParadox/Category/IgnoranceSeam.lean`
--   § VII): extending is a choice at every history. On the valid partial runs of a step FUNCTION the
--   two charts agree at ⊥ of the prefix order (the first step is a choice in both) and differ above it: a history with a last configuration has at most
--   one valid extension (`validHist_extend`). That single successor is due to the step being a
--   function, not to a fixed point; a self-loop still extends the history by a cover (control above).
--   Backward is `List.dropLast` in both, always single-valued. The order is the prefix order on finite
--   sequences.

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms readAt
#print axioms gapDecode_eq_some_iff
#print axioms measurableSet_gapDecode_eq_some
#print axioms trials_readAt_eq
#print axioms trials_readAt_pos
#print axioms codeRun_succ_eq_step
#print axioms codeRun_isRun
#print axioms isRun_codeStep_eq
#print axioms readerRun
#print axioms readerRun_isRun
#print axioms codeStepOpt
#print axioms codeStep_of_mem_codeStepOpt
#print axioms codeStepOpt_reaches_done_iff
#print axioms mem_eval_codeStepOpt_iff
#print axioms reads_every_code_ae
#print axioms trials_readAt_lt_one
#print axioms readAt_eq_some_iff_results
#print axioms firstRead_results_iff
#print axioms trials_firstRead
#print axioms PrefixHist
#print axioms prefixHist_append_covBy
#print axioms ValidHist
#print axioms validHist_append_iff
#print axioms validHist_extend
end PurityCheck
