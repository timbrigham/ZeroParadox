import ZeroParadox.Information.Disjunctive
import ZeroParadox.Reals.OrderedField
import ZeroParadox.Settheory.Model
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# Two requirements: a first step at ⊥ of `L`, and a typical tape

Two HYPOTHESES of the general theorems: `BotHasFirstStep L`, a cover of ⊥ of a `ZPSemilattice L` in ZP-A's induced order
(AX-B1's form), and a tape typical for `trials p hp`: zero-block typical, Martin-Löf random (implies the first, § II), or
frequency of `true` tending to `p`. The general theorems discharge neither; each is discharged only at witnesses: the first at the carrier `Bool` (`bool_botHasFirstStep`),
the second, in its Martin-Löf form, for every `p` by existence (`exists_MLRandom`) and almost surely (`mlRandom_ae`; with the snap, `mlRandom_and_snap_ae`). § I–III: with `0 < p`
they give `t_snap_given_cover`'s full conclusion. § IV: binary expansion sends a tape to a dyadic rational iff it is eventually constant.
## Engineer's Take

When you look at the slot machine stuff what we are making the claim off is that at the bottom is infinitely complex, and we can take motion And/or distance being discreet... A step away from zero becomes statistically speaking effectively guaranteed to happen

I think the real argument isn't that tsnap happens, it's that the preconditions are meetable.

---
-/

namespace ZeroParadox

open MeasureTheory ProbabilityTheory Filter ZPSemilattice

/-! ## § I. Two hypotheses, one snap

`BotHasFirstStep` constrains the carrier `L`; `ZeroBlockTypical` constrains one tape. `φ : Bool → L`
is built from the cover's witness, and no map from ⊥ of `L` to a tape is claimed. -/

/-- `Statement:` ⊥ of `L` has a first step (a cover) in ZP-A's induced order, `zpSemilatticeSup`.
`Reading:` AX-B1's `HasFirstStep` form, carried as a hypothesis, never as a field. -/
def BotHasFirstStep (L : Type*) [ZPSemilattice L] : Prop :=
  letI := zpSemilatticeSup L; HasFirstStep (bot : L)

/-- `Statement:` the tape `w` avoids every zero-block test for `trials p hp` (`AvoidsTests`). -/
def ZeroBlockTypical (p : NNReal) (hp : p ≤ 1) (w : ℕ → Bool) : Prop :=
  AvoidsTests (ZeroBlockTest (trials p hp)) w

/-- `Statement:` a tape that fires infinitely often fires at some stage. -/
theorem fires_once_of_mem_limsup {w : ℕ → Bool} (h : w ∈ Filter.limsup fires Filter.atTop) :
    ∃ k, w k = true := by
  rw [mem_limsup_iff_frequently_mem] at h
  obtain ⟨k, -, hk⟩ := h.forall_exists_of_atTop 0
  exact ⟨k, hk⟩

/-- `Statement:` if ⊥ of `L` has a first step and the tape `w` fires at some stage (`hw`), some
`φ : Bool → L` makes `S := φ ∘ firedRun w hw` start at ⊥ of `L`, step at index 1, be a state
sequence, and carry `t_snap_given_cover`'s conclusion (the triple and `⊥ ⋖ S 1`). One way. The
cover `hcov` comes only through `φ true`, the cover's witness (`hcov_iff_phi_cover`). -/
theorem snap_of_firstStep_fires_once {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L)
    (w : ℕ → Bool) (hw : ∃ k, w k = true) :
    ∃ φ : Bool → L,
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1) := by
  obtain ⟨a, ha⟩ := hR1
  let φ : Bool → L := fun b => if b then a else bot
  have hφ1 : φ true ≠ bot := by
    letI := zpSemilatticeSup L
    exact fun h => ha.1.ne h.symm
  refine ⟨φ, ?_⟩
  intro S
  obtain ⟨hS0, hS1, hSeq, -⟩ := t_snap_of_fires_once φ rfl hφ1 w hw
  have hS1a : S 1 = a := by
    show φ (firedRun w hw 1) = a
    rw [(firedRun_spec w hw).2 0]; rfl
  have hcov : letI := zpSemilatticeSup L; S 0 ⋖ S 1 := by
    have e0 : S 0 = bot := hS0
    rw [e0, hS1a]; exact ha
  exact ⟨⟨hS0, hS1, hSeq⟩, t_snap_given_cover S hS0 hS1 hcov⟩

/-- `Statement:` if ⊥ of `L` has a first step and `w` is zero-block typical for `trials p hp` with
`0 < p`, then `w` fires (`hw`) and `snap_of_firstStep_fires_once`'s conclusion holds. One way.
`Reading:` CARRIER: the occurrence commitment's slot-chart hypothesis `hw` comes from typicality of
one tape, the cover from AX-B1's form on `L`; this theorem discharges neither (each is discharged
only at witnesses, module header), and a firing is not proved to
be an execution event (`ZeroParadox/Order/Snap.lean`). The firing step is the step at which the
waiting computation `toComp (det w)` halts (`toComp_det_results_iff_slotRun`); that is when, not what. -/
theorem snap_of_two_requirements {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (w : ℕ → Bool) (hR2 : ZeroBlockTypical p hp w) :
    ∃ (φ : Bool → L) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1) := by
  obtain ⟨φ, h⟩ := snap_of_firstStep_fires_once hR1 w
    (fires_once_of_mem_limsup (fires_io_of_avoids p hp hp0 _ (fun _ h => h) w hR2))
  exact ⟨φ, _, h⟩

/-- `Statement:` for a FIXED `φ` with `φ false = ⊥`, the run's `hcov` holds iff `φ true` covers ⊥ of
`L`; both directions. -/
theorem hcov_iff_phi_cover {L : Type*} [ZPSemilattice L] (φ : Bool → L)
    (hφ0 : φ false = bot) (w : ℕ → Bool) (hw : ∃ k, w k = true) :
    (letI := zpSemilatticeSup L; (φ ∘ firedRun w hw) 0 ⋖ (φ ∘ firedRun w hw) 1) ↔
      (letI := zpSemilatticeSup L; (bot : L) ⋖ φ true) := by
  have h0 : (φ ∘ firedRun w hw) 0 = bot := by simp [(firedRun_spec w hw).1, hφ0]
  have h1 : (φ ∘ firedRun w hw) 1 = φ true := by simp [(firedRun_spec w hw).2 0]
  rw [h0, h1]

/-- `Statement:` `BotHasFirstStep L` iff some `φ` has `φ false = ⊥` and `⊥ ⋖ φ true`. -/
theorem botHasFirstStep_iff_exists_phi {L : Type*} [ZPSemilattice L] :
    BotHasFirstStep L ↔
      ∃ φ : Bool → L, φ false = bot ∧ (letI := zpSemilatticeSup L; (bot : L) ⋖ φ true) := by
  constructor
  · rintro ⟨a, ha⟩; exact ⟨fun b => if b then a else bot, rfl, ha⟩
  · rintro ⟨φ, -, h⟩; exact ⟨φ true, h⟩

/-- `Statement:` `NNReal` with join `max` and ⊥ = 0 of `NNReal`; a definition, not an instance. -/
abbrev nnrealMaxZPS : ZPSemilattice NNReal where
  join := max
  bot := 0
  join_assoc := max_assoc
  join_comm := max_comm
  join_idem := max_self
  bot_join := fun _ => max_eq_right zero_le

/-- `Statement:` the zero-block typical tapes include the all-`true` tape at every `p ≤ 1`; the
`example` in `ZeroParadox/Information/CrossingTrials.lean` § VI, named. -/
theorem allTrue_zeroBlockTypical (p : NNReal) (hp : p ≤ 1) :
    ZeroBlockTypical p hp (fun _ => true) := by
  rintro U ⟨hμ, f, -, hf⟩ hmem
  have h1 := hμ 1
  rw [hf 1] at h1
  have hm : (fun _ => true : ℕ → Bool) ∈ zeroBlock (f 1).1 (f 1).2 := by
    rw [← hf 1]; exact Set.mem_iInter.1 hmem 1
  rcases Nat.eq_zero_or_pos (f 1).2 with h0 | hpos
  · have : zeroBlock (f 1).1 (f 1).2 = Set.univ := by
      ext w; simp [zeroBlock, h0]
    rw [this, measure_univ] at h1
    norm_num at h1
  · have := hm (f 1).1 (by simp [Finset.mem_Ico]; omega)
    simp at this

section NNRealControl

attribute [local instance] nnrealMaxZPS

/-- `Statement:` under `nnrealMaxZPS`, ZP-A's induced `<` is `NNReal`'s own `<`. -/
theorem nnreal_zp_lt_iff (x y : NNReal) :
    @LT.lt NNReal (zpSemilatticeSup NNReal).toLT x y ↔ x < y := by
  show (max x y = y ∧ ¬ max y x = x) ↔ x < y
  rw [max_eq_right_iff, max_eq_right_iff, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- `Statement:` CONTROL, drop the first step: ⊥ of `NNReal` under `max` has no cover. -/
theorem nnreal_not_botHasFirstStep : ¬ BotHasFirstStep NNReal := by
  rintro ⟨a, ha⟩
  have h0a : (0 : NNReal) < a := (nnreal_zp_lt_iff _ _).1 ha.1
  exact ha.2 ((nnreal_zp_lt_iff _ _).2 (half_pos h0a)) ((nnreal_zp_lt_iff _ _).2 (half_lt_self h0a))

-- Statement: CONTROL, drop the first step: on `NNReal` under `max` the all-`true` tape is zero-block
-- typical at `p = 1/2`, and for every `φ` and firing proof the run's `S 1` does not cover ⊥.
example : ZeroBlockTypical (1/2) (by norm_num) (fun _ => true) ∧
    ∀ (φ : Bool → NNReal) (hw : ∃ k, (fun _ => true : ℕ → Bool) k = true),
      ¬ @CovBy NNReal (zpSemilatticeSup NNReal).toLT bot ((φ ∘ firedRun (fun _ => true) hw) 1) :=
  ⟨allTrue_zeroBlockTypical _ _, fun _ _ h => nnreal_not_botHasFirstStep ⟨_, h⟩⟩

end NNRealControl

-- Statement: CONTROL, drop typicality: for `0 < p ≤ 1` the all-`false` tape is not zero-block
-- typical, and it never fires, so no `hw` exists for it.
example (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ¬ ZeroBlockTypical p hp (fun _ => false) ∧ ¬ ∃ k, (fun _ => false : ℕ → Bool) k = true := by
  refine ⟨?_, fun ⟨_, h⟩ => Bool.false_ne_true h⟩
  obtain ⟨U, hU, hUeq⟩ := zeroBlockTest_silentFrom p hp hp0 0
  have hmem : (fun _ => false : ℕ → Bool) ∈ ⋂ m, U m := by
    rw [hUeq]; exact fun _ _ => rfl
  exact fun h => h U hU hmem

/-- `Statement:` `Bool` with join `||` and ⊥ = `false`; a definition, not an instance. -/
abbrev boolOrZPS : ZPSemilattice Bool where
  join := (· || ·)
  bot := false
  join_assoc := Bool.or_assoc
  join_comm := Bool.or_comm
  join_idem := Bool.or_self
  bot_join := Bool.false_or

section BoolControl

attribute [local instance] boolOrZPS

/-- `Statement:` CONTROL, the two-element carrier: under `boolOrZPS`, `true` covers ⊥ = `false`. -/
theorem bool_botHasFirstStep : BotHasFirstStep Bool :=
  ⟨true, ⟨⟨rfl, by decide⟩, fun c h1 h2 => by
    cases c
    · exact h1.2 rfl
    · exact h2.2 rfl⟩⟩

end BoolControl

-- Statement: CONTROL, `Unit`: under any `ZPSemilattice Unit`, ⊥ has no first step.
example [ZPSemilattice Unit] : ¬ BotHasFirstStep Unit := by
  rintro ⟨a, ha⟩
  letI := zpSemilatticeSup Unit
  exact @LT.lt.ne Unit (zpSemilatticeSup Unit).toPreorder _ _ ha.1 (Subsingleton.elim _ _)

/-- `Statement:` CONTROL, `ℕ∞` under `instNatInfZPS` (join `min`, ⊥ = ⊤ of `ℕ∞`): ⊥ has no first
step in ZP-A's induced order; Mathlib's `WithTop.not_covBy_top` read through the order reversal. -/
theorem natInf_not_botHasFirstStep : ¬ BotHasFirstStep ℕ∞ := by
  rintro ⟨a, hlt, hno⟩
  have key : ∀ x y : ℕ∞, @LT.lt ℕ∞ (zpSemilatticeSup ℕ∞).toLT x y ↔ y < x := fun x y => by
    show (min x y = y ∧ ¬ min y x = x) ↔ _
    rw [min_eq_right_iff, min_eq_right_iff]
    exact ⟨fun h => lt_of_le_not_ge h.1 h.2, fun h => ⟨h.le, not_le.2 h⟩⟩
  exact WithTop.not_covBy_top (α := ℕ) (a := a)
    ⟨(key _ _).1 hlt, fun c h1 h2 => hno ((key _ _).2 h2) ((key _ _).2 h1)⟩

/-! ## § II. Martin-Löf randomness, defined locally

Not located in the pinned Mathlib as of 2026-11-06 (grep of `.lake/packages/mathlib/Mathlib` for
`martin.?l`, `kurtz`, case-insensitive: no hit). Prior art outside the dependency closure:
`ZeroParadox/Information/CrossingTrials.md`, Prior art (Lean: Freer `algorithmic-randomness`,
Milovanov; paper: Reimann–Slaman, Thm 4.4). Tests list cylinders by a computable `g` with no access
to `μ`: blind (Hippocratic) Martin-Löf randomness (Bienvenu, Hölzl, Porter, Shafer, NDJFL 58(3) 2017,
arXiv:1310.5133, Def 2.8; Kjos-Hanssen, arXiv:1408.2850, Def 2.1; Thm 6.2, p. 9, proves it coincides
with ordinary randomness for Bernoulli `μ_p`; that `trials p hp` is his `μ_p` is not proved here). It
implies zero-block typical; the converse fails at `p = 1/2`, at the all-`true` tape. -/

/-- `Statement:` the tapes extending the finite word `l` (a prefix cylinder). -/
def prefixCyl (l : List Bool) : Set (ℕ → Bool) := {x | ∀ i (h : i < l.length), x i = l[i]}

/-- `Statement:` `U` is a Martin-Löf test for `μ`: level `m` has measure at most `2⁻ᵐ` and is the
union of the prefix cylinders a computable `g` lists at `(m, j)`, `none` skipped. -/
def MLTest (μ : Measure (ℕ → Bool)) (U : ℕ → Set (ℕ → Bool)) : Prop :=
  (∀ m, μ (U m) ≤ 2⁻¹ ^ m) ∧
    ∃ g : ℕ × ℕ → Option (List Bool), Computable g ∧ ∀ m, U m = ⋃ j, ⋃ l ∈ g (m, j), prefixCyl l

/-- `Statement:` `w` is Martin-Löf random for `μ`: it lies in no test's intersection. -/
def MLRandom (μ : Measure (ℕ → Bool)) (w : ℕ → Bool) : Prop := AvoidsTests (MLTest μ) w

/-- `Statement:` the tapes reading `b` at every stage in `[N, N + n)`. -/
def constBlock (b : Bool) (N n : ℕ) : Set (ℕ → Bool) :=
  {w | ∀ k ∈ Finset.Ico N (N + n), w k = b}

theorem zeroBlock_eq_constBlock (N n : ℕ) : zeroBlock N n = constBlock false N n := rfl

/-- `Statement:` the `j`-th word: the low `N` bits of `j`, then `n` copies of `b`. -/
def blockWord (b : Bool) (N n j : ℕ) : List Bool :=
  (List.range N).map (bitAt j) ++ (List.range n).map (fun _ => b)

theorem blockWord_length (b : Bool) (N n j : ℕ) : (blockWord b N n j).length = N + n := by
  simp [blockWord]

theorem blockWord_getElem (b : Bool) (N n j i : ℕ) (h : i < (blockWord b N n j).length) :
    (blockWord b N n j)[i] = if i < N then bitAt j i else b := by
  unfold blockWord
  refine (List.getElem_append h).trans ?_
  split_ifs with h1 h2 h2
  · simp
  · simp at h1; omega
  · simp at h1; omega
  · simp

/-- `Statement:` a constant block is the union over `j` of the cylinders of `blockWord b N n j`. -/
theorem constBlock_eq_iUnion (b : Bool) (N n : ℕ) :
    constBlock b N n = ⋃ j, prefixCyl (blockWord b N n j) := by
  ext x
  simp only [constBlock, Finset.mem_Ico, Set.mem_setOf_eq, Set.mem_iUnion, prefixCyl]
  constructor
  · intro hx
    refine ⟨ofBits N (fun i => x i), fun i hi => ?_⟩
    rw [blockWord_getElem]
    split_ifs with hN
    · exact (bitAt_ofBits N (fun i => x i) ⟨i, hN⟩).symm
    · rw [blockWord_length] at hi; exact hx i ⟨by omega, hi⟩
  · rintro ⟨j, hj⟩ k hk
    have hk' : k < (blockWord b N n j).length := by rw [blockWord_length]; exact hk.2
    rw [hj k hk', blockWord_getElem, if_neg (by omega)]

/-- `Statement:` `bitAt` is primitive recursive; the same proof sits inline in `champ_primrec`
(`ZeroParadox/Information/Disjunctive.lean`). -/
theorem bitAt_primrec : Primrec (fun p : ℕ × ℕ => bitAt p.1 p.2) := by
  have hit : Primrec (fun p : ℕ × ℕ => (fun m => m / 2)^[p.2] p.1) :=
    Primrec.nat_iterate Primrec.snd Primrec.fst
      (Primrec.nat_div.comp₂ Primrec₂.right (Primrec₂.const 2))
  exact (Primrec.beq.comp (Primrec.nat_mod.comp hit (Primrec.const 2)) (Primrec.const 1)).of_eq
    fun _ => rfl

theorem blockWord_primrec (b : Bool) :
    Primrec (fun q : ℕ × ℕ × ℕ => blockWord b q.1 q.2.1 q.2.2) := by
  have h1 : Primrec (fun q : ℕ × ℕ × ℕ => (List.range q.1).map (bitAt q.2.2)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (bitAt_primrec.comp (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd)).to₂
  have h2 : Primrec (fun q : ℕ × ℕ × ℕ => (List.range q.2.1).map (fun _ => b)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) (Primrec₂.const b)
  exact (Primrec.list_append.comp h1 h2).of_eq fun _ => rfl

/-- `Statement:` a constant-block family indexed by a primitive recursive `f` is listed as unions
of prefix cylinders by a computable `g`. -/
theorem constBlock_presented (b : Bool) (f : ℕ → ℕ × ℕ) (hf : Primrec f) :
    ∃ g : ℕ × ℕ → Option (List Bool), Computable g ∧
      ∀ m, constBlock b (f m).1 (f m).2 = ⋃ j, ⋃ l ∈ g (m, j), prefixCyl l := by
  refine ⟨fun q => some (blockWord b (f q.1).1 (f q.1).2 q.2), ?_, fun m => ?_⟩
  · have hq : Primrec (fun q : ℕ × ℕ => ((f q.1).1, (f q.1).2, q.2)) :=
      Primrec.pair (Primrec.fst.comp (hf.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (hf.comp Primrec.fst)) Primrec.snd)
    have hw : Primrec (fun q : ℕ × ℕ => blockWord b (f q.1).1 (f q.1).2 q.2) :=
      (blockWord_primrec b).comp hq
    have hs : Primrec (fun q : ℕ × ℕ => (some (blockWord b (f q.1).1 (f q.1).2 q.2) :
        Option (List Bool))) := Primrec.option_some.comp hw
    exact hs.to_comp
  · rw [constBlock_eq_iUnion]
    simp

/-- `Statement:` every zero-block test for `μ` is a Martin-Löf test for `μ`. -/
theorem zeroBlockTest_isMLTest {μ : Measure (ℕ → Bool)} {U : ℕ → Set (ℕ → Bool)}
    (hU : ZeroBlockTest μ U) : MLTest μ U := by
  obtain ⟨hμ, f, hf, hUf⟩ := hU
  obtain ⟨g, hg, hgf⟩ := constBlock_presented false f hf
  exact ⟨hμ, g, hg, fun m => by rw [hUf m, zeroBlock_eq_constBlock, hgf m]⟩

/-- `Statement:` Martin-Löf random for `trials p hp` implies zero-block typical. One way. -/
theorem zeroBlockTypical_of_MLRandom (p : NNReal) (hp : p ≤ 1) (w : ℕ → Bool)
    (h : MLRandom (trials p hp) w) : ZeroBlockTypical p hp w :=
  fun U hU => h U (zeroBlockTest_isMLTest hU)

/-- `Statement:` `snap_of_two_requirements` with zero-block typical replaced by Martin-Löf random
for `trials p hp`, `0 < p`. One way. `Reading:` the randomness is a hypothesis on one tape; no tape
is named, and ⊥ of `L` is not claimed random. -/
theorem snap_of_firstStep_MLRandom {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (w : ℕ → Bool) (hML : MLRandom (trials p hp) w) :
    ∃ (φ : Bool → L) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1) :=
  snap_of_two_requirements hR1 p hp hp0 w (zeroBlockTypical_of_MLRandom p hp w hML)

/-- `Statement:` a constant block of length `n` has measure `p ^ n` if `b = true`, and
`(1 - p) ^ n` if `b = false`. -/
theorem trials_constBlock (p : NNReal) (hp : p ≤ 1) (b : Bool) (N n : ℕ) :
    trials p hp (constBlock b N n) =
      (if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) ^ n := by
  have : constBlock b N n = (↑(Finset.Ico N (N + n)) : Set ℕ).pi (fun _ => ({b} : Set Bool)) := by
    ext w; simp [constBlock]
  rw [this, trials, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton b)]
  cases b <;> simp [PMF.bernoulli]

-- Statement: CONTROL, the converse fails: at `p = 1/2` the all-`true` tape is zero-block typical and
-- not Martin-Löf random (level `m` the cylinder of `m` trues, measure `2⁻ᵐ`).
example : ZeroBlockTypical (1/2) (by norm_num) (fun _ => true) ∧
    ¬ MLRandom (trials (1/2) (by norm_num)) (fun _ => true) := by
  refine ⟨allTrue_zeroBlockTypical _ _, fun h => ?_⟩
  obtain ⟨g, hg, hgf⟩ := constBlock_presented true (fun m => (0, m))
    (Primrec.pair (Primrec.const 0) Primrec.id)
  refine h (fun m => constBlock true 0 m) ⟨fun m => ?_, g, hg, hgf⟩ ?_
  · rw [trials_constBlock]; simp
  · simp [constBlock]

/-- `Statement:` the level sets listed by `g`. -/
def levelOf (g : ℕ × ℕ → Option (List Bool)) (m : ℕ) : Set (ℕ → Bool) :=
  ⋃ j, ⋃ l ∈ g (m, j), prefixCyl l

/-- `Statement:` the computable listings `ℕ × ℕ → Option (List Bool)` form a countable type. -/
theorem countable_computable_enum :
    Countable {g : ℕ × ℕ → Option (List Bool) // Computable g} := by
  let F : {g : ℕ × ℕ → Option (List Bool) // Computable g} → {f : ℕ → ℕ // Computable f} :=
    fun g => ⟨fun n => Encodable.encode (g.1 (Denumerable.ofNat (ℕ × ℕ) n)),
      Computable.encode.comp (g.2.comp (Primrec.ofNat (ℕ × ℕ)).to_comp)⟩
  refine Function.Injective.countable (f := F) ?_
  rintro ⟨g, hg⟩ ⟨g', hg'⟩ h
  apply Subtype.ext
  funext q
  have := congrFun (congrArg Subtype.val h) (Encodable.encode q)
  simp only [F, Denumerable.ofNat_encode] at this
  exact Encodable.encode_injective this

/-- `Statement:` if `μ (U m) ≤ 2⁻ᵐ` for every `m`, then `⋂ m, U m` is `μ`-null. -/
theorem measure_iInter_le_pow_zero (μ : Measure (ℕ → Bool)) (U : ℕ → Set (ℕ → Bool))
    (h : ∀ m, μ (U m) ≤ 2⁻¹ ^ m) : μ (⋂ m, U m) = 0 := by
  refine le_antisymm ?_ zero_le
  have ht : Tendsto (fun m : ℕ => (2⁻¹ : ENNReal) ^ m) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact ge_of_tendsto' ht fun m => (measure_mono (Set.iInter_subset _ m)).trans (h m)

/-- `Statement:` for every measure `μ` on tapes, `μ`-almost every tape is Martin-Löf random for `μ`:
the others lie in a countable union of null sets, one per computable listing. `Reading:` prior art
for the null half: Martin-Löf (1966), Information and Control 9, 602–619, abstract p. 602: "the non
random sequences form a maximal constructive null set". Maximality (a universal test) is not claimed
here; for blind tests it fails at non-computable `p` (Kjos-Hanssen, arXiv:1408.2850, Corollary 5.5,
p. 9). -/
theorem mlRandom_ae (μ : Measure (ℕ → Bool)) : ∀ᵐ w ∂μ, MLRandom μ w := by
  classical
  haveI := countable_computable_enum
  let bad : {g : ℕ × ℕ → Option (List Bool) // Computable g} → Set (ℕ → Bool) := fun g =>
    if ∀ m, μ (levelOf g.1 m) ≤ 2⁻¹ ^ m then ⋂ m, levelOf g.1 m else ∅
  have hnull : μ (⋃ g, bad g) = 0 := by
    refine measure_iUnion_null fun g => ?_
    simp only [bad]
    split_ifs with h
    · exact measure_iInter_le_pow_zero μ _ h
    · exact measure_empty
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) hnull
  simp only [MLRandom, AvoidsTests, Set.mem_setOf_eq, not_forall, not_not] at hw
  obtain ⟨U, ⟨hμ, g, hg, hU⟩, hmem⟩ := hw
  have hUl : U = levelOf g := funext hU
  subst hUl
  refine Set.mem_iUnion.2 ⟨⟨g, hg⟩, ?_⟩
  simp only [bad, if_pos hμ]
  exact hmem

/-- `Statement:` for every `p ≤ 1` some tape is Martin-Löf random for `trials p hp`; it names none. -/
theorem exists_MLRandom (p : NNReal) (hp : p ≤ 1) : ∃ w, MLRandom (trials p hp) w :=
  (mlRandom_ae (trials p hp)).exists

/-- `Statement:` if ⊥ of `L` has a first step and `0 < p ≤ 1`, then for `trials p hp`-almost every
tape `w`, `w` fires (`hw`) and `snap_of_firstStep_fires_once`'s conclusion holds. One way. Almost
every, not every: the all-`false` tape never fires (the `example` below). No map from ⊥ of `L` to a
tape or to `trials p hp` is claimed. -/
theorem snap_ae_of_firstStep {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ∀ᵐ w ∂(trials p hp), ∃ (φ : Bool → L) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1) := by
  have hm : MeasurableSet {w : ℕ → Bool | ∃ k, w k = true} := by
    have e : {w : ℕ → Bool | ∃ k, w k = true} = ⋃ k, fires k := by ext w; simp [fires]
    rw [e]; exact MeasurableSet.iUnion fires_measurable
  have hfire : ∀ᵐ w ∂(trials p hp), w ∈ {w : ℕ → Bool | ∃ k, w k = true} :=
    (ae_iff_measure_eq hm.nullMeasurableSet).2 (by rw [trials_fires_once p hp hp0, measure_univ])
  filter_upwards [hfire] with w hw
  obtain ⟨φ, h⟩ := snap_of_firstStep_fires_once hR1 w hw
  exact ⟨φ, hw, h⟩

/-- `Statement:` under `snap_ae_of_firstStep`'s hypotheses, `trials p hp`-almost every tape is
Martin-Löf random for `trials p hp` and carries `snap_ae_of_firstStep`'s conclusion; from
`mlRandom_ae` and `snap_of_firstStep_MLRandom`. One way. `Reading:` CARRIER: the ensemble reading
(all tapes under `trials p hp`) and the point reading (one Martin-Löf random tape) agree almost
everywhere: the ensemble's typical member is a random tape that gives the snap. That ⊥ of `L` is the
ensemble or a random tape is not proved here; `BotHasFirstStep L` stays a hypothesis, and a firing
is not proved to be an execution event. The firing step is the step at which the waiting computation `toComp (det w)` halts (`toComp_det_results_iff_slotRun`); that is when, not what. Prior art for the pattern (`snap_ae_of_firstStep` the
almost-every form, `snap_of_firstStep_MLRandom` the every-random form): Landsman, *Typical = random*,
arXiv:2306.09226, § 4, p. 16; the credit runs from Landsman to here. -/
theorem mlRandom_and_snap_ae {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L)
    (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) :
    ∀ᵐ w ∂(trials p hp), MLRandom (trials p hp) w ∧ ∃ (φ : Bool → L) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1) := by
  filter_upwards [mlRandom_ae (trials p hp)] with w hML
  exact ⟨hML, snap_of_firstStep_MLRandom hR1 p hp hp0 w hML⟩

-- Statement: CONTROL, almost every is not every: at the all-`false` tape no `hw` exists, so the
-- conclusion fails there for every `L` (measure zero: the measure-one CONTROL `example` in
-- `ZeroParadox/Information/CrossingTrials.lean` § VIII). Dropping the first step: `nnreal_not_botHasFirstStep`.
-- Reading: CARRIER: this all-`false` tape is ⊥ of `ℕ → Bool`, and it is not Martin-Löf random for
-- `trials p hp` with `0 < p` (`bot_not_MLRandom`, `ZeroParadox/Information/PoleWithinEnsemble.lean`;
-- § I's drop-typicality control), so "⊥ is maximally complex" read of ⊥ of
-- `ℕ → Bool` as a point is refuted in this chart for `0 < p`; the maximal face lives on almost every
-- member, the minimal face on the point and on the law (`tape_totality_two_faces`,
-- `ZeroParadox/Information/BottomTotality.lean`).
example {L : Type*} [ZPSemilattice L] :
    ¬ ∃ (_ : Bool → L) (_ : ∃ k, (fun _ => false : ℕ → Bool) k = true), True :=
  fun ⟨_, ⟨_, h⟩, _⟩ => Bool.false_ne_true h

/-! ## § II-b. Martin-Löf random for the fair coin implies disjunctive

One Martin-Löf test per word `w` of length `k`: level `m` is the tapes missing `w` in each of the
first `m * 2 ^ k` aligned blocks (`wordBlock`, `ZeroParadox/Information/Disjunctive.lean` § III). -/

/-- `Statement:` the tapes that miss `w` in each of the first `B` aligned blocks of length `k`. -/
def avoidSet (k : ℕ) (w : Fin k → Bool) (B : ℕ) : Set (ℕ → Bool) :=
  ⋂ n ∈ Finset.range B, (wordBlock k w n)ᶜ

/-- `Statement:` `x ∈ avoidSet k w B` iff every block `n < B` differs from `w` at some position. -/
theorem mem_avoidSet {k : ℕ} {w : Fin k → Bool} {B : ℕ} {x : ℕ → Bool} :
    x ∈ avoidSet k w B ↔ ∀ n < B, ∃ i : Fin k, x (n * k + i) ≠ w i := by
  simp [avoidSet, wordBlock]

/-- `Statement:` under `fairTape`, `avoidSet k w B` has measure `(1 - (1/2) ^ k) ^ B`. -/
theorem fairTape_avoidSet (k : ℕ) (w : Fin k → Bool) (B : ℕ) :
    fairTape (avoidSet k w B) = ((1 - (1/2 : NNReal) ^ k : NNReal) : ENNReal) ^ B := by
  have hI : iIndep (fun n => MeasurableSpace.generateFrom {wordBlock k w n}) fairTape :=
    (iIndepSet_iff_iIndep _ _).1 (wordBlock_iIndepSet k w)
  rw [avoidSet, hI.meas_biInter
    (fun n _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl)]
  have hc : ∀ n, fairTape (wordBlock k w n)ᶜ = ((1 - (1/2 : NNReal) ^ k : NNReal) : ENNReal) := by
    intro n
    rw [prob_compl_eq_one_sub (wordBlock_measurable k w n), fairTape_wordBlock,
      ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_pow]
  simp only [hc, Finset.prod_const, Finset.card_range]

/-- `Statement:` `(1 - (1/2) ^ k) ^ (2 ^ k) ≤ 1/2` in `ℝ≥0`. -/
theorem one_sub_pow_le_half (k : ℕ) :
    (1 - (1/2 : NNReal) ^ k) ^ (2 ^ k) ≤ (2⁻¹ : NNReal) := by
  have hle : (1/2 : NNReal) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub hle]
  have hK : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have e : ((1/2 : ℝ)) ^ k = 1 / ((2 ^ k : ℕ) : ℝ) := by push_cast; rw [one_div_pow]
  rw [e]
  push_cast
  have h1 := Real.one_sub_div_pow_le_exp_neg (n := 2 ^ k) (t := 1) hK
  push_cast at h1
  have h2 := Real.exp_neg_one_lt_half
  have h3 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  rw [h3]
  linarith

/-- `Statement:` `fairTape (avoidSet k w (m * 2 ^ k)) ≤ 2⁻¹ ^ m`. -/
theorem fairTape_avoidSet_le (k : ℕ) (w : Fin k → Bool) (m : ℕ) :
    fairTape (avoidSet k w (m * 2 ^ k)) ≤ 2⁻¹ ^ m := by
  rw [fairTape_avoidSet, ← ENNReal.coe_pow, ← ENNReal.coe_inv_two, ← ENNReal.coe_pow,
    ENNReal.coe_le_coe, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ zero_le (one_sub_pow_le_half k) m

/-- `Statement:` the bit test on `(m, j)`: in each block `n < m * 2 ^ k`, the bits of `j` differ from
    the bits of `a` at some position below `k`. -/
def avoidTest (k a : ℕ) (q : ℕ × ℕ) : Prop :=
  ∀ n < q.1 * 2 ^ k, ∃ i < k, bitAt q.2 (n * k + i) ≠ bitAt a i

instance (k a : ℕ) : DecidablePred (avoidTest k a) := fun q => by
  unfold avoidTest; infer_instance

/-- `Statement:` `avoidTest k a` is primitive recursive. -/
theorem avoidTest_primrec (k a : ℕ) : PrimrecPred (avoidTest k a) := by
  have hR1 : PrimrecRel (fun (i : ℕ) (y : ℕ × ℕ) => bitAt y.2 (y.1 * k + i) ≠ bitAt a i) := by
    have hf : Primrec (fun p : ℕ × (ℕ × ℕ) => bitAt p.2.2 (p.2.1 * k + p.1)) :=
      bitAt_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.const k)) Primrec.fst))
    have hg : Primrec (fun p : ℕ × (ℕ × ℕ) => bitAt a p.1) :=
      bitAt_primrec.comp (Primrec.pair (Primrec.const a) Primrec.fst)
    exact (PrimrecRel.comp Primrec.eq hf hg).not
  have hQ : PrimrecRel (fun (n : ℕ) (q : ℕ × ℕ) => ∃ i < k, bitAt q.2 (n * k + i) ≠ bitAt a i) :=
    (PrimrecRel.comp (PrimrecRel.exists_mem_list hR1)
      (Primrec.list_range.comp (Primrec.const k) :
        Primrec fun _ : ℕ × (ℕ × ℕ) => List.range k)
      (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd) :
        Primrec fun p : ℕ × (ℕ × ℕ) => (p.1, p.2.2))).of_eq fun _ => by simp [List.mem_range]
  exact (PrimrecRel.comp (PrimrecRel.forall_mem_list hQ)
    (Primrec.list_range.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const (2 ^ k))) :
      Primrec fun q : ℕ × ℕ => List.range (q.1 * 2 ^ k))
    (Primrec.id : Primrec fun q : ℕ × ℕ => q)).of_eq fun _ => by simp [avoidTest, List.mem_range]

/-- `Statement:` at `(m, j)`, the word of the first `m * 2 ^ k * k` bits of `j` when `avoidTest k a`
    holds there, and `none` otherwise. -/
def avoidList (k a : ℕ) (q : ℕ × ℕ) : Option (List Bool) :=
  if avoidTest k a q then some ((List.range (q.1 * 2 ^ k * k)).map (bitAt q.2)) else none

/-- `Statement:` `avoidList k a` is computable. -/
theorem avoidList_computable (k a : ℕ) : Computable (avoidList k a) := by
  refine (Primrec.ite (avoidTest_primrec k a) ?_ (Primrec.const none)).to_comp
  exact Primrec.option_some.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.const (2 ^ k))) (Primrec.const k)))
    (bitAt_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)

/-- `Statement:` `avoidSet k w (m * 2 ^ k)` is the union of the prefix cylinders that
    `avoidList k (ofBits k w)` lists at `(m, j)`, over `j`. -/
theorem avoidSet_eq_iUnion (k : ℕ) (w : Fin k → Bool) (m : ℕ) :
    avoidSet k w (m * 2 ^ k) =
      ⋃ j, ⋃ l ∈ avoidList k (ofBits k w) (m, j), prefixCyl l := by
  set B := m * 2 ^ k
  have hw : ∀ i (hi : i < k), bitAt (ofBits k w) i = w ⟨i, hi⟩ := fun i hi =>
    bitAt_ofBits k w ⟨i, hi⟩
  have key : ∀ (x : ℕ → Bool) (j : ℕ), (∀ t < B * k, x t = bitAt j t) →
      (avoidTest k (ofBits k w) (m, j) ↔ x ∈ avoidSet k w B) := by
    intro x j hx
    rw [mem_avoidSet]
    unfold avoidTest
    simp only
    constructor
    · intro h n hn
      obtain ⟨i, hi, hne⟩ := h n hn
      refine ⟨⟨i, hi⟩, ?_⟩
      have hlt : n * k + i < B * k := by
        have : (n + 1) * k ≤ B * k := Nat.mul_le_mul_right k hn
        nlinarith
      rw [hx _ hlt, ← hw i hi]
      exact hne
    · intro h n hn
      obtain ⟨i, hne⟩ := h n hn
      refine ⟨i, i.isLt, ?_⟩
      have hlt : n * k + i < B * k := by
        have : (n + 1) * k ≤ B * k := Nat.mul_le_mul_right k hn
        have := i.isLt
        nlinarith
      rw [← hx _ hlt, hw i i.isLt]
      exact hne
  ext x
  simp only [Set.mem_iUnion, avoidList]
  constructor
  · intro hxA
    refine ⟨ofBits (B * k) (fun t => x t), ?_⟩
    have hag : ∀ t < B * k, x t = bitAt (ofBits (B * k) (fun t => x t)) t := fun t ht =>
      (bitAt_ofBits (B * k) (fun t => x t) ⟨t, ht⟩).symm
    rw [if_pos ((key x _ hag).2 hxA)]
    refine ⟨_, rfl, fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hag i hi
  · rintro ⟨j, l, hl, hxl⟩
    split_ifs at hl with ht
    · cases hl
      have hag : ∀ t < B * k, x t = bitAt j t := fun t htl => by
        have := hxl t (by simpa using htl)
        simpa using this
      exact (key x j hag).1 ht
    · cases hl

/-- `Statement:` `m ↦ avoidSet k w (m * 2 ^ k)` is a Martin-Löf test for `fairTape`. -/
theorem avoid_isMLTest (k : ℕ) (w : Fin k → Bool) :
    MLTest fairTape (fun m => avoidSet k w (m * 2 ^ k)) :=
  ⟨fairTape_avoidSet_le k w, avoidList k (ofBits k w), avoidList_computable k _,
    avoidSet_eq_iUnion k w⟩

/-- `Statement:` every tape that is Martin-Löf random for `fairTape` is disjunctive. One way.
    `Reading:` standard, the fair-coin case of Landsman, *Typical = random*, arXiv:2306.09226v2, § 4,
    Thm 4.2 (every finite word occurs infinitely often in every random sequence for the flat Bernoulli
    measure), which cites Calude 2002 Thm 6.50; Calude was not retrieved. -/
theorem disjunctive_of_MLRandom {x : ℕ → Bool} (h : MLRandom fairTape x) : Disjunctive x := by
  rw [disjunctive_iff_once]
  intro k w
  have hx := h _ (avoid_isMLTest k w)
  simp only [Set.mem_iInter, not_forall] at hx
  obtain ⟨m, hm⟩ := hx
  rw [mem_avoidSet] at hm
  push_neg at hm
  obtain ⟨n, -, hn⟩ := hm
  exact ⟨n * k, hn⟩

/-- `Statement:` on every tape Martin-Löf random for `fairTape`, the code word of every code `c`
    occurs at infinitely many positions. -/
theorem code_occurs_of_MLRandom {x : ℕ → Bool} (h : MLRandom fairTape x) (c : Nat.Partrec.Code) :
    ∃ᶠ n in atTop, ∀ i : Fin (Nat.size (Encodable.encode c)), x (n + i) = codeWord c i :=
  code_occurs_of_disjunctive (disjunctive_of_MLRandom h) c

-- Statement: CONTROL, the converse of `disjunctive_of_MLRandom` fails: `champ` is disjunctive and not
-- Martin-Löf random for `fairTape` (level `m` the cylinder of its first `m` bits, measure `2⁻ᵐ`).
example : Disjunctive champ ∧ ¬ MLRandom fairTape champ := by
  refine ⟨champ_disjunctive, fun h => ?_⟩
  have hcyl : ∀ m, prefixCyl ((List.range m).map champ) =
      (↑(Finset.range m) : Set ℕ).pi (fun i => ({champ i} : Set Bool)) := by
    intro m; ext x; simp [prefixCyl]
  refine h (fun m => prefixCyl ((List.range m).map champ))
    ⟨fun m => ?_, fun q => some ((List.range q.1).map champ), ?_, fun m => ?_⟩ ?_
  · show trials (1/2) _ (prefixCyl ((List.range m).map champ)) ≤ _
    rw [hcyl, trials, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
    have : ∀ i, (PMF.bernoulli (1/2) (by norm_num)).toMeasure {champ i} = 2⁻¹ := by
      intro i; cases champ i <;> simp [PMF.bernoulli]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const, Finset.card_range]
  · have : Primrec (fun q : ℕ × ℕ => (List.range q.1).map champ) :=
      Primrec.list_map (Primrec.list_range.comp Primrec.fst) (champ_primrec.comp Primrec.snd).to₂
    exact (Primrec.option_some.comp this).to_comp
  · ext x
    simp only [Set.mem_iUnion, Option.mem_def, Option.some.injEq, exists_prop]
    exact ⟨fun hx => ⟨0, _, rfl, hx⟩, fun ⟨_, _, hl, hx⟩ => hl ▸ hx⟩
  · simp [prefixCyl]

/-! ## § III. Frequency of `true` tending to `p` (the strong law of large numbers)

Per tape: the fraction of `true` among the first `n` stages tends to `p`. That a Martin-Löf random
tape has this property is not proved in this file. For computable `p` it is
`freqBalanced_of_MLRandom` (`ZeroParadox/Information/BrudnoBridge.lean`, which imports this file),
from Milovanov's `tendsto_freqOne_of_isMartinLofRandom_bernoulli'` (SUV Thm 34). For every `p`,
Kjos-Hanssen (arXiv:1408.2850, Theorem 5.2, p. 8) proves it on paper for Hippocratic randomness of
`μ_p`; not formalized here. -/

section Frequency

open Finset

/-- `Statement:` the `ℝ`-valued indicator of `true` at stage `i`. -/
def tapeInd (w : ℕ → Bool) (i : ℕ) : ℝ := if w i then 1 else 0

/-- `Statement:` the frequency of `true` among the first `n` stages. -/
noncomputable def trueFreq (w : ℕ → Bool) (n : ℕ) : ℝ := (∑ i ∈ range n, tapeInd w i) / n

/-- `Statement:` the frequency of `true` on `w` tends to `p`. -/
def FreqBalanced (p : ℝ) (w : ℕ → Bool) : Prop := Tendsto (trueFreq w) atTop (nhds p)

theorem tapeInd_measurable (i : ℕ) : Measurable (fun w : ℕ → Bool => tapeInd w i) :=
  (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp (measurable_pi_apply i)

/-- `Statement:` `trials p hp`-almost every tape is `FreqBalanced p`: Mathlib's strong law
(`strong_law_ae_real`) on the coordinate indicators. -/
theorem freqBalanced_ae (p : NNReal) (hp : p ≤ 1) : ∀ᵐ w ∂(trials p hp), FreqBalanced p w := by
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hf : Measurable f := measurable_of_countable f
  let X : ℕ → (ℕ → Bool) → ℝ := fun i w => tapeInd w i
  have hXm : ∀ i, Measurable (X i) := tapeInd_measurable
  have hint : Integrable (X 0) (trials p hp) := by
    refine Integrable.of_bound (C := 1) (hXm 0).aestronglyMeasurable (Eventually.of_forall ?_)
    intro w; simp only [X, tapeInd]; split_ifs <;> simp
  have hind : iIndepFun X (trials p hp) := (coords_iIndep p hp).comp (fun _ => f) (fun _ => hf)
  have hmap : ∀ i, Measure.map (X i) (trials p hp) =
      Measure.map f (PMF.bernoulli p hp).toMeasure := by
    intro i
    have : X i = f ∘ (fun w : ℕ → Bool => w i) := rfl
    rw [this, ← Measure.map_map hf (measurable_pi_apply i), trials, Measure.infinitePi_map_eval]
  have hident : ∀ i, IdentDistrib (X i) (X 0) (trials p hp) (trials p hp) := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hmap i, hmap 0]⟩
  have hE : ∫ w, X 0 w ∂(trials p hp) = p := by
    calc ∫ w, X 0 w ∂(trials p hp) = ∫ w, f (w 0) ∂(trials p hp) := rfl
      _ = ∫ b, f b ∂(Measure.map (fun w : ℕ → Bool => w 0) (trials p hp)) :=
          (integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ b, f b ∂((PMF.bernoulli p hp).toMeasure) := by
          rw [trials, Measure.infinitePi_map_eval]
      _ = p := by
          rw [integral_fintype (Integrable.of_finite)]
          simp [f, PMF.bernoulli, Measure.real]
  have := strong_law_ae_real X hint (fun i j hij => hind.indepFun hij) hident
  filter_upwards [this] with w hw
  rw [hE] at hw
  exact hw

/-- `Statement:` if `0 < p` and `w` is `FreqBalanced p`, then `w` fires infinitely often: a tape
silent from `N` has frequency at most `N / n`, which tends to 0. One way. -/
theorem fires_io_of_freqBalanced {p : ℝ} (hp0 : 0 < p) (w : ℕ → Bool) (hb : FreqBalanced p w) :
    w ∈ Filter.limsup fires Filter.atTop := by
  by_contra h
  obtain ⟨N, hN⟩ := (not_mem_limsup_fires_iff w).1 h
  have hle : ∀ n, ∑ i ∈ range n, tapeInd w i ≤ N := by
    intro n
    calc ∑ i ∈ range n, tapeInd w i ≤ ∑ i ∈ range n, (if i < N then (1 : ℝ) else 0) := by
          refine sum_le_sum fun i _ => ?_
          simp only [tapeInd]
          by_cases hi : i < N
          · rw [if_pos hi]; split_ifs <;> norm_num
          · rw [if_neg hi, hN i (not_lt.1 hi)]; simp
      _ = ((range n).filter (· < N)).card := by rw [sum_boole]
      _ ≤ N := by
          exact_mod_cast (card_le_card (fun i hi => by
            simp only [mem_filter] at hi; exact mem_range.2 hi.2)).trans (card_range N).le
  have hfreq : ∀ n, trueFreq w n ≤ (N : ℝ) / n := fun n =>
    div_le_div_of_nonneg_right (hle n) (Nat.cast_nonneg n)
  have h0 : Tendsto (fun n : ℕ => (N : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)
  have : p ≤ 0 := le_of_tendsto_of_tendsto' hb h0 hfreq
  linarith

/-- `Statement:` `snap_of_two_requirements` with zero-block typical replaced by `FreqBalanced p`,
`0 < p`. One way. -/
theorem snap_of_firstStep_freqBalanced {L : Type*} [ZPSemilattice L] (hR1 : BotHasFirstStep L)
    {p : ℝ} (hp0 : 0 < p) (w : ℕ → Bool) (hb : FreqBalanced p w) :
    ∃ (φ : Bool → L) (hw : ∃ k, w k = true),
      let S := φ ∘ firedRun w hw
      (S 0 = bot ∧ S 1 ≠ S 0 ∧ IsStateSequence S) ∧
      ((S 0 ≠ S 1 ∧ S 1 ≠ S 0 ∧ join (S 0) (S 1) = S 1) ∧
        letI := zpSemilatticeSup L; (bot : L) ⋖ S 1) := by
  obtain ⟨φ, h⟩ := snap_of_firstStep_fires_once hR1 w
    (fires_once_of_mem_limsup (fires_io_of_freqBalanced hp0 w hb))
  exact ⟨φ, _, h⟩

/-- `Statement:` the all-`true` tape has frequency 1 at every `n ≥ 1`. -/
theorem trueFreq_allTrue (n : ℕ) (hn : 0 < n) : trueFreq (fun _ => true) n = 1 := by
  simp only [trueFreq, tapeInd, if_true, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hn.ne')

-- Statement: CONTROL, the all-`true` tape is `FreqBalanced p` for no `p < 1`.
example (p : ℝ) (hp : p < 1) : ¬ FreqBalanced p (fun _ => true) := by
  intro h
  have h1 : Tendsto (trueFreq (fun _ => true)) atTop (nhds 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => (trueFreq_allTrue n hn).symm⟩)
  have := tendsto_nhds_unique h h1
  linarith

-- Statement: CONTROL, drop `0 < p`: the all-`false` tape is `FreqBalanced 0` and never fires.
example : FreqBalanced 0 (fun _ => false) ∧ ¬ ∃ k, (fun _ => false : ℕ → Bool) k = true := by
  refine ⟨?_, fun ⟨_, h⟩ => Bool.false_ne_true h⟩
  have : trueFreq (fun _ => false) = fun _ => 0 := by funext n; simp [trueFreq, tapeInd]
  rw [FreqBalanced, this]; exact tendsto_const_nhds

end Frequency

/-! ## § IV. Tape to real: binary expansion

`tapeReal w` is `0.w₀w₁w₂…` in base 2 (`Real.ofDigits`). How `trials p hp` pushes forward under it
is not stated here; `Mathlib/Analysis/Real/OfDigits.lean` has no measure statement (read 2026-11-06).
The dyadic-iff-eventually-constant equivalence is a standard fact, proved here; it is stated, not
proved, in Tsaban and Weiss, *Products of special sets of real numbers*, Real Analysis Exchange 30
(2004/5), arXiv:math/0307226, Definition 3.1, p. 7 ("ℚ₂ = T[C] denote the 2-adic rational numbers
in [0,1]", `C` the eventually constant elements of `{0,1}^ℕ`). -/

section TapeReal

open Finset

/-- `Statement:` bit `b` as a base-2 digit. -/
def bitDigit (b : Bool) : Fin 2 := if b then 1 else 0

/-- `Statement:` the real `0.w₀w₁w₂…` in base 2. -/
noncomputable def tapeReal (w : ℕ → Bool) : ℝ := Real.ofDigits (fun i => bitDigit (w i))

/-- `Statement:` the tape is eventually constant. -/
def EventuallyConstTape (w : ℕ → Bool) : Prop := ∃ N b, ∀ k, N ≤ k → w k = b

-- Statement: it is Mathlib's `Filter.EventuallyConst` at `atTop`.
example (w : ℕ → Bool) : EventuallyConstTape w ↔ Filter.EventuallyConst w Filter.atTop := by
  rw [Filter.eventuallyConst_atTop]
  constructor
  · rintro ⟨N, b, hb⟩; exact ⟨N, fun j hj => (hb j hj).trans (hb N le_rfl).symm⟩
  · rintro ⟨N, hN⟩; exact ⟨N, w N, hN⟩

/-- `Statement:` `x` is a non-negative dyadic rational `k / 2ⁿ`, `k n : ℕ`. -/
def IsDyadic (x : ℝ) : Prop := ∃ n k : ℕ, x = k / 2 ^ n

theorem fin2_val_le_one (d : Fin 2) : ((d : ℕ) : ℝ) ≤ 1 := by
  have := d.isLt; exact_mod_cast (by omega : (d : ℕ) ≤ 1)

/-- `Statement:` a base-2 expansion with a nonzero digit is positive. -/
theorem ofDigits_two_pos {d : ℕ → Fin 2} (h : ∃ i, d i ≠ 0) : 0 < Real.ofDigits d := by
  obtain ⟨i, hi⟩ := h
  have hdi : d i = 1 := by revert hi; generalize d i = x; fin_cases x <;> simp
  unfold Real.ofDigits
  refine Summable.tsum_pos Real.summable_ofDigitsTerm (fun _ => Real.ofDigitsTerm_nonneg) i ?_
  simp [Real.ofDigitsTerm, hdi]

/-- `Statement:` a base-2 expansion with a zero digit is less than 1. -/
theorem ofDigits_two_lt_one {d : ℕ → Fin 2} (h : ∃ i, d i = 0) : Real.ofDigits d < 1 := by
  obtain ⟨i, hi⟩ := h
  rw [← Real.ofDigits_const_last_eq_one 1]
  unfold Real.ofDigits
  refine Summable.tsum_lt_tsum (i := i) (fun j => ?_) ?_ Real.summable_ofDigitsTerm
    Real.summable_ofDigitsTerm
  · simp only [Real.ofDigitsTerm]
    gcongr
    simpa using fin2_val_le_one (d j)
  · simp [Real.ofDigitsTerm, hi]

/-- `Statement:` `2ⁿ` times the first `n` terms of a base-2 expansion is a natural number. -/
theorem ofDigits_two_partial_nat (d : ℕ → Fin 2) (n : ℕ) :
    ∃ m : ℕ, (2 : ℝ) ^ n * ∑ i ∈ range n, Real.ofDigitsTerm d i = m := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨2 * m + (d n : ℕ), ?_⟩
    rw [sum_range_succ, mul_add, pow_succ, mul_comm ((2 : ℝ) ^ n) 2, mul_assoc, hm]
    simp only [Real.ofDigitsTerm]
    push_cast
    have : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- `Statement:` a tape not eventually constant has, past every `n`, a `true` and a `false`. -/
theorem shift_of_not_eventuallyConst {w : ℕ → Bool} (h : ¬ EventuallyConstTape w) (n : ℕ) :
    (∃ i, bitDigit (w (i + n)) ≠ 0) ∧ (∃ i, bitDigit (w (i + n)) = 0) := by
  constructor
  · by_contra hc
    push Not at hc
    refine h ⟨n, false, fun k hk => ?_⟩
    have := hc (k - n)
    rw [Nat.sub_add_cancel hk] at this
    cases hw : w k <;> simp_all [bitDigit]
  · by_contra hc
    push Not at hc
    refine h ⟨n, true, fun k hk => ?_⟩
    have := hc (k - n)
    rw [Nat.sub_add_cancel hk] at this
    cases hw : w k <;> simp_all [bitDigit]

/-- `Statement:` if `shift_of_not_eventuallyConst` holds for every `w : ℕ → Bool` and every `n`,
    Markov's principle holds, as in `mp_of_exists_startBit_iff`
    (`ZeroParadox/Information/StartBit.lean`); the reduction runs on the tape that is `true` at odd
    `k` once `r` has been `true` at or below `k`, and `false` everywhere else. -/
theorem mp_of_shift_of_not_eventuallyConst
    (h : ∀ w : ℕ → Bool, ¬ EventuallyConstTape w → ∀ n : ℕ,
      (∃ i, bitDigit (w (i + n)) ≠ 0) ∧ (∃ i, bitDigit (w (i + n)) = 0)) :
    ∀ r : ℕ → Bool, ¬ ¬ (∃ n, r n = true) → ∃ n, r n = true := by
  intro r hnn
  obtain ⟨fired, hf0, hfs⟩ : ∃ f : ℕ → Bool, f 0 = r 0 ∧ ∀ m, f (m + 1) = (f m || r (m + 1)) :=
    ⟨fun n => Nat.rec (motive := fun _ => Bool) (r 0) (fun m acc => acc || r (m + 1)) n, rfl,
      fun _ => rfl⟩
  have fired_iff : ∀ n, fired n = true ↔ ∃ k, k ≤ n ∧ r k = true := by
    intro n
    induction n with
    | zero =>
      rw [hf0]
      refine ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact h
    | succ m ih =>
      rw [hfs, Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · obtain ⟨k, hk, hr⟩ := ih.1 h; exact ⟨k, Nat.le_succ_of_le hk, hr⟩
        · exact ⟨m + 1, le_rfl, h⟩
      · rintro ⟨k, hk, hr⟩
        rcases Nat.lt_or_ge k (m + 1) with hlt | hge
        · exact Or.inl (ih.2 ⟨k, Nat.le_of_lt_succ hlt, hr⟩)
        · obtain rfl : k = m + 1 := Nat.le_antisymm hk hge
          exact Or.inr hr
  have hnec : ¬ EventuallyConstTape (fun k => fired k && Nat.bodd k) := by
    rintro ⟨N, b, hb⟩
    apply hnn
    rintro ⟨j, hj⟩
    have e1 : fired (N + j) = true := (fired_iff _).2 ⟨j, Nat.le_add_left _ _, hj⟩
    have e2 : fired (N + j + 1) = true :=
      (fired_iff _).2 ⟨j, Nat.le_succ_of_le (Nat.le_add_left _ _), hj⟩
    have h1 := hb (N + j) (Nat.le_add_right _ _)
    have h2 := hb (N + j + 1) (Nat.le_succ_of_le (Nat.le_add_right _ _))
    simp only [e1, e2, Bool.true_and, Nat.bodd_succ] at h1 h2
    rw [← h1] at h2
    cases hbo : Nat.bodd (N + j) <;> rw [hbo] at h2 <;> cases h2
  obtain ⟨⟨i, hi⟩, -⟩ := h _ hnec 0
  rw [Nat.add_zero] at hi
  have hfi : fired i = true := by
    cases hf : fired i with
    | true => rfl
    | false => exact absurd (by simp only [hf, Bool.false_and]; rfl) hi
  obtain ⟨k, -, hk⟩ := (fired_iff i).1 hfi
  exact ⟨k, hk⟩

/-- `Statement:` the converse of `mp_of_shift_of_not_eventuallyConst`: Markov's principle gives
    `shift_of_not_eventuallyConst` at every `w : ℕ → Bool` and every `n`, so the two are
    equivalent. -/
theorem shift_of_not_eventuallyConst_of_mp
    (hmp : ∀ r : ℕ → Bool, ¬ ¬ (∃ n, r n = true) → ∃ n, r n = true) {w : ℕ → Bool}
    (h : ¬ EventuallyConstTape w) (n : ℕ) :
    (∃ i, bitDigit (w (i + n)) ≠ 0) ∧ (∃ i, bitDigit (w (i + n)) = 0) := by
  have key : ∀ b : Bool, ¬ ¬ ∃ i, w (i + n) = !b := fun b hno => h ⟨n, b, fun k hk => by
    have hne : ¬ w (k - n + n) = !b := fun e => hno ⟨k - n, e⟩
    rw [Nat.sub_add_cancel hk] at hne
    revert hne
    generalize w k = c
    cases c <;> cases b <;> decide⟩
  constructor
  · obtain ⟨i, hi⟩ := hmp (fun i => w (i + n)) (key false)
    exact ⟨i, by rw [hi]; decide⟩
  · obtain ⟨i, hi⟩ := hmp (fun i => !w (i + n)) fun hno => key true fun ⟨i, hi⟩ =>
      hno ⟨i, by rw [hi]; rfl⟩
    refine ⟨i, ?_⟩
    revert hi
    generalize w (i + n) = c
    cases c <;> decide

/-- `Statement:` a tape that is not eventually constant lands strictly inside (0, 1) at no dyadic
rational. The converse direction is `dyadic_of_eventuallyConst`. -/
theorem interior_of_not_eventuallyConst {w : ℕ → Bool} (h : ¬ EventuallyConstTape w) :
    0 < tapeReal w ∧ tapeReal w < 1 ∧ ¬ IsDyadic (tapeReal w) := by
  have h0 := shift_of_not_eventuallyConst h 0
  simp only [Nat.add_zero] at h0
  refine ⟨ofDigits_two_pos h0.1, ofDigits_two_lt_one h0.2, ?_⟩
  rintro ⟨n, k, hk⟩
  obtain ⟨m, hm⟩ := ofDigits_two_partial_nat (fun i => bitDigit (w i)) n
  have hn := shift_of_not_eventuallyConst h n
  have ht0 := ofDigits_two_pos hn.1
  have ht1 := ofDigits_two_lt_one hn.2
  have hdec := Real.ofDigits_eq_sum_add_ofDigits (fun i => bitDigit (w i)) n
  set t := Real.ofDigits (fun i => bitDigit (w (i + n)))
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hx : (2 : ℝ) ^ n * tapeReal w = m + t := by
    unfold tapeReal; rw [hdec, mul_add, hm]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ h2n.ne', one_mul]
  have hk' : (2 : ℝ) ^ n * tapeReal w = k := by rw [hk]; field_simp
  rw [hk'] at hx
  have a : (m : ℝ) < k := by linarith
  have b : (k : ℝ) < m + 1 := by linarith
  have a' : m < k := by exact_mod_cast a
  have b' : k < m + 1 := by exact_mod_cast b
  omega

/-- `Statement:` an eventually constant tape lands on a dyadic rational. -/
theorem dyadic_of_eventuallyConst {w : ℕ → Bool} (h : EventuallyConstTape w) :
    IsDyadic (tapeReal w) := by
  obtain ⟨N, b, hb⟩ := h
  obtain ⟨m, hm⟩ := ofDigits_two_partial_nat (fun i => bitDigit (w i)) N
  have hdec := Real.ofDigits_eq_sum_add_ofDigits (fun i => bitDigit (w i)) N
  have htail : Real.ofDigits (fun i => bitDigit (w (i + N))) = if b then 1 else 0 := by
    have hfun : (fun i => bitDigit (w (i + N))) = fun _ => bitDigit b :=
      funext fun i => by rw [hb (i + N) (Nat.le_add_left N i)]
    rw [hfun]
    cases b
    · simp [Real.ofDigits, Real.ofDigitsTerm, bitDigit]
    · exact Real.ofDigits_const_last_eq_one 1
  refine ⟨N, m + (if b then 1 else 0), ?_⟩
  have h2n : (0 : ℝ) < 2 ^ N := by positivity
  unfold tapeReal
  rw [hdec, htail]
  have hS : ∑ i ∈ range N, Real.ofDigitsTerm (fun i => bitDigit (w i)) i = m / 2 ^ N := by
    rw [eq_div_iff h2n.ne', mul_comm, hm]
  rw [hS]
  cases b <;> (push_cast; field_simp)

/-- `Statement:` `w` is not eventually constant iff `tapeReal w` is not a dyadic rational; both
directions. -/
theorem not_eventuallyConst_iff_not_dyadic (w : ℕ → Bool) :
    ¬ EventuallyConstTape w ↔ ¬ IsDyadic (tapeReal w) :=
  ⟨fun h => (interior_of_not_eventuallyConst h).2.2, fun h hc => h (dyadic_of_eventuallyConst hc)⟩

-- Reading: CARRIER. The tapes that settle land on dyadic rationals, each at a finite binary level;
-- the tapes that never settle land off them, strictly inside (0, 1). The split is between values with
-- a finite binary expansion and values with only infinite ones, not stepped versus continuous: the
-- non-negative dyadic rationals (`IsDyadic`) are dense among themselves (between two distinct ones
-- lies a third, the `example` below), and in ℝ's order no point, dyadic or not, has a first step
-- (`no_firstStep_of_preconnected`, `ZeroParadox/Reals/ConnectedNoFirstStep.lean`). The first step of § I is asked of `L`, never of ℝ.

-- Statement: between two distinct dyadic rationals `x < y` lies a third, their midpoint.
example (x y : ℝ) (hx : IsDyadic x) (hy : IsDyadic y) (hxy : x < y) :
    ∃ z, IsDyadic z ∧ x < z ∧ z < y := by
  refine ⟨(x + y) / 2, ?_, by linarith, by linarith⟩
  obtain ⟨n, k, rfl⟩ := hx
  obtain ⟨m, j, rfl⟩ := hy
  refine ⟨n + m + 1, k * 2 ^ m + j * 2 ^ n, ?_⟩
  push_cast
  field_simp
  ring

/-- `Statement:` for `0 < p < 1`, a Martin-Löf random tape for `trials p hp` is not eventually
constant: eventually `false` is caught by a zero-block test, eventually `true` by a one-block test. -/
theorem not_eventuallyConst_of_MLRandom (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (w : ℕ → Bool) (hML : MLRandom (trials p hp) w) : ¬ EventuallyConstTape w := by
  rintro ⟨N, b, hb⟩
  cases b with
  | false =>
    have hio := fires_io_of_avoids p hp hp0 _ (fun _ h => h) w
      (zeroBlockTypical_of_MLRandom p hp w hML)
    exact (not_mem_limsup_fires_iff w).2 ⟨N, hb⟩ hio
  | true =>
    have hq0 : 0 < (1 - p : NNReal) := tsub_pos_of_lt hp1
    obtain ⟨K, -, hK⟩ := exists_halving_block (1 - p) hq0
    rw [tsub_tsub_cancel_of_le hp] at hK
    obtain ⟨g, hg, hgf⟩ := constBlock_presented true (fun m => (N, K * m))
      (Primrec.pair (Primrec.const N) (Primrec.nat_mul.comp (Primrec.const K) Primrec.id))
    refine hML (fun m => constBlock true N (K * m)) ⟨fun m => ?_, g, hg, hgf⟩ ?_
    · rw [trials_constBlock, if_pos rfl, pow_mul]
      exact pow_le_pow_left₀ zero_le hK m
    · simp only [Set.mem_iInter, constBlock, Set.mem_setOf_eq, Finset.mem_Ico]
      intro m k hk; exact hb k hk.1

/-- `Statement:` for `0 < p < 1`, a Martin-Löf random tape for `trials p hp` lands strictly inside
(0, 1), at no dyadic rational. -/
theorem interior_of_MLRandom (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (w : ℕ → Bool) (hML : MLRandom (trials p hp) w) :
    0 < tapeReal w ∧ tapeReal w < 1 ∧ ¬ IsDyadic (tapeReal w) :=
  interior_of_not_eventuallyConst (not_eventuallyConst_of_MLRandom p hp hp0 hp1 w hML)

/-- `Statement:` a tape is not eventually constant iff `true` occurs at infinitely many positions and
`false` occurs at infinitely many positions; both directions. -/
theorem not_eventuallyConstTape_iff_frequently (w : ℕ → Bool) :
    ¬ EventuallyConstTape w ↔ (∃ᶠ n in atTop, w n = true) ∧ (∃ᶠ n in atTop, w n = false) := by
  constructor
  · intro h
    refine ⟨fun hc => h ?_, fun hc => h ?_⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hc
      exact ⟨N, false, fun k hk => by simpa using hN k hk⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hc
      exact ⟨N, true, fun k hk => by simpa using hN k hk⟩
  · rintro ⟨ht, hf⟩ ⟨N, b, hb⟩
    obtain ⟨k, hk, hk'⟩ := frequently_atTop.1 ht N
    obtain ⟨j, hj, hj'⟩ := frequently_atTop.1 hf N
    rw [hb k hk] at hk'
    rw [hb j hj] at hj'
    subst hk'
    exact Bool.false_ne_true hj'.symm

-- Statement: a tape is eventually constant iff it converges to some `b` in the discrete sense
-- (`Tendsto w atTop (pure b)`); Mathlib's `Filter.eventuallyConst_iff_tendsto` through the `example`
-- identifying `EventuallyConstTape` with `Filter.EventuallyConst` above.
example (w : ℕ → Bool) : EventuallyConstTape w ↔ ∃ b, Tendsto w atTop (pure b) := by
  rw [← Filter.eventuallyConst_iff_tendsto, Filter.eventuallyConst_atTop]
  constructor
  · rintro ⟨N, b, hb⟩; exact ⟨N, fun j hj => (hb j hj).trans (hb N le_rfl).symm⟩
  · rintro ⟨N, hN⟩; exact ⟨N, w N, hN⟩

/-- `Statement:` for `0 < p < 1`, `trials p hp`-almost every tape is not eventually constant
(`mlRandom_ae` with `not_eventuallyConst_of_MLRandom`). -/
theorem trials_ae_not_eventuallyConst (p : NNReal) (hp : p ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ w ∂(trials p hp), ¬ EventuallyConstTape w := by
  filter_upwards [mlRandom_ae (trials p hp)] with w hw
  exact not_eventuallyConst_of_MLRandom p hp hp0 hp1 w hw

-- Statement: CONTROL, the all-`false` and all-`true` tapes land on the endpoints 0 and 1.
example : tapeReal (fun _ => false) = 0 ∧ tapeReal (fun _ => true) = 1 := by
  refine ⟨by simp [tapeReal, Real.ofDigits, Real.ofDigitsTerm, bitDigit], ?_⟩
  exact Real.ofDigits_const_last_eq_one 1

-- Statement: `trials 1` is the point mass on the all-`true` tape; named form `trials_one_eq_dirac`
-- (`ZeroParadox/Information/PoleWithinEnsemble.lean` § VI).
example : trials 1 le_rfl = Measure.dirac (fun _ => true) := by
  have hb : PMF.bernoulli (1 : NNReal) le_rfl = PMF.pure true := by
    ext b; cases b <;> simp [PMF.bernoulli_apply, PMF.pure_apply]
  rw [trials, hb, PMF.toMeasure_pure, Measure.infinitePi_dirac]

-- Statement: CONTROL, `p < 1` is needed: at `p = 1` the all-`true` tape is Martin-Löf random for
-- `trials 1` (the point mass on it, previous `example`), eventually constant, and lands on 1.
example : MLRandom (trials 1 le_rfl) (fun _ => true) ∧ EventuallyConstTape (fun _ => true) ∧
    tapeReal (fun _ => true) = 1 := by
  refine ⟨?_, ⟨0, true, fun _ _ => rfl⟩, Real.ofDigits_const_last_eq_one 1⟩
  rintro U ⟨hμ, g, -, hU⟩ hmem
  have h1 : (fun _ => true : ℕ → Bool) ∈ U 1 := Set.mem_iInter.1 hmem 1
  rw [hU 1] at h1
  simp only [Set.mem_iUnion, exists_prop] at h1
  obtain ⟨j, l, hl, hx⟩ := h1
  have hsub : constBlock true 0 l.length ⊆ U 1 := by
    intro x hx'
    rw [hU 1]
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨j, l, hl, fun i hi => ?_⟩
    rw [← hx i hi]
    exact hx' i (by simp only [Finset.mem_Ico]; omega)
  have h2 := (measure_mono hsub).trans (hμ 1)
  rw [trials_constBlock, if_pos rfl] at h2
  norm_num at h2

-- Statement: CONTROL, the alternating tape lands strictly inside (0, 1), at no dyadic rational.
example : 0 < tapeReal (fun k => decide (k % 2 = 0)) ∧ tapeReal (fun k => decide (k % 2 = 0)) < 1 ∧
    ¬ IsDyadic (tapeReal (fun k => decide (k % 2 = 0))) := by
  refine interior_of_not_eventuallyConst ?_
  rintro ⟨N, b, hb⟩
  have h1 : decide ((2 * N) % 2 = 0) = b := hb (2 * N) (by omega)
  have h2 : decide ((2 * N + 1) % 2 = 0) = b := hb (2 * N + 1) (by omega)
  rw [decide_eq_true (by omega : (2 * N) % 2 = 0)] at h1
  rw [decide_eq_false (by omega : ¬ (2 * N + 1) % 2 = 0)] at h2
  exact Bool.false_ne_true (h2.trans h1.symm)

-- Statement: the alternating tape is computable.
example : Computable (fun k : ℕ => decide (k % 2 = 0)) :=
  (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).to_comp.of_eq
    fun k => by by_cases h : k % 2 = 0 <;> simp [h]

-- Statement: the alternating tape is not Martin-Löf random for `trials (1/2)` (level `m` the cylinder
-- of its first `m` bits, measure `2⁻ᵐ`). Reading: so at `p = 1/2`, landing strictly inside (0, 1) at
-- no dyadic rational does not need randomness.
example : ¬ MLRandom (trials (1/2) (by norm_num)) (fun k => decide (k % 2 = 0)) := by
  intro h
  let a : ℕ → Bool := fun k => decide (k % 2 = 0)
  have ha : Primrec a :=
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).of_eq
      fun k => by by_cases hk : k % 2 = 0 <;> simp [a, hk]
  have hcyl : ∀ m, prefixCyl ((List.range m).map a) =
      (↑(Finset.range m) : Set ℕ).pi (fun i => ({a i} : Set Bool)) := by
    intro m; ext x; simp [prefixCyl]
  refine h (fun m => prefixCyl ((List.range m).map a))
    ⟨fun m => ?_, fun q => some ((List.range q.1).map a), ?_, fun m => ?_⟩ ?_
  · show trials _ _ (prefixCyl ((List.range m).map a)) ≤ _
    rw [hcyl, trials, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
    have : ∀ i, (PMF.bernoulli (1/2) (by norm_num)).toMeasure {a i} = 2⁻¹ := by
      intro i; cases a i <;> simp [PMF.bernoulli]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const, Finset.card_range]
  · have : Primrec (fun q : ℕ × ℕ => (List.range q.1).map a) :=
      Primrec.list_map (Primrec.list_range.comp Primrec.fst) (ha.comp Primrec.snd).to₂
    exact (Primrec.option_some.comp this).to_comp
  · ext x
    simp only [Set.mem_iUnion, Option.mem_def, Option.some.injEq, exists_prop]
    exact ⟨fun hx => ⟨0, _, rfl, hx⟩, fun ⟨_, _, hl, hx⟩ => hl ▸ hx⟩
  · simp [prefixCyl, a]

end TapeReal

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox

#print axioms BotHasFirstStep
#print axioms ZeroBlockTypical
#print axioms fires_once_of_mem_limsup
#print axioms snap_of_firstStep_fires_once
#print axioms snap_of_two_requirements
#print axioms hcov_iff_phi_cover
#print axioms botHasFirstStep_iff_exists_phi
#print axioms nnrealMaxZPS
#print axioms allTrue_zeroBlockTypical
#print axioms nnreal_zp_lt_iff
#print axioms nnreal_not_botHasFirstStep
#print axioms boolOrZPS
#print axioms bool_botHasFirstStep
#print axioms natInf_not_botHasFirstStep
#print axioms prefixCyl
#print axioms MLTest
#print axioms MLRandom
#print axioms constBlock
#print axioms zeroBlock_eq_constBlock
#print axioms blockWord
#print axioms blockWord_length
#print axioms blockWord_getElem
#print axioms constBlock_eq_iUnion
#print axioms bitAt_primrec
#print axioms blockWord_primrec
#print axioms constBlock_presented
#print axioms zeroBlockTest_isMLTest
#print axioms zeroBlockTypical_of_MLRandom
#print axioms snap_of_firstStep_MLRandom
#print axioms trials_constBlock
#print axioms levelOf
#print axioms countable_computable_enum
#print axioms measure_iInter_le_pow_zero
#print axioms mlRandom_ae
#print axioms exists_MLRandom
#print axioms snap_ae_of_firstStep
#print axioms mlRandom_and_snap_ae
#print axioms tapeInd
#print axioms trueFreq
#print axioms FreqBalanced
#print axioms tapeInd_measurable
#print axioms freqBalanced_ae
#print axioms fires_io_of_freqBalanced
#print axioms snap_of_firstStep_freqBalanced
#print axioms trueFreq_allTrue
#print axioms bitDigit
#print axioms tapeReal
#print axioms EventuallyConstTape
#print axioms IsDyadic
#print axioms fin2_val_le_one
#print axioms ofDigits_two_pos
#print axioms ofDigits_two_lt_one
#print axioms ofDigits_two_partial_nat
#print axioms shift_of_not_eventuallyConst
#print axioms mp_of_shift_of_not_eventuallyConst
#print axioms shift_of_not_eventuallyConst_of_mp
#print axioms interior_of_not_eventuallyConst
#print axioms dyadic_of_eventuallyConst
#print axioms not_eventuallyConst_iff_not_dyadic
#print axioms not_eventuallyConst_of_MLRandom
#print axioms interior_of_MLRandom
#print axioms not_eventuallyConstTape_iff_frequently
#print axioms trials_ae_not_eventuallyConst

#print axioms avoidSet
#print axioms mem_avoidSet
#print axioms fairTape_avoidSet
#print axioms one_sub_pow_le_half
#print axioms fairTape_avoidSet_le
#print axioms avoidTest
#print axioms avoidTest_primrec
#print axioms avoidList
#print axioms avoidList_computable
#print axioms avoidSet_eq_iUnion
#print axioms avoid_isMLTest
#print axioms disjunctive_of_MLRandom
#print axioms code_occurs_of_MLRandom
end PurityCheck
