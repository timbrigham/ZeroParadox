import ZeroParadox.Category.ExcludedMiddleBridge
import ZeroParadox.Category.LawvereTaboo
import ZeroParadox.Die
import ZeroParadox.Settheory.HypersetOrder
import ZeroParadox.Computability.Occurrence
import ZeroParadox.Order.OrbitDichotomy
import ZeroParadox.Settheory.ForkDuality
import ZeroParadox.Reals.OrderedField
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Exact calibrations of the choice index's cases 2 (given unique choice into `Bool`) to 7 and 9 to 13

## Engineer's Take

I really get the feeling we might be able to map choice.

---

## Formal Overview (AI-assisted)

Calibrations of § IV cases of `ZeroParadox/Category/ChoiceCannotBe.lean`, each case's `_iff`
indexed at that file's § VI; cases 1, 8, 14 and 15 are not calibrated here. Footprints in PurityCheck.
-/

set_option maxHeartbeats 400000

-- Reading (cited, not claimed): the method is constructive reverse mathematics, which classifies
-- theorems by the logical principles they are equivalent to (Diener, *Constructive Reverse
-- Mathematics*, arXiv:1804.05495, as cited in `ZeroParadox/Category/ChoiceCannotBe.md`).

namespace ZeroParadox

/-! ## § I. Principles equivalent to excluded middle -/

/-- `Statement:` excluded middle gives the die's piece at ⊥ of `β` from a cover of it, in every
partial order with a least element on a `Type`. -/
theorem botCovered_botIntervalTwo_of_em (hem : ExcludedMiddle) :
    ∀ (β : Type) [PartialOrder β] [OrderBot β], BotCovered β → BotIntervalTwo β := by
  intro β _ _ ⟨a, h⟩
  refine ⟨a, h.lt, fun c hc => ?_⟩
  rcases hem (c = a) with hca | hca
  · exact Or.inr hca
  rcases hem (c = ⊥) with hcb | hcb
  · exact Or.inl hcb
  exact absurd (lt_of_le_of_ne hc hca) (h.2 (lt_of_le_of_ne bot_le (Ne.symm hcb)))

/-- `Statement:` the order dual of `Prop` with least element `True`, given by hand. -/
@[instance_reducible] def propDualBot : OrderBot Propᵒᵈ where
  bot := OrderDual.toDual True
  bot_le _ := fun _ => trivial

/-- `Statement:` in `Propᵒᵈ` with least element `True`, `False` covers it. -/
theorem botCovered_propDual : @BotCovered Propᵒᵈ _ propDualBot := by
  refine ⟨OrderDual.toDual False, ?_, ?_⟩
  · show (False : Prop) < True
    exact ⟨fun h => h.elim, fun h => h trivial⟩
  · intro c h1 h2
    have h1' : OrderDual.ofDual c < True := h1
    have h2' : False < OrderDual.ofDual c := h2
    exact h2'.2 fun hc => h1'.2 fun _ => hc

/-- `Statement:` if a cover of ⊥ gives a two-point first interval in every partial order with a least
element on a `Type`, excluded middle holds; the reduction runs at `Propᵒᵈ`. -/
theorem em_of_botIntervalTwo_dual
    (h : ∀ (β : Type) [PartialOrder β] [OrderBot β], BotCovered β → BotIntervalTwo β) :
    ExcludedMiddle := by
  intro p
  obtain ⟨a, hlt, h2⟩ := @h Propᵒᵈ _ propDualBot botCovered_propDual
  have hlt' : OrderDual.ofDual a < True := hlt
  have hna : ¬ OrderDual.ofDual a := fun ha => hlt'.2 fun _ => ha
  have hle : OrderDual.toDual p ≤ a := fun ha => absurd ha hna
  rcases h2 (OrderDual.toDual p) hle with e | e
  · have e' : p = True := congrArg OrderDual.ofDual e
    exact Or.inl (e' ▸ trivial)
  · have e' : p = OrderDual.ofDual a := congrArg OrderDual.ofDual e
    exact Or.inr fun hp => hna (e' ▸ hp)

/-- `Statement:` case 3 exactly: the ∀-closed cut-to-piece at ⊥ is excluded middle. -/
theorem botCovered_botIntervalTwo_all_iff_em :
    (∀ (β : Type) [PartialOrder β] [OrderBot β], BotCovered β → BotIntervalTwo β) ↔
      ExcludedMiddle :=
  ⟨em_of_botIntervalTwo_dual, botCovered_botIntervalTwo_of_em⟩

/-- `Statement:` excluded middle gives `loopDeadEnds A` `Same` as `omegaLoop` for every membership
graph `A`. -/
theorem MemGraph.loopDeadEnds_same_omegaLoop_of_em (hem : ExcludedMiddle) :
    ∀ (n : ℕ) (A : MemGraph n), MemGraph.Same A.loopDeadEnds MemGraph.omegaLoop := by
  intro n A
  refine (MemGraph.same_omegaLoop_iff _).2 fun b _ => ?_
  rcases hem (∃ x, A.edge x b) with ⟨x, hx⟩ | h
  · exact ⟨x, Or.inl hx⟩
  · exact ⟨b, Or.inr ⟨rfl, fun x hx => h ⟨x, hx⟩⟩⟩

/-- `Statement:` case 6 exactly: the ∀-closed `loopDeadEnds_same_omegaLoop` is excluded middle. -/
theorem loopDeadEnds_same_omegaLoop_all_iff_em :
    (∀ (n : ℕ) (A : MemGraph n), MemGraph.Same A.loopDeadEnds MemGraph.omegaLoop) ↔
      ExcludedMiddle :=
  ⟨fun h => MemGraph.em_of_loopDeadEnds_same_omegaLoop h,
    MemGraph.loopDeadEnds_same_omegaLoop_of_em⟩

/-- `Statement:` excluded middle gives the halted / looping-in-place / stepping-onward trichotomy for
every `f : σ → Option σ` over every `σ : Type`. -/
theorem machine_trichotomy_of_em (hem : ExcludedMiddle) :
    ∀ (σ : Type) (f : σ → Option σ) (s : σ),
      f s = none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s := by
  intro σ f s
  cases hf : f s with
  | none => exact Or.inl rfl
  | some s' =>
    rcases hem (s' = s) with h | h
    · exact Or.inr (Or.inl (show f s = some s by rw [hf, h]))
    · exact Or.inr (Or.inr ⟨s', rfl, h⟩)

/-- `Statement:` case 7 exactly: the ∀-closed trichotomy is excluded middle. -/
theorem machine_trichotomy_all_iff_em :
    (∀ (σ : Type) (f : σ → Option σ) (s : σ),
      f s = none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s) ↔ ExcludedMiddle :=
  ⟨fun h => em_of_machine_trichotomy h, machine_trichotomy_of_em⟩

/-- `Statement:` per carrier, the trichotomy on `σ` holds iff equality on `σ` is decided
propositionally, `∀ x y, x = y ∨ x ≠ y`. -/
theorem machine_trichotomy_carrier_iff (σ : Type) :
    (∀ (f : σ → Option σ) (s : σ),
      f s = none ∨ LoopsInPlace f s ∨ ∃ s', f s = some s' ∧ s' ≠ s) ↔
      ∀ x y : σ, x = y ∨ x ≠ y := by
  constructor
  · intro h x y
    rcases h (fun _ => some x) y with e | e | ⟨s', e, hne⟩
    · cases e
    · exact Or.inl (Option.some_inj.mp e)
    · obtain rfl := Option.some_inj.mp e
      exact Or.inr hne
  · intro h f s
    cases hf : f s with
    | none => exact Or.inl rfl
    | some s' =>
      rcases h s' s with e | e
      · exact Or.inr (Or.inl (show f s = some s by rw [hf, e]))
      · exact Or.inr (Or.inr ⟨s', rfl, e⟩)

/-- `Statement:` excluded middle gives `three_of_not_runClose` over every motion on every `Type`. -/
theorem Motion.three_of_not_runClose_of_em (em : ExcludedMiddle) :
    ∀ (α : Type) (M : Motion α) (s : ℕ → α), (∀ n, ¬ M.IsLanding (s n)) → ∀ n : ℕ,
      M.up (s n) ≠ M.up (s 0) → ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  intro α M s hint n hne
  have hab : s n ≠ s 0 := fun e => hne (e ▸ rfl)
  have nl : ∀ {x y : α}, y ∈ M.up x → ¬ M.IsLanding x → y ≠ x :=
    fun hy hx e => hx (e ▸ M.up_idem _ _ hy)
  rcases em (M.up (s n)).Dom with h1 | h1
  · exact ⟨s n, s 0, (M.up (s n)).get h1, hab,
      fun e => hint 0 (e ▸ M.up_idem _ _ (Part.get_mem h1)), (nl (Part.get_mem h1) (hint n)).symm⟩
  · rcases em (M.up (s 0)).Dom with h0 | h0
    · exact ⟨s n, s 0, (M.up (s 0)).get h0, hab, (nl (Part.get_mem h0) (hint 0)).symm,
        fun e => hint n (e ▸ M.up_idem _ _ (Part.get_mem h0))⟩
    · exact absurd ((Part.eq_none_iff'.2 h1).trans (Part.eq_none_iff'.2 h0).symm) hne

/-- `Statement:` case 9 exactly: the ∀-closed `three_of_not_runClose` is excluded middle. -/
theorem three_of_not_runClose_all_iff_em :
    (∀ (α : Type) (M : Motion α) (s : ℕ → α), (∀ n, ¬ M.IsLanding (s n)) → ∀ n : ℕ,
      M.up (s n) ≠ M.up (s 0) → ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) ↔ ExcludedMiddle :=
  ⟨Motion.em_of_three_of_not_runClose, Motion.three_of_not_runClose_of_em⟩

/-- `Statement:` excluded middle makes `flipLoops` an involution on every membership graph. -/
theorem MemGraph.flipLoops_flipLoops_of_em (em : ExcludedMiddle) :
    ∀ (n : ℕ) (A : MemGraph n), A.flipLoops.flipLoops = A := by
  intro n A
  obtain ⟨e, r⟩ := A
  show MemGraph.mk _ _ = MemGraph.mk _ _
  congr 1
  funext a b
  apply propext
  rcases em (∀ x, e x b ↔ x = b) with h1 | h1
  · have hn : ∀ x, ¬ ((e x b ∧ ¬ ∀ x, e x b ↔ x = b) ∨ (x = b ∧ ∀ y, ¬ e y b)) := by
      rintro x (⟨_, h⟩ | ⟨_, h⟩)
      · exact h h1
      · exact h b ((h1 b).2 rfl)
    constructor
    · rintro (⟨h, _⟩ | ⟨rfl, _⟩)
      · exact absurd h (hn a)
      · exact (h1 a).2 rfl
    · intro h
      exact Or.inr ⟨(h1 a).1 h, hn⟩
  · rcases em (∀ x, ¬ e x b) with h0 | h0
    · have hb : ∀ x, ((e x b ∧ ¬ ∀ x, e x b ↔ x = b) ∨ (x = b ∧ ∀ y, ¬ e y b)) ↔ x = b :=
        fun x => ⟨fun h => h.elim (fun h => absurd h.1 (h0 x)) And.left,
          fun h => Or.inr ⟨h, h0⟩⟩
      constructor
      · rintro (⟨_, hn⟩ | ⟨rfl, h⟩)
        · exact absurd hb hn
        · exact absurd ((hb a).2 rfl) (h a)
      · intro h; exact absurd h (h0 a)
    · have hb : ∀ x, ((e x b ∧ ¬ ∀ x, e x b ↔ x = b) ∨ (x = b ∧ ∀ y, ¬ e y b)) ↔ e x b :=
        fun x => ⟨fun h => h.elim And.left (fun h => absurd h.2 h0), fun h => Or.inl ⟨h, h1⟩⟩
      have hsame : (∀ x, ((e x b ∧ ¬ ∀ x, e x b ↔ x = b) ∨ (x = b ∧ ∀ y, ¬ e y b)) ↔ x = b)
          ↔ ∀ x, e x b ↔ x = b := forall_congr' fun x => by rw [hb x]
      have hnone : (∀ x, ¬ ((e x b ∧ ¬ ∀ x, e x b ↔ x = b) ∨ (x = b ∧ ∀ y, ¬ e y b)))
          ↔ ∀ x, ¬ e x b := forall_congr' fun x => by rw [hb x]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact (hb a).1 h
        · exact absurd (hnone.1 h) h0
      · intro h
        exact Or.inl ⟨(hb a).2 h, fun h' => h1 (hsame.1 h')⟩

/-- `Statement:` case 10 exactly: `flipLoops` an involution on every membership graph is excluded
middle. -/
theorem flipLoops_flipLoops_all_iff_em :
    (∀ (n : ℕ) (A : MemGraph n), A.flipLoops.flipLoops = A) ↔ ExcludedMiddle :=
  ⟨MemGraph.em_of_flipLoops_flipLoops, MemGraph.flipLoops_flipLoops_of_em⟩

/-- `Statement:` pigeonhole on `ℕ`: a map sending `0, …, n` below `n` repeats a value. -/
theorem natPigeonhole : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, i < n + 1 → f i < n) →
    ∃ i j, i < j ∧ j < n + 1 ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro f hf; exact absurd (hf 0 (by omega)) (by omega)
  | succ n ih =>
    intro f hf
    by_cases hex : ∃ i, i < n + 1 ∧ f i = f (n + 1)
    · obtain ⟨i, hi, he⟩ := hex
      exact ⟨i, n + 1, hi, by omega, he⟩
    · have hne : ∀ i, i < n + 1 → f i ≠ f (n + 1) := fun i hi e => hex ⟨i, hi, e⟩
      let g : ℕ → ℕ := fun i => if f i = n then f (n + 1) else f i
      have hg : ∀ i, i < n + 1 → g i < n := by
        intro i hi
        have h1 := hf i (by omega)
        have h2 := hf (n + 1) (by omega)
        have h3 := hne i hi
        simp only [g]
        split
        · omega
        · omega
      obtain ⟨i, j, hij, hj, he⟩ := ih g hg
      refine ⟨i, j, hij, by omega, ?_⟩
      have hi' := hne i (by omega)
      have hj' := hne j hj
      simp only [g] at he
      split at he <;> split at he <;> omega

/-- `Statement:` under excluded middle, a point not accessible for `r` has an `r`-predecessor that is
not accessible either. -/
theorem Motion.exists_not_acc_of_em (em : ExcludedMiddle) {α : Type} (r : α → α → Prop) {y : α}
    (hy : ¬ Acc r y) : ∃ x, r x y ∧ ¬ Acc r x := by
  rcases em (∃ x, r x y ∧ ¬ Acc r x) with h | h
  · exact h
  · exact absurd (Acc.intro y fun x hx =>
      (em (Acc r x)).elim id fun hn => absurd ⟨x, hx, hn⟩ h) hy

/-- `Statement:` under excluded middle, from a point not accessible for `r` there is, for each `k`, a
descending chain of `k + 1` points, linked by `TransGen r`, ending at a point not accessible. -/
theorem Motion.not_acc_chain_of_em (em : ExcludedMiddle) {α : Type} (r : α → α → Prop) {a : α}
    (ha : ¬ Acc r a) : ∀ k : ℕ, ∃ f : ℕ → α, f 0 = a ∧
      (∀ i j, i < j → j ≤ k → Relation.TransGen r (f j) (f i)) ∧ ¬ Acc r (f k) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => a, rfl, fun i j h1 h2 => absurd h1 (by omega), ha⟩
  | succ k ih =>
    obtain ⟨f, f0, hf, hk⟩ := ih
    obtain ⟨x, hx, hxn⟩ := Motion.exists_not_acc_of_em em r hk
    refine ⟨fun i => if i ≤ k then f i else x, ?_, ?_, ?_⟩
    · show (if 0 ≤ k then f 0 else x) = a
      rw [ite_eq_left (Nat.zero_le _)]; exact f0
    rotate_left
    · show ¬ Acc r (if k + 1 ≤ k then f (k + 1) else x)
      rw [ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]; exact hxn
    intro i j hij hj
    have hi : i ≤ k := by omega
    by_cases hjk : j ≤ k
    · show Relation.TransGen r (if j ≤ k then f j else x) (if i ≤ k then f i else x)
      rw [ite_eq_left hjk, ite_eq_left hi]
      exact hf i j hij hjk
    · show Relation.TransGen r (if j ≤ k then f j else x) (if i ≤ k then f i else x)
      rw [ite_eq_right hjk, ite_eq_left hi]
      by_cases hik : i = k
      · subst hik; exact Relation.TransGen.single hx
      · exact Relation.TransGen.head hx (hf i k (by omega) le_rfl)

/-- `Statement:` excluded middle gives `not_acc_iff_reaches_cycle` for every relation on every finite
`α : Type`. -/
theorem Motion.not_acc_iff_reaches_cycle_of_em (em : ExcludedMiddle) :
    ∀ (α : Type) (r : α → α → Prop) [Finite α] (a : α),
      ¬ Acc r a ↔ ∃ c, Relation.ReflTransGen r c a ∧ Relation.TransGen r c c := by
  intro α r hfin a
  constructor
  · intro hna
    cases hfin with | @intro n e =>
    obtain ⟨f, f0, hf, -⟩ := Motion.not_acc_chain_of_em em r hna n
    obtain ⟨i, j, hij, hj, he⟩ :=
      natPigeonhole n (fun i => (e (f i)).val) (fun i _ => (e (f i)).isLt)
    have hfe : f i = f j := e.injective (Fin.ext he)
    refine ⟨f i, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [f0]
      · rw [← f0]; exact (hf 0 i h0 (by omega)).to_reflTransGen
    · have := hf i j hij (by omega)
      rw [hfe] at this ⊢
      exact this
  · rintro ⟨c, hca, hcc⟩ ha
    exact Motion.not_acc_of_cycle r hcc (Motion.acc_of_reflTransGen r hca ha)

/-- `Statement:` case 11 exactly: the ∀-closed `not_acc_iff_reaches_cycle` is excluded middle. -/
theorem not_acc_iff_reaches_cycle_all_iff_em :
    (∀ (α : Type) (r : α → α → Prop) [Finite α] (a : α),
      ¬ Acc r a ↔ ∃ c, Relation.ReflTransGen r c a ∧ Relation.TransGen r c c) ↔ ExcludedMiddle :=
  ⟨Motion.em_of_not_acc_iff_reaches_cycle, Motion.not_acc_iff_reaches_cycle_of_em⟩

/-- `Statement:` excluded middle gives `bot_covBy_top_two` in every bounded partial order on a
`Type`. -/
theorem bot_covBy_top_two_of_em (em : ExcludedMiddle) :
    ∀ (β : Type) [PartialOrder β] [BoundedOrder β], (⊥ : β) ⋖ ⊤ → ∀ x : β, x = ⊥ ∨ x = ⊤ := by
  intro β _ _ h x
  rcases em (x = ⊥) with h1 | h1
  · exact Or.inl h1
  · rcases em (x = ⊤) with h2 | h2
    · exact Or.inr h2
    · exact absurd (lt_of_le_of_ne le_top h2) (h.2 (lt_of_le_of_ne bot_le (Ne.symm h1)))

/-- `Statement:` case 13 exactly: the ∀-closed `bot_covBy_top_two` is excluded middle. -/
theorem bot_covBy_top_two_all_iff_em :
    (∀ (β : Type) [PartialOrder β] [BoundedOrder β], (⊥ : β) ⋖ ⊤ → ∀ x : β, x = ⊥ ∨ x = ⊤) ↔
      ExcludedMiddle :=
  ⟨em_of_bot_covBy_top_two, bot_covBy_top_two_of_em⟩

/-- `Statement:` excluded middle gives `Set.Icc a b = {a, b}` for every cover `a ⋖ b` in every
partial order on a `Type`. -/
theorem covBy_Icc_eq_of_em (em : ExcludedMiddle) :
    ∀ (α : Type) [PartialOrder α] (a b : α), a ⋖ b → Set.Icc a b = {a, b} := by
  intro α _ a b h
  ext x
  constructor
  · rintro ⟨hax, hxb⟩
    rcases em (x = a) with h1 | h1
    · exact Or.inl h1
    · rcases em (x = b) with h2 | h2
      · exact Or.inr h2
      · exact absurd (lt_of_le_of_ne hxb h2) (h.2 (lt_of_le_of_ne hax (Ne.symm h1)))
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, h.1.le⟩
    · exact ⟨h.1.le, le_rfl⟩

/-- `Statement:` beside case 3 exactly: Mathlib's `CovBy.Icc_eq`, ∀-closed, is excluded middle. -/
theorem covBy_Icc_eq_all_iff_em :
    (∀ (α : Type) [PartialOrder α] (a b : α), a ⋖ b → Set.Icc a b = {a, b}) ↔ ExcludedMiddle :=
  ⟨em_of_covBy_Icc_eq, covBy_Icc_eq_of_em⟩

/-! ## § II. Cases 4 and 5: the choice fragment, and Zermelo's choice-function form -/

/-- `Statement:` the choice fragment gives a decision of where UP is defined on every motion. -/
theorem Motion.registeredDecidable_of_choiceFragment (h : ChoiceFragment) :
    ∀ (α : Type) (M : Motion α), M.RegisteredDecidable := by
  intro α M
  obtain ⟨ch, hch⟩ := h
  refine ⟨fun a => ?_⟩
  let p := (M.up a).Dom
  let A : Bool → Prop := fun b => b = true ∨ p
  let B : Bool → Prop := fun b => b = false ∨ p
  have hA := hch A ⟨true, Or.inl rfl⟩
  have hB := hch B ⟨false, Or.inl rfl⟩
  refine decidable_of_iff (ch A = ch B) ⟨fun e => ?_, fun hp => ?_⟩
  · rcases hA with h1 | h1
    · rcases hB with h2 | h2
      · exact absurd (e ▸ h1 : ch B = true) (by rw [h2]; decide)
      · exact h2
    · exact h1
  · have : A = B := funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    rw [this]

/-- `Statement:` a decision of definedness on every motion on every `Type` gives the choice
fragment. -/
theorem choiceFragment_of_registeredDecidable_all
    (h : ∀ (α : Type) (M : Motion α), M.RegisteredDecidable) : ChoiceFragment := by
  let M : Motion (Bool → Prop) :=
    ⟨fun S => Part.mk (S true) (fun _ => S), fun _ _ hy => by
      obtain ⟨hd, rfl⟩ := hy; exact ⟨hd, rfl⟩, fun _ _ => False⟩
  obtain ⟨d⟩ := h _ M
  refine ⟨fun S => @decide (S true) (d S), fun S ⟨b, hb⟩ => ?_⟩
  show S (@decide (S true) (d S))
  cases hS : @decide (S true) (d S)
  · have : ¬ S true := @of_decide_eq_false _ (d S) hS
    cases b
    · exact hb
    · exact absurd hb this
  · exact @of_decide_eq_true _ (d S) hS

/-- `Statement:` case 4 exactly: a decision of definedness on every motion is the choice fragment. -/
theorem registeredDecidable_all_iff_choiceFragment :
    (∀ (α : Type) (M : Motion α), M.RegisteredDecidable) ↔ ChoiceFragment :=
  ⟨choiceFragment_of_registeredDecidable_all, Motion.registeredDecidable_of_choiceFragment⟩

/-- `Statement:` every `β : Type` carries, propositionally truncated, a choice function picking an
element of each inhabited predicate on `β` (Zermelo's choice-function form, truncated). -/
def ZermeloAC : Prop :=
  ∀ β : Type, Nonempty (∀ S : β → Prop, (∃ b, S b) → {b // S b})

/-- `Statement:` `ZermeloAC` gives a data selector of OVER on every motion. -/
theorem Motion.selectedData_of_zermeloAC (h : ZermeloAC) :
    ∀ (β : Type) (M : Motion β), M.SelectedData :=
  fun β M => (h β).elim fun c => ⟨fun a ha => c (M.step a) ha⟩

/-- `Statement:` a data selector of OVER on every motion on every `Type` gives `ZermeloAC`. -/
theorem zermeloAC_of_selectedData_all (h : ∀ (β : Type) (M : Motion β), M.SelectedData) :
    ZermeloAC := by
  intro β
  obtain ⟨g⟩ := h ((β → Prop) × Option β) (Motion.ofTotal id (fun _ => rfl)
    (fun x y => y.1 = x.1 ∧ ∃ b, y.2 = some b ∧ x.1 b))
  refine ⟨fun S hS => ?_⟩
  have hex : ∃ y : (β → Prop) × Option β, y.1 = S ∧ ∃ b, y.2 = some b ∧ S b :=
    hS.elim fun b hb => ⟨(S, some b), rfl, b, rfl, hb⟩
  let y := g (S, none) hex
  have hy : y.1.1 = S ∧ ∃ b, y.1.2 = some b ∧ S b := y.2
  have hs : (y.1.2).isSome := by
    obtain ⟨b, e, -⟩ := hy.2
    rw [e]; rfl
  refine ⟨(y.1.2).get hs, ?_⟩
  obtain ⟨b, e, hb⟩ := hy.2
  have : (y.1.2).get hs = b := Option.some_injective _ (by rw [Option.some_get]; exact e)
  rw [this]; exact hb

/-- `Statement:` case 5 exactly: a data selector of OVER on every motion is `ZermeloAC`. -/
theorem selectedData_all_iff_zermeloAC :
    (∀ (β : Type) (M : Motion β), M.SelectedData) ↔ ZermeloAC :=
  ⟨zermeloAC_of_selectedData_all, Motion.selectedData_of_zermeloAC⟩

/-- `Statement:` `ZermeloAC` gives excluded middle. -/
theorem em_of_zermeloAC (h : ZermeloAC) : ExcludedMiddle :=
  Motion.em_of_selectedData (Motion.selectedData_of_zermeloAC h)

-- Statement: non-vacuity: `Classical.choose` supplies `ZermeloAC`.
example : ZermeloAC := fun _ => ⟨fun _ h => ⟨Classical.choose h, Classical.choose_spec h⟩⟩
-- Reading (cited, not claimed): context for case 5, the guarded relational choice and description
-- principles of the Rocq standard library, `theories/Logic/ChoiceFacts.v`. The equivalence as stated
-- here is not located as of 2026-12-13, searched in Rocq's `ChoiceFacts.v` and HoTT book § 3.8.

/-! ## § III. Case 2 (from the fragment; with unique choice into `Bool`) and case 12 -/

/-- `Statement:` the choice fragment gives the fixed-point-free principle over every `Type`. -/
theorem fixedPointFree_of_choiceFragment (hf : ChoiceFragment) :
    ∀ (β : Type) (b₀ b₁ : β), b₀ ≠ b₁ → ∃ g : β → β, ∀ x, g x ≠ x := by
  intro β b₀ b₁ hne
  obtain ⟨ch, hch⟩ := hf
  have dec : ∀ p : Prop, Decidable p := fun p =>
    decidable_of_iff (ch (fun b => b = true ∨ p) = ch (fun b => b = false ∨ p)) ⟨fun e => by
      rcases hch (fun b => b = true ∨ p) ⟨true, Or.inl rfl⟩ with h1 | h1
      · rcases hch (fun b => b = false ∨ p) ⟨false, Or.inl rfl⟩ with h2 | h2
        · exact absurd (h1.symm.trans (e.trans h2)) (by decide)
        · exact h2
      · exact h1, fun hp => by
      have : (fun b => b = true ∨ p) = (fun b => b = false ∨ p) :=
        funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
      rw [this]⟩
  refine ⟨fun x => @ite _ (x = b₀) (dec _) b₁ b₀, fun x => ?_⟩
  show @ite _ (x = b₀) (dec _) b₁ b₀ ≠ x
  cases dec (x = b₀) with
  | isTrue h => exact fun e => hne (e.trans h).symm
  | isFalse h => exact fun e => h e.symm

/-- `Statement:` weak excluded middle and unique choice into `Bool` give the fixed-point-free
principle over every `Type`. -/
theorem fixedPointFree_of_wem_of_uniqueChoice
    (uc : ∀ P : Bool → Prop, (∃! b, P b) → {b : Bool // P b}) (hw : WeakExcludedMiddle) :
    ∀ (β : Type) (b₀ b₁ : β), b₀ ≠ b₁ → ∃ g : β → β, ∀ x, g x ≠ x := by
  intro β b₀ b₁ hne
  let P : β → Bool → Prop := fun x b => (b = true ∧ ¬ ¬ x = b₀) ∨ (b = false ∧ ¬ x = b₀)
  have hP : ∀ x, ∃! b, P x b := by
    intro x
    rcases hw (x = b₀) with h | h
    · exact ⟨false, Or.inr ⟨rfl, h⟩, fun y hy => hy.elim (fun h' => absurd h h'.2) And.left⟩
    · exact ⟨true, Or.inl ⟨rfl, h⟩, fun y hy => hy.elim And.left (fun h' => absurd h'.2 h)⟩
  refine ⟨fun x => cond (uc _ (hP x)).1 b₁ b₀, fun x => ?_⟩
  show cond (uc _ (hP x)).1 b₁ b₀ ≠ x
  rcases (uc _ (hP x)).2 with ⟨e, hn⟩ | ⟨e, hn⟩
  · rw [e]; exact fun hb => hn fun hx => hne (hx ▸ hb).symm
  · rw [e]; exact fun hb => hn hb.symm

/-- `Statement:` given unique choice into `Bool`, the ∀-closed fixed-point-free principle is weak
excluded middle. -/
theorem fixedPointFree_all_iff_wem_of_uniqueChoice
    (uc : ∀ P : Bool → Prop, (∃! b, P b) → {b : Bool // P b}) :
    (∀ (β : Type) (b₀ b₁ : β), b₀ ≠ b₁ → ∃ g : β → β, ∀ x, g x ≠ x) ↔ WeakExcludedMiddle :=
  ⟨wem_of_fixedPointFree, fixedPointFree_of_wem_of_uniqueChoice uc⟩

/-- `Statement:` for an injective `s` whose only periodic point is `p`, an `s`-invariant set with a
bijection to some `Fin N` contains no point other than `p`. -/
theorem orbit_off_p_not_finite {X : Type} (s : X → X) (hs : Function.Injective s) (p : X)
    (hper : ∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) {S : Set X}
    (hSinv : ∀ x ∈ S, s x ∈ S) {N : ℕ} (e : S ≃ Fin N) {x : X} (hx : x ∈ S) (hxp : x ≠ p) :
    False := by
  have horb : ∀ n : ℕ, s^[n] x ∈ S := by
    intro n
    induction n with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hSinv _ ih
  obtain ⟨i, j, hij, -, he⟩ :=
    natPigeonhole N (fun i => (e ⟨s^[i] x, horb i⟩).val) (fun i _ => (e _).isLt)
  have h1 : s^[i] x = s^[j] x := congrArg Subtype.val (e.injective (Fin.ext he))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h2 : s^[i] x = s^[i] (s^[k + 1] x) := by
    rw [h1, ← Function.iterate_add_apply]; rfl
  exact hxp (hper x (k + 1) (by omega) (hs.iterate i h2).symm)

/-- `Statement:` under the orbit dichotomy's hypotheses, an invariant set that is not a subsingleton is
infinite. -/
theorem orbit_infinite_of_not_subsingleton {X : Type} (s : X → X) (hs : Function.Injective s)
    (p : X) (hper : ∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) {S : Set X}
    (hSinv : ∀ x ∈ S, s x ∈ S) (h : ¬ S.Subsingleton) : S.Infinite := fun hfin => by
  cases hfin with | @intro N e =>
  apply h
  intro a ha b hb
  have na : ¬ a ≠ p := fun hap => orbit_off_p_not_finite s hs p hper hSinv e ha hap
  have nb : ¬ b ≠ p := fun hbp => orbit_off_p_not_finite s hs p hper hSinv e hb hbp
  by_cases hd : e ⟨a, ha⟩ = e ⟨b, hb⟩
  · exact congrArg Subtype.val (e.injective hd)
  · exact absurd (fun hab : a = b => hd (by subst hab; rfl))
      (fun hn => na fun hap => nb fun hbp => hn (hap.trans hbp.symm))

/-- `Statement:` an infinite set is not a subsingleton. -/
theorem not_subsingleton_of_set_infinite {X : Type} {S : Set X} (h : S.Infinite) :
    ¬ S.Subsingleton :=
  fun hsub =>
    have h1 : ¬ ∃ x, x ∈ S := fun ⟨x, hx⟩ => h (Finite.intro (α := S) (n := 1)
      ⟨fun _ => 0, fun _ => ⟨x, hx⟩, fun y => Subtype.ext (hsub hx y.2),
        fun i => Fin.ext (by have := i.2; omega)⟩)
    h (Finite.intro (α := S) (n := 0)
      ⟨fun y => absurd ⟨y.1, y.2⟩ h1, fun i => i.elim0, fun y => absurd ⟨y.1, y.2⟩ h1,
        fun i => i.elim0⟩)

/-- `Statement:` per invariant set, the orbit dichotomy holds iff the set is a subsingleton or not
one. -/
theorem orbit_dichotomy_iff_decided {X : Type} {s : X → X} (hs : Function.Injective s) {p : X}
    (hper : ∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) {S : Set X}
    (hSinv : ∀ x ∈ S, s x ∈ S) :
    (S.Subsingleton ∨ S.Infinite) ↔ (S.Subsingleton ∨ ¬ S.Subsingleton) :=
  ⟨fun h => h.imp_right not_subsingleton_of_set_infinite,
   fun h => h.imp_right (orbit_infinite_of_not_subsingleton s hs p hper hSinv)⟩

/-- `Statement:` weak excluded middle gives the orbit dichotomy on every carrier whose equality is
stable under double negation. -/
theorem orbit_dichotomy_of_wem_stable (wem : WeakExcludedMiddle) :
    ∀ (X : Type), (∀ x y : X, ¬ ¬ x = y → x = y) → ∀ (s : X → X), Function.Injective s →
      ∀ p : X, s p = p → (∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) →
      ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ S.Infinite := by
  intro X hst s hs p _ hper S hS
  rcases wem S.Subsingleton with h | h
  · exact Or.inr (orbit_infinite_of_not_subsingleton s hs p hper hS h)
  · exact Or.inl fun a ha b hb => hst a b fun hne => h fun hsub => hne (hsub ha hb)

/-- `Statement:` excluded middle gives the orbit dichotomy over every `Type`. -/
theorem orbit_dichotomy_of_em (em : ExcludedMiddle) :
    ∀ (X : Type) (s : X → X), Function.Injective s → ∀ p : X, s p = p →
      (∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) →
      ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ S.Infinite :=
  fun X => orbit_dichotomy_of_wem_stable (wem_of_excludedMiddle em) X
    (fun x y hnn => (em (x = y)).elim id fun hn => absurd hn hnn)

/-- `Statement:` on `Option ℕ`, the relation "equal, or `q`". -/
def propQuotSetoid (q : Prop) : Setoid (Option ℕ) where
  r a b := a = b ∨ q
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm id, fun h1 h2 => by
    rcases h1 with rfl | hq
    · exact h2
    · exact Or.inr hq⟩

/-- `Statement:` the successor on `Option ℕ` (fixing `none`), passed to the quotient by
`propQuotSetoid q`. -/
def propQuotShift (q : Prop) : Quotient (propQuotSetoid q) → Quotient (propQuotSetoid q) :=
  Quotient.map (Option.map Nat.succ) (fun _ _ h => h.imp (congrArg _) id)

/-- `Statement:` the `n`-th iterate of `propQuotShift q` is the class of the `n`-th iterate below. -/
theorem propQuotShift_iter (q : Prop) (n : ℕ) (a : Option ℕ) :
    (propQuotShift q)^[n] (Quotient.mk (propQuotSetoid q) a) =
      Quotient.mk (propQuotSetoid q) ((Option.map Nat.succ)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

/-- `Statement:` the `n`-th iterate of `Option.map Nat.succ` sends `some k` to `some (k + n)`. -/
theorem optionSucc_iter (n k : ℕ) : (Option.map Nat.succ)^[n] (some k) = some (k + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- `Statement:` `propQuotShift q` is injective. -/
theorem propQuotShift_injective (q : Prop) : Function.Injective (propQuotShift q) := by
  intro x y
  refine Quotient.inductionOn₂ x y fun a b hab => ?_
  rcases Quotient.exact hab with e | hq
  · have : a = b := by
      cases a <;> cases b
      · rfl
      · cases e
      · cases e
      · exact congrArg some (Nat.succ_injective (Option.some_inj.mp e))
    rw [this]
  · exact Quotient.sound (Or.inr hq)

/-- `Statement:` the only periodic point of `propQuotShift q` is the class of `none`. -/
theorem propQuotShift_per (q : Prop) : ∀ (x : Quotient (propQuotSetoid q)) (n : ℕ), 0 < n →
    (propQuotShift q)^[n] x = x → x = Quotient.mk (propQuotSetoid q) none := by
  intro x n hn
  refine Quotient.inductionOn x fun a hx => ?_
  rw [propQuotShift_iter] at hx
  rcases Quotient.exact hx with e | hq
  · cases a with
    | none => rfl
    | some k =>
      rw [optionSucc_iter] at e
      have : k + n = k := Option.some_inj.mp e
      exact absurd this (Nat.ne_of_gt (Nat.lt_add_of_pos_right hn))
  · exact Quotient.sound (Or.inr hq)

/-- `Statement:` the orbit dichotomy over every `Type` gives excluded middle; the reduction runs on
the quotient of `Option ℕ` by `propQuotSetoid q`. -/
theorem em_of_orbit_dichotomy
    (h : ∀ (X : Type) (s : X → X), Function.Injective s → ∀ p : X, s p = p →
      (∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) →
      ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ S.Infinite) :
    ExcludedMiddle := by
  intro q
  rcases h _ (propQuotShift q) (propQuotShift_injective q) (Quotient.mk _ none) rfl
    (propQuotShift_per q) Set.univ (fun _ _ => trivial) with hs | hi
  · have e := hs (Set.mem_univ (Quotient.mk (propQuotSetoid q) none))
      (Set.mem_univ (Quotient.mk (propQuotSetoid q) (some 0)))
    rcases Quotient.exact e with e' | hq
    · cases e'
    · exact Or.inl hq
  · refine Or.inr fun hq => not_subsingleton_of_set_infinite hi fun a _ b _ => ?_
    exact Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (Or.inr hq)

/-- `Statement:` case 12 exactly: the ∀-closed orbit dichotomy is excluded middle. -/
theorem orbit_dichotomy_all_iff_em :
    (∀ (X : Type) (s : X → X), Function.Injective s → ∀ p : X, s p = p →
      (∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) →
      ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ S.Infinite) ↔ ExcludedMiddle :=
  ⟨em_of_orbit_dichotomy, orbit_dichotomy_of_em⟩

/-! ## § IV. Kuratowski finiteness -/

universe u

/-- `Statement:` `A` is Kuratowski-finite: some `Fin n` maps onto it. -/
def KFin {X : Type u} (A : Set X) : Prop := ∃ n, ∃ e : Fin n → A, Function.Surjective e

/-- `Statement:` every subset of a Kuratowski-finite subset of `X` is Kuratowski-finite. -/
def KFinHereditary (X : Type u) : Prop :=
  ∀ F S : Set X, S ⊆ F → KFin F → KFin S

/-- `Statement:` Kuratowski-finite heredity on `PUnit` gives excluded middle. -/
theorem em_of_kfinHereditary_punit (h : KFinHereditary PUnit.{u + 1}) : ExcludedMiddle := by
  intro p
  obtain ⟨n, e, he⟩ := h Set.univ {_z | p} (fun _ _ => trivial)
    ⟨1, fun _ => ⟨PUnit.unit, trivial⟩, fun ⟨_, _⟩ => ⟨0, rfl⟩⟩
  cases n with
  | zero =>
    refine Or.inr fun hp => ?_
    obtain ⟨i, _⟩ := he ⟨PUnit.unit, hp⟩
    exact i.elim0
  | succ k => exact Or.inl (e ⟨0, Nat.succ_pos k⟩).2

/-- `Statement:` filtering a list by a pointwise-decided predicate gives a list of exactly its members
in the predicate. -/
theorem exists_list_filter_of_decided {X : Type u} (S : Set X) (hS : ∀ x, x ∈ S ∨ x ∉ S) :
    ∀ L : List X, ∃ l : List X, ∀ x, x ∈ l ↔ x ∈ L ∧ x ∈ S
  | [] => ⟨[], fun x => by simp⟩
  | a :: L => by
    obtain ⟨l, hl⟩ := exists_list_filter_of_decided S hS L
    rcases hS a with ha | ha
    · refine ⟨a :: l, fun x => ?_⟩
      simp only [List.mem_cons, hl]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · refine ⟨l, fun x => ?_⟩
      simp only [List.mem_cons, hl]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 ha
        · exact ⟨h1, h2⟩

/-- `Statement:` a set whose members are exactly those of a list is Kuratowski-finite. -/
theorem kfin_of_list {X : Type u} (S : Set X) (l : List X) (hl : ∀ x, x ∈ l ↔ x ∈ S) :
    KFin S := by
  refine ⟨l.length, fun j => ⟨l.get j, (hl _).1 (List.get_mem l j)⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hl x).2 hx)
  exact ⟨j, Subtype.ext hj⟩

/-- `Statement:` a pointwise-decided subset of a Kuratowski-finite subset is Kuratowski-finite, with
no hypothesis on `X`. -/
theorem kfin_of_subset_decided {X : Type u} {F S : Set X} (hSF : S ⊆ F) (hF : KFin F)
    (hS : ∀ x, x ∈ S ∨ x ∉ S) : KFin S := by
  obtain ⟨n, e, he⟩ := hF
  obtain ⟨l, hl⟩ := exists_list_filter_of_decided S hS (List.ofFn fun i => (e i).1)
  refine kfin_of_list S l fun x => ?_
  rw [hl, List.mem_ofFn]
  constructor
  · exact fun h => h.2
  · intro hx
    obtain ⟨i, hi⟩ := he ⟨x, hSF hx⟩
    exact ⟨⟨i, congrArg Subtype.val hi⟩, hx⟩

/-- `Statement:` excluded middle gives Kuratowski-finite heredity on every type. -/
theorem kfinHereditary_of_em (em : ExcludedMiddle) (X : Type u) : KFinHereditary X :=
  fun _ S hSF hF => kfin_of_subset_decided hSF hF fun x => em (x ∈ S)

/-- `Statement:` Kuratowski-finite heredity on every type is excluded middle. -/
theorem kfinHereditary_all_iff_em : (∀ X : Type u, KFinHereditary X) ↔ ExcludedMiddle :=
  ⟨fun h => em_of_kfinHereditary_punit (h _), fun em X => kfinHereditary_of_em em X⟩

-- Reading (cited, not claimed): Frumin, Geuvers, Gondelman and van der Weide, "Finite sets in
-- homotopy type theory", CPP 2018, doi 10.1145/3167085: Thm 3.1, if all types have decidable mere
-- equality then excluded middle holds; Def 3.7, comprehension for decidable predicates on `K(A)`,
-- of which `kfin_of_subset_decided` is the Prop-level form on subsets. TypeTopology
-- `source/Taboos/FiniteSubsetTaboo.lagda` (A. Tosun) proves that heredity of Kuratowski finiteness
-- gives discreteness and records the converse as a TODO.
-- Statement: heredity on `PUnit`, a discrete type, already gives excluded middle, so "discrete implies
-- hereditary", read over arbitrary subsets, is itself a taboo (`em_of_kfinHereditary_punit`).
example (h : ∀ X : Type, (∀ x y : X, x = y ∨ x ≠ y) → KFinHereditary X) : ExcludedMiddle :=
  em_of_kfinHereditary_punit (h PUnit fun _ _ => Or.inl rfl)

end ZeroParadox

section PurityCheck
open ZeroParadox

-- § I.
#print axioms botCovered_botIntervalTwo_of_em
#print axioms propDualBot
#print axioms botCovered_propDual
#print axioms em_of_botIntervalTwo_dual
#print axioms botCovered_botIntervalTwo_all_iff_em
#print axioms MemGraph.loopDeadEnds_same_omegaLoop_of_em
#print axioms loopDeadEnds_same_omegaLoop_all_iff_em
#print axioms machine_trichotomy_of_em
#print axioms machine_trichotomy_all_iff_em
#print axioms machine_trichotomy_carrier_iff
#print axioms Motion.three_of_not_runClose_of_em
#print axioms three_of_not_runClose_all_iff_em
#print axioms MemGraph.flipLoops_flipLoops_of_em
#print axioms flipLoops_flipLoops_all_iff_em
#print axioms natPigeonhole
#print axioms Motion.exists_not_acc_of_em
#print axioms Motion.not_acc_chain_of_em
#print axioms Motion.not_acc_iff_reaches_cycle_of_em
#print axioms not_acc_iff_reaches_cycle_all_iff_em
#print axioms bot_covBy_top_two_of_em
#print axioms bot_covBy_top_two_all_iff_em
#print axioms covBy_Icc_eq_of_em
#print axioms covBy_Icc_eq_all_iff_em
-- § II. `ZermeloAC` is printed as its own statement control.
#print axioms Motion.registeredDecidable_of_choiceFragment
#print axioms choiceFragment_of_registeredDecidable_all
#print axioms registeredDecidable_all_iff_choiceFragment
#print axioms ZermeloAC
#print axioms Motion.selectedData_of_zermeloAC
#print axioms zermeloAC_of_selectedData_all
#print axioms selectedData_all_iff_zermeloAC
#print axioms em_of_zermeloAC
-- § III.
#print axioms fixedPointFree_of_choiceFragment
#print axioms fixedPointFree_of_wem_of_uniqueChoice
#print axioms fixedPointFree_all_iff_wem_of_uniqueChoice
#print axioms orbit_off_p_not_finite
#print axioms orbit_infinite_of_not_subsingleton
#print axioms not_subsingleton_of_set_infinite
#print axioms orbit_dichotomy_iff_decided
#print axioms orbit_dichotomy_of_wem_stable
#print axioms orbit_dichotomy_of_em
#print axioms propQuotSetoid
#print axioms propQuotShift
#print axioms propQuotShift_iter
#print axioms optionSucc_iter
#print axioms propQuotShift_injective
#print axioms propQuotShift_per
#print axioms em_of_orbit_dichotomy
#print axioms orbit_dichotomy_all_iff_em
-- § IV. `KFin` and `KFinHereditary` are printed as their own statement controls.
#print axioms KFin
#print axioms KFinHereditary
#print axioms em_of_kfinHereditary_punit
#print axioms exists_list_filter_of_decided
#print axioms kfin_of_list
#print axioms kfin_of_subset_decided
#print axioms kfinHereditary_of_em
#print axioms kfinHereditary_all_iff_em

end PurityCheck
