import ZeroParadox.Category.ChoiceCalibration
import ZeroParadox.Order.AdjointTemplate
import ZeroParadox.Ordinal.OrdinalChoiceEssential
import ZeroParadox.Valuation.TowerTapeSnap
import ZeroParadox.Valuation.CellsJoint
import ZeroParadox.Information.TwoRequirements
import Mathlib.Tactic

/-!
# Calibrations of the choice index's cases at one carrier against a local operator, some also over every carrier

## Engineer's Take

What happens if we treat choice itself as an operator? It really feels like it is right here being
used that. Maybe these individual forms of how choice is represented.. that's the shape of the
mathematics form itself... Like an inheritance?

---

## Formal Overview (AI-assisted)

§ IV cases of `ZeroParadox/Category/ChoiceCannotBe.lean` at ONE carrier, against an operator there, some also
uniformly (§ VI is its case 15); § I, the split of a decider, is not a § IV case. Index in its § VII, table and prior art in
`ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations". -/

set_option maxHeartbeats 400000

namespace ZeroParadox.PerCarrier

open scoped InitialSeg

/-! ## § I. The split of a decider, per proposition and per tape -/

/-- `Statement:` per proposition, `q ∨ ¬ q` iff `q` is weakly decidable and `¬¬`-stable. -/
theorem dec_iff_weak_and_stable (q : Prop) : (q ∨ ¬ q) ↔ ((¬ q ∨ ¬¬ q) ∧ (¬¬ q → q)) := by
  constructor
  · intro h
    refine ⟨h.elim (fun hq => Or.inr (fun hn => hn hq)) Or.inl, fun hnn => ?_⟩
    exact h.elim id (fun hn => absurd hn hnn)
  · rintro ⟨hw, hs⟩
    exact hw.elim Or.inr (fun hnn => Or.inl (hs hnn))

/-- `Statement:` "every `¬¬`-stable proposition is decided" is weak excluded middle. -/
theorem stable_imp_dec_iff_wem : (∀ q : Prop, (¬¬ q → q) → q ∨ ¬ q) ↔ WeakExcludedMiddle := by
  constructor
  · intro h p
    rcases h (¬ p) (fun hnnn hp => hnnn fun hnp => hnp hp) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · intro h q hs
    rcases h q with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (hs h1)

/-- `Statement:` Markov's principle at one tape `w`. -/
def MPat (w : ℕ → Bool) : Prop := ¬ ¬ (∃ n, w n = true) → ∃ n, w n = true

/-- `Statement:` the limited principle of omniscience at one tape `w`. -/
def LPOat (w : ℕ → Bool) : Prop := (∃ n, w n = true) ∨ ∀ n, w n = false

/-- `Statement:` the weak limited principle of omniscience at one tape `w`. -/
def WLPOat (w : ℕ → Bool) : Prop := (∀ n, w n = false) ∨ ¬ ∀ n, w n = false

/-- `Statement:` equality with ⊥ of `ℕ → Bool` (the all-`false` tape) decided at `w`. -/
def DecBot (w : ℕ → Bool) : Prop := w = ⊥ ∨ w ≠ ⊥

-- Statement: the uniform principles are the ∀-closures of the per-tape ones.
example : MarkovPrinciple ↔ ∀ w, MPat w := Iff.rfl
example : LPO ↔ ∀ w, LPOat w := Iff.rfl
example : WLPO ↔ ∀ w, WLPOat w := Iff.rfl

/-- `Statement:` `w` is ⊥ of `ℕ → Bool` iff it is `false` everywhere. -/
theorem eq_bot_iff_forall_false (w : ℕ → Bool) : w = ⊥ ↔ ∀ n, w n = false :=
  ⟨fun e n => by rw [e]; rfl, fun h => funext h⟩

/-- `Statement:` no `true` on `w` iff `w` is ⊥ of `ℕ → Bool`. -/
theorem not_exists_iff_eq_bot (w : ℕ → Bool) : (¬ ∃ n, w n = true) ↔ w = ⊥ := by
  rw [eq_bot_iff_forall_false]
  constructor
  · intro h n
    cases hw : w n with
    | false => rfl
    | true => exact absurd ⟨n, hw⟩ h
  · rintro h ⟨n, hn⟩
    rw [h n] at hn
    cases hn

/-- `Statement:` `w ≠ ⊥` iff `¬¬ ∃ n, w n = true`. -/
theorem ne_bot_iff_not_not (w : ℕ → Bool) : w ≠ ⊥ ↔ ¬ ¬ ∃ n, w n = true :=
  ⟨fun h hn => h ((not_exists_iff_eq_bot w).1 hn), fun h e => h ((not_exists_iff_eq_bot w).2 e)⟩

/-- `Statement:` Markov at `w` iff `w ≠ ⊥` gives a position where `w` is `true`. -/
theorem mpAt_iff_apart (w : ℕ → Bool) : MPat w ↔ (w ≠ ⊥ → ∃ n, w n = true) :=
  ⟨fun h hw => h ((ne_bot_iff_not_not w).1 hw), fun h hnn => h ((ne_bot_iff_not_not w).2 hnn)⟩

/-- `Statement:` the limited principle of omniscience at `w` gives Markov at `w`. -/
theorem mpAt_of_lpoAt {w : ℕ → Bool} (h : LPOat w) : MPat w := fun hnn =>
  h.elim id fun hf => absurd (fun ⟨n, hn⟩ => by rw [hf n] at hn; cases hn) hnn

/-- `Statement:` decided equality with ⊥ at `w` iff the weak limited principle at `w`. -/
theorem decBot_iff_wlpoAt (w : ℕ → Bool) : DecBot w ↔ WLPOat w :=
  or_congr (eq_bot_iff_forall_false w) (not_congr (eq_bot_iff_forall_false w))

/-- `Statement:` per tape, the limited principle at `w` is decided equality with ⊥ and Markov at `w`. -/
theorem lpoAt_iff_decBot_and_mpAt (w : ℕ → Bool) : LPOat w ↔ DecBot w ∧ MPat w := by
  constructor
  · intro h
    refine ⟨?_, mpAt_of_lpoAt h⟩
    rcases h with ⟨n, hn⟩ | hf
    · exact Or.inr fun e => by rw [e] at hn; cases hn
    · exact Or.inl ((eq_bot_iff_forall_false w).2 hf)
  · rintro ⟨hd | hd, hm⟩
    · exact Or.inr ((eq_bot_iff_forall_false w).1 hd)
    · exact Or.inl ((mpAt_iff_apart w).1 hm hd)

/-- `Statement:` "Markov at `w` gives the limited principle at `w`" for every tape is the same as
"Markov at `w` gives decided equality with ⊥ at `w`" for every tape. -/
theorem uniform_mp_to_lpo_iff :
    (∀ w, MPat w → LPOat w) ↔ (∀ w, MPat w → DecBot w) :=
  ⟨fun h w hm => ((lpoAt_iff_decBot_and_mpAt w).1 (h w hm)).1,
    fun h w hm => (lpoAt_iff_decBot_and_mpAt w).2 ⟨h w hm, hm⟩⟩

/-- `Statement:` Markov's principle with that uniform arrow is the limited principle of omniscience. -/
theorem mp_and_uniform_iff_lpo : (MarkovPrinciple ∧ ∀ w, MPat w → LPOat w) ↔ LPO :=
  ⟨fun ⟨hm, h⟩ w => h w (hm w), fun h => ⟨markovPrinciple_of_lpo h, fun w _ => h w⟩⟩

/-! ## § II. Decided equality: cases 13 and 3, and case 6's decided membership -/

/-- `Statement:` case 13 at one bounded order `β`. -/
def B13 (β : Type) [PartialOrder β] [BoundedOrder β] : Prop :=
  (⊥ : β) ⋖ ⊤ → ∀ x : β, x = ⊥ ∨ x = ⊤

/-- `Statement:` decided equality on `α`, as a proposition. -/
def DecEqP (α : Type) : Prop := ∀ x y : α, x = y ∨ x ≠ y

/-- `Statement:` under `⊥ ⋖ ⊤`, every point is ⊥ of `β` or ⊤ of `β` iff equality on `β` is decided. -/
theorem two_iff_decEq {β : Type} [PartialOrder β] [BoundedOrder β] (h : (⊥ : β) ⋖ ⊤) :
    (∀ x : β, x = ⊥ ∨ x = ⊤) ↔ DecEqP β := by
  have hne : (⊥ : β) ≠ ⊤ := h.1.ne
  constructor
  · intro h2 x y
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hne
    · exact Or.inr (Ne.symm hne)
    · exact Or.inl rfl
  · intro hd x
    rcases hd x ⊥ with e | e1
    · exact Or.inl e
    · rcases hd x ⊤ with e | e2
      · exact Or.inr e
      · exact absurd ⟨e1, e2⟩ (bot_covBy_top_no_middle h x)

/-- `Statement:` case 13 at `β` iff, under the cover, decided equality on `β`. -/
theorem b13_iff_decEq (β : Type) [PartialOrder β] [BoundedOrder β] :
    B13 β ↔ ((⊥ : β) ⋖ ⊤ → DecEqP β) :=
  ⟨fun hB h => (two_iff_decEq h).1 (hB h), fun hD h => (two_iff_decEq h).2 (hD h)⟩

/-- `Statement:` under the cover, two points iff equality with ⊥ of `β` and with ⊤ of `β` decided. -/
theorem two_iff_decEq_bot_and_top {β : Type} [PartialOrder β] [BoundedOrder β] (h : (⊥ : β) ⋖ ⊤) :
    (∀ x : β, x = ⊥ ∨ x = ⊤) ↔ (∀ x : β, x = ⊥ ∨ x ≠ ⊥) ∧ (∀ x : β, x = ⊤ ∨ x ≠ ⊤) := by
  constructor
  · intro h2
    exact ⟨fun x => (two_iff_decEq h).1 h2 x ⊥, fun x => (two_iff_decEq h).1 h2 x ⊤⟩
  · rintro ⟨hb, ht⟩ x
    rcases hb x with e | e1
    · exact Or.inl e
    · rcases ht x with e | e2
      · exact Or.inr e
      · exact absurd ⟨e1, e2⟩ (bot_covBy_top_no_middle h x)

/-- `Statement:` a least point adjoined below the `¬¬`-dense propositions. -/
def NN : Type := Option {P : Prop // ¬¬ P}

/-- `Statement:` the order on `NN`: `none` least, otherwise implication. -/
def NN.le : NN → NN → Prop
  | none, _ => True
  | some _, none => False
  | some P, some Q => P.1 → Q.1

/-- `Statement:` `NN.le` is a partial order. -/
instance nnPartialOrder : PartialOrder NN where
  le := NN.le
  le_refl x := by cases x <;> exact (by first | trivial | exact id)
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact fun _ _ => trivial
      | exact fun h _ => h.elim
      | exact fun _ h => h.elim
      | exact fun f g => g ∘ f
  le_antisymm x y := by
    cases x with
    | none => cases y with
      | none => exact fun _ _ => rfl
      | some Q => exact fun _ h => h.elim
    | some P => cases y with
      | none => exact fun h _ => h.elim
      | some Q => exact fun f g => congrArg some (Subtype.ext (propext ⟨f, g⟩))

/-- `Statement:` `True`, as a `¬¬`-dense proposition. -/
def nnTrue : {P : Prop // ¬¬ P} := ⟨True, fun h => h trivial⟩

/-- `Statement:` `NN` is bounded, with ⊥ `none` and ⊤ `some True`. -/
instance nnBoundedOrder : BoundedOrder NN where
  top := some nnTrue
  le_top x := by cases x <;> exact (by first | trivial | exact fun _ => trivial)
  bot := none
  bot_le _ := trivial

/-- `Statement:` ⊥ of `NN` is covered by ⊤ of `NN`. -/
theorem nn_bot_covBy_top : (⊥ : NN) ⋖ ⊤ := by
  refine ⟨⟨trivial, fun h => h⟩, fun c h1 h2 => ?_⟩
  cases c with
  | none => exact h1.2 trivial
  | some P => exact P.2 fun hp => h2.2 fun _ => hp

/-- `Statement:` equality with ⊥ of `NN` is decided. -/
theorem nn_decEq_bot : ∀ x : NN, x = ⊥ ∨ x ≠ ⊥ := fun x => by
  cases x with
  | none => exact Or.inl rfl
  | some P => exact Or.inr fun e => by cases e

/-- `Statement:` on `NN` equality with ⊥ is decided, and case 13 there is excluded middle. -/
theorem nn_decEqBot_and_b13_iff_em : (∀ x : NN, x = ⊥ ∨ x ≠ ⊥) ∧ (B13 NN ↔ ExcludedMiddle) := by
  refine ⟨nn_decEq_bot, fun hB => ?_, fun em => bot_covBy_top_two_of_em em NN⟩
  have dne : ∀ q : Prop, ¬¬ q → q := fun q hnn => by
    rcases hB nn_bot_covBy_top (some ⟨q, hnn⟩) with e | e
    · cases e
    · have e' : (⟨q, hnn⟩ : {P : Prop // ¬¬ P}) = nnTrue := Option.some_inj.mp e
      have : q = True := congrArg Subtype.val e'
      exact this ▸ trivial
  exact fun p => dne _ fun hn => hn (Or.inr fun hp => hn (Or.inl hp))

section Case3

variable (α : Type) [PartialOrder α] [OrderBot α]

/-- `Statement:` case 3 at one partial order with a least element. -/
def CutPiece : Prop := BotCovered α → BotIntervalTwo α

/-- `Statement:` some cover `a` of ⊥ of `α` on whose interval `[⊥, a]` equality to both endpoints is
decided. -/
def DecidedFirstInterval : Prop :=
  ∃ a : α, ⊥ ⋖ a ∧ ∀ c, c ≤ a → (c = ⊥ ∨ c ≠ ⊥) ∧ (c = a ∨ c ≠ a)

variable {α}

/-- `Statement:` a cover with both endpoints decided on its interval has a two-point interval. -/
theorem botIntervalTwo_of_decided {a : α} (h : ⊥ ⋖ a)
    (d : ∀ c, c ≤ a → (c = ⊥ ∨ c ≠ ⊥) ∧ (c = a ∨ c ≠ a)) :
    ∀ c, c ≤ a → c = ⊥ ∨ c = a := fun c hc => by
  rcases (d c hc).2 with hca | hca
  · exact Or.inr hca
  rcases (d c hc).1 with hcb | hcb
  · exact Or.inl hcb
  exact absurd (lt_of_le_of_ne hc hca) (h.2 (lt_of_le_of_ne bot_le (Ne.symm hcb)))

/-- `Statement:` a two-point interval `[⊥, a]` decides both endpoints on it. -/
theorem decided_of_botIntervalTwo {a : α} (hlt : ⊥ < a) (h2 : ∀ c, c ≤ a → c = ⊥ ∨ c = a) :
    ∀ c, c ≤ a → (c = ⊥ ∨ c ≠ ⊥) ∧ (c = a ∨ c ≠ a) := fun c hc => by
  rcases h2 c hc with rfl | rfl
  · exact ⟨Or.inl rfl, Or.inr hlt.ne⟩
  · exact ⟨Or.inr hlt.ne', Or.inl rfl⟩

/-- `Statement:` case 3 at `α` iff a cover of ⊥ of `α` gives a cover with a decided first interval. -/
theorem cutPiece_carrier_iff : CutPiece α ↔ (BotCovered α → DecidedFirstInterval α) := by
  constructor
  · intro h hc
    obtain ⟨a, hlt, h2⟩ := h hc
    exact ⟨a, covBy_of_eq_or_eq hlt (fun c _ => h2 c), decided_of_botIntervalTwo hlt h2⟩
  · intro h hc
    obtain ⟨a, hcov, d⟩ := h hc
    exact ⟨a, hcov.lt, botIntervalTwo_of_decided hcov d⟩

/-- `Statement:` for one cover `a` of ⊥ of `α`, `[⊥, a]` is two-point iff both endpoints are decided on it. -/
theorem interval_two_iff_decided {a : α} (h : ⊥ ⋖ a) :
    (∀ c, c ≤ a → c = ⊥ ∨ c = a) ↔ ∀ c, c ≤ a → (c = ⊥ ∨ c ≠ ⊥) ∧ (c = a ∨ c ≠ a) :=
  ⟨decided_of_botIntervalTwo h.lt, botIntervalTwo_of_decided h⟩

/-- `Statement:` decided equality on the down-set of one cover of ⊥ of `α` gives case 3 at `α`. -/
theorem cutPiece_of_decided_downset {a : α} (h : ⊥ ⋖ a)
    (d : ∀ c, c ≤ a → ∀ e, e ≤ a → c = e ∨ c ≠ e) : CutPiece α := fun _ =>
  ⟨a, h.lt, botIntervalTwo_of_decided h fun c hc => ⟨d c hc ⊥ bot_le, d c hc a le_rfl⟩⟩

end Case3

/-- `Statement:` case 3 at `Propᵒᵈ` (least element `True`) is excluded middle. -/
theorem cutPiece_propDual_iff_em : @CutPiece Propᵒᵈ _ propDualBot ↔ ExcludedMiddle := by
  constructor
  · intro h p
    obtain ⟨a, hlt, h2⟩ := h botCovered_propDual
    have hlt' : OrderDual.ofDual a < True := hlt
    have hna : ¬ OrderDual.ofDual a := fun ha => hlt'.2 fun _ => ha
    have hle : OrderDual.toDual p ≤ a := fun ha => absurd ha hna
    rcases h2 (OrderDual.toDual p) hle with e | e
    · have e' : p = True := congrArg OrderDual.ofDual e
      exact Or.inl (e' ▸ trivial)
    · have e' : p = OrderDual.ofDual a := congrArg OrderDual.ofDual e
      exact Or.inr fun hp => hna (e' ▸ hp)
  · intro hem
    exact @botCovered_botIntervalTwo_of_em hem Propᵒᵈ _ propDualBot

/-- `Statement:` some proposition covers ⊥ of `Prop` (through `OrderBot Prop`). -/
theorem botCovered_prop_true : BotCovered Prop :=
  ⟨True, ⟨⟨fun h => h.elim, fun h => h trivial⟩, fun _ h1 h2 => h1.2 fun hc => h2.2 fun _ => hc⟩⟩

/-- `Statement:` case 3 at `Prop` gives weak excluded middle. -/
theorem wem_of_cutPiece_prop (h : CutPiece Prop) : WeakExcludedMiddle := by
  intro p
  obtain ⟨a, hlt, h2⟩ := h botCovered_prop_true
  rcases h2 (p ∧ a) (fun h => h.2) with e | e
  · exact Or.inl fun hp => hlt.2 fun ha => by
      have hpa : p ∧ a := ⟨hp, ha⟩
      rw [e] at hpa
      exact hpa
  · exact Or.inr fun hnp => hlt.2 fun ha => by
      have hpa : p ∧ a := by rw [e]; exact ha
      exact hnp hpa.1

/-- `Statement:` at the cover `True` of `Prop`, equality with `False` decided below it is weak
excluded middle. -/
theorem botEndpoint_true_iff_wem :
    (∀ c : Prop, c ≤ True → (c = False ∨ c ≠ False)) ↔ WeakExcludedMiddle := by
  constructor
  · intro h p
    rcases h p (fun _ => trivial) with e | e
    · exact Or.inl fun hp => (e ▸ hp : False)
    · exact Or.inr fun hn => e (eq_false hn)
  · intro hw c _
    rcases hw c with hn | hnn
    · exact Or.inl (eq_false hn)
    · exact Or.inr fun e => hnn fun hc => (e ▸ hc : False)

/-- `Statement:` at the cover `True` of `Prop`, both endpoints decided below it is excluded middle. -/
theorem bothEndpoints_true_iff_em :
    (∀ c : Prop, c ≤ True → (c = False ∨ c ≠ False) ∧ (c = True ∨ c ≠ True)) ↔ ExcludedMiddle := by
  constructor
  · intro h p
    rcases (h p (fun _ => trivial)).2 with e | e
    · exact Or.inl (e ▸ trivial)
    · exact Or.inr fun hp => e (eq_true hp)
  · intro hem c _
    rcases hem c with hc | hc
    · exact ⟨Or.inr fun e => (e ▸ hc : False), Or.inl (eq_true hc)⟩
    · exact ⟨Or.inl (eq_false hc), Or.inr fun e => hc (e ▸ trivial)⟩

/-- `Statement:` case 3 at `Prop` is weak excluded middle together with `¬¬` of excluded middle. -/
theorem cutPiece_prop_iff : CutPiece Prop ↔ (WeakExcludedMiddle ∧ ¬¬ ExcludedMiddle) := by
  constructor
  · intro h
    refine ⟨wem_of_cutPiece_prop h, fun hE => ?_⟩
    obtain ⟨a, hlt, h2⟩ := h botCovered_prop_true
    refine hlt.2 fun ha => hE fun q => ?_
    rcases h2 (a ∧ (q ∨ ¬ q)) (fun h => h.1) with e | e
    · have hn : ¬ (a ∧ (q ∨ ¬ q)) := fun h => (cast e h : False)
      exact (hn ⟨ha, Or.inr fun hq => hn ⟨ha, Or.inl hq⟩⟩).elim
    · exact (cast e.symm ha : a ∧ (q ∨ ¬ q)).2
  · rintro ⟨hw, hnn⟩ _
    refine ⟨ExcludedMiddle, ⟨fun h => h.elim, fun h => hnn h⟩, fun c hc => ?_⟩
    rcases hw c with h | h
    · exact Or.inl (eq_false h)
    · exact Or.inr (propext ⟨hc, fun em => (em c).elim id fun hn => absurd hn h⟩)

-- Statement: so "weak excluded middle gives case 3 at `Prop`" is "weak excluded middle gives `¬¬` of
-- excluded middle".
example : (WeakExcludedMiddle → CutPiece Prop) ↔ (WeakExcludedMiddle → ¬¬ ExcludedMiddle) :=
  ⟨fun h w => (cutPiece_prop_iff.1 (h w)).2, fun h w => cutPiece_prop_iff.2 ⟨w, h w⟩⟩

section Case6

variable {n : ℕ}

/-- `Statement:` `a` is reached from the root of `A` by stepping to members. -/
def Reach (A : MemGraph n) (a : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => A.edge y x) A.root a

/-- `Statement:` node `b` of `A` has a member. -/
def HasMember (A : MemGraph n) (b : Fin n) : Prop := ∃ x, A.edge x b

/-- `Statement:` `loopDeadEnds A` reaches from its root exactly what `A` reaches. -/
theorem reach_loopDeadEnds_iff (A : MemGraph n) (a : Fin n) :
    Relation.ReflTransGen (fun x y => A.loopDeadEnds.edge y x) A.loopDeadEnds.root a ↔
      Reach A a := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with h | ⟨hyx, _⟩
      · exact ih.tail h
      · exact hyx ▸ ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (Or.inl hstep)

/-- `Statement:` case 6 at one graph: `loopDeadEnds A` is `Same` as `omegaLoop` iff "has a member" is
decided at every node reached from the root. -/
theorem loopDeadEnds_same_omegaLoop_carrier_iff (A : MemGraph n) :
    MemGraph.Same A.loopDeadEnds MemGraph.omegaLoop ↔
      ∀ a, Reach A a → HasMember A a ∨ ¬ HasMember A a := by
  rw [MemGraph.same_omegaLoop_iff]
  constructor
  · intro h a ha
    obtain ⟨a', h' | ⟨-, h'⟩⟩ := h a ((reach_loopDeadEnds_iff A a).2 ha)
    · exact Or.inl ⟨a', h'⟩
    · exact Or.inr fun ⟨x, hx⟩ => h' x hx
  · intro h a ha
    rcases h a ((reach_loopDeadEnds_iff A a).1 ha) with ⟨x, hx⟩ | hn
    · exact ⟨x, Or.inl hx⟩
    · exact ⟨a, Or.inr ⟨rfl, fun x hx => hn ⟨x, hx⟩⟩⟩

/-- `Statement:` "has a member" decided at every node of `A` gives case 6 at `A`. -/
theorem loopDeadEnds_same_omegaLoop_of_decidedMember (A : MemGraph n)
    (h : ∀ a, HasMember A a ∨ ¬ HasMember A a) : MemGraph.Same A.loopDeadEnds MemGraph.omegaLoop :=
  (loopDeadEnds_same_omegaLoop_carrier_iff A).2 fun a _ => h a

/-- `Statement:` `DecidableRel A.edge` decides "has a member" at every node. -/
theorem decidedMember_of_decidableRel (A : MemGraph n) (d : DecidableRel A.edge) :
    ∀ a, HasMember A a ∨ ¬ HasMember A a := fun a => by
  unfold HasMember; exact Decidable.em _

end Case6

/-- `Statement:` one node, a member of itself exactly when `q`. -/
def selfQ (q : Prop) : MemGraph 1 := ⟨fun _ _ => q, 0⟩

/-- `Statement:` case 6 at `selfQ q` is `q ∨ ¬ q`. -/
theorem loopDeadEnds_selfQ_iff (q : Prop) :
    MemGraph.Same (selfQ q).loopDeadEnds MemGraph.omegaLoop ↔ (q ∨ ¬ q) := by
  rw [loopDeadEnds_same_omegaLoop_carrier_iff]
  constructor
  · intro h
    rcases h 0 Relation.ReflTransGen.refl with ⟨_, hq⟩ | hn
    · exact Or.inl hq
    · exact Or.inr fun hq => hn ⟨0, hq⟩
  · rintro (hq | hq) a _
    · exact Or.inl ⟨0, hq⟩
    · exact Or.inr fun ⟨_, h⟩ => hq h

/-- `Statement:` two nodes; root 0 has no member; both nodes are members of node 1 exactly when `q`. -/
def unreach (q : Prop) : MemGraph 2 := ⟨fun _ b => b = 1 ∧ q, 0⟩

/-- `Statement:` the root of `unreach q` reaches only itself. -/
theorem reach_unreach (q : Prop) (a : Fin 2) (ha : Reach (unreach q) a) : a = 0 := by
  induction ha with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact absurd (show (0 : Fin 2) = 1 from hstep.1) (by decide)

/-- `Statement:` case 6 holds at `unreach q`, for every `q`. -/
theorem unreach_same (q : Prop) : MemGraph.Same (unreach q).loopDeadEnds MemGraph.omegaLoop := by
  refine (loopDeadEnds_same_omegaLoop_carrier_iff _).2 fun a ha => ?_
  obtain rfl := reach_unreach q a ha
  exact Or.inr fun ⟨_, hx⟩ => absurd (show (0 : Fin 2) = 1 from hx.1) (by decide)

/-- `Statement:` "has a member" decided at every node of `unreach q` is `q ∨ ¬ q`. -/
theorem decidedMember_unreach_iff (q : Prop) :
    (∀ a, HasMember (unreach q) a ∨ ¬ HasMember (unreach q) a) ↔ (q ∨ ¬ q) := by
  constructor
  · intro h
    rcases h 1 with ⟨_, _, hq⟩ | hn
    · exact Or.inl hq
    · exact Or.inr fun hq => hn ⟨0, rfl, hq⟩
  · intro hq a
    rcases Decidable.em (a = 1) with ha | ha
    · rcases hq with hq | hq
      · exact Or.inl ⟨0, ha, hq⟩
      · exact Or.inr fun ⟨_, _, h⟩ => hq h
    · exact Or.inr fun ⟨_, h, _⟩ => ha h

/-- `Statement:` if case 6 at every graph decided "has a member" at every node, excluded middle would
hold. -/
theorem em_of_same_imp_decidedMember
    (h : ∀ (n : ℕ) (A : MemGraph n), MemGraph.Same A.loopDeadEnds MemGraph.omegaLoop →
      ∀ a, HasMember A a ∨ ¬ HasMember A a) : ExcludedMiddle :=
  fun q => (decidedMember_unreach_iff q).1 (h 2 _ (unreach_same q))

/-! ## § III. Apartness: case 2 -/

/-- `Statement:` case 2 at one carrier `β`. -/
def FPF (β : Type) : Prop := ∀ b₀ b₁ : β, b₀ ≠ b₁ → ∃ g : β → β, ∀ x, g x ≠ x

-- Statement: `FPF` at every `Type` is the principle of `fixedPointFree_all_iff_wem_of_uniqueChoice`.
example : (∀ β : Type, FPF β) ↔ ∀ (β : Type) (b₀ b₁ : β), b₀ ≠ b₁ → ∃ g : β → β, ∀ x, g x ≠ x :=
  Iff.rfl

/-- `Statement:` weakly decided equality on `β`. -/
def WDecEqP (β : Type) : Prop := ∀ x y : β, x ≠ y ∨ ¬ x ≠ y

/-- `Statement:` `b₀` is an isolated point: equality to `b₀` is decided, as data. -/
abbrev Isolated {β : Type} (b₀ : β) : Type := ∀ x : β, Decidable (x = b₀)

/-- `Statement:` one isolated point with a distinct partner gives a map with no fixed point. -/
theorem fpf_of_isolated {β : Type} {b₀ b₁ : β} (d : Isolated b₀) (hne : b₀ ≠ b₁) :
    ∃ g : β → β, ∀ x, g x ≠ x := by
  refine ⟨fun x => @ite _ (x = b₀) (d x) b₁ b₀, fun x => ?_⟩
  show @ite _ (x = b₀) (d x) b₁ b₀ ≠ x
  cases d x with
  | isTrue h => exact fun e => hne (e.trans h).symm
  | isFalse h => exact fun e => h e.symm

/-- `Statement:` a carrier with some map with no fixed point satisfies case 2. -/
theorem fpf_of_derangement {β : Type} (g : β → β) (hg : ∀ x, g x ≠ x) : FPF β :=
  fun _ _ _ => ⟨g, hg⟩

/-- `Statement:` case 2 holds at `Prop × Bool`. -/
theorem fpf_propBool : FPF (Prop × Bool) :=
  fpf_of_derangement (fun x => (x.1, !x.2)) fun x e => by
    have : (!x.2) = x.2 := congrArg Prod.snd e
    cases h : x.2 <;> simp [h] at this

/-- `Statement:` weakly decided equality on `Prop × Bool` gives weak excluded middle. -/
theorem wem_of_wdecEq_propBool (h : WDecEqP (Prop × Bool)) : WeakExcludedMiddle := by
  intro p
  rcases h (p, true) (True, true) with hn | hnn
  · exact Or.inl fun hp => hn (by rw [eq_true hp])
  · refine Or.inr fun hnp => hnn fun e => hnp ?_
    have : p = True := congrArg Prod.fst e
    exact this ▸ trivial

/-- `Statement:` decided equality on `Prop × Bool` gives excluded middle. -/
theorem em_of_decEq_propBool (h : DecEqP (Prop × Bool)) : ExcludedMiddle := by
  intro p
  rcases h (p, true) (True, true) with e | hn
  · have : p = True := congrArg Prod.fst e
    exact Or.inl (this ▸ trivial)
  · exact Or.inr fun hp => hn (by rw [eq_true hp])

/-- `Statement:` "case 2 at `β` gives weakly decided equality on `β`", for every `β`, gives weak
excluded middle. -/
theorem wem_of_fpf_to_wdecEq (h : ∀ β : Type, FPF β → WDecEqP β) : WeakExcludedMiddle :=
  wem_of_wdecEq_propBool (h _ fpf_propBool)

/-- `Statement:` a token map sending `tx` to `t0`. -/
def tokSwapL : Tok → Tok
  | Tok.t0 => Tok.t1
  | Tok.t1 => Tok.t0
  | Tok.tx => Tok.t0

/-- `Statement:` a token map sending `tx` to `t1`. -/
def tokSwapR : Tok → Tok
  | Tok.t0 => Tok.t1
  | Tok.t1 => Tok.t0
  | Tok.tx => Tok.t1

/-- `Statement:` under `¬¬ p`, the glued point of `Glue p` is apart from `gb1 p`. -/
theorem gx_ne_gb1_of_nn (p : Prop) (hnn : ¬¬p) : gx p ≠ gb1 p := fun e => by
  have : (¬p) = True := congrArg (glueInv p) e
  exact hnn (this ▸ trivial)

/-- `Statement:` under `¬ p`, the glued point of `Glue p` is apart from `gb0 p`. -/
theorem gx_ne_gb0_of_n (p : Prop) (hn : ¬p) : gx p ≠ gb0 p := fun e =>
  glue_b0_ne_b1 p (e.symm.trans (gx_eq_gb1 p hn))

/-- `Statement:` `¬ p` gives a map on `Glue p` with no fixed point. -/
theorem fpf_glue_of_not (p : Prop) (hn : ¬p) : ∃ g : Glue p → Glue p, ∀ x, g x ≠ x := by
  refine ⟨Quot.lift (fun t => Quot.mk _ (tokSwapL t)) ?_, fun z => ?_⟩
  · rintro a b (⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
    · exact absurd hp hn
    · exact absurd hp hn
    · rfl
    · rfl
  · rcases glue_cases p z with rfl | rfl | rfl
    · exact (glue_b0_ne_b1 p).symm
    · exact glue_b0_ne_b1 p
    · exact fun e => gx_ne_gb0_of_n p hn e.symm

/-- `Statement:` `¬¬ p` gives a map on `Glue p` with no fixed point. -/
theorem fpf_glue_of_notnot (p : Prop) (hnn : ¬¬p) : ∃ g : Glue p → Glue p, ∀ x, g x ≠ x := by
  refine ⟨Quot.lift (fun t => Quot.mk _ (tokSwapR t)) ?_, fun z => ?_⟩
  · rintro a b (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩)
    · rfl
    · rfl
    · exact absurd hn hnn
    · exact absurd hn hnn
  · rcases glue_cases p z with rfl | rfl | rfl
    · exact (glue_b0_ne_b1 p).symm
    · exact glue_b0_ne_b1 p
    · exact fun e => gx_ne_gb1_of_nn p hnn e.symm

/-- `Statement:` case 2 at `Glue p` is `¬ p ∨ ¬¬ p`. -/
theorem fpf_glue_iff (p : Prop) : FPF (Glue p) ↔ (¬p ∨ ¬¬p) := by
  constructor
  · intro H
    obtain ⟨g, hg⟩ := H (gb0 p) (gb1 p) (glue_b0_ne_b1 p)
    have hgx : g (gx p) ≠ gx p := hg (gx p)
    rcases glue_cases p (g (gx p)) with h0 | h1 | hx
    · exact Or.inl fun hp => hgx (h0.trans (gx_eq_gb0 p hp).symm)
    · exact Or.inr fun hnp => hgx (h1.trans (gx_eq_gb1 p hnp).symm)
    · exact absurd hx hgx
  · rintro (hn | hnn) _ _ _
    · exact fpf_glue_of_not p hn
    · exact fpf_glue_of_notnot p hnn

/-- `Statement:` case 2 at `Glue p` iff the glued point is apart from one of `gb0 p`, `gb1 p`. -/
theorem fpf_glue_iff_apart (p : Prop) : FPF (Glue p) ↔ (gx p ≠ gb0 p ∨ gx p ≠ gb1 p) := by
  rw [fpf_glue_iff]
  constructor
  · rintro (hn | hnn)
    · exact Or.inl (gx_ne_gb0_of_n p hn)
    · exact Or.inr (gx_ne_gb1_of_nn p hnn)
  · rintro (h | h)
    · exact Or.inl fun hp => h (gx_eq_gb0 p hp)
    · exact Or.inr fun hn => h (gx_eq_gb1 p hn)

/-! ## § IV. Stability under double negation: cases 8, 9, 10 and 11 -/

/-- `Statement:` case 8's `exists_startBit_iff` at one tape. -/
def S1 (w : ℕ → Bool) : Prop := (∃ k, w k = true) ↔ w ≠ ⊥

/-- `Statement:` `exists_startBit_iff` at `w` iff Markov at `w`. -/
theorem startBit_tape_iff (w : ℕ → Bool) : S1 w ↔ MPat w := by
  constructor
  · intro h hnn
    exact h.2 ((ne_bot_iff_not_not w).2 hnn)
  · intro h
    refine ⟨fun ⟨k, hk⟩ e => ?_, fun hw => h ((ne_bot_iff_not_not w).1 hw)⟩
    have h0 : (⊥ : ℕ → Bool) k = false := rfl
    rw [e, h0] at hk
    cases hk

/-- `Statement:` case 8's `tapeIso_fires_iff` at one point `y` of `End`. -/
def S2 (y : End) : Prop := (∃ k, tapeIso y k = true) ↔ y ≠ botEnd

/-- `Statement:` `tapeIso y` is ⊥ of `ℕ → Bool` iff `y` is `botEnd`. -/
theorem tapeIso_eq_bot_iff (y : End) : tapeIso y = ⊥ ↔ y = botEnd := by
  have hb : tapeIso botEnd = ⊥ := funext fun _ => rfl
  rw [← hb]
  exact tapeIso.injective.eq_iff

/-- `Statement:` `tapeIso_fires_iff` at `y` iff Markov at `tapeIso y`. -/
theorem tapeIso_fires_at_iff (y : End) : S2 y ↔ MPat (tapeIso y) :=
  (iff_congr Iff.rfl (not_congr (tapeIso_eq_bot_iff y).symm)).trans (startBit_tape_iff _)

/-- `Statement:` case 8's `exists_first_nonzero` at one point `x` of `End`. -/
def S3 (x : End) : Prop := x ≠ botEnd → ∃ m, x m ≠ 0 ∧ ∀ i < m, x i = 0

/-- `Statement:` `exists_first_nonzero` at `x` iff Markov at `tapeIso x`. -/
theorem first_nonzero_at_iff (x : End) : S3 x ↔ MPat (tapeIso x) := by
  have key : (x ≠ botEnd) ↔ ¬ ¬ ∃ n, tapeIso x n = true :=
    (not_congr (tapeIso_eq_bot_iff x).symm).trans (ne_bot_iff_not_not _)
  have ex : (∃ n, tapeIso x n = true) ↔ ∃ n, x n ≠ 0 :=
    ⟨fun ⟨n, hn⟩ => ⟨n, of_decide_eq_true (show decide (x n ≠ 0) = true from hn)⟩,
      fun ⟨n, hn⟩ => ⟨n, show decide (x n ≠ 0) = true from decide_eq_true hn⟩⟩
  constructor
  · intro h hnn
    obtain ⟨m, hm, -⟩ := h (key.2 hnn)
    exact ex.2 ⟨m, hm⟩
  · intro h hx
    have hex : ∃ n, x n ≠ 0 := ex.1 (h (key.1 hx))
    exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi =>
      Decidable.byContradiction fun hh => Nat.find_min hex hi hh⟩

/-- `Statement:` case 8's `shift_of_not_eventuallyConst` at one tape. -/
def S4 (w : ℕ → Bool) : Prop := ¬ EventuallyConstTape w → ∀ n : ℕ,
  (∃ i, bitDigit (w (i + n)) ≠ 0) ∧ (∃ i, bitDigit (w (i + n)) = 0)

/-- `Statement:` `bitDigit b ≠ 0` iff `b = true`. -/
theorem bitDigit_ne_zero_iff (b : Bool) : bitDigit b ≠ 0 ↔ b = true := by
  cases b <;> decide

/-- `Statement:` `bitDigit b = 0` iff `b = false`. -/
theorem bitDigit_eq_zero_iff (b : Bool) : bitDigit b = 0 ↔ b = false := by
  cases b <;> decide

/-- `Statement:` `S4 w` is Markov at every tail of `w` and of its complement, when `w` is not
eventually constant. -/
theorem shift_at_iff (w : ℕ → Bool) :
    S4 w ↔ (¬ EventuallyConstTape w → ∀ n, MPat (fun i => w (i + n)) ∧ MPat (fun i => !w (i + n))) := by
  constructor
  · intro h hec n
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h hec n
    refine ⟨fun _ => ⟨i, (bitDigit_ne_zero_iff _).1 hi⟩, fun _ => ⟨j, ?_⟩⟩
    show (!w (j + n)) = true
    rw [(bitDigit_eq_zero_iff _).1 hj]; rfl
  · intro h hec n
    have key : ∀ b : Bool, ¬ ¬ ∃ i, w (i + n) = !b := fun b hno => hec ⟨n, b, fun k hk => by
      have hne : ¬ w (k - n + n) = !b := fun e => hno ⟨k - n, e⟩
      rw [Nat.sub_add_cancel hk] at hne
      revert hne
      generalize w k = c
      cases c <;> cases b <;> decide⟩
    obtain ⟨h1, h2⟩ := h hec n
    constructor
    · obtain ⟨i, hi⟩ := h1 (key false)
      exact ⟨i, (bitDigit_ne_zero_iff _).2 hi⟩
    · obtain ⟨i, hi⟩ := h2 fun hno => key true fun ⟨i, hi⟩ => hno ⟨i, by
        show (!w (i + n)) = true
        rw [hi]; rfl⟩
      refine ⟨i, (bitDigit_eq_zero_iff _).2 ?_⟩
      revert hi
      show (!w (i + n)) = true → w (i + n) = false
      generalize w (i + n) = c
      cases c <;> decide

/-- `Statement:` `fired r k` is `true` once `r` has fired at or below `k`. -/
def fired (r : ℕ → Bool) : ℕ → Bool
  | 0 => r 0
  | m + 1 => fired r m || r (m + 1)

/-- `Statement:` `true` at odd `k` once `r` has fired. -/
def firedOdd (r : ℕ → Bool) : ℕ → Bool := fun k => fired r k && Nat.bodd k

/-- `Statement:` `fired r n` iff `r` is `true` at some `k ≤ n`. -/
theorem fired_iff (r : ℕ → Bool) (n : ℕ) : fired r n = true ↔ ∃ k, k ≤ n ∧ r k = true := by
  induction n with
  | zero =>
    show r 0 = true ↔ _
    refine ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact h
  | succ m ih =>
    show (fired r m || r (m + 1)) = true ↔ _
    rw [Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · obtain ⟨k, hk, hr⟩ := ih.1 h; exact ⟨k, Nat.le_succ_of_le hk, hr⟩
      · exact ⟨m + 1, le_rfl, h⟩
    · rintro ⟨k, hk, hr⟩
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · exact Or.inl (ih.2 ⟨k, Nat.le_of_lt_succ hlt, hr⟩)
      · obtain rfl : k = m + 1 := Nat.le_antisymm hk hge
        exact Or.inr hr

/-- `Statement:` `n + n` is even. -/
theorem bodd_add_self (n : ℕ) : Nat.bodd (n + n) = false := by
  rw [Nat.bodd_add]; cases Nat.bodd n <;> rfl

/-- `Statement:` `2 * a + 1` is odd. -/
theorem bodd_two_mul_add_one' (a : ℕ) : Nat.bodd (2 * a + 1) = true := by
  rw [Nat.bodd_succ, Nat.bodd_mul]; rfl

/-- `Statement:` `S4` at `firedOdd r` iff Markov at `r`. -/
theorem shift_transform_iff (r : ℕ → Bool) : S4 (firedOdd r) ↔ MPat r := by
  constructor
  · intro h hnn
    have hnec : ¬ EventuallyConstTape (firedOdd r) := by
      rintro ⟨N, b, hb⟩
      apply hnn
      rintro ⟨j, hj⟩
      have e1 : fired r (N + j) = true := (fired_iff r _).2 ⟨j, Nat.le_add_left _ _, hj⟩
      have e2 : fired r (N + j + 1) = true :=
        (fired_iff r _).2 ⟨j, Nat.le_succ_of_le (Nat.le_add_left _ _), hj⟩
      have h1 := hb (N + j) (Nat.le_add_right _ _)
      have h2 := hb (N + j + 1) (Nat.le_succ_of_le (Nat.le_add_right _ _))
      simp only [firedOdd, e1, e2, Bool.true_and, Nat.bodd_succ] at h1 h2
      rw [← h1] at h2
      cases hbo : Nat.bodd (N + j) <;> rw [hbo] at h2 <;> cases h2
    obtain ⟨⟨i, hi⟩, -⟩ := h hnec 0
    rw [Nat.add_zero] at hi
    have hfi : fired r i = true := by
      cases hf : fired r i with
      | true => rfl
      | false => exact absurd (by simp only [firedOdd, hf, Bool.false_and]; rfl) hi
    obtain ⟨k, -, hk⟩ := (fired_iff r i).1 hfi
    exact ⟨k, hk⟩
  · intro hmp hnec n
    have hnn : ¬ ¬ ∃ k, r k = true := fun hn => hnec ⟨0, false, fun k _ => by
      have : fired r k = false := by
        cases hf : fired r k with
        | false => rfl
        | true => exact absurd ((fired_iff r k).1 hf |>.elim fun j hj => ⟨j, hj.2⟩) hn
      simp only [firedOdd, this, Bool.false_and]⟩
    obtain ⟨k, hk⟩ := hmp hnn
    refine ⟨⟨2 * (n + k) + 1 - n, ?_⟩, ⟨n, ?_⟩⟩
    · rw [Nat.sub_add_cancel (by omega)]
      have hf : fired r (2 * (n + k) + 1) = true := (fired_iff r _).2 ⟨k, by omega, hk⟩
      simp only [firedOdd, hf, bodd_two_mul_add_one', Bool.true_and]
      decide
    · simp only [firedOdd, bodd_add_self, Bool.and_false]
      decide

/-- `Statement:` `α` has three pairwise distinct points. -/
def Three (α : Type) : Prop := ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c

/-- `Statement:` case 9 at one carrier `α`. -/
def RunCloseThree (α : Type) : Prop :=
  ∀ (M : Motion α) (s : ℕ → α), (∀ n, ¬ M.IsLanding (s n)) → ∀ n : ℕ,
    M.up (s n) ≠ M.up (s 0) → Three α

/-- `Statement:` distinct `x`, `y` and a partial element `(P, f)` avoiding both give, under `¬¬ P`,
three distinct points. -/
def PartialThird (α : Type) : Prop :=
  ∀ x y : α, x ≠ y → ∀ (P : Prop) (f : P → α), (∀ h, f h ≠ x ∧ f h ≠ y) → ¬¬ P → Three α

/-- `Statement:` `¬¬`-stability of `Three α` gives case 9 at `α`. -/
theorem runCloseThree_of_dne_three {α : Type} (hd : ¬¬ Three α → Three α) : RunCloseThree α := by
  intro M s hint n hne
  apply hd
  intro hn
  have hab : s n ≠ s 0 := fun e => hne (e ▸ rfl)
  have nl : ∀ {x y : α}, y ∈ M.up x → ¬ M.IsLanding x → y ≠ x :=
    fun hy hx e => hx (e ▸ M.up_idem _ _ hy)
  have k1 : ¬ (M.up (s n)).Dom := fun h1 => hn ⟨s n, s 0, (M.up (s n)).get h1, hab,
    fun e => hint 0 (e ▸ M.up_idem _ _ (Part.get_mem h1)), (nl (Part.get_mem h1) (hint n)).symm⟩
  have k0 : ¬ (M.up (s 0)).Dom := fun h0 => hn ⟨s n, s 0, (M.up (s 0)).get h0, hab,
    (nl (Part.get_mem h0) (hint 0)).symm, fun e => hint n (e ▸ M.up_idem _ _ (Part.get_mem h0))⟩
  exact hne ((Part.eq_none_iff'.2 k1).trans (Part.eq_none_iff'.2 k0).symm)

/-- `Statement:` case 9 at `α` gives `PartialThird α`. -/
theorem partialThird_of_runCloseThree {α : Type} (h : RunCloseThree α) : PartialThird α := by
  intro x y hxy P f hf hnn
  let M : Motion α := ⟨fun a => ⟨(a = x ∨ ∃ h, a = f h) ∧ P, fun hd => f hd.2⟩,
    fun _ _ hb => by obtain ⟨hd, e⟩ := hb; exact ⟨⟨Or.inr ⟨hd.2, e.symm⟩, hd.2⟩, e⟩,
    fun _ _ => True⟩
  let s : ℕ → α := fun n => match n with
    | 0 => y
    | _ + 1 => x
  have hint : ∀ n, ¬ M.IsLanding (s n) := by
    intro n hl
    cases n with
    | zero => obtain ⟨hd, e⟩ := hl; exact (hf hd.2).2 e
    | succ k => obtain ⟨hd, e⟩ := hl; exact (hf hd.2).1 e
  have hne : M.up (s 1) ≠ M.up (s 0) := fun e => hnn fun hp => by
    have hd : (y = x ∨ ∃ h, y = f h) ∧ P :=
      (congrArg Part.Dom e).mp (show (x = x ∨ ∃ h, x = f h) ∧ P from ⟨Or.inl rfl, hp⟩)
    rcases hd.1 with h1 | ⟨h, h1⟩
    · exact hxy h1.symm
    · exact (hf h).2 h1.symm
  exact h M s hint 1 hne

/-- `Statement:` three distinct points in `Bool ⊕ PLift q` give `q`. -/
theorem q_of_three_sumPLift {q : Prop} : Three (Bool ⊕ PLift q) → q := by
  rintro ⟨a, b, c, hab, hbc, hac⟩
  match a, b, c, hab, hbc, hac with
  | Sum.inr h, _, _, _, _, _ => exact h.down
  | _, Sum.inr h, _, _, _, _ => exact h.down
  | _, _, Sum.inr h, _, _, _ => exact h.down
  | Sum.inl x, Sum.inl y, Sum.inl z, hab, hbc, hac =>
    exfalso
    cases x <;> cases y <;> cases z <;>
      first | exact hab rfl | exact hbc rfl | exact hac rfl

/-- `Statement:` case 9 at `Bool ⊕ PLift q` is `¬¬ q → q`. -/
theorem runCloseThree_sumPLift_iff (q : Prop) :
    RunCloseThree (Bool ⊕ PLift q) ↔ (¬¬ q → q) := by
  constructor
  · intro h hnn
    exact q_of_three_sumPLift (partialThird_of_runCloseThree h (Sum.inl false) (Sum.inl true)
      (fun e => by cases e) q (fun hq => Sum.inr ⟨hq⟩) (fun _ => ⟨nofun, nofun⟩) hnn)
  · intro hd
    refine runCloseThree_of_dne_three fun hnn => ?_
    have hq : q := hd fun hn => hnn fun t => hn (q_of_three_sumPLift t)
    have h1 : (Sum.inl false : Bool ⊕ PLift q) ≠ Sum.inl true := Sum.inl_injective.ne (by decide)
    have h2 : (Sum.inl true : Bool ⊕ PLift q) ≠ Sum.inr ⟨hq⟩ := Sum.inl_ne_inr
    have h3 : (Sum.inl false : Bool ⊕ PLift q) ≠ Sum.inr ⟨hq⟩ := Sum.inl_ne_inr
    exact ⟨Sum.inl false, Sum.inl true, Sum.inr ⟨hq⟩, h1, h2, h3⟩

/-- `Statement:` equality on `Bool ⊕ PLift q` is decided, for every `q`. -/
theorem decEq_sumPLift (q : Prop) : DecEqP (Bool ⊕ PLift q) := by
  rintro (x | x) (y | y)
  · exact (Decidable.em (x = y)).imp (congrArg Sum.inl) fun h e => h (Sum.inl_injective e)
  · exact Or.inr nofun
  · exact Or.inr nofun
  · exact Or.inl (congrArg Sum.inr (by cases x; cases y; rfl))

section Case10

variable {n : ℕ}

section Col

variable (E : Fin n → Prop) (b : Fin n)

/-- `Statement:` the column `E` has `b` as its only member. -/
def Only : Prop := ∀ y, E y ↔ y = b

/-- `Statement:` the column of `flipLoops` at `b`. -/
def flipCol : Fin n → Prop := fun x => (E x ∧ ¬ Only E b) ∨ (x = b ∧ ∀ y, ¬ E y)

/-- `Statement:` the flipped column is empty iff `¬¬ Only E b`. -/
theorem none_flipCol_iff : (∀ y, ¬ flipCol E b y) ↔ ¬¬ Only E b := by
  constructor
  · intro h hO
    have hN : ∀ y, ¬ E y := fun y hy => h y (Or.inl ⟨hy, hO⟩)
    exact h b (Or.inr ⟨rfl, hN⟩)
  · intro hnn y hy
    rcases hy with ⟨_, hO⟩ | ⟨_, hN⟩
    · exact hnn hO
    · exact hnn fun hO => hN b ((hO b).2 rfl)

/-- `Statement:` off `Only`, with `b ∈ E`, flipping leaves the column unchanged. -/
theorem flipCol_iff_of (hnO : ¬ Only E b) (hb : E b) (y : Fin n) : flipCol E b y ↔ E y :=
  ⟨fun h => h.elim And.left (fun h => absurd hb (h.2 b)), fun h => Or.inl ⟨h, hnO⟩⟩

/-- `Statement:` an empty column flips to `Only · b`. -/
theorem only_flipCol_of_none (hN : ∀ y, ¬ E y) : Only (flipCol E b) b := fun y =>
  ⟨fun h => h.elim (fun h => absurd h.1 (hN y)) And.left, fun h => Or.inr ⟨h, hN⟩⟩

-- For two subsets, the first empty and the second inhabited, or both inhabited and different:
-- `ZeroParadox/Category/ShapeSwap.lean`, `inv_iff_empty` and `inv_iff_inhabited`.
/-- `Statement:` flipping twice restores the column iff `Only E b` is `¬¬`-stable and decided when
`b ∈ E`. -/
theorem flipCol_flipCol_iff :
    (∀ x, flipCol (flipCol E b) b x ↔ E x) ↔
      ((¬¬ Only E b → Only E b) ∧ (E b → Only E b ∨ ¬ Only E b)) := by
  constructor
  · intro H
    have stab : ¬¬ Only E b → Only E b := by
      intro hnn
      have hb : E b := (H b).1 (Or.inr ⟨rfl, (none_flipCol_iff E b).2 hnn⟩)
      intro y
      constructor
      · intro hy
        rcases Decidable.em (y = b) with h | h
        · exact h
        · exact absurd (fun hO => h ((hO y).1 hy)) hnn
      · intro hy; exact hy ▸ hb
    refine ⟨stab, fun hb => ?_⟩
    rcases (H b).2 hb with ⟨hf, _⟩ | ⟨_, hN'⟩
    · rcases hf with ⟨_, hnO⟩ | ⟨_, hN⟩
      · exact Or.inr hnO
      · exact absurd hb (hN b)
    · exact Or.inl (stab ((none_flipCol_iff E b).1 hN'))
  · rintro ⟨stab, dec⟩ x
    constructor
    · rintro (⟨hf, hO'⟩ | ⟨hxb, hN'⟩)
      · rcases hf with ⟨hx, _⟩ | ⟨_, hN⟩
        · exact hx
        · exact absurd (only_flipCol_of_none E b hN) hO'
      · exact ((stab ((none_flipCol_iff E b).1 hN')) x).2 hxb
    · intro hx
      rcases Decidable.em (x = b) with hxb | hxb
      · have hb : E b := hxb ▸ hx
        rcases dec hb with hO | hnO
        · exact Or.inr ⟨hxb, (none_flipCol_iff E b).2 fun h => h hO⟩
        · exact Or.inl ⟨Or.inl ⟨hx, hnO⟩,
            fun hO' => hnO fun y => (flipCol_iff_of E b hnO hb y).symm.trans (hO' y)⟩
      · have hnO : ¬ Only E b := fun hO => hxb ((hO x).1 hx)
        exact Or.inl ⟨Or.inl ⟨hx, hnO⟩, fun hO' => hxb ((hO' x).1 (Or.inl ⟨hx, hnO⟩))⟩

end Col

/-- `Statement:` node `b` of `A` has itself as its only member. -/
def SoleSelf (A : MemGraph n) (b : Fin n) : Prop := Only (fun y => A.edge y b) b

/-- `Statement:` graph equality after `flipLoops` twice is edgewise equivalence. -/
theorem flipLoops_flipLoops_eq_iff_edge (A : MemGraph n) :
    A.flipLoops.flipLoops = A ↔ ∀ a b, A.flipLoops.flipLoops.edge a b ↔ A.edge a b := by
  constructor
  · intro h a b; rw [h]
  · intro h
    obtain ⟨e, r⟩ := A
    show MemGraph.mk _ _ = MemGraph.mk _ _
    congr 1
    funext a b
    exact propext (h a b)

/-- `Statement:` case 10 at one graph: `flipLoops` is an involution on `A` iff, at each node, `SoleSelf`
is `¬¬`-stable, and decided wherever the node is a member of itself. -/
theorem flipLoops_flipLoops_carrier_iff (A : MemGraph n) :
    A.flipLoops.flipLoops = A ↔
      ∀ b, (¬¬ SoleSelf A b → SoleSelf A b) ∧ (A.edge b b → SoleSelf A b ∨ ¬ SoleSelf A b) := by
  rw [flipLoops_flipLoops_eq_iff_edge]
  constructor
  · intro h b
    exact (flipCol_flipCol_iff (fun y => A.edge y b) b).1 fun x => h x b
  · intro h a b
    exact (flipCol_flipCol_iff (fun y => A.edge y b) b).2 (h b) a

/-- `Statement:` `SoleSelf` decided at every node gives case 10 at `A`. -/
theorem flipLoops_flipLoops_of_decidedSoleSelf (A : MemGraph n)
    (h : ∀ b, SoleSelf A b ∨ ¬ SoleSelf A b) : A.flipLoops.flipLoops = A :=
  (flipLoops_flipLoops_carrier_iff A).2 fun b =>
    ⟨fun hnn => (h b).elim id fun hn => absurd hn hnn, fun _ => h b⟩

/-- `Statement:` `DecidableRel A.edge` decides `SoleSelf` at every node. -/
theorem decidedSoleSelf_of_decidableRel (A : MemGraph n) (d : DecidableRel A.edge) :
    ∀ b, SoleSelf A b ∨ ¬ SoleSelf A b := fun b => by
  unfold SoleSelf Only; exact Decidable.em _

end Case10

/-- `Statement:` at `selfQ q`, `SoleSelf` is `q`. -/
theorem soleSelf_selfQ_iff (q : Prop) (b : Fin 1) : SoleSelf (selfQ q) b ↔ q :=
  ⟨fun h => (h b).2 rfl, fun hq _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => hq⟩⟩

/-- `Statement:` case 10 at `selfQ q` is `¬¬ q → q`. -/
theorem flipLoops_selfQ_iff (q : Prop) :
    (selfQ q).flipLoops.flipLoops = selfQ q ↔ (¬¬ q → q) := by
  rw [flipLoops_flipLoops_carrier_iff]
  constructor
  · intro h hnn
    exact (soleSelf_selfQ_iff q 0).1
      ((h 0).1 fun hn => hnn fun hq => hn ((soleSelf_selfQ_iff q 0).2 hq))
  · intro hs b
    refine ⟨fun hnn => (soleSelf_selfQ_iff q b).2 (hs fun hn => hnn fun h => hn
      ((soleSelf_selfQ_iff q b).1 h)), fun hq => Or.inl ((soleSelf_selfQ_iff q b).2 hq)⟩

/-- `Statement:` case 10 holds at `selfQ (¬ r)`. -/
theorem flipLoops_selfQ_not (r : Prop) : (selfQ (¬ r)).flipLoops.flipLoops = selfQ (¬ r) :=
  (flipLoops_selfQ_iff _).2 fun h hr => h fun hn => hn hr

/-- `Statement:` "case 10 at a graph decides its self-loops", for every graph, gives weak excluded middle;
its exact strength is `involution_imp_decidedLoops_iff_em`. -/
theorem wem_of_involution_imp_decidedLoops
    (h : ∀ (n : ℕ) (A : MemGraph n), A.flipLoops.flipLoops = A → ∀ i, A.edge i i ∨ ¬ A.edge i i) :
    WeakExcludedMiddle :=
  fun r => h 1 _ (flipLoops_selfQ_not r) 0

/-- `Statement:` node 0 is a member of itself; node 1 is a member of node 0 exactly when `q`. -/
def twoQ (q : Prop) : MemGraph 2 := ⟨fun a b => b = 0 ∧ (a = 0 ∨ q), 0⟩

/-- `Statement:` the self-loops of `twoQ q` are decided. -/
theorem decidedLoops_twoQ (q : Prop) : ∀ i, (twoQ q).edge i i ∨ ¬ (twoQ q).edge i i := fun i => by
  rcases Decidable.em (i = 0) with h | h
  · exact Or.inl ⟨h, Or.inl h⟩
  · exact Or.inr fun hh => h hh.1

/-- `Statement:` `SoleSelf` at node 0 of `twoQ q` is `¬ q`. -/
theorem soleSelf_twoQ_zero_iff (q : Prop) : SoleSelf (twoQ q) 0 ↔ ¬ q := by
  constructor
  · intro h hq
    exact absurd ((h 1).1 ⟨rfl, Or.inr hq⟩) (by decide)
  · intro hnq y
    constructor
    · rintro ⟨-, h0 | hq⟩
      · exact h0
      · exact absurd hq hnq
    · intro hy; exact ⟨rfl, Or.inl hy⟩

/-- `Statement:` case 10 at `twoQ q` gives `¬ q ∨ ¬¬ q`. -/
theorem wem_instance_of_involution_twoQ (q : Prop)
    (h : (twoQ q).flipLoops.flipLoops = twoQ q) : ¬ q ∨ ¬¬ q := by
  rcases ((flipLoops_flipLoops_carrier_iff _).1 h 0).2 ⟨rfl, Or.inl rfl⟩ with hs | hs
  · exact Or.inl ((soleSelf_twoQ_zero_iff q).1 hs)
  · exact Or.inr fun hn => hs ((soleSelf_twoQ_zero_iff q).2 hn)

/-- `Statement:` "decided self-loops give case 10", for every graph, gives weak excluded middle; both
directions are `decidedLoops_imp_involution_iff_wem`. -/
theorem wem_of_decidedLoops_imp_involution
    (h : ∀ (n : ℕ) (A : MemGraph n), (∀ i, A.edge i i ∨ ¬ A.edge i i) →
      A.flipLoops.flipLoops = A) : WeakExcludedMiddle :=
  fun q => wem_instance_of_involution_twoQ q (h 2 _ (decidedLoops_twoQ q))

/-- `Statement:` two nodes, both members of node 0 exactly when `q`; node 1 has no member. -/
def bothQ (q : Prop) : MemGraph 2 := ⟨fun _ b => b = 0 ∧ q, 0⟩

/-- `Statement:` no node of `bothQ q` has itself as its only member, for any `q`. -/
theorem not_soleSelf_bothQ (q : Prop) (b : Fin 2) : ¬ SoleSelf (bothQ q) b := by
  intro h
  obtain ⟨hb0, hq⟩ := (h b).2 rfl
  subst hb0
  exact absurd ((h 1).1 ⟨rfl, hq⟩) (by decide)

/-- `Statement:` case 10 holds at `bothQ q`, for every `q`. -/
theorem flipLoops_bothQ (q : Prop) : (bothQ q).flipLoops.flipLoops = bothQ q :=
  flipLoops_flipLoops_of_decidedSoleSelf _ fun b => Or.inr (not_soleSelf_bothQ q b)

/-- `Statement:` the self-loops of `bothQ q` are decided iff `q ∨ ¬ q`. -/
theorem decidedLoops_bothQ_iff (q : Prop) :
    (∀ i, (bothQ q).edge i i ∨ ¬ (bothQ q).edge i i) ↔ (q ∨ ¬ q) := by
  constructor
  · intro h
    exact (h 0).imp And.right fun hn hq => hn ⟨rfl, hq⟩
  · intro hq i
    rcases Decidable.em (i = 0) with hi | hi
    · exact hq.imp (fun h => ⟨hi, h⟩) fun hn h => hn h.2
    · exact Or.inr fun h => hi h.1

/-- `Statement:` "case 10 at a graph decides its self-loops", for every graph, is excluded middle. -/
theorem involution_imp_decidedLoops_iff_em :
    (∀ (n : ℕ) (A : MemGraph n), A.flipLoops.flipLoops = A → ∀ i, A.edge i i ∨ ¬ A.edge i i) ↔
      ExcludedMiddle :=
  ⟨fun h q => (decidedLoops_bothQ_iff q).1 (h 2 _ (flipLoops_bothQ q)),
    fun em _ _ _ _ => em _⟩

/-- `Statement:` where the self-loop at `b` is decided, `SoleSelf` at `b` is `¬¬`-stable. -/
theorem soleSelf_stable_of_decidedLoop {n : ℕ} (A : MemGraph n) (b : Fin n)
    (hd : A.edge b b ∨ ¬ A.edge b b) (hnn : ¬¬ SoleSelf A b) : SoleSelf A b := by
  intro y
  constructor
  · intro hy
    rcases Decidable.em (y = b) with h | h
    · exact h
    · exact absurd (fun hO => h ((hO y).1 hy)) hnn
  · rintro rfl
    exact hd.elim id fun h => absurd (fun hO => h ((hO y).2 rfl)) hnn

/-- `Statement:` "decided self-loops give case 10", for every graph, is weak excluded middle. -/
theorem decidedLoops_imp_involution_iff_wem :
    (∀ (n : ℕ) (A : MemGraph n), (∀ i, A.edge i i ∨ ¬ A.edge i i) → A.flipLoops.flipLoops = A) ↔
      WeakExcludedMiddle :=
  ⟨wem_of_decidedLoops_imp_involution, fun wem _ A hd =>
    flipLoops_flipLoops_of_decidedSoleSelf A fun b => (wem (SoleSelf A b)).elim Or.inr
      fun hnn => Or.inl (soleSelf_stable_of_decidedLoop A b (hd b) hnn)⟩

/-- `Statement:` some `c` on a cycle of `r` reaches `a`. -/
def CycleBelow {α : Type} (r : α → α → Prop) (a : α) : Prop :=
  ∃ c, Relation.ReflTransGen r c a ∧ Relation.TransGen r c c

/-- `Statement:` case 11 at one relation and one point. -/
def S11 {α : Type} (r : α → α → Prop) (a : α) : Prop := ¬ Acc r a ↔ CycleBelow r a

/-- `Statement:` case 11 at one finite carrier, over every relation and point. -/
def S11Carrier (α : Type) [Finite α] : Prop := ∀ (r : α → α → Prop) (a : α), S11 r a

/-- `Statement:` over `Fin n`, `¬¬ P i` for every `i` gives `¬¬ ∀ i, P i`. -/
theorem dn_forall_fin : ∀ (n : ℕ) (P : Fin n → Prop), (∀ i, ¬¬ P i) → ¬¬ ∀ i, P i
  | 0, _, _ => fun hn => hn (fun i => i.elim0)
  | n + 1, P, h => fun hn =>
      h 0 fun h0 => dn_forall_fin n (fun i => P i.succ) (fun i => h i.succ)
        (fun hall => hn (fun i => Fin.cases (motive := P) h0 hall i))

/-- `Statement:` over a finite carrier, `¬¬ P x` for every `x` gives `¬¬ ∀ x, P x`. -/
theorem dn_forall_finite {α : Type} [hfin : Finite α] (P : α → Prop) (h : ∀ x, ¬¬ P x) :
    ¬¬ ∀ x, P x := fun hn => by
  cases hfin with
  | @intro n e =>
    refine dn_forall_fin n (fun i => P (e.symm i)) (fun i => h _) (fun hall => hn fun x => ?_)
    have := hall (e x)
    rwa [Equiv.symm_apply_apply] at this

/-- `Statement:` on a finite carrier, a point not accessible has, under `¬¬`, a predecessor not
accessible. -/
theorem nn_exists_not_acc {α : Type} [Finite α] (r : α → α → Prop) {y : α} (hy : ¬ Acc r y) :
    ¬¬ ∃ x, r x y ∧ ¬ Acc r x := fun hno => by
  have h : ∀ x, ¬¬ (r x y → Acc r x) := fun x hn =>
    have hnb : ¬ Acc r x := fun hb => hn fun _ => hb
    have hna : ¬¬ r x y := fun na => hn fun ha => absurd ha na
    hna fun hx => hno ⟨x, hx, hnb⟩
  exact dn_forall_finite _ h fun hall => hy (Acc.intro y fun x hx => hall x hx)

/-- `Statement:` on a finite carrier, under `¬¬`, descending chains of every length below a point not
accessible. -/
theorem nn_chain {α : Type} [Finite α] (r : α → α → Prop) {a : α} (ha : ¬ Acc r a) :
    ∀ k : ℕ, ¬¬ ∃ f : ℕ → α, f 0 = a ∧
      (∀ i j, i < j → j ≤ k → Relation.TransGen r (f j) (f i)) ∧ ¬ Acc r (f k) := by
  intro k
  induction k with
  | zero => exact fun hn => hn ⟨fun _ => a, rfl, fun i j h1 h2 => absurd h1 (by omega), ha⟩
  | succ k ih =>
    intro hn
    apply ih
    rintro ⟨f, f0, hf, hk⟩
    apply nn_exists_not_acc r hk
    rintro ⟨x, hx, hxn⟩
    apply hn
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

/-- `Statement:` on a finite carrier, not accessible gives `¬¬` a cycle below. -/
theorem not_acc_imp_nn_cycle {α : Type} [hfin : Finite α] (r : α → α → Prop) {a : α}
    (ha : ¬ Acc r a) : ¬¬ CycleBelow r a := fun hnC => by
  cases hfin with
  | @intro n e =>
    apply @nn_chain α (Finite.intro e) r a ha n
    rintro ⟨f, f0, hf, -⟩
    obtain ⟨i, j, hij, hj, he⟩ :=
      natPigeonhole n (fun i => (e (f i)).val) (fun i _ => (e (f i)).isLt)
    have hfe : f i = f j := e.injective (Fin.ext he)
    apply hnC
    refine ⟨f i, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [f0]
      · rw [← f0]; exact (hf 0 i h0 (by omega)).to_reflTransGen
    · have := hf i j hij (by omega)
      rw [hfe] at this ⊢
      exact this

/-- `Statement:` a cycle below `a` makes `a` not accessible. -/
theorem not_acc_of_cycleBelow {α : Type} (r : α → α → Prop) {a : α} (h : CycleBelow r a) :
    ¬ Acc r a := by
  obtain ⟨c, hca, hcc⟩ := h
  exact fun ha => Motion.not_acc_of_cycle r hcc (Motion.acc_of_reflTransGen r hca ha)

/-- `Statement:` on a finite carrier, not accessible iff `¬¬` a cycle below. -/
theorem not_acc_iff_nn_cycleBelow {α : Type} [Finite α] (r : α → α → Prop) (a : α) :
    ¬ Acc r a ↔ ¬¬ CycleBelow r a :=
  ⟨not_acc_imp_nn_cycle r, fun hnn ha => hnn fun hc => not_acc_of_cycleBelow r hc ha⟩

/-- `Statement:` on a finite carrier, case 11 at one relation and point iff `CycleBelow r a` is `¬¬`-stable. -/
theorem s11_iff_stable {α : Type} [Finite α] (r : α → α → Prop) (a : α) :
    S11 r a ↔ (¬¬ CycleBelow r a → CycleBelow r a) := by
  constructor
  · intro h hnn
    exact h.1 ((not_acc_iff_nn_cycleBelow r a).2 hnn)
  · intro hst
    exact ⟨fun ha => hst ((not_acc_iff_nn_cycleBelow r a).1 ha), not_acc_of_cycleBelow r⟩

/-- `Statement:` with the constant relation `q`, a cycle below any point is `q`. -/
theorem cycleBelow_const_iff {α : Type} (q : Prop) (a : α) :
    CycleBelow (fun _ _ : α => q) a ↔ q := by
  constructor
  · rintro ⟨_, _, hcc⟩
    cases hcc with
    | single h => exact h
    | tail _ h => exact h
  · intro hq
    exact ⟨a, Relation.ReflTransGen.refl, Relation.TransGen.single hq⟩

/-- `Statement:` on an inhabited finite carrier, case 11 over every relation gives excluded middle. -/
theorem em_of_s11Carrier (α : Type) [Finite α] (a₀ : α) (h : S11Carrier α) : ExcludedMiddle := by
  have dne : ∀ q : Prop, ¬¬ q → q := fun q hnn =>
    (cycleBelow_const_iff q a₀).1 ((s11_iff_stable (fun _ _ => q) a₀).1 (h _ a₀)
      fun hn => hnn fun hq => hn ((cycleBelow_const_iff q a₀).2 hq))
  exact fun p => dne _ fun hn => hn (Or.inr fun hp => hn (Or.inl hp))

/-- `Statement:` on an inhabited finite carrier, case 11 over every relation is excluded middle. -/
theorem s11Carrier_iff_em (α : Type) [Finite α] (a₀ : α) : S11Carrier α ↔ ExcludedMiddle :=
  ⟨em_of_s11Carrier α a₀, fun em r a => Motion.not_acc_iff_reaches_cycle_of_em em α r a⟩

/-! ## § V. A decider on sets: case 12 -/

/-- `Statement:` case 12 at one carrier `X`. -/
def D12 (X : Type) : Prop :=
  ∀ (s : X → X), Function.Injective s → ∀ p : X, s p = p →
    (∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) →
    ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ S.Infinite

/-- `Statement:` a set containing `p` all of whose members are `p` is finite. -/
theorem finite_of_all_eq {X : Type} {S : Set X} (p : X) (hp : p ∈ S) (h : ∀ y ∈ S, y = p) :
    S.Finite :=
  Finite.intro (α := S) (n := 1)
    ⟨fun _ => 0, fun _ => ⟨p, hp⟩, fun ⟨y, hy⟩ => Subtype.ext (h y hy).symm,
      fun i => Fin.ext (by have := i.2; omega)⟩

/-- `Statement:` case 12 at `X` iff every admissible invariant set is a subsingleton or not one. -/
theorem d12_iff_decided_subsingleton (X : Type) :
    D12 X ↔ ∀ (s : X → X), Function.Injective s → ∀ p : X, s p = p →
      (∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) →
      ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ ¬ S.Subsingleton :=
  ⟨fun h s hs p hp hper S hS => (orbit_dichotomy_iff_decided hs hper hS).1 (h s hs p hp hper S hS),
   fun h s hs p hp hper S hS => (orbit_dichotomy_iff_decided hs hper hS).2 (h s hs p hp hper S hS)⟩

/-- `Statement:` case 12 at `X` decides equality with the fixed point of every admissible dynamics. -/
theorem decEq_fixed_of_d12 {X : Type} (h : D12 X) (s : X → X) (hs : Function.Injective s) (p : X)
    (hp : s p = p) (hper : ∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) (x : X) :
    x = p ∨ x ≠ p := by
  let S : Set X := {y | y = p ∨ ∃ n : ℕ, y = s^[n] x}
  have hS : ∀ y ∈ S, s y ∈ S := by
    rintro y (rfl | ⟨n, rfl⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨n + 1, (Function.iterate_succ_apply' s n x).symm⟩
  rcases h s hs p hp hper S hS with hsub | hinf
  · exact Or.inl (hsub (Or.inr ⟨0, rfl⟩ : x ∈ S) (Or.inl rfl : p ∈ S))
  · refine Or.inr fun hxp => hinf (finite_of_all_eq p (Or.inl rfl) ?_)
    rintro y (rfl | ⟨n, rfl⟩)
    · rfl
    · subst hxp; exact Function.iterate_fixed hp n

/-- `Statement:` case 12 at `X` with one admissible dynamics and a point off its fixed point gives
weak excluded middle. -/
theorem wem_of_d12_free_orbit {X : Type} (h : D12 X) (s : X → X) (hs : Function.Injective s) (p : X)
    (hp : s p = p) (hper : ∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p) (x₀ : X) (hx₀ : x₀ ≠ p) :
    WeakExcludedMiddle := by
  intro q
  let S : Set X := {y | y = p ∨ (q ∧ ∃ n : ℕ, y = s^[n] x₀)}
  have hS : ∀ y ∈ S, s y ∈ S := by
    rintro y (rfl | ⟨hq, n, rfl⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨hq, n + 1, (Function.iterate_succ_apply' s n x₀).symm⟩
  rcases h s hs p hp hper S hS with hsub | hinf
  · exact Or.inl fun hq => hx₀ (hsub (Or.inr ⟨hq, 0, rfl⟩ : x₀ ∈ S) (Or.inl rfl : p ∈ S))
  · refine Or.inr fun hnq => hinf (finite_of_all_eq p (Or.inl rfl) ?_)
    rintro y (rfl | ⟨hq, -⟩)
    · rfl
    · exact absurd hq hnq

/-- `Statement:` `s` injective, `p` fixed, and `p` the only periodic point of `s`. -/
def Admissible {X : Type} (s : X → X) (p : X) : Prop :=
  Function.Injective s ∧ s p = p ∧ ∀ (x : X) (n : ℕ), 0 < n → s^[n] x = x → x = p

/-- `Statement:` the successor on `Option ℕ`, fixing `none`, is admissible. -/
theorem optionSucc_admissible : Admissible (Option.map Nat.succ) (none : Option ℕ) := by
  refine ⟨?_, rfl, ?_⟩
  · intro x y hxy
    cases x <;> cases y
    · rfl
    · cases hxy
    · cases hxy
    · exact congrArg some (Nat.succ_injective (Option.some_inj.mp hxy))
  · intro x n hn hx
    cases x with
    | none => rfl
    | some k =>
      rw [optionSucc_iter] at hx
      have : k + n = k := Option.some_inj.mp hx
      omega

/-- `Statement:` on `Option ℕ` equality is decided, and case 12 there is weak excluded middle. -/
theorem optionNat_decEq_and_d12_iff_wem :
    DecEqP (Option ℕ) ∧ (D12 (Option ℕ) ↔ WeakExcludedMiddle) := by
  refine ⟨fun x y => Decidable.em (x = y), ?_, ?_⟩
  · intro h
    obtain ⟨hs, hp, hper⟩ := optionSucc_admissible
    exact wem_of_d12_free_orbit h _ hs none hp hper (some 0) (fun e => by cases e)
  · intro wem
    exact orbit_dichotomy_of_wem_stable wem (Option ℕ)
      (fun x y hnn => Decidable.of_not_not hnn)

/-- `Statement:` case 12 at the quotient of `Option ℕ` by `propQuotSetoid q` gives `q ∨ ¬ q`. -/
theorem em_q_of_d12_propQuot (q : Prop) (h : D12 (Quotient (propQuotSetoid q))) : q ∨ ¬ q := by
  rcases decEq_fixed_of_d12 h (propQuotShift q) (propQuotShift_injective q)
      (Quotient.mk _ none) rfl (propQuotShift_per q) (Quotient.mk _ (some 0)) with e | hne
  · rcases Quotient.exact e with e' | hq
    · cases e'
    · exact Or.inl hq
  · exact Or.inr fun hq => hne (Quotient.sound (Or.inr hq))

/-- `Statement:` case 12's conclusion for one map `s`. -/
def D12At {X : Type} (s : X → X) : Prop :=
  ∀ S : Set X, (∀ x ∈ S, s x ∈ S) → S.Subsingleton ∨ S.Infinite

/-- `Statement:` for a map fixing `p`, case 12's conclusion gives both: equality with `p` is decided;
and either `X` is a subsingleton or weak excluded middle holds. -/
theorem decided_and_of_d12At {X : Type} {s : X → X} {p : X} (hp : s p = p) (d : D12At s) :
    (∀ x, x = p ∨ x ≠ p) ∧ ((∀ x y : X, x = y) ∨ WeakExcludedMiddle) := by
  refine ⟨fun x => ?_, ?_⟩
  · let S : Set X := {y | y = p ∨ ∃ n : ℕ, y = s^[n] x}
    have hS : ∀ y ∈ S, s y ∈ S := by
      rintro y (rfl | ⟨n, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨n + 1, (Function.iterate_succ_apply' s n x).symm⟩
    rcases d S hS with hsub | hinf
    · exact Or.inl (hsub (Or.inr ⟨0, rfl⟩ : x ∈ S) (Or.inl rfl : p ∈ S))
    · refine Or.inr fun hxp => hinf (finite_of_all_eq p (Or.inl rfl) ?_)
      rintro y (rfl | ⟨n, rfl⟩)
      · rfl
      · subst hxp; exact Function.iterate_fixed hp n
  · rcases d Set.univ (fun _ _ => trivial) with hX | hX
    · exact Or.inl fun x y => hX trivial trivial
    · refine Or.inr fun q => ?_
      have hS : ∀ y ∈ ({y | y = p ∨ q} : Set X), s y ∈ ({y | y = p ∨ q} : Set X) := by
        rintro y (rfl | hq)
        · exact Or.inl hp
        · exact Or.inr hq
      rcases d _ hS with hsub | hinf
      · exact Or.inl fun hq =>
          hX (finite_of_all_eq p trivial fun y _ => hsub (Or.inr hq) (Or.inl rfl))
      · refine Or.inr fun hnq => hinf (finite_of_all_eq p (Or.inl rfl) ?_)
        rintro y (rfl | hq)
        · rfl
        · exact absurd hq hnq

/-- `Statement:` for a map fixing `p` with no other eventually periodic point, case 12's conclusion holds
iff both hold: equality with `p` is decided; and either `X` is a subsingleton or weak excluded middle
holds. The map need not be one-to-one. -/
theorem d12At_iff_of_eventuallyPeriodic {X : Type} {s : X → X} {p : X} (hp : s p = p)
    (hev : ∀ (x : X) (m n : ℕ), m < n → s^[m] x = s^[n] x → x = p) :
    D12At s ↔ (∀ x, x = p ∨ x ≠ p) ∧ ((∀ x y : X, x = y) ∨ WeakExcludedMiddle) := by
  refine ⟨decided_and_of_d12At hp, ?_⟩
  rintro ⟨hdec, hX | wem⟩ S hS
  · exact Or.inl fun a _ b _ => hX a b
  · rcases wem (∃ x ∈ S, x ≠ p) with hn | hnn
    · have all : ∀ x ∈ S, x = p := fun x hx => (hdec x).resolve_right fun hne => hn ⟨x, hx, hne⟩
      exact Or.inl fun a ha b hb => (all a ha).trans (all b hb).symm
    · refine Or.inr fun hfin => hnn ?_
      rintro ⟨x, hx, hne⟩
      cases hfin with | @intro N e =>
      have horb : ∀ n : ℕ, s^[n] x ∈ S := by
        intro n
        induction n with
        | zero => exact hx
        | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih
      obtain ⟨i, j, hij, -, he⟩ :=
        natPigeonhole N (fun i => (e ⟨s^[i] x, horb i⟩).val) (fun i _ => (e _).isLt)
      exact hne (hev x i j hij (congrArg Subtype.val (e.injective (Fin.ext he))))

/-- `Statement:` an admissible map has no eventually periodic point but its fixed point. -/
theorem eventuallyPeriodic_eq_of_admissible {X : Type} {s : X → X} {p : X} (h : Admissible s p)
    (x : X) (m n : ℕ) (hmn : m < n) (e : s^[m] x = s^[n] x) : x = p := by
  have e2 : s^[m] x = s^[m] (s^[n - m] x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt hmn)]; exact e
  exact h.2.2 x (n - m) (Nat.sub_pos_of_lt hmn) (h.1.iterate m e2).symm

/-- `Statement:` for one admissible map fixing `p`, case 12's conclusion holds iff both hold: equality
with `p` is decided; and either `X` is a subsingleton or weak excluded middle holds. -/
theorem d12At_iff {X : Type} {s : X → X} {p : X} (h : Admissible s p) :
    D12At s ↔ (∀ x, x = p ∨ x ≠ p) ∧ ((∀ x y : X, x = y) ∨ WeakExcludedMiddle) :=
  d12At_iff_of_eventuallyPeriodic h.2.1 (eventuallyPeriodic_eq_of_admissible h)

/-- `Statement:` case 12 at `X`, exactly, over the admissible maps on `X`. -/
theorem d12_iff {X : Type} : D12 X ↔ ∀ (s : X → X) (p : X), Admissible s p →
    (∀ x, x = p ∨ x ≠ p) ∧ ((∀ x y : X, x = y) ∨ WeakExcludedMiddle) :=
  ⟨fun d s p h => (d12At_iff h).1 (d s h.1 p h.2.1 h.2.2),
   fun H s hs p hp hper => (d12At_iff ⟨hs, hp, hper⟩).2 (H s p ⟨hs, hp, hper⟩)⟩

/-- `Statement:` for one admissible map fixing `p`, on a carrier with a point other than `p`, case 12's
conclusion holds iff equality with `p` is decided and weak excluded middle holds. -/
theorem d12At_iff_of_ne {X : Type} {s : X → X} {p x₀ : X} (h : Admissible s p) (hx : x₀ ≠ p) :
    D12At s ↔ (∀ x, x = p ∨ x ≠ p) ∧ WeakExcludedMiddle :=
  (d12At_iff h).trans
    (and_congr_right fun _ => ⟨fun o => o.elim (fun e => (hx (e _ _)).elim) id, Or.inr⟩)

/-- `Statement:` on the quotient of `Option ℕ` by `propQuotSetoid q`, case 12's conclusion for
`propQuotShift q` holds iff both hold: `q ∨ ¬ q`; and `q` or weak excluded middle. -/
theorem d12At_propQuotShift_iff (q : Prop) :
    D12At (propQuotShift q) ↔ (q ∨ ¬ q) ∧ (q ∨ WeakExcludedMiddle) := by
  have a : Admissible (propQuotShift q) (Quotient.mk (propQuotSetoid q) none) :=
    ⟨propQuotShift_injective q, rfl, propQuotShift_per q⟩
  have key : ∀ a b : Option ℕ,
      (Quotient.mk (propQuotSetoid q) a = Quotient.mk (propQuotSetoid q) b) ↔ (a = b ∨ q) :=
    fun a b => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  refine (d12At_iff a).trans ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2.imp_left fun h => ((key none (some 0)).1 (h _ _)).resolve_left nofun⟩
    exact (h1 (Quotient.mk _ (some 0))).imp
      (fun h => ((key (some 0) none).1 h).resolve_left nofun)
      (fun h hq => h ((key (some 0) none).2 (Or.inr hq)))
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, h2.imp_left fun hq x y => ?_⟩
    · induction x using Quotient.inductionOn with | _ b =>
      rcases h1 with hq | hq
      · exact Or.inl ((key _ _).2 (Or.inr hq))
      · cases b with
        | none => exact Or.inl rfl
        | some n => exact Or.inr fun h => ((key _ _).1 h).elim nofun hq
    · induction x using Quotient.inductionOn with | _ b =>
      induction y using Quotient.inductionOn with | _ c =>
      exact (key _ _).2 (Or.inr hq)

-- Statement: on one point the conclusion holds outright.
example : D12At (id : Unit → Unit) := fun _ _ => Or.inl fun _ _ _ _ => rfl

-- Statement: on `Option ℕ`, for the successor map fixing `none`, the conclusion is weak excluded middle.
example : D12At (Option.map Nat.succ) ↔ WeakExcludedMiddle :=
  (d12At_iff_of_ne optionSucc_admissible (x₀ := some 0) nofun).trans
    ⟨And.right, fun w => ⟨fun _ => Decidable.em _, w⟩⟩

-- Statement: a map that is not one-to-one, where the conclusion is weak excluded middle: `none` stays, `0`
-- and `1` both go to `2`, and every other `n` goes to `n + 1`.
example : let s : Option ℕ → Option ℕ := Option.map fun n => n + 1 + (1 - n)
    ¬ Function.Injective s ∧ (D12At s ↔ WeakExcludedMiddle) := by
  intro s
  have grow : ∀ n k : ℕ, ∃ j, k + n ≤ j ∧ s^[n] (some k) = some j := by
    intro n k
    induction n with
    | zero => exact ⟨k, Nat.le_refl k, rfl⟩
    | succ n ih =>
      obtain ⟨j, hj, e⟩ := ih
      exact ⟨j + 1 + (1 - j), by omega, by rw [Function.iterate_succ_apply', e]; rfl⟩
  refine ⟨fun h => absurd (@h (some 0) (some 1) rfl) nofun,
    (d12At_iff_of_eventuallyPeriodic (p := none) rfl fun x m n hmn e => ?_).trans
      ⟨fun h => h.2.resolve_left fun a => absurd (a none (some 0)) nofun,
       fun w => ⟨fun _ => Decidable.em _, Or.inr w⟩⟩⟩
  cases x with
  | none => rfl
  | some k =>
    obtain ⟨j, -, ej⟩ := grow m k
    obtain ⟨i, hi, ei⟩ := grow (n - m) j
    rw [← Nat.sub_add_cancel (Nat.le_of_lt hmn), Function.iterate_add_apply, ej, ei] at e
    have := Option.some.inj e
    omega

-- Statement: `Nat.pred`, which is not one-to-one, fixes `0`, its only periodic point, and the conclusion
-- fails for it.
example : ¬ Function.Injective Nat.pred ∧ Nat.pred 0 = 0 ∧
    (∀ x n : ℕ, 0 < n → Nat.pred^[n] x = x → x = 0) ∧ ¬ D12At Nat.pred := by
  refine ⟨fun h => absurd (@h 0 1 rfl) nofun, rfl, fun x n hn h => ?_, fun h => ?_⟩
  · have it : ∀ n x : ℕ, Nat.pred^[n] x = x - n := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply, ih, Nat.pred_eq_sub_one]; omega
    rw [it] at h; omega
  · rcases h {n | n ≤ 1} (fun x hx => Nat.le_trans (Nat.pred_le x) hx) with h | h
    · exact absurd (h (Nat.zero_le 1 : (0 : ℕ) ∈ {n | n ≤ 1}) (Nat.le_refl 1 : (1 : ℕ) ∈ {n | n ≤ 1}))
        nofun
    · exact h (Finite.intro (α := {n : ℕ | n ≤ 1}) (n := 2)
        ⟨fun x => ⟨x.1, Nat.lt_succ_of_le x.2⟩, fun i => ⟨i.1, Nat.le_of_lt_succ i.2⟩,
          fun _ => rfl, fun _ => rfl⟩)

/-! ## § VI. A stopping step: `descent_lands` -/

section StopStep

variable (α : Type) [PartialOrder α]

/-- `Statement:` `descent_lands`'s conclusion at one carrier, for all its data. -/
def DescentAt : Prop :=
  ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) →
    ∀ a : α, ∃ n, IsGreatest {p | g p = p ∧ p ≤ a} (g^[n] a) ∧ ∀ k, g^[n + k] a = g^[n] a

/-- `Statement:` every orbit of a monotone deflationary map reaches a fixed point. -/
def OrbitStab : Prop :=
  ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) → ∀ a, ∃ n, g (g^[n] a) = g^[n] a

/-- `Statement:` fixedness decided for monotone deflationary maps. -/
def DecFix : Prop := ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) → ∀ x, g x = x ∨ g x ≠ x

/-- `Statement:` fixedness weakly decided for monotone deflationary maps. -/
def WDecFix : Prop := ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) → ∀ x, ¬ g x = x ∨ ¬¬ g x = x

/-- `Statement:` fixedness `¬¬`-stable for monotone deflationary maps. -/
def StabFix : Prop := ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) → ∀ x, ¬¬ g x = x → g x = x

/-- `Statement:` every orbit of a monotone deflationary map reaches a point that is fixed under `¬¬`. -/
def WeakStop : Prop :=
  ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) → ∀ a, ∃ n, ¬¬ g (g^[n] a) = g^[n] a

/-- `Statement:` the stopping step, double-negated. -/
def NNStop : Prop :=
  ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) → ∀ a, ¬¬ ∃ n, g (g^[n] a) = g^[n] a

/-- `Statement:` Markov's principle along orbits. -/
def OrbitMP : Prop :=
  ∀ g : α → α, Monotone g → (∀ x, g x ≤ x) → ∀ a,
    (¬¬ ∃ n, g (g^[n] a) = g^[n] a) → ∃ n, g (g^[n] a) = g^[n] a

/-- `Statement:` `descent_lands`'s conclusion at `α` iff every orbit of a monotone deflationary map
reaches a fixed point. -/
theorem descentAt_iff_orbitStab : DescentAt α ↔ OrbitStab α := by
  constructor
  · intro h g hm hd a
    obtain ⟨n, ⟨⟨hfix, -⟩, -⟩, -⟩ := h g hm hd a
    exact ⟨n, hfix⟩
  · intro h g hm hd a
    obtain ⟨n, hfix⟩ := h g hm hd a
    refine ⟨n, ⟨⟨hfix, Function.iterate_le_id_of_le_id hd n a⟩, fun p ⟨hp, hpa⟩ => ?_⟩,
      fun k => ?_⟩
    · have := hm.iterate n hpa
      rwa [Function.iterate_fixed hp n] at this
    · rw [add_comm, Function.iterate_add_apply]; exact Function.iterate_fixed hfix k

/-- `Statement:` decided equality gives decided fixedness. -/
theorem decFix_of_decEq (h : DecEqP α) : DecFix α :=
  fun g _ _ x => h (g x) x

/-- `Statement:` on a well-founded carrier, decided fixedness gives the stopping step. -/
theorem orbitStab_of_decFix [WellFoundedLT α] (hD : DecFix α) : OrbitStab α := by
  intro g hm hd a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rcases hD g hm hd a with ha | ha
    · exact ⟨0, ha⟩
    · obtain ⟨n, hfix⟩ := ih (g a) (lt_of_le_of_ne (hd a) ha)
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hfix⟩

/-- `Statement:` on a well-founded carrier, decided fixedness gives `descent_lands`'s conclusion. -/
theorem descentAt_of_decFix [WellFoundedLT α] (hD : DecFix α) : DescentAt α :=
  (descentAt_iff_orbitStab α).2 (orbitStab_of_decFix α hD)

/-- `Statement:` decided fixedness iff weak decidedness and `¬¬`-stability of fixedness. -/
theorem decFix_iff : DecFix α ↔ WDecFix α ∧ StabFix α := by
  constructor
  · intro h
    exact ⟨fun g hm hd x => (h g hm hd x).elim (fun e => Or.inr fun n => n e) Or.inl,
      fun g hm hd x hnn => (h g hm hd x).elim id fun n => absurd n hnn⟩
  · rintro ⟨hw, hs⟩ g hm hd x
    exact (hw g hm hd x).elim Or.inr fun hnn => Or.inl (hs g hm hd x hnn)

/-- `Statement:` on a well-founded carrier, the double-negated stopping step. -/
theorem nnStop_of_wf [WellFoundedLT α] : NNStop α := by
  intro g _ hd a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    intro hno
    have ha : g a ≠ a := fun e => hno ⟨0, e⟩
    exact ih (g a) (lt_of_le_of_ne (hd a) ha) fun ⟨n, hn⟩ =>
      hno ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

/-- `Statement:` on a well-founded carrier, the stopping step iff Markov's principle along orbits. -/
theorem orbitStab_iff_orbitMP [WellFoundedLT α] : OrbitStab α ↔ OrbitMP α :=
  ⟨fun h g hm hd a _ => h g hm hd a, fun h g hm hd a => h g hm hd a (nnStop_of_wf α g hm hd a)⟩

/-- `Statement:` on a well-founded carrier, weak decidedness gives a step fixed under `¬¬`. -/
theorem weakStop_of_wdecFix [WellFoundedLT α] (hW : WDecFix α) : WeakStop α := by
  intro g hm hd a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rcases hW g hm hd a with ha | ha
    · obtain ⟨n, hn⟩ := ih (g a) (lt_of_le_of_ne (hd a) ha)
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
    · exact ⟨0, ha⟩

/-- `Statement:` a step fixed under `¬¬` and `¬¬`-stability give the stopping step. -/
theorem orbitStab_of_weakStop_stabFix (hW : WeakStop α) (hS : StabFix α) : OrbitStab α := fun g hm hd a =>
  let ⟨n, hn⟩ := hW g hm hd a
  ⟨n, hS g hm hd _ hn⟩

/-- `Statement:` the stopping step gives a step fixed under `¬¬`. -/
theorem weakStop_of_orbitStab (h : OrbitStab α) : WeakStop α :=
  fun g hm hd a => let ⟨n, hn⟩ := h g hm hd a; ⟨n, fun k => k hn⟩

/-- `Statement:` a step fixed under `¬¬` gives the double-negated stopping step. -/
theorem nnStop_of_weakStop (h : WeakStop α) : NNStop α :=
  fun g hm hd a hno => let ⟨n, hn⟩ := h g hm hd a; hn fun e => hno ⟨n, e⟩

end StopStep

/-- `Statement:` `Prop`, wrapped, to be ordered by implication. -/
def PImp : Type := Prop

/-- `Statement:` a `PImp` read as a proposition. -/
def PImp.T (p : PImp) : Prop := p

/-- `Statement:` `PImp` ordered by implication. -/
instance pimpPartialOrder : PartialOrder PImp where
  le p r := p.T → r.T
  lt p r := (p.T → r.T) ∧ ¬ (r.T → p.T)
  le_refl _ x := x
  le_trans _ _ _ h1 h2 x := h2 (h1 x)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := propext ⟨h1, h2⟩

/-- `Statement:` `True` in `PImp`. -/
def PImp.top : PImp := True

/-- `Statement:` `False` in `PImp`. -/
def PImp.bot : PImp := False

/-- `Statement:` a point strictly below another in `PImp` is false. -/
theorem pimp_lt_not {b a : PImp} (h : b < a) : ¬ b.T := fun hb => h.2 (fun _ => hb)

/-- `Statement:` `PImp` is well-founded. -/
theorem pimp_wf : WellFoundedLT PImp :=
  ⟨fun a => Acc.intro a fun (b : PImp) (hb : b < a) => by
    have e : b = PImp.bot := propext ⟨pimp_lt_not hb, False.elim⟩
    subst e
    exact Acc.intro _ fun (c : PImp) (hc : c < PImp.bot) => (hc.2 fun h => False.elim h).elim⟩

/-- `Statement:` on `PImp` every orbit of a monotone deflationary map reaches a fixed point. -/
theorem pimp_orbitStab : OrbitStab PImp := by
  intro g _ hd a
  refine ⟨1, ?_⟩
  show g (g a) = g a
  apply le_antisymm (hd (g a))
  show (g a).T → (g (g a)).T
  intro h
  have ha : a = PImp.top := propext ⟨fun _ => trivial, fun _ => hd a h⟩
  have hga : g a = PImp.top := propext ⟨fun _ => trivial, fun _ => h⟩
  rw [hga]
  rw [ha] at h
  exact h

/-- `Statement:` meet with `r` on `PImp`. -/
def andR (r : Prop) (p : PImp) : PImp := (p.T ∧ r : Prop)

/-- `Statement:` `andR r` is monotone. -/
theorem andR_mono (r : Prop) : Monotone (andR r) :=
  fun _ _ hps hp => ⟨hps (And.left hp), And.right hp⟩

/-- `Statement:` `andR r` is deflationary. -/
theorem andR_defl (r : Prop) : ∀ x, andR r x ≤ x := fun _ hp => And.left hp

/-- `Statement:` `andR r` fixes `PImp.top` iff `r`. -/
theorem andR_fix_iff (r : Prop) : andR r PImp.top = PImp.top ↔ r :=
  ⟨fun e => by
    have : (andR r PImp.top).T := by rw [e]; exact trivial
    exact And.right this,
   fun hr => propext ⟨fun _ => trivial, fun _ => ⟨trivial, hr⟩⟩⟩

/-- `Statement:` decided fixedness on `PImp` gives excluded middle. -/
theorem em_of_decFix_pimp (h : DecFix PImp) : ExcludedMiddle := by
  intro r
  rcases h (andR r) (andR_mono r) (andR_defl r) PImp.top with e | e
  · left
    have : (andR r PImp.top).T := by rw [e]; exact trivial
    exact And.right this
  · right
    intro hr
    exact e (propext ⟨fun _ => trivial, fun _ => ⟨trivial, hr⟩⟩)

/-- `Statement:` `descent_lands`'s conclusion holds at `PImp`. -/
theorem pimp_descentAt : DescentAt PImp := (descentAt_iff_orbitStab PImp).2 pimp_orbitStab

/-- `Statement:` `∀ q, ¬¬ q → q` gives excluded middle. -/
theorem em_of_dne (h : ∀ q : Prop, ¬¬ q → q) : ExcludedMiddle :=
  fun _ => h _ fun hn => hn (Or.inr fun hr => hn (Or.inl hr))

/-- `Statement:` "`descent_lands`'s conclusion gives decided fixedness", on every well-founded carrier,
gives excluded middle. -/
theorem em_of_descent_imp_decFix
    (H : ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], DescentAt α → DecFix α) :
    ExcludedMiddle :=
  em_of_decFix_pimp (@H PImp _ pimp_wf pimp_descentAt)

/-- `Statement:` weak decidedness of fixedness on `PImp` gives weak excluded middle. -/
theorem wem_of_wdecFix_pimp (h : WDecFix PImp) : WeakExcludedMiddle := fun r =>
  (h (andR r) (andR_mono r) (andR_defl r) PImp.top).elim
    (fun n => Or.inl fun hr => n ((andR_fix_iff r).2 hr))
    (fun nn => Or.inr fun hn => nn fun e => hn ((andR_fix_iff r).1 e))

/-- `Statement:` `¬¬`-stability of fixedness on `PImp` gives `∀ q, ¬¬ q → q`. -/
theorem dne_of_stabFix_pimp (h : StabFix PImp) : ∀ q : Prop, ¬¬ q → q := fun r hnn =>
  (andR_fix_iff r).1 (h (andR r) (andR_mono r) (andR_defl r) PImp.top
    fun n => hnn fun hr => n ((andR_fix_iff r).2 hr))

/-- `Statement:` "the stopping step gives weak decidedness", on every well-founded carrier, gives weak
excluded middle. -/
theorem wem_of_orbitStab_imp_wdecFix
    (H : ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], OrbitStab α → WDecFix α) :
    WeakExcludedMiddle :=
  wem_of_wdecFix_pimp (@H PImp _ pimp_wf pimp_orbitStab)

/-- `Statement:` "the stopping step gives `¬¬`-stability", on every well-founded carrier, gives
excluded middle. -/
theorem em_of_orbitStab_imp_stabFix
    (H : ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], OrbitStab α → StabFix α) :
    ExcludedMiddle :=
  em_of_dne (dne_of_stabFix_pimp (@H PImp _ pimp_wf pimp_orbitStab))

/-- `Statement:` `Prop`, wrapped, ordered by equality. -/
def PDisc : Type := Prop

/-- `Statement:` `PDisc` ordered by equality. -/
instance pdiscPartialOrder : PartialOrder PDisc where
  le p r := p = r
  lt p r := p = r ∧ ¬ r = p
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 _ := h1

/-- `Statement:` `PDisc` is well-founded. -/
theorem pdisc_wf : WellFoundedLT PDisc :=
  ⟨fun a => Acc.intro a fun (_ : PDisc) (hb : _ < a) => (hb.2 hb.1.symm).elim⟩

/-- `Statement:` on `PDisc` fixedness is decided. -/
theorem pdisc_decFix : DecFix PDisc := fun _ _ hd x => Or.inl (hd x)

/-- `Statement:` decided equality on `PDisc` gives excluded middle. -/
theorem em_of_decEq_pdisc (h : DecEqP PDisc) : ExcludedMiddle := by
  intro r
  rcases h (r : PDisc) (True : PDisc) with e | e
  · have e' : (r : Prop) = True := e
    exact Or.inl (of_eq_true e')
  · exact Or.inr fun hr => e (propext ⟨fun _ => trivial, fun _ => hr⟩)

section QCarrier

variable (q : Prop)

/-- `Statement:` upward-closed `ℕ`-indexed propositions, all true when `q`. -/
def QCar : Type := {f : ℕ → Prop // (∀ j, f j → f (j + 1)) ∧ (q → ∀ j, f j)}

/-- `Statement:` `QCar q` ordered pointwise by implication. -/
instance qcarPartialOrder : PartialOrder (QCar q) where
  le f h := ∀ j, f.1 j → h.1 j
  lt f h := (∀ j, f.1 j → h.1 j) ∧ ¬ (∀ j, h.1 j → f.1 j)
  le_refl _ _ x := x
  le_trans _ _ _ h1 h2 j x := h2 j (h1 j x)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := Subtype.ext (funext fun j => propext ⟨h1 j, h2 j⟩)

/-- `Statement:` under `q`, any two points of `QCar q` are ordered. -/
theorem qcar_le_of_q (hq : q) (f h : QCar q) : f ≤ h := fun j _ => h.2.2 hq j

/-- `Statement:` under `q`, any two points of `QCar q` are equal. -/
theorem qcar_eq_of_q (hq : q) (f h : QCar q) : f = h :=
  le_antisymm (qcar_le_of_q q hq f h) (qcar_le_of_q q hq h f)

/-- `Statement:` under `¬¬ q`, `QCar q` is well-founded. -/
theorem qcar_wf (hnn : ¬¬q) : WellFoundedLT (QCar q) :=
  ⟨fun a => Acc.intro a fun (b : QCar q) (hb : b < a) =>
    absurd (fun hq => hb.2 (qcar_le_of_q q hq a b)) hnn⟩

/-- `Statement:` shift by one, with `q` at index 0. -/
def qsh (f : ℕ → Prop) : ℕ → Prop
  | 0 => q
  | i + 1 => f i

/-- `Statement:` the shift on `QCar q`. -/
def qShift (f : QCar q) : QCar q :=
  ⟨qsh q f.1,
   ⟨fun j hj => by
      cases j with
      | zero => exact f.2.2 hj 0
      | succ i => exact f.2.1 i hj,
    fun hq j => by
      cases j with
      | zero => exact hq
      | succ i => exact f.2.2 hq i⟩⟩

/-- `Statement:` `qShift q` is monotone. -/
theorem qShift_mono : Monotone (qShift q) := fun f h hfh j hj => by
  cases j with
  | zero => exact hj
  | succ i => exact hfh i hj

/-- `Statement:` `qShift q` is deflationary. -/
theorem qShift_defl (f : QCar q) : qShift q f ≤ f := fun j hj => by
  cases j with
  | zero => exact f.2.2 hj 0
  | succ i => exact f.2.1 i hj

/-- `Statement:` the all-true point of `QCar q`. -/
def qTop : QCar q := ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial⟩

/-- `Statement:` the `n`-th shift of `qTop q` holds at `j` iff `j < n → q`. -/
theorem qShift_iter (n j : ℕ) : ((qShift q)^[n] (qTop q)).1 j ↔ (j < n → q) := by
  induction n generalizing j with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases j with
    | zero => exact ⟨fun h _ => h, fun h => h (Nat.succ_pos n)⟩
    | succ i =>
      show ((qShift q)^[n] (qTop q)).1 i ↔ _
      rw [ih i]
      exact ⟨fun h hi => h (Nat.lt_of_succ_lt_succ hi), fun h hi => h (Nat.succ_lt_succ hi)⟩

/-- `Statement:` the stopping step on `QCar q` gives `q`. -/
theorem q_of_orbitStab_qcar (h : OrbitStab (QCar q)) : q := by
  obtain ⟨n, hfix⟩ := h (qShift q) (qShift_mono q) (qShift_defl q) (qTop q)
  have h1 : ((qShift q)^[n + 1] (qTop q)).1 n ↔ (n < n + 1 → q) := qShift_iter q (n + 1) n
  have h0 : ((qShift q)^[n] (qTop q)).1 n := (qShift_iter q n n).2 fun h => absurd h (Nat.lt_irrefl n)
  have e : (qShift q)^[n + 1] (qTop q) = (qShift q)^[n] (qTop q) := by
    rw [Function.iterate_succ_apply']; exact hfix
  rw [e] at h1
  exact (h1.1 h0) (Nat.lt_succ_self n)

/-- `Statement:` under `q`, equality on `QCar q` is decided. -/
theorem decEq_qcar_of_q (hq : q) : DecEqP (QCar q) :=
  fun x y => Or.inl (le_antisymm (qcar_le_of_q q hq x y) (qcar_le_of_q q hq y x))

/-- `Statement:` decided fixedness on `QCar q` gives `q ∨ ¬ q`. -/
theorem em_of_decFix_qcar (h : DecFix (QCar q)) : q ∨ ¬ q := by
  rcases h (qShift q) (qShift_mono q) (qShift_defl q) (qTop q) with e | e
  · left
    have : (qShift q (qTop q)).1 0 := by rw [e]; exact trivial
    exact this
  · right
    intro hq
    exact e (le_antisymm (qcar_le_of_q q hq _ _) (qcar_le_of_q q hq _ _))

/-- `Statement:` the stopping step on `QCar q` is `q`. -/
theorem orbitStab_qcar_iff : OrbitStab (QCar q) ↔ q :=
  ⟨q_of_orbitStab_qcar q, fun hq =>
    @orbitStab_of_decFix (QCar q) _ (qcar_wf q fun h => h hq)
      (decFix_of_decEq _ (decEq_qcar_of_q q hq))⟩

/-- `Statement:` under `¬¬ q`, every equation in `QCar q` holds under `¬¬`. -/
theorem qcar_nn_eq (hnn : ¬¬q) (f h : QCar q) : ¬¬ f = h := fun n => hnn fun hq => n (qcar_eq_of_q q hq f h)

/-- `Statement:` under `¬¬ q`, fixedness on `QCar q` is weakly decided. -/
theorem wdecFix_qcar (hnn : ¬¬q) : WDecFix (QCar q) :=
  fun g _ _ x => Or.inr (qcar_nn_eq q hnn (g x) x)

/-- `Statement:` under `¬¬ q`, every orbit of a monotone deflationary map on `QCar q` has a step
fixed under `¬¬`. -/
theorem weakStop_qcar (hnn : ¬¬q) : WeakStop (QCar q) :=
  fun _ _ _ _ => ⟨0, qcar_nn_eq q hnn _ _⟩

/-- `Statement:` under `¬¬ q`, `¬¬`-stability of fixedness on `QCar q` is `q`. -/
theorem stabFix_qcar_iff (hnn : ¬¬q) : StabFix (QCar q) ↔ q := by
  constructor
  · intro h
    have e := h (qShift q) (qShift_mono q) (qShift_defl q) (qTop q) (qcar_nn_eq q hnn _ _)
    have : (qShift q (qTop q)).1 0 := by rw [e]; exact trivial
    exact this
  · intro hq g _ _ x _
    exact qcar_eq_of_q q hq _ _

end QCarrier

/-- `Statement:` "weak decidedness gives the stopping step", on every well-founded carrier, gives
`∀ q, ¬¬ q → q`. -/
theorem dne_of_wdecFix_wf_imp_orbitStab
    (H : ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], WDecFix α → OrbitStab α) :
    ∀ q : Prop, ¬¬ q → q :=
  fun q hnn => q_of_orbitStab_qcar q (@H (QCar q) _ (qcar_wf q hnn) (wdecFix_qcar q hnn))

/-- `Statement:` the stopping step on every well-founded carrier gives `∀ q, ¬¬ q → q`. -/
theorem dne_of_wf_imp_orbitStab
    (H : ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], OrbitStab α) :
    ∀ q : Prop, ¬¬ q → q :=
  fun q hnn => q_of_orbitStab_qcar q (@H (QCar q) _ (qcar_wf q hnn))

/-- `Statement:` the stopping step on every well-founded partial order on a `Type` is excluded middle. -/
theorem orbitStab_all_iff_em :
    (∀ (α : Type) [PartialOrder α] [WellFoundedLT α], OrbitStab α) ↔ ExcludedMiddle :=
  ⟨fun h => em_of_dne (dne_of_wf_imp_orbitStab h),
    fun em α _ _ => orbitStab_of_decFix α fun _ _ _ _ => em _⟩

/-- `Statement:` `descent_lands`'s conclusion on every well-founded partial order on a `Type` gives
excluded middle. -/
theorem em_of_descentAt_all
    (h : ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], DescentAt α) : ExcludedMiddle :=
  orbitStab_all_iff_em.1 fun α _ _ => (descentAt_iff_orbitStab α).1 (h α)

/-- `Statement:` `descent_lands`'s conclusion on every well-founded partial order on a `Type` is
excluded middle. -/
theorem descentAt_all_iff_em :
    (∀ (α : Type) [PartialOrder α] [WellFoundedLT α], DescentAt α) ↔ ExcludedMiddle :=
  ⟨em_of_descentAt_all, fun em α _ _ => (descentAt_iff_orbitStab α).2 (orbitStab_all_iff_em.2 em α)⟩

-- Reading (cited, not claimed): `DescendingHalts` is the Richman-Seidenberg chain condition, in the descending
-- form of Perdry and Schuster 2014, § 1.1; citations in `ZeroParadox/Category/ChoiceCannotBe.md`
-- § "Per-carrier calibrations".
/-- `Statement:` every descending sequence halts: some term equals its successor. -/
def DescendingHalts (α : Type) [PartialOrder α] : Prop :=
  ∀ s : ℕ → α, (∀ n, s (n + 1) ≤ s n) → ∃ n, s n = s (n + 1)

/-- `Statement:` equality of comparable elements is decided. -/
def DecEqComparable (α : Type) [PartialOrder α] : Prop := ∀ x y : α, x ≤ y → x = y ∨ x < y

/-- `Statement:` decided equality decides equality of comparable elements. -/
theorem decEqComparable_of_decEq (α : Type) [PartialOrder α] (h : DecEqP α) : DecEqComparable α :=
  fun x y hxy => (h x y).imp id (lt_of_le_of_ne hxy)

/-- `Statement:` decided equality of comparable elements gives decided fixedness. -/
theorem decFix_of_decEqComparable (α : Type) [PartialOrder α] (h : DecEqComparable α) : DecFix α :=
  fun _ _ hd x => (h _ _ (hd x)).imp id fun hlt => hlt.ne

/-- `Statement:` if every descending sequence halts, every orbit of a monotone deflationary map reaches a
fixed point. -/
theorem orbitStab_of_descendingHalts (α : Type) [PartialOrder α] (h : DescendingHalts α) :
    OrbitStab α := by
  intro g _ hd a
  obtain ⟨n, hn⟩ := h (fun n => g^[n] a) (fun n => by
    show g^[n + 1] a ≤ g^[n] a
    rw [Function.iterate_succ_apply']; exact hd _)
  refine ⟨n, ?_⟩
  have hn' : g^[n] a = g^[n + 1] a := hn
  rw [Function.iterate_succ_apply'] at hn'
  exact hn'.symm

/-- `Statement:` on a well-founded carrier where equality of comparable elements is decided, every
descending sequence halts. -/
theorem descendingHalts_of_decEqComparable (α : Type) [PartialOrder α] [WellFoundedLT α]
    (hD : DecEqComparable α) : DescendingHalts α := by
  have key : ∀ a : α, ∀ s : ℕ → α, (∀ n, s (n + 1) ≤ s n) → s 0 = a → ∃ n, s n = s (n + 1) := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      intro s hs h0
      rcases hD _ _ (hs 0) with e | hlt
      · exact ⟨0, e.symm⟩
      · obtain ⟨n, hn⟩ := ih (s 1) (h0 ▸ hlt) (fun n => s (n + 1)) (fun n => hs (n + 1)) rfl
        exact ⟨n + 1, hn⟩
  exact fun s hs => key (s 0) s hs rfl

/-- `Statement:` "every descending sequence halts", on every well-founded partial order on a `Type`, is
excluded middle. -/
theorem descendingHalts_all_iff_em :
    (∀ (α : Type) [PartialOrder α] [WellFoundedLT α], DescendingHalts α) ↔ ExcludedMiddle :=
  ⟨fun h => orbitStab_all_iff_em.1 fun α _ _ => orbitStab_of_descendingHalts α (h α),
    fun em α _ _ => descendingHalts_of_decEqComparable α (decEqComparable_of_decEq α fun _ _ => em _)⟩

-- Statement: CONTROL for well-foundedness: on `ℤ` equality of comparable
-- elements is decided and a descending sequence does not halt.
example : DecEqComparable ℤ ∧ ¬ DescendingHalts ℤ :=
  ⟨decEqComparable_of_decEq ℤ fun _ _ => Decidable.em _, fun h => by
    obtain ⟨n, hn⟩ := h (fun n => -(n : ℤ)) (fun n => by push_cast; omega)
    push_cast at hn; omega⟩

/-- `Statement:` `climb_lands_of_wfGT`'s conclusion at one carrier, for all its data. -/
def ClimbAt (α : Type) [PartialOrder α] : Prop :=
  ∀ f : α → α, Monotone f → (∀ x, x ≤ f x) →
    ∀ a : α, ∃ n, IsLeast {p | f p = p ∧ a ≤ p} (f^[n] a) ∧ ∀ k, f^[n + k] a = f^[n] a

/-- `Statement:` `ClimbAt` at `α` is `DescentAt` at the order dual of `α`. -/
theorem climbAt_iff_descentAt_dual (α : Type) [PartialOrder α] : ClimbAt α ↔ DescentAt αᵒᵈ :=
  ⟨fun h g hm hd a => h (fun x => OrderDual.ofDual (g (OrderDual.toDual x))) (fun _ _ hxy => hm hxy)
      (fun x => hd (OrderDual.toDual x)) (OrderDual.ofDual a),
    fun h f hm hi a => h (fun x => OrderDual.toDual (f (OrderDual.ofDual x))) (fun _ _ hxy => hm hxy)
      (fun x => hi (OrderDual.ofDual x)) (OrderDual.toDual a)⟩

/-- `Statement:` `climb_lands_of_wfGT`'s conclusion, on every partial order on a `Type` whose `>` is
well-founded, is excluded middle. -/
theorem climbAt_all_iff_em :
    (∀ (α : Type) [PartialOrder α] [WellFoundedGT α], ClimbAt α) ↔ ExcludedMiddle :=
  ⟨fun h => descentAt_all_iff_em.1 fun α _ _ => (climbAt_iff_descentAt_dual αᵒᵈ).1 (h αᵒᵈ),
    fun em α _ _ => (climbAt_iff_descentAt_dual α).2 (descentAt_all_iff_em.2 em αᵒᵈ)⟩

/-- `Statement:` "`¬¬`-stability of fixedness gives the stopping step", on every well-founded carrier. -/
def Q2Principle : Prop :=
  ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], StabFix α → OrbitStab α

/-- `Statement:` excluded middle gives `Q2Principle`. -/
theorem q2_of_em (hem : ExcludedMiddle) : Q2Principle := fun α _ _ _ =>
  orbitStab_of_decFix α fun g _ _ x => (hem (g x = x)).elim Or.inl Or.inr

/-- `Statement:` `Q2Principle` iff `¬¬`-stability and well-foundedness give a step fixed under `¬¬`. -/
theorem q2Principle_iff : Q2Principle ↔
    ∀ (α : Type) [PartialOrder α] [WellFoundedLT α], StabFix α → WeakStop α :=
  ⟨fun H α _ _ hS => weakStop_of_orbitStab α (H α hS),
   fun H α _ _ hS => orbitStab_of_weakStop_stabFix α (H α hS) hS⟩

/-- `Statement:` independence of premise over `ℕ` for a negated premise `¬ p`, restricted to a matrix `A`
that is `¬¬`-stable and passes from `n` to `n + 1`.
`Reading:` (cited, not claimed) without the two restrictions on `A` this is independence of premise for a
negated premise; sources in `ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations". -/
def IPNegStable : Prop :=
  ∀ (p : Prop) (A : ℕ → Prop), (∀ n, ¬¬ A n → A n) → (∀ n, A n → A (n + 1)) →
    (¬ p → ∃ n, A n) → ∃ n, (¬ p → A n)

-- Statement: independence of premise over `ℕ` for a negated premise gives `IPNegStable`.
example (h : ∀ (p : Prop) (A : ℕ → Prop), (¬ p → ∃ n, A n) → ∃ n, (¬ p → A n)) : IPNegStable :=
  fun p A _ _ => h p A

/-- `Statement:` `IPNegStable` gives `Q2Principle`. -/
theorem q2_of_ipNegStable (H : IPNegStable) : Q2Principle := by
  intro α _ _ hS g hm hd a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    obtain ⟨n, hn⟩ := H (g a = a) (fun n => g (g^[n] (g a)) = g^[n] (g a))
      (fun n h => hS g hm hd _ h)
      (fun n h => by
        show g (g^[n + 1] (g a)) = g^[n + 1] (g a)
        rw [Function.iterate_succ_apply']; exact congrArg g h)
      (fun hne => ih (g a) (lt_of_le_of_ne (hd a) hne))
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    refine hS g hm hd _ fun hA => hA (hn fun hp => hA ?_)
    rw [hp, Function.iterate_fixed hp n]; exact hp

section IPCarrier

variable (F : ℕ → Prop)

/-- `Statement:` the predicate `j < n → F j` on `ℕ`. -/
def ipPred (n : ℕ) : ℕ → Prop := fun j => j < n → F j

/-- `Statement:` the predicates `ipPred F n`, for `n : ℕ`. -/
def IPCar : Type := {f : ℕ → Prop // ∃ n, f = ipPred F n}

/-- `Statement:` `IPCar F` ordered pointwise by implication. -/
instance ipCarPartialOrder : PartialOrder (IPCar F) where
  le f h := ∀ j, f.1 j → h.1 j
  lt f h := (∀ j, f.1 j → h.1 j) ∧ ¬ (∀ j, h.1 j → f.1 j)
  le_refl _ _ x := x
  le_trans _ _ _ h1 h2 j x := h2 j (h1 j x)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := Subtype.ext (funext fun j => propext ⟨h1 j, h2 j⟩)

/-- `Statement:` the point `ipPred F n` of `IPCar F`. -/
def ipPoint (n : ℕ) : IPCar F := ⟨ipPred F n, n, rfl⟩

/-- `Statement:` a step on predicates: `F 0` at index 0, and `f j ∨ F (j + 1)` at `j + 1`. -/
def ipStep (f : ℕ → Prop) : ℕ → Prop
  | 0 => F 0
  | j + 1 => f j ∨ F (j + 1)

/-- `Statement:` if `F` passes from `n` to `n + 1`, the step sends `ipPred F n` to `ipPred F (n + 1)`. -/
theorem ipStep_ipPred (hF : ∀ n, F n → F (n + 1)) (n : ℕ) :
    ipStep F (ipPred F n) = ipPred F (n + 1) := by
  funext j; apply propext
  cases j with
  | zero => exact ⟨fun h _ => h, fun h => h (Nat.succ_pos n)⟩
  | succ j =>
    constructor
    · rintro (h | h) hj
      · exact hF j (h (Nat.lt_of_succ_lt_succ hj))
      · exact h
    · intro h
      rcases Nat.lt_or_ge j n with hj | hj
      · exact Or.inr (h (Nat.succ_lt_succ hj))
      · exact Or.inl fun h' => absurd h' (Nat.not_lt.2 hj)

/-- `Statement:` the step as a self-map of `IPCar F`. -/
def ipShift (hF : ∀ n, F n → F (n + 1)) (f : IPCar F) : IPCar F :=
  ⟨ipStep F f.1, f.2.elim fun n e => ⟨n + 1, by rw [e, ipStep_ipPred F hF]⟩⟩

/-- `Statement:` the shift sends `ipPoint F n` to `ipPoint F (n + 1)`. -/
theorem ipShift_ipPoint (hF : ∀ n, F n → F (n + 1)) (n : ℕ) :
    ipShift F hF (ipPoint F n) = ipPoint F (n + 1) :=
  Subtype.ext (ipStep_ipPred F hF n)

end IPCarrier

/-- `Statement:` `Q2Principle` gives `IPNegStable`. -/
theorem ipNegStable_of_q2 (H : Q2Principle) : IPNegStable := by
  intro p A hst hmo hex
  let F : ℕ → Prop := fun n => ¬ p → A n
  have hF : ∀ n, F n → F (n + 1) := fun n h hp => hmo n (h hp)
  have hFs : ∀ n, ¬¬ F n → F n := fun n h hp => hst n fun hn => h fun hf => hn (hf hp)
  have hFle : ∀ k j, k ≤ j → F k → F j := fun k j hkj hk => by
    induction hkj with
    | refl => exact hk
    | step _ ih => exact hF _ ih
  have hle : ∀ m n, m ≤ n → ipPoint F n ≤ ipPoint F m :=
    fun m n h j hj hjm => hj (Nat.lt_of_lt_of_le hjm h)
  have accAll : ∀ k, F k → ∀ d n, k ≤ n + d → Acc (· < ·) (ipPoint F n) := by
    intro k hk d
    induction d with
    | zero =>
      intro n hn
      refine Acc.intro _ fun b hb => ?_
      obtain ⟨f, m, rfl⟩ := b
      refine absurd (fun j hj hjm => ?_) hb.2
      rcases Nat.lt_or_ge j k with h | h
      · exact hj (Nat.lt_of_lt_of_le h hn)
      · exact hFle k j h hk
    | succ d ih =>
      intro n hn
      refine Acc.intro _ fun b hb => ?_
      obtain ⟨f, m, rfl⟩ := b
      have hnm : n < m := Nat.lt_of_not_le fun hmn => hb.2 (hle m n hmn)
      exact ih m (by omega)
  have wf : WellFoundedLT (IPCar F) := ⟨fun a => Acc.intro a fun b hb => by
    have hp : ¬ p := fun hp => hb.2 fun j _ => by
      obtain ⟨f, m, rfl⟩ := b
      exact fun _ hnp => absurd hp hnp
    obtain ⟨k, hk⟩ := hex hp
    obtain ⟨f, m, rfl⟩ := b
    exact accAll k (fun _ => hk) k m (Nat.le_add_left _ _)⟩
  have stEq : ∀ x y : IPCar F, ¬¬ x = y → x = y := by
    rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ h
    refine Subtype.ext (funext fun j => propext ⟨fun hx hj => ?_, fun hx hj => ?_⟩)
    · exact hFs j fun hn => h fun e => hn ((congrFun (congrArg Subtype.val e) j).mp hx hj)
    · exact hFs j fun hn => h fun e => hn ((congrFun (congrArg Subtype.val e) j).mpr hx hj)
  have mono : Monotone (ipShift F hF) := fun f h hfh j hj => by
    cases j with
    | zero => exact hj
    | succ j => exact hj.imp (hfh j) id
  have defl : ∀ x, ipShift F hF x ≤ x := by
    rintro ⟨_, n, rfl⟩
    have := hle n (n + 1) (Nat.le_succ n)
    rw [← ipShift_ipPoint F hF n] at this; exact this
  obtain ⟨n, hn⟩ := @H (IPCar F) _ wf (fun g _ _ x h => stEq _ _ h) (ipShift F hF) mono defl
    (ipPoint F 0)
  have it : ∀ n, (ipShift F hF)^[n] (ipPoint F 0) = ipPoint F n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, ipShift_ipPoint]
  rw [it, ipShift_ipPoint] at hn
  exact ⟨n, (congrFun (congrArg Subtype.val hn) n).mpr (fun h => absurd h (Nat.lt_irrefl n))
    (Nat.lt_succ_self n)⟩

/-- `Statement:` `Q2Principle` is `IPNegStable`, a restricted independence of premise. -/
theorem q2Principle_iff_ipNegStable : Q2Principle ↔ IPNegStable :=
  ⟨ipNegStable_of_q2, q2_of_ipNegStable⟩

/-! ## § VII. Carrier-indexed choice and unique choice into `Bool`: cases 4 and 5 -/

/-- `Statement:` the partial identity defined exactly on `P`, with no OVER. -/
def predMotion {α : Type} (P : α → Prop) : Motion α :=
  ⟨fun a => ⟨P a, fun _ => a⟩, fun _ _ hy => by obtain ⟨h, rfl⟩ := hy; exact ⟨h, rfl⟩,
    fun _ _ => False⟩

/-- `Statement:` case 4 at `α` iff every predicate on `α` has a truncated decision. -/
theorem registeredDecidable_carrier_iff (α : Type) :
    (∀ M : Motion α, M.RegisteredDecidable) ↔ ∀ P : α → Prop, Nonempty (DecidablePred P) :=
  ⟨fun h P => h (predMotion P), fun h M => h fun a => (M.up a).Dom⟩

/-- `Statement:` every pointwise-decided predicate on `α` has a truncated decision. -/
def DecidedChoice (α : Type) : Prop :=
  ∀ P : α → Prop, (∀ a, P a ∨ ¬ P a) → Nonempty (DecidablePred P)

/-- `Statement:` case 4 at `α` iff (a point of `α` gives excluded middle) and `DecidedChoice α`. -/
theorem registeredDecidable_carrier_iff_em_and (α : Type) :
    (∀ M : Motion α, M.RegisteredDecidable) ↔ ((Nonempty α → ExcludedMiddle) ∧ DecidedChoice α) := by
  rw [registeredDecidable_carrier_iff]
  constructor
  · intro h
    refine ⟨fun ⟨a⟩ p => ?_, fun P _ => h P⟩
    obtain ⟨d⟩ := h fun _ => p
    exact @Decidable.em p (d a)
  · rintro ⟨hem, hdc⟩ P
    exact hdc P fun a => hem ⟨a⟩ (P a)

-- Statement: CONTROL for the guard `Nonempty α →`: case 4 holds at `Empty` outright, and dropping the
-- guard from the iff there gives excluded middle.
example : (∀ M : Motion Empty, M.RegisteredDecidable) ∧
    (((∀ M : Motion Empty, M.RegisteredDecidable) ↔ (ExcludedMiddle ∧ DecidedChoice Empty)) →
      ExcludedMiddle) :=
  ⟨fun _ => ⟨fun a => a.elim⟩, fun h => (h.1 fun _ => ⟨fun a => a.elim⟩).1⟩

/-- `Statement:` `DecidedChoice Bool`. -/
theorem decidedChoice_bool : DecidedChoice Bool := fun P h => by
  rcases h false with h0 | h0 <;> rcases h true with h1 | h1 <;>
    exact ⟨fun b => by cases b <;> first | exact isTrue ‹_› | exact isFalse ‹_›⟩

/-- `Statement:` case 4 at `Bool` is excluded middle. -/
theorem registeredDecidable_bool_iff_em :
    (∀ M : Motion Bool, M.RegisteredDecidable) ↔ ExcludedMiddle :=
  (registeredDecidable_carrier_iff_em_and Bool).trans
    ⟨fun h => h.1 ⟨true⟩, fun h => ⟨fun _ => h, decidedChoice_bool⟩⟩

/-- `Statement:` every `α`-indexed family of predicates on `α` has a truncated selector. -/
def SelectorAt (α : Type) : Prop :=
  ∀ R : α → α → Prop, Nonempty (∀ a, (∃ b, R a b) → {b // R a b})

/-- `Statement:` a truncated Zermelo choice function on `α`. -/
def ZermeloAt (α : Type) : Prop := Nonempty (∀ S : α → Prop, (∃ b, S b) → {b // S b})

-- Statement: `ZermeloAC` is `ZermeloAt` at every `Type`.
example : ZermeloAC ↔ ∀ α, ZermeloAt α := Iff.rfl

/-- `Statement:` case 5 at `α` is `SelectorAt α`. -/
theorem selectedData_carrier_iff (α : Type) :
    (∀ M : Motion α, M.SelectedData) ↔ SelectorAt α :=
  ⟨fun h R => h (Motion.ofTotal id (fun _ => rfl) R), fun h M => h M.step⟩

/-- `Statement:` `ZermeloAt α` gives `SelectorAt α`. -/
theorem selectorAt_of_zermeloAt {α : Type} (h : ZermeloAt α) : SelectorAt α :=
  fun R => h.elim fun c => ⟨fun a ha => c (R a) ha⟩

/-- `Statement:` case 5 at `(α → Prop) × Option α` gives `ZermeloAt α`. -/
theorem zermeloAt_of_selectedData_shift (α : Type)
    (h : ∀ M : Motion ((α → Prop) × Option α), M.SelectedData) : ZermeloAt α := by
  obtain ⟨g⟩ := h (Motion.ofTotal id (fun _ => rfl)
    (fun x y => y.1 = x.1 ∧ ∃ b, y.2 = some b ∧ x.1 b))
  refine ⟨fun S hS => ?_⟩
  have hex : ∃ y : (α → Prop) × Option α, y.1 = S ∧ ∃ b, y.2 = some b ∧ S b :=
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

/-- `Statement:` unique choice on `α`, as data. -/
abbrev UCData (α : Type) : Type := ∀ P : α → Prop, (∃! x, P x) → {x // P x}

/-- `Statement:` unique choice on `α`, truncated. -/
def UCAt (α : Type) : Prop := Nonempty (UCData α)

-- Statement: `UCData Bool` is the hypothesis of `fixedPointFree_all_iff_wem_of_uniqueChoice`.
example : UCData Bool = (∀ P : Bool → Prop, (∃! b, P b) → {b : Bool // P b}) := rfl

/-- `Statement:` a total functional relation from `α` to `β` contains a function. -/
def FRR (α β : Type) : Prop :=
  ∀ R : α → β → Prop, (∀ a, ∃! b, R a b) → ∃ f : α → β, ∀ a, R a (f a)

/-- `Statement:` a decided proposition yields a decision, as data. -/
abbrev DTDData : Type := ∀ p : Prop, (p ∨ ¬p) → Decidable p

/-- `Statement:` `DTDData`, truncated. -/
def DTD : Prop := Nonempty DTDData

/-- `Statement:` a decision for every proposition, truncated. -/
def DecAll : Prop := Nonempty (∀ p : Prop, Decidable p)

/-- `Statement:` a decision of every negation, truncated. -/
def DecNotAll : Prop := Nonempty (∀ p : Prop, Decidable (¬p))

/-- `Statement:` unique choice into `Prop`: the description is `∃ q, P q ∧ q`. -/
def ucProp : UCData Prop := fun P h =>
  ⟨∃ q, P q ∧ q, by
    obtain ⟨q, hq, hu⟩ := h
    have e : (∃ q, P q ∧ q) = q :=
      propext ⟨fun ⟨q', hq', h'⟩ => (hu q' hq') ▸ h', fun h' => ⟨q, hq, h'⟩⟩
    rw [e]; exact hq⟩

/-- `Statement:` a uniquely inhabited predicate on `Bool` decides its value at `true`. -/
theorem true_or_not_of_unique {P : Bool → Prop} (h : ∃! b, P b) : P true ∨ ¬ P true := by
  obtain ⟨x, hx, hu⟩ := h
  cases x with
  | true => exact Or.inl hx
  | false => exact Or.inr (fun ht => Bool.noConfusion (hu true ht))

/-- `Statement:` decisions at `true` for every uniquely inhabited predicate on `Bool` give unique
choice into `Bool`. -/
def ucBoolOfDecOnUnique (d : ∀ i : {P : Bool → Prop // ∃! b, P b}, Decidable (i.1 true)) :
    UCData Bool := fun P h =>
  match d ⟨P, h⟩ with
  | isTrue ht => ⟨true, ht⟩
  | isFalse hf0 => ⟨false, by
      have hf : ¬ P true := hf0
      clear hf0
      obtain ⟨x, hx, -⟩ := h
      cases x with
      | true => exact absurd hx hf
      | false => exact hx⟩

/-- `Statement:` `DTDData` gives unique choice into `Bool`. -/
def ucBoolOfDTD (d : DTDData) : UCData Bool :=
  ucBoolOfDecOnUnique fun i => d (i.1 true) (true_or_not_of_unique i.2)

/-- `Statement:` unique choice into `Bool` gives `DTDData`. -/
@[reducible] def dtdOfUCBool (uc : UCData Bool) : DTDData := fun p hp =>
  let R : Bool → Prop := fun b => (p ∧ b = true) ∨ (¬p ∧ b = false)
  have hR : ∃! b, R b := hp.elim
    (fun h => ⟨true, Or.inl ⟨h, rfl⟩, fun _ hy => hy.elim And.right (fun hn => absurd h hn.1)⟩)
    (fun h => ⟨false, Or.inr ⟨h, rfl⟩, fun _ hy => hy.elim (fun hs => absurd hs.1 h) And.right⟩)
  match hb : (uc R hR).1 with
  | true => isTrue ((uc R hR).2.elim And.left
      (fun h => Bool.noConfusion (hb.symm.trans h.2)))
  | false => isFalse (fun hpp => (uc R hR).2.elim
      (fun h => Bool.noConfusion (h.2.symm.trans hb)) (fun h => h.1 hpp))

/-- `Statement:` unique choice into `Bool` iff a decided proposition yields a decision. -/
theorem ucAt_bool_iff_dtd : UCAt Bool ↔ DTD :=
  ⟨fun ⟨uc⟩ => ⟨dtdOfUCBool uc⟩, fun ⟨d⟩ => ⟨ucBoolOfDTD d⟩⟩

/-- `Statement:` a decision for every proposition gives excluded middle. -/
theorem em_of_decAll : DecAll → ExcludedMiddle := fun ⟨d⟩ p => @Decidable.em p (d p)

/-- `Statement:` a decision for every proposition iff excluded middle and unique choice into `Bool`. -/
theorem decAll_iff_em_and_ucBool : DecAll ↔ ExcludedMiddle ∧ UCAt Bool :=
  ⟨fun h => ⟨em_of_decAll h, h.elim fun d => ⟨ucBoolOfDTD fun p _ => d p⟩⟩,
   fun ⟨hem, ⟨uc⟩⟩ => ⟨fun p => dtdOfUCBool uc p (hem p)⟩⟩

/-- `Statement:` a decision of every negation iff weak excluded middle and unique choice into `Bool`. -/
theorem decNotAll_iff_wem_and_ucBool : DecNotAll ↔ WeakExcludedMiddle ∧ UCAt Bool := by
  constructor
  · rintro ⟨d⟩
    refine ⟨fun p => ?_, ⟨ucBoolOfDTD fun p hp => ?_⟩⟩
    · exact match d p with
      | isTrue h => Or.inl h
      | isFalse h => Or.inr h
    · exact match d p with
      | isTrue hn => isFalse hn
      | isFalse hnn => isTrue (hp.elim id (fun hn => absurd hn hnn))
  · rintro ⟨hw, ⟨uc⟩⟩
    exact ⟨fun p => dtdOfUCBool uc (¬p) (hw p)⟩

-- Reading (cited, not claimed): the two theorems above are `boolComp_iff` and `negBoolComp_iff` of
-- dbccpage/omega_codex, stated there with Boolean characteristic functions
-- (`ZeroParadox/Category/ChoiceCannotBe.md` § "Per-carrier calibrations").
-- Statement: `DecAll` is a Boolean characteristic function for every predicate on every `Type`.
example : DecAll ↔ ∀ (X : Type) (p : X → Prop), ∃ f : X → Bool, ∀ x, p x ↔ f x = true :=
  ⟨fun ⟨d⟩ _ p => ⟨fun x => @decide (p x) (d (p x)), fun x => (@decide_eq_true_iff (p x) (d (p x))).symm⟩,
   fun h => (h Prop id).elim fun f hf => ⟨fun p => @decidable_of_iff _ (f p = true) (hf p).symm inferInstance⟩⟩
-- Statement: and `DecNotAll` is one for every negated predicate.
example : DecNotAll ↔ ∀ (X : Type) (p : X → Prop), ∃ f : X → Bool, ∀ x, ¬ p x ↔ f x = true :=
  ⟨fun ⟨d⟩ _ p => ⟨fun x => @decide (¬ p x) (d (p x)), fun x => (@decide_eq_true_iff (¬ p x) (d (p x))).symm⟩,
   fun h => (h Prop id).elim fun f hf => ⟨fun p => @decidable_of_iff _ (f p = true) (hf p).symm inferInstance⟩⟩

/-- `Statement:` the choice fragment iff a decision for every proposition. -/
theorem cf_iff_decAll : ChoiceFragment ↔ DecAll := by
  refine ⟨fun ⟨ch, hch⟩ => ⟨fun p => ?_⟩, fun ⟨dec⟩ => ?_⟩
  · have hA := hch (fun b => b = true ∨ p) ⟨true, Or.inl rfl⟩
    have hB := hch (fun b => b = false ∨ p) ⟨false, Or.inl rfl⟩
    exact if h : ch (fun b => b = true ∨ p) = ch (fun b => b = false ∨ p) then
      isTrue (hA.elim (fun hAt => hB.elim (fun hBf => absurd (hAt ▸ hBf ▸ h) (by decide)) id) id)
    else
      isFalse fun hp => h (by
        have : (fun b => b = true ∨ p) = (fun b => b = false ∨ p) :=
          funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
        rw [this])
  · refine ⟨fun S => @decide (S true) (dec _), fun S hS => ?_⟩
    show S (@decide (S true) (dec _))
    generalize dec (S true) = d
    cases d with
    | isTrue h => exact h
    | isFalse hn =>
      obtain ⟨b, hb⟩ := hS
      cases b with
      | true => exact absurd hb hn
      | false => exact hb

/-- `Statement:` the choice fragment iff excluded middle and unique choice into `Bool`. -/
theorem cf_iff_em_and_ucBool : ChoiceFragment ↔ ExcludedMiddle ∧ UCAt Bool :=
  cf_iff_decAll.trans decAll_iff_em_and_ucBool

/-- `Statement:` unique choice into `Bool` iff `DecidedChoice α` for every `α`. -/
theorem ucBool_iff_decidedChoice_all : UCAt Bool ↔ ∀ α : Type, DecidedChoice α := by
  constructor
  · rintro ⟨uc⟩ α P hP
    exact ⟨fun a => dtdOfUCBool uc (P a) (hP a)⟩
  · intro h
    obtain ⟨d⟩ := h {P : Bool → Prop // ∃! b, P b} (fun i => i.1 true)
      (fun i => true_or_not_of_unique i.2)
    exact ⟨ucBoolOfDecOnUnique d⟩

/-- `Statement:` unique choice on `β` iff `FRR α β` for every `α`. -/
theorem ucAt_iff_frr (β : Type) : UCAt β ↔ ∀ α : Type, FRR α β := by
  constructor
  · rintro ⟨uc⟩ α R hR
    exact ⟨fun a => (uc (R a) (hR a)).1, fun a => (uc (R a) (hR a)).2⟩
  · intro h
    obtain ⟨f, hf⟩ := h {P : β → Prop // ∃! b, P b} (fun i b => i.1 b) (fun i => i.2)
    exact ⟨fun P hP => ⟨f ⟨P, hP⟩, hf ⟨P, hP⟩⟩⟩

/-- `Statement:` unique choice passes to a retract. -/
theorem ucAt_of_retract {α β : Type} (i : α → β) (r : β → α) (hri : ∀ a, r (i a) = a) :
    UCAt β → UCAt α := by
  rintro ⟨uc⟩
  refine ⟨fun P hP => ?_⟩
  let P' : β → Prop := fun y => ∃ a, y = i a ∧ P a
  have hP' : ∃! y, P' y := by
    obtain ⟨a, ha, hu⟩ := hP
    exact ⟨i a, ⟨a, rfl, ha⟩, fun y ⟨a', hy, ha'⟩ => hy.trans (congrArg i (hu a' ha'))⟩
  refine ⟨r (uc P' hP').1, ?_⟩
  obtain ⟨a, hy, ha⟩ := (uc P' hP').2
  rw [hy, hri]; exact ha

/-- `Statement:` a Zermelo choice function passes to a retract. -/
theorem zermeloAt_of_retract {α β : Type} (i : α → β) (r : β → α) (hri : ∀ a, r (i a) = a) :
    ZermeloAt β → ZermeloAt α := by
  rintro ⟨c⟩
  refine ⟨fun S hS => ?_⟩
  let S' : β → Prop := fun y => ∃ a, y = i a ∧ S a
  have hS' : ∃ y, S' y := hS.elim fun a ha => ⟨i a, a, rfl, ha⟩
  refine ⟨r (c S' hS').1, ?_⟩
  obtain ⟨a, hy, ha⟩ := (c S' hS').2
  rw [hy, hri]; exact ha

/-- `Statement:` `Bool` into `ℕ`, `true` to 1. -/
def boolToNat : Bool → ℕ := fun b => if b then 1 else 0

/-- `Statement:` `ℕ` onto `Bool`, 1 to `true`. -/
def natToBool : ℕ → Bool := fun n => n == 1

/-- `Statement:` `natToBool` retracts `boolToNat`. -/
theorem natToBool_boolToNat (b : Bool) : natToBool (boolToNat b) = b := by cases b <;> rfl

/-- `Statement:` unique choice into `Bool` gives unique choice into `ℕ`. -/
def ucNatOfUCBool (uc : UCData Bool) : UCData ℕ := fun P hP =>
  have hd : ∀ n, P n ∨ ¬ P n := by
    obtain ⟨x, hx, hu⟩ := hP
    intro n
    exact match Nat.decEq n x with
      | isTrue h => Or.inl (h ▸ hx)
      | isFalse h => Or.inr (fun hn => h (hu n hn))
  let inst : DecidablePred P := fun n => dtdOfUCBool uc (P n) (hd n)
  ⟨@Nat.find P inst hP.exists, @Nat.find_spec P inst hP.exists⟩

/-- `Statement:` unique choice into `ℕ` iff into `Bool`. -/
theorem ucAt_nat_iff_bool : UCAt ℕ ↔ UCAt Bool :=
  ⟨ucAt_of_retract boolToNat natToBool natToBool_boolToNat, fun ⟨uc⟩ => ⟨ucNatOfUCBool uc⟩⟩

/-- `Statement:` a Zermelo choice function on `Bool` gives excluded middle. -/
theorem em_of_zermeloAt_bool : ZermeloAt Bool → ExcludedMiddle := by
  rintro ⟨c⟩ p
  have cong : ∀ (X Y : Bool → Prop) hX hY, X = Y → (c X hX).1 = (c Y hY).1 := by
    intro X Y hX hY e; subst e; rfl
  rcases (c (fun b => b = true ∨ p) ⟨true, Or.inl rfl⟩).2 with h1 | h1
  · rcases (c (fun b => b = false ∨ p) ⟨false, Or.inl rfl⟩).2 with h2 | h2
    · exact Or.inr fun hp => absurd (h1.symm.trans ((cong _ _ ⟨true, Or.inl rfl⟩
        ⟨false, Or.inl rfl⟩ (funext fun b => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩)).trans
        h2)) (by decide)
    · exact Or.inl h2
  · exact Or.inl h1

/-- `Statement:` a Zermelo choice function on `α` gives unique choice on `α`. -/
theorem ucAt_of_zermeloAt {α : Type} : ZermeloAt α → UCAt α :=
  fun ⟨c⟩ => ⟨fun P hP => c P hP.exists⟩

/-- `Statement:` the choice fragment gives a Zermelo choice function on `Bool`. -/
theorem zermeloAt_bool_of_cf : ChoiceFragment → ZermeloAt Bool :=
  fun ⟨ch, hch⟩ => ⟨fun S h => ⟨ch S, hch S h⟩⟩

/-- `Statement:` a Zermelo choice function on `Bool` iff the choice fragment. -/
theorem zermeloAt_bool_iff_cf : ZermeloAt Bool ↔ ChoiceFragment :=
  ⟨fun h => cf_iff_em_and_ucBool.mpr ⟨em_of_zermeloAt_bool h, ucAt_of_zermeloAt h⟩,
   zermeloAt_bool_of_cf⟩

/-- `Statement:` a Zermelo choice function on `ℕ` iff the choice fragment. -/
theorem zermeloAt_nat_iff_cf : ZermeloAt ℕ ↔ ChoiceFragment := by
  constructor
  · intro h
    exact zermeloAt_bool_iff_cf.mp (zermeloAt_of_retract boolToNat natToBool natToBool_boolToNat h)
  · intro h
    obtain ⟨d⟩ := cf_iff_decAll.mp h
    exact ⟨fun S hS => ⟨@Nat.find S (fun n => d (S n)) hS, @Nat.find_spec S (fun n => d (S n)) hS⟩⟩

/-! ## § VIII. Case 1 against the one-point order -/

/-- `Statement:` a well-order is irreflexive. -/
theorem wf_irrefl {α : Type} {r : α → α → Prop} [IsWellOrder α r] (a : α) : ¬ r a a := by
  have hacc : Acc r a := (IsWellOrder.wf : WellFounded r).apply a
  induction hacc with
  | intro x _ ih => exact fun h => ih x h h

/-- `Statement:` `r` has a minimal element. -/
def HasMin {α : Type} (r : α → α → Prop) : Prop := ∃ a, ∀ b, ¬ r b a

/-- `Statement:` for a well-order `r`, `Pt ≼i r` exists iff `r` has a minimal element. -/
theorem pt_le_iff {α : Type} (r : α → α → Prop) [IsWellOrder α r] :
    Nonempty (@emptyRelation Pt ≼i r) ↔ HasMin r := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f PUnit.unit, fun b hb => ?_⟩
    obtain ⟨x, hx⟩ := f.mem_range_of_rel hb
    cases x
    exact wf_irrefl b (hx ▸ hb)
  · rintro ⟨a, ha⟩
    exact ⟨⟨⟨⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩,
      fun {x y} => ⟨fun h => (ha a (by cases x; cases y; exact h)).elim, fun h => h.elim⟩⟩,
      fun _ b hb => (ha b hb).elim⟩⟩

/-- `Statement:` for a well-order `r` on `α`, `r ≼i Pt` exists iff `α` is a subsingleton. -/
theorem le_pt_iff {α : Type} (r : α → α → Prop) [IsWellOrder α r] :
    Nonempty (r ≼i @emptyRelation Pt) ↔ ∀ x y : α, x = y := by
  constructor
  · rintro ⟨f⟩ x y
    exact f.toRelEmbedding.injective (Subsingleton.elim _ _)
  · intro h
    exact ⟨⟨⟨⟨fun _ => PUnit.unit, fun x y _ => h x y⟩,
      fun {x y} => ⟨fun e => e.elim, fun e => (wf_irrefl y (h x y ▸ e : r y y)).elim⟩⟩,
      fun _ _ e => e.elim⟩⟩

/-- `Statement:` a well-order `r` on `α` is comparable with the one-point order iff `α` is a subsingleton
or `r` has a minimal element. -/
theorem comparable_pt_carrier_iff {α : Type} (r : α → α → Prop) [IsWellOrder α r] :
    (Nonempty (r ≼i @emptyRelation Pt) ∨ Nonempty (@emptyRelation Pt ≼i r)) ↔
      ((∀ x y : α, x = y) ∨ HasMin r) := by
  rw [le_pt_iff, pt_le_iff]

/-- `Statement:` a well-order with no minimal element is empty. -/
theorem empty_of_not_hasMin {α : Type} (r : α → α → Prop) [IsWellOrder α r]
    (h : ¬ HasMin r) (a : α) : False := by
  have hacc : Acc r a := (IsWellOrder.wf : WellFounded r).apply a
  induction hacc with
  | intro x _ ih => exact h ⟨x, fun b hb => ih b hb⟩

/-- `Statement:` excluded middle makes every well-order comparable with the one-point order. -/
theorem comparable_pt_of_em (em : ExcludedMiddle) {α : Type} (r : α → α → Prop)
    [IsWellOrder α r] :
    Nonempty (r ≼i @emptyRelation Pt) ∨ Nonempty (@emptyRelation Pt ≼i r) := by
  rw [comparable_pt_carrier_iff]
  rcases em (HasMin r) with h | h
  · exact Or.inr h
  · exact Or.inl fun x _ => (empty_of_not_hasMin r h x).elim

/-- `Statement:` every well-order on a `Type` comparable with the one-point order. -/
def ComparablePt : Prop :=
  ∀ (α : Type) (r : α → α → Prop) [IsWellOrder α r],
    Nonempty (r ≼i @emptyRelation Pt) ∨ Nonempty (@emptyRelation Pt ≼i r)

/-- `Statement:` `ComparablePt` is excluded middle. -/
theorem comparablePt_iff_em : ComparablePt ↔ ExcludedMiddle := by
  constructor
  · intro H p
    rcases H (Two p) (twoRel p) with h | h
    · exact Or.inr (not_p_of_le_pt p h)
    · exact Or.inl (p_of_pt_le p h)
  · intro em α r _
    exact comparable_pt_of_em em r

/-- `Statement:` the positions where `c` is `true`, each doubled. -/
def LPOCar (c : ℕ → Bool) : Type := {n // c n = true} × Bool

/-- `Statement:` the code `2 n + b` of a point of `LPOCar c`. -/
def lpoCode {c : ℕ → Bool} (x : LPOCar c) : ℕ := 2 * x.1.1 + (if x.2 then 1 else 0)

/-- `Statement:` `LPOCar c` ordered by code. -/
def lpoRel (c : ℕ → Bool) : LPOCar c → LPOCar c → Prop := fun x y => lpoCode x < lpoCode y

/-- `Statement:` `lpoRel c` is decidable. -/
instance lpoRel_decidable (c : ℕ → Bool) : DecidableRel (lpoRel c) :=
  fun x y => Nat.decLt (lpoCode x) (lpoCode y)

/-- `Statement:` `lpoCode` is one-to-one. -/
theorem lpoCode_inj {c : ℕ → Bool} {x y : LPOCar c} (h : lpoCode x = lpoCode y) : x = y := by
  obtain ⟨⟨n, hn⟩, b⟩ := x
  obtain ⟨⟨m, hm⟩, b'⟩ := y
  cases b <;> cases b'
  · have h' : 2 * n + 0 = 2 * m + 0 := h
    have : n = m := by omega
    subst this; rfl
  · have h' : 2 * n + 0 = 2 * m + 1 := h
    exact absurd h' (by omega)
  · have h' : 2 * n + 1 = 2 * m + 0 := h
    exact absurd h' (by omega)
  · have h' : 2 * n + 1 = 2 * m + 1 := h
    have : n = m := by omega
    subst this; rfl

/-- `Statement:` `lpoRel c` is trichotomous. -/
instance lpoRel_trichotomous (c : ℕ → Bool) : Std.Trichotomous (lpoRel c) :=
  ⟨fun _ _ hab hba => lpoCode_inj (Nat.le_antisymm (Nat.not_lt.mp hba) (Nat.not_lt.mp hab))⟩

/-- `Statement:` `lpoRel c` is transitive. -/
instance lpoRel_trans (c : ℕ → Bool) : IsTrans (LPOCar c) (lpoRel c) :=
  ⟨fun _ _ _ h1 h2 => Nat.lt_trans h1 h2⟩

/-- `Statement:` `lpoRel c` is well-founded. -/
instance lpoRel_wf (c : ℕ → Bool) : WellFounded (lpoRel c) :=
  InvImage.wf lpoCode Nat.lt_wfRel.wf

/-- `Statement:` `lpoRel c` is a well-order. -/
instance lpoRel_isWellOrder (c : ℕ → Bool) : IsWellOrder (LPOCar c) (lpoRel c) where

/-- `Statement:` comparability of `lpoRel c` with the one-point order decides `∃ n, c n = true`. -/
theorem lpo_of_comparable (c : ℕ → Bool)
    (h : Nonempty (lpoRel c ≼i @emptyRelation Pt) ∨ Nonempty (@emptyRelation Pt ≼i lpoRel c)) :
    (∃ n, c n = true) ∨ ¬ ∃ n, c n = true := by
  rcases h with h | h
  · obtain ⟨f⟩ := h
    refine Or.inr fun ⟨n, hn⟩ => ?_
    have : ((⟨n, hn⟩, false) : LPOCar c) = (⟨n, hn⟩, true) :=
      f.toRelEmbedding.injective (Subsingleton.elim _ _)
    exact Bool.noConfusion (congrArg Prod.snd this)
  · obtain ⟨f⟩ := h
    exact Or.inl ⟨(f PUnit.unit).1.1, (f PUnit.unit).1.2⟩

/-- `Statement:` comparability of every pair of well-orders with decidable relations and decidable
equality gives the limited principle of omniscience. -/
theorem lpo_of_decidable_comparable
    (H : ∀ (α β : Type) (r : α → α → Prop) (s : β → β → Prop)
      [IsWellOrder α r] [IsWellOrder β s] [DecidableRel r] [DecidableRel s] [DecidableEq α]
      [DecidableEq β], Nonempty (r ≼i s) ∨ Nonempty (s ≼i r)) :
    ∀ c : ℕ → Bool, (∃ n, c n = true) ∨ ¬ ∃ n, c n = true := by
  intro c
  have : DecidableEq (LPOCar c) := fun x y =>
    if h : lpoCode x = lpoCode y then isTrue (lpoCode_inj h) else isFalse (fun e => h (e ▸ rfl))
  have : DecidableRel (@emptyRelation Pt) := fun _ _ => isFalse id
  exact lpo_of_comparable c (H _ _ (lpoRel c) emptyRelation)

end ZeroParadox.PerCarrier

section PurityCheck
open ZeroParadox.PerCarrier
#print axioms dec_iff_weak_and_stable
#print axioms stable_imp_dec_iff_wem
#print axioms MPat
#print axioms LPOat
#print axioms WLPOat
#print axioms DecBot
#print axioms eq_bot_iff_forall_false
#print axioms not_exists_iff_eq_bot
#print axioms ne_bot_iff_not_not
#print axioms mpAt_iff_apart
#print axioms mpAt_of_lpoAt
#print axioms decBot_iff_wlpoAt
#print axioms lpoAt_iff_decBot_and_mpAt
#print axioms uniform_mp_to_lpo_iff
#print axioms mp_and_uniform_iff_lpo
#print axioms B13
#print axioms DecEqP
#print axioms two_iff_decEq
#print axioms b13_iff_decEq
#print axioms two_iff_decEq_bot_and_top
#print axioms NN
#print axioms NN.le
#print axioms nnPartialOrder
#print axioms nnTrue
#print axioms nnBoundedOrder
#print axioms nn_bot_covBy_top
#print axioms nn_decEq_bot
#print axioms nn_decEqBot_and_b13_iff_em
#print axioms CutPiece
#print axioms DecidedFirstInterval
#print axioms botIntervalTwo_of_decided
#print axioms decided_of_botIntervalTwo
#print axioms cutPiece_carrier_iff
#print axioms interval_two_iff_decided
#print axioms cutPiece_of_decided_downset
#print axioms cutPiece_propDual_iff_em
#print axioms botCovered_prop_true
#print axioms wem_of_cutPiece_prop
#print axioms botEndpoint_true_iff_wem
#print axioms bothEndpoints_true_iff_em
#print axioms cutPiece_prop_iff
#print axioms Reach
#print axioms HasMember
#print axioms reach_loopDeadEnds_iff
#print axioms loopDeadEnds_same_omegaLoop_carrier_iff
#print axioms loopDeadEnds_same_omegaLoop_of_decidedMember
#print axioms decidedMember_of_decidableRel
#print axioms selfQ
#print axioms loopDeadEnds_selfQ_iff
#print axioms unreach
#print axioms reach_unreach
#print axioms unreach_same
#print axioms decidedMember_unreach_iff
#print axioms em_of_same_imp_decidedMember
#print axioms FPF
#print axioms WDecEqP
#print axioms Isolated
#print axioms fpf_of_isolated
#print axioms fpf_of_derangement
#print axioms fpf_propBool
#print axioms wem_of_wdecEq_propBool
#print axioms em_of_decEq_propBool
#print axioms wem_of_fpf_to_wdecEq
#print axioms tokSwapL
#print axioms tokSwapR
#print axioms gx_ne_gb1_of_nn
#print axioms gx_ne_gb0_of_n
#print axioms fpf_glue_of_not
#print axioms fpf_glue_of_notnot
#print axioms fpf_glue_iff
#print axioms fpf_glue_iff_apart
#print axioms S1
#print axioms startBit_tape_iff
#print axioms S2
#print axioms tapeIso_eq_bot_iff
#print axioms tapeIso_fires_at_iff
#print axioms S3
#print axioms first_nonzero_at_iff
#print axioms S4
#print axioms bitDigit_ne_zero_iff
#print axioms bitDigit_eq_zero_iff
#print axioms shift_at_iff
#print axioms fired
#print axioms firedOdd
#print axioms fired_iff
#print axioms bodd_add_self
#print axioms bodd_two_mul_add_one'
#print axioms shift_transform_iff
#print axioms Three
#print axioms RunCloseThree
#print axioms PartialThird
#print axioms runCloseThree_of_dne_three
#print axioms partialThird_of_runCloseThree
#print axioms q_of_three_sumPLift
#print axioms runCloseThree_sumPLift_iff
#print axioms decEq_sumPLift
#print axioms Only
#print axioms flipCol
#print axioms none_flipCol_iff
#print axioms flipCol_iff_of
#print axioms only_flipCol_of_none
#print axioms flipCol_flipCol_iff
#print axioms SoleSelf
#print axioms flipLoops_flipLoops_eq_iff_edge
#print axioms flipLoops_flipLoops_carrier_iff
#print axioms flipLoops_flipLoops_of_decidedSoleSelf
#print axioms decidedSoleSelf_of_decidableRel
#print axioms soleSelf_selfQ_iff
#print axioms flipLoops_selfQ_iff
#print axioms flipLoops_selfQ_not
#print axioms wem_of_involution_imp_decidedLoops
#print axioms twoQ
#print axioms decidedLoops_twoQ
#print axioms soleSelf_twoQ_zero_iff
#print axioms wem_instance_of_involution_twoQ
#print axioms wem_of_decidedLoops_imp_involution
#print axioms bothQ
#print axioms not_soleSelf_bothQ
#print axioms flipLoops_bothQ
#print axioms decidedLoops_bothQ_iff
#print axioms involution_imp_decidedLoops_iff_em
#print axioms soleSelf_stable_of_decidedLoop
#print axioms decidedLoops_imp_involution_iff_wem
#print axioms CycleBelow
#print axioms S11
#print axioms S11Carrier
#print axioms dn_forall_fin
#print axioms dn_forall_finite
#print axioms nn_exists_not_acc
#print axioms nn_chain
#print axioms not_acc_imp_nn_cycle
#print axioms not_acc_of_cycleBelow
#print axioms not_acc_iff_nn_cycleBelow
#print axioms s11_iff_stable
#print axioms cycleBelow_const_iff
#print axioms em_of_s11Carrier
#print axioms s11Carrier_iff_em
#print axioms D12
#print axioms finite_of_all_eq
#print axioms d12_iff_decided_subsingleton
#print axioms decEq_fixed_of_d12
#print axioms wem_of_d12_free_orbit
#print axioms Admissible
#print axioms optionSucc_admissible
#print axioms optionNat_decEq_and_d12_iff_wem
#print axioms em_q_of_d12_propQuot
#print axioms D12At
#print axioms decided_and_of_d12At
#print axioms d12At_iff_of_eventuallyPeriodic
#print axioms eventuallyPeriodic_eq_of_admissible
#print axioms d12At_iff
#print axioms d12_iff
#print axioms d12At_iff_of_ne
#print axioms d12At_propQuotShift_iff
#print axioms DescentAt
#print axioms OrbitStab
#print axioms DecFix
#print axioms WDecFix
#print axioms StabFix
#print axioms WeakStop
#print axioms NNStop
#print axioms OrbitMP
#print axioms descentAt_iff_orbitStab
#print axioms decFix_of_decEq
#print axioms orbitStab_of_decFix
#print axioms descentAt_of_decFix
#print axioms decFix_iff
#print axioms nnStop_of_wf
#print axioms orbitStab_iff_orbitMP
#print axioms weakStop_of_wdecFix
#print axioms orbitStab_of_weakStop_stabFix
#print axioms weakStop_of_orbitStab
#print axioms nnStop_of_weakStop
#print axioms PImp
#print axioms PImp.T
#print axioms pimpPartialOrder
#print axioms PImp.top
#print axioms PImp.bot
#print axioms pimp_lt_not
#print axioms pimp_wf
#print axioms pimp_orbitStab
#print axioms andR
#print axioms andR_mono
#print axioms andR_defl
#print axioms andR_fix_iff
#print axioms em_of_decFix_pimp
#print axioms pimp_descentAt
#print axioms em_of_dne
#print axioms em_of_descent_imp_decFix
#print axioms wem_of_wdecFix_pimp
#print axioms dne_of_stabFix_pimp
#print axioms wem_of_orbitStab_imp_wdecFix
#print axioms em_of_orbitStab_imp_stabFix
#print axioms PDisc
#print axioms pdiscPartialOrder
#print axioms pdisc_wf
#print axioms pdisc_decFix
#print axioms em_of_decEq_pdisc
#print axioms QCar
#print axioms qcarPartialOrder
#print axioms qcar_le_of_q
#print axioms qcar_eq_of_q
#print axioms qcar_wf
#print axioms qsh
#print axioms qShift
#print axioms qShift_mono
#print axioms qShift_defl
#print axioms qTop
#print axioms qShift_iter
#print axioms q_of_orbitStab_qcar
#print axioms decEq_qcar_of_q
#print axioms em_of_decFix_qcar
#print axioms orbitStab_qcar_iff
#print axioms qcar_nn_eq
#print axioms wdecFix_qcar
#print axioms weakStop_qcar
#print axioms stabFix_qcar_iff
#print axioms dne_of_wdecFix_wf_imp_orbitStab
#print axioms dne_of_wf_imp_orbitStab
#print axioms orbitStab_all_iff_em
#print axioms em_of_descentAt_all
#print axioms descentAt_all_iff_em
#print axioms DescendingHalts
#print axioms DecEqComparable
#print axioms decEqComparable_of_decEq
#print axioms decFix_of_decEqComparable
#print axioms orbitStab_of_descendingHalts
#print axioms descendingHalts_of_decEqComparable
#print axioms descendingHalts_all_iff_em
#print axioms ClimbAt
#print axioms climbAt_iff_descentAt_dual
#print axioms climbAt_all_iff_em
#print axioms Q2Principle
#print axioms q2_of_em
#print axioms q2Principle_iff
#print axioms IPNegStable
#print axioms q2_of_ipNegStable
#print axioms ipPred
#print axioms IPCar
#print axioms ipCarPartialOrder
#print axioms ipPoint
#print axioms ipStep
#print axioms ipStep_ipPred
#print axioms ipShift
#print axioms ipShift_ipPoint
#print axioms ipNegStable_of_q2
#print axioms q2Principle_iff_ipNegStable
#print axioms predMotion
#print axioms registeredDecidable_carrier_iff
#print axioms DecidedChoice
#print axioms registeredDecidable_carrier_iff_em_and
#print axioms decidedChoice_bool
#print axioms registeredDecidable_bool_iff_em
#print axioms SelectorAt
#print axioms ZermeloAt
#print axioms selectedData_carrier_iff
#print axioms selectorAt_of_zermeloAt
#print axioms zermeloAt_of_selectedData_shift
#print axioms UCData
#print axioms UCAt
#print axioms FRR
#print axioms DTDData
#print axioms DTD
#print axioms DecAll
#print axioms DecNotAll
#print axioms ucProp
#print axioms true_or_not_of_unique
#print axioms ucBoolOfDecOnUnique
#print axioms ucBoolOfDTD
#print axioms dtdOfUCBool
#print axioms ucAt_bool_iff_dtd
#print axioms em_of_decAll
#print axioms decAll_iff_em_and_ucBool
#print axioms decNotAll_iff_wem_and_ucBool
#print axioms cf_iff_decAll
#print axioms cf_iff_em_and_ucBool
#print axioms ucBool_iff_decidedChoice_all
#print axioms ucAt_iff_frr
#print axioms ucAt_of_retract
#print axioms zermeloAt_of_retract
#print axioms boolToNat
#print axioms natToBool
#print axioms natToBool_boolToNat
#print axioms ucNatOfUCBool
#print axioms ucAt_nat_iff_bool
#print axioms em_of_zermeloAt_bool
#print axioms ucAt_of_zermeloAt
#print axioms zermeloAt_bool_of_cf
#print axioms zermeloAt_bool_iff_cf
#print axioms zermeloAt_nat_iff_cf
#print axioms wf_irrefl
#print axioms HasMin
#print axioms pt_le_iff
#print axioms le_pt_iff
#print axioms comparable_pt_carrier_iff
#print axioms empty_of_not_hasMin
#print axioms comparable_pt_of_em
#print axioms ComparablePt
#print axioms comparablePt_iff_em
#print axioms LPOCar
#print axioms lpoCode
#print axioms lpoRel
#print axioms lpoRel_decidable
#print axioms lpoCode_inj
#print axioms lpoRel_trichotomous
#print axioms lpoRel_trans
#print axioms lpoRel_wf
#print axioms lpoRel_isWellOrder
#print axioms lpo_of_comparable
#print axioms lpo_of_decidable_comparable
end PurityCheck
