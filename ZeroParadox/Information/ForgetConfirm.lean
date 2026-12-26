-- "nothing leaves" and "nothing else arrives" at a fixed point as one die role (`Motion.SelfOnlyAt`) read along the step and against it; ⊥ of `ℕ → Bool` under the shift has the first and not the second; which positions have to be read to confirm that tape; the role after a map that forgets part of the state.
import ZeroParadox.Information.StartBit
import ZeroParadox.Order.HistoryTree
import ZeroParadox.Category.IgnoranceSeam
import Mathlib.Tactic

/-!
# Forgetting and confirming: one role read along the step and against it, at the all-`false` tape

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I `Motion.SelfOnlyAt` in a motion and in its reverse; § II both at ⊥ of `ℕ → Bool` under the shift; § III the
positions that settle whether a tape is that ⊥; § IV the role after a map on states. Mostly one-line facts; credits
and fences: `ZeroParadox/Information/ForgetConfirm.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.ForgetConfirm

open ZeroParadox ZeroParadox.HistoryTree

/-! ### § I. One role, along the step and against it -/

section Role

variable {α : Type*}

/-- `Statement:` one line from the definitions: in the reverse of `ofFun g`, `c` steps to itself only iff the fibre of
`g` over `c` is `{c}`. No hypothesis on `g` or `c`: `reverse_ofFun_of_injective` (`ZeroParadox/Die.lean`) has
`g c = c` on the right and needs `g` one-to-one. -/
theorem reverse_selfOnlyAt_ofFun_iff (g : α → α) (c : α) :
    (Motion.ofFun g).reverse.SelfOnlyAt c ↔ g ⁻¹' {c} = {c} :=
  ⟨fun h => Set.ext fun x => ⟨fun hx => h.2 x (Eq.symm hx), fun (hx : x = c) => hx ▸ h.1.symm⟩,
    fun h => ⟨((Set.ext_iff.1 h c).2 rfl : g c = c).symm, fun b hb => (Set.ext_iff.1 h b).1 (Eq.symm hb)⟩⟩

-- Statement: read forward the same role is `g c = c` for every `g` (`selfOnlyAt_ofFun_iff`), so at a fixed point of a
-- function "nothing leaves" holds with nothing to test and only the fibre is left to ask about; under a relation the
-- two can come apart either way (the four `example`s below).
example (g : α → α) {c : α} (hc : g c = c) : (Motion.ofFun g).SelfOnlyAt c :=
  (Motion.selfOnlyAt_ofFun_iff g c).2 hc

/-- `Statement:` one line of logic: at a fixed point `c` of `g`, that role fails iff `g` sends some other point to
`c`.
`Reading:` one step back, with `g` known: where another point is sent to `c`, being at `c` does not tell which state
came before; where none is, it does, for that one step. -/
theorem not_reverse_selfOnlyAt_ofFun_iff {g : α → α} {c : α} (hc : g c = c) :
    ¬ (Motion.ofFun g).reverse.SelfOnlyAt c ↔ ∃ x, x ≠ c ∧ g x = c :=
  ⟨fun h => by
    by_contra hn
    exact h ⟨hc.symm, fun x (hx : c = g x) => by_contra fun hne => hn ⟨x, hne, hx.symm⟩⟩,
    fun ⟨_, hne, hx⟩ h => hne (h.2 _ hx.symm)⟩

-- Statement: at a fixed point the same condition is fan-in (`Motion.FanIn`); `fanIn_ofFun_of_arrives`
-- (`ZeroParadox/Die.lean`) gets it from a point that arrives in any number of steps.
example {g : α → α} {c : α} (hc : g c = c) :
    (Motion.ofFun g).FanIn c ↔ ¬ (Motion.ofFun g).reverse.SelfOnlyAt c :=
  ⟨fun h h' => Motion.not_noEntry_of_fanIn h h'.2, fun h =>
    let ⟨x, hne, hx⟩ := (not_reverse_selfOnlyAt_ofFun_iff hc).1 h; ⟨x, c, hne, hx.symm, hc.symm⟩⟩

-- Statement: among motions where `false` of `Bool` steps to itself, all four combinations occur, so neither
-- direction gives the other. Both hold: the identity map.
example : (Motion.ofFun (id : Bool → Bool)).SelfOnlyAt false ∧
    (Motion.ofFun (id : Bool → Bool)).reverse.SelfOnlyAt false :=
  ⟨⟨rfl, fun _ h => h⟩, ⟨rfl, fun _ h => Eq.symm h⟩⟩
-- Statement: only "nothing leaves": the constant map; only "nothing else arrives": the reverse of that motion.
example : let M := Motion.ofFun (fun _ : Bool => false)
    (M.SelfOnlyAt false ∧ ¬ M.reverse.SelfOnlyAt false) ∧
      M.reverse.step false false ∧ ¬ M.reverse.SelfOnlyAt false ∧ M.reverse.reverse.SelfOnlyAt false :=
  have h : ¬ (Motion.ofFun (fun _ : Bool => false)).reverse.SelfOnlyAt false :=
    fun h => Bool.noConfusion (h.2 true rfl)
  ⟨⟨⟨rfl, fun _ h => h⟩, h⟩, rfl, h, ⟨rfl, fun _ h => h⟩⟩
-- Statement: neither: the always-true relation.
example : let M := Motion.ofTotal (id : Bool → Bool) (fun _ => rfl) (fun _ _ => True)
    M.step false false ∧ ¬ M.SelfOnlyAt false ∧ ¬ M.reverse.SelfOnlyAt false :=
  ⟨trivial, fun h => Bool.noConfusion (h.2 true trivial), fun h => Bool.noConfusion (h.2 true trivial)⟩

-- Statement: CONTROL `Unit`: with a self-step, every motion on `Unit` has both.
example (M : Motion Unit) (h : M.step () ()) : M.SelfOnlyAt () ∧ M.reverse.SelfOnlyAt () :=
  ⟨⟨h, fun _ _ => rfl⟩, ⟨h, fun _ _ => rfl⟩⟩

end Role

/-! ### § II. The all-`false` tape under the shift -/

/-- `Statement:` under the shift, ⊥ of `ℕ → Bool` steps to itself only, and in the reversed motion it does not: the
tape `true` at position 0 alone also steps to it. -/
theorem shift_bot_selfOnly_not_reverse :
    (Motion.ofFun (shiftTape 1)).SelfOnlyAt (⊥ : ℕ → Bool) ∧
      ¬ (Motion.ofFun (shiftTape 1)).reverse.SelfOnlyAt (⊥ : ℕ → Bool) :=
  ⟨(Motion.selfOnlyAt_ofFun_iff _ _).2 rfl,
    fun h => Bool.noConfusion (congrFun (h.2 (fireAt 0) (funext fun n =>
      (decide_eq_false (by omega : ¬ 1 + n = 0)).symm)) 0)⟩

-- Statement: for the reversed motion the two answers swap (`Motion.reverse_reverse`).
example : ¬ (Motion.ofFun (shiftTape 1)).reverse.SelfOnlyAt (⊥ : ℕ → Bool) ∧
    (Motion.ofFun (shiftTape 1)).reverse.reverse.SelfOnlyAt (⊥ : ℕ → Bool) :=
  shift_bot_selfOnly_not_reverse.symm

/-- `Statement:` the reversed shift writes one digit, either one, in front (`tapeCons`,
`ZeroParadox/Category/IgnoranceSeam.lean`); both directions. -/
theorem reverse_shift_step_iff (y x : ℕ → Bool) :
    (Motion.ofFun (shiftTape 1)).reverse.step y x ↔ ∃ d, x = tapeCons d y :=
  ⟨fun (h : y = shiftTape 1 x) => ⟨x 0, funext fun n => by
      cases n with
      | zero => rfl
      | succ n => rw [h]; exact congrArg x (Nat.add_comm n 1)⟩,
    fun ⟨d, h⟩ => show y = shiftTape 1 x from funext fun n => by
      rw [h]; show y n = tapeCons d y (1 + n); rw [Nat.add_comm]; rfl⟩

-- Statement: CONTROL, writing can leave ⊥ of `ℕ → Bool` and can keep it: `true` in front leaves, `false` in front does
-- not. So "steps to itself only" is relative to the step.
example : (Motion.ofFun (tapeCons true)).LeavesAt (⊥ : ℕ → Bool) ∧
    (Motion.ofFun (tapeCons false)).SelfOnlyAt (⊥ : ℕ → Bool) :=
  ⟨(Motion.leavesAt_ofFun_iff _ _).2 fun h => Bool.noConfusion (congrFun h 0),
    (Motion.selfOnlyAt_ofFun_iff _ _).2 (tapeCons_const false)⟩

-- Statement: CONTROL, the shift does not single out ⊥ of `ℕ → Bool`: the tapes it leaves alone are the constant ones
-- (`tapeCons_isFixedPt_iff`), and at the all-`true` tape, ⊤, the two answers are those at ⊥.
example (w : ℕ → Bool) : (Motion.ofFun (shiftTape 1)).SelfOnlyAt w ↔ w = fun _ => w 0 := by
  rw [Motion.selfOnlyAt_ofFun_iff]
  refine ⟨fun h => (tapeCons_isFixedPt_iff (w 0) w).1 (funext fun n => ?_), fun h => by rw [h]; rfl⟩
  cases n with
  | zero => rfl
  | succ n => exact (congrFun h n).symm.trans (congrArg w (Nat.add_comm 1 n))
example : (Motion.ofFun (shiftTape 1)).SelfOnlyAt (⊤ : ℕ → Bool) ∧
    ¬ (Motion.ofFun (shiftTape 1)).reverse.SelfOnlyAt (⊤ : ℕ → Bool) :=
  ⟨(Motion.selfOnlyAt_ofFun_iff _ _).2 rfl, (not_reverse_selfOnlyAt_ofFun_iff rfl).2
    ⟨tapeCons false ⊤, fun h => Bool.noConfusion (congrFun h 0), funext fun n => by
      show tapeCons false ⊤ (1 + n) = true; rw [Nat.add_comm]; rfl⟩⟩

/-- `Statement:` a tape arrives at ⊥ of `ℕ → Bool` under the shift iff it is eventually `false`; both directions
(`eventuallyFalse_eq_iUnion_shift`). -/
theorem arrives_shift_bot_iff (w : ℕ → Bool) :
    (Motion.ofFun (shiftTape 1)).Arrives ⊥ w ↔ w ∈ eventuallyFalse := by
  have h : ∀ k (v : ℕ → Bool), (shiftTape 1)^[k] v = shiftTape k v := fun k => by
    induction k with
    | zero => exact fun v => funext fun n => congrArg v (Nat.zero_add n).symm
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply, ih]
      funext n
      exact congrArg v (by omega)
  rw [Motion.arrives_ofFun_iff, eventuallyFalse_eq_iUnion_shift]
  exact ⟨fun ⟨k, hk⟩ => ⟨_, ⟨k, rfl⟩, (h k w).symm.trans hk⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ => ⟨k, (h k w).trans hk⟩⟩

/-! ### § III. Confirming the all-`false` tape: which positions are read -/

/-- `Statement:` "`false` at every position of `S`" implies "is ⊥ of `ℕ → Bool`" iff `S` is every position. -/
theorem false_on_imp_bot_iff (S : Set ℕ) :
    (∀ w : ℕ → Bool, (∀ n ∈ S, w n = false) → w = ⊥) ↔ S = Set.univ := by
  refine ⟨fun h => Set.eq_univ_of_forall fun m => by_contra fun hm => ?_, fun h w hw =>
    funext fun n => hw n (h ▸ Set.mem_univ n)⟩
  have := congrFun (h (fireAt m) fun n hn => decide_eq_false fun e => hm (e ▸ hn)) m
  simp [fireAt] at this

-- Statement: so no finite set of positions does it. `not_supports_fires_once`
-- (`ZeroParadox/Category/ChoiceSymmetry.lean`) is the form for a `Bool`-valued test and a list.
example (S : Finset ℕ) : ¬ ∀ w : ℕ → Bool, (∀ n ∈ S, w n = false) → w = ⊥ := fun h =>
  Set.infinite_univ ((false_on_imp_bot_iff (S : Set ℕ)).1 h ▸ S.finite_toSet)

-- Statement: the other answer needs one position: a tape that agrees with `w` at one position where `w` is `true` is not
-- ⊥ of `ℕ → Bool`; a tape other than ⊥ has such a position (`exists_startBit_iff`, `ZeroParadox/Information/StartBit.lean`).
example {w v : ℕ → Bool} {n : ℕ} (hw : w n = true) (hv : v n = w n) : v ≠ ⊥ := fun h => by
  rw [h, hw] at hv; exact Bool.noConfusion hv

-- Statement: CONTROL, a known rule in place of reading: a tape known to be constant is settled by position 0.
example {w : ℕ → Bool} (hc : ∀ n, w n = w 0) (h0 : w 0 = false) : w = ⊥ := funext fun n => (hc n).trans h0

-- Statement: CONTROL, two letters are needed: over `Unit` no position has to be read.
example (w v : ℕ → Unit) : w = v := funext fun _ => rfl

/-- `Statement:` "is this tape ⊥ of `ℕ → Bool`?" depends only on the positions in `S` (Mathlib's `DependsOn`) iff `S`
is every position. -/
theorem dependsOn_eq_bot_iff (S : Set ℕ) :
    DependsOn (fun w : ℕ → Bool => w = ⊥) S ↔ S = Set.univ :=
  ⟨fun h => (false_on_imp_bot_iff S).1 fun w hw => (h (x := w) (y := ⊥) hw).mpr rfl,
    fun h => h ▸ dependsOn_univ _⟩

/-- `Statement:` `slotRun w` is carried by one bit: its next value is the present one or the digit just read. -/
theorem slotRun_succ (w : ℕ → Bool) (n : ℕ) : slotRun w (n + 1) = (slotRun w n || w n) := by
  rw [Bool.eq_iff_iff]
  simp only [slotRun, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, e⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact Or.inl ⟨k, hk, e⟩
    · exact Or.inr e
  · rintro (⟨k, hk, e⟩ | e)
    · exact ⟨k, Nat.lt_succ_of_lt hk, e⟩
    · exact ⟨n, Nat.lt_succ_self n, e⟩

/-- `Statement:` that bit is `false` at `n` iff every digit before `n` is `false`. -/
theorem slotRun_eq_false_iff (w : ℕ → Bool) (n : ℕ) : slotRun w n = false ↔ ∀ k < n, w k = false := by
  rw [slotRun, decide_eq_false_iff_not]
  exact ⟨fun h k hk => Bool.eq_false_iff.2 fun e => h ⟨k, hk, e⟩,
    fun h ⟨k, hk, e⟩ => Bool.noConfusion ((h k hk).symm.trans e)⟩

/-- `Statement:` it is `false` at every `n` iff the tape is ⊥ of `ℕ → Bool`. -/
theorem forall_slotRun_eq_false_iff (w : ℕ → Bool) : (∀ n, slotRun w n = false) ↔ w = ⊥ :=
  ⟨fun h => funext fun k => (slotRun_eq_false_iff w (k + 1)).1 (h _) k (Nat.lt_succ_self k),
    fun h n => (slotRun_eq_false_iff w n).2 fun _ _ => h ▸ rfl⟩

-- Statement: `false` at any one `n` does not settle it: the tape `fireAt n` is not ⊥ and reads `false` there.
example (n : ℕ) : fireAt n ≠ ⊥ ∧ slotRun (fireAt n) n = false :=
  ⟨fun h => by simpa [fireAt] using congrFun h n,
    (slotRun_eq_false_iff _ n).2 fun _ hk => decide_eq_false hk.ne⟩
-- Statement: `true` at one `n` does settle the other answer, and stays.
example {w : ℕ → Bool} {n : ℕ} (h : slotRun w n = true) : w ≠ ⊥ ∧ ∀ m, n ≤ m → slotRun w m = true := by
  refine ⟨fun e => Bool.noConfusion (((forall_slotRun_eq_false_iff w).2 e n).symm.trans h), fun m hm => ?_⟩
  induction hm with
  | refl => exact h
  | step _ ih => rw [slotRun_succ, ih]; rfl
-- Statement: CONTROL, one skipped position `m`, read as `false`, can be missed at every `n`.
example (m : ℕ) : fireAt m ≠ ⊥ ∧ ∀ n, slotRun (Function.update (fireAt m) m false) n = false := by
  refine ⟨fun h => by simpa [fireAt] using congrFun h m, (forall_slotRun_eq_false_iff _).2 (funext fun k => ?_)⟩
  by_cases h : k = m <;> simp [fireAt, h]
-- Reading: what has no bound is the positions read; the record carried along them is one bit.

/-! ### § IV. After a map that forgets part of the state -/

section Forget

variable {α γ : Type*}

/-- `Statement:` for the image of a relation under `F` (Mathlib's `Relation.Map`), every step out of `c` stays at `c`
iff every step out of the fibre of `F` over `c` stays in it. A point with no step counts. -/
theorem map_absorbing_iff (R : α → α → Prop) (F : α → γ) (c : γ) :
    (∀ d, Relation.Map R F F c d → d = c) ↔ ∀ x y, R x y → F x = c → F y = c :=
  ⟨fun h x y r e => h _ ⟨x, y, r, e, rfl⟩, fun h _ ⟨x, y, r, e, e'⟩ => e' ▸ h x y r e⟩

-- Statement: against the step: every step into `c` comes from `c` iff every step into the fibre comes from it.
example (R : α → α → Prop) (F : α → γ) (c : γ) :
    (∀ d, Relation.Map R F F d c → d = c) ↔ ∀ x y, R x y → F y = c → F x = c :=
  ⟨fun h x y r e => h _ ⟨x, y, r, rfl, e⟩, fun h _ ⟨x, y, r, e', e⟩ => e' ▸ h x y r e⟩

/-- `Statement:` the die's role after `F`: `c` steps to itself only iff some step stays in the fibre over `c` and
every step out of it does. `quot_selfOnlyAt_mk_iff` (`ZeroParadox/Die.lean`) reads the same at one representative and
needs `StepCompat`, which is dropped here. -/
theorem map_selfOnlyAt_iff (M : Motion α) (F : α → γ) (c : γ) :
    (Motion.ofTotal id (fun _ => rfl) (Relation.Map M.step F F)).SelfOnlyAt c ↔
      (∃ x y, M.step x y ∧ F x = c ∧ F y = c) ∧ ∀ x y, M.step x y → F x = c → F y = c :=
  and_congr Iff.rfl (map_absorbing_iff M.step F c)

-- Statement: `Motion.quot` is the case of a class map, so this applies to it with no compatibility.
example (M : Motion α) (s : Setoid α) :
    M.quot s = Motion.ofTotal id (fun _ => rfl) (Relation.Map M.step (Quotient.mk s) (Quotient.mk s)) := rfl

-- Statement: CONTROL, everything forgotten: under a constant map no step leaves its value, whatever `R` is.
example (R : α → α → Prop) (c : γ) : ∀ d, Relation.Map R (fun _ => c) (fun _ => c) c d → d = c :=
  (map_absorbing_iff R _ c).2 fun _ _ _ _ => rfl
-- Statement: CONTROL, nothing forgotten: the identity map changes no step.
example (R : α → α → Prop) : Relation.Map R id id = R :=
  funext fun a => funext fun b => propext ⟨fun ⟨_, _, r, e, e'⟩ => e ▸ e' ▸ r, fun r => ⟨a, b, r, rfl, rfl⟩⟩

end Forget

/-- `Statement:` on the history tree with a letter `b`, keeping only the contents (`replay`): the empty contents, the
empty word of `List β`, step elsewhere, and are stepped to from elsewhere. -/
theorem replay_empty_leaves_both {β : Type} (b : β) :
    let N := Motion.ofTotal id (fun _ => rfl) (Relation.Map (hist (β ⊕ ℕ)).step replay replay)
    N.LeavesAt ([] : List β) ∧ N.reverse.LeavesAt ([] : List β) :=
  ⟨⟨[b], ⟨[], [Sum.inl b], ⟨_, rfl⟩, rfl, rfl⟩, List.cons_ne_nil _ _⟩,
    ⟨[b], ⟨[Sum.inl b], [Sum.inl b, Sum.inr 0], ⟨_, rfl⟩, rfl, rfl⟩, List.cons_ne_nil _ _⟩⟩

-- Statement: the three amounts kept, on the history tree with a letter. All of the word: no word steps to itself only.
-- The contents alone: the returned word and the start have equal contents (`dp2_tree`), and the role still fails there.
-- Nothing: the one point left steps to itself only.
example : (¬ ∃ w, (hist (Unit ⊕ ℕ)).SelfOnlyAt w) ∧
    ¬ (Motion.ofTotal id (fun _ => rfl)
        (Relation.Map (hist (Unit ⊕ ℕ)).step replay replay)).SelfOnlyAt ([] : List Unit) ∧
    (Motion.ofTotal id (fun _ => rfl)
        (Relation.Map (hist (Unit ⊕ ℕ)).step (fun _ => ()) (fun _ => ()))).SelfOnlyAt () :=
  ⟨hist_quine_role_unoccupied _,
    fun h => let ⟨d, hd, hne⟩ := (replay_empty_leaves_both ()).1; hne (h.2 d hd),
    ⟨[], [Sum.inl ()], ⟨_, rfl⟩, rfl, rfl⟩, fun _ _ => rfl⟩
-- Statement: CONTROL `Empty`: with no letter there is no step, so the one point left has no step to itself, and
-- "no step leaves" holds with nothing to test.
example :
    let N : Motion Unit := (Motion.ofTotal id (fun _ => rfl)
      (Relation.Map (hist Empty).step (fun _ => ()) (fun _ => ())))
    N.NoStepAt () ∧ ¬ N.SelfOnlyAt () :=
  have h : ∀ d, ¬ Relation.Map (hist Empty).step (fun _ => ()) (fun _ => ()) () d :=
    fun _ ⟨_, _, ⟨b, _⟩, _⟩ => b.elim
  ⟨h, fun h' => h _ h'.1⟩

end ZeroParadox.ForgetConfirm

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox.ForgetConfirm
#print axioms reverse_selfOnlyAt_ofFun_iff
#print axioms not_reverse_selfOnlyAt_ofFun_iff
#print axioms shift_bot_selfOnly_not_reverse
#print axioms reverse_shift_step_iff
#print axioms arrives_shift_bot_iff
#print axioms false_on_imp_bot_iff
#print axioms dependsOn_eq_bot_iff
#print axioms slotRun_succ
#print axioms slotRun_eq_false_iff
#print axioms forall_slotRun_eq_false_iff
#print axioms map_absorbing_iff
#print axioms map_selfOnlyAt_iff
#print axioms replay_empty_leaves_both
end PurityCheck
