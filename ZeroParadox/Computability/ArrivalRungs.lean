import ZeroParadox.Die
import ZeroParadox.Category.ExcludedMiddleBridge
import Mathlib.Tactic

/-!
# Run-to-arrival on motions, calibrated against bar induction, the fan theorem and dependent choice

## Engineer's Take

The method and the positioning that we have here are honestly unique right? Surely dedicated point of view like that is got to be able to find something unexpected.

---

## Formal Overview (AI-assisted)

`ArrivesClosure`, the ∀-closure of `Motion.arrives_of_forall_run` (`ZeroParadox/Die.lean`), against
bar induction, the fan theorem and dependent choice; footprints in the PurityCheck section.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ## § I. Choice-driven motions, walks and spreads -/

/-- `Statement:` the length-`n` initial segment of a sequence `a`, as a list. -/
def seqPrefix {β : Type} (a : ℕ → β) : ℕ → List β
  | 0 => []
  | n + 1 => seqPrefix a n ++ [a n]

/-- `Statement:` `seqPrefix a n` has length `n`. -/
theorem seqPrefix_length {β : Type} (a : ℕ → β) (n : ℕ) : (seqPrefix a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqPrefix, ih]

/-- `Statement:` for `k ≤ n`, the first `k` entries of `seqPrefix a n` are `seqPrefix a k`. -/
theorem seqPrefix_take {β : Type} (a : ℕ → β) (n k : ℕ) (hk : k ≤ n) :
    (seqPrefix a n).take k = seqPrefix a k := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp h
      show (seqPrefix a n ++ [a n]).take k = _
      rw [List.take_append_of_le_length (by rw [seqPrefix_length]; exact hk'), ih hk']
    · have : k = n + 1 := Nat.le_antisymm hk h
      subst this
      rw [List.take_of_length_le (by rw [seqPrefix_length])]

/-- `Statement:` the motion whose steps from `a` are exactly the values `next a k`. -/
def choiceMotion {α β : Type} (next : α → β → α) : Motion α :=
  Motion.ofTotal id (fun _ => rfl) (fun a b => ∃ k, next a k = b)

/-- `Statement:` run-to-arrival for every motion whose steps are indexed by `β`: if every run from
`x` visits `y`, then `x` arrives at `y`. -/
def ArrivesOver (β : Type) : Prop :=
  ∀ (α : Type) [DecidableEq α] (next : α → β → α) (y x : α),
    (∀ s : ℕ → α, (choiceMotion next).IsRun s → s 0 = x → ∃ n, s n = y) →
      (choiceMotion next).Arrives y x

/-- `Statement:` decidable bar induction on `β`-sequences: a decidable bar `B` met by every sequence,
contained in a predicate `Q` that holds at `u` whenever it holds at every one-letter extension,
puts the empty node in `Q`. -/
def BarInduction (β : Type) : Prop :=
  ∀ (B : List β → Bool) (Q : List β → Prop),
    (∀ a : ℕ → β, ∃ n, B (seqPrefix a n) = true) →
    (∀ u, B u = true → Q u) →
    (∀ u, (∀ k, Q (u ++ [k])) → Q u) →
    Q []

/-- `Statement:` walk the letters of `u` from `x` through `next`, frozen once at `y`. -/
def choiceWalk {α β : Type} [DecidableEq α] (next : α → β → α) (y x : α) (u : List β) : α :=
  u.foldl (fun a k => if a = y then y else next a k) x

/-- `Statement:` one more letter moves the walk by `next`, unless it is already at `y`. -/
theorem choiceWalk_snoc {α β : Type} [DecidableEq α] (next : α → β → α) (y x : α) (u : List β)
    (k : β) : choiceWalk next y x (u ++ [k]) =
      if choiceWalk next y x u = y then y else next (choiceWalk next y x u) k := by
  unfold choiceWalk; rw [List.foldl_append]; rfl

/-- `Statement:` once at `y`, the walk stays at `y`. -/
theorem choiceWalk_frozen {α β : Type} [DecidableEq α] (next : α → β → α) (y x : α)
    (u : List β) (hu : choiceWalk next y x u = y) :
    ∀ w : List β, choiceWalk next y x (u ++ w) = y := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simpa using hu
  | append_singleton w k ih =>
    rw [← List.append_assoc, choiceWalk_snoc, ite_eq_left ih]

/-- `Statement:` the run from `x` driven by the letter sequence `a`. -/
def choiceRun {α β : Type} (next : α → β → α) (x : α) (a : ℕ → β) : ℕ → α
  | 0 => x
  | n + 1 => next (choiceRun next x a n) (a n)

/-- `Statement:` along `a`, the walk is at `y` or equals the driven run. -/
theorem choiceWalk_tracks {α β : Type} [DecidableEq α] (next : α → β → α) (y x : α)
    (a : ℕ → β) : ∀ m, choiceWalk next y x (seqPrefix a m) = y ∨
      choiceWalk next y x (seqPrefix a m) = choiceRun next x a m := by
  intro m
  induction m with
  | zero => right; rfl
  | succ m ih =>
    show choiceWalk next y x (seqPrefix a m ++ [a m]) = y ∨
      choiceWalk next y x (seqPrefix a m ++ [a m]) = _
    rw [choiceWalk_snoc]
    rcases ih with h | h
    · left; rw [ite_eq_left h]
    · by_cases hy : choiceWalk next y x (seqPrefix a m) = y
      · left; rw [ite_eq_left hy]
      · right; rw [ite_eq_right hy, h]; rfl

/-- `Statement:` the spread of a bar `B`: an unbarred node steps to each one-letter extension, a
barred node and the adjoined point `none` step to `none`. -/
def spreadNext {β : Type} (B : List β → Bool) : Option (List β) → β → Option (List β)
  | some u, k => if B u = true then none else some (u ++ [k])
  | none, _ => none

/-- `Statement:` the letter a run of the spread adds at stage `n` (`d` off the spread). -/
def runLetter {β : Type} (d : β) (s : ℕ → Option (List β)) (n : ℕ) : β :=
  match s (n + 1) with
  | some v => v.getLast?.getD d
  | none => d

/-- `Statement:` a run of the spread from the empty node has entered `none` or is at the prefix of
its own letters. -/
theorem spread_run_tracks {β : Type} (d : β) (B : List β → Bool) (s : ℕ → Option (List β))
    (hs : (choiceMotion (spreadNext B)).IsRun s) (h0 : s 0 = some []) :
    ∀ m, (∃ j, s j = none) ∨ s m = some (seqPrefix (runLetter d s) m) := by
  intro m
  induction m with
  | zero => right; exact h0
  | succ m ih =>
    rcases ih with h | h
    · left; exact h
    · obtain ⟨k, hk⟩ := hs m
      rw [h] at hk
      cases hsm : s (m + 1) with
      | none => left; exact ⟨m + 1, hsm⟩
      | some v =>
        right
        rw [hsm] at hk
        by_cases hb : B (seqPrefix (runLetter d s) m) = true
        · simp [spreadNext, hb] at hk
        · simp only [spreadNext, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
          have hl : runLetter d s m = k := by
            unfold runLetter; rw [hsm, ← hk]; simp
          show some v = some (seqPrefix (runLetter d s) m ++ [runLetter d s m])
          rw [hl, hk]

set_option linter.unusedDecidableInType false in
/-- `Statement:` run-to-arrival over `β`-indexed steps gives decidable bar induction on `β`. -/
theorem barInduction_of_arrivesOver {β : Type} [DecidableEq β] (d : β) (hE : ArrivesOver β) :
    BarInduction β := by
  intro B Q hbar hBQ hind
  have hruns : ∀ s : ℕ → Option (List β), (choiceMotion (spreadNext B)).IsRun s →
      s 0 = some [] → ∃ n, s n = none := by
    intro s hs h0
    obtain ⟨n, hn⟩ := hbar (runLetter d s)
    rcases spread_run_tracks d B s hs h0 n with h | h
    · exact h
    · refine ⟨n + 1, ?_⟩
      obtain ⟨k, hk⟩ := hs n
      rw [h] at hk
      simp [spreadNext, hn] at hk
      exact hk.symm
  have harr := hE (Option (List β)) (spreadNext B) none (some []) hruns
  have key : ∀ a, (choiceMotion (spreadNext B)).Arrives none a → ∀ u, a = some u → Q u := by
    intro a ha
    induction ha with
    | here => intro u h; cases h
    | @next x _ hall ih =>
      intro u hx
      subst hx
      cases hb : B u with
      | true => exact hBQ u hb
      | false =>
        exact hind u fun k => ih (some (u ++ [k])) ⟨k, by simp [spreadNext, hb]⟩ (u ++ [k]) rfl
  exact key _ harr [] rfl

/-- `Statement:` decidable bar induction on `β` gives run-to-arrival over `β`-indexed steps. -/
theorem arrivesOver_of_barInduction {β : Type} (d : β) (hB : BarInduction β) : ArrivesOver β := by
  intro α _ next y x h
  have hbar : ∀ a : ℕ → β, ∃ n, decide (choiceWalk next y x (seqPrefix a n) = y) = true := by
    intro a
    obtain ⟨n, hn⟩ := h (choiceRun next x a) (fun n => ⟨a n, rfl⟩) rfl
    refine ⟨n, ?_⟩
    rcases choiceWalk_tracks next y x a n with h' | h'
    · exact decide_eq_true h'
    · exact decide_eq_true (h'.trans hn)
  have hBQ : ∀ u, decide (choiceWalk next y x u = y) = true →
      (choiceMotion next).Arrives y (choiceWalk next y x u) := by
    intro u hu
    rw [of_decide_eq_true hu]
    exact Motion.Arrives.here
  have hind : ∀ u, (∀ k, (choiceMotion next).Arrives y (choiceWalk next y x (u ++ [k]))) →
      (choiceMotion next).Arrives y (choiceWalk next y x u) := by
    intro u hk
    by_cases hy : choiceWalk next y x u = y
    · rw [hy]; exact Motion.Arrives.here
    · refine Motion.Arrives.next ⟨next (choiceWalk next y x u) d, d, rfl⟩ ?_
      rintro b ⟨k, rfl⟩
      have := hk k
      rw [choiceWalk_snoc, ite_eq_right hy] at this
      exact this
  exact hB (fun u => decide (choiceWalk next y x u = y))
    (fun u => (choiceMotion next).Arrives y (choiceWalk next y x u)) hbar hBQ hind

/-! ## § II. Countable branching: decidable bar induction -/

/-- `Statement:` the ∀-closure of `Motion.arrives_of_forall_run`, over every motion on every type
with decidable equality. -/
def ArrivesClosure : Prop :=
  ∀ (α : Type) [DecidableEq α] (M : Motion α) (y : α),
    (∀ a, a ≠ y → ∃ b, M.step a b) → ∀ x : α,
      (∀ s : ℕ → α, M.IsRun s → s 0 = x → ∃ n, s n = y) → M.Arrives y x

/-- `Statement:` decidable bar induction on the Baire spread, finite lists of naturals. -/
def BID : Prop := BarInduction ℕ

/-- `Statement:` run-to-arrival on motions whose steps from `a` are the values of `next a : ℕ → α`. -/
def ArrivesEnum : Prop := ArrivesOver ℕ

/-- `Statement:` the closure restricts to the enumerated motions. -/
theorem arrivesEnum_of_arrivesClosure (hC : ArrivesClosure) : ArrivesEnum := by
  intro α _ next y x h
  exact hC α (choiceMotion next) y (fun a _ => ⟨next a 0, 0, rfl⟩) x h

/-- `Statement:` decidable bar induction is run-to-arrival on enumerated motions. -/
theorem bid_iff_arrivesEnum : BID ↔ ArrivesEnum :=
  ⟨arrivesOver_of_barInduction 0, barInduction_of_arrivesOver 0⟩

/-- `Statement:` the closure gives decidable bar induction. -/
theorem bid_of_arrivesClosure (hC : ArrivesClosure) : BID :=
  bid_iff_arrivesEnum.2 (arrivesEnum_of_arrivesClosure hC)

-- Statement: non-vacuity: `Motion.arrives_of_forall_run` supplies the closure.
example : ArrivesClosure := fun _ _ _ _ hprog _ h => Motion.arrives_of_forall_run hprog h
-- Reading (cited, not claimed): Capretta and Uustalu, "A Coalgebraic View of Bar Recursion and Bar
-- Induction", FoSSaCS 2016, LNCS 9634, pp. 91-106, doi 10.1007/978-3-662-49630-5_6: Thm 3, their
-- barred-coalgebra principle implies Brouwer's decidable bar induction; Thm 4, decidable bar
-- induction implies it for the functor `1 + (ℕ → X)`. `bid_iff_arrivesEnum` is their Thms 3 and 4
-- restated for `Motion`; their fan case is treated in prose only.

/-! ## § III. Binary branching: the decidable fan theorem -/

/-- `Statement:` the decidable fan theorem: a decidable bar on Cantor space is met below one bound. -/
def FTD : Prop :=
  ∀ B : List Bool → Bool, (∀ a : ℕ → Bool, ∃ n, B (seqPrefix a n) = true) →
    ∃ N, ∀ a : ℕ → Bool, ∃ n ≤ N, B (seqPrefix a n) = true

/-- `Statement:` run-to-arrival restricted to motions with two steps `next a false`, `next a true`. -/
def ArrivesBin : Prop := ArrivesOver Bool

/-- `Statement:` the sequence extending a finite list by `false`. -/
def listExtend (u : List Bool) : ℕ → Bool := fun i => u.getD i false

/-- `Statement:` up to its length, the prefixes of `listExtend u` are the initial segments of `u`. -/
theorem seqPrefix_listExtend (u : List Bool) :
    ∀ n, n ≤ u.length → seqPrefix (listExtend u) n = u.take n
  | 0, _ => rfl
  | n + 1, h => by
    have hn : n < u.length := h
    show seqPrefix (listExtend u) n ++ [listExtend u n] = u.take (n + 1)
    rw [seqPrefix_listExtend u n (Nat.le_of_lt hn), List.take_add_one, List.getElem?_eq_getElem hn]
    simp only [listExtend, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
      Option.getD_some]
    rfl

/-- `Statement:` the decidable fan theorem gives run-to-arrival on binary motions. -/
theorem arrivesBin_of_ftd (hF : FTD) : ArrivesBin := by
  intro α _ next y x h
  let B : List Bool → Bool := fun u => decide (choiceWalk next y x u = y)
  have hbar : ∀ a : ℕ → Bool, ∃ n, B (seqPrefix a n) = true := by
    intro a
    obtain ⟨n, hn⟩ := h (choiceRun next x a) (fun n => ⟨a n, rfl⟩) rfl
    refine ⟨n, ?_⟩
    rcases choiceWalk_tracks next y x a n with h' | h'
    · exact decide_eq_true h'
    · exact decide_eq_true (h'.trans hn)
  obtain ⟨N, hN⟩ := hF B hbar
  have hlen : ∀ u : List Bool, u.length = N → choiceWalk next y x u = y := by
    intro u hu
    obtain ⟨n, hnN, hn⟩ := hN (listExtend u)
    have hpre : seqPrefix (listExtend u) n = u.take n :=
      seqPrefix_listExtend u n (by rw [hu]; exact hnN)
    have hy : choiceWalk next y x (u.take n) = y := by
      rw [← hpre]; exact of_decide_eq_true hn
    have := choiceWalk_frozen next y x (u.take n) hy (u.drop n)
    rwa [List.take_append_drop] at this
  have hdown : ∀ m, ∀ u : List Bool, u.length + m = N →
      (choiceMotion next).Arrives y (choiceWalk next y x u) := by
    intro m
    induction m with
    | zero => intro u hu; rw [hlen u hu]; exact Motion.Arrives.here
    | succ m ih =>
      intro u hu
      by_cases hy : choiceWalk next y x u = y
      · rw [hy]; exact Motion.Arrives.here
      · refine Motion.Arrives.next ⟨next (choiceWalk next y x u) false, false, rfl⟩ ?_
        rintro b ⟨k, rfl⟩
        have := ih (u ++ [k]) (by
          rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 m]
          exact hu)
        rw [choiceWalk_snoc, ite_eq_right hy] at this
        exact this
  exact hdown N [] (Nat.zero_add N)

/-- `Statement:` decidable bar induction on Cantor space gives the decidable fan theorem. -/
theorem ftd_of_barInduction_bool (hB : BarInduction Bool) : FTD := by
  intro B hbar
  let Q : List Bool → Prop := fun u =>
    ∃ N, ∀ w : List Bool, N ≤ w.length → ∃ k ≤ w.length, B (u ++ w.take k) = true
  have hQ : Q [] := by
    refine hB B Q hbar ?_ ?_
    · intro u hu
      exact ⟨0, fun w _ => ⟨0, Nat.zero_le _, by
        show B (u ++ []) = true; rw [List.append_nil]; exact hu⟩⟩
    · intro u hk
      obtain ⟨N0, h0⟩ := hk false
      obtain ⟨N1, h1⟩ := hk true
      refine ⟨max N0 N1 + 1, fun w hw => ?_⟩
      cases w with
      | nil => exact absurd hw (Nat.not_succ_le_zero _)
      | cons b w' =>
        have hw' : max N0 N1 ≤ w'.length := Nat.le_of_succ_le_succ hw
        have hb : ∃ k ≤ w'.length, B (u ++ [b] ++ w'.take k) = true := by
          cases b
          · exact h0 w' (Nat.le_trans (Nat.le_max_left _ _) hw')
          · exact h1 w' (Nat.le_trans (Nat.le_max_right _ _) hw')
        obtain ⟨k, hk, hBk⟩ := hb
        refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
        rw [List.append_assoc] at hBk
        exact hBk
  obtain ⟨N, hN⟩ := hQ
  refine ⟨N, fun a => ?_⟩
  obtain ⟨k, hk, hBk⟩ := hN (seqPrefix a N) (by rw [seqPrefix_length])
  rw [seqPrefix_length] at hk
  refine ⟨k, hk, ?_⟩
  rw [← seqPrefix_take a N k hk]
  rw [List.nil_append] at hBk
  exact hBk

/-- `Statement:` the decidable fan theorem is run-to-arrival on binary motions. -/
theorem ftd_iff_arrivesBin : FTD ↔ ArrivesBin :=
  ⟨arrivesBin_of_ftd, fun h => ftd_of_barInduction_bool (barInduction_of_arrivesOver false h)⟩

/-- `Statement:` reading letter `0` as `true` and every other letter as `false` presents a binary
motion as an enumerated one. -/
theorem choiceMotion_enum_eq_bin {α : Type} (next : α → Bool → α) :
    choiceMotion (fun a (k : ℕ) => next a (k == 0)) = choiceMotion next := by
  unfold choiceMotion
  congr
  funext a b
  apply propext
  constructor
  · rintro ⟨k, hk⟩; exact ⟨_, hk⟩
  · rintro ⟨c, hc⟩
    cases c
    · exact ⟨1, hc⟩
    · exact ⟨0, hc⟩

/-- `Statement:` run-to-arrival on enumerated motions gives it on binary motions. -/
theorem arrivesBin_of_arrivesEnum (hE : ArrivesEnum) : ArrivesBin := by
  intro α _ next y x h
  rw [← choiceMotion_enum_eq_bin next]
  exact hE α _ y x (by rw [choiceMotion_enum_eq_bin next]; exact h)

/-- `Statement:` the decidable fan theorem is decidable bar induction on Cantor space. -/
theorem ftd_iff_barInduction_bool : FTD ↔ BarInduction Bool :=
  ⟨fun h => barInduction_of_arrivesOver false (arrivesBin_of_ftd h), ftd_of_barInduction_bool⟩

/-! ## § IV. The full closure against dependent choice -/

/-- `Statement:` dependent choice on types with decidable equality: a total relation has an
`R`-chain from every point. -/
def DCDecEq : Prop :=
  ∀ (α : Type) [DecidableEq α] (R : α → α → Prop), (∀ a, ∃ b, R a b) →
    ∀ x : α, ∃ s : ℕ → α, s 0 = x ∧ ∀ n, R (s n) (s (n + 1))

/-- `Statement:` the step relation `R` on `α`, lifted to `Option α` with `none` never entered. -/
def optionLiftStep {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | some a, some b => R a b
  | _, _ => False

/-- `Statement:` the motion on `Option α` stepping by `optionLiftStep R`. -/
def optionLiftMotion {α : Type} (R : α → α → Prop) : Motion (Option α) :=
  Motion.ofTotal id (fun _ => rfl) (optionLiftStep R)

/-- `Statement:` in `optionLiftMotion R`, no path of steps leads from `some x` to `none`. -/
theorem optionLift_not_reach_none {α : Type} (R : α → α → Prop) (x : α) :
    ¬ Relation.ReflTransGen (optionLiftMotion R).step (some x) none := by
  intro h
  have key : ∀ b, Relation.ReflTransGen (optionLiftMotion R).step (some x) b →
      b.isSome = true := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail b c _ hbc ih =>
      cases b with
      | none => exact absurd ih Bool.false_ne_true
      | some b' =>
        cases c with
        | none => exact (hbc : False).elim
        | some _ => rfl
  exact Bool.false_ne_true (key none h)

set_option linter.unusedDecidableInType false in
/-- `Statement:` the closure gives the double negation of dependent choice on types with decidable
equality. -/
theorem nnDC_of_arrivesClosure (hC : ArrivesClosure) (α : Type) [DecidableEq α]
    (R : α → α → Prop) (htot : ∀ a, ∃ b, R a b) (x : α) :
    ¬¬ ∃ s : ℕ → α, s 0 = x ∧ ∀ n, R (s n) (s (n + 1)) := by
  intro hno
  have hprog : ∀ a : Option α, a ≠ none → ∃ b, (optionLiftMotion R).step a b := by
    intro a ha
    cases a with
    | none => exact absurd rfl ha
    | some a' =>
      obtain ⟨b, hb⟩ := htot a'
      exact ⟨some b, hb⟩
  have hruns : ∀ s : ℕ → Option α, (optionLiftMotion R).IsRun s → s 0 = some x →
      ∃ n, s n = none := by
    intro s hs h0
    exfalso
    apply hno
    refine ⟨fun n => (s n).getD x, by show (s 0).getD x = x; rw [h0]; rfl, fun n => ?_⟩
    show R ((s n).getD x) ((s (n + 1)).getD x)
    have hstep : optionLiftStep R (s n) (s (n + 1)) := hs n
    revert hstep
    cases s n <;> cases s (n + 1) <;> intro hstep
    · exact hstep.elim
    · exact hstep.elim
    · exact hstep.elim
    · exact hstep
  have harr := hC (Option α) (optionLiftMotion R) none hprog (some x) hruns
  exact optionLift_not_reach_none R x (Motion.reflTransGen_of_arrives harr)

/-- `Statement:` under excluded middle, the closure gives dependent choice on types with decidable
equality. -/
theorem dc_of_arrivesClosure_of_em (hEM : ExcludedMiddle) (hC : ArrivesClosure) : DCDecEq := by
  intro α _ R htot x
  rcases hEM (∃ s : ℕ → α, s 0 = x ∧ ∀ n, R (s n) (s (n + 1))) with h | h
  · exact h
  · exact absurd h (nnDC_of_arrivesClosure hC α R htot x)

/-- `Statement:` under excluded middle, dependent choice on types with decidable equality gives the
closure. -/
theorem arrivesClosure_of_dc_of_em (hEM : ExcludedMiddle) (hDC : DCDecEq) : ArrivesClosure := by
  intro α _ M y hprog x h
  apply Motion.arrives_of_acc hprog
  let r : α → α → Prop := fun b a => a ≠ y ∧ M.step a b
  show Acc r x
  rcases hEM (Acc r x) with hx | hx
  · exact hx
  · exfalso
    have hdesc : ∀ a : {a : α // ¬ Acc r a}, ∃ b : {a : α // ¬ Acc r a}, r b.1 a.1 := by
      intro a
      rcases hEM (∃ b : {a : α // ¬ Acc r a}, r b.1 a.1) with hb | hb
      · exact hb
      · exfalso
        apply a.2
        refine Acc.intro _ fun b hba => ?_
        rcases hEM (Acc r b) with hab | hab
        · exact hab
        · exact absurd ⟨⟨b, hab⟩, hba⟩ hb
    obtain ⟨s, hs0, hs⟩ := hDC {a : α // ¬ Acc r a} (fun a b => r b.1 a.1) hdesc ⟨x, hx⟩
    obtain ⟨n, hn⟩ := h (fun n => (s n).1) (fun n => (hs n).2) (by simp [hs0])
    exact (hs n).1 hn

/-- `Statement:` under excluded middle, the closure is dependent choice on types with decidable
equality. -/
theorem arrivesClosure_iff_dc_of_em (hEM : ExcludedMiddle) : ArrivesClosure ↔ DCDecEq :=
  ⟨dc_of_arrivesClosure_of_em hEM, arrivesClosure_of_dc_of_em hEM⟩

end ZeroParadox

section PurityCheck
open ZeroParadox

-- § I. `ArrivesOver` and `BarInduction` are printed as their own statement controls.
#print axioms seqPrefix
#print axioms seqPrefix_length
#print axioms seqPrefix_take
#print axioms choiceMotion
#print axioms ArrivesOver
#print axioms BarInduction
#print axioms choiceWalk
#print axioms choiceRun
#print axioms spreadNext
#print axioms runLetter
#print axioms choiceWalk_snoc
#print axioms choiceWalk_frozen
#print axioms choiceWalk_tracks
#print axioms spread_run_tracks
#print axioms barInduction_of_arrivesOver
#print axioms arrivesOver_of_barInduction
-- § II.
#print axioms ArrivesClosure
#print axioms BID
#print axioms ArrivesEnum
#print axioms arrivesEnum_of_arrivesClosure
#print axioms bid_iff_arrivesEnum
#print axioms bid_of_arrivesClosure
-- § III.
#print axioms FTD
#print axioms ArrivesBin
#print axioms listExtend
#print axioms seqPrefix_listExtend
#print axioms arrivesBin_of_ftd
#print axioms ftd_of_barInduction_bool
#print axioms ftd_iff_arrivesBin
#print axioms choiceMotion_enum_eq_bin
#print axioms arrivesBin_of_arrivesEnum
#print axioms ftd_iff_barInduction_bool
-- § IV.
#print axioms DCDecEq
#print axioms optionLiftStep
#print axioms optionLiftMotion
#print axioms optionLift_not_reach_none
#print axioms nnDC_of_arrivesClosure
#print axioms dc_of_arrivesClosure_of_em
#print axioms arrivesClosure_of_dc_of_em
#print axioms arrivesClosure_iff_dc_of_em

end PurityCheck
