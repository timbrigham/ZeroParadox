-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the history tree, words in the prefix order with one-letter extension as the step; no word steps only to itself; given a letter, length carries it onto ℕ with successor and the constant map onto the one-point loop; meets are longest common prefixes, incomparable words have no upper bound. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Die
import ZeroParadox.Settheory.Wall
import Mathlib.Tactic

/-!
# The history tree: its collapse, given a letter, to the one-point loop, and meets in the prefix order

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`hist β`: words over `β`, OVER the one-letter extension, the empty word ⊥ of the prefix order; maps,
controls, meets, closure (§ I–X); idempotents, two maps of motions, fan-in (§ XI–XIII). Prior art,
directions and fences: `ZeroParadox/Order/HistoryTree.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.HistoryTree

open ZeroParadox

/-! ### § I. The history tree, and `List.length` onto ℕ with successor -/

/-- `Statement:` the motion on `List β` with identity UP and OVER `w ⟶ w ++ [b]`, `b : β`. -/
def hist (β : Type) : Motion (List β) :=
  Motion.ofTotal id (fun _ => rfl) (fun w v => ∃ b, v = w ++ [b])

/-- `Statement:` a step of `hist β` adds one to the length. -/
theorem hist_step_length {β : Type} {w v : List β} (h : (hist β).step w v) :
    v.length = w.length + 1 := by
  obtain ⟨b, rfl⟩ := h; simp

/-- `Statement:` given a letter `b : β`, `List.length` carries steps of `hist β` to steps of
`Motion.ofFun Nat.succ` and has the back clause (`Motion.StepBack`). -/
theorem hist_length_bisim {β : Type} (b : β) :
    (∀ w v, (hist β).step w v → (Motion.ofFun Nat.succ).step w.length v.length) ∧
      Motion.StepBack (hist β) (Motion.ofFun Nat.succ) List.length :=
  ⟨fun _ _ h => hist_step_length h, fun w c hc => ⟨w ++ [b], ⟨b, rfl⟩, by
    have hc' : c = w.length + 1 := hc
    simp [hc']⟩⟩

-- Statement: so words of equal length are related by a bisimulation of `hist β` with itself
-- (`Motion.isBisim_ker`).
example {β : Type} (b : β) :
    Motion.IsBisim (hist β) (hist β) (fun w w' => w.length = w'.length) :=
  Motion.isBisim_ker (hist_length_bisim b).1 (hist_length_bisim b).2 (fun _ => rfl)

/-- `Statement:` on `List Unit`, `List.length` is a bijection onto `ℕ`. -/
theorem hist_unit_length_bij : Function.Bijective (List.length : List Unit → ℕ) := by
  refine ⟨fun a b h => ?_, fun n => ⟨List.replicate n (), by simp⟩⟩
  apply List.ext_get h
  intro _ _ _; rfl

/-- `Statement:` in `hist Unit`, `w` steps to `v` iff `v` is one longer than `w`; both directions. -/
theorem hist_unit_step_iff (w v : List Unit) :
    (hist Unit).step w v ↔ v.length = w.length + 1 := by
  refine ⟨hist_step_length, fun h => ⟨(), ?_⟩⟩
  apply hist_unit_length_bij.1; simpa using h

-- Statement: on `List Unit`, `List.length` is a strict map of motions from
-- `Motion.ofFun (· ++ [()])` to `Motion.ofFun Nat.succ` (`Motion.semiconj_iff_exists_hom`).
example : ∃ φ : Motion.Hom (Motion.ofFun (fun w : List Unit => w ++ [()])) (Motion.ofFun Nat.succ),
    φ.toFun = List.length :=
  (Motion.semiconj_iff_exists_hom _ _ _).1 (fun w => by simp)

/-- `Statement:` no point of `Motion.ofFun Nat.succ` steps to itself only. -/
theorem succ_no_quine : ¬ ∃ n : ℕ, (Motion.ofFun Nat.succ).SelfOnlyAt n :=
  fun ⟨n, h⟩ => Nat.succ_ne_self n ((Motion.selfOnlyAt_ofFun_iff _ _).1 h)
-- Reading: forgetting the letters of a history (`hist_length_bisim`) leaves its length, ℕ with
--   successor, where no point steps to itself only; the one-point loop of § III needs the length
--   forgotten as well.

/-! ### § II. No word steps only to itself -/

/-- `Statement:` no word of `hist β` steps to itself. -/
theorem hist_no_selfloop {β : Type} (w : List β) : ¬ (hist β).step w w := fun h => by
  have := hist_step_length h; omega

/-- `Statement:` no word of `hist β` steps to itself and to nothing else. -/
theorem hist_quine_role_unoccupied (β : Type) : ¬ ∃ w, (hist β).SelfOnlyAt w :=
  fun ⟨w, h⟩ => hist_no_selfloop w h.1

/-- `Statement:` the step relation of `hist β` is well-founded (by length). -/
theorem hist_reverse_wf (β : Type) : WellFounded (hist β).step :=
  Subrelation.wf (r := InvImage (· < ·) (List.length (α := β)))
    (fun {a b} (h : (hist β).step a b) => show a.length < b.length by
      rw [hist_step_length h]; omega) (InvImage.wf _ Nat.lt_wfRel.wf)

-- Statement: `hist_no_selfloop` again, through `wf_no_selfloop` (`ZeroParadox/Settheory/Wall.lean`).
example (β : Type) (w : List β) : ¬ (hist β).step w w := wf_no_selfloop (hist_reverse_wf β) w

/-! ### § III. The collapse onto the one-point loop -/

/-- `Statement:` the one-point loop, `Motion.ofFun id` on `PUnit`. -/
def pointLoop : Motion PUnit.{1} := Motion.ofFun id

/-- `Statement:` the one-point motion with identity UP and no step. -/
def pointHalt : Motion PUnit.{1} := Motion.ofTotal id (fun _ => rfl) (fun _ _ => False)

/-- `Statement:` the point of `pointLoop` steps to itself only. -/
theorem pointLoop_selfOnly : pointLoop.SelfOnlyAt PUnit.unit :=
  (Motion.selfOnlyAt_ofFun_iff _ _).2 rfl

/-- `Statement:` given a letter `b : β`, the constant map `List β → PUnit` carries steps of `hist β`
to steps of `pointLoop` and has the back clause (`Motion.StepBack`). -/
theorem hist_collapse_bisim {β : Type} (b : β) :
    (∀ w v, (hist β).step w v → pointLoop.step PUnit.unit PUnit.unit) ∧
      Motion.StepBack (hist β) pointLoop (fun _ => PUnit.unit) :=
  ⟨fun _ _ _ => rfl, fun w _ _ => ⟨w ++ [b], ⟨b, rfl⟩, rfl⟩⟩

/-- `Statement:` the relation relating every two words is a bisimulation of `hist β` with itself
(`Motion.isBisim_iff`). -/
theorem hist_total_bisim {β : Type} :
    Motion.IsBisim (hist β) (hist β) (fun _ _ => True) := by
  rw [Motion.isBisim_iff]
  intro a a' _
  refine ⟨Iff.rfl, fun _ _ => trivial, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact ⟨a' ++ [b], ⟨b, rfl⟩, trivial⟩
  · rintro _ ⟨b, rfl⟩; exact ⟨a ++ [b], ⟨b, rfl⟩, trivial⟩

/-- `Statement:` no word of `hist β` steps to itself only, and the point of `pointLoop` does. -/
theorem collapse_creates_role (β : Type) :
    (¬ ∃ w, (hist β).SelfOnlyAt w) ∧ pointLoop.SelfOnlyAt PUnit.unit :=
  ⟨hist_quine_role_unoccupied β, pointLoop_selfOnly⟩

-- Statement: the constant map of `hist_collapse_bisim` is not one-to-one on `List Unit`, the
-- hypothesis under which `Motion.LaxHom.selfOnlyAt_of_image` reflects the role backwards.
example : ¬ Function.Injective (fun _ : List Unit => PUnit.unit.{1}) :=
  fun h => absurd (h (a₁ := []) (a₂ := [()]) rfl) (by simp)

-- Statement: on `List Unit` the constant map is also a strict map of motions from
-- `Motion.ofFun (· ++ [()])` to `pointLoop` (`Motion.semiconj_iff_exists_hom`).
example : ∃ φ : Motion.Hom (Motion.ofFun (fun w : List Unit => w ++ [()])) pointLoop,
    φ.toFun = fun _ => PUnit.unit :=
  (Motion.semiconj_iff_exists_hom _ _ _).1 (fun _ => rfl)

-- Statement: CONTROL `Empty`: the empty word of `hist Empty` has no step.
example : (hist Empty).NoStepAt [] := fun _ ⟨b, _⟩ => b.elim

/-- `Statement:` CONTROL `Empty`: the constant map has the back clause onto `pointHalt`, and not onto
`pointLoop`. -/
theorem hist_empty_collapse :
    Motion.StepBack (hist Empty) pointHalt (fun _ => PUnit.unit) ∧
      ¬ Motion.StepBack (hist Empty) pointLoop (fun _ => PUnit.unit) :=
  ⟨fun _ _ h => h.elim, fun h => by obtain ⟨_, ⟨b, _⟩, _⟩ := h [] PUnit.unit rfl; exact b.elim⟩

/-! ### § IV. Where one letter is singled out: single-valuedness -/

/-- `Statement:` the step of `hist β` is single-valued iff `β` is a subsingleton; both directions. -/
theorem hist_functional_iff (β : Type) :
    (∀ w v v', (hist β).step w v → (hist β).step w v' → v = v') ↔ Subsingleton β := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have := h [] [a] [b] ⟨a, rfl⟩ ⟨b, rfl⟩
    simpa using this
  · rintro hs w v v' ⟨b, rfl⟩ ⟨b', rfl⟩
    rw [Subsingleton.elim b b']

/-- `Statement:` `hist Unit` and `Motion.ofFun (· ++ [()])` have the same step relation. -/
theorem hist_unit_eq_ofFun (w v : List Unit) :
    (hist Unit).step w v ↔ (Motion.ofFun (fun w => w ++ [()])).step w v :=
  ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

-- Statement: CONTROL `Bool`: the step of `hist Bool` is not single-valued.
example : ¬ ∀ w v v', (hist Bool).step w v → (hist Bool).step w v' → v = v' := by
  rw [hist_functional_iff]; intro h; exact absurd (Subsingleton.elim true false) (by decide)
-- Reading: as relations, every inhabited alphabet collapses onto the same loop
--   (`hist_collapse_bisim`); one letter is singled out only once the step is a function.

/-! ### § V. Controls on the carrier `List Unit` -/

-- Statement: CONTROL, with the always-true relation as OVER, `[]` steps to itself and not only to
-- itself.
example : (Motion.ofTotal (id : List Unit → _) (fun _ => rfl) (fun _ _ => True)).step [] [] ∧
    ¬ (Motion.ofTotal (id : List Unit → _) (fun _ => rfl) (fun _ _ => True)).SelfOnlyAt [] :=
  ⟨trivial, fun h => by have := h.2 [()] trivial; simp at this⟩

-- Statement: CONTROL, with the constant map `_ ↦ []` as OVER, `[]` steps to itself only.
example {β : Type} : (Motion.ofFun (fun _ : List β => ([] : List β))).SelfOnlyAt [] :=
  (Motion.selfOnlyAt_ofFun_iff _ _).2 rfl

-- Statement: CONTROL, and the constant map `_ ↦ []` does not carry steps of `hist Unit` to steps.
example : ¬ ∀ w v : List Unit, (hist Unit).step w v → (hist Unit).step [] [] :=
  fun h => hist_no_selfloop [] (h [] [()] ⟨(), rfl⟩)

/-! ### § VI. An edge that returns an earlier readout -/

/-- `Statement:` the contents after a list of events: `Sum.inl b` appends `b`, `Sum.inr k` keeps the
first `k` letters. -/
def replay {β : Type} (xs : List (β ⊕ ℕ)) : List β :=
  xs.foldl (fun acc e => Sum.elim (fun b => acc ++ [b]) (fun k => acc.take k) e) []

/-- `Statement:` appending the event `Sum.inr k` to `w` gives a word equal to no prefix of `w`. -/
theorem restore_edge_new {β : Type} (w : List (β ⊕ ℕ)) (k : ℕ) {u : List (β ⊕ ℕ)}
    (hu : u <+: w) : w ++ [Sum.inr k] ≠ u := by
  intro h
  have := hu.length_le; rw [← h] at this
  simp only [List.length_append, List.length_singleton] at this; omega

/-- `Statement:` the words `[Sum.inl (), Sum.inr 0]` and `[]` are distinct and have the same
`replay`. -/
theorem dp2_tree : replay ([Sum.inl (), Sum.inr 0] : List (Unit ⊕ ℕ)) = replay [] ∧
    ([Sum.inl (), Sum.inr 0] : List (Unit ⊕ ℕ)) ≠ [] := ⟨rfl, by simp⟩

-- Statement: over an additive group with the sum as readout, `w ++ [b, -b]` extends `w`, differs
-- from it, and has its readout.
example {G : Type} [AddGroup G] (w : List G) (b : G) :
    (w ++ [b, -b]).sum = w.sum ∧ w ++ [b, -b] ≠ w ∧ w <+: w ++ [b, -b] := by
  refine ⟨?_, fun h => ?_, List.prefix_append _ _⟩
  · rw [List.sum_append, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, add_neg_cancel,
      add_zero]
  · have := congrArg List.length h
    rw [List.length_append] at this
    exact absurd this (by simp only [List.length_cons, List.length_nil]; omega)
-- Reading: same readout, distinct states, the shape of `dp2_execution_distinguishability`
--   (`ZeroParadox/Order/Snap.lean`); here the states are words, so the return is a new word.

/-! ### § VII. Meets: the longest common prefix -/

/-- `Statement:` the longest common prefix of two lists. -/
def commonPrefix {β : Type} [DecidableEq β] : List β → List β → List β
  | a :: as, b :: bs => if a = b then a :: commonPrefix as bs else []
  | _, _ => []

/-- `Statement:` `commonPrefix u v` is a prefix of `u`. -/
theorem commonPrefix_prefix_left {β : Type} [DecidableEq β] :
    ∀ u v : List β, commonPrefix u v <+: u
  | [], _ => by simp [commonPrefix]
  | _ :: _, [] => by simp [commonPrefix]
  | a :: as, b :: bs => by
      unfold commonPrefix; split
      · exact (List.cons_prefix_cons).2 ⟨rfl, commonPrefix_prefix_left as bs⟩
      · exact List.nil_prefix

/-- `Statement:` `commonPrefix u v` is a prefix of `v`. -/
theorem commonPrefix_prefix_right {β : Type} [DecidableEq β] :
    ∀ u v : List β, commonPrefix u v <+: v
  | [], _ => by simp [commonPrefix]
  | _ :: _, [] => by simp [commonPrefix]
  | a :: as, b :: bs => by
      unfold commonPrefix; split
      · next h => subst h; exact (List.cons_prefix_cons).2 ⟨rfl, commonPrefix_prefix_right as bs⟩
      · exact List.nil_prefix

/-- `Statement:` a common prefix of `u` and `v` is a prefix of `commonPrefix u v`. -/
theorem prefix_commonPrefix {β : Type} [DecidableEq β] :
    ∀ {r u v : List β}, r <+: u → r <+: v → r <+: commonPrefix u v
  | [], _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | c :: cs, a :: as, b :: bs, hu, hv => by
      rw [List.cons_prefix_cons] at hu hv
      obtain ⟨rfl, hu⟩ := hu; obtain ⟨rfl, hv⟩ := hv
      show c :: cs <+: (if c = c then c :: commonPrefix as bs else [])
      rw [ite_eq_left rfl, List.cons_prefix_cons]
      exact ⟨rfl, prefix_commonPrefix hu hv⟩

/-- `Statement:` `r` is a prefix of `commonPrefix u v` iff it is a prefix of both: the greatest
lower bound in the prefix order; both directions. -/
theorem isPrefix_commonPrefix_iff {β : Type} [DecidableEq β] {r u v : List β} :
    r <+: commonPrefix u v ↔ r <+: u ∧ r <+: v :=
  ⟨fun h => ⟨h.trans (commonPrefix_prefix_left u v), h.trans (commonPrefix_prefix_right u v)⟩,
   fun ⟨hu, hv⟩ => prefix_commonPrefix hu hv⟩

/-- `Statement:` CONTROL, an order on `Fin 5`: `0` below everything, each of `1`, `2` below `3` and `4`. -/
def bowtieLE : Fin 5 → Fin 5 → Bool
  | a, b => a = b || (a = 0) || ((a = 1 || a = 2) && (b = 3 || b = 4))

-- Statement: `bowtieLE` is reflexive, transitive and antisymmetric.
example : (∀ a, bowtieLE a a) ∧ (∀ a b c, bowtieLE a b → bowtieLE b c → bowtieLE a c) ∧
    (∀ a b, bowtieLE a b → bowtieLE b a → a = b) := by decide

/-- `Statement:` in `bowtieLE`, `3` and `4` have no greatest common lower bound. -/
theorem bowtie_no_meet :
    ¬ ∃ m : Fin 5, bowtieLE m 3 ∧ bowtieLE m 4 ∧ ∀ l, bowtieLE l 3 → bowtieLE l 4 → bowtieLE l m := by
  decide

-- Statement: `1` and `2` are both common lower bounds of `3` and `4`, and are incomparable.
example : (bowtieLE 1 3 ∧ bowtieLE 1 4 ∧ bowtieLE 2 3 ∧ bowtieLE 2 4) ∧
    ¬ bowtieLE 1 2 ∧ ¬ bowtieLE 2 1 := by decide

/-! ### § VIII. Upper bounds -/

-- Statement: for `u <+: v`, the common upper bounds of `u` and `v` are the upper bounds of `v`.
example {β : Type} {u v : List β} (h : u <+: v) (w : List β) : (u <+: w ∧ v <+: w) ↔ v <+: w :=
  ⟨fun h' => h'.2, fun h' => ⟨h.trans h', h'⟩⟩

/-- `Statement:` two words neither of which is a prefix of the other have no common upper bound. -/
theorem no_upper_bound {β : Type} {u v : List β} (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ¬ ∃ w, u <+: w ∧ v <+: w := fun ⟨_, hu, hv⟩ =>
  (List.prefix_or_prefix_of_prefix hu hv).elim h1 h2
-- Reading: the two-letter case `[false]`, `[true]` sits inside the first `example` of
--   `ZeroParadox/Category/IgnoranceSeam.lean` § VII.

/-- `Statement:` CONTROL `Unit`: any two words of `List Unit` are comparable. -/
theorem unit_prefix_total (u v : List Unit) : u <+: v ∨ v <+: u := by
  have key : ∀ x y : List Unit, x.length ≤ y.length → x <+: y := fun x y h => by
    rw [List.prefix_iff_eq_take]
    apply List.ext_get (by simp; omega)
    intro _ _ _; rfl
  rcases le_total u.length v.length with h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (key _ _ h)

-- Statement: CONTROL `Empty`: the only word is `[]`.
example (u : List Empty) : u = [] := by
  cases u with | nil => rfl | cons a _ => exact a.elim

/-! ### § IX. A common suffix -/

-- Statement: core, `p ++ s = q ++ s ↔ p = q` (`List.append_left_inj`).
example {β : Type} {p q : List β} (hpq : p ≠ q) (s : List β) : p ++ s ≠ q ++ s :=
  fun h => hpq ((List.append_left_inj s).1 h)

/-- `Statement:` for nonempty `s` and `t ≠ t'`, `p ++ s.map (·, t) ≠ p ++ s.map (·, t')`, and the two
appended blocks have the same first components. -/
theorem append_stamp_ne {β : Type} (p : List (β × ℕ)) {s : List β} (hs : s ≠ []) {t t' : ℕ}
    (ht : t ≠ t') :
    p ++ s.map (·, t) ≠ p ++ s.map (·, t') ∧
      (s.map (·, t)).map Prod.fst = (s.map (·, t')).map Prod.fst := by
  refine ⟨fun h => ?_, by simp [List.map_map, Function.comp_def]⟩
  have h2 := List.append_cancel_left h
  obtain ⟨b, s', rfl⟩ := List.exists_cons_of_ne_nil hs
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h2; exact ht h2.1.2

/-! ### § X. The transitive closure of the step -/

/-- `Statement:` `u` reaches `v` in one or more steps of `hist β` iff `v = u ++ c` with `c ≠ []`;
both directions. -/
theorem transGen_hist_iff {β : Type} (u v : List β) :
    Relation.TransGen (hist β).step u v ↔ ∃ c, c ≠ [] ∧ v = u ++ c := by
  constructor
  · intro h
    induction h with
    | single h => obtain ⟨b, rfl⟩ := h; exact ⟨[b], by simp, rfl⟩
    | tail _ h ih =>
        obtain ⟨c, hc, rfl⟩ := ih; obtain ⟨b, rfl⟩ := h
        exact ⟨c ++ [b], by simp, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    induction c using List.reverseRecOn with
    | nil => exact absurd rfl hc
    | append_singleton c b ih =>
        by_cases h0 : c = []
        · subst h0; exact .single ⟨b, by simp⟩
        · exact .tail (ih h0) ⟨b, by simp⟩

/-- `Statement:` the transitive closure of the step of `hist β` has no self-loop. -/
theorem transGen_hist_irrefl {β : Type} (w : List β) : ¬ Relation.TransGen (hist β).step w w :=
  wf_no_selfloop (hist_reverse_wf β).transGen w

/-- `Statement:` appending a nonempty block to `W : List (List β)` is carried by `List.flatten` to
the transitive closure of the step of `hist β`. -/
theorem flatten_transGen {β : Type} (W : List (List β)) {c : List β} (hc : c ≠ []) :
    Relation.TransGen (hist β).step W.flatten (W ++ [c]).flatten :=
  (transGen_hist_iff _ _).2 ⟨c, hc, by simp⟩

/-- `Statement:` every `v` reached from `W.flatten` in one or more steps of `hist β` is the
`List.flatten` of `W` with one nonempty block appended. -/
theorem flatten_transGen_back {β : Type} (W : List (List β)) {v : List β}
    (h : Relation.TransGen (hist β).step W.flatten v) :
    ∃ c, c ≠ [] ∧ (W ++ [c]).flatten = v := by
  obtain ⟨c, hc, rfl⟩ := (transGen_hist_iff _ _).1 h; exact ⟨c, hc, by simp⟩

-- Statement: `List.flatten` is not one-to-one: `[[true], [false]]` and `[[true, false]]`.
example : ([[true], [false]] : List (List Bool)).flatten = [[true, false]].flatten ∧
    ([[true], [false]] : List (List Bool)) ≠ [[true, false]] := by decide
-- Reading: `List.flatten` identifies distinct block histories (the `example` above), and its target,
--   the transitive closure, has no self-loop (`transGen_hist_irrefl`).

/-! ### § XI. Idempotent self-maps of words, and which way each moves in the prefix order -/

/-- `Statement:` the prefix order on `List β` as an `LE`, passed as data. -/
@[instance_reducible] def pfx (β : Type) : LE (List β) := ⟨fun u v => u <+: v⟩

/-- `Statement:` extend `w` by `k` letters, each the value of `σ` at the word so far. -/
def fill {β : Type} (σ : List β → β) : ℕ → List β → List β
  | 0, w => w
  | k + 1, w => fill σ k (w ++ [σ w])

/-- `Statement:` `fill σ k w` has length `w.length + k`. -/
theorem fill_length {β : Type} (σ : List β → β) : ∀ k w, (fill σ k w).length = w.length + k
  | 0, _ => rfl
  | k + 1, w => by rw [fill, fill_length σ k]; simp only [List.length_append,
      List.length_singleton]; omega

/-- `Statement:` `w` is a prefix of `fill σ k w`. -/
theorem prefix_fill {β : Type} (σ : List β → β) : ∀ k w, w <+: fill σ k w
  | 0, w => List.prefix_refl w
  | k + 1, w => (List.prefix_append w [σ w]).trans (prefix_fill σ k _)

/-- `Statement:` extend `w` under `σ` up to length `N` (no change if `w` is already that long). -/
def tip {β : Type} (σ : List β → β) (N : ℕ) (w : List β) : List β := fill σ (N - w.length) w

/-- `Statement:` `tip σ N` is idempotent. -/
theorem tip_idem {β : Type} (σ : List β → β) (N : ℕ) (w : List β) :
    tip σ N (tip σ N w) = tip σ N w := by
  unfold tip
  rw [fill_length]
  have : N - (w.length + (N - w.length)) = 0 := by omega
  rw [this]; rfl

/-- `Statement:` the motion with UP `tip σ N` and the step of `hist β`. -/
def tipMotion {β : Type} (σ : List β → β) (N : ℕ) : Motion (List β) :=
  Motion.ofTotal (tip σ N) (tip_idem σ N) (hist β).step

/-- `Statement:` the landings of `tipMotion σ N` are the words of length at least `N`; both
directions. -/
theorem tip_isLanding_iff {β : Type} (σ : List β → β) (N : ℕ) (w : List β) :
    (tipMotion σ N).IsLanding w ↔ N ≤ w.length := by
  rw [tipMotion, Motion.isLanding_ofTotal_iff]
  constructor
  · intro h
    have := congrArg List.length h
    rw [tip, fill_length] at this; omega
  · intro h; unfold tip; rw [show N - w.length = 0 by omega]; rfl

/-- `Statement:` in the prefix order, UP and the step of `tipMotion σ N` both raise
(`Motion.Agree`). -/
theorem tip_agree {β : Type} (σ : List β → β) (N : ℕ) :
    @Motion.Agree (List β) (tipMotion σ N) (pfx β) := by
  refine ⟨fun x y hy => ?_, fun x y ⟨b, hb⟩ => hb ▸ List.prefix_append x [b]⟩
  have : y = tip σ N x := Part.mem_some_iff.1 hy
  subst this; exact prefix_fill σ _ x

/-- `Statement:` the motion whose UP is defined exactly on the prefixes of `d` and sends each to
`d`, with the step of `hist β`. -/
def ffMotion {β : Type} (d : List β) : Motion (List β) where
  up c := ⟨c <+: d, fun _ => d⟩
  up_idem x y h := by
    obtain ⟨_, rfl⟩ := h
    exact ⟨List.prefix_refl _, rfl⟩
  step := (hist β).step

/-- `Statement:` the only landing of `ffMotion d` is `d`; both directions. -/
theorem ff_isLanding_iff {β : Type} (d w : List β) : (ffMotion d).IsLanding w ↔ w = d :=
  ⟨fun ⟨_, h⟩ => h.symm, fun h => h ▸ ⟨List.prefix_refl _, rfl⟩⟩

/-- `Statement:` given a letter `b : β`, UP of `ffMotion d` is not total, for every `d`. -/
theorem ff_not_total {β : Type} (d : List β) (b : β) : ¬ (ffMotion d).UpTotal := fun h => by
  have h1 : d ++ [b] <+: d := h (d ++ [b])
  have := h1.length_le
  rw [List.length_append, List.length_singleton] at this; omega

-- Statement: CONTROL `Empty`: UP of `ffMotion []` is total.
example : (ffMotion ([] : List Empty)).UpTotal := fun x => by
  show x <+: []
  cases x with | nil => exact List.prefix_refl _ | cons a _ => exact a.elim

/-- `Statement:` UP of `ffMotion d` raises in the prefix order (`Motion.UpRaises`). -/
theorem ff_upRaises {β : Type} (d : List β) : @Motion.UpRaises (List β) (ffMotion d) (pfx β) :=
  fun _ _ ⟨hx, hy⟩ => hy ▸ hx

/-- `Statement:` over a monoid, keep the first `k` letters and replace the rest, if any, by their
product. -/
def sq {β : Type} [Monoid β] (k : ℕ) (w : List β) : List β :=
  if k < w.length then w.take k ++ [(w.drop k).prod] else w

/-- `Statement:` `sq k` is idempotent. -/
theorem sq_idem {β : Type} [Monoid β] (k : ℕ) (w : List β) : sq k (sq k w) = sq k w := by
  unfold sq
  by_cases h : k < w.length
  · have hl : (w.take k).length = k := by simp only [List.length_take]; omega
    simp only [h, ite_true, List.length_append, List.length_singleton, hl,
      show k < k + 1 by omega]
    rw [List.take_left' hl, List.drop_left' hl]; simp
  · simp [h]

/-- `Statement:` the motion with UP `sq k` and the step of `hist β`. -/
def sqMotion {β : Type} [Monoid β] (k : ℕ) : Motion (List β) :=
  Motion.ofTotal (sq k) (sq_idem k) (hist β).step

/-- `Statement:` the landings of `sqMotion k` are the words of length at most `k + 1`; both
directions. -/
theorem sq_isLanding_iff {β : Type} [Monoid β] (k : ℕ) (w : List β) :
    (sqMotion k).IsLanding w ↔ w.length ≤ k + 1 := by
  rw [sqMotion, Motion.isLanding_ofTotal_iff]; unfold sq
  by_cases h : k < w.length
  · simp only [h, ite_true]
    constructor
    · intro e; have := congrArg List.length e; simp at this; omega
    · intro hl
      conv_rhs => rw [← List.take_append_drop k w]
      congr 1
      have hd : (w.drop k).length = 1 := by simp only [List.length_drop]; omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hd
      rw [ha]; simp
  · simp only [h, ite_false, true_iff]; omega

/-- `Statement:` CONTROL, the motion with UP the constant map to `[]` and the step of `hist β`. -/
def rootMotion (β : Type) : Motion (List β) :=
  Motion.ofTotal (fun _ => []) (fun _ => rfl) (hist β).step

/-- `Statement:` CONTROL, UP of `rootMotion β` lowers in the prefix order (`Motion.UpLowers`). -/
theorem root_upLowers (β : Type) : @Motion.UpLowers (List β) (rootMotion β) (pfx β) :=
  fun _ _ hy => (Part.mem_some_iff.1 hy) ▸ List.nil_prefix

/-- `Statement:` CONTROL, UP of `rootMotion Bool` does not raise in the prefix order. -/
theorem root_not_upRaises : ¬ @Motion.UpRaises (List Bool) (rootMotion Bool) (pfx Bool) :=
  fun h => by
    have h1 : [true] <+: [] := h [true] [] (Part.mem_some _)
    exact absurd h1.length_le (by simp)

/-- `Statement:` over every monoid and for every `k`, UP of `sqMotion k` does not raise in the
prefix order. -/
theorem sq_not_upRaises {β : Type} [Monoid β] (k : ℕ) :
    ¬ @Motion.UpRaises (List β) (sqMotion k) (pfx β) := fun h => by
  have h1 : List.replicate (k + 2) (1 : β) <+: sq k (List.replicate (k + 2) 1) :=
    h _ _ (Part.mem_some _)
  have hlt : k < k + 2 := by omega
  have := h1.length_le
  simp only [ZeroParadox.HistoryTree.sq, List.length_replicate, hlt, ite_true, List.length_append,
    List.length_take, List.length_singleton] at this
  omega
-- Reading: `tip` (the branch end under a policy), `ffMotion` (fast-forward to `d`) and `sq` (squash
--   past depth `k`) are idempotent; so is the constant map to `[]` (checkout of the root). Idempotence
--   carries no git content; the direction in the prefix order does: `tip` and fast-forward raise
--   (`tip_agree`, `ff_upRaises`), `sq` does not raise (`sq_not_upRaises`), checkout of the root
--   lowers (`root_upLowers`).

/-! ### § XII. Two maps of motions -/

/-- `Statement:` `s ↦ q ++ s` is a strict map of motions from `hist β` to itself. -/
def rebaseHom {β : Type} (q : List β) : Motion.Hom (hist β) (hist β) where
  toFun s := q ++ s
  map_step := fun ⟨b, hb⟩ => ⟨b, by rw [hb]; simp⟩
  map_up _ := by simp [hist, Motion.ofTotal]

/-- `Statement:` `rebaseHom q` has the back clause (`Motion.StepBack`). -/
theorem rebase_stepBack {β : Type} (q : List β) :
    Motion.StepBack (hist β) (hist β) (rebaseHom q).toFun := fun a _ ⟨b, hb⟩ =>
  ⟨a ++ [b], ⟨b, rfl⟩, by rw [hb]; simp [rebaseHom]⟩

/-- `Statement:` `rebaseHom q` is one-to-one. -/
theorem rebase_injective {β : Type} (q : List β) : Function.Injective (rebaseHom q).toFun :=
  fun _ _ h => List.append_cancel_left h
-- Reading: rebase onto `q`; the words extending each word form a copy of the whole tree. Letters
--   are context-free here, so a diff that changes on a new base is outside the model.

/-- `Statement:` lists of letter-blocks, identity UP, step: append one nonempty block. -/
def blocks (β : Type) : Motion (List (List β)) :=
  Motion.ofTotal id (fun _ => rfl) (fun W V => ∃ c, c ≠ [] ∧ V = W ++ [c])

/-- `Statement:` words, identity UP, step: the transitive closure of the step of `hist β`. -/
def histPlus (β : Type) : Motion (List β) :=
  Motion.ofTotal id (fun _ => rfl) (Relation.TransGen (hist β).step)

/-- `Statement:` `List.flatten` is a strict map of motions from `blocks β` to `histPlus β`. -/
def squashHom (β : Type) : Motion.Hom (blocks β) (histPlus β) where
  toFun W := W.flatten
  map_step := fun ⟨c, hc, hV⟩ => (transGen_hist_iff _ _).2 ⟨c, hc, by rw [hV]; simp⟩
  map_up _ := by simp [blocks, histPlus, Motion.ofTotal]

/-- `Statement:` `squashHom β` has the back clause (`Motion.StepBack`). -/
theorem squash_stepBack (β : Type) :
    Motion.StepBack (blocks β) (histPlus β) (squashHom β).toFun := fun W _ h => by
  obtain ⟨c, hc, rfl⟩ := (transGen_hist_iff _ _).1 h
  exact ⟨W ++ [c], ⟨c, hc, rfl⟩, by simp [squashHom]⟩

/-- `Statement:` `squashHom Bool` is not one-to-one. -/
theorem squash_not_injective : ¬ Function.Injective (squashHom Bool).toFun := fun h => by
  have := @h [[true], [false]] [[true, false]] (by decide)
  revert this; decide

-- Statement: over every `β`, `squashHom β` is not one-to-one: `[[]]` and `[]` have one `List.flatten`.
example (β : Type) : ¬ Function.Injective (squashHom β).toFun := fun h => by
  have := @h [[]] [] rfl; simp at this
-- Reading: squash as a map; `squashHom` repackages `flatten_transGen` and `flatten_transGen_back`
--   of § X as a functional bisimulation.

/-! ### § XIII. Fan-in: two distinct predecessors -/

/-- `Statement:` no word of `hist β` has two distinct predecessors (`Motion.FanIn`). -/
theorem hist_no_fanIn (β : Type) (y : List β) : ¬ (hist β).FanIn y := by
  rintro ⟨a, a', hne, ⟨b, hb⟩, ⟨b', hb'⟩⟩
  apply hne
  have h1 := congrArg List.dropLast hb
  have h2 := congrArg List.dropLast hb'
  rw [List.dropLast_concat] at h1 h2
  exact h1.symm.trans h2

-- `[DecidableEq α]` is used by the forward direction (`¬ a ≠ b → a = b`) and keeps it choice-free.
set_option linter.unusedDecidableInType false in
/-- `Statement:` a motion has no fan-in anywhere iff every point has at most one predecessor; both
directions. -/
theorem noFanIn_iff_parent_unique {α : Type} [DecidableEq α] (M : Motion α) :
    (∀ y, ¬ M.FanIn y) ↔ ∀ a b y, M.step a y → M.step b y → a = b := by
  constructor
  · intro h a b y ha hb
    exact Decidable.byContradiction fun hne => h y ⟨a, b, hne, ha, hb⟩
  · rintro h y ⟨a, b, hne, ha, hb⟩; exact hne (h a b y ha hb)

/-- `Statement:` CONTROL, the motion on `Fin 5` with identity UP and step the strict part of
`bowtieLE`. -/
def bowtieMotion : Motion (Fin 5) :=
  Motion.ofTotal id (fun _ => rfl) (fun a b => bowtieLE a b = true ∧ a ≠ b)

/-- `Statement:` CONTROL, `bowtieMotion` has fan-in at `3` and at `4`, and none at `0` or `1`. -/
theorem bowtie_fanIn : bowtieMotion.FanIn 3 ∧ bowtieMotion.FanIn 4 ∧ ¬ bowtieMotion.FanIn 0 ∧
    ¬ bowtieMotion.FanIn 1 := by
  have h : ∀ a b : Fin 5, bowtieLE a b = true ∧ a ≠ b → bowtieMotion.step a b := fun _ _ h => h
  refine ⟨⟨1, 2, by decide, h _ _ (by decide), h _ _ (by decide)⟩,
    ⟨1, 2, by decide, h _ _ (by decide), h _ _ (by decide)⟩, ?_, ?_⟩
  · show ¬ ∃ a b : Fin 5, a ≠ b ∧ (bowtieLE a 0 = true ∧ a ≠ 0) ∧ (bowtieLE b 0 = true ∧ b ≠ 0)
    decide
  · show ¬ ∃ a b : Fin 5, a ≠ b ∧ (bowtieLE a 1 = true ∧ a ≠ 1) ∧ (bowtieLE b 1 = true ∧ b ≠ 1)
    decide
-- Reading: a merge commit is a point of fan-in; `hist_no_fanIn` says the tree has none, and
--   `bowtieMotion` is the ancestry order of two criss-cross merges: its step relates every ancestor
--   to every descendant (`0` steps to `3`), not only parent to child.

end ZeroParadox.HistoryTree

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.HistoryTree
#print axioms hist
#print axioms hist_step_length
#print axioms hist_length_bisim
#print axioms hist_unit_length_bij
#print axioms hist_unit_step_iff
#print axioms succ_no_quine
#print axioms hist_no_selfloop
#print axioms hist_quine_role_unoccupied
#print axioms hist_reverse_wf
#print axioms pointLoop
#print axioms pointHalt
#print axioms pointLoop_selfOnly
#print axioms hist_collapse_bisim
#print axioms hist_total_bisim
#print axioms collapse_creates_role
#print axioms hist_empty_collapse
#print axioms hist_functional_iff
#print axioms hist_unit_eq_ofFun
#print axioms replay
#print axioms restore_edge_new
#print axioms dp2_tree
#print axioms commonPrefix
#print axioms commonPrefix_prefix_left
#print axioms commonPrefix_prefix_right
#print axioms prefix_commonPrefix
#print axioms isPrefix_commonPrefix_iff
#print axioms bowtieLE
#print axioms bowtie_no_meet
#print axioms no_upper_bound
#print axioms unit_prefix_total
#print axioms append_stamp_ne
#print axioms transGen_hist_iff
#print axioms transGen_hist_irrefl
#print axioms flatten_transGen
#print axioms flatten_transGen_back
#print axioms pfx
#print axioms fill
#print axioms fill_length
#print axioms prefix_fill
#print axioms tip
#print axioms tip_idem
#print axioms tipMotion
#print axioms tip_isLanding_iff
#print axioms tip_agree
#print axioms ffMotion
#print axioms ff_isLanding_iff
#print axioms ff_not_total
#print axioms ff_upRaises
#print axioms sq
#print axioms sq_idem
#print axioms sqMotion
#print axioms sq_isLanding_iff
#print axioms rootMotion
#print axioms root_upLowers
#print axioms root_not_upRaises
#print axioms sq_not_upRaises
#print axioms rebaseHom
#print axioms rebase_stepBack
#print axioms rebase_injective
#print axioms blocks
#print axioms histPlus
#print axioms squashHom
#print axioms squash_stepBack
#print axioms squash_not_injective
#print axioms hist_no_fanIn
#print axioms noFanIn_iff_parent_unique
#print axioms bowtieMotion
#print axioms bowtie_fanIn
end PurityCheck
