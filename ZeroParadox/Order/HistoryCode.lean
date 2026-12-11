-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): binary constant-weight codes on the stack tree; prepending a letter is the step of `pushHist Bool`; prepending the same bit to both words keeps Hamming distance, and prepending a letter adds one to the weight iff the letter is `true`; lengthening, the first-letter split, shortening, the recursion A(n+1,d,w+1) ≤ A(n,d,w+1) + A(n,d,w), complement, and the Echols certificate A(24,10,8) ≥ 39 by `decide`. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.HistoryReverse
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# Constant-weight codes on the stack tree

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
Binary constant-weight codes over Mathlib's `hammingDist`: prepend, lengthening, the first-letter
split, shortening, `A(n,d,w)`, complement, and a record checked by `decide` (§ I–VI). Sources, prior
art and fences: `ZeroParadox/Order/HistoryCode.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.HistoryCode

open Finset

/-! ### § 0. Weight and codes -/

/-- `Statement:` the weight of a binary word, the number of coordinates equal to `true`. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ := #{i | x i = true}

/-- `Statement:` `C` is a binary constant-weight code of weight `w` and minimum distance at least
`d`: every word has weight `w` and distinct words are at Hamming distance at least `d`. -/
def IsConstWeightCode {n : ℕ} (C : Finset (Fin n → Bool)) (w d : ℕ) : Prop :=
  (∀ x ∈ C, weight x = w) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- `Statement:` `IsConstWeightCode C w d` is decidable. -/
instance {n : ℕ} (C : Finset (Fin n → Bool)) (w d : ℕ) : Decidable (IsConstWeightCode C w d) := by
  unfold IsConstWeightCode; infer_instance

/-! ### § I. Prepend: the step of the stack tree -/

/-- `Statement:` `hammingDist (cons a x) (cons b y) = hammingDist x y + [a ≠ b]`. Same statement
(here at `Bool`) and proof as TauCeti `hammingDist_cons`. -/
theorem hammingDist_cons_cons {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) =
      hammingDist x y + if a = b then 0 else 1 := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : a = b <;> simp [h, add_comm]

/-- `Statement:` prepending one letter to both words keeps their Hamming distance. -/
theorem hammingDist_cons_same {n : ℕ} (a : Bool) (x y : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons a y) = hammingDist x y := by
  simp [hammingDist_cons_cons]

/-- `Statement:` the cross pair: `hammingDist (cons true x) (cons false y) = hammingDist x y + 1`. -/
theorem hammingDist_cons_true_false {n : ℕ} (x y : Fin n → Bool) :
    hammingDist (Fin.cons true x : Fin (n + 1) → Bool) (Fin.cons false y) = hammingDist x y + 1 := by
  simp [hammingDist_cons_cons]

/-- `Statement:` `weight (cons a x) = weight x + 1` if `a = true`, and `weight x` otherwise. The
`weight` analogue of TauCeti `hammingNorm_cons`, with the same first proof step. -/
theorem weight_cons {n : ℕ} (a : Bool) (x : Fin n → Bool) :
    weight (Fin.cons a x : Fin (n + 1) → Bool) = weight x + if a then 1 else 0 := by
  simp only [weight, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  cases a <;> simp [add_comm]

/-- `Statement:` under `List.ofFn`, `Fin.cons a` is a step of `pushHist Bool` (Mathlib's
`List.ofFn_cons`). -/
theorem cons_is_pushHist_step {n : ℕ} (a : Bool) (x : Fin n → Bool) :
    (ZeroParadox.HistoryTree.pushHist Bool).step (List.ofFn x)
      (List.ofFn (Fin.cons a x : Fin (n + 1) → Bool)) :=
  ⟨a, List.ofFn_cons a x⟩
-- Reading: prepend is the push of the stack tree (`ZeroParadox/Order/HistoryReverse.lean`), ordered by
--   the suffix order (`reversePrefixSuffix`). Prepending the same letter to two distinct words of equal
--   length keeps their common suffixes (first `example` below), so their meeting point in the stack tree
--   stays put, as their Hamming distance does (`hammingDist_cons_same`). Hamming distance is still not
--   the stack tree's agreement measure (second `example`).

-- Statement: for distinct words of equal length, prepending the same letter to both keeps the set of
-- their common suffixes.
example (a : Bool) (x y s : List Bool) (hl : x.length = y.length) (hne : x ≠ y) :
    (s <:+ a :: x ∧ s <:+ a :: y) ↔ (s <:+ x ∧ s <:+ y) := by
  simp only [List.suffix_cons_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd (List.cons.inj (h1.symm.trans h2)).2 hne
    · have := h2.length_le; rw [h1] at this; simp at this; omega
    · have := h1.length_le; rw [h2] at this; simp at this; omega
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, Or.inr h2⟩

-- Statement: CONTROL, two pairs at the same Hamming distance `2`, the first sharing the suffix
-- `[false]`, the second not sharing it.
example : hammingDist (![true, false, false] : Fin 3 → Bool) ![false, true, false] = 2 ∧
    hammingDist (![true, false, false] : Fin 3 → Bool) ![false, false, true] = 2 ∧
    ([false] <:+ [true, false, false] ∧ [false] <:+ [false, true, false]) ∧
    ¬ ([false] <:+ [false, false, true]) := by decide
-- Reading: bit-swap tabu search (Echols's `src/bit_swap_tabu.c`, derived from Rosin's CWBC) is no
--   policy `List β → β` (`cylResolve`, `ZeroParadox/Information/AgreementPoint.lean`). The first unjustified step is reading its tabu rule
--   as one: the rule FILTERS candidate moves, the move taken is a minimum over a conflicting pair
--   drawn at random, and many move histories reach one code, where `hist_no_fanIn` forbids fan-in.

/-! ### § II. Lengthening -/

/-- `Statement:` prepending `b`, as an embedding of `Fin n → Bool` into `Fin (n + 1) → Bool`. -/
def consEmb {n : ℕ} (b : Bool) : (Fin n → Bool) ↪ (Fin (n + 1) → Bool) :=
  ⟨fun x => (Fin.cons b x : Fin (n + 1) → Bool), fun _ _ h =>
    Fin.cons_right_injective (α := fun _ => Bool) b h⟩

/-- `Statement:` `consEmb b x = Fin.cons b x`. -/
@[simp] theorem consEmb_apply {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    consEmb b x = (Fin.cons b x : Fin (n + 1) → Bool) := rfl

/-- `Statement:` the words of `C₁` with `true` prepended, together with the words of `C₀` with
`false` prepended. -/
def lengthen {n : ℕ} (C₁ C₀ : Finset (Fin n → Bool)) : Finset (Fin (n + 1) → Bool) :=
  C₁.map (consEmb true) ∪ C₀.map (consEmb false)

/-- `Statement:` the `true`-prefixed and `false`-prefixed parts of `lengthen` are disjoint. -/
theorem disjoint_lengthen {n : ℕ} (C₁ C₀ : Finset (Fin n → Bool)) :
    Disjoint (C₁.map (consEmb true)) (C₀.map (consEmb false)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [Finset.mem_map, consEmb_apply] at hz hz'
  obtain ⟨x, -, rfl⟩ := hz
  obtain ⟨y, -, h⟩ := hz'
  have := congrFun h 0
  simp at this

/-- `Statement:` `#(lengthen C₁ C₀) = #C₁ + #C₀`. -/
theorem card_lengthen {n : ℕ} (C₁ C₀ : Finset (Fin n → Bool)) :
    (lengthen C₁ C₀).card = C₁.card + C₀.card := by
  rw [lengthen, Finset.card_union_of_disjoint (disjoint_lengthen C₁ C₀), Finset.card_map,
    Finset.card_map]

/-- `Statement:` `lengthen C₁ C₀` has weight `w + 1` and distance at least `d` iff `C₁` has weight
`w` and distance at least `d`, `C₀` has weight `w + 1` and distance at least `d`, and every cross
pair has `d ≤ hammingDist x y + 1`; both directions. -/
theorem isConstWeightCode_lengthen_iff {n : ℕ} (C₁ C₀ : Finset (Fin n → Bool)) (w d : ℕ) :
    IsConstWeightCode (lengthen C₁ C₀) (w + 1) d ↔
      IsConstWeightCode C₁ w d ∧ IsConstWeightCode C₀ (w + 1) d ∧
        ∀ x ∈ C₁, ∀ y ∈ C₀, d ≤ hammingDist x y + 1 := by
  simp only [IsConstWeightCode, lengthen, Finset.mem_union, Finset.mem_map, consEmb_apply]
  constructor
  · rintro ⟨hw, hd⟩
    refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩,
      fun x hx y hy => ?_⟩
    · have := hw _ (Or.inl ⟨x, hx, rfl⟩); rw [weight_cons] at this; simpa using this
    · have := hd _ (Or.inl ⟨x, hx, rfl⟩) _ (Or.inl ⟨y, hy, rfl⟩)
        (fun h => hxy (Fin.cons_right_injective _ h))
      rwa [hammingDist_cons_same] at this
    · have := hw _ (Or.inr ⟨x, hx, rfl⟩); rw [weight_cons] at this; simpa using this
    · have := hd _ (Or.inr ⟨x, hx, rfl⟩) _ (Or.inr ⟨y, hy, rfl⟩)
        (fun h => hxy (Fin.cons_right_injective _ h))
      rwa [hammingDist_cons_same] at this
    · have := hd _ (Or.inl ⟨x, hx, rfl⟩) _ (Or.inr ⟨y, hy, rfl⟩)
        (fun h => by have := congrFun h 0; simp at this)
      rwa [hammingDist_cons_true_false] at this
  · rintro ⟨⟨hw1, hd1⟩, ⟨hw0, hd0⟩, hx⟩
    refine ⟨?_, ?_⟩
    · rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> simp [weight_cons, *]
    · rintro z (⟨x, hxC, rfl⟩ | ⟨x, hxC, rfl⟩) z' (⟨y, hyC, rfl⟩ | ⟨y, hyC, rfl⟩) hne
      · rw [hammingDist_cons_same]; exact hd1 x hxC y hyC (fun h => hne (h ▸ rfl))
      · rw [hammingDist_cons_true_false]; exact hx x hxC y hyC
      · rw [hammingDist_comm, hammingDist_cons_true_false]; exact hx y hyC x hxC
      · rw [hammingDist_cons_same]; exact hd0 x hxC y hyC (fun h => hne (h ▸ rfl))

-- Statement: CONTROL, the form with weights `w - 1` and `w` fails at `w = 0` under truncated
-- subtraction: `C₁` the one word of length `0`, `C₀ = ∅`, `d = 0`.
example : ¬ ∀ (C₁ C₀ : Finset (Fin 0 → Bool)) (d : ℕ),
    IsConstWeightCode (lengthen C₁ C₀) 0 d ↔
      IsConstWeightCode C₁ (0 - 1) d ∧ IsConstWeightCode C₀ 0 d ∧
        ∀ x ∈ C₁, ∀ y ∈ C₀, d ≤ hammingDist x y + 1 := by
  intro h
  have h0 : weight (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
  have := ((h {Fin.elim0} ∅ 0).2 ⟨⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact h0,
    fun _ _ _ _ _ => Nat.zero_le _⟩, ⟨by simp, by simp⟩, by simp⟩).1 _
    (Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))
  rw [consEmb_apply, weight_cons, h0] at this
  simp at this

-- Statement: CONTROL, the cross clause has teeth: `{00}` and `{10}` pass their parts at `d = 3`,
-- and `lengthen {00} {10}` fails weight `1`, distance `3`.
example : ¬ IsConstWeightCode
    (lengthen ({![false, false]} : Finset (Fin 2 → Bool)) {![true, false]}) 1 3 := by
  rw [isConstWeightCode_lengthen_iff]; rintro ⟨-, -, h⟩
  have := h _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)
  revert this; decide
example : IsConstWeightCode ({![false, false]} : Finset (Fin 2 → Bool)) 0 3 ∧
    IsConstWeightCode ({![true, false]} : Finset (Fin 2 → Bool)) 1 3 := by decide

/-! ### § III. The first-letter split and shortening -/

/-- `Statement:` the words of `C` with first letter `b`, first letter deleted. -/
def firstLetterBranch {n : ℕ} (b : Bool) (C : Finset (Fin (n + 1) → Bool)) :
    Finset (Fin n → Bool) :=
  (C.filter fun z => z 0 = b).image Fin.tail

/-- `Statement:` lengthening the two first-letter branches of `C` gives `C` back. -/
theorem lengthen_firstLetterBranch {n : ℕ} (C : Finset (Fin (n + 1) → Bool)) :
    lengthen (firstLetterBranch true C) (firstLetterBranch false C) = C := by
  ext z
  simp only [lengthen, firstLetterBranch, Finset.mem_union, Finset.mem_map, Finset.mem_image,
    Finset.mem_filter, consEmb_apply]
  constructor
  · rintro (⟨x, ⟨y, ⟨hy, hy0⟩, rfl⟩, rfl⟩ | ⟨x, ⟨y, ⟨hy, hy0⟩, rfl⟩, rfl⟩)
    · rw [← hy0, Fin.cons_self_tail]; exact hy
    · rw [← hy0, Fin.cons_self_tail]; exact hy
  · intro hz
    cases h0 : z 0
    · exact Or.inr ⟨Fin.tail z, ⟨z, ⟨hz, h0⟩, rfl⟩, by rw [← h0, Fin.cons_self_tail]⟩
    · exact Or.inl ⟨Fin.tail z, ⟨z, ⟨hz, h0⟩, rfl⟩, by rw [← h0, Fin.cons_self_tail]⟩
-- Reading: the two first-letter branches are the root's two subtrees in the stack tree.

/-- `Statement:` `#C` is the sum of the sizes of its two first-letter branches. -/
theorem card_firstLetterBranch_add {n : ℕ} (C : Finset (Fin (n + 1) → Bool)) :
    C.card = (firstLetterBranch true C).card + (firstLetterBranch false C).card := by
  conv_lhs => rw [← lengthen_firstLetterBranch C]
  exact card_lengthen _ _

/-- `Statement:` if `C` has weight `w + 1` and distance at least `d`, its `true`-branch has weight
`w`, its `false`-branch weight `w + 1`, both distance at least `d`, and the sizes add to `#C`. -/
theorem isConstWeightCode_firstLetterBranch {n : ℕ} {C : Finset (Fin (n + 1) → Bool)} {w d : ℕ}
    (h : IsConstWeightCode C (w + 1) d) :
    IsConstWeightCode (firstLetterBranch true C) w d ∧
      IsConstWeightCode (firstLetterBranch false C) (w + 1) d ∧
      C.card = (firstLetterBranch true C).card + (firstLetterBranch false C).card := by
  rw [← lengthen_firstLetterBranch C, isConstWeightCode_lengthen_iff] at h
  exact ⟨h.1, h.2.1, card_firstLetterBranch_add C⟩

/-- `Statement:` shortening: the `false`-branch of a code of weight `w` and distance at least `d` is
a code of weight `w` and distance at least `d`. -/
theorem isConstWeightCode_shorten {n : ℕ} {C : Finset (Fin (n + 1) → Bool)} {w d : ℕ}
    (h : IsConstWeightCode C w d) : IsConstWeightCode (firstLetterBranch false C) w d := by
  obtain ⟨hw, hd⟩ := h
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [firstLetterBranch, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := hx
    have := hw z hz
    rw [← Fin.cons_self_tail z, hz0, weight_cons] at this
    simpa using this
  · intro x hx y hy hxy
    simp only [firstLetterBranch, Finset.mem_image, Finset.mem_filter] at hx hy
    obtain ⟨z, ⟨hz, hz0⟩, rfl⟩ := hx
    obtain ⟨z', ⟨hz', hz0'⟩, rfl⟩ := hy
    have hne : z ≠ z' := fun h => hxy (h ▸ rfl)
    have := hd z hz z' hz' hne
    rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', hz0, hz0', hammingDist_cons_same] at this
    exact this

/-- `Statement:` if every word of `C` has first letter `false`, its `false`-branch has size `#C`. -/
theorem card_shorten_of_all_false {n : ℕ} {C : Finset (Fin (n + 1) → Bool)}
    (h0 : ∀ z ∈ C, z 0 = false) : (firstLetterBranch false C).card = C.card := by
  have ht : firstLetterBranch true C = ∅ := by
    ext x
    simp only [firstLetterBranch, Finset.mem_image, Finset.mem_filter, Finset.notMem_empty,
      iff_false]
    rintro ⟨z, ⟨hz, hz0⟩, -⟩; rw [h0 z hz] at hz0; exact Bool.false_ne_true hz0
  rw [card_firstLetterBranch_add C, ht, Finset.card_empty, zero_add]

/-! ### § IV. The largest code size `A(n,d,w)` and the recursion -/

/-- `Statement:` `A(n,d,w)`, the largest size of a binary constant-weight code of length `n`,
weight `w` and distance at least `d`, as a `Finset.sup` over all codes; the construction of
formal-papers `Coding.maxConstantWeightCodeCard` (`ZeroParadox/Order/HistoryCode.md`). -/
def maxConstWeightCode (n d w : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n → Bool))).filter fun C => IsConstWeightCode C w d).sup
    Finset.card

/-- `Statement:` every code of weight `w` and distance at least `d` has size at most `A(n,d,w)`. The
formal-papers analogue is `Coding.IsConstantWeightCode.card_le_maxConstantWeightCodeCard_fin`. -/
theorem card_le_maxConstWeightCode {n d w : ℕ} {C : Finset (Fin n → Bool)}
    (h : IsConstWeightCode C w d) : C.card ≤ maxConstWeightCode n d w :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- `Statement:` `A(n+1,d,w+1) ≤ A(n,d,w+1) + A(n,d,w)`. -/
theorem maxConstWeightCode_succ_le (n d w : ℕ) :
    maxConstWeightCode (n + 1) d (w + 1) ≤ maxConstWeightCode n d (w + 1) + maxConstWeightCode n d w := by
  unfold maxConstWeightCode
  refine Finset.sup_le fun C hC => ?_
  obtain ⟨h1, h0, hc⟩ := isConstWeightCode_firstLetterBranch (Finset.mem_filter.1 hC).2
  rw [hc, add_comm]
  exact Nat.add_le_add (card_le_maxConstWeightCode h0) (card_le_maxConstWeightCode h1)

-- Statement: CONTROLS by `decide`: `A(0,5,0) = 1`, `A(0,5,1) = 0`, `A(3,1,0) = 1`, `A(3,1,3) = 1`,
-- `A(3,0,1) = 3`.
example : maxConstWeightCode 0 5 0 = 1 := by decide
example : maxConstWeightCode 0 5 1 = 0 := by decide
example : maxConstWeightCode 3 1 0 = 1 := by decide
example : maxConstWeightCode 3 1 3 = 1 := by decide
example : maxConstWeightCode 3 0 1 = 3 := by decide

/-- `Statement:` `hammingDist x y ≤ weight x + weight y`. -/
theorem hammingDist_le_weight_add {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y ≤ weight x + weight y := by
  unfold hammingDist weight
  calc #{i | x i ≠ y i}
      ≤ ((Finset.univ.filter fun i => x i = true) ∪ (Finset.univ.filter fun i => y i = true)).card := by
        apply Finset.card_le_card; intro i
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        cases x i <;> cases y i <;> simp
    _ ≤ _ := Finset.card_union_le _ _

/-- `Statement:` if `2 * w < d`, a code of weight `w` and distance at least `d` has at most one
word. -/
theorem card_le_one_of_two_mul_lt {n : ℕ} {C : Finset (Fin n → Bool)} {w d : ℕ}
    (h : IsConstWeightCode C w d) (hd : 2 * w < d) : C.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have := h.2 x hx y hy hne
  have := hammingDist_le_weight_add x y
  rw [h.1 x hx, h.1 y hy] at this
  omega

/-! ### § V. Complement -/

/-- `Statement:` the complement of a binary word, every letter negated. -/
def complWord {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun i => !x i

/-- `Statement:` complementing both words keeps their Hamming distance (Mathlib's `hammingDist_comp`). -/
theorem hammingDist_complWord {n : ℕ} (x y : Fin n → Bool) :
    hammingDist (complWord x) (complWord y) = hammingDist x y :=
  hammingDist_comp (fun _ => Bool.not) (fun _ a b h => by simpa using h)

/-- `Statement:` `weight (complWord x) = n - weight x`. -/
theorem weight_complWord {n : ℕ} (x : Fin n → Bool) : weight (complWord x) = n - weight x := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have : weight (complWord x) = #{i | ¬ x i = true} := by
    unfold weight complWord; congr 1
  rw [this, weight]; omega

/-- `Statement:` complement, as an embedding of `Fin n → Bool` into itself. -/
def complEmb {n : ℕ} : (Fin n → Bool) ↪ (Fin n → Bool) :=
  ⟨complWord, fun x y hxy => funext fun i => by
    have := congrFun hxy i; simpa [complWord] using this⟩

/-- `Statement:` `complEmb x = complWord x`. -/
@[simp] theorem complEmb_apply {n : ℕ} (x : Fin n → Bool) : complEmb x = complWord x := rfl

/-- `Statement:` the complement of a code of weight `w` and distance at least `d` is a code of
weight `n - w` and distance at least `d`. -/
theorem isConstWeightCode_compl {n : ℕ} {C : Finset (Fin n → Bool)} {w d : ℕ}
    (h : IsConstWeightCode C w d) : IsConstWeightCode (C.map complEmb) (n - w) d := by
  obtain ⟨hw, hd⟩ := h
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [complEmb_apply, weight_complWord, hw x hx]
  · intro z hz z' hz' hne
    simp only [Finset.mem_map] at hz hz'
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hz'
    rw [complEmb_apply, complEmb_apply, hammingDist_complWord]
    exact hd x hx y hy (fun h => hne (h ▸ rfl))

/-! ### § VI. A record certificate: A(24,10,8) ≥ 39 -/

/-- `Statement:` the Hamming distance of two lists of letters, compared position by position up to
the shorter length. -/
def listHammingDist : List Bool → List Bool → ℕ
  | a :: l, b :: m => (if a = b then 0 else 1) + listHammingDist l m
  | _, _ => 0

/-- `Statement:` `hammingDist x y = listHammingDist (List.ofFn x) (List.ofFn y)`. -/
theorem hammingDist_eq_listHammingDist : ∀ {n : ℕ} (x y : Fin n → Bool),
    hammingDist x y = listHammingDist (List.ofFn x) (List.ofFn y)
  | 0, x, y => by simp [listHammingDist, hammingDist]
  | n + 1, x, y => by
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hammingDist_cons_cons,
        hammingDist_eq_listHammingDist (Fin.tail x) (Fin.tail y)]
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, listHammingDist]
      simp [add_comm]

/-- `Statement:` `weight x` is the number of `true` in `List.ofFn x`. -/
theorem weight_eq_count : ∀ {n : ℕ} (x : Fin n → Bool), weight x = (List.ofFn x).count true
  | 0, x => by simp [weight]
  | n + 1, x => by
      rw [← Fin.cons_self_tail x, weight_cons, weight_eq_count (Fin.tail x)]
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.count_cons]
      cases x 0 <;> simp

/-- `Statement:` the 39 words of `codes/24_10_8_39.txt` in `williamechols/cwc-seeded-tabu-search`
at commit `4f0bf18b` (CC0 1.0), one list per line of the file, `1` for the character `1`. -/
def echolsData : List (List ℕ) := [
  [0,1,0,0,1,1,0,0,0,1,0,0,1,0,1,0,0,1,0,1,0,0,0,0],
  [1,0,0,0,1,0,0,1,0,1,0,0,1,0,0,0,0,0,1,0,1,1,0,0],
  [1,1,0,1,1,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0],
  [1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,1,1,0,1,0,0],
  [0,1,0,0,0,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0],
  [0,1,0,1,0,0,0,0,1,1,0,0,0,0,0,1,0,0,1,1,0,0,1,0],
  [1,0,0,0,0,0,0,0,1,1,1,0,1,1,0,0,1,0,0,1,0,0,0,0],
  [1,0,0,0,1,1,1,0,0,0,0,1,0,0,1,1,0,0,0,0,1,0,0,0],
  [0,0,0,0,0,0,1,0,0,1,0,1,1,1,0,1,0,1,0,0,0,1,0,0],
  [0,0,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0,0,0,1,1],
  [0,1,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,1,0,0,1,1],
  [0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,1,0,1,1,0,1,1],
  [0,0,0,1,0,0,1,0,1,0,1,1,0,0,0,1,1,0,0,0,0,0,0,1],
  [0,0,0,1,1,0,0,1,1,0,0,0,0,0,1,0,1,0,0,1,1,0,0,0],
  [0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,1,0,0,0,1,0],
  [1,0,0,0,0,1,0,0,0,0,1,0,1,0,0,1,0,0,0,0,0,1,1,1],
  [1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,0,0,1,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,1,0,1,0,1,1,1,0],
  [0,1,1,0,1,0,1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,1],
  [0,0,1,1,0,1,0,0,0,1,0,0,1,0,0,0,1,0,0,0,1,0,1,0],
  [0,1,0,0,1,0,0,1,0,0,0,1,1,0,0,1,1,0,0,0,0,0,1,0],
  [0,1,1,0,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,0,1,1,0,0],
  [1,0,1,1,0,0,1,0,0,1,1,0,0,0,1,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,1,0,0,1,1,0,1,0,0,1,0,0,0,1,0,0,0,1,0,1],
  [0,1,0,1,0,0,0,0,0,0,1,0,1,1,1,1,0,0,0,0,1,0,0,0],
  [0,0,0,1,0,1,0,1,1,0,0,1,1,1,0,0,0,0,1,0,0,0,0,0],
  [0,1,0,0,0,0,1,1,0,1,0,0,0,1,1,0,1,0,1,0,0,0,0,0],
  [0,0,0,0,0,1,0,0,1,0,0,0,0,1,1,1,1,1,0,0,0,0,1,0],
  [1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,1,0,1,0,1,1,0],
  [0,0,1,1,1,0,0,0,0,0,1,1,1,0,0,0,0,0,0,1,0,1,0,0],
  [0,0,1,0,1,0,0,0,1,1,0,1,0,0,0,0,1,1,1,0,0,0,0,0],
  [0,0,0,1,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,1,0,1],
  [0,0,1,0,0,0,0,1,1,1,0,0,1,0,1,1,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1],
  [1,0,0,1,0,0,1,0,0,0,0,0,0,1,0,0,0,0,1,1,1,0,0,1],
  [0,0,0,0,0,1,0,1,0,0,1,0,0,0,0,1,0,1,1,1,1,0,0,0],
  [1,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,0],
  [0,1,0,1,0,1,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,1],
  [1,0,1,1,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,0,0,1,0,0]]

/-- `Statement:` `echolsData` with `1` read as `true` and every other entry as `false`. -/
def echolsLists : List (List Bool) := echolsData.map (List.map (· == 1))

/-- `Statement:` a list of letters read as a word of length `24`, `false` past its end. -/
def listToWord (l : List Bool) : Fin 24 → Bool := fun i => l.getD i false

/-- `Statement:` the Echols code, the words of `echolsLists` as a `Finset` of `Fin 24 → Bool`. -/
def echolsCode : Finset (Fin 24 → Bool) := (echolsLists.map listToWord).toFinset

/-- `Statement:` reading each list as a word and back gives `echolsLists`, by `decide`. -/
theorem echolsLists_ofFn : (echolsLists.map listToWord).map List.ofFn = echolsLists := by decide

/-- `Statement:` every list of `echolsLists` has `8` entries `true`, by `decide`. -/
theorem echolsLists_count : ∀ l ∈ echolsLists, l.count true = 8 := by decide

/-- `Statement:` distinct positions of `echolsLists` are at list Hamming distance at least `10`, and
the lists are pairwise distinct, by `decide`. -/
theorem echolsLists_dist : echolsLists.Pairwise (fun l m => 10 ≤ listHammingDist l m) ∧
    echolsLists.Nodup ∧ echolsLists.length = 39 := by decide

/-- `Statement:` the Echols code has `39` words, every word of weight `8`, distinct words at Hamming
distance at least `10`. -/
theorem echolsCode_spec : echolsCode.card = 39 ∧ IsConstWeightCode echolsCode 8 10 := by
  obtain ⟨hp, hn, hl⟩ := echolsLists_dist
  have hmem : ∀ x ∈ echolsCode, List.ofFn x ∈ echolsLists := fun x hx => by
    rw [← echolsLists_ofFn]; exact List.mem_map_of_mem (List.mem_toFinset.1 hx)
  have hnodup : (echolsLists.map listToWord).Nodup := by
    apply List.Nodup.of_map List.ofFn; rw [echolsLists_ofFn]; exact hn
  refine ⟨by rw [echolsCode, List.toFinset_card_of_nodup hnodup, List.length_map, hl],
    fun x hx => by rw [weight_eq_count]; exact echolsLists_count _ (hmem x hx), ?_⟩
  have hp' : (echolsLists.map listToWord).Pairwise (fun x y => 10 ≤ hammingDist x y) := by
    rw [← echolsLists_ofFn, List.pairwise_map] at hp
    exact hp.imp fun {x y} hxy => by rw [hammingDist_eq_listHammingDist]; exact hxy
  have : Std.Symm (fun x y : Fin 24 → Bool => 10 ≤ hammingDist x y) :=
    ⟨fun a b h => by rwa [hammingDist_comm]⟩
  intro x hx y hy hne
  exact hp'.forall (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy) hne

/-- `Statement:` `A(24,10,8) ≥ 39`. -/
theorem le_maxConstWeightCode_24_10_8 : 39 ≤ maxConstWeightCode 24 10 8 :=
  echolsCode_spec.1 ▸ card_le_maxConstWeightCode echolsCode_spec.2

end ZeroParadox.HistoryCode

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.HistoryCode
#print axioms weight
#print axioms IsConstWeightCode
#print axioms hammingDist_cons_cons
#print axioms hammingDist_cons_same
#print axioms hammingDist_cons_true_false
#print axioms weight_cons
#print axioms cons_is_pushHist_step
#print axioms consEmb
#print axioms consEmb_apply
#print axioms lengthen
#print axioms disjoint_lengthen
#print axioms card_lengthen
#print axioms isConstWeightCode_lengthen_iff
#print axioms firstLetterBranch
#print axioms lengthen_firstLetterBranch
#print axioms card_firstLetterBranch_add
#print axioms isConstWeightCode_firstLetterBranch
#print axioms isConstWeightCode_shorten
#print axioms card_shorten_of_all_false
#print axioms maxConstWeightCode
#print axioms card_le_maxConstWeightCode
#print axioms maxConstWeightCode_succ_le
#print axioms hammingDist_le_weight_add
#print axioms card_le_one_of_two_mul_lt
#print axioms complWord
#print axioms hammingDist_complWord
#print axioms weight_complWord
#print axioms complEmb
#print axioms complEmb_apply
#print axioms isConstWeightCode_compl
#print axioms listHammingDist
#print axioms hammingDist_eq_listHammingDist
#print axioms weight_eq_count
#print axioms echolsData
#print axioms echolsLists
#print axioms listToWord
#print axioms echolsCode
#print axioms echolsLists_ofFn
#print axioms echolsLists_count
#print axioms echolsLists_dist
#print axioms echolsCode_spec
#print axioms le_maxConstWeightCode_24_10_8
end PurityCheck
