-- choice as symmetry breaking, measured: for any self-map `σ`, `x` and `σ x` share a quotient class, and if `σ` fixes no point of a type with a point, no section is fixed by `σ`; under flips of each pair of `ι × Bool` (Russell's socks: pairs with nothing to tell their two elements apart; a flip records which pairs are swapped, as data with an action only, and nothing here relates it to the permutations of the second Fraenkel model), a selector over `T` is supported by a list iff the list meets every pair over `T`, so a finite subfamily's selector has a finite support and no selector over an unbounded `T ⊆ ℕ` has one; acting on tests `g : (ι → Bool) → β` by precomposition, `S` supports `g` iff `g` depends only on the coordinates `S` meets (Mathlib's `DependsOn`), and the test "some coordinate is `true`" has no finite support; no independence result.
import Mathlib.GroupTheory.GroupAction.Support
import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Finset.Defs
import Mathlib.Order.SetNotation

/-!
# Choice as symmetry breaking: invariant classes, unsupported selectors

## Engineer's Take

It's the entire difference between, and is close enough the same as being. I don't think that's
really going to add anything new content-wise in the project, but I thought that there surely must be
a way of representing that.

It really is a boundary of that value being continue monitoring forever or any other value. I think
that's where we're drawing the line, isn't it?

Choice is the movement from one instance that satisfies the conditions to all possible instances and
vice versa? we use that all over the place don't we? What happens if you allow all selectors methods
to be run at once? Sounds like we're defining choice.

(Tim's words, quoted verbatim from conversation, 2026-12-19.)

---

Formal Overview (AI-assisted), the fence, citations and prior art: the ride-along `ChoiceSymmetry.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

/-! ## § I. One pair: the class is invariant, no section is fixed -/

/-- `Statement:` the relation `y = σ x`; its quotient identifies `x` with `σ x`. -/
def SwapRel {X : Type*} (σ : X → X) (x y : X) : Prop := y = σ x

/-- `Statement:` the quotient map does not see `σ`: `x` and `σ x` have the same class. -/
theorem swapRel_mk_eq {X : Type*} (σ : X → X) (x : X) :
    Quot.mk (SwapRel σ) (σ x) = Quot.mk (SwapRel σ) x :=
  (@Quot.sound X (SwapRel σ) x (σ x) rfl).symm

/-- `Statement:` if `σ` fixes no point and `X` has a point, no section `s` of the quotient map
satisfies `σ ∘ s = s`. The section condition is not used: no point is fixed by `σ`, so no map into
`X` is. -/
theorem swapRel_no_invariant_section {X : Type*} (σ : X → X) (hfree : ∀ x, σ x ≠ x) (x : X) :
    ¬ ∃ s : Quot (SwapRel σ) → X, (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, σ (s q) = s q :=
  fun ⟨_, _, hs⟩ => hfree _ (hs (Quot.mk _ x))

-- Statement: `σ` need not be an involution or a bijection: `Nat.succ` fixes no point.
example : ¬ ∃ s : Quot (SwapRel Nat.succ) → ℕ,
    (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, Nat.succ (s q) = s q :=
  swapRel_no_invariant_section Nat.succ (fun x => Nat.succ_ne_self x) 0

/-- `Statement:` CONTROL: with `σ = id`, fixing every point, a section with `σ ∘ s = s` exists on
every type. -/
theorem swapRel_id_invariant_section (X : Type*) :
    ∃ s : Quot (SwapRel (id : X → X)) → X, (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, id (s q) = s q :=
  ⟨Quot.lift id (fun _ _ h => h.symm), fun q => Quot.inductionOn q (fun _ => rfl), fun _ => rfl⟩

/-- `Statement:` on `Bool` with `σ = not`, the constant `false` is a section, and `not` moves its
value at every class. -/
theorem swapRel_bool_section :
    ∃ s : Quot (SwapRel not) → Bool, (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, not (s q) ≠ s q := by
  refine ⟨fun _ => false, fun q => Quot.inductionOn q fun b => ?_, fun _ => Bool.not_ne_self _⟩
  cases b
  · rfl
  · exact (swapRel_mk_eq not false).symm

-- Statement: CONTROL: on `Empty`, `id` fixes no point and an invariant section exists, so the point
-- `x` in `swapRel_no_invariant_section` is needed.
example : (∀ x : Empty, id x ≠ x) ∧
    ∃ s : Quot (SwapRel (id : Empty → Empty)) → Empty,
      (∀ q, Quot.mk _ (s q) = q) ∧ ∀ q, id (s q) = s q :=
  ⟨fun x => x.elim, swapRel_id_invariant_section Empty⟩

/-! ## § II. The family of pairs: supports of selectors -/

/-- `Statement:` a flip of the pairs `{(i, false), (i, true)}` of `ι × Bool`: `bits i = true` swaps
the pair over `i`, `false` fixes it. A newtype over `ι → Bool`, data and not requirements. -/
structure PairFlip (ι : Type*) where
  /-- which pairs are swapped -/
  bits : ι → Bool

/-- `Statement:` a flip acts on `ι × Bool` by `(i, b) ↦ (i, xor b (bits i))`. -/
instance PairFlip.instSMulPair (ι : Type*) : SMul (PairFlip ι) (ι × Bool) :=
  ⟨fun π a => (a.1, xor a.2 (π.bits a.1))⟩

/-- `Statement:` a flip acts on a selector `g : T → Bool` over `T ⊆ ι`, read as the choice of
`(i, g i)` from the pair over `i`, by `(π • g) i = xor (g i) (bits i)`. -/
instance PairFlip.instSMulSelector (ι : Type*) (T : Set ι) : SMul (PairFlip ι) (T → Bool) :=
  ⟨fun π g i => xor (g i) (π.bits i)⟩

/-- `Statement:` a flip keeps every element in its pair: the index, the class, is unchanged. -/
theorem pairFlip_fst {ι : Type*} (π : PairFlip ι) (a : ι × Bool) : (π • a).1 = a.1 := rfl

/-- `Statement:` the action on selectors is the action on their chosen elements. -/
theorem pairFlip_graph {ι : Type*} (T : Set ι) (π : PairFlip ι) (g : T → Bool) (i : T) :
    ((i.1, (π • g) i) : ι × Bool) = π • ((i.1, g i) : ι × Bool) := rfl

/-- `Statement:` the flip of the pair over `i` alone. -/
def PairFlip.at {ι : Type*} [DecidableEq ι] (i : ι) : PairFlip ι := ⟨fun j => decide (j = i)⟩

-- The `DecidableEq` binder is kept on purpose: it builds the one-pair flip without `Classical.choice`.
set_option linter.unusedDecidableInType false in
/-- `Statement:` if `S` supports a selector over `T` (`MulAction.Supports`) and `i ∈ T`, then it is
not the case that both elements of the pair over `i` lie outside `S`. -/
theorem supports_meets_pair {ι : Type*} [DecidableEq ι] {T : Set ι} {S : Set (ι × Bool)}
    {g : T → Bool} (h : MulAction.Supports (PairFlip ι) S g) {i : ι} (hi : i ∈ T) :
    ¬ ∀ b, (i, b) ∉ S := by
  intro hno
  have hfix : ∀ ⦃a⦄, a ∈ S → PairFlip.at i • a = a := by
    intro a ha
    have hne : a.1 ≠ i := fun e => hno a.2 (e ▸ ha)
    show ((a.1, xor a.2 (decide (a.1 = i))) : ι × Bool) = a
    rw [decide_eq_false hne, Bool.xor_false]
  have e := congrFun (h (PairFlip.at i) hfix) ⟨i, hi⟩
  change xor (g ⟨i, hi⟩) (decide (i = i)) = g ⟨i, hi⟩ at e
  rw [decide_eq_true rfl] at e
  cases hg : g ⟨i, hi⟩ <;> rw [hg] at e <;> exact absurd e (by decide)

-- Statement: over `T` with a point `i`, no selector is fixed by every flip: `supports_meets_pair`
-- at the empty support.
example {ι : Type*} [DecidableEq ι] {T : Set ι} {i : ι} (hi : i ∈ T) (g : T → Bool) :
    ¬ ∀ π : PairFlip ι, π • g = g :=
  fun h => supports_meets_pair (S := ∅) (fun π _ => h π) hi (fun _ hb => hb)

-- Statement: the flip of the pair over `i ∈ T` moves every selector over `T`.
example {ι : Type*} [DecidableEq ι] {T : Set ι} {i : ι} (hi : i ∈ T) (g : T → Bool) :
    PairFlip.at i • g ≠ g := by
  intro h
  have e := congrFun h ⟨i, hi⟩
  change xor (g ⟨i, hi⟩) (decide (i = i)) = g ⟨i, hi⟩ at e
  rw [decide_eq_true rfl] at e
  cases hg : g ⟨i, hi⟩ <;> rw [hg] at e <;> exact absurd e (by decide)

-- Statement: the boundary: over the empty index set, every flip fixes every selector.
example {ι : Type*} (g : (∅ : Set ι) → Bool) (π : PairFlip ι) : π • g = g :=
  funext fun i => i.2.elim

-- Statement: CARRIER: some selector over `T` is fixed by every flip iff `T` is empty.
example {ι : Type*} [DecidableEq ι] (T : Set ι) :
    (∃ g : T → Bool, ∀ π : PairFlip ι, π • g = g) ↔ T = ∅ := by
  refine ⟨fun ⟨g, hg⟩ => Set.eq_empty_iff_forall_notMem.2 fun i hi =>
    supports_meets_pair (S := ∅) (fun π _ => hg π) hi (fun _ hb => hb), ?_⟩
  rintro rfl
  exact ⟨fun _ => false, fun _ => funext fun i => i.2.elim⟩

/-- `Statement:` a set meeting the pair over every `i ∈ T` supports every selector over `T`. -/
theorem supports_of_meets_pairs {ι : Type*} (T : Set ι) (S : Set (ι × Bool)) (g : T → Bool)
    (h : ∀ i ∈ T, ∃ b, (i, b) ∈ S) : MulAction.Supports (PairFlip ι) S g := by
  intro π hπ
  funext j
  obtain ⟨b, hb⟩ := h j.1 j.2
  have e : (π • ((j.1, b) : ι × Bool)) = (j.1, b) := hπ hb
  have e2 : xor b (π.bits j.1) = b := congrArg Prod.snd e
  have e3 : π.bits j.1 = false := by
    cases hpb : π.bits j.1 <;> cases b <;> simp_all
  show xor (g j) (π.bits j.1) = g j
  rw [e3, Bool.xor_false]

-- The `DecidableEq` binder is kept on purpose: it builds the one-pair flip and decides list
-- membership without `Classical.choice`.
set_option linter.unusedDecidableInType false in
/-- `Statement:` the elements of a list `S` support a selector over `T` iff `S` meets the pair over
every `i ∈ T`. -/
theorem supports_list_iff {ι : Type*} [DecidableEq ι] (T : Set ι) (S : List (ι × Bool))
    (g : T → Bool) :
    MulAction.Supports (PairFlip ι) {a | a ∈ S} g ↔ ∀ i ∈ T, ∃ b, (i, b) ∈ S := by
  refine ⟨fun h i hi => ?_, fun h => supports_of_meets_pairs T _ g h⟩
  have hm := supports_meets_pair h hi
  rcases Decidable.em ((i, false) ∈ S) with h0 | h0
  · exact ⟨false, h0⟩
  · rcases Decidable.em ((i, true) ∈ S) with h1 | h1
    · exact ⟨true, h1⟩
    · exact absurd (fun b => by cases b <;> assumption) hm

-- Statement: the empty list supports a selector over `T` iff `T` is empty.
example {ι : Type*} [DecidableEq ι] (T : Set ι) (g : T → Bool) :
    MulAction.Supports (PairFlip ι) {a | a ∈ ([] : List (ι × Bool))} g ↔ ∀ i ∈ T, False :=
  (supports_list_iff T [] g).trans
    ⟨fun h i hi => absurd (h i hi) fun ⟨_, hb⟩ => List.not_mem_nil hb, fun h i hi => (h i hi).elim⟩

/-- `Statement:` a selector over the indices in a list `T` is supported by the list of the elements
`(i, false)`, `i ∈ T`. -/
theorem supports_finite_subfamily {ι : Type*} (T : List ι) (g : ↥{i | i ∈ T} → Bool) :
    MulAction.Supports (PairFlip ι) {a | a ∈ T.map fun i => ((i, false) : ι × Bool)} g :=
  supports_of_meets_pairs _ _ g fun _ hi =>
    ⟨false, List.mem_map_of_mem (f := fun i => ((i, false) : ι × Bool)) hi⟩

/-- `Statement:` every list in `ℕ × Bool` has a strict upper bound on its first coordinates. -/
theorem exists_fst_bound_list : ∀ l : List (ℕ × Bool), ∃ n, ∀ a ∈ l, a.1 < n
  | [] => ⟨0, fun _ ha => absurd ha List.not_mem_nil⟩
  | x :: l => by
    obtain ⟨n, hn⟩ := exists_fst_bound_list l
    refine ⟨n + x.1 + 1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | h
    · exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
    · exact Nat.lt_succ_of_le (Nat.le_add_right_of_le (Nat.le_of_lt (hn a h)))

/-- `Statement:` for `T ⊆ ℕ` unbounded, no list supports a selector over `T`. -/
theorem not_supports_of_unbounded {T : Set ℕ} (hT : ∀ N, ∃ n ∈ T, N ≤ n) (S : List (ℕ × Bool))
    (g : T → Bool) : ¬ MulAction.Supports (PairFlip ℕ) {a | a ∈ S} g := by
  intro h
  obtain ⟨N, hN⟩ := exists_fst_bound_list S
  obtain ⟨n, hn, hNn⟩ := hT N
  obtain ⟨b, hb⟩ := (supports_list_iff T S g).1 h n hn
  exact absurd (hN _ hb) (Nat.not_lt.2 hNn)

/-- `Statement:` no list supports a selector of the whole family of pairs over `ℕ`. -/
theorem not_supports_nat (S : List (ℕ × Bool)) (f : ↥(Set.univ : Set ℕ) → Bool) :
    ¬ MulAction.Supports (PairFlip ℕ) {a | a ∈ S} f :=
  not_supports_of_unbounded (fun N => ⟨N, trivial, le_rfl⟩) S f

/-- `Statement:` no `Finset` supports a selector of the whole family of pairs over `ℕ`. -/
theorem not_supports_finset_nat (S : Finset (ℕ × Bool)) (f : ↥(Set.univ : Set ℕ) → Bool) :
    ¬ MulAction.Supports (PairFlip ℕ) (S : Set (ℕ × Bool)) f := by
  obtain ⟨s, _⟩ := S
  induction s using Quot.inductionOn with
  | h l =>
    intro h
    exact not_supports_nat l f fun π hπ => h π fun a ha => hπ (Multiset.mem_coe.1 ha)

/-- `Statement:` the restatement of `not_supports_finset_nat` with membership in the underlying
multiset `S.val`: no `Finset`'s multiset of elements supports a selector of the whole family over
`ℕ`. -/
theorem not_supports_finset_val_nat (S : Finset (ℕ × Bool)) (f : ↥(Set.univ : Set ℕ) → Bool) :
    ¬ MulAction.Supports (PairFlip ℕ) {a | a ∈ S.val} f := by
  obtain ⟨s, _⟩ := S
  induction s using Quot.inductionOn with
  | h l =>
    intro h
    exact not_supports_nat l f fun π hπ => h π fun a ha => hπ (Multiset.mem_coe.2 ha)

/-- `Statement:` the statement of `not_supports_finset_val_nat`, as a bare proposition (its
statement control). -/
def notSupportsFinsetValNatStatement : Prop :=
  ∀ (S : Finset (ℕ × Bool)) (f : ↥(Set.univ : Set ℕ) → Bool),
    ¬ MulAction.Supports (PairFlip ℕ) {a | a ∈ S.val} f

/-- `Statement:` the statement of `not_supports_finset_nat`, as a bare proposition (its statement
control). -/
def notSupportsFinsetNatStatement : Prop :=
  ∀ (S : Finset (ℕ × Bool)) (f : ↥(Set.univ : Set ℕ) → Bool),
    ¬ MulAction.Supports (PairFlip ℕ) (S : Set (ℕ × Bool)) f

/-- `Statement:` the statement of `not_supports_nat`, as a bare proposition (its statement
control). -/
def notSupportsNatStatement : Prop :=
  ∀ (S : List (ℕ × Bool)) (f : ↥(Set.univ : Set ℕ) → Bool),
    ¬ MulAction.Supports (PairFlip ℕ) {a | a ∈ S} f

-- Statement: CONTROL: under the trivial action, which fixes every element, the empty set supports
-- every selector of the family over `ℕ`.
example (f : ↥(Set.univ : Set ℕ) → Bool) :
    letI : SMul Unit (ℕ × Bool) := ⟨fun _ a => a⟩
    letI : SMul Unit (↥(Set.univ : Set ℕ) → Bool) := ⟨fun _ g => g⟩
    MulAction.Supports Unit (∅ : Set (ℕ × Bool)) f :=
  fun _ _ => rfl

/-! ## § III. Tests on tapes: support is dependence -/

/-- `Statement:` a flip acts on a test `g : (ι → Bool) → β` by precomposition,
`(π • g) w = g (fun i => xor (w i) (bits i))`. -/
instance PairFlip.instSMulTest (ι β : Type*) : SMul (PairFlip ι) ((ι → Bool) → β) :=
  ⟨fun π g w => g fun i => xor (w i) (π.bits i)⟩

/-- `Statement:` `S` supports a test `g` iff `g` depends only on the coordinates `S` meets: tapes
agreeing at every `i` with some `(i, b) ∈ S` get the same value (Mathlib's `DependsOn`). -/
theorem supports_iff_dependsOn {ι β : Type*} (S : Set (ι × Bool)) (g : (ι → Bool) → β) :
    MulAction.Supports (PairFlip ι) S g ↔ DependsOn g (Prod.fst '' S) := by
  constructor
  · intro h w w' hww'
    have hfix : ∀ ⦃a⦄, a ∈ S → (⟨fun i => xor (w i) (w' i)⟩ : PairFlip ι) • a = a := by
      intro a ha
      show ((a.1, xor a.2 (xor (w a.1) (w' a.1))) : ι × Bool) = a
      rw [hww' a.1 ⟨a, ha, rfl⟩, Bool.xor_self, Bool.xor_false]
    have e := congrFun (h _ hfix) w
    change g (fun i => xor (w i) (xor (w i) (w' i))) = g w at e
    rw [← e]
    congr 1
    funext i
    cases w i <;> cases w' i <;> rfl
  · intro h π hπ
    funext w
    show g (fun i => xor (w i) (π.bits i)) = g w
    refine h fun i ⟨a, ha, hai⟩ => ?_
    subst hai
    have e2 : xor a.2 (π.bits a.1) = a.2 := congrArg Prod.snd (hπ ha)
    have e3 : π.bits a.1 = false := by
      cases hpb : π.bits a.1 <;> cases hb : a.2 <;> simp_all
    show xor (w a.1) (π.bits a.1) = w a.1
    rw [e3, Bool.xor_false]

/-- `Statement:` if `f w = true ↔ ∃ k, w k = true` for every tape `w`, no list supports `f`: the
all-`false` tape, ⊥ of `ℕ → Bool` (pointwise order), and the tape `true` only at a bound of the
list's coordinates agree on them and get different values. -/
theorem not_supports_fires_once (f : (ℕ → Bool) → Bool)
    (hf : ∀ w, f w = true ↔ ∃ k, w k = true) (S : List (ℕ × Bool)) :
    ¬ MulAction.Supports (PairFlip ℕ) {a | a ∈ S} f := by
  intro h
  obtain ⟨N, hN⟩ := exists_fst_bound_list S
  have e := (supports_iff_dependsOn _ f).1 h (x := fun _ => false) (y := fun k => decide (k = N))
    (fun i ⟨a, ha, hai⟩ => by
      subst hai
      show false = decide (a.1 = N)
      rw [decide_eq_false (Nat.ne_of_lt (hN a ha))])
  have h1 : f (fun k => decide (k = N)) = true := (hf _).2 ⟨N, decide_eq_true rfl⟩
  have h0 : f (fun _ => false) = false := by
    cases hb : f (fun _ => false)
    · rfl
    · obtain ⟨k, hk⟩ := (hf _).1 hb; cases hk
  rw [e, h1] at h0; cases h0

-- Statement: CONTROL: the empty set supports every constant test.
example {ι β : Type*} (b : β) :
    MulAction.Supports (PairFlip ι) (∅ : Set (ι × Bool)) (fun _ : ι → Bool => b) :=
  (supports_iff_dependsOn _ _).2 fun _ _ _ => rfl

-- Statement: a test the empty set supports is constant.
example {ι β : Type*} (g : (ι → Bool) → β)
    (h : MulAction.Supports (PairFlip ι) (∅ : Set (ι × Bool)) g) (w w' : ι → Bool) : g w = g w' :=
  (((supports_iff_dependsOn _ g).1 h).mono (Set.image_empty Prod.fst).subset).empty w w'

-- Statement: CONTROL: "fired at stage 0", `w ↦ w 0`, is supported by the one-element list
-- `[(0, false)]`.
example : MulAction.Supports (PairFlip ℕ) {a | a ∈ [((0 : ℕ), false)]} fun w : ℕ → Bool => w 0 :=
  (supports_iff_dependsOn _ _).2 (by
    intro x y h
    exact h 0 ⟨((0 : ℕ), false), List.mem_singleton_self _, rfl⟩)

end ZeroParadox

section PurityCheck
open ZeroParadox
#print axioms SwapRel
#print axioms swapRel_mk_eq
#print axioms swapRel_no_invariant_section
#print axioms swapRel_id_invariant_section
#print axioms swapRel_bool_section
#print axioms PairFlip
#print axioms PairFlip.instSMulPair
#print axioms PairFlip.instSMulSelector
#print axioms pairFlip_fst
#print axioms pairFlip_graph
#print axioms PairFlip.at
#print axioms supports_meets_pair
#print axioms supports_of_meets_pairs
#print axioms supports_list_iff
#print axioms supports_finite_subfamily
#print axioms exists_fst_bound_list
#print axioms not_supports_of_unbounded
#print axioms not_supports_nat
#print axioms not_supports_finset_nat
#print axioms not_supports_finset_val_nat
-- The statement controls: the `Finset` form's statement carries `Classical.choice` through
-- `Finset.instSetLike` (printed next), so `not_supports_finset_nat` is STATEMENT-CARRIED; the list
-- form's statement and the restatement over `S.val` do not.
#print axioms notSupportsFinsetNatStatement
#print axioms notSupportsFinsetValNatStatement
#print axioms notSupportsNatStatement
#print axioms PairFlip.instSMulTest
#print axioms supports_iff_dependsOn
#print axioms not_supports_fires_once
#print axioms Finset.instSetLike
#print axioms MulAction.Supports
end PurityCheck
