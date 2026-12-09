-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): for routes ℕ → β, two routes in the cylinder set of `x` at depth `n` that differ at position `n` exist iff β is nontrivial; in Cantor space ℕ → Bool, at every node every route of the cylinder set agrees with `x` below `n` and two of them differ at `n`; the plays following all policies from a node fill its cylinder set, and stepping one level deeper commutes with playing exactly along the policy's letter. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.DieBranches
import ZeroParadox.Computability.OffsetReader
import ZeroParadox.Category.IgnoranceSeam
import ZeroParadox.Valuation.DoublingAndTree
import Mathlib.Order.LatticeIntervals
import Mathlib.SetTheory.Descriptive.Tree
import Mathlib.Tactic

/-!
# Cylinder sets: agreement below the node, a branch at the next position, and the play from a node following a policy

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
§ I pointers; § II the full tree on `β` splits at every node iff `β` is nontrivial, with the `Unit`
control; § III both at every node of Cantor space; § IV the play from a node following a policy; § V one
level deeper against playing; § VI depth-`n` words that no path begins with. Long form: `AgreementPoint.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open PiNat Function

/-! ### § I. Already stated: pointers -/

-- Statement: Mathlib, a route lies in the cylinder set of `x` at depth `n` iff it agrees with `x`
--   below `n`, for any letter type.
#check @PiNat.mem_cylinder_iff
-- Statement: Mathlib, the depth-0 cylinder set is all of the route space (the root).
#check @PiNat.cylinder_zero
-- Statement: Mathlib, cylinder sets shrink as the depth grows.
#check @PiNat.cylinder_anti
-- Statement: Mathlib, any `a` is ⊥ of `Set.Ici a`, in any preorder.
#check @Set.Ici.coe_bot
-- Statement: the empty word is ⊥ of the prefix order `PrefixHist`
--   (`ZeroParadox/Computability/OffsetReader.lean` § V).
#check (inferInstance : OrderBot (PrefixHist Bool))
-- Statement: the first `m` letters of `s` are a prefix of the first `n` of `t` iff `m ≤ n` and `s`, `t`
--   agree below `m`; at `m = n` the right side is `PiNat.mem_cylinder_iff`'s condition, and
--   `tapePrefix s 0` is the empty word (`ZeroParadox/Order/DieBranches.lean` § I).
#check @tapePrefix_prefix_iff
-- Statement: one digit covers the empty word in the prefix order
--   (`ZeroParadox/Category/IgnoranceSeam.lean` § VII).
#check @first_digit_covers
-- Statement: two points of `BTree` below a common point are comparable.
#check @btree_down_chain
-- Statement: given `f` carrying `L` as the prefix order, some other branch agrees with that of `s`
--   at depths `0..n`.
#check @wordBranch_near
-- Statement: Mathlib, the residual tree at a node `x`, regarding `x` as the new root.
#check @Descriptive.Tree.subAt

/-! ### § II. The next position -/

-- Reading: standard name: the full tree on `β` is perfect, every node a splitting node, iff `β` is
--   nontrivial; closest formal, `Descriptive.Tree.isSacksTree_top` (google-deepmind/formal-papers@e40841e,
--   `PaperLib/SetTheory/Descriptive/SacksTree.lean`, the `Nontrivial` direction).

/-- `Statement:` there exist two routes in the cylinder set of `x : ℕ → β` at depth `n` that differ at
position `n` iff `β` is nontrivial; both directions. -/
theorem cylinder_next_differs_iff {β : Type*} (x : ℕ → β) (n : ℕ) :
    (∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n) ↔ Nontrivial β := by
  constructor
  · rintro ⟨y, -, z, -, h⟩
    exact ⟨⟨y n, z n, h⟩⟩
  · intro hβ
    obtain ⟨a, b, hab⟩ := exists_pair_ne β
    refine ⟨Function.update x n a, ?_, Function.update x n b, ?_, by simpa using hab⟩ <;>
    · exact mem_cylinder_iff.2 fun i hi => Function.update_of_ne (by omega) _ _

/-- `Statement:` in Cantor space `ℕ → Bool`, there exist two routes in the cylinder set of `x` at depth
`n` that differ at position `n`. -/
theorem cylinder_next_differs (x : ℕ → Bool) (n : ℕ) :
    ∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n :=
  (cylinder_next_differs_iff x n).2 inferInstance

/-- `Statement:` CONTROL, for routes `ℕ → Unit` no two routes in a cylinder set differ at the next
position. -/
theorem cylinder_next_forced (x : ℕ → Unit) (n : ℕ) :
    ¬ ∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n := by
  rintro ⟨y, -, z, -, h⟩
  exact h rfl

/-! ### § III. At every node -/

/-- `Statement:` for every `x : ℕ → Bool` and every depth `n`, every route in the cylinder set of `x`
at depth `n` agrees with `x` below `n` (`PiNat.mem_cylinder_iff`, any letter type), and there exist two
of them that differ at position `n`. -/
theorem cylinder_agree_and_branch (x : ℕ → Bool) (n : ℕ) :
    (∀ y ∈ cylinder x n, ∀ i < n, y i = x i) ∧
      ∃ y ∈ cylinder x n, ∃ z ∈ cylinder x n, y n ≠ z n :=
  ⟨fun _ hy => mem_cylinder_iff.1 hy, cylinder_next_differs x n⟩

-- Reading: the root of the word tree, the empty word, is ⊥ of the prefix order; Tim's name for it is
--   "agreement point" (2026-12-07): every route passes through it, and which branch comes next is
--   undetermined. A node, taken as a start, is ⊥ of its own `Set.Ici` in the prefix order. This is not
--   `ZeroParadox/Information/Dial.lean` § X's "every tape is a local bottom", where a ROUTE is sent to
--   ⊥ of `ℕ → Bool` by `xorOffset` in the pointwise order.

/-! ### § IV. The play from a node following a policy -/

-- Reading: standard name: a policy `σ : List β → β` is a strategy in a one-player Gale–Stewart game and
--   `cylResolve σ y n` the play from position `res y n` following it. The two-player twin is
--   `Descriptive.strategicPlay`, with uniqueness `eq_strategicPlay_of_followsOne_of_followsTwo`, and the
--   length-indexed witness sits in the definition `playAgainstTwo`, which `eq_playAgainstTwo_of_followsTwo`
--   uses (google-deepmind/formal-papers@92f7e90c,
--   `PaperLib/SetTheory/FineStructureDeterminacy/GaleStewart/Basic.lean`); its plays start at `[]`. The
--   policy-free counterpart of `range_cylResolve` is `Cslib.ωSequence.cylinder_eq_prepend_range`
--   (leanprover/cslib@573984db, `Cslib/Foundations/Data/OmegaSequence/Topology.lean`).

section Play
variable {β : Type*}

/-- `Statement:` the reversed history of `cylResolve σ y n`: below `n` copy `y`, from `n` on ask `σ`. -/
def cylResolveHist (σ : List β → β) (y : ℕ → β) (n : ℕ) : ℕ → List β
  | 0 => []
  | k + 1 => (if k < n then y k else σ (cylResolveHist σ y n k)) :: cylResolveHist σ y n k

/-- `Statement:` the play from the depth-`n` node of `y` following `σ`: `y k` below `n`, from `n` on
`σ` of the reversed history. -/
def cylResolve (σ : List β → β) (y : ℕ → β) (n : ℕ) : ℕ → β :=
  fun k => if k < n then y k else σ (cylResolveHist σ y n k)

/-- `Statement:` `z` follows `σ` from depth `n`: from position `n` on, each letter is `σ` of the reversed
history `PiNat.res z k`. -/
def FollowsFrom (σ : List β → β) (n : ℕ) (z : ℕ → β) : Prop :=
  ∀ k, n ≤ k → z k = σ (res z k)

/-- `Statement:` the reversed history of the play is `cylResolveHist`. -/
theorem res_cylResolve (σ : List β → β) (y : ℕ → β) (n k : ℕ) :
    res (cylResolve σ y n) k = cylResolveHist σ y n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [res_succ, ih]; rfl

/-- `Statement:` the play follows `σ` from depth `n`. -/
theorem cylResolve_followsFrom (σ : List β → β) (y : ℕ → β) (n : ℕ) :
    FollowsFrom σ n (cylResolve σ y n) := fun k hk => by
  rw [res_cylResolve]; simp [cylResolve, show ¬ k < n by omega]

/-- `Statement:` the play lies in the cylinder set of `y` at depth `n`. -/
theorem cylResolve_mem_cylinder (σ : List β → β) (y : ℕ → β) (n : ℕ) :
    cylResolve σ y n ∈ cylinder y n :=
  mem_cylinder_iff.2 fun i hi => by simp [cylResolve, hi]

/-- `Statement:` a route in the cylinder set of `y` at depth `n` that follows `σ` from `n` is the play. -/
theorem eq_cylResolve_of_followsFrom (σ : List β → β) (y z : ℕ → β) (n : ℕ)
    (hz : z ∈ cylinder y n) (hf : FollowsFrom σ n z) : z = cylResolve σ y n := by
  have key : ∀ k, res z k = res (cylResolve σ y n) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [res_succ, res_succ, ih]
      congr 1
      by_cases hk : k < n
      · rw [mem_cylinder_iff.1 hz k hk]; simp [cylResolve, hk]
      · rw [hf k (by omega), ih, cylResolve_followsFrom σ y n k (by omega)]
  funext k
  have := congrArg List.head? (key (k + 1))
  simpa [res_succ] using this

/-- `Statement:` every route `z` in the cylinder set is the play of the policy `w ↦ z w.length`. -/
theorem cylResolve_copy_eq (y z : ℕ → β) (n : ℕ) (hz : z ∈ cylinder y n) :
    cylResolve (fun w => z w.length) y n = z :=
  (eq_cylResolve_of_followsFrom _ y z n hz fun k _ => by rw [res_length]).symm

/-- `Statement:` the plays over all policies from the depth-`n` node of `y` are exactly its cylinder set. -/
theorem range_cylResolve (y : ℕ → β) (n : ℕ) :
    Set.range (fun σ : List β → β => cylResolve σ y n) = cylinder y n :=
  Set.ext fun z => ⟨fun ⟨σ, h⟩ => h ▸ cylResolve_mem_cylinder σ y n,
    fun hz => ⟨_, cylResolve_copy_eq y z n hz⟩⟩

/-- `Statement:` the letters at position `n` over all policies are all of `β`. -/
theorem range_cylResolve_next (y : ℕ → β) (n : ℕ) :
    Set.range (fun σ : List β → β => cylResolve σ y n n) = Set.univ :=
  Set.eq_univ_of_forall fun b => ⟨fun _ => b, by simp [cylResolve]⟩

/-- `Statement:` for every `σ`, the plays from `y` and `z` at depth `n` agree iff `z` lies in the
cylinder set of `y` at depth `n`; both directions. -/
theorem cylResolve_eq_iff (σ : List β → β) (y z : ℕ → β) (n : ℕ) :
    cylResolve σ y n = cylResolve σ z n ↔ z ∈ cylinder y n := by
  constructor
  · intro h
    exact mem_cylinder_iff.2 fun i hi => by
      have := congrFun h i; simp [cylResolve, hi] at this; exact this.symm
  · intro hz
    refine (eq_cylResolve_of_followsFrom σ y _ n (mem_cylinder_iff.2 fun i hi => ?_)
      (cylResolve_followsFrom σ z n)).symm
    rw [mem_cylinder_iff.1 (cylResolve_mem_cylinder σ z n) i hi, mem_cylinder_iff.1 hz i hi]

/-- `Statement:` `y ↦ cylResolve σ y n` is idempotent. -/
theorem cylResolve_idem (σ : List β → β) (n : ℕ) (y : ℕ → β) :
    cylResolve σ (cylResolve σ y n) n = cylResolve σ y n :=
  (cylResolve_eq_iff σ _ _ n).2 (mem_cylinder_iff.2 fun i hi => by simp [cylResolve, hi])

/-- `Statement:` the die motion with UP `y ↦ cylResolve σ y n` and step relation `st`. -/
def cylResolveMotion (σ : List β → β) (n : ℕ) (st : (ℕ → β) → (ℕ → β) → Prop) : Motion (ℕ → β) :=
  Motion.ofTotal (fun y => cylResolve σ y n) (cylResolve_idem σ n) st

/-- `Statement:` the landings of `cylResolveMotion σ n st` are the routes following `σ` from depth `n`;
both directions. -/
theorem cylResolveMotion_isLanding_iff (σ : List β → β) (n : ℕ) (st) (z : ℕ → β) :
    (cylResolveMotion σ n st).IsLanding z ↔ FollowsFrom σ n z := by
  rw [cylResolveMotion, Motion.isLanding_ofTotal_iff]
  constructor
  · intro h; rw [← h]; exact cylResolve_followsFrom σ z n
  · intro h; exact (eq_cylResolve_of_followsFrom σ z z n (self_mem_cylinder z n) h).symm

/-- `Statement:` the constant policy `false` keeps the first `n` letters, then `false`. -/
theorem cylResolve_const_false (y : ℕ → Bool) (n : ℕ) :
    cylResolve (fun _ => false) y n = fun k => if k < n then y k else false := rfl

/-- `Statement:` over `Bool`, the constant policies `false` and `true` give different plays from every node. -/
theorem cylResolve_branches_bool (y : ℕ → Bool) (n : ℕ) :
    cylResolve (fun _ => false) y n ≠ cylResolve (fun _ => true) y n := fun h => by
  have := congrFun h n; simp [cylResolve] at this

/-- `Statement:` CONTROL, over `Unit` every policy gives the same play. -/
theorem cylResolve_forced_unit (σ σ' : List Unit → Unit) (y : ℕ → Unit) (n : ℕ) :
    cylResolve σ y n = cylResolve σ' y n := Subsingleton.elim _ _

-- `Statement:` CONTROL, over `Fin 3` three constant policies give three distinct letters at position `n`.
example (y : ℕ → Fin 3) (n : ℕ) :
    cylResolve (fun _ => 0) y n n ≠ cylResolve (fun _ => 1) y n n ∧
    cylResolve (fun _ => 0) y n n ≠ cylResolve (fun _ => 2) y n n ∧
    cylResolve (fun _ => 1) y n n ≠ cylResolve (fun _ => 2) y n n := by
  simp [cylResolve]

-- `Statement:` CONTROL, the UP is not the identity: over `Bool` it moves the all-`true` route.
example : cylResolve (fun _ => false) (fun _ => true) 0 ≠ (fun _ => true) := fun h => by
  have := congrFun h 0; simp [cylResolve] at this

-- Reading: one UP per `σ`, each with the same collapse (`cylResolve_eq_iff`, every `σ`); over `Bool`
--   the two constant policies have different landings (`cylResolve_branches_bool`); floor and nearest
--   rounding on ℝ are the other pole, same landings and different collapse
--   (`floor_round_same_landings_different_collapse`, `ZeroParadox/Category/RoundingDie.lean`).

/-! ### § V. One level deeper against playing -/

-- Statement: Mathlib, the depth-`n` cylinder set is the union over letters of its depth-`n + 1` children.
#check @PiNat.iUnion_cylinder_update

/-- `Statement:` below the depth the play copies `y`. -/
theorem cylResolve_of_lt (σ : List β → β) (y : ℕ → β) {n k : ℕ} (h : k < n) :
    cylResolve σ y n k = y k := by simp [cylResolve, h]

/-- `Statement:` the depth-`n` history of the play is that of `y`. -/
theorem res_cylResolve_self (σ : List β → β) (y : ℕ → β) (n : ℕ) :
    res (cylResolve σ y n) n = res y n :=
  res_eq_res.2 fun _ hm => mem_cylinder_iff.1 (cylResolve_mem_cylinder σ y n) _ hm

/-- `Statement:` at position `n` the play takes `σ (res y n)`. -/
theorem cylResolve_at (σ : List β → β) (y : ℕ → β) (n : ℕ) :
    cylResolve σ y n n = σ (res y n) := by
  rw [cylResolve_followsFrom σ y n n le_rfl, res_cylResolve_self]

/-- `Statement:` one level deeper along `σ`'s own letter, then playing `σ`, is the play of `σ` from the
node. -/
theorem cylSquare_commutes (σ : List β → β) (y : ℕ → β) (n : ℕ) :
    cylResolve σ (update y n (σ (res y n))) (n + 1) = cylResolve σ y n := by
  refine (eq_cylResolve_of_followsFrom σ _ _ (n + 1) (mem_cylinder_iff.2 fun i hi => ?_)
    fun k hk => cylResolve_followsFrom σ y n k (by omega)).symm
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · rw [update_of_ne h.ne]; simp [cylResolve, h]
  · rw [update_self, cylResolve_at]

/-- `Statement:` one level deeper along `a`, then playing `σ`, is the play of `σ` from the node iff
`a = σ (res y n)`; both directions. -/
theorem cylSquare_iff (σ : List β → β) (y : ℕ → β) (n : ℕ) (a : β) :
    cylResolve σ (update y n a) (n + 1) = cylResolve σ y n ↔ a = σ (res y n) := by
  constructor
  · intro h
    have := congrFun h n
    rwa [cylResolve_at, cylResolve_of_lt σ _ (Nat.lt_succ_self n), update_self] at this
  · rintro rfl; exact cylSquare_commutes σ y n

/-- `Statement:` for `a ≠ σ (res y n)`, the play from the `a`-child lies in the cylinder set of `y` at
depth `n` and not in that of the `σ`-play at depth `n + 1`. -/
theorem cylSquare_off_choice_sibling (σ : List β → β) (y : ℕ → β) (n : ℕ) {a : β}
    (ha : a ≠ σ (res y n)) :
    cylResolve σ (update y n a) (n + 1) ∈ cylinder y n ∧
      cylResolve σ (update y n a) (n + 1) ∉ cylinder (cylResolve σ y n) (n + 1) := by
  refine ⟨cylinder_anti _ (Nat.le_succ n) (cylResolve_mem_cylinder σ _ _) |> fun h =>
    mem_cylinder_iff.2 fun i hi => by
      rw [mem_cylinder_iff.1 h i hi, update_of_ne hi.ne], fun h => ha ?_⟩
  have := mem_cylinder_iff.1 h n (Nat.lt_succ_self n)
  rwa [cylResolve_at, cylResolve_of_lt σ _ (Nat.lt_succ_self n), update_self] at this

/-- `Statement:` the plays over all policies from depth `n` are the union over letters `a` of the plays
over all policies from the `a`-child at depth `n + 1`. -/
theorem range_cylResolve_eq_iUnion (y : ℕ → β) (n : ℕ) :
    Set.range (fun σ : List β → β => cylResolve σ y n) =
      ⋃ a : β, Set.range (fun σ : List β → β => cylResolve σ (update y n a) (n + 1)) := by
  simp only [range_cylResolve]; exact (iUnion_cylinder_update y n).symm

/-- `Statement:` for nontrivial `β`, `σ ↦ cylResolve σ y n` is not injective. -/
theorem cylResolve_not_injective [Nontrivial β] (y : ℕ → β) (n : ℕ) :
    ¬ Injective (fun σ : List β → β => cylResolve σ y n) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne β
  set r := cylResolve (fun _ => a) y n with hr
  have hra : ∀ k, n ≤ k → r k = a := fun k hk => by rw [hr, cylResolve_followsFrom _ y n k hk]
  let σ' : List β → β := fun w => if w.length = n + 1 then w.headD a else a
  intro hinj
  have hne : (fun _ : List β => a) ≠ σ' := fun h => by
    have h2 : σ' (b :: res r n) = b := by simp only [σ', List.length_cons, res_length]; rfl
    exact hab ((congrFun h (b :: res r n)).trans h2)
  apply hne
  apply hinj
  show r = cylResolve σ' y n
  refine eq_cylResolve_of_followsFrom σ' y r n (cylResolve_mem_cylinder _ y n) fun k hk => ?_
  rw [hra k hk]
  by_cases hk1 : k = n + 1
  · subst hk1
    simp only [σ', res_succ, List.headD_cons, hra n le_rfl, ite_self]
  · simp only [σ', res_length, hk1, ite_false]

/-- `Statement:` for nontrivial `β`, `z ↦ (w ↦ z w.length)` is a right inverse of `σ ↦ cylResolve σ y n`
on the cylinder set and not a left inverse. -/
theorem cylResolve_copy_not_retraction [Nontrivial β] (y : ℕ → β) (n : ℕ) :
    (∀ z ∈ cylinder y n, cylResolve (fun w => z w.length) y n = z) ∧
      ¬ ∀ σ : List β → β, (fun w : List β => cylResolve σ y n w.length) = σ := by
  refine ⟨fun z hz => cylResolve_copy_eq y z n hz, fun h => ?_⟩
  exact cylResolve_not_injective y n fun σ₁ σ₂ (e : cylResolve σ₁ y n = cylResolve σ₂ y n) => by
    rw [← h σ₁, ← h σ₂]; simp only [e]

/-- `Statement:` the depth-`n` cylinder set of every child `update y n a` is that of `y`. -/
theorem cylinder_parent_child (y : ℕ → β) (n : ℕ) (a : β) :
    cylinder (update y n a) n = cylinder y n :=
  mem_cylinder_iff_eq.1 (update_mem_cylinder y n a)

/-- `Statement:` for `a ≠ b` the depth-`n + 1` cylinder sets of the `a`- and `b`-children differ. -/
theorem cylinder_children_ne (y : ℕ → β) (n : ℕ) {a b : β} (hab : a ≠ b) :
    cylinder (update y n a) (n + 1) ≠ cylinder (update y n b) (n + 1) := fun h => by
  have := mem_cylinder_iff.1 (h ▸ self_mem_cylinder (update y n a) (n + 1)) n (Nat.lt_succ_self n)
  rw [update_self, update_self] at this; exact hab this

/-- `Statement:` for nontrivial `β`, every child cylinder set is a subset of its parent and not a
superset. -/
theorem cylinder_child_strict [Nontrivial β] (y : ℕ → β) (n : ℕ) (a : β) :
    cylinder (update y n a) (n + 1) ⊆ cylinder y n ∧
      ¬ cylinder y n ⊆ cylinder (update y n a) (n + 1) := by
  refine ⟨cylinder_parent_child y n a ▸ cylinder_anti _ (Nat.le_succ n), fun h => ?_⟩
  obtain ⟨b, c, hbc⟩ := exists_pair_ne β
  have hb := mem_cylinder_iff.1 (h (update_mem_cylinder y n b)) n (Nat.lt_succ_self n)
  have hc := mem_cylinder_iff.1 (h (update_mem_cylinder y n c)) n (Nat.lt_succ_self n)
  rw [update_self, update_self] at hb hc
  exact hbc (hb.trans hc.symm)

-- `Statement:` the same as `⊂` on `Set`, which is that conjunction by definition.
example {β : Type*} [Nontrivial β] (y : ℕ → β) (n : ℕ) (a : β) :
    cylinder (update y n a) (n + 1) ⊂ cylinder y n :=
  cylinder_child_strict y n a

/-- `Statement:` if `z n ≠ σ (res z n)`, the parent of the `σ`-child of `z`'s depth-`n` node is that node,
and the `σ`-child is not `z`'s depth-`n + 1` node. -/
theorem cylinder_child_not_section (σ : List β → β) (z : ℕ → β) (n : ℕ)
    (hz : z n ≠ σ (res z n)) :
    cylinder (update z n (σ (res z n))) n = cylinder z n ∧
      cylinder (update z n (σ (res z n))) (n + 1) ≠ cylinder z (n + 1) := by
  refine ⟨cylinder_parent_child z n _, fun h => hz ?_⟩
  have := mem_cylinder_iff.1 (h ▸ self_mem_cylinder z (n + 1)) n (Nat.lt_succ_self n)
  simpa using this

-- `Statement:` CONTROL, over `Unit` the child cylinder set is its parent: no strict step.
example (y : ℕ → Unit) (n : ℕ) : cylinder (update y n ()) (n + 1) = cylinder y n :=
  Set.ext fun _ => ⟨fun _ => mem_cylinder_iff.2 fun _ _ => Subsingleton.elim _ _,
    fun _ => mem_cylinder_iff.2 fun _ _ => Subsingleton.elim _ _⟩

-- `Statement:` CONTROL, over `Fin 3` with `σ` constant `0`: the `0`-child commutes, the `1`- and `2`-children
-- do not, and their plays differ.
example (y : ℕ → Fin 3) (n : ℕ) :
    cylResolve (fun _ => 0) (update y n 0) (n + 1) = cylResolve (fun _ => 0) y n ∧
    cylResolve (fun _ => 0) (update y n 1) (n + 1) ≠ cylResolve (fun _ => 0) y n ∧
    cylResolve (fun _ => 0) (update y n 2) (n + 1) ≠ cylResolve (fun _ => 0) y n ∧
    cylResolve (fun _ => 0) (update y n 1) (n + 1) ≠
      cylResolve (fun _ => (0 : Fin 3)) (update y n 2) (n + 1) := by
  refine ⟨(cylSquare_iff _ y n 0).2 rfl, fun h => by simpa using (cylSquare_iff _ y n 1).1 h,
    fun h => by simpa using (cylSquare_iff _ y n 2).1 h, fun h => ?_⟩
  have := congrFun h n; simp [cylResolve] at this

-- Reading: for nontrivial `β`, policy to play forgets (`cylResolve_not_injective`, `[Nontrivial β]`), and
--   its backward map is a section only (`cylResolve_copy_not_retraction`); child to parent forgets for two
--   distinct letters: the children differ (`cylinder_children_ne`, `a ≠ b`) and share the parent
--   (`cylinder_parent_child`), and the `σ`-child of the parent is a section only
--   (`cylinder_child_not_section`).

end Play

/-! ### § VI. Depth-`n` words that no path begins with -/

-- Reading: in the word tree the miss runs away from the root, from a word to its extensions
--   (`missed_propagates`); a genealogy reading is fenced in `AgreementPoint.md`.

-- Statement: Mathlib, a surjection from a finite type gives a cardinality bound; at `Fin k → (Fin n → β)`
--   with `k < card β ^ n`, some depth-`n` word is the image of no `i` (pigeonhole).
#check @Fintype.card_le_of_surjective

-- Statement: for `k < card β ^ n`, some depth-`n` word is the image of no `i : Fin k`.
example {β : Type*} [Fintype β] [DecidableEq β] (n k : ℕ) (h : k < Fintype.card β ^ n)
    (paths : Fin k → (Fin n → β)) : ∃ w : Fin n → β, ∀ i, paths i ≠ w := by
  by_contra hc
  push_neg at hc
  have hle := Fintype.card_le_of_surjective paths hc
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  exact absurd hle (Nat.not_le.2 h)

/-- `Statement:` for paths `p s : ℕ → β`, `n ≤ m` and a depth-`m` word `w`: if no path begins with the
first `n` letters of `w`, no path begins with `w`. -/
theorem missed_propagates {β : Type*} {k n m : ℕ} (p : Fin k → ℕ → β) (h : n ≤ m)
    (w : Fin m → β) (hmiss : ∀ s, (fun i : Fin n => p s i) ≠ fun i => w (Fin.castLE h i)) :
    ∀ s, (fun i : Fin m => p s i) ≠ w := by
  intro s hs
  exact hmiss s (by rw [← hs]; rfl)

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms cylinder_next_differs_iff
#print axioms cylinder_next_differs
#print axioms cylinder_next_forced
#print axioms cylinder_agree_and_branch
#print axioms cylResolveHist
#print axioms cylResolve
#print axioms FollowsFrom
#print axioms res_cylResolve
#print axioms cylResolve_followsFrom
#print axioms cylResolve_mem_cylinder
#print axioms eq_cylResolve_of_followsFrom
#print axioms cylResolve_copy_eq
#print axioms range_cylResolve
#print axioms range_cylResolve_next
#print axioms cylResolve_eq_iff
#print axioms cylResolve_idem
#print axioms cylResolveMotion
#print axioms cylResolveMotion_isLanding_iff
#print axioms cylResolve_const_false
#print axioms cylResolve_branches_bool
#print axioms cylResolve_forced_unit
#print axioms cylResolve_of_lt
#print axioms res_cylResolve_self
#print axioms cylResolve_at
#print axioms cylSquare_commutes
#print axioms cylSquare_iff
#print axioms cylSquare_off_choice_sibling
#print axioms range_cylResolve_eq_iUnion
#print axioms cylResolve_not_injective
#print axioms cylResolve_copy_not_retraction
#print axioms cylinder_parent_child
#print axioms cylinder_children_ne
#print axioms cylinder_child_strict
#print axioms cylinder_child_not_section
#print axioms missed_propagates
end PurityCheck
