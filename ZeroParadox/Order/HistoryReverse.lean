-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): list reversal on the history tree; it is a relation isomorphism from the prefix order to the suffix order and a strict isomorphism of motions from the branch end under a policy to the stack tree under the policy precomposed with reversal; on one prefix tree any two policies give strictly isomorphic motions, by a per-node relabelling of letters. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.HistoryTree
import Mathlib.Tactic

/-!
# Reversing the history: the prefix tree and the stack tree

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`reversePrefixSuffix` (§ I), `reverseTipIso` (§ II), `id_upStrict_iff` (§ III) and `tipMotionIso`
(§ IV): list reversal on the history tree. Prior art and fences: `ZeroParadox/Order/HistoryReverse.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.HistoryTree

open ZeroParadox Function

variable {β : Type}

/-! ### § I. The orders -/

/-- `Statement:` `List.reverse` is a relation isomorphism from the prefix order on `List β` to the
suffix order. -/
def reversePrefixSuffix (β : Type) :
    ((· <+: ·) : List β → List β → Prop) ≃r ((· <:+ ·) : List β → List β → Prop) where
  toFun := List.reverse
  invFun := List.reverse
  left_inv := List.reverse_reverse
  right_inv := List.reverse_reverse
  map_rel_iff' := List.reverse_suffix

-- Statement: CONTROL, `List.reverse` is not monotone for the prefix order: `[1]` is a prefix of
-- `[1, 2]`, and `[1]` is not a prefix of `[2, 1]`.
example : ¬ (∀ a b : List ℕ, a <+: b → a.reverse <+: b.reverse) := by
  intro h
  have := h [1] [1, 2] ⟨[2], rfl⟩
  revert this; decide

-- Statement: the newest letter is the last letter of a word and the head of its reverse
-- (`List.head?_reverse`).
example (w : List β) : w.reverse.head? = w.getLast? := List.head?_reverse

/-! ### § II. The stack tree, and reversal as an isomorphism -/

/-- `Statement:` the motion on `List β` with identity UP and OVER `w ⟶ b :: w`, `b : β`. -/
def pushHist (β : Type) : Motion (List β) :=
  Motion.ofTotal id (fun _ => rfl) (fun w v => ∃ b, v = b :: w)

/-- `Statement:` push the letter `τ w` on the left of `w`, `k` times. -/
def fillL (τ : List β → β) : ℕ → List β → List β
  | 0, w => w
  | k + 1, w => fillL τ k (τ w :: w)

/-- `Statement:` `fillL τ k w` has length `w.length + k`. -/
theorem fillL_length (τ : List β → β) : ∀ k w, (fillL τ k w).length = w.length + k
  | 0, _ => rfl
  | k + 1, w => by rw [fillL, fillL_length τ k]; simp; omega

/-- `Statement:` push letters of `τ` on the left until the length is at least `N`. -/
def stackTip (τ : List β → β) (N : ℕ) (w : List β) : List β := fillL τ (N - w.length) w

/-- `Statement:` `stackTip τ N` is idempotent. -/
theorem stackTip_idem (τ : List β → β) (N : ℕ) (w : List β) :
    stackTip τ N (stackTip τ N w) = stackTip τ N w := by
  unfold stackTip; rw [fillL_length, show N - (w.length + (N - w.length)) = 0 by omega]; rfl

/-- `Statement:` the motion on `List β` with UP `stackTip τ N` and the step of `pushHist β`. -/
def stackTipMotion (τ : List β → β) (N : ℕ) : Motion (List β) :=
  Motion.ofTotal (stackTip τ N) (stackTip_idem τ N) (pushHist β).step

/-- `Statement:` the reverse of `fill σ k w` is `fillL (σ ∘ List.reverse) k` of the reverse of `w`. -/
theorem reverse_fill (σ : List β → β) :
    ∀ k w, (fill σ k w).reverse = fillL (σ ∘ List.reverse) k w.reverse
  | 0, _ => rfl
  | k + 1, w => by
      show (fill σ k (w ++ [σ w])).reverse =
        fillL (σ ∘ List.reverse) k ((σ ∘ List.reverse) w.reverse :: w.reverse)
      rw [reverse_fill σ k]; simp

/-- `Statement:` the reverse of `tip σ N w` is `stackTip (σ ∘ List.reverse) N` of the reverse of `w`. -/
theorem reverse_tip (σ : List β → β) (N : ℕ) (w : List β) :
    (tip σ N w).reverse = stackTip (σ ∘ List.reverse) N w.reverse := by
  unfold tip stackTip; rw [reverse_fill, List.length_reverse]

/-- `Statement:` the reverse of `fillL τ k w` is `fill (τ ∘ List.reverse) k` of the reverse of `w`. -/
theorem fillL_reverse (τ : List β → β) :
    ∀ k w, (fillL τ k w).reverse = fill (τ ∘ List.reverse) k w.reverse
  | 0, _ => rfl
  | k + 1, w => by
      show (fillL τ k (τ w :: w)).reverse =
        fill (τ ∘ List.reverse) k (w.reverse ++ [τ w.reverse.reverse])
      rw [fillL_reverse τ k]; simp

/-- `Statement:` the reverse of `stackTip τ N w` is `tip (τ ∘ List.reverse) N` of the reverse of `w`. -/
theorem reverse_stackTip (τ : List β → β) (N : ℕ) (w : List β) :
    (stackTip τ N w).reverse = tip (τ ∘ List.reverse) N w.reverse := by
  unfold tip stackTip; rw [fillL_reverse, List.length_reverse]

/-- `Statement:` `List.reverse` is a strict map of motions from `tipMotion σ N` to
`stackTipMotion (σ ∘ List.reverse) N`. -/
def reverseTipHom (σ : List β → β) (N : ℕ) :
    Motion.Hom (tipMotion σ N) (stackTipMotion (σ ∘ List.reverse) N) where
  toFun := List.reverse
  map_step := by rintro w v ⟨b, rfl⟩; exact ⟨b, by simp⟩
  map_up w := by simp only [tipMotion, stackTipMotion, Motion.ofTotal, Part.map_some, reverse_tip]

/-- `Statement:` `List.reverse` is a strict map of motions from `stackTipMotion (σ ∘ List.reverse) N`
to `tipMotion σ N`. -/
def reverseStackHom (σ : List β → β) (N : ℕ) :
    Motion.Hom (stackTipMotion (σ ∘ List.reverse) N) (tipMotion σ N) where
  toFun := List.reverse
  map_step := by rintro w v ⟨b, rfl⟩; exact ⟨b, by simp⟩
  map_up w := by
    simp only [tipMotion, stackTipMotion, Motion.ofTotal, Part.map_some, reverse_stackTip]
    congr 2; funext u; simp

/-- `Statement:` `List.reverse` is a strict isomorphism of motions from `tipMotion σ N` to
`stackTipMotion (σ ∘ List.reverse) N`. -/
def reverseTipIso (σ : List β → β) (N : ℕ) :
    Motion.StrictIso (tipMotion σ N) (stackTipMotion (σ ∘ List.reverse) N) :=
  ⟨reverseTipHom σ N, reverseStackHom σ N, List.reverse_reverse, List.reverse_reverse⟩

/-- `Statement:` `List.reverse` is a strict isomorphism of motions from `hist β` to `pushHist β`. -/
def reverseHistIso (β : Type) : Motion.StrictIso (hist β) (pushHist β) :=
  ⟨⟨List.reverse, by rintro w v ⟨b, rfl⟩; exact ⟨b, by simp⟩,
      fun w => by simp [hist, pushHist, Motion.ofTotal]⟩,
   ⟨List.reverse, by rintro w v ⟨b, rfl⟩; exact ⟨b, by simp⟩,
      fun w => by simp [hist, pushHist, Motion.ofTotal]⟩,
   List.reverse_reverse, List.reverse_reverse⟩
-- Reading: (ruling 49) reversal is a change of encoding, a NOT on the ruler and none in the object:
--   `reverseTipIso` loses nothing and negates nothing. It is not `Motion.reverse`, which flips the
--   step; here the step keeps its direction, append on the right becoming push on the left.

/-! ### § III. One prefix tree, two policies: the identity -/

/-- `Statement:` `σ ∘ List.reverse = σ` iff `σ` takes the same value on every word and its reverse;
both directions. -/
theorem comp_reverse_eq_iff (σ : List β → β) : σ ∘ List.reverse = σ ↔ ∀ w, σ w.reverse = σ w :=
  ⟨fun h w => congrFun h w, fun h => funext h⟩

/-- `Statement:` the identity is `Motion.UpStrict` from `tipMotion σ N` to `tipMotion σ' N` iff
`tip σ' N` and `tip σ N` agree on every word; both directions. -/
theorem id_upStrict_iff (σ σ' : List β → β) (N : ℕ) :
    Motion.UpStrict (tipMotion σ N) (tipMotion σ' N) id ↔ ∀ w, tip σ' N w = tip σ N w := by
  simp only [Motion.UpStrict, tipMotion, Motion.ofTotal, Part.map_some, id, Part.some_inj]

-- Statement: CONTROL, over `Bool` with `σ` the last letter, `σ ∘ List.reverse` is the first letter,
-- and the identity is not `Motion.UpStrict` from `tipMotion σ 3` to `tipMotion (σ ∘ List.reverse) 3`.
example : ((fun w : List Bool => w.getLastD false) ∘ List.reverse) = fun w => w.headD false := by
  funext w; cases w <;> simp [List.getLastD_eq_getLast?]
example : ¬ Motion.UpStrict (tipMotion (fun w : List Bool => w.getLastD false) 3)
    (tipMotion ((fun w : List Bool => w.getLastD false) ∘ List.reverse) 3) id := by
  rw [id_upStrict_iff]; intro h
  have := h [true, false]; revert this; decide

-- Statement: the two tips from `[true, false]` at `N = 3` are `[true, false, false]` and
-- `[true, false, true]`.
example : tip (fun w : List Bool => w.getLastD false) 3 [true, false] = [true, false, false] ∧
    tip ((fun w : List Bool => w.getLastD false) ∘ List.reverse) 3 [true, false] =
      [true, false, true] := by decide

-- Statement: CONTROL, constant policies, policies of the length alone, and every policy over
-- `Unit` are unchanged by precomposition with `List.reverse`.
example (b : Bool) : ((fun _ : List Bool => b) ∘ List.reverse) = fun _ => b := rfl
example (f : ℕ → β) : ((fun w : List β => f w.length) ∘ List.reverse) = fun w => f w.length := by
  funext w; simp
example (σ : List Unit → Unit) : σ ∘ List.reverse = σ := funext fun _ => Subsingleton.elim _ _

/-! ### § IV. One prefix tree, two policies: a relabelling -/

variable [DecidableEq β]

/-- `Statement:` the transposition of the letters `a` and `b`. -/
def swapL (a b x : β) : β := if x = a then b else if x = b then a else x

/-- `Statement:` `swapL a b` sends `a` to `b`. -/
theorem swapL_left (a b : β) : swapL a b a = b := ite_eq_left rfl

/-- `Statement:` `swapL b a` undoes `swapL a b`. -/
theorem swapL_swapL (a b x : β) : swapL b a (swapL a b x) = x := by
  unfold swapL
  by_cases hxa : x = a
  · rw [ite_eq_left hxa, ite_eq_left rfl, hxa]
  · rw [ite_eq_right hxa]
    by_cases hxb : x = b
    · rw [ite_eq_left hxb]
      by_cases hab : a = b
      · rw [ite_eq_left hab, hxb, hab]
      · rw [ite_eq_right hab, ite_eq_left rfl, hxb]
    · rw [ite_eq_right hxb, ite_eq_right hxb, ite_eq_right hxa]

/-- `Statement:` `swapL a a` is the identity. -/
theorem swapL_self (a x : β) : swapL a a x = x := by
  unfold swapL
  by_cases hxa : x = a
  · rw [ite_eq_left hxa, hxa]
  · rw [ite_eq_right hxa, ite_eq_right hxa]

/-- `Statement:` relabel the letters of a word one at a time from source prefix `src` and image
prefix `img`: the letter after `src` has `σ src` and `σ' img` swapped. -/
def relabelAux (σ σ' : List β → β) : List β → List β → List β → List β
  | _, img, [] => img
  | src, img, b :: rest => relabelAux σ σ' (src ++ [b]) (img ++ [swapL (σ src) (σ' img) b]) rest

/-- `Statement:` `relabelAux` on `w ++ [b]` appends the relabelled `b` to its value on `w`. -/
theorem relabelAux_snoc (σ σ' : List β → β) : ∀ (w src img : List β) (b : β),
    relabelAux σ σ' src img (w ++ [b]) =
      relabelAux σ σ' src img w ++ [swapL (σ (src ++ w)) (σ' (relabelAux σ σ' src img w)) b]
  | [], src, img, b => by
      show relabelAux σ σ' (src ++ [b]) (img ++ [swapL (σ src) (σ' img) b]) [] = _
      rw [List.append_nil]; rfl
  | a :: w, src, img, b => by
      show relabelAux σ σ' (src ++ [a]) (img ++ [swapL (σ src) (σ' img) a]) (w ++ [b]) = _
      rw [relabelAux_snoc σ σ' w, List.append_assoc src [a] w, List.singleton_append]; rfl

/-- `Statement:` `relabelAux σ σ' src img w` has length `img.length + w.length`. -/
theorem relabelAux_length (σ σ' : List β → β) : ∀ (w src img : List β),
    (relabelAux σ σ' src img w).length = img.length + w.length
  | [], _, img => (Nat.add_zero _).symm
  | a :: w, src, img => by
      show (relabelAux σ σ' (src ++ [a]) (img ++ [swapL (σ src) (σ' img) a]) w).length = _
      rw [relabelAux_length, List.length_append, List.length_cons, List.length_cons, List.length_nil]
      omega

/-- `Statement:` the relabelling of `w` carrying policy `σ` onto policy `σ'`. -/
def relabel (σ σ' : List β → β) (w : List β) : List β := relabelAux σ σ' [] [] w

/-- `Statement:` `relabel σ σ'` fixes the empty word. -/
theorem relabel_nil (σ σ' : List β → β) : relabel σ σ' [] = [] := rfl

/-- `Statement:` `relabel σ σ' (w ++ [b])` is `relabel σ σ' w` with `b`, `σ w` and
`σ' (relabel σ σ' w)` swapped, appended. -/
theorem relabel_snoc (σ σ' : List β → β) (w : List β) (b : β) :
    relabel σ σ' (w ++ [b]) = relabel σ σ' w ++ [swapL (σ w) (σ' (relabel σ σ' w)) b] := by
  unfold relabel; rw [relabelAux_snoc, List.nil_append]

/-- `Statement:` `relabel σ σ'` preserves length. -/
theorem relabel_length (σ σ' : List β → β) (w : List β) : (relabel σ σ' w).length = w.length := by
  unfold relabel; rw [relabelAux_length, List.length_nil, Nat.zero_add]

/-- `Statement:` `relabel σ' σ` undoes `relabel σ σ'`. -/
theorem relabel_relabel (σ σ' : List β → β) (w : List β) :
    relabel σ' σ (relabel σ σ' w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => rw [relabel_snoc, relabel_snoc, ih, swapL_swapL]

/-- `Statement:` `relabel σ σ'` carries `fill σ k` to `fill σ' k`. -/
theorem relabel_fill (σ σ' : List β → β) : ∀ k w,
    relabel σ σ' (fill σ k w) = fill σ' k (relabel σ σ' w)
  | 0, _ => rfl
  | k + 1, w => by
      show relabel σ σ' (fill σ k (w ++ [σ w])) = fill σ' k (relabel σ σ' w ++ [σ' (relabel σ σ' w)])
      rw [relabel_fill σ σ' k, relabel_snoc, swapL_left]

/-- `Statement:` `relabel σ σ'` carries `tip σ N` to `tip σ' N`. -/
theorem relabel_tip (σ σ' : List β → β) (N : ℕ) (w : List β) :
    relabel σ σ' (tip σ N w) = tip σ' N (relabel σ σ' w) := by
  unfold tip; rw [relabel_fill, relabel_length]

/-- `Statement:` `relabel σ σ'` is a strict map of motions from `tipMotion σ N` to `tipMotion σ' N`. -/
def relabelHom (σ σ' : List β → β) (N : ℕ) : Motion.Hom (tipMotion σ N) (tipMotion σ' N) where
  toFun := relabel σ σ'
  map_step := by rintro w v ⟨b, rfl⟩; exact ⟨_, relabel_snoc σ σ' w b⟩
  map_up w := by
    show Part.some (tip σ' N (relabel σ σ' w)) = (Part.some (tip σ N w)).map (relabel σ σ')
    rw [Part.map_some, relabel_tip]

/-- `Statement:` for any two policies `σ`, `σ'` on one alphabet with decidable equality,
`tipMotion σ N` and `tipMotion σ' N` are strictly isomorphic. -/
def tipMotionIso (σ σ' : List β → β) (N : ℕ) : Motion.StrictIso (tipMotion σ N) (tipMotion σ' N) :=
  ⟨relabelHom σ σ' N, relabelHom σ' σ N, relabel_relabel σ σ', relabel_relabel σ' σ⟩

/-- `Statement:` `relabel σ σ` is the identity. -/
theorem relabel_self (σ : List β → β) (w : List β) : relabel σ σ w = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => rw [relabel_snoc, ih, swapL_self]

-- Statement: the case of `tipMotionIso` at `σ' = σ ∘ List.reverse`.
example (σ : List β → β) (N : ℕ) :
    Nonempty (Motion.StrictIso (tipMotion σ N) (tipMotion (σ ∘ List.reverse) N)) :=
  ⟨tipMotionIso σ (σ ∘ List.reverse) N⟩

-- Statement: over `Bool` with `σ` the last letter, the relabelling onto `σ ∘ List.reverse` changes
-- the third letter of `[true, false, false]`, so it is not the identity.
example : relabel (fun w : List Bool => w.getLastD false)
    ((fun w : List Bool => w.getLastD false) ∘ List.reverse) [true, false, false] =
      [true, false, true] := by decide

-- Statement: the empty word is least in the prefix order and in the suffix order, and `List.reverse`
-- and every `relabel σ σ'` fix it.
example (σ σ' : List β → β) (w : List β) :
    [] <+: w ∧ [] <:+ w ∧ ([] : List β).reverse = [] ∧ relabel σ σ' [] = [] :=
  ⟨List.nil_prefix, List.nil_suffix, rfl, relabel_nil σ σ'⟩
-- Reading: (ruling 49) the routes of `σ` and `σ ∘ List.reverse` differ only for an observer that holds
--   the letter labels fixed, the identity of § III; up to relabelling the two motions are one. The
--   same shape as `map_complement_trials` (`ZeroParadox/Information/EnsembleTape.lean`), where the
--   complement map preserves the law only at `p = 1/2`: here the identity is a strict map only when
--   the two tips agree (`id_upStrict_iff`).

end ZeroParadox.HistoryTree

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.HistoryTree
#print axioms reversePrefixSuffix
#print axioms pushHist
#print axioms fillL
#print axioms fillL_length
#print axioms stackTip
#print axioms stackTip_idem
#print axioms stackTipMotion
#print axioms reverse_fill
#print axioms reverse_tip
#print axioms fillL_reverse
#print axioms reverse_stackTip
#print axioms reverseTipHom
#print axioms reverseStackHom
#print axioms reverseTipIso
#print axioms reverseHistIso
#print axioms comp_reverse_eq_iff
#print axioms id_upStrict_iff
#print axioms swapL
#print axioms swapL_left
#print axioms swapL_swapL
#print axioms swapL_self
#print axioms relabelAux
#print axioms relabelAux_snoc
#print axioms relabelAux_length
#print axioms relabel
#print axioms relabel_nil
#print axioms relabel_snoc
#print axioms relabel_length
#print axioms relabel_relabel
#print axioms relabel_fill
#print axioms relabel_tip
#print axioms relabelHom
#print axioms tipMotionIso
#print axioms relabel_self
end PurityCheck
