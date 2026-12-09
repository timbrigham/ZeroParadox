-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the branch end under a policy in the history tree against the play from a cut on route × depth; cutting commutes with the two UPs when the play reads the policy precomposed with list reversal, the tree is a retract of route × depth, and depth-n words correspond one to one with the routes following the policy from depth n. Curated results indexed in ZeroParadox/MANIFEST.md.
import ZeroParadox.Order.HistorySplit
import Mathlib.Tactic

/-!
# The branch end under a policy, and the play from a cut

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)
`cutWordTipHom` and `padPlayTipHom`: strict maps between `deepMotion (σ ∘ List.reverse) N` and
`tipMotion σ N` (§ I–III); `wordsEquivFollows` (§ IV); controls (§ V).
Prior art and fences: `ZeroParadox/Order/HistoryTip.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.HistoryTree

open ZeroParadox PiNat Function

variable {β : Type}

/-! ### § I. The reversed history read forward -/

/-- `Statement:` `PiNat.res z m` reversed is the first `m` letters of `z` in order. -/
theorem reverse_res (z : ℕ → β) : ∀ m, (res z m).reverse = (List.range m).map z
  | 0 => rfl
  | m + 1 => by
      rw [res_succ, List.reverse_cons, reverse_res z m, List.range_succ, List.map_append]; rfl

/-- `Statement:` cutting one position deeper appends the letter at the old depth. -/
theorem cutWord_succ (z : ℕ → β) (m : ℕ) : cutWord (z, m + 1) = cutWord (z, m) ++ [z m] := by
  simp [cutWord, List.range_succ]

/-- `Statement:` `fill σ (k + 1) w` is `fill σ k w` with `σ` of it appended. -/
theorem fill_succ_eq_append (σ : List β → β) : ∀ k w, fill σ (k + 1) w = fill σ k w ++ [σ (fill σ k w)]
  | 0, _ => rfl
  | k + 1, w => by
      show fill σ (k + 1) (w ++ [σ w]) = _
      rw [fill_succ_eq_append σ k]; rfl

/-- `Statement:` the first `n + k` letters of the play of `σ ∘ List.reverse` from depth `n` are
`fill σ k` of the first `n` letters. -/
theorem cutWord_cylResolve_fill (σ : List β → β) (y : ℕ → β) (n : ℕ) :
    ∀ k, cutWord (cylResolve (σ ∘ List.reverse) y n, n + k) = fill σ k (cutWord (y, n))
  | 0 => cutWord_eq_of_mem_cylinder (cylResolve_mem_cylinder _ y n)
  | k + 1 => by
      rw [← Nat.add_assoc, cutWord_succ, cutWord_cylResolve_fill σ y n k, fill_succ_eq_append,
        cylResolve_followsFrom _ y n (n + k) (by omega), Function.comp_apply, reverse_res,
        show (List.range (n + k)).map (cylResolve (σ ∘ List.reverse) y n) =
          cutWord (cylResolve (σ ∘ List.reverse) y n, n + k) from rfl, cutWord_cylResolve_fill σ y n k]

/-! ### § II. Deepening, and the square with `tip` -/

/-- `Statement:` on route × depth, play `σ` from the depth and raise the depth to at least `N`. -/
def deepen (σ : List β → β) (N : ℕ) (p : (ℕ → β) × ℕ) : (ℕ → β) × ℕ :=
  (cylResolve σ p.1 p.2, max p.2 N)

/-- `Statement:` a route following `σ` from depth `n` is fixed by the play from every depth `m ≥ n`. -/
theorem cylResolve_of_followsFrom_le (σ : List β → β) {z : ℕ → β} {n m : ℕ} (h : n ≤ m)
    (hz : FollowsFrom σ n z) : cylResolve σ z m = z :=
  (eq_cylResolve_of_followsFrom σ z z m (self_mem_cylinder z m) fun k hk => hz k (by omega)).symm

/-- `Statement:` `deepen σ N` is idempotent. -/
theorem deepen_idem (σ : List β → β) (N : ℕ) (p : (ℕ → β) × ℕ) :
    deepen σ N (deepen σ N p) = deepen σ N p := by
  simp only [deepen]
  rw [cylResolve_of_followsFrom_le σ (le_max_left _ _) (cylResolve_followsFrom σ p.1 p.2)]
  simp

/-- `Statement:` the motion on route × depth with UP `deepen σ N` and the step of `playMotion σ`. -/
def deepMotion (σ : List β → β) (N : ℕ) : Motion ((ℕ → β) × ℕ) :=
  Motion.ofTotal (deepen σ N) (deepen_idem σ N) (playMotion σ).step

/-- `Statement:` `cutWord` after `deepen (σ ∘ List.reverse) N` is `tip σ N` after `cutWord`. -/
theorem cutWord_deepen (σ : List β → β) (N : ℕ) (p : (ℕ → β) × ℕ) :
    cutWord (deepen (σ ∘ List.reverse) N p) = tip σ N (cutWord p) := by
  obtain ⟨y, n⟩ := p
  have hl : (cutWord (y, n)).length = n := by simp [cutWord]
  simp only [deepen, tip, hl]
  rcases le_total N n with h | h
  · rw [max_eq_left h, show N - n = 0 by omega]
    exact cutWord_eq_of_mem_cylinder (cylResolve_mem_cylinder _ y n)
  · rw [max_eq_right h, ← cutWord_cylResolve_fill σ y n (N - n), show n + (N - n) = N by omega]
-- Reading: `tip` reads the word oldest letter first, `cylResolve` reads `PiNat.res`, newest letter
--   first, so the square closes through `σ ∘ List.reverse`; with `σ` on both sides it fails (§ V).

/-- `Statement:` `cutWord` is a strict map of motions from `deepMotion (σ ∘ List.reverse) N` to
`tipMotion σ N`. -/
def cutWordTipHom (σ : List β → β) (N : ℕ) :
    Motion.Hom (deepMotion (σ ∘ List.reverse) N) (tipMotion σ N) where
  toFun := cutWord
  map_step h := (cutWordHom (σ ∘ List.reverse)).map_step h
  map_up p := by
    simp only [deepMotion, tipMotion, Motion.ofTotal, Part.map_some]
    rw [cutWord_deepen]

/-- `Statement:` `cutWordTipHom σ N` has the back clause (`Motion.StepBack`). -/
theorem cutWordTip_stepBack (σ : List β → β) (N : ℕ) :
    Motion.StepBack (deepMotion (σ ∘ List.reverse) N) (tipMotion σ N) (cutWordTipHom σ N).toFun :=
  cutWord_stepBack (σ ∘ List.reverse)

/-! ### § III. The section back, and the retract -/

/-- `Statement:` `padPlay σ` after `cutWord` fixes every output of `deepen σ N`. -/
theorem padPlay_cutWord_deepen [Inhabited β] (σ : List β → β) (N : ℕ) (p : (ℕ → β) × ℕ) :
    padPlay σ (cutWord (deepen σ N p)) = deepen σ N p := by
  rw [padPlay_cutWord]
  simp only [deepen]
  rw [cylResolve_of_followsFrom_le σ (le_max_left _ _) (cylResolve_followsFrom σ p.1 p.2)]

/-- `Statement:` `padPlay (σ ∘ List.reverse)` after `tip σ N` is `deepen (σ ∘ List.reverse) N` after
`padPlay (σ ∘ List.reverse)`. -/
theorem padPlay_tip [Inhabited β] (σ : List β → β) (N : ℕ) (w : List β) :
    padPlay (σ ∘ List.reverse) (tip σ N w) =
      deepen (σ ∘ List.reverse) N (padPlay (σ ∘ List.reverse) w) := by
  conv_lhs => rw [← cutWord_padPlay (σ ∘ List.reverse) w, ← cutWord_deepen]
  exact padPlay_cutWord_deepen _ N _

/-- `Statement:` `padPlay (σ ∘ List.reverse)` is a strict map of motions from `tipMotion σ N` to
`deepMotion (σ ∘ List.reverse) N`. -/
def padPlayTipHom [Inhabited β] (σ : List β → β) (N : ℕ) :
    Motion.Hom (tipMotion σ N) (deepMotion (σ ∘ List.reverse) N) where
  toFun := padPlay (σ ∘ List.reverse)
  map_step h := (padPlayHom (σ ∘ List.reverse)).map_step h
  map_up w := by
    simp only [deepMotion, tipMotion, Motion.ofTotal, Part.map_some]
    rw [padPlay_tip]

/-- `Statement:` `padPlayTipHom σ N` followed by `cutWordTipHom σ N` is the identity on words. -/
theorem cutWordTip_comp_padPlayTip [Inhabited β] (σ : List β → β) (N : ℕ) :
    ((cutWordTipHom σ N).comp (padPlayTipHom σ N)).toFun = (Motion.Hom.id (tipMotion σ N)).toFun :=
  funext fun w => cutWord_padPlay _ w

-- Statement: the other composite is the play, not the identity: over `Bool`, for every policy,
-- `padPlay ∘ cutWord` is not the identity on route × depth (`cutWord_not_injective`).
example (σ : List Bool → Bool) :
    ¬ ∀ p : (ℕ → Bool) × ℕ, padPlay (σ ∘ List.reverse) (cutWord p) = p :=
  fun h => cutWord_not_injective (by intro p q hpq; rw [← h p, ← h q, hpq])

/-- `Statement:` the route following `σ ∘ List.reverse` from the end of `w`. -/
def tipRoute [Inhabited β] (σ : List β → β) (w : List β) : ℕ → β := (padPlay (σ ∘ List.reverse) w).1

/-- `Statement:` `tip σ N` does not change the route of `tipRoute σ`. -/
theorem tipRoute_tip [Inhabited β] (σ : List β → β) (N : ℕ) (w : List β) :
    tipRoute σ (tip σ N w) = tipRoute σ w := by
  unfold tipRoute; rw [padPlay_tip]; simp only [deepen, padPlay]
  rw [cylResolve_idem]

/-! ### § IV. One route per word -/

/-- `Statement:` words of length `n` correspond one to one with the routes following
`σ ∘ List.reverse` from depth `n`. -/
def wordsEquivFollows [Inhabited β] (σ : List β → β) (n : ℕ) :
    {w : List β // w.length = n} ≃ {z : ℕ → β // FollowsFrom (σ ∘ List.reverse) n z} where
  toFun w := ⟨tipRoute σ w.1, by
    obtain ⟨w, rfl⟩ := w
    exact cylResolve_followsFrom (σ ∘ List.reverse) (fun k => w.getD k default) w.length⟩
  invFun z := ⟨cutWord (z.1, n), by simp [cutWord]⟩
  left_inv w := by
    obtain ⟨w, rfl⟩ := w
    apply Subtype.ext
    show cutWord ((padPlay (σ ∘ List.reverse) w).1, (padPlay (σ ∘ List.reverse) w).2) = w
    exact cutWord_padPlay _ w
  right_inv z := by
    obtain ⟨z, hz⟩ := z
    apply Subtype.ext
    show (padPlay (σ ∘ List.reverse) (cutWord (z, n))).1 = z
    rw [padPlay_cutWord]
    exact cylResolve_of_followsFrom_le _ le_rfl hz

-- Statement: for one policy, the cylinder set of `y` at depth `n` holds exactly one route following
-- it from `n`, the play.
example (σ : List β → β) (y : ℕ → β) (n : ℕ) :
    cylinder y n ∩ {z | FollowsFrom σ n z} = {cylResolve σ y n} :=
  Set.ext fun z => ⟨fun ⟨hz, hf⟩ => Set.mem_singleton_iff.2 (eq_cylResolve_of_followsFrom σ y z n hz hf),
    fun h => by
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨cylResolve_mem_cylinder σ y n, cylResolve_followsFrom σ y n⟩⟩
-- Reading: over all policies the plays fill the whole cylinder set (`range_cylResolve`); one policy
--   picks one route from it, and `wordsEquivFollows` counts those routes, one per word of length `n`.

/-! ### § V. Controls -/

-- Statement: CONTROL, the same policy on both sides fails: over `Bool`, with `σ` the first letter,
-- `cutWord` after `deepen σ 3` differs from `tip σ 3` at the word `[true, false]`.
example : cutWord (deepen (fun w : List Bool => w.headD false) 3
      (padPlay (fun w : List Bool => w.headD false) [true, false])) ≠
    tip (fun w : List Bool => w.headD false) 3 [true, false] := by
  decide

-- Statement: CONTROL, constant policies and policies of the length alone are unchanged by
-- precomposition with `List.reverse`, so for them the same policy closes the square.
example (b : Bool) : ((fun _ : List Bool => b) ∘ List.reverse) = fun _ => b := rfl
example (f : ℕ → β) : ((fun w : List β => f w.length) ∘ List.reverse) = fun w => f w.length := by
  funext w; simp

-- Statement: CONTROL `Unit`: any two routes following a policy are equal.
example (σ : List Unit → Unit) (n : ℕ) (a b : {z : ℕ → Unit // FollowsFrom (σ ∘ List.reverse) n z}) :
    a = b := Subtype.ext (Subsingleton.elim _ _)

-- Statement: a policy supplies a letter, so `[Inhabited β]` adds no premise once one exists; CONTROL
-- `Empty` has no policy.
example (σ : List β → β) : Nonempty β := ⟨σ []⟩
example : IsEmpty (List Empty → Empty) := ⟨fun σ => (σ []).elim⟩

end ZeroParadox.HistoryTree

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.HistoryTree
#print axioms reverse_res
#print axioms cutWord_succ
#print axioms fill_succ_eq_append
#print axioms cutWord_cylResolve_fill
#print axioms deepen
#print axioms cylResolve_of_followsFrom_le
#print axioms deepen_idem
#print axioms deepMotion
#print axioms cutWord_deepen
#print axioms cutWordTipHom
#print axioms cutWordTip_stepBack
#print axioms padPlay_cutWord_deepen
#print axioms padPlay_tip
#print axioms padPlayTipHom
#print axioms cutWordTip_comp_padPlayTip
#print axioms tipRoute
#print axioms tipRoute_tip
#print axioms wordsEquivFollows
end PurityCheck
