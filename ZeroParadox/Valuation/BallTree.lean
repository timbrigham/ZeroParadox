-- the 3-regular tree of closed balls of `ℚ_[2]`, the corpus `tree` embedded below the ball `ℤ_[2]`, and affine maps that move or fix its root.
import ZeroParadox.Valuation.BoundaryGap
import ZeroParadox.Valuation.BallLine
import ZeroParadox.Valuation.RiemannSphere
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# The tree of closed balls of `ℚ_[2]`: 3-regular, a tree, and the corpus `tree` embeds in it

## Engineer's Take

"We can move the bottom."

"You know the difference between this being rooted or unrooted and there being either two or three depending on if it's in a position or not... All of that explains a whole lot of things throughout the corpus that I've never quite been able to put my finger on.. I think that might be a big unifying thread"

---
## Formal Overview (AI-assisted)
§ 0–VIII balls `BT`, the 3-regular tree `BTgraph`, `emb : tree ↪g BTgraph`, affine maps (`z ↦ 2 z` moves the
root, `z ↦ -1 - z` fixes it); § IX–XV neighbours as the projective line over the two-element field,
inversion, the stabiliser's 6 permutations against the rooted tree's 2, parents; § XVI the axis, translation
length, fixed vertices. Standard object: Bruhat–Tits tree of ℚ₂, ball model (Serre, *Trees*, II.1); PGL(2, ℚ₂) NOT built. Prior art: chrisflav/bruhat-tits.
-/

namespace ZeroParadox.BallTree

open SimpleGraph

noncomputable section

/-! ### § 0. The ball predicate `N k x` : `‖x‖ ≤ 2 ^ (-k)` -/

/-- `x` lies in the closed ball of radius `2 ^ (-k)` about 0 of `ℚ_[2]`. -/
def N (k : ℤ) (x : ℚ_[2]) : Prop := ‖x‖ ≤ (2 : ℝ) ^ (-k)

/-- `Statement:` `‖(2 : ℚ_[2])‖ = 2⁻¹`. -/
theorem norm_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 2)

/-- `Statement:` `‖(2 : ℚ_[2]) ^ k‖ = 2 ^ (-k)`. -/
theorem norm_two_zpow (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  simpa using Padic.norm_p_zpow (p := 2) k

/-- `Statement:` `N k 0`. -/
theorem N_zero (k : ℤ) : N k 0 := by
  unfold N; rw [norm_zero]; positivity

/-- `Statement:` `N k (-x) ↔ N k x`. -/
theorem N_neg {k : ℤ} {x : ℚ_[2]} : N k (-x) ↔ N k x := by
  unfold N; rw [norm_neg]

/-- `Statement:` `N k x → N k y → N k (x + y)`. -/
theorem N_add {k : ℤ} {x y : ℚ_[2]} (hx : N k x) (hy : N k y) : N k (x + y) :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

/-- `Statement:` `N k x → N k y → N k (x - y)`. -/
theorem N_sub {k : ℤ} {x y : ℚ_[2]} (hx : N k x) (hy : N k y) : N k (x - y) := by
  rw [sub_eq_add_neg]; exact N_add hx (N_neg.2 hy)

/-- `Statement:` for `k' ≤ k`, `N k x → N k' x`. -/
theorem N_anti {k k' : ℤ} {x : ℚ_[2]} (hk : k' ≤ k) (h : N k x) : N k' x :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- `Statement:` `N (k + 1) x → N k x`. -/
theorem N_mono {k : ℤ} {x : ℚ_[2]} (h : N (k + 1) x) : N k x := N_anti (by omega) h

/-- `Statement:` `‖x‖ < 2 ^ (-k) → N (k + 1) x`. -/
theorem N_succ_of_lt {k : ℤ} {x : ℚ_[2]} (h : ‖x‖ < (2 : ℝ) ^ (-k)) : N (k + 1) x := by
  by_cases hx : x = 0
  · subst hx; exact N_zero _
  · unfold N
    have hv := Padic.norm_eq_zpow_neg_valuation (p := 2) hx
    push_cast at hv
    rw [hv] at h ⊢
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `Statement:` for `‖c‖ = 2 ^ (-m)`, `N k x ↔ N (k + m) (c * x)`. -/
theorem N_mul {c : ℚ_[2]} {m k : ℤ} (hc : ‖c‖ = (2 : ℝ) ^ (-m)) {x : ℚ_[2]} :
    N k x ↔ N (k + m) (c * x) := by
  unfold N
  rw [norm_mul, hc, show -(k + m) = -m + -k by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hpos : (0 : ℝ) < 2 ^ (-m) := by positivity
  exact ⟨fun h => mul_le_mul_of_nonneg_left h hpos.le, fun h => le_of_mul_le_mul_left h hpos⟩

/-- `Statement:` every `x` satisfies `N m x` for some `m : ℤ`. -/
theorem exists_N (x : ℚ_[2]) : ∃ m : ℤ, N m x := by
  by_cases hx : x = 0
  · exact ⟨0, hx ▸ N_zero 0⟩
  · refine ⟨x.valuation, ?_⟩
    unfold N
    have hv := Padic.norm_eq_zpow_neg_valuation (p := 2) hx
    push_cast at hv
    exact hv.le

/-- `Statement:` `N k x → N (k + 1) x ∨ N (k + 1) (x - 2 ^ k)`.
    `Reading:` a ball splits into its two halves; the residue field has two elements. -/
theorem N_split {k : ℤ} {x : ℚ_[2]} (h : N k x) :
    N (k + 1) x ∨ N (k + 1) (x - 2 ^ k) := by
  have h2k : (2 : ℚ_[2]) ^ k ≠ 0 := zpow_ne_zero _ two_ne_zero
  set y : ℚ_[2] := (2 : ℚ_[2]) ^ (-k) * x with hy
  have hxy : x = 2 ^ k * y := by
    rw [hy, ← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  have hny : ‖x‖ = (2 : ℝ) ^ (-k) * ‖y‖ := by rw [hxy, norm_mul, norm_two_zpow]
  have hpos : (0 : ℝ) < 2 ^ (-k) := by positivity
  have hy1 : ‖y‖ ≤ 1 := by
    unfold N at h; rw [hny] at h
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hpos
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range (⟨y, hy1⟩ : ℤ_[2])
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def] at hmem
  change ‖y - ((n : ℕ) : ℚ_[2])‖ < 1 at hmem
  interval_cases n
  · left
    apply N_succ_of_lt
    rw [hny]
    have hmem : ‖y‖ < 1 := by simpa using hmem
    calc (2 : ℝ) ^ (-k) * ‖y‖ < 2 ^ (-k) * 1 := mul_lt_mul_of_pos_left hmem hpos
      _ = 2 ^ (-k) := mul_one _
  · right
    apply N_succ_of_lt
    have : x - 2 ^ k = 2 ^ k * (y - 1) := by rw [hxy]; ring
    rw [this, norm_mul, norm_two_zpow]
    have hmem : ‖y - 1‖ < 1 := by simpa using hmem
    calc (2 : ℝ) ^ (-k) * ‖y - 1‖ < 2 ^ (-k) * 1 := mul_lt_mul_of_pos_left hmem hpos
      _ = 2 ^ (-k) := mul_one _

/-! ### § I. The vertex type: closed balls of `ℚ_[2]` -/

/-- `(k, a)` and `(k', b)` name the same closed ball: `k = k'` and `N k (a - b)`. -/
def rel (p q : ℤ × ℚ_[2]) : Prop := p.1 = q.1 ∧ N p.1 (p.2 - q.2)

/-- `rel` as a setoid. -/
instance ballSetoid : Setoid (ℤ × ℚ_[2]) where
  r := rel
  iseqv := by
    refine ⟨fun p => ⟨rfl, by rw [sub_self]; exact N_zero _⟩, fun {p q} h => ⟨h.1.symm, ?_⟩,
      fun {p q r} h1 h2 => ⟨h1.1.trans h2.1, ?_⟩⟩
    · rw [← h.1, ← neg_sub]; exact N_neg.2 h.2
    · have h2' : N p.1 (q.2 - r.2) := by rw [h1.1]; exact h2.2
      have := N_add h1.2 h2'
      rwa [sub_add_sub_cancel] at this

/-- a vertex: a closed ball `B(a, 2 ^ (-k))` of `ℚ_[2]`. -/
def BT : Type := Quotient ballSetoid

/-- the ball of radius `2 ^ (-k)` about `a`. -/
def ball (k : ℤ) (a : ℚ_[2]) : BT := Quotient.mk ballSetoid (k, a)

/-- `Statement:` `ball k a = ball k' b ↔ k = k' ∧ N k (a - b)`. -/
theorem ball_eq_iff {k k' : ℤ} {a b : ℚ_[2]} : ball k a = ball k' b ↔ k = k' ∧ N k (a - b) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- `Statement:` every vertex is `ball k a` for some `k`, `a`. -/
theorem exists_ball (v : BT) : ∃ k a, ball k a = v := by
  obtain ⟨⟨k, a⟩, rfl⟩ := Quotient.exists_rep v
  exact ⟨k, a, rfl⟩

/-- the radius index `k` of a ball. -/
def level : BT → ℤ := Quotient.lift Prod.fst (fun _ _ h => h.1)

/-- `Statement:` `level (ball k a) = k`. -/
@[simp] theorem level_ball (k : ℤ) (a : ℚ_[2]) : level (ball k a) = k := rfl

/-! ### § II. The graph: a ball is adjacent to its two halves and to its double -/

/-- `q` is one of the two halves of `p`. -/
def Ch (p q : ℤ × ℚ_[2]) : Prop := q.1 = p.1 + 1 ∧ N p.1 (q.2 - p.2)

/-- `Statement:` `Ch` respects `rel` on both sides. -/
theorem ch_resp {p p' q q' : ℤ × ℚ_[2]} (hp : p ≈ p') (hq : q ≈ q') (h : Ch p q) : Ch p' q' := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, ?_⟩
  rw [← hp1]
  have hq2' : N p.1 (q.2 - q'.2) := N_mono (by rw [← h1]; exact hq2)
  have he : q'.2 - p'.2 = (q.2 - p.2) - (q.2 - q'.2) + (p.2 - p'.2) := by ring
  rw [he]
  exact N_add (N_sub h2 hq2') hp2

/-- `Statement:` for `p ≈ p'` and `q ≈ q'`, `Ch p q ↔ Ch p' q'`. -/
theorem ch_congr {p p' q q' : ℤ × ℚ_[2]} (hp : p ≈ p') (hq : q ≈ q') : Ch p q ↔ Ch p' q' :=
  ⟨ch_resp hp hq, ch_resp (Setoid.symm hp) (Setoid.symm hq)⟩

/-- adjacency on balls: one is a half of the other. -/
def adjRel : BT → BT → Prop :=
  Quotient.lift₂ (fun p q => Ch p q ∨ Ch q p)
    (fun _ _ _ _ h1 h2 => propext (or_congr (ch_congr h1 h2) (ch_congr h2 h1)))

/-- the graph of closed balls of `ℚ_[2]`. -/
def BTgraph : SimpleGraph BT where
  Adj := adjRel
  symm := ⟨fun u v h => by
    obtain ⟨k, a, rfl⟩ := exists_ball u
    obtain ⟨k', b, rfl⟩ := exists_ball v
    exact Or.symm h⟩
  loopless := by
    refine ⟨fun u h => ?_⟩
    obtain ⟨k, a, rfl⟩ := exists_ball u
    rcases h with h | h <;> exact absurd h.1 (by simp)

/-- `Statement:` `BTgraph.Adj (ball k a) (ball k' b) ↔
    (k' = k + 1 ∧ N k (b - a)) ∨ (k = k' + 1 ∧ N k' (a - b))`. -/
theorem adj_ball {k k' : ℤ} {a b : ℚ_[2]} :
    BTgraph.Adj (ball k a) (ball k' b) ↔
      (k' = k + 1 ∧ N k (b - a)) ∨ (k = k' + 1 ∧ N k' (a - b)) := Iff.rfl

/-- `Statement:` adjacent vertices have levels differing by one. -/
theorem adj_level {u v : BT} (h : BTgraph.Adj u v) :
    level v = level u + 1 ∨ level u = level v + 1 := by
  obtain ⟨k, a, rfl⟩ := exists_ball u
  obtain ⟨k', b, rfl⟩ := exists_ball v
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- `Statement:` the neighbours of `ball k a` are exactly `ball (k - 1) a`, `ball (k + 1) a` and
    `ball (k + 1) (a + 2 ^ k)`. -/
theorem adj_iff (k : ℤ) (a : ℚ_[2]) (w : BT) :
    BTgraph.Adj (ball k a) w ↔
      w = ball (k - 1) a ∨ w = ball (k + 1) a ∨ w = ball (k + 1) (a + 2 ^ k) := by
  obtain ⟨k', b, rfl⟩ := exists_ball w
  rw [adj_ball]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1
      rcases N_split h2 with h | h
      · exact Or.inr (Or.inl (ball_eq_iff.2 ⟨rfl, h⟩))
      · refine Or.inr (Or.inr (ball_eq_iff.2 ⟨rfl, ?_⟩))
        rwa [show b - (a + 2 ^ k) = b - a - 2 ^ k by ring]
    · refine Or.inl (ball_eq_iff.2 ⟨by omega, ?_⟩)
      rw [← neg_sub]; exact N_neg.2 h2
  · rintro (h | h | h) <;> obtain ⟨h1, h2⟩ := ball_eq_iff.1 h
    · refine Or.inr ⟨by omega, ?_⟩
      rw [← neg_sub]; exact N_neg.2 h2
    · subst h1
      exact Or.inl ⟨rfl, N_mono h2⟩
    · subst h1
      refine Or.inl ⟨rfl, ?_⟩
      have h2' : N k (b - (a + 2 ^ k)) := N_mono h2
      have h3 : N k ((2 : ℚ_[2]) ^ k) := by unfold N; rw [norm_two_zpow]
      have := N_add h2' h3
      rwa [show b - (a + 2 ^ k) + 2 ^ k = b - a by ring] at this

/-- `Statement:` the three neighbours of `adj_iff` are pairwise distinct. -/
theorem nbrs_distinct (k : ℤ) (a : ℚ_[2]) :
    ball (k - 1) a ≠ ball (k + 1) a ∧ ball (k - 1) a ≠ ball (k + 1) (a + 2 ^ k) ∧
      ball (k + 1) a ≠ ball (k + 1) (a + 2 ^ k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (ball_eq_iff.1 h).1; omega
  · have := (ball_eq_iff.1 h).1; omega
  · have h2 := (ball_eq_iff.1 h).2
    rw [show a - (a + 2 ^ k) = -(2 ^ k) by ring, N_neg] at h2
    unfold N at h2
    rw [norm_two_zpow] at h2
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    omega

/-- `Statement:` every vertex has a neighbour set `s` with `s.card = 3`. -/
theorem threeRegular (v : BT) : ∃ s : Finset BT, s.card = 3 ∧ ∀ w, BTgraph.Adj v w ↔ w ∈ s := by
  classical
  obtain ⟨k, a, rfl⟩ := exists_ball v
  obtain ⟨h12, h13, h23⟩ := nbrs_distinct k a
  refine ⟨{ball (k - 1) a, ball (k + 1) a, ball (k + 1) (a + 2 ^ k)},
    Finset.card_eq_three.2 ⟨_, _, _, h12, h13, h23, rfl⟩, fun w => ?_⟩
  rw [adj_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-! ### § III. It is a tree -/

/-- `Statement:` two neighbours of `v` one level below `v` coincide. -/
theorem lower_unique {v u u' : BT} (hu : BTgraph.Adj v u) (hu' : BTgraph.Adj v u')
    (hl : level u + 1 = level v) (hl' : level u' + 1 = level v) : u = u' := by
  obtain ⟨k, a, rfl⟩ := exists_ball v
  rw [adj_iff] at hu hu'
  rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl <;> simp at hl hl' ⊢ <;> omega

/-- `Statement:` a nonempty list of vertices has a member of maximal level. -/
theorem exists_max_level : ∀ (l : List BT), l ≠ [] →
    ∃ u ∈ l, ∀ x ∈ l, level x ≤ level u := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, by simp, by simp⟩
      | cons b t' =>
          rcases ih (by simp) with ⟨u, hu, hmax⟩
          by_cases hle : level u ≤ level a
          · refine ⟨a, by simp, ?_⟩
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact le_refl _
            · exact (hmax x hx').trans hle
          · refine ⟨u, List.mem_cons_of_mem _ hu, ?_⟩
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx'
            · omega
            · exact hmax x hx'

/-- `Statement:` `BTgraph.IsAcyclic`. -/
theorem bt_acyclic : BTgraph.IsAcyclic := by
  classical
  intro r c hc
  obtain ⟨u, hu_mem, hu_max⟩ := exists_max_level c.support c.support_ne_nil
  have hcyc' : (c.rotate u hu_mem).IsCycle := hc.rotate hu_mem
  have hrotnil : ¬ (c.rotate u hu_mem).Nil := hcyc'.not_nil
  have hmax' : ∀ x ∈ (c.rotate u hu_mem).support, level x ≤ level u := by
    intro x hx
    by_cases hxu : x = u
    · exact hxu ▸ le_refl _
    · have hs : (c.rotate u hu_mem).support = u :: (c.rotate u hu_mem).tail.support := by
        conv_lhs => rw [← (c.rotate u hu_mem).cons_tail_eq hrotnil]
        rw [Walk.support_cons]
      rw [hs, List.mem_cons] at hx
      have hxt := hx.resolve_left hxu
      rw [(c.rotate u hu_mem).support_tail_of_not_nil hrotnil] at hxt
      exact hu_max x (List.mem_of_mem_tail (((c.support_rotate u hu_mem).mem_iff).1 hxt))
  set c' := c.rotate u hu_mem with hc'def
  clear_value c'
  cases c' with
  | nil => exact hcyc'.not_nil .nil
  | @cons _ a _ h1 w1 =>
      have hau : a ≠ u := (h1.ne).symm
      have hqnil : ¬ w1.reverse.Nil := Walk.not_nil_of_ne h1.ne
      set b := w1.reverse.snd with hbdef
      have hub : BTgraph.Adj u b := w1.reverse.adj_snd hqnil
      have hb_mem : b ∈ w1.support := by
        have hmem : b ∈ w1.reverse.support := w1.reverse.getVert_mem_support 1
        rw [Walk.support_reverse, List.mem_reverse] at hmem
        exact hmem
      have hla : level a + 1 = level u := by
        have := hmax' a (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ w1.start_mem_support)
        rcases adj_level h1 with h | h <;> omega
      have hlb : level b + 1 = level u := by
        have := hmax' b (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hb_mem)
        rcases adj_level hub with h | h <;> omega
      have hab : a = b := lower_unique h1 hub hla hlb
      have hedge_rev : s(u, b) ∈ w1.reverse.edges := by
        have h2 : w1.reverse.edges = s(u, b) :: w1.reverse.tail.edges := by
          conv_lhs => rw [← w1.reverse.cons_tail_eq hqnil]
          rw [Walk.edges_cons]
        rw [h2]; exact List.mem_cons_self ..
      have hmem_w1 : s(u, b) ∈ w1.edges := by
        rw [Walk.edges_reverse, List.mem_reverse] at hedge_rev; exact hedge_rev
      have hnd_e := hcyc'.edges_nodup
      rw [Walk.edges_cons] at hnd_e
      have hsym : s(u, a) = s(u, b) := by rw [hab]
      exact (List.nodup_cons.1 hnd_e).1 (by rw [hsym]; exact hmem_w1)

/-- `Statement:` `ball m a` reaches `ball (m + n) a`. -/
theorem reach_up (m : ℤ) (a : ℚ_[2]) : ∀ n : ℕ, BTgraph.Reachable (ball m a) (ball (m + n) a)
  | 0 => by rw [Nat.cast_zero, add_zero]
  | n + 1 => (reach_up m a n).trans (Adj.reachable (Or.inl ⟨by push_cast; ring,
      by rw [sub_self]; exact N_zero _⟩))

/-- `Statement:` for `m ≤ k`, `ball m a` reaches `ball k a`. -/
theorem reach_le {m k : ℤ} (h : m ≤ k) (a : ℚ_[2]) : BTgraph.Reachable (ball m a) (ball k a) := by
  have hk : k = m + ((k - m).toNat : ℤ) := by omega
  rw [hk]; exact reach_up m a _

/-- `Statement:` `BTgraph.IsTree`. -/
theorem bt_isTree : BTgraph.IsTree := by
  have hconn : BTgraph.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨ball 0 0⟩⟩
    obtain ⟨k, a, rfl⟩ := exists_ball u
    obtain ⟨k', b, rfl⟩ := exists_ball v
    obtain ⟨m, hm⟩ := exists_N (a - b)
    set m' := min (min k k') m
    have heq : ball m' a = ball m' b := ball_eq_iff.2 ⟨rfl, N_anti (by omega) hm⟩
    have h1 := reach_le (show m' ≤ k by omega) a
    have h2 := reach_le (show m' ≤ k' by omega) b
    rw [heq] at h1
    exact h1.symm.trans h2
  exact ⟨hconn, bt_acyclic⟩

/-! ### § IV. The corpus `tree` embeds below the ball `ℤ_[2]` -/

/-- little-endian value of a digit string: `d₀ + 2 d₁ + 4 d₂ + …`. -/
def val : List (Fin 2) → ℕ
  | [] => 0
  | d :: l => d.val + 2 * val l

/-- `Statement:` `val (l ++ [d]) = val l + d * 2 ^ l.length`. -/
theorem val_append (l : List (Fin 2)) (d : Fin 2) : val (l ++ [d]) = val l + d.val * 2 ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons e l ih => simp only [List.cons_append, val, ih, List.length_cons, pow_succ]; ring

/-- `Statement:` `val l < 2 ^ l.length`. -/
theorem val_lt (l : List (Fin 2)) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons e l ih =>
      simp only [val, List.length_cons, pow_succ]
      have := e.isLt; omega

/-- `Statement:` strings of equal length with equal `val` are equal. -/
theorem val_inj : ∀ (l l' : List (Fin 2)), l.length = l'.length → val l = val l' → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | d :: l, e :: l', hlen, hv => by
      simp only [val] at hv
      have hd : d.val = e.val := by have := d.isLt; have := e.isLt; omega
      have := val_inj l l' (by simpa using hlen) (by omega)
      rw [Fin.ext hd, this]

/-- `Statement:` `N n (x - y) ↔ 2 ^ n ∣ (x - y)` for `x y : ℕ`. -/
theorem N_nat_sub_iff (n x y : ℕ) : N n ((x : ℚ_[2]) - y) ↔ ((2 : ℤ) ^ n) ∣ ((x : ℤ) - y) := by
  have := Padic.norm_int_le_pow_iff_dvd (p := 2) ((x : ℤ) - y) n
  push_cast at this
  exact this

/-- `Statement:` `x, y < 2 ^ n` and `2 ^ n ∣ x - y` give `x = y`. -/
theorem eq_of_dvd {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ((2 : ℤ) ^ n) ∣ ((x : ℤ) - y)) : x = y := by
  have hM : ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) := by push_cast; rfl
  rw [hM] at h
  have habs : |(x : ℤ) - y| < ((2 ^ n : ℕ) : ℤ) := by rw [abs_sub_lt_iff]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h habs
  omega

/-- the corpus vertex `v`, a ball of `ℤ_[2]`, as the ball `ball v.length (val v)` of `ℚ_[2]`. -/
def phi (v : Vtx) : BT := ball v.length (val v : ℚ_[2])

/-- `Statement:` `phi` is injective. -/
theorem phi_injective : Function.Injective phi := by
  intro v w h
  obtain ⟨h1, h2⟩ := ball_eq_iff.1 h
  have hlen : v.length = w.length := by exact_mod_cast h1
  rw [N_nat_sub_iff] at h2
  refine val_inj v w hlen (eq_of_dvd (val_lt v) (hlen ▸ val_lt w) h2)

/-- `Statement:` `Ch` between the images of `v` and `w` holds iff `w = v ++ [d]` for some digit `d`. -/
theorem ch_phi_iff (v w : Vtx) :
    Ch (v.length, (val v : ℚ_[2])) (w.length, (val w : ℚ_[2])) ↔ ∃ d : Fin 2, w = v ++ [d] := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    have hlen : w.length = v.length + 1 := by exact_mod_cast h1
    rcases w.eq_nil_or_concat with rfl | ⟨w', d, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen h2 ⊢
      rw [List.length_append, List.length_singleton] at hlen
      have hl' : w'.length = v.length := by omega
      refine ⟨d, ?_⟩
      rw [N_nat_sub_iff, val_append] at h2
      have h3 : ((2 : ℤ) ^ v.length) ∣ ((val w' : ℤ) - val v) := by
        have h4 : ((2 : ℤ) ^ v.length) ∣ ((d.val * 2 ^ w'.length : ℕ) : ℤ) :=
          ⟨d.val, by rw [hl']; push_cast; ring⟩
        have := dvd_sub h2 h4
        push_cast at this ⊢
        rwa [show (val w' : ℤ) + d.val * 2 ^ w'.length - val v - d.val * 2 ^ w'.length
          = val w' - val v by ring] at this
      rw [val_inj w' v hl' (eq_of_dvd (hl' ▸ val_lt w') (val_lt v) h3)]
  · rintro ⟨d, rfl⟩
    refine ⟨by simp, ?_⟩
    simp only
    rw [N_nat_sub_iff, val_append]
    exact ⟨d.val, by push_cast; ring⟩

/-- `phi` as a graph embedding `tree ↪g BTgraph`. -/
def emb : tree ↪g BTgraph where
  toFun := phi
  inj' := phi_injective
  map_rel_iff' {v w} := by
    change (Ch _ _ ∨ Ch _ _) ↔ _
    rw [ch_phi_iff, ch_phi_iff]
    rfl

/-- `Statement:` `EmbedsInThreeRegularTree` (`ZeroParadox/Valuation/BoundaryGap.lean`), witnessed by
    `BT`, `BTgraph`, `threeRegular`, `bt_isTree` and `emb`. -/
theorem embedsInThreeRegularTree : EmbedsInThreeRegularTree :=
  ⟨BT, BTgraph, fun v => threeRegular v, bt_isTree, ⟨emb⟩⟩

-- Statement: the root of `tree` lands on the ball `ℤ_[2]`, `ball 0 0`.
example : emb root = ball 0 0 := by simp [emb, phi, root, val]

/-- `Statement:` `ball 0 0` is adjacent to `ball (-1) 0`, and no `phi v` is `ball (-1) 0`.
    `Reading:` the third edge at the root of `tree`, to the ball `½ ℤ_[2]`, lies outside the image. -/
theorem third_nbr_not_in_range : BTgraph.Adj (ball 0 0) (ball (-1) 0) ∧
    ∀ v : Vtx, phi v ≠ ball (-1) 0 := by
  refine ⟨(adj_iff 0 0 _).2 (Or.inl (by norm_num)), fun v h => ?_⟩
  have := (ball_eq_iff.1 h).1
  omega

/-! ### § V. Affine maps act: `z ↦ c z + b`, `‖c‖ = 2 ^ (-m)` -/

/-- `(k, a) ↦ (k + m, c a + b)` on representatives. -/
def affRep (c b : ℚ_[2]) (m : ℤ) (p : ℤ × ℚ_[2]) : ℤ × ℚ_[2] := (p.1 + m, c * p.2 + b)

/-- `z ↦ c z + b` on balls, for `‖c‖ = 2 ^ (-m)`. -/
def aff (c b : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) : BT → BT :=
  Quotient.map (affRep c b m) (fun p q h => ⟨by simp [affRep, h.1], by
    show N (p.1 + m) ((c * p.2 + b) - (c * q.2 + b))
    rw [show (c * p.2 + b) - (c * q.2 + b) = c * (p.2 - q.2) by ring]
    exact (N_mul hc).1 h.2⟩)

/-- `Statement:` `aff c b m hc (ball k a) = ball (k + m) (c * a + b)`. -/
@[simp] theorem aff_ball (c b : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) (k : ℤ) (a : ℚ_[2]) :
    aff c b m hc (ball k a) = ball (k + m) (c * a + b) := rfl

/-- `Statement:` `aff c b m hc` preserves and reflects adjacency. -/
theorem aff_adj (c b : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) (u v : BT) :
    BTgraph.Adj (aff c b m hc u) (aff c b m hc v) ↔ BTgraph.Adj u v := by
  obtain ⟨k, a, rfl⟩ := exists_ball u
  obtain ⟨k', a', rfl⟩ := exists_ball v
  rw [aff_ball, aff_ball, adj_ball, adj_ball,
    show c * a' + b - (c * a + b) = c * (a' - a) by ring,
    show c * a + b - (c * a' + b) = c * (a - a') by ring, ← N_mul hc, ← N_mul hc]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by omega, h2⟩
  · exact Or.inr ⟨by omega, h2⟩
  · exact Or.inl ⟨by omega, h2⟩
  · exact Or.inr ⟨by omega, h2⟩

/-- `Statement:` `‖c‖ = 2 ^ (-m) → ‖c⁻¹‖ = 2 ^ (-(-m))`. -/
theorem norm_inv_of {c : ℚ_[2]} {m : ℤ} (hc : ‖c‖ = (2 : ℝ) ^ (-m)) :
    ‖c⁻¹‖ = (2 : ℝ) ^ (-(-m)) := by
  rw [norm_inv, hc, zpow_neg, inv_inv, neg_neg]

/-- `Statement:` `‖c‖ = 2 ^ (-m) → c ≠ 0`. -/
theorem ne_zero_of {c : ℚ_[2]} {m : ℤ} (hc : ‖c‖ = (2 : ℝ) ^ (-m)) : c ≠ 0 := by
  intro h; rw [h, norm_zero] at hc; exact absurd hc.symm (by positivity)

/-- the affine map `z ↦ c z + b` as a graph automorphism of `BTgraph`. -/
def affIso (c b : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) : BTgraph ≃g BTgraph where
  toFun := aff c b m hc
  invFun := aff c⁻¹ (-(c⁻¹ * b)) (-m) (norm_inv_of hc)
  left_inv v := by
    obtain ⟨k, a, rfl⟩ := exists_ball v
    rw [aff_ball, aff_ball, ball_eq_iff]
    refine ⟨by ring, ?_⟩
    rw [show c⁻¹ * (c * a + b) + -(c⁻¹ * b) - a = 0 by field_simp [ne_zero_of hc]; ring]
    exact N_zero _
  right_inv v := by
    obtain ⟨k, a, rfl⟩ := exists_ball v
    rw [aff_ball, aff_ball, ball_eq_iff]
    refine ⟨by ring, ?_⟩
    rw [show c * (c⁻¹ * a + -(c⁻¹ * b)) + b - a = 0 by field_simp [ne_zero_of hc]; ring]
    exact N_zero _
  map_rel_iff' {u v} := aff_adj c b m hc u v

/-! ### § VI. Moving the root: `z ↦ 2 z` -/

/-- `Statement:` `‖(2 : ℚ_[2])‖ = 2 ^ (-1)`. -/
theorem norm_two' : ‖(2 : ℚ_[2])‖ = (2 : ℝ) ^ (-(1 : ℤ)) := by rw [norm_two, zpow_neg_one]

/-- `z ↦ 2 z` as a graph automorphism of `BTgraph`. -/
def scale : BTgraph ≃g BTgraph := affIso 2 0 1 norm_two'

/-- `Statement:` `scale (ball k a) = ball (k + 1) (2 * a)`. -/
theorem scale_ball (k : ℤ) (a : ℚ_[2]) : scale (ball k a) = ball (k + 1) (2 * a) := by
  change aff 2 0 1 norm_two' (ball k a) = _
  rw [aff_ball, add_zero]

/-- `Statement:` `scale (ball 0 0) = ball 1 0` and `ball 1 0 ≠ ball 0 0`.
    `Reading:` the root of `tree`, the ball `ℤ_[2]`, moves to `2 ℤ_[2]`. -/
theorem scale_moves_root : scale (ball 0 0) = ball 1 0 ∧ ball 1 0 ≠ ball 0 0 := by
  refine ⟨by rw [scale_ball]; norm_num, fun h => ?_⟩
  have := (ball_eq_iff.1 h).1; omega

/-- `Statement:` `level (scale v) = level v + 1`. -/
theorem level_scale (v : BT) : level (scale v) = level v + 1 := by
  obtain ⟨k, a, rfl⟩ := exists_ball v
  rw [scale_ball]; rfl

/-- `Statement:` `scale v ≠ v` for every vertex. -/
theorem scale_no_fixed (v : BT) : scale v ≠ v := by
  intro h; have := congrArg level h; rw [level_scale] at this; omega

/-- `Statement:` `scale (ball n 0) = ball (n + 1) 0`, and the two are adjacent.
    `Reading:` a translation by one edge along the axis of balls about 0. -/
theorem scale_axis (n : ℤ) : scale (ball n 0) = ball (n + 1) 0 ∧
    BTgraph.Adj (ball n 0) (ball (n + 1) 0) := by
  refine ⟨by rw [scale_ball, mul_zero], Or.inl ⟨rfl, by rw [sub_self]; exact N_zero _⟩⟩

/-- `Statement:` `scale.symm (ball 0 0) = ball (-1) 0`. `Reading:` halving sends the root of
    `tree` to its third neighbour `½ ℤ_[2]`, off the image of `tree` (`third_nbr_not_in_range`). -/
theorem scale_symm_root : scale.symm (ball 0 0) = ball (-1) 0 := by
  rw [RelIso.symm_apply_eq, scale_ball]; norm_num

/-- `Statement:` `scale (phi v) = phi ([0] ++ v)`.
    `Reading:` on the image of `tree`, doubling is the prefix map `x ↦ [0] ++ x` (`adj_prefix_iff`). -/
theorem scale_phi (v : Vtx) : scale (phi v) = phi ([0] ++ v) := by
  rw [phi, phi, scale_ball]
  simp only [List.singleton_append, List.length_cons, val, Fin.val_zero]
  congr 1; push_cast; ring

/-! ### § VII. Fixing the root and swapping its halves: `z ↦ -1 - z` -/

/-- `Statement:` `‖(-1 : ℚ_[2])‖ = 2 ^ (-0)`. -/
theorem norm_neg_one' : ‖(-1 : ℚ_[2])‖ = (2 : ℝ) ^ (-(0 : ℤ)) := by simp

/-- `z ↦ -1 - z` as a graph automorphism of `BTgraph`. -/
def comp : BTgraph ≃g BTgraph := affIso (-1) (-1) 0 norm_neg_one'

/-- `Statement:` `comp (ball k a) = ball k (-1 - a)`. -/
theorem comp_ball (k : ℤ) (a : ℚ_[2]) : comp (ball k a) = ball k (-1 - a) := by
  change aff (-1) (-1) 0 norm_neg_one' (ball k a) = _
  rw [aff_ball, add_zero]; congr 1; ring

/-- `Statement:` `N 0 1`. -/
theorem N_zero_one : N 0 1 := by unfold N; simp

/-- `Statement:` `comp` fixes `ball 0 0` and exchanges `ball 1 0` and `ball 1 1`. -/
theorem comp_fixes_root_swaps :
    comp (ball 0 0) = ball 0 0 ∧ comp (ball 1 0) = ball 1 1 ∧ comp (ball 1 1) = ball 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [comp_ball, ball_eq_iff]
    refine ⟨rfl, ?_⟩
    rw [show (-1 : ℚ_[2]) - 0 - 0 = -1 by ring, N_neg]; exact N_zero_one
  · rw [comp_ball, ball_eq_iff]
    refine ⟨rfl, ?_⟩
    rw [show (-1 : ℚ_[2]) - 0 - 1 = -2 by ring, N_neg]; unfold N; rw [norm_two]; norm_num
  · rw [comp_ball, ball_eq_iff]
    refine ⟨rfl, ?_⟩
    rw [show (-1 : ℚ_[2]) - 1 - 0 = -2 by ring, N_neg]; unfold N; rw [norm_two]; norm_num

/-- `Statement:` `val (l.map Fin.rev) + val l + 1 = 2 ^ l.length`. -/
theorem val_rev (l : List (Fin 2)) : val (l.map Fin.rev) + val l + 1 = 2 ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons d l ih =>
      simp only [List.map_cons, val, List.length_cons, pow_succ, Fin.val_rev]
      have := d.isLt; omega

/-- `Statement:` `comp (phi v) = phi (v.map Fin.rev)`.
    `Reading:` on the image of `tree`, `z ↦ -1 - z` is the digitwise flip. -/
theorem comp_phi (v : Vtx) : comp (phi v) = phi (v.map Fin.rev) := by
  rw [phi, phi, comp_ball, ball_eq_iff, List.length_map]
  refine ⟨rfl, ?_⟩
  have h := val_rev v
  have hq : ((val (v.map Fin.rev) : ℕ) : ℚ_[2]) = 2 ^ v.length - 1 - val v := by
    have := congrArg (fun n : ℕ => (n : ℚ_[2])) h
    push_cast at this
    linear_combination this
  rw [hq, show (-1 : ℚ_[2]) - val v - (2 ^ v.length - 1 - val v) = -(2 ^ (v.length : ℤ)) by
    rw [zpow_natCast]; ring, N_neg]
  unfold N; rw [norm_two_zpow]

/-! ### § VIII. The link to `ballLine` (`ZeroParadox/Valuation/BallLine.lean`) -/

/-- `Statement:` `N k x ↔ x ∈ ballLine k`. -/
theorem N_iff_mem_ballLine (k : ℤ) (x : ℚ_[2]) : N k x ↔ x ∈ ballLine k := by
  rw [ballLine, Metric.mem_closedBall, dist_zero_right]; rfl

/-- `Statement:` `(fun z => 2 * z) '' ballLine n = ballLine (n + 1)`. -/
theorem two_mul_image_ballLine (n : ℤ) :
    (fun z : ℚ_[2] => 2 * z) '' ballLine n = ballLine (n + 1) := by
  ext y
  simp only [Set.mem_image, ← N_iff_mem_ballLine]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (N_mul norm_two').1 hx
  · intro hy
    refine ⟨2⁻¹ * y, (N_mul norm_two').2 ?_, by field_simp⟩
    rwa [show (2 : ℚ_[2]) * (2⁻¹ * y) = y by field_simp]

/-! ### § IX. Valuation bookkeeping -/

/-- `Statement:` for `x ≠ 0`, `‖x‖ = 2 ^ (-x.valuation)`. -/
theorem hnorm {x : ℚ_[2]} (hx : x ≠ 0) : ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
  have := Padic.norm_eq_zpow_neg_valuation (p := 2) hx
  push_cast at this
  exact this

/-- `Statement:` for `x ≠ 0`, `N k x ↔ k ≤ x.valuation`. -/
theorem N_iff_val {k : ℤ} {x : ℚ_[2]} (hx : x ≠ 0) : N k x ↔ k ≤ x.valuation := by
  unfold N; rw [hnorm hx, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega

/-- `Statement:` `¬ N k x → x ≠ 0`. -/
theorem ne_zero_of_not_N {k : ℤ} {x : ℚ_[2]} (h : ¬ N k x) : x ≠ 0 := by
  rintro rfl; exact h (N_zero k)

/-- `Statement:` `¬ N k a → N k (a - b) → b ≠ 0 ∧ b.valuation = a.valuation`. -/
theorem val_eq_of_close {k : ℤ} {a b : ℚ_[2]} (ha : ¬ N k a) (h : N k (a - b)) :
    b ≠ 0 ∧ b.valuation = a.valuation := by
  have ha0 := ne_zero_of_not_N ha
  have hva : a.valuation < k := by rw [N_iff_val ha0] at ha; omega
  have hb : ¬ N k b := fun hb => ha (by
    have := N_add h hb; rwa [sub_add_cancel] at this)
  have hb0 := ne_zero_of_not_N hb
  have hvb : b.valuation < k := by rw [N_iff_val hb0] at hb; omega
  refine ⟨hb0, le_antisymm ?_ ?_⟩
  · have h1 : N b.valuation b := (N_iff_val hb0).2 le_rfl
    have h2 : N b.valuation (a - b) := N_anti hvb.le h
    have := N_add h2 h1
    rw [sub_add_cancel, N_iff_val ha0] at this; exact this
  · have h1 : N a.valuation a := (N_iff_val ha0).2 le_rfl
    have h2 : N a.valuation (a - b) := N_anti hva.le h
    have := N_sub h1 h2
    rw [sub_sub_cancel, N_iff_val hb0] at this; exact this

/-- `Statement:` for nonzero `a`, `b` of equal valuation, `‖a⁻¹ * b⁻¹‖ = 2 ^ (-(-2 * a.valuation))`. -/
theorem norm_inv_mul_inv {a b : ℚ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) (hv : b.valuation = a.valuation) :
    ‖a⁻¹ * b⁻¹‖ = (2 : ℝ) ^ (-(-2 * a.valuation)) := by
  rw [norm_mul, norm_inv, norm_inv, hnorm ha, hnorm hb, hv, ← mul_inv, ← zpow_add₀ (by norm_num)]
  rw [← zpow_neg]; congr 1; ring

/-- `Statement:` for nonzero `a`, `b` of equal valuation, `N k (a - b) → N (k - 2 * a.valuation) (b⁻¹ - a⁻¹)`. -/
theorem N_inv_sub {k : ℤ} {a b : ℚ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) (hv : b.valuation = a.valuation)
    (h : N k (a - b)) : N (k - 2 * a.valuation) (b⁻¹ - a⁻¹) := by
  have := (N_mul (norm_inv_mul_inv ha hb hv)).1 h
  rw [show a⁻¹ * b⁻¹ * (a - b) = b⁻¹ - a⁻¹ by field_simp] at this
  rwa [show k + -2 * a.valuation = k - 2 * a.valuation by ring] at this

/-! ### § X. The neighbours of a vertex: the projective line over the field with two elements

`Reading:` standard statement: the neighbours of a vertex of the Bruhat–Tits tree are the points of
the projective line over the residue field (Serre, *Trees*, II.1; Ludwig–Merten, arXiv:2505.12933,
`BruhatTits.neighborSetEquivProjectivization`). Here the residue field has two elements. -/

/-- the neighbours of `ball k a`: `none` is the double, `some d` the half with next digit `d`. -/
def nb (k : ℤ) (a : ℚ_[2]) : Option (Fin 2) → BT
  | none => ball (k - 1) a
  | some d => ![ball (k + 1) a, ball (k + 1) (a + 2 ^ k)] d

/-- `Statement:` `Set.range (nb k a) = BTgraph.neighborSet (ball k a)`. -/
theorem nb_range (k : ℤ) (a : ℚ_[2]) : Set.range (nb k a) = BTgraph.neighborSet (ball k a) := by
  ext w
  rw [Set.mem_range, mem_neighborSet, adj_iff]
  constructor
  · rintro ⟨o, rfl⟩
    rcases o with _ | d
    · exact Or.inl rfl
    · fin_cases d
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    exacts [⟨none, rfl⟩, ⟨some 0, rfl⟩, ⟨some 1, rfl⟩]

/-- `Statement:` `nb k a` is injective. -/
theorem nb_injective (k : ℤ) (a : ℚ_[2]) : Function.Injective (nb k a) := by
  obtain ⟨h12, h13, h23⟩ := nbrs_distinct k a
  intro o o' h
  rcases o with _ | d <;> rcases o' with _ | e
  · rfl
  · fin_cases e
    · exact absurd h h12
    · exact absurd h h13
  · fin_cases d
    · exact absurd h.symm h12
    · exact absurd h.symm h13
  · fin_cases d <;> fin_cases e
    · rfl
    · exact absurd h h23
    · exact absurd h.symm h23
    · rfl

/-- `Statement:` `Nonempty (BTgraph.neighborSet v ≃ Option (Fin 2))` for every vertex `v`.
    `Reading:` the double is the adjoined point `none`; the two halves are the digits. -/
theorem neighborSet_equiv_option (v : BT) : Nonempty (BTgraph.neighborSet v ≃ Option (Fin 2)) := by
  obtain ⟨k, a, rfl⟩ := exists_ball v
  exact ⟨((Equiv.ofInjective _ (nb_injective k a)).trans
    (Equiv.subtypeEquivProp (p := (· ∈ Set.range (nb k a)))
    (q := (· ∈ BTgraph.neighborSet (ball k a))) (by rw [nb_range]))).symm⟩

open scoped LinearAlgebra.Projectivization in
/-- `Statement:` `Nonempty (BTgraph.neighborSet v ≃ ℙ (ZMod 2) (Fin 2 → ZMod 2))` for every vertex `v`
    (cardinality from Mathlib `Projectivization.card_of_finrank_two`). -/
theorem neighborSet_equiv_projLine (v : BT) :
    Nonempty (BTgraph.neighborSet v ≃ ℙ (ZMod 2) (Fin 2 → ZMod 2)) := by
  obtain ⟨e⟩ := neighborSet_equiv_option v
  have hP : Nat.card (ℙ (ZMod 2) (Fin 2 → ZMod 2)) = 3 := by
    rw [Projectivization.card_of_finrank_two (ZMod 2) (Fin 2 → ZMod 2) (by simp)]
    simp
  have hO : Nat.card (Option (Fin 2)) = 3 := by simp
  obtain ⟨f⟩ := (Finite.card_eq (α := Option (Fin 2)) (β := ℙ (ZMod 2) (Fin 2 → ZMod 2))).1
    (hO.trans hP.symm)
  exact ⟨e.trans f⟩

/-- `Statement:` `Nonempty (tree.neighborSet root ≃ Fin 2)`.
    `Reading:` CONTROL: in the rooted tree the root has two neighbours, not three. -/
theorem tree_root_nbrs_equiv : Nonempty (tree.neighborSet root ≃ Fin 2) := by
  refine ⟨{ toFun := fun w => if w.1 = [0] then 0 else 1
            invFun := fun d => ⟨[d], ?_⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · exact Or.inl ⟨d, rfl⟩
  · rintro ⟨w, hw⟩
    have hw' : w ∈ tree.neighborSet root := hw
    rw [neighborSet_root] at hw'
    rcases hw' with rfl | rfl
    · rfl
    · rfl
  · intro d; fin_cases d <;> rfl

/-! ### § XI. Inversion `z ↦ 1 / z` -/

open Classical in
/-- on representatives: a ball about 0 of radius `2 ^ (-k)` goes to the ball about 0 of radius
    `2 ^ k`; a ball missing 0 goes to the ball about `a⁻¹` of radius `2 ^ (-k) / ‖a‖ ^ 2`. -/
def invRep (p : ℤ × ℚ_[2]) : ℤ × ℚ_[2] :=
  if N p.1 p.2 then (-p.1, 0) else (p.1 - 2 * p.2.valuation, p.2⁻¹)

/-- `Statement:` `p ≈ q → invRep p ≈ invRep q`. -/
theorem invRep_resp (p q : ℤ × ℚ_[2]) (h : p ≈ q) : invRep p ≈ invRep q := by
  obtain ⟨k, a⟩ := p
  obtain ⟨k', b⟩ := q
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1
  by_cases ha : N k a
  · have hb : N k b := by have := N_sub ha h2; rwa [sub_sub_cancel] at this
    simp only [invRep, ha, hb, ↓reduceIte]
    exact ⟨rfl, by simp only [sub_self]; exact N_zero _⟩
  · have hb : ¬ N k b := fun hb => ha (by have := N_add h2 hb; rwa [sub_add_cancel] at this)
    obtain ⟨hb0, hv⟩ := val_eq_of_close ha h2
    simp only [invRep, ha, hb, ↓reduceIte]
    refine ⟨by simp [hv], ?_⟩
    have := N_inv_sub hb0 (ne_zero_of_not_N ha) hv.symm (by rw [← neg_sub]; exact N_neg.2 h2)
    simp only
    rwa [hv] at this

/-- `z ↦ 1 / z` on vertices. -/
def invV : BT → BT := Quotient.map invRep invRep_resp

/-- `Statement:` `N k a → invV (ball k a) = ball (-k) 0`. -/
theorem invV_ball_of_N {k : ℤ} {a : ℚ_[2]} (h : N k a) : invV (ball k a) = ball (-k) 0 := by
  change Quotient.mk _ (invRep (k, a)) = _
  simp only [invRep, h, ↓reduceIte]; rfl

/-- `Statement:` `¬ N k a → invV (ball k a) = ball (k - 2 * a.valuation) a⁻¹`. -/
theorem invV_ball_of_not {k : ℤ} {a : ℚ_[2]} (h : ¬ N k a) :
    invV (ball k a) = ball (k - 2 * a.valuation) a⁻¹ := by
  change Quotient.mk _ (invRep (k, a)) = _
  simp only [invRep, h, ↓reduceIte]; rfl

/-- `Statement:` `invV (invV v) = v`. -/
theorem invV_invol (v : BT) : invV (invV v) = v := by
  obtain ⟨k, a, rfl⟩ := exists_ball v
  by_cases h : N k a
  · rw [invV_ball_of_N h, invV_ball_of_N (N_zero _), neg_neg, ball_eq_iff]
    exact ⟨rfl, by rw [zero_sub]; exact N_neg.2 h⟩
  · have ha0 := ne_zero_of_not_N h
    have hva : a.valuation < k := by rw [N_iff_val ha0] at h; omega
    have h' : ¬ N (k - 2 * a.valuation) a⁻¹ := by
      rw [N_iff_val (inv_ne_zero ha0), Padic.valuation_inv]; omega
    rw [invV_ball_of_not h, invV_ball_of_not h', Padic.valuation_inv, inv_inv]
    congr 1; ring

/-- `Statement:` `N k (b - a) → BTgraph.Adj (invV (ball k a)) (invV (ball (k + 1) b))`. -/
theorem invV_adj_child (k : ℤ) (a b : ℚ_[2]) (h : N k (b - a)) :
    BTgraph.Adj (invV (ball k a)) (invV (ball (k + 1) b)) := by
  by_cases hb : N (k + 1) b
  · have ha : N k a := by have := N_sub (N_mono hb) h; rwa [sub_sub_cancel] at this
    rw [invV_ball_of_N ha, invV_ball_of_N hb, adj_ball]
    exact Or.inr ⟨by ring, by rw [sub_self]; exact N_zero _⟩
  · by_cases ha : N k a
    · have hbk : N k b := by have := N_add h ha; rwa [sub_add_cancel] at this
      have hb0 := ne_zero_of_not_N hb
      have hvb : b.valuation = k := by
        rw [N_iff_val hb0] at hb hbk; omega
      rw [invV_ball_of_N ha, invV_ball_of_not hb, adj_ball, hvb]
      refine Or.inl ⟨by ring, ?_⟩
      rw [sub_zero, N_iff_val (inv_ne_zero hb0), Padic.valuation_inv, hvb]
    · have hb' : ¬ N k b := fun hbk => ha (by
        have := N_sub hbk h; rwa [sub_sub_cancel] at this)
      have hb'' : N k (a - b) := by rw [← neg_sub]; exact N_neg.2 h
      obtain ⟨hb0, hv⟩ := val_eq_of_close ha hb''
      rw [invV_ball_of_not ha, invV_ball_of_not hb, adj_ball, hv]
      refine Or.inl ⟨by ring, N_inv_sub (ne_zero_of_not_N ha) hb0 hv hb''⟩

/-- `Statement:` `BTgraph.Adj u v → BTgraph.Adj (invV u) (invV v)`. -/
theorem invV_adj {u v : BT} (h : BTgraph.Adj u v) : BTgraph.Adj (invV u) (invV v) := by
  obtain ⟨k, a, rfl⟩ := exists_ball u
  obtain ⟨k', b, rfl⟩ := exists_ball v
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2; subst h1; exact invV_adj_child k a b h2
  · simp only at h1 h2; subst h1; exact (invV_adj_child k' b a h2).symm

/-- `z ↦ 1 / z` as a graph automorphism of `BTgraph`, its own inverse. -/
def invIso : BTgraph ≃g BTgraph where
  toFun := invV
  invFun := invV
  left_inv := invV_invol
  right_inv := invV_invol
  map_rel_iff' {u v} := ⟨fun h => by simpa [invV_invol] using invV_adj h, invV_adj⟩

/-- `Statement:` `invIso v = invV v`. -/
theorem invIso_apply (v : BT) : invIso v = invV v := rfl

/-- `Statement:` `invIso (invIso v) = v`. -/
theorem invIso_involutive : Function.Involutive invIso := invV_invol

/-- `Statement:` `invIso` fixes `ball 0 0` and `ball 1 1`, and exchanges `ball (-1) 0` and `ball 1 0`.
    `Reading:` inversion fixes the root `ℤ_[2]` and carries its cut edge (to `½ ℤ_[2]`) onto a child
    edge (to `2 ℤ_[2]`). -/
theorem invIso_fixes_root_moves_cut :
    invIso (ball 0 0) = ball 0 0 ∧ invIso (ball (-1) 0) = ball 1 0 ∧
      invIso (ball 1 0) = ball (-1) 0 ∧ invIso (ball 1 1) = ball 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [invIso_apply, invV_ball_of_N (N_zero 0)]; rfl
  · rw [invIso_apply, invV_ball_of_N (N_zero _)]; rfl
  · rw [invIso_apply, invV_ball_of_N (N_zero _)]
  · have h : ¬ N 1 (1 : ℚ_[2]) := by
      rw [N_iff_val one_ne_zero, Padic.valuation_one]; omega
    rw [invIso_apply, invV_ball_of_not h, Padic.valuation_one, inv_one]; rfl

/-! ### § XII. The vertex stabiliser acts through all six permutations of the three neighbours -/

/-- some automorphism fixes `ball 0 0` and acts on its neighbours by `σ`. -/
def Realizes (σ : Equiv.Perm (Option (Fin 2))) : Prop :=
  ∃ φ : BTgraph ≃g BTgraph, φ (ball 0 0) = ball 0 0 ∧ ∀ o, φ (nb 0 0 o) = nb 0 0 (σ o)

/-- `Statement:` the neighbours of `ball 0 0` are `ball (-1) 0`, `ball 1 0`, `ball 1 1`. -/
theorem nb00 : nb 0 0 none = ball (-1) 0 ∧ nb 0 0 (some 0) = ball 1 0 ∧
    nb 0 0 (some 1) = ball 1 1 := by
  refine ⟨rfl, rfl, ?_⟩
  change ball (0 + 1) (0 + 2 ^ (0 : ℤ)) = ball 1 1
  norm_num

/-- `Statement:` `Realizes 1`. -/
theorem realizes_one : Realizes 1 := ⟨RelIso.refl _, rfl, fun _ => rfl⟩

/-- `Statement:` `Realizes σ → Realizes τ → Realizes (σ * τ)`. -/
theorem realizes_mul {σ τ} (hσ : Realizes σ) (hτ : Realizes τ) : Realizes (σ * τ) := by
  obtain ⟨φ, h1, h2⟩ := hσ
  obtain ⟨ψ, h3, h4⟩ := hτ
  refine ⟨ψ.trans φ, ?_, fun o => ?_⟩
  · change φ (ψ _) = _; rw [h3, h1]
  · change φ (ψ _) = _; rw [h4, h2]; rfl

/-- `Statement:` `Realizes σ → Realizes σ⁻¹`. -/
theorem realizes_inv {σ} (hσ : Realizes σ) : Realizes σ⁻¹ := by
  obtain ⟨φ, h1, h2⟩ := hσ
  refine ⟨φ.symm, ?_, fun o => ?_⟩
  · rw [RelIso.symm_apply_eq, h1]
  · rw [RelIso.symm_apply_eq, h2]; simp

/-- `Statement:` `comp` fixes `ball (-1) 0` and exchanges `ball 1 0` and `ball 1 1`. -/
theorem comp_nb00 : comp (ball (-1) 0) = ball (-1) 0 ∧ comp (ball 1 0) = ball 1 1 ∧
    comp (ball 1 1) = ball 1 0 := by
  refine ⟨?_, comp_fixes_root_swaps.2⟩
  rw [comp_ball, ball_eq_iff]
  refine ⟨rfl, ?_⟩
  rw [show (-1 : ℚ_[2]) - 0 - 0 = -1 by ring, N_neg]; unfold N; simp

/-- `Statement:` `Realizes (Equiv.swap (some 0) (some 1))`, by `comp`. -/
theorem realizes_swap01 : Realizes (Equiv.swap (some 0) (some 1)) := by
  obtain ⟨n0, n1, n2⟩ := nb00
  obtain ⟨c0, c1, c2⟩ := comp_nb00
  refine ⟨comp, comp_fixes_root_swaps.1, fun o => ?_⟩
  rcases o with _ | d
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), n0, c0]
  · fin_cases d
    · simp only [Fin.zero_eta, Fin.isValue, Equiv.swap_apply_left]; rw [n1, n2, c1]
    · simp only [Fin.mk_one, Fin.isValue, Equiv.swap_apply_right]; rw [n1, n2, c2]

/-- `Statement:` `Realizes (Equiv.swap none (some 0))`, by `invIso`. -/
theorem realizes_swapN0 : Realizes (Equiv.swap none (some 0)) := by
  obtain ⟨n0, n1, n2⟩ := nb00
  obtain ⟨i0, i1, i2, i3⟩ := invIso_fixes_root_moves_cut
  refine ⟨invIso, i0, fun o => ?_⟩
  rcases o with _ | d
  · rw [Equiv.swap_apply_left, n0, n1, i1]
  · fin_cases d
    · simp only [Fin.zero_eta, Fin.isValue, Equiv.swap_apply_right]; rw [n0, n1, i2]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), n2, i3]

/-- `Statement:` `Realizes (Equiv.swap none (some 1))`. -/
theorem realizes_swapN1 : Realizes (Equiv.swap none (some 1)) := by
  have h : Equiv.swap (none : Option (Fin 2)) (some 1) =
      Equiv.swap (some (0 : Fin 2)) (some 1) * Equiv.swap (none : Option (Fin 2)) (some 0) *
        (Equiv.swap (some (0 : Fin 2)) (some 1))⁻¹ := by
    ext o : 1; revert o; decide
  rw [h]
  exact realizes_mul (realizes_mul realizes_swap01 realizes_swapN0) (realizes_inv realizes_swap01)

/-- `Statement:` every `σ : Equiv.Perm (Option (Fin 2))` is realized by an automorphism of `BTgraph`
    fixing `ball 0 0`.
    `Reading:` the vertex stabiliser acts on the three neighbours through all six permutations,
    the double (`none`) included. -/
theorem stabiliser_acts_fully (σ : Equiv.Perm (Option (Fin 2))) : Realizes σ := by
  have hσ : σ ∈ Subgroup.closure {τ : Equiv.Perm (Option (Fin 2)) | τ.IsSwap} := by
    rw [Equiv.Perm.closure_isSwap]; trivial
  induction hσ using Subgroup.closure_induction with
  | mem τ hτ =>
      obtain ⟨x, y, hxy, rfl⟩ := hτ
      rcases x with _ | d <;> rcases y with _ | e
      · exact absurd rfl hxy
      · fin_cases e
        · exact realizes_swapN0
        · exact realizes_swapN1
      · rw [Equiv.swap_comm]
        fin_cases d
        · exact realizes_swapN0
        · exact realizes_swapN1
      · fin_cases d <;> fin_cases e
        · exact absurd rfl hxy
        · exact realizes_swap01
        · rw [Equiv.swap_comm]; exact realizes_swap01
        · exact absurd rfl hxy
  | one => exact realizes_one
  | mul _ _ _ _ h1 h2 => exact realizes_mul h1 h2
  | inv _ _ h => exact realizes_inv h

/-- the 3-cycle `none → some 0 → some 1 → none` on `Option (Fin 2)`. -/
def cyc3 : Equiv.Perm (Option (Fin 2)) :=
  Equiv.swap (none : Option (Fin 2)) (some 0) * Equiv.swap (some (0 : Fin 2)) (some 1)

/-- `Statement:` some automorphism fixing `ball 0 0` returns no neighbour of it in two steps and every
    neighbour in three. -/
theorem three_cycle_at_root : ∃ φ : BTgraph ≃g BTgraph, φ (ball 0 0) = ball 0 0 ∧
    ∀ o, φ (φ (nb 0 0 o)) ≠ nb 0 0 o ∧ φ (φ (φ (nb 0 0 o))) = nb 0 0 o := by
  have h2 : ∀ o : Option (Fin 2), cyc3 (cyc3 o) ≠ o := by decide
  have h3 : ∀ o : Option (Fin 2), cyc3 (cyc3 (cyc3 o)) = o := by decide
  obtain ⟨φ, h0, h⟩ := stabiliser_acts_fully cyc3
  refine ⟨φ, h0, fun o => ⟨?_, ?_⟩⟩
  · rw [h, h]; intro he
    exact h2 o (nb_injective 0 0 he)
  · rw [h, h, h, h3]

/-- `Statement:` every automorphism of `tree` is an involution on the neighbours of `root`.
    `Reading:` CONTROL: rooted, the stabiliser acts through two permutations, not six. -/
theorem tree_root_nbr_involutive (φ : tree ≃g tree) (w : Vtx) (hw : tree.Adj root w) :
    φ (φ w) = w := by
  have hr := treeIso_fixes_root φ
  have mem : ∀ x, tree.Adj root x → x = [0] ∨ x = [1] := by
    intro x hx
    have : x ∈ tree.neighborSet root := hx
    rw [neighborSet_root] at this; simpa [root] using this
  have img : ∀ x, tree.Adj root x → tree.Adj root (φ x) := by
    intro x hx; rw [← hr]; exact φ.map_adj_iff.2 hx
  have a0 : tree.Adj root [0] := Or.inl ⟨0, rfl⟩
  have a1 : tree.Adj root [1] := Or.inl ⟨1, rfl⟩
  have n01 : ([0] : Vtx) ≠ [1] := by decide
  rcases mem _ (img _ a0) with h0 | h0 <;> rcases mem _ (img _ a1) with h1 | h1 <;>
    rcases mem _ hw with rfl | rfl
  all_goals first
    | exact absurd (φ.injective (h0.trans h1.symm)) n01
    | (rw [h0, h0])
    | (rw [h1, h1])
    | (rw [h0, h1])
    | (rw [h1, h0])

/-- `Statement:` no automorphism of `tree` moves a neighbour of `root` off itself in two steps. -/
theorem tree_no_three_cycle (φ : tree ≃g tree) :
    ¬ ∃ w, tree.Adj root w ∧ φ (φ w) ≠ w :=
  fun ⟨w, hw, hne⟩ => hne (tree_root_nbr_involutive φ w hw)

/-! ### § XIII. Doubling in both charts -/

open OnePoint

/-- `Statement:` `scale (ball (-1) 0) = ball 0 0`. -/
theorem scale_half_root : scale (ball (-1) 0) = ball 0 0 := by
  rw [scale_ball]; norm_num

/-- `Statement:` `scale (phi l) = phi (0 :: l)`. -/
theorem scale_phi_cons (l : Vtx) : scale (phi l) = phi (0 :: l) := scale_phi l

/-- `Statement:` for `n ≠ 0`, `rScale n p = p ↔ p = 0 ∨ p = ∞` on `Sphere`.
    `Reading:` pointwise fixing of the two points 0 and ∞, nothing more; not a witness for the pole
    coincidence. The finite-point half is an instance of Mathlib
    `Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff`, which covers finite points
    only; ∞ is handled here separately. -/
theorem rScale_fixed_iff {n : ℤ} (hn : n ≠ 0) (p : Sphere) :
    rScale n p = p ↔ p = OnePoint.some (0 : ℚ_[2]) ∨ p = ∞ := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe x =>
      rw [rScale_coe]
      simp only [OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
      constructor
      · intro h
        by_contra hx
        have h1 : (2 : ℚ_[2]) ^ n = 1 := by
          have := congrArg (· * x⁻¹) h
          simpa [mul_assoc, mul_inv_cancel₀ hx] using this
        have h2 := congrArg norm h1
        rw [norm_two_zpow, norm_one] at h2
        have : -n = 0 := by
          have := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1))
          exact this (by simpa using h2)
        omega
      · rintro rfl; simp

/-! ### § XIV. The digit flip in both charts -/

/-- `Statement:` for `k ≤ 0`, `comp (ball k 0) = ball k 0`. -/
theorem comp_fixes_ray {k : ℤ} (hk : k ≤ 0) : comp (ball k 0) = ball k 0 := by
  rw [comp_ball, ball_eq_iff]
  refine ⟨rfl, ?_⟩
  rw [show (-1 : ℚ_[2]) - 0 - 0 = -1 by ring, N_neg]
  unfold N; rw [norm_one]; exact one_le_zpow₀ (by norm_num) (by omega)

/-- `Statement:` `comp (ball k a) = ball k a ↔ N (k - 1) (a + 2⁻¹)`. -/
theorem comp_fixed_iff (k : ℤ) (a : ℚ_[2]) :
    comp (ball k a) = ball k a ↔ N (k - 1) (a + 2⁻¹) := by
  rw [comp_ball, ball_eq_iff, N_mul (k := k - 1) norm_two', sub_add_cancel]
  simp only [true_and]
  rw [show (-1 : ℚ_[2]) - a - a = -(2 * (a + 2⁻¹)) by field_simp; ring, N_neg]

/-- `Statement:` `¬ N 0 (-(2 : ℚ_[2])⁻¹)`. -/
theorem neg_half_not_int : ¬ N 0 (-(2 : ℚ_[2])⁻¹) := by
  unfold N; rw [norm_neg, norm_inv, norm_two]; norm_num

/-- `z ↦ -1 - z` on `Sphere`, fixing `∞`. -/
def rFlip : Sphere → Sphere
  | (∞ : Sphere) => ∞
  | OnePoint.some x => OnePoint.some (-1 - x)

/-- `Statement:` `rFlip p = p ↔ p = -1/2 ∨ p = ∞`. -/
theorem rFlip_fixed_iff (p : Sphere) :
    rFlip p = p ↔ p = OnePoint.some (-(2 : ℚ_[2])⁻¹) ∨ p = ∞ := by
  induction p using OnePoint.rec with
  | infty => simp [rFlip]
  | coe x =>
      simp only [rFlip, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
      constructor
      · intro h; linear_combination (-(2 : ℚ_[2])⁻¹) * h
      · rintro rfl; field_simp; ring

/-! ### § XV. A root takes two choices: an end, then a vertex -/

/-- `x` lies in the ball `v`. -/
def mem (x : ℚ_[2]) : BT → Prop :=
  Quotient.lift (fun p : ℤ × ℚ_[2] => N p.1 (x - p.2)) (fun p q h => by
    obtain ⟨h1, h2⟩ := h
    apply propext
    rw [← h1]
    constructor
    · intro hx; have := N_add hx h2; rwa [show x - p.2 + (p.2 - q.2) = x - q.2 by ring] at this
    · intro hx; have := N_sub hx h2; rwa [show x - q.2 - (p.2 - q.2) = x - p.2 by ring] at this)

/-- `Statement:` `mem x (ball k a) ↔ N k (x - a)`. -/
theorem mem_ball (x : ℚ_[2]) (k : ℤ) (a : ℚ_[2]) : mem x (ball k a) ↔ N k (x - a) := Iff.rfl

/-- `Statement:` `¬ N (k + 1) (2 ^ k)`. -/
theorem not_N_succ_two_pow (k : ℤ) : ¬ N (k + 1) ((2 : ℚ_[2]) ^ k) := by
  unfold N; rw [norm_two_zpow]
  rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega

/-- `Statement:` every vertex `v` has exactly one neighbour containing `v`.
    `Reading:` fixing the end at ∞ gives each vertex one parent and two children. -/
theorem parent_unique (v : BT) :
    ∃! w, BTgraph.Adj v w ∧ ∀ x, mem x v → mem x w := by
  obtain ⟨k, a, rfl⟩ := exists_ball v
  refine ⟨ball (k - 1) a, ⟨(adj_iff k a _).2 (Or.inl rfl), fun x hx => N_anti (by omega) hx⟩, ?_⟩
  rintro w ⟨hw, hc⟩
  rcases (adj_iff k a w).1 hw with rfl | rfl | rfl
  · rfl
  · exfalso
    have := hc (a + 2 ^ k) (by
      rw [mem_ball, add_sub_cancel_left]; unfold N; rw [norm_two_zpow])
    rw [mem_ball, add_sub_cancel_left] at this
    exact not_N_succ_two_pow k this
  · exfalso
    have := hc a (by rw [mem_ball, sub_self]; exact N_zero _)
    rw [mem_ball, show a - (a + 2 ^ k) = -(2 ^ k) by ring, N_neg] at this
    exact not_N_succ_two_pow k this

/-- the parent map `ball k a ↦ ball (k - 1) a`. -/
def parent : BT → BT :=
  Quotient.map (fun p : ℤ × ℚ_[2] => (p.1 - 1, p.2)) (fun p q h => ⟨by simp [h.1], N_mono (by
    simp only [sub_add_cancel]; exact h.2)⟩)

/-- `Statement:` `parent (ball k a) = ball (k - 1) a`. -/
theorem parent_ball (k : ℤ) (a : ℚ_[2]) : parent (ball k a) = ball (k - 1) a := rfl

/-- `Statement:` `affIso c b m hc (parent v) = parent (affIso c b m hc v)`. -/
theorem affIso_parent (c b : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) (v : BT) :
    affIso c b m hc (parent v) = parent (affIso c b m hc v) := by
  obtain ⟨k, a, rfl⟩ := exists_ball v
  change aff c b m hc (parent (ball k a)) = parent (aff c b m hc (ball k a))
  rw [parent_ball, aff_ball, aff_ball, parent_ball]; congr 1; ring

/-- `Statement:` `scale (parent v) = parent (scale v)` and `scale v ≠ v`.
    `Reading:` doubling keeps the end at ∞ and moves every vertex. -/
theorem scale_parent_moves (v : BT) : scale (parent v) = parent (scale v) ∧ scale v ≠ v :=
  ⟨affIso_parent 2 0 1 norm_two' v, scale_no_fixed v⟩

/-- `Statement:` `invIso (parent (ball 0 0)) ≠ parent (invIso (ball 0 0))`.
    `Reading:` inversion keeps the vertex `ℤ_[2]` and loses the end at ∞. -/
theorem invIso_breaks_parent : invIso (parent (ball 0 0)) ≠ parent (invIso (ball 0 0)) := by
  rw [parent_ball, invIso_fixes_root_moves_cut.1, parent_ball]
  rw [show (0 : ℤ) - 1 = -1 by norm_num, invIso_fixes_root_moves_cut.2.1]
  intro h; have := (ball_eq_iff.1 h).1; omega

/-! `Reading:` what is proved: degree 2 against 3 (`tree_root_nbrs_equiv` against
`neighborSet_equiv_option`), the stabiliser acting through six permutations against two
(`stabiliser_acts_fully` against `tree_root_nbr_involutive`), and that a root takes two choices,
an end (`parent_unique`, kept by `scale_parent_moves`, lost by `invIso_breaks_parent`) then a vertex
(`scale_moves_root`, `invIso_fixes_root_moves_cut`). Tim's unifying-thread claim in the
Engineer's Take is NOT measured here. -/

/-! ### § XVI. The axis between the ends 0 and ∞: distance, translation length, fixed vertices

Serre, *Trees*, I.6.4, Props 24–25, as cited by TauCeti 9f9b83d (not retrieved). TauCeti 9f9b83d, read
at source: `TauCeti.GTree.IsElliptic` (fixes a vertex), `IsHyperbolic` (fixes none) and `translationLength`
in `GTree/Basic.lean`, `axis` in `GTree/Axis.lean`; lattice classes in `BruhatTits/LatticeClass.lean`.
LeanPool 1e218c5 (Ludwig–Merten), read at source: `BruhatTits.BTtree`, `btgraph_regular`. Conder,
arXiv:1908.11114 (abstract read): an algorithm, by Ping Pong on the Bruhat–Tits tree of `SL₂` over a
non-archimedean local field, deciding whether two elements generate a discrete free group; translation-
length formulae only in its appendix with Paulin. Per-result prior art sits on each declaration. None is
a dependency. The coarse-graining `zoom n` (`ZeroParadox/Information/Dial.lean` § XIV) is not `aff`. -/

/-- `Statement:` `level (aff c b m hc v) = level v + m`. -/
theorem level_aff (c b : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) (v : BT) :
    level (aff c b m hc v) = level v + m := by
  obtain ⟨k, a, rfl⟩ := exists_ball v
  rw [aff_ball]; rfl

/-- `Statement:` for a walk `p` from `u` to `v`, `|level v - level u| ≤ p.length`. -/
theorem level_diff_le_length {u v : BT} (p : BTgraph.Walk u v) :
    |level v - level u| ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [Walk.length_cons]
    rcases adj_level h with h1 | h1 <;> push_cast <;>
      (rw [abs_le] at ih ⊢; constructor <;> omega)

/-- `Statement:` `|level v - level u| ≤ BTgraph.dist u v`. -/
theorem level_diff_le_dist (u v : BT) : |level v - level u| ≤ BTgraph.dist u v := by
  obtain ⟨p, hp⟩ := (bt_isTree.1.preconnected u v).exists_walk_length_eq_dist
  rw [← hp]; exact level_diff_le_length p

/-- the walk `ball n a`, `ball (n + 1) a`, …, `ball (n + k) a`. -/
def upWalk (n : ℤ) (a : ℚ_[2]) : (k : ℕ) → BTgraph.Walk (ball n a) (ball (n + k) a)
  | 0 => (Walk.nil).copy rfl (by simp)
  | k + 1 => ((upWalk n a k).concat (show BTgraph.Adj (ball (n + k) a) (ball (n + k + 1) a) from
      Or.inl ⟨rfl, by rw [sub_self]; exact N_zero _⟩)).copy rfl (by push_cast; ring_nf)

/-- `Statement:` `(upWalk n a k).length = k`. -/
theorem upWalk_length (n : ℤ) (a : ℚ_[2]) (k : ℕ) : (upWalk n a k).length = k := by
  induction k with
  | zero => simp [upWalk]
  | succ k ih => simp [upWalk, Walk.length_concat, ih]

/-- `Statement:` `BTgraph.dist (ball n a) (ball (n + m) a) = m.natAbs`.
    Prior art, lattice model (LeanPool 1e218c5, read at source): `BruhatTits.dist_twist₂`, the lattice
    distance from `b.toLattice` to `b.twist₂ hϖ n m` is `|n - m|`, with `BruhatTits.dist_BTgraph_eq_inv`,
    graph distance equals that lattice distance. -/
theorem dist_ball_ball (n : ℤ) (a : ℚ_[2]) (m : ℤ) :
    BTgraph.dist (ball n a) (ball (n + m) a) = m.natAbs := by
  apply le_antisymm
  · rcases Int.natAbs_eq m with hm | hm
    · have := dist_le (upWalk n a m.natAbs)
      rw [upWalk_length] at this
      rw [← hm] at this; exact this
    · have := dist_le (upWalk (n + m) a m.natAbs)
      rw [upWalk_length] at this
      have he : n + m + (m.natAbs : ℤ) = n := by omega
      rw [he, dist_comm] at this; exact this
  · have := level_diff_le_dist (ball n a) (ball (n + m) a)
    simp only [level_ball, add_sub_cancel_left] at this
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

/-- `Statement:` for `‖c‖ = 2 ^ (-m)`, `z ↦ c z` moves every vertex at least `m.natAbs`, and sends
    `ball n 0` to `ball (n + m) 0`, at distance exactly `m.natAbs`.
    Prior art: TauCeti 9f9b83d `TauCeti.GTree.translationLength_eq_natAbs_of_smul_eq_add`, an element
    translating a geodesic line by `t` has translation length `t.natAbs`. Theirs implies ours: on a
    TauCeti `GTree`, `dist_ball_ball` at `a = 0` and the shift clause here are its hypotheses; the ball
    tree is not built as one, so the proof is direct. Casselman (2019), p. 17, Cor 7.2: `diag(ϖ, 1)`
    translates `ν_m` to `ν_{m+1}`; LeanPool `BruhatTits.cartanDiag_smul_standard`, a diagonal matrix
    carries the standard lattice to its twist. -/
theorem aff_translation_length (c : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) :
    (∀ v, m.natAbs ≤ BTgraph.dist v (aff c 0 m hc v)) ∧
    (∀ n, aff c 0 m hc (ball n 0) = ball (n + m) 0 ∧
      BTgraph.dist (ball n 0) (aff c 0 m hc (ball n 0)) = m.natAbs) := by
  refine ⟨fun v => ?_, fun n => ?_⟩
  · have := level_diff_le_dist v (aff c 0 m hc v)
    rw [level_aff, add_sub_cancel_left, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  · have h : aff c 0 m hc (ball n 0) = ball (n + m) 0 := by rw [aff_ball]; simp
    exact ⟨h, by rw [h, dist_ball_ball]⟩

/-- `Statement:` for `‖c‖ = 2 ^ (-m)`, `z ↦ c z + b` fixes some vertex iff `m = 0`.
    `Reading:` CARRIER — at `c = 1` the translation `z ↦ z + b` fixes a vertex of the tree
    (`shift_fixes_axis_iff`), so it is elliptic there in TauCeti's sense, while on `OnePoint ℚ_[2]`
    for `b ≠ 0` it fixes `∞` only and is parabolic (`rShift_fixed_iff`, the `IsParabolic` `example`,
    `ZeroParadox/Valuation/RiemannSphere.lean` § XI).
    Prior art: TauCeti 9f9b83d `isHyperbolic_of_smul_eq_add` and `axis_eq_range_of_smul_eq_add`, for a
    nonzero shift `t` of a geodesic line: the element is hyperbolic and the line is its axis. -/
theorem aff_fixes_vertex_iff (c b : ℚ_[2]) (m : ℤ) (hc : ‖c‖ = (2 : ℝ) ^ (-m)) :
    (∃ v, aff c b m hc v = v) ↔ m = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    have := congrArg level hv; rw [level_aff] at this; omega
  · rintro rfl
    obtain ⟨k, hk⟩ := exists_N b
    exact ⟨ball k 0, by rw [aff_ball, ball_eq_iff]; exact ⟨by ring, by simpa using hk⟩⟩

/-- `Statement:` `z ↦ z + d` fixes `ball k 0` iff `‖d‖ ≤ 2 ^ (-k)`. The set form is
    `add_image_ballLine_iff` (`ZeroParadox/Valuation/BallLine.lean` § VI). "Axis" in the name is the
    line of balls about `0`, the axis of `z ↦ 2 z`, not the translation's own fixed set: that set
    also contains balls off this line (the `example` after the next). -/
theorem shift_fixes_axis_iff (d : ℚ_[2]) (k : ℤ) :
    aff 1 d 0 (by simp) (ball k 0) = ball k 0 ↔ ‖d‖ ≤ (2 : ℝ) ^ (-k) := by
  rw [aff_ball, ball_eq_iff]
  simp [N]

-- Statement: the same, as `d ∈ ballLine k`.
example (d : ℚ_[2]) (k : ℤ) :
    aff 1 d 0 (by simp) (ball k 0) = ball k 0 ↔ d ∈ ballLine k :=
  (shift_fixes_axis_iff d k).trans (N_iff_mem_ballLine k d)

-- Statement: `z ↦ z + 1` fixes `ball 0 (1/2)`, which is not `ball 0 0`.
example : aff 1 (1 : ℚ_[2]) 0 (by simp) (ball 0 (1/2)) = ball 0 (1/2) ∧
    ball 0 (1/2 : ℚ_[2]) ≠ ball 0 0 := by
  refine ⟨?_, ?_⟩
  · rw [aff_ball, ball_eq_iff]; simp [N]
  · have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by exact_mod_cast Padic.norm_p (p := 2)
    rw [Ne, ball_eq_iff]; simp [N, h2]

end

end ZeroParadox.BallTree

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.BallTree
#print axioms N
#print axioms norm_two
#print axioms norm_two_zpow
#print axioms N_zero
#print axioms N_neg
#print axioms N_add
#print axioms N_sub
#print axioms N_anti
#print axioms N_mono
#print axioms N_succ_of_lt
#print axioms N_mul
#print axioms exists_N
#print axioms N_split
#print axioms rel
#print axioms ballSetoid
#print axioms BT
#print axioms ball
#print axioms ball_eq_iff
#print axioms exists_ball
#print axioms level
#print axioms level_ball
#print axioms Ch
#print axioms ch_resp
#print axioms ch_congr
#print axioms adjRel
#print axioms BTgraph
#print axioms adj_ball
#print axioms adj_level
#print axioms adj_iff
#print axioms nbrs_distinct
#print axioms threeRegular
#print axioms lower_unique
#print axioms exists_max_level
#print axioms bt_acyclic
#print axioms reach_up
#print axioms reach_le
#print axioms bt_isTree
#print axioms val
#print axioms val_append
#print axioms val_lt
#print axioms val_inj
#print axioms N_nat_sub_iff
#print axioms eq_of_dvd
#print axioms phi
#print axioms phi_injective
#print axioms ch_phi_iff
#print axioms emb
#print axioms embedsInThreeRegularTree
#print axioms third_nbr_not_in_range
#print axioms affRep
#print axioms aff
#print axioms aff_ball
#print axioms aff_adj
#print axioms norm_inv_of
#print axioms ne_zero_of
#print axioms affIso
#print axioms norm_two'
#print axioms scale
#print axioms scale_ball
#print axioms scale_moves_root
#print axioms level_scale
#print axioms scale_no_fixed
#print axioms scale_axis
#print axioms scale_symm_root
#print axioms scale_phi
#print axioms norm_neg_one'
#print axioms comp
#print axioms comp_ball
#print axioms N_zero_one
#print axioms comp_fixes_root_swaps
#print axioms val_rev
#print axioms comp_phi
#print axioms N_iff_mem_ballLine
#print axioms two_mul_image_ballLine
#print axioms ZeroParadox.BallTree.hnorm
#print axioms ZeroParadox.BallTree.N_iff_val
#print axioms ZeroParadox.BallTree.ne_zero_of_not_N
#print axioms ZeroParadox.BallTree.val_eq_of_close
#print axioms ZeroParadox.BallTree.norm_inv_mul_inv
#print axioms ZeroParadox.BallTree.N_inv_sub
#print axioms ZeroParadox.BallTree.nb
#print axioms ZeroParadox.BallTree.nb_range
#print axioms ZeroParadox.BallTree.nb_injective
#print axioms ZeroParadox.BallTree.neighborSet_equiv_option
#print axioms ZeroParadox.BallTree.neighborSet_equiv_projLine
#print axioms ZeroParadox.BallTree.tree_root_nbrs_equiv
#print axioms ZeroParadox.BallTree.invRep
#print axioms ZeroParadox.BallTree.invRep_resp
#print axioms ZeroParadox.BallTree.invV
#print axioms ZeroParadox.BallTree.invV_ball_of_N
#print axioms ZeroParadox.BallTree.invV_ball_of_not
#print axioms ZeroParadox.BallTree.invV_invol
#print axioms ZeroParadox.BallTree.invV_adj_child
#print axioms ZeroParadox.BallTree.invV_adj
#print axioms ZeroParadox.BallTree.invIso
#print axioms ZeroParadox.BallTree.invIso_apply
#print axioms ZeroParadox.BallTree.invIso_involutive
#print axioms ZeroParadox.BallTree.invIso_fixes_root_moves_cut
#print axioms ZeroParadox.BallTree.Realizes
#print axioms ZeroParadox.BallTree.nb00
#print axioms ZeroParadox.BallTree.realizes_one
#print axioms ZeroParadox.BallTree.realizes_mul
#print axioms ZeroParadox.BallTree.realizes_inv
#print axioms ZeroParadox.BallTree.comp_nb00
#print axioms ZeroParadox.BallTree.realizes_swap01
#print axioms ZeroParadox.BallTree.realizes_swapN0
#print axioms ZeroParadox.BallTree.realizes_swapN1
#print axioms ZeroParadox.BallTree.stabiliser_acts_fully
#print axioms ZeroParadox.BallTree.cyc3
#print axioms ZeroParadox.BallTree.three_cycle_at_root
#print axioms ZeroParadox.BallTree.tree_root_nbr_involutive
#print axioms ZeroParadox.BallTree.tree_no_three_cycle
#print axioms ZeroParadox.BallTree.scale_half_root
#print axioms ZeroParadox.BallTree.scale_phi_cons
#print axioms ZeroParadox.BallTree.rScale_fixed_iff
#print axioms ZeroParadox.BallTree.comp_fixes_ray
#print axioms ZeroParadox.BallTree.comp_fixed_iff
#print axioms ZeroParadox.BallTree.neg_half_not_int
#print axioms ZeroParadox.BallTree.rFlip
#print axioms ZeroParadox.BallTree.rFlip_fixed_iff
#print axioms ZeroParadox.BallTree.mem
#print axioms ZeroParadox.BallTree.mem_ball
#print axioms ZeroParadox.BallTree.not_N_succ_two_pow
#print axioms ZeroParadox.BallTree.parent_unique
#print axioms ZeroParadox.BallTree.parent
#print axioms ZeroParadox.BallTree.parent_ball
#print axioms ZeroParadox.BallTree.affIso_parent
#print axioms ZeroParadox.BallTree.scale_parent_moves
#print axioms ZeroParadox.BallTree.invIso_breaks_parent
#print axioms ZeroParadox.BallTree.level_aff
#print axioms ZeroParadox.BallTree.level_diff_le_length
#print axioms ZeroParadox.BallTree.level_diff_le_dist
#print axioms ZeroParadox.BallTree.upWalk
#print axioms ZeroParadox.BallTree.upWalk_length
#print axioms ZeroParadox.BallTree.dist_ball_ball
#print axioms ZeroParadox.BallTree.aff_translation_length
#print axioms ZeroParadox.BallTree.aff_fixes_vertex_iff
#print axioms ZeroParadox.BallTree.shift_fixes_axis_iff
end PurityCheck
