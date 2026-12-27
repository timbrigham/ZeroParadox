import ZeroParadox.Order.Snap
import ZeroParadox.Computability.Kleene
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# ZP-I: Inside Zero

## Engineer's Take

Everything up to this point has been from the perspective of one bottom reaching
upward. The chain approaches zero by continuing forward and not by reversing,
because in the 2-adic metric climbing higher in the lattice is the same motion as
landing closer to zero.

This file took five rounds of review before I trusted it, and what those rounds
mostly did was take away things I thought the theorem used. Writing down what it
actually consumes is the useful part, so that is what the rest of this is.

Two hypotheses and one identity reach the norm bound. The chain has to climb
strictly at every index, which is IsStrictStateSequence. The 2-adic valuation has
to track that climb, which is IsDepthChain. I first thought the chain also had to
be nowhere zero, but it does not. Only its first term can be zero, and then its
norm is zero and the bound still holds. And the proof leans on the norm
and the valuation being inverse to each other, 2 to the minus v, which comes from
ZP-B's valuation construction. Remove any of them and it does not close.

Four other things were credited here and do no work. Having no top element only
says a next state exists, and the constant sequence in the naturals satisfies it
while never moving. No subtraction holds in the one point lattice, where there is
nowhere to go at all, so it is not what leaves the chain room. T3 is monotone and
not strict, so it permits standing still, and standing still breaks the bound at
the first step. Completeness of the 2-adics is never used, because we hand the
limit over as zero rather than going looking for one, and completeness is what the
other direction needs.

The way we settled each of those was to build the thing that should not exist and
watch it compile. A chain that satisfies every condition we cited and still fails
the conclusion is not an argument, it is a counterexample, and it ends the
discussion. That method found errors that four rounds of careful reading had walked
straight past, including two I introduced while fixing the round before.

IsDepthChain is the one I would point a reviewer at first. It is an interface
contract between two subsystems. The lattice says it moved, the 2-adics say their
valuation went up, and nothing derives that these are the same motion. We assert it.
Everything downstream inherits that assertion, and section Ib says so.

At the far end the same discipline applies. Convergence to zero is proved. That
anything filling the bottom role in a lattice is that lattice's bottom is proved, as
an implication. Reading the 2-adic limit as the thing filling that role is a
commitment, and the two do not live in the same type, so the condition is not even
statable of the limit. Read that way, the arc is returning to the bottom, via a
different route, and in the one realization we can compute, it returns to the same
zero.

On the Classical.choice in the convergence proof, do not re-derive it here and do
not read a commitment into it. The framing is settled elsewhere and this file should
point rather than restate. AxiomProfile.lean is the home: the core is choice-free and
T-SNAP depends on no axioms at all, while choice appears in the realization layers,
mostly inherited from Mathlib. There is also a standing conjecture that the choice is
forced by the metric collapse rather than imposed by the library, and its two halves
are in different states. The snap half is resolved and incidental. The metric half has
a choice-free syntactic surrogate in SyntacticCollapse.lean, which is evidence and not
proof, because the bridge from the syntactic side to the 2-adic statement is not
verified. That file also already records what I went and measured again for myself,
which is that the choice arrives through Mathlib's instance packaging and can sit in a
single tactic call. Read it before repeating the experiment.

I defer to my AI assistant on how the internals are put together.

---

`Reading:` once a join on Q₂ is chosen, the role half is a theorem (`t_iz_limit_is_new_null`); the corpus calls
that reading a choice of join, and the successor reading (C-DA2) is retired (`CLAIMS.md`).

T-IZ proves convergence to 0 in Q₂; reading it as an occupant of the ⊥ role takes a choice of join
(which point fills the role depends on the join chosen), and reading that occupant as a successor
null (C-DA2) is retired. Overview and fences: `SemilatticeInstance.md`.

Key results: t_iz_cauchy (topological core; inherits Classical.choice from Mathlib analysis), t_iz_complete (all steps formal).
-/
-- The syntactic-depth → 2-adic-valuation bridge is proved on the tower only (`synVal_tower_eq_valuation`, `ZeroParadox/Ordinal/CnfBridge.lean`), not on general notations (fails at ω+1).

namespace ZeroParadox

open ZeroParadox ZPSemilattice
open ZeroParadox ZeroParadox

/-! ## I. Cauchy Convergence — Topological Core of T-IZ

The 2-adic norm satisfies ‖x‖₂ = 2^{-v₂(x)} for x ≠ 0. An ascending chain with v₂(Sₙ) → ∞
therefore has ‖Sₙ‖₂ → 0, and in a normed group norm → 0 gives convergence to 0.
⚠ COMPLETENESS IS NOT CONSUMED: the limit is exhibited as 0, never obtained from a
Cauchy criterion. Completeness is what the CONVERSE needs (Cauchy ⇒ a limit exists),
and T-IZ never takes that direction.

These three theorems are the entire topological content of T-IZ. -/

/-- Norms bounded by the geometric sequence (2⁻¹)ⁿ tend to 0.
    Formal content of "v₂(Sₙ) ≥ n": the 2-adic norm ‖Sₙ‖₂ = 2^{-v₂(Sₙ)} ≤ 2^{-n} → 0.
    Proof: squeeze between 0 and the geometric bound, both of which tend to 0. -/
theorem t_iz_norm_tendsto_zero
    (S : ℕ → Q₂)
    (h_bound : ∀ n : ℕ, ‖S n‖ ≤ (2⁻¹ : ℝ) ^ n) :
    Filter.Tendsto (fun n => ‖S n‖) Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun n => norm_nonneg _) h_bound
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- A sequence in Q₂ whose norms tend to 0 converges to 0.
    Follows from: in a normed group, ‖f n‖ → 0 iff f n → 0. -/
theorem t_iz_conv_zero
    (S : ℕ → Q₂)
    (h : Filter.Tendsto (fun n => ‖S n‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto S Filter.atTop (nhds 0) := by
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h

/-- T-IZ (Cauchy core): a sequence with ‖Sₙ‖ ≤ (2⁻¹)ⁿ for every n converges to 0 in Q₂. No ascent is
    assumed, and terms may be 0.
    Not axiom-free: the proof inherits Classical.choice from Mathlib analysis (squeeze_zero,
    tendsto_zero_iff_norm_tendsto_zero). This is the topological
    half of T-IZ — the half that lives in pure analysis without AIT or ZF+AFA. -/
theorem t_iz_cauchy
    (S : ℕ → Q₂)
    (h_bound : ∀ n : ℕ, ‖S n‖ ≤ (2⁻¹ : ℝ) ^ n) :
    Filter.Tendsto S Filter.atTop (nhds 0) :=
  t_iz_conv_zero S (t_iz_norm_tendsto_zero S h_bound)

/-! ## Ia. Strict Ascent → Geometric Bound — Deriving h_bound from ZP-A Conditions

h_bound (∀ n, ‖Sₙ‖ ≤ (2⁻¹)ⁿ), a hypothesis of `t_iz_cauchy`, is proved in this file from:
  IsStrictStateSequence → a PROPER step at every index (T3 rides inside it)
  IsDepthChain          → the 2-adic valuation tracks the ℕ depth index
  Together → v₂(Sₙ) ≥ v₂(S₀) + n and v₂(S₀) ≥ 0  →  ‖Sₙ‖₂ ≤ (2⁻¹)ⁿ  (`t_iz_h_bound_of_depthChain`, § III-C)
This section: a climbing valuation alone gives convergence to 0 of Q₂, and with S₀ ≠ 0 it gives ‖Sₙ‖₂ ≤ ‖S₀‖₂ · (2⁻¹)ⁿ.

⚠ `HasNoTop` is NOT among these and appears in NO binder of this file: it is the order condition
making ascent available, never a premise here. Nor is it ZP-A's R1 (no-subtraction). Gauge: § Ib. -/

/-- Integer arithmetic: a strictly increasing ℤ-valued sequence satisfies v 0 + n ≤ v n.
    Proved by induction. Its measured footprint is in the purity block below; no purity claim is made here. -/
private lemma int_strict_mono_ge (v : ℕ → ℤ)
    (h : ∀ n, v n < v (n + 1)) : ∀ n : ℕ, v 0 + (n : ℤ) ≤ v n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      push_cast
      linarith [h n]

/-- `Statement:` for any prime p, if the valuation climbs at every step then
    ‖Sₙ‖ ≤ p ^ (-v(S₀)) · (p⁻¹)ⁿ. Mathlib gives 0 of `ℚ_[p]` the valuation 0, so a term may be 0; at
    `S 0 = 0` the constant is 1, not `‖S 0‖`. -/
theorem padic_norm_le_of_valuation_strict {p : ℕ} [Fact p.Prime] (S : ℕ → ℚ_[p])
    (h_strict : ∀ n, (S n).valuation < (S (n + 1)).valuation) (n : ℕ) :
    ‖S n‖ ≤ (p : ℝ) ^ (-(S 0).valuation) * ((p : ℝ)⁻¹) ^ n := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hv := int_strict_mono_ge (fun k => (S k).valuation) h_strict n
  by_cases hn : S n = 0
  · rw [hn, norm_zero]; positivity
  · rw [Padic.norm_eq_zpow_neg_valuation hn, inv_pow, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ (by positivity)]
    exact zpow_le_zpow_right₀ hp.le (by omega)

/-- `Statement:` for any prime p, a sequence in `ℚ_[p]` whose valuation climbs at every step tends to
    0 of `ℚ_[p]`. No other hypothesis. -/
theorem padic_tendsto_zero_of_valuation_strict {p : ℕ} [Fact p.Prime] (S : ℕ → ℚ_[p])
    (h_strict : ∀ n, (S n).valuation < (S (n + 1)).valuation) :
    Filter.Tendsto S Filter.atTop (nhds 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine squeeze_zero_norm (padic_norm_le_of_valuation_strict S h_strict) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hp)).const_mul ((p : ℝ) ^ (-(S 0).valuation))

/-- `Statement:` for any prime p, with `S 0 ≠ 0` and h_strict: ‖Sₙ‖ ≤ ‖S₀‖ · (p⁻¹)ⁿ. -/
theorem t_iz_geometric_bound_of_ne_zero {p : ℕ} [Fact p.Prime] (S : ℕ → ℚ_[p]) (h0 : S 0 ≠ 0)
    (h_strict : ∀ n, (S n).valuation < (S (n + 1)).valuation) :
    ∀ n : ℕ, ‖S n‖ ≤ ‖S 0‖ * ((p : ℝ)⁻¹) ^ n := fun n => by
  rw [Padic.norm_eq_zpow_neg_valuation h0]
  exact padic_norm_le_of_valuation_strict S h_strict n

/-- `Statement:` strict valuation growth → geometric norm bound in Q₂, for S nowhere zero; of hS only
    `S 0 ≠ 0` is used (`t_iz_geometric_bound_of_ne_zero`).
    h_strict follows from IsDepthChain and IsStrictStateSequence (`h_strict_from_r1_t3`, § Ib). This is
    not yet the h_bound of t_iz_cauchy: the factor ‖S₀‖₂ is absorbed in § III-C. -/
theorem t_iz_r1_t3_geometric_bound
    (S : ℕ → Q₂)
    (hS : ∀ n, S n ≠ 0)
    (h_strict : ∀ n, (S n).valuation < (S (n + 1)).valuation) :
    ∀ n : ℕ, ‖S n‖ ≤ ‖S 0‖ * (2⁻¹ : ℝ) ^ n :=
  mod_cast t_iz_geometric_bound_of_ne_zero S (hS 0) h_strict

-- Statement: CONTROL, `h_strict` alone does not give that bound: S 0 = 0 of `ℚ_[2]` and S n = 2 ^ n after it.
example : ¬ ∀ S : ℕ → Q₂, (∀ n, (S n).valuation < (S (n + 1)).valuation) →
    ∀ n : ℕ, ‖S n‖ ≤ ‖S 0‖ * (2⁻¹ : ℝ) ^ n := fun h => by
  have hv : ∀ k : ℕ, ((2 : Q₂) ^ k).valuation = (k : ℤ) := fun k => by
    rw [Padic.valuation_pow, show (2 : Q₂).valuation = 1 by simp]; ring
  have h1 := h (fun n => if n = 0 then 0 else 2 ^ n) (fun n => by
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_ne_zero, ite_false, hv]; push_cast; omega) 1
  simp at h1

/-- "sup v(Sₙ) = ∞", for any prime p: a strictly increasing ℤ-sequence is unbounded above.

    Given h_strict (at p = 2, the Q₂ expression of a chain that actually ascends — `IsStrictStateSequence`
    and `IsDepthChain` together supply it, `h_strict_from_r1_t3`),
    the p-adic valuation has no ceiling. For any target K, some term Sₙ satisfies
    v(Sₙ) ≥ K.

    This is the formal content of proof obligation table row 3 ("sup v₂(S(n)) = ∞"), at p = 2.
    Proof: int_strict_mono_ge gives (S 0).valuation + n ≤ (S n).valuation; take
    N = (K − v₀).toNat; then (S N).valuation ≥ v₀ + N ≥ K by integer arithmetic. -/
theorem t_iz_valuation_unbounded {p : ℕ} [Fact p.Prime]
    (S : ℕ → ℚ_[p])
    (h_strict : ∀ n, (S n).valuation < (S (n + 1)).valuation) :
    ∀ K : ℤ, ∃ N : ℕ, K ≤ (S N).valuation := by
  intro K
  have hge : ∀ n : ℕ, (S 0).valuation + (n : ℤ) ≤ (S n).valuation :=
    int_strict_mono_ge (fun k => (S k).valuation) h_strict
  exact ⟨(K - (S 0).valuation).toNat, by have := hge (K - (S 0).valuation).toNat; omega⟩

/-! ## Ib. Formal Closure of R-IZ-A: h_strict from IsDepthChain + IsStrictStateSequence

Previously `h_strict` was a parameter in `t_iz_r1_t3_geometric_bound` (R-IZ-A gap):
the formal connection between ZP-A lattice axioms and strict valuation growth was absent.

Strategy: (ℕ, max, 0) is a ZPSemilattice (T3: max is monotone; `HasNoTop`: ℕ has no top).
A strict state sequence on ℕ yields strictly increasing depth indices.
A Q₂ chain whose valuations track those depths inherits `h_strict` from the abstract
lattice theorem — deriving it rather than assuming it. -/

/-- (ℕ, max, 0) is a ZPSemilattice. The induced partial order is the natural ≤ on ℕ.
    `HasNoTop`: ℕ has no top element (∀ n, n + 1 > n).
    T3: max(S n, α n) ≥ S n always, so state sequences are monotone. -/
instance natZPSemilattice_zpi : ZPSemilattice ℕ where
  join       := max
  bot        := 0
  join_assoc := fun x y z => by omega
  join_comm  := fun x y   => by omega
  join_idem  := fun x     => by omega
  bot_join   := fun x     => by omega

/-- `HasNoTop` holds for ℕ: every natural number has a strictly greater successor. -/
theorem nat_has_no_top : HasNoTop ℕ :=
  fun x => ⟨x + 1, by change max x (x + 1) = x + 1; omega, by omega⟩

/-- A strict state sequence on ℕ has strictly increasing values.
    Proof: T3 gives depths n ≤ depths (n+1); the strict condition gives ≠; hence <. -/
theorem nat_strict_of_strict_state_seq
    (depths : ℕ → ℕ) (h : IsStrictStateSequence depths) :
    ∀ n, depths n < depths (n + 1) := by
  intro n
  have hmono : le (depths n) (depths (n + 1)) :=
    state_sequence_monotone depths h.1 n
  have hle : depths n ≤ depths (n + 1) := by
    change max (depths n) (depths (n + 1)) = depths (n + 1) at hmono
    omega
  exact Nat.lt_of_le_of_ne hle (h.2 n)

/-- Depth chain: a Q₂ sequence whose 2-adic valuations track a ℕ depth index. -/
def IsDepthChain (S : ℕ → Q₂) (depths : ℕ → ℕ) : Prop :=
  ∀ n, (S n).valuation = (depths n : ℤ)

/-- h_strict from IsDepthChain + IsStrictStateSequence — formal closure of R-IZ-A.
    Given a Q₂ chain tracking a strict ℕ state sequence via depth valuations,
    strict valuation growth follows from ZP-A lattice axioms rather than being assumed.
    This is the theorem the outside observer identified as missing. -/
theorem h_strict_from_r1_t3
    (S : ℕ → Q₂) (depths : ℕ → ℕ)
    (h_depth : IsDepthChain S depths)
    (h_seq : IsStrictStateSequence depths) :
    ∀ n, (S n).valuation < (S (n + 1)).valuation := by
  intro n
  rw [h_depth n, h_depth (n + 1)]
  exact_mod_cast nat_strict_of_strict_state_seq depths h_seq n

/-! ### The two loads `IsDepthChain` actually carries, separated

`h_strict_from_r1_t3` uses the equality to transport STRICTNESS (a difference), and
`t_iz_h_bound_from_depth_chain` uses `h_depth 0` for NON-NEGATIVITY at the base (an inequality).
Neither needs the equality.
`TracksDepth` asks for those two directly. It is strictly weaker — `tracksDepth_not_isDepthChain`
exhibits the gap — and both conclusions follow from it: `h_strict_of_tracksDepth`, `t_iz_h_bound_of_tracksDepth`.
⚠ It does NOT fix self-supply: a strictly ascending chain with 0 ≤ v₂(S₀) tracks the position `n`
(`tracksDepth_is_self_supplied`). -/

/-- What the depth chain is USED for: strictness transports, and the base valuation is non-negative.
    Neither conjunct pins an absolute valuation to an index. -/
def TracksDepth (S : ℕ → Q₂) (depths : ℕ → ℕ) : Prop :=
  (∀ m n, depths m < depths n → (S m).valuation < (S n).valuation) ∧ 0 ≤ (S 0).valuation

/-- The equality form implies the weaker one, so nothing citing `IsDepthChain` loses anything. -/
theorem isDepthChain_tracksDepth (S : ℕ → Q₂) (depths : ℕ → ℕ) (h : IsDepthChain S depths) :
    TracksDepth S depths :=
  ⟨fun m n hmn => by rw [h m, h n]; exact_mod_cast hmn, by rw [h 0]; exact Int.natCast_nonneg _⟩

/-- `h_strict` from the weaker hypothesis — the same conclusion as `h_strict_from_r1_t3`. -/
theorem h_strict_of_tracksDepth (S : ℕ → Q₂) (depths : ℕ → ℕ)
    (h_track : TracksDepth S depths) (h_seq : IsStrictStateSequence depths) :
    ∀ n, (S n).valuation < (S (n + 1)).valuation :=
  fun n => h_track.1 n (n + 1) (nat_strict_of_strict_state_seq depths h_seq n)

/-- `Statement:` the absolute bound, the `h_bound` of `t_iz_cauchy`, from the weaker hypothesis, with no
    condition that S is nowhere zero. -/
theorem t_iz_h_bound_of_tracksDepth (S : ℕ → Q₂) (depths : ℕ → ℕ)
    (h_track : TracksDepth S depths) (h_seq : IsStrictStateSequence depths) :
    ∀ n : ℕ, ‖S n‖ ≤ (2⁻¹ : ℝ) ^ n := by
  intro n
  have hv := int_strict_mono_ge (fun k => (S k).valuation) (h_strict_of_tracksDepth S depths h_track h_seq) n
  have h0 := h_track.2
  by_cases hn : S n = 0
  · rw [hn, norm_zero]; positivity
  · rw [Padic.norm_eq_zpow_neg_valuation hn, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `Statement:` a chain whose valuations climb by TWO while the index climbs by one satisfies
    `TracksDepth` and refutes `IsDepthChain`.
    `Reading:` **INVARIANT** — the weakening is real, not a rename. Any rate of ascent is admitted;
    the ORDER has to correspond, and the first valuation has to be non-negative. -/
theorem tracksDepth_not_isDepthChain :
    TracksDepth (fun n => (2 : Q₂) ^ (2 * n)) (fun n => n) ∧
    ¬ IsDepthChain (fun n => (2 : Q₂) ^ (2 * n)) (fun n => n) := by
  have hv2 : (2 : Q₂).valuation = 1 := by simp
  have hpow : ∀ k : ℕ, ((2 : Q₂) ^ k).valuation = (k : ℤ) := by
    intro k; rw [Padic.valuation_pow, hv2]; ring
  refine ⟨⟨fun m n hmn => ?_, ?_⟩, ?_⟩
  · have hmn' : m < n := hmn
    show ((2 : Q₂) ^ (2 * m)).valuation < ((2 : Q₂) ^ (2 * n)).valuation
    rw [hpow, hpow]
    omega
  · show (0 : ℤ) ≤ ((2 : Q₂) ^ (2 * 0)).valuation
    rw [hpow]; norm_num
  · intro h
    have h1 : ((2 : Q₂) ^ (2 * 1)).valuation = ((1 : ℕ) : ℤ) := h 1
    rw [hpow] at h1
    norm_num at h1

/-- `Statement:` a chain with strictly ascending valuations, non-negative at the first term, satisfies `TracksDepth` for
    the index `fun n => n`, the position, the same for every chain.
    `Reading:` **INVARIANT** — the fence: this weakening fixes RIGIDITY, never INDEPENDENCE. The index
    is still a free parameter, so it is still manufacturable. See `ScaleRealization.md`. -/
theorem tracksDepth_is_self_supplied (S : ℕ → Q₂)
    (hmono : ∀ m n, m < n → (S m).valuation < (S n).valuation) (h0 : 0 ≤ (S 0).valuation) :
    TracksDepth S (fun n => n) :=
  ⟨fun m n hmn => hmono m n (by exact_mod_cast hmn), h0⟩

/-! ### NO-GO gauge — no-top buys the POSSIBILITY of ascent, never its OCCURRENCE

`ℕ` has no top (`nat_has_no_top`), and the constant chain is a state sequence *in that same
lattice* which never moves. `HasNoTop` appears nowhere in the binders of `h_strict_from_r1_t3`
above; what that theorem consumes is `IsStrictStateSequence`. So no-top cannot be what drives
the valuation — it makes the next step AVAILABLE, and something else has to take it.
Only `nat_has_no_top` is carrier-specific — the stalling half is generic, and the SECOND example
below proves that rather than asserting it. Both anonymous, so neither owes a purity entry (DC-32). -/

example :
    HasNoTop ℕ ∧
    IsStateSequence (fun _ : ℕ => (0 : ℕ)) ∧
    ¬ IsStrictStateSequence (fun _ : ℕ => (0 : ℕ)) :=
  ⟨nat_has_no_top,
   ⟨fun _ => 0, fun _ => (join_idem 0).symm⟩,
   fun h => h.2 0 rfl⟩

example {L : Type*} [ZPSemilattice L] (x : L) :
    IsStateSequence (fun _ : ℕ => x) ∧ ¬ IsStrictStateSequence (fun _ : ℕ => x) :=
  ⟨⟨fun _ => x, fun _ => (join_idem x).symm⟩, fun h => h.2 0 rfl⟩

/-! ## II. Valuation-Complexity Bridge — REFUTED

The informal route v₂(Sₙ) → ∞ ⟹ K(Sₙ|n)/|Sₙ| → 1 is refuted by a counterexample (Sₙ = 2ⁿ); its status,
the counterexample and its Lean valuation half are recorded in the R-BRIDGE row of `CLAIMS.md`. T-IZ
never depended on it (it goes through `t_iz_cauchy`).
Why `t_iz_complete` computes no K either, and the `da1_paths_unified` fence: `SemilatticeInstance.md`. -/

/-! ## III. T-IZ — Inside Zero Theorem -/

/-- T-IZ (convergence): this IS `t_iz_cauchy`, with an unused start guard. Six-step outline:
    ZP-I § III. Step 2, the valuation-complexity bridge, is refuted (status: `CLAIMS.md`);
    T-IZ never depended on it. Step 6 cites `da2_bottom_characterization` for the
    role half only: what plays the ⊥ role of a `ZPSemilattice` is that ⊥. That the return is to a
    NEW bottom (C-DA2) is retired (`CLAIMS.md`) and was never a theorem; in ℤ_[2] the arc tends back to the same 0
    (`snap_arc_z2_loop`). Conjunction form: `t_iz_complete`. -/
theorem t_inside_zero
    (S : ℕ → Q₂)
    (_h_start : S 0 ≠ 0)
    (h_bound : ∀ n : ℕ, ‖S n‖ ≤ (2⁻¹ : ℝ) ^ n) :
    Filter.Tendsto S Filter.atTop (nhds 0) :=
  -- _h_start: semantic guard — chain begins away from 0 (unused in convergence proof)
  -- h_bound: ‖Sₙ‖ ≤ 2⁻ⁿ, i.e. v₂(Sₙ) ≥ n — along the ℚ₂ sequence S the valuation climbs while the
  -- norm falls; S is linked to a chain's depths only by IsDepthChain / TracksDepth
  -- Conjunction form: t_iz_complete (§ III-B); it does not link the limit to the ⊥ role.
  t_iz_cauchy S h_bound

/-! ## IV. The ⊥ Role Within One Semilattice -/

/-- DA-2's role half: any state satisfying the join-identity condition
    is the bottom element of its semilattice — the structural role of ⊥.
    ⚠ The role property is the HYPOTHESIS, never the conclusion, and this says nothing
    about Q₂: `ZPSemilattice ℚ_[2]` does not synthesize, so the join-identity is not
    statable of `0 : ℚ₂` until a join is chosen (the `example`s after `c_t_iz_null_balance`).
    Nor is novelty (this theorem's gloss in SnapCannotBe.lean). See CLAIMS.md's T-IZ row. -/
theorem t_iz_limit_is_new_null
    {L : Type*} [ZPSemilattice L]
    (terminal : L)
    (h_role : ∀ x : L, join terminal x = x) :
    terminal = bot :=
  (da2_bottom_characterization terminal).mp h_role

/-- C-T-IZ (Null Balance). `Statement:` a non-bottom state cannot satisfy the join-identity
    role — the role is EXCLUSIVE to ⊥, one direction, inside one semilattice.
    `Statement:` the `example`s below state: some chosen join makes any point its ⊥; under doubling
    only 0 occupies `Motion.SelfOnlyAt`; under squaring 1 does too.
    `Reading:` that the 2-adic limit occupies THIS role takes a choice of join on ℚ₂, and which point
    fills it depends on the join chosen (the CONTROL below);
    in a fixed semilattice the occupant is its ⊥ by theorem (above); an identity with ⊥ of another
    semilattice is ill-typed (MC-1). Reading the occupant as a NEW ⊥ (C-DA2) is retired.
    No additive balance here (no inverse in a `ZPSemilattice`). See `SemilatticeInstance.md`. -/
theorem c_t_iz_null_balance
    {L : Type*} [ZPSemilattice L]
    (S : L)
    (h_not_bot : S ≠ bot) :
    ¬(∀ x : L, join S x = x) :=
  c_da2_novelty S h_not_bot

-- Statement: CONTROL: every point `p` of ℚ₂ is ⊥ of some `ZPSemilattice ℚ_[2]` (`max` in an order
-- with `p` least, built through a well-ordering), so the join-identity role holds of any point under
-- some chosen join.
example (p : Q₂) : ∃ h : ZPSemilattice Q₂, ∀ x, @ZPSemilattice.join _ h p x = x := by
  classical
  letI : LinearOrder Q₂ := IsWellOrder.linearOrder (WellOrderingRel (α := Q₂))
  let f : Q₂ → Lex (Bool × Q₂) := fun x => toLex (decide (x ≠ p), x)
  have hinj : Function.Injective f := fun x y h => by
    simpa [f] using congrArg (fun q => (ofLex q).2) h
  obtain ⟨R, hR⟩ : ∃ R : Q₂ → Q₂ → Prop, ∀ x y, R x y ↔ f x ≤ f y := ⟨_, fun _ _ => Iff.rfl⟩
  have hf : ∀ x, f p ≤ f x := fun x => by
    by_cases hx : x = p
    · rw [hx]
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by simp [hx]))
  obtain ⟨LO, hLO⟩ : ∃ LO : LinearOrder Q₂, ∀ x y, LO.le x y ↔ R x y :=
    ⟨LinearOrder.lift' f hinj, fun x y => (hR x y).symm⟩
  have hbot : ∀ x, @LE.le Q₂ LO.toLE p x := fun x => (hLO p x).2 ((hR p x).2 (hf x))
  let SL : ZPSemilattice Q₂ :=
    { join := @max Q₂ LO.toMax, bot := p, join_assoc := @max_assoc Q₂ LO
      join_comm := @max_comm Q₂ LO, join_idem := @max_self Q₂ LO
      bot_join := fun x => @max_eq_right Q₂ LO _ _ (hbot x) }
  exact ⟨SL, fun x => @max_eq_right Q₂ LO _ _ (hbot x)⟩
-- Statement: doubling on ℚ₂: a point steps to itself and to nothing else iff it is 0; both directions
-- (`Motion.SelfOnlyAt`; the ℤ_[2] form is `z2_double_selfOnlyAt_iff`).
example (y : Q₂) : (Motion.ofFun (fun x : Q₂ => 2 * x)).SelfOnlyAt y ↔ y = 0 :=
  (Motion.selfOnlyAt_ofFun_iff _ y).trans
    ⟨fun h => by linear_combination h, fun h => by rw [h, mul_zero]⟩

-- Statement: CONTROL: under squaring on ℚ₂, also ring structure, a point steps to itself only iff it
-- is 0 or 1, so which point occupies `Motion.SelfOnlyAt` depends on the chosen step.
example (y : Q₂) : (Motion.ofFun (fun x : Q₂ => x * x)).SelfOnlyAt y ↔ y = 0 ∨ y = 1 :=
  (Motion.selfOnlyAt_ofFun_iff _ y).trans IsIdempotentElem.iff_eq_zero_or_one

/-- T-IZ (C3 compatible): Cauchy sequence convergence and continuous-path irreversibility
    are distinct structures. C3 (ZP-B) closes every continuous path from x ≠ 0 to 0.
    T-IZ uses Cauchy sequence convergence — a sequence (Sₙ)_{n∈ℕ} tending to 0,
    not a continuous function [0,1] → Q₂. The two results do not conflict.
    Formal: c3_irreversible is literally applied here to show C3 holds without change. -/
theorem t_iz_c3_compatible :
    ∀ (x : Q₂), x ≠ 0 →
    ¬∃ γ : C(Set.Icc (0 : ℝ) 1, Q₂),
      γ ⟨0, by norm_num⟩ = x ∧ γ ⟨1, by norm_num⟩ = 0 :=
  ZeroParadox.c3_irreversible

/-! ## III-B. T-IZ (Formally Complete) — AFA/Kleene Path

The § II Kolmogorov bridge is not needed here: this route discharges step 4 from
`AFAStructure` fields and never computes K. That is a fact about this proof, not evidence
the AFA and K/AIT paths are one property — ZP-K's `da1_paths_unified` is a conjunction of
witnesses, and reading the two paths as one fact is the framework's reading, not proved by it.

`t_iz_complete` carries the four steps as a CONJUNCTION, not a chain; its type is the step
list. `ZPSemilattice ℚ_[2]` does not synthesize, so the role condition is not statable of the
2-adic limit until a join is chosen (§ IV); the limit and `terminal` are members of the bottom
family, and an identity between them is ill-typed (MC-1). -/

/-- T-IZ: all four formal steps in one theorem — a CONJUNCTION, not a chain.
    L' carries a KleeneStructure; the terminal element's join-identity is a HYPOTHESIS
    (h_role), and NOTHING here relates that terminal to the Q₂ limit. Discharging it at an
    unrelated L' elaborates, which is what "not a chain" means. No K on this route. -/
theorem t_iz_complete
    (S : ℕ → Q₂)
    (h_bound : ∀ n : ℕ, ‖S n‖ ≤ (2⁻¹ : ℝ) ^ n)
    {L' : Type*} [ZPSemilattice L'] [ZeroParadox.KleeneStructure L']
    (terminal : L') (ε₀' : L')
    (h_role : ∀ x : L', join terminal x = x) :
    -- Step 1: chain converges to 0 in Q₂
    Filter.Tendsto S Filter.atTop (nhds 0) ∧
    -- Step 6: terminal plays the ⊥ role, hence IS bot (role half only); "successor" (C-DA2) is retired
    terminal = bot ∧
    -- Step 4: the Lean counterpart of DA-1's Path 1 in a KleeneStructure (da1_computational) — no K required
    ZeroParadox.IsQuineAtom (bot : L') ∧
    -- Step 5: T-SNAP's shape at L''s bot (A4 = bot_join, definitional); shape, not occurrence
    join (bot : L') ε₀' = ε₀' :=
  ⟨t_iz_cauchy S h_bound,
   t_iz_limit_is_new_null terminal h_role,
   ZeroParadox.da1_computational,
   bot_join ε₀'⟩

/-- NO-GO gauge for `t_iz_complete`: it is a CONJUNCTION, not a chain.
    `terminal` is discharged at `MachinePhase` — ZP-C's TWO-ELEMENT type, with no
    relation whatever to the 2-adic sequence — while `S` is the constant `0` in `Q₂`.
    Both halves elaborate side by side, so the theorem carries NO link between the
    Cauchy limit and the ⊥ role. That link is a commitment, not a consequence. -/
example :
    Filter.Tendsto (fun _ : ℕ => (0 : Q₂)) Filter.atTop (nhds 0) ∧
    (bot : MachinePhase) = bot ∧
    ZeroParadox.IsQuineAtom (bot : MachinePhase) ∧
    join (bot : MachinePhase) bot = bot :=
  t_iz_complete (fun _ => (0 : Q₂))
    (fun n => by simp)
    bot bot bot_join

/-! ## III-C. Depth-Chain Bridge — Closing the strict-ascent → t_iz_complete Chain

An *optional transparency layer*: `t_iz_complete` (§ III-B) is formally complete without it.
It closes the one-factor gap between §Ib and `t_iz_complete`'s `h_bound` hypothesis —
`t_iz_r1_t3_geometric_bound` yields `‖Sₙ‖ ≤ ‖S₀‖ · (2⁻¹)ⁿ`, and `IsDepthChain` forces
`‖S₀‖₂ ≤ 1`, which absorbs the factor. Worked through in `SemilatticeInstance.md`. -/

/-- `Statement:` the bound `h_bound` of `t_iz_complete`, from three hypotheses: `hS` (the chain is
    nowhere zero) and `IsDepthChain` live in ℚ_[2] and no ZP-A condition discharges them;
    only `IsStrictStateSequence` is a ZP-A lattice condition. Optional transparency lemma — t_iz_complete functions without it.
    `IsDepthChain` ties v₂(Sₙ) to a ℕ depth index; `IsStrictStateSequence` (the occurrence)
    gives strict growth; `depths 0 : ℕ` forces ‖S 0‖₂ ≤ 1, absorbing the S₀ factor. -/
theorem t_iz_h_bound_from_depth_chain
    (S : ℕ → Q₂) (depths : ℕ → ℕ)
    (hS : ∀ n, S n ≠ 0)
    (h_depth : IsDepthChain S depths)
    (h_seq : IsStrictStateSequence depths) :
    ∀ n : ℕ, ‖S n‖ ≤ (2⁻¹ : ℝ) ^ n := by
  have h_strict := h_strict_from_r1_t3 S depths h_depth h_seq
  have h_geom   := t_iz_r1_t3_geometric_bound S hS h_strict
  have h0_le_one : ‖S 0‖ ≤ 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (hS 0), h_depth 0]
    calc (2 : ℝ) ^ (-(depths 0 : ℤ))
        ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1                  := zpow_zero _
  intro n
  calc ‖S n‖ ≤ ‖S 0‖ * (2⁻¹ : ℝ) ^ n := h_geom n
    _ ≤ 1    * (2⁻¹ : ℝ) ^ n          := mul_le_mul_of_nonneg_right h0_le_one (by positivity)
    _ = (2⁻¹ : ℝ) ^ n                 := one_mul _

/-- `Statement:` the same bound without `hS`: a term equal to 0 of `ℚ_[2]`, which can only be `S 0` (the `example`
    below), has norm 0, so `IsDepthChain` and `IsStrictStateSequence` suffice. -/
theorem t_iz_h_bound_of_depthChain (S : ℕ → Q₂) (depths : ℕ → ℕ) (h_depth : IsDepthChain S depths)
    (h_seq : IsStrictStateSequence depths) : ∀ n : ℕ, ‖S n‖ ≤ (2⁻¹ : ℝ) ^ n :=
  t_iz_h_bound_of_tracksDepth S depths (isDepthChain_tracksDepth S depths h_depth) h_seq

-- Statement: under the same two hypotheses only `S 0` can be 0 of `ℚ_[2]`.
example (S : ℕ → Q₂) (depths : ℕ → ℕ) (h_depth : IsDepthChain S depths)
    (h_seq : IsStrictStateSequence depths) (n : ℕ) (h0 : S n = 0) : n = 0 := by
  rcases n with _ | k
  · rfl
  · have h1 := h_depth (k + 1)
    rw [h0, Padic.valuation_zero] at h1
    have := nat_strict_of_strict_state_seq depths h_seq k
    omega

/-- T-IZ (from first principles): replaces the bare h_bound hypothesis in t_iz_complete
    with THREE hypotheses, of which only `IsStrictStateSequence` is a ZP-A lattice condition
    (and it constrains the DEPTH INDEX). The other two live in ℚ_[2]: `hS`, that the chain is
    nowhere zero, and `IsDepthChain`, the BRIDGE asserting the 2-adic valuation tracks that
    index — it binds no `ZPSemilattice` at all and is an undischarged modelling commitment.
    Optional transparency variant — t_iz_complete is the canonical theorem.
    The handle says "from axioms"; `hS` and `IsDepthChain` are hypotheses that no ZP-A condition
    discharges. A family meeting `IsDepthChain`: `scaleChain_isDepthChain`
    (`ZeroParadox/Valuation/ScaleDepthWitness.lean`). -/
theorem t_iz_complete_from_axioms
    (S : ℕ → Q₂) (depths : ℕ → ℕ)
    (hS : ∀ n, S n ≠ 0)
    (h_depth : IsDepthChain S depths)
    (h_seq : IsStrictStateSequence depths)
    {L' : Type*} [ZPSemilattice L'] [ZeroParadox.KleeneStructure L']
    (terminal : L') (ε₀' : L')
    (h_role : ∀ x : L', join terminal x = x) :
    Filter.Tendsto S Filter.atTop (nhds 0) ∧
    terminal = bot ∧
    ZeroParadox.IsQuineAtom (bot : L') ∧
    join (bot : L') ε₀' = ε₀' :=
  t_iz_complete S (t_iz_h_bound_from_depth_chain S depths hS h_depth h_seq) terminal ε₀' h_role

/-- `Statement:` `t_iz_complete_from_axioms` without `hS`, by `t_iz_h_bound_of_depthChain`. The other two
    hypotheses and `h_role` stay. -/
theorem t_iz_complete_of_depthChain (S : ℕ → Q₂) (depths : ℕ → ℕ) (h_depth : IsDepthChain S depths)
    (h_seq : IsStrictStateSequence depths) {L' : Type*} [ZPSemilattice L'] [ZeroParadox.KleeneStructure L']
    (terminal : L') (ε₀' : L') (h_role : ∀ x : L', join terminal x = x) :
    Filter.Tendsto S Filter.atTop (nhds 0) ∧ terminal = bot ∧
    ZeroParadox.IsQuineAtom (bot : L') ∧ join (bot : L') ε₀' = ε₀' :=
  t_iz_complete S (t_iz_h_bound_of_depthChain S depths h_depth h_seq) terminal ε₀' h_role

end ZeroParadox

/-! ## Axiom Purity Check

Verified results (all sorries filled; no sorryAx anywhere):
- t_iz_norm_tendsto_zero: propext, Classical.choice, Quot.sound
    (squeeze_zero + tendsto_pow_atTop_nhds_zero_of_lt_one — standard Mathlib analysis)
- t_iz_conv_zero: propext, Classical.choice, Quot.sound
    (tendsto_zero_iff_norm_tendsto_zero — standard Mathlib normed group)
- t_iz_cauchy: propext, Classical.choice, Quot.sound (no sorryAx)
- t_inside_zero: propext, Classical.choice, Quot.sound (no sorryAx)
- padic_norm_le_of_valuation_strict, padic_tendsto_zero_of_valuation_strict, t_iz_geometric_bound_of_ne_zero,
    t_iz_r1_t3_geometric_bound: propext, Classical.choice, Quot.sound (standard Mathlib p-adics)
- t_iz_valuation_unbounded: propext, Classical.choice, Quot.sound
    ("sup v₂ = ∞" — proof obligation table row 3, now formally proved)
- t_iz_limit_is_new_null: does not depend on any axioms (axiom-free!)
- c_t_iz_null_balance: propext (via c_da2_novelty)
- t_iz_c3_compatible: propext, Classical.choice, Quot.sound
    (inherited from c3_irreversible — standard Mathlib topology axioms)
- t_iz_h_bound_from_depth_chain: propext, Classical.choice, Quot.sound
    (Padic.norm_eq_zpow_neg_valuation + zpow_le_zpow_right₀ + mul_le_mul_of_nonneg_right;
     optional transparency lemma — t_iz_complete verified without it)
- t_iz_complete_from_axioms: propext, Classical.choice, Quot.sound
    (optional transparency variant — t_iz_complete is the canonical theorem)
- t_iz_h_bound_of_tracksDepth, t_iz_h_bound_of_depthChain, t_iz_complete_of_depthChain: the same -/

section PurityCheck
open ZeroParadox ZeroParadox ZPSemilattice ZeroParadox ZeroParadox

#print axioms nat_has_no_top
#print axioms nat_strict_of_strict_state_seq
#print axioms h_strict_from_r1_t3
#print axioms TracksDepth
#print axioms isDepthChain_tracksDepth
#print axioms h_strict_of_tracksDepth
#print axioms t_iz_h_bound_of_tracksDepth
#print axioms tracksDepth_not_isDepthChain
#print axioms tracksDepth_is_self_supplied
#print axioms t_iz_complete
#print axioms t_iz_norm_tendsto_zero
#print axioms t_iz_conv_zero
#print axioms t_iz_cauchy
#print axioms t_inside_zero
#print axioms int_strict_mono_ge
#print axioms padic_norm_le_of_valuation_strict
#print axioms padic_tendsto_zero_of_valuation_strict
#print axioms t_iz_geometric_bound_of_ne_zero
#print axioms t_iz_r1_t3_geometric_bound
#print axioms t_iz_valuation_unbounded
#print axioms t_iz_limit_is_new_null
#print axioms c_t_iz_null_balance
#print axioms t_iz_c3_compatible
#print axioms t_iz_h_bound_from_depth_chain
#print axioms t_iz_complete_from_axioms
#print axioms t_iz_h_bound_of_depthChain
#print axioms t_iz_complete_of_depthChain

end PurityCheck
