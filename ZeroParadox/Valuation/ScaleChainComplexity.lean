-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the complexity half of the refuted valuation-complexity bridge, for the scale chain `2 ^ n`. Curated results indexed in ZeroParadox/MANIFEST.md.

import ZeroParadox.Valuation.ScaleDepthWitness
import KolmogorovMathlib.Complexity.Properties
import KolmogorovMathlib.Complexity.Incompressibility
import KolmogorovMathlib.Foundation.NatEncoding
import Mathlib.Tactic

/-!
# The scale chain `2 ^ n`: bounded complexity given its index, unbounded without it

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

The complexity half beside `scaleChain_isDepthChain`, in `Kolmogorov.condK` (kolmogorov-complexity-lean),
naturals as `Nat.bits`; instances of `Kolmogorov.condK_comp` and `Kolmogorov.exists_complex_injective`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Kolmogorov

/-! ## § I. Given the index, constant; without it, unbounded -/

/-- Statement: for an optimal conditional decompressor `U`, there is a constant `c` with
    `condK U (Nat.bits (2 ^ n)) (Nat.bits n) ≤ c` for every `n`. -/
theorem condK_two_pow_given_index_le (U : Map) (hU : isOptimalConditional U) :
    ∃ c : ℕ, ∀ n : ℕ, condK U (Nat.bits (2 ^ n)) (Nat.bits n) ≤ (c : ℕ∞) := by
  have hpow : Computable (fun n : ℕ => 2 ^ n) :=
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id).to_comp
  obtain ⟨c, hc⟩ := condK_comp U hU (fun w => Nat.bits (2 ^ decodeBits w))
    (natBits_computable.comp (hpow.comp decodeBits_computable))
  exact ⟨c, fun n => by simpa using hc (Nat.bits n)⟩

/-- Statement: for every `U : Kolmogorov.Map` (any partial map, with no `isDecompressor` or
    optimality hypothesis), no constant `c` bounds `plainK U (Nat.bits (2 ^ n))`
    for all `n`. -/
theorem plainK_two_pow_unbounded (U : Map) :
    ¬ ∃ c : ℕ, ∀ n : ℕ, plainK U (Nat.bits (2 ^ n)) ≤ (c : ℕ∞) := by
  rintro ⟨c, hc⟩
  have hinj : Function.Injective (fun n : ℕ => Nat.bits (2 ^ n)) :=
    natBits_injective.comp (Nat.pow_right_injective le_rfl)
  obtain ⟨n, hn⟩ := exists_complex_injective hinj U c
  exact (not_le.2 hn) (hc n)

/-! ## § II. Control -/

/-- Statement: CONTROL, for every `U : Kolmogorov.Map` (no `isDecompressor` or optimality
    hypothesis) some sequence `g` has
    `n ≤ condK U (g n) (Nat.bits n)` for every `n`, so its conditional complexity given the index
    is unbounded. -/
theorem exists_seq_condK_ge_index (U : Map) :
    ∃ g : ℕ → BitString, ∀ n : ℕ, (n : ℕ∞) ≤ condK U (g n) (Nat.bits n) :=
  ⟨fun n => (exists_incompressible_string U (Nat.bits n) n).choose,
   fun n => (exists_incompressible_string U (Nat.bits n) n).choose_spec.2⟩

/-! ## § III. Both halves -/

/-- Statement: the natural numbers `2 ^ n` cast into `ℚ_[2]` are `scaleChain n`, the chain is a
    depth chain with the identity index, and for an optimal `U` the conditional complexity of
    `Nat.bits (2 ^ n)` given `Nat.bits n` is bounded while its plain complexity is not.
    Reading: unbounded valuation depth beside bounded complexity relative to the index; for the
    complexity-to-valuation ratio bridge see ZP-C Remark R-BRIDGE, ZP-I § II.B and the CLAIMS.md
    row R-BRIDGE. -/
theorem scaleChain_depth_vs_condK (U : Map) (hU : isOptimalConditional U) :
    (∀ n : ℕ, (((2 ^ n : ℕ) : ℚ_[2])) = scaleChain n) ∧
    IsDepthChain scaleChain (fun n => n) ∧
    (∃ c : ℕ, ∀ n : ℕ, condK U (Nat.bits (2 ^ n)) (Nat.bits n) ≤ (c : ℕ∞)) ∧
    ¬ ∃ c : ℕ, ∀ n : ℕ, plainK U (Nat.bits (2 ^ n)) ≤ (c : ℕ∞) :=
  ⟨fun n => by simp [scaleChain], scaleChain_isDepthChain,
   condK_two_pow_given_index_le U hU, plainK_two_pow_unbounded U⟩

end ZeroParadox

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox
#print axioms condK_two_pow_given_index_le
#print axioms plainK_two_pow_unbounded
#print axioms exists_seq_condK_ge_index
#print axioms scaleChain_depth_vs_condK
end PurityCheck
