# Adjoints of a self-map: prior art, controls and fences

Ride-along for `ZeroParadox/Order/AdjointTemplate.lean`. Everything in that file is textbook order
theory on Galois connections, stated with Mathlib only. What it adds is a single place where a corpus
operator `f : α → α` can be read against four questions: does `f` have an upper adjoint, does it have a
lower adjoint, where does iterating the adjoint land, and where does iterating `f` land.

## What the file states, in plain terms

A Galois connection is Mathlib's `GaloisConnection l u`: `l a ≤ b ↔ a ≤ u b`. Here `l` is the lower
adjoint and `u` the upper adjoint. An engineer's reading: `u` is the best "undo" of `l` from above, and
`l` the best "undo" of `u` from below.

- **No adjoint across a moved extremum** (§ I). A lower adjoint always sends the least element of its
  domain to the least element of its codomain (Mathlib `GaloisConnection.l_bot`). So a self-map that
  moves ⊥ of `α` cannot be a lower adjoint, that is, it has no upper adjoint
  (`no_upper_adjoint_of_moves_bot`). The order dual is `no_lower_adjoint_of_moves_top`, from
  `GaloisConnection.u_top`. The implication runs one way: keeping ⊥ of `α` fixed is necessary for an
  upper adjoint, not sufficient.
- **Same fixed points** (§ II). If `f` never lowers (`x ≤ f x`) and has an upper adjoint `g`, then `g`
  never raises (`gc_upper_deflationary`) and `g a = a ↔ f a = a` (`gc_upper_fixed_iff'`). The
  lower-adjoint analogue, "the lower adjoint of a map that never lowers itself never raises", is
  Mathlib's `GaloisConnection.l_le` applied once, so the file records it as an `example`, not a
  declaration.
- **Where iteration lands** (§ III). On a carrier with no infinite strictly descending chain
  (`WellFoundedLT`: ℕ, the ordinals), a monotone map that never raises reaches, in finitely many steps,
  the greatest fixed point at or below the seed, and stays (`descent_lands`). Combined with § II, the
  upper adjoint of a map that never lowers lands on the greatest fixed point OF THE MAP below the seed
  (`template_descent`). The order dual is `climb_lands_of_wfGT`: on a carrier with no infinite strictly
  ascending chain the climb lands instead. So which direction arrives in finitely many steps is decided
  by which way the carrier is well-founded, not by climbing versus descending.
- **The climb that never lands** (§ III). An injective map that moves the seed never reaches a fixed
  point at a finite step (`climb_never_finite`). Think of it as a loop whose step function is
  one-to-one: it cannot settle, because settling would require two different states to map to the same
  one.
- **Lower adjoints on a well-order** (§ IV). On a well-ordered conditionally complete linear order with a
  least element, every monotone map whose values are cofinal has a lower adjoint,
  `y ↦ sInf {x | y ≤ u x}` (`exists_lower_adjoint_of_wellFoundedLT`). No continuity hypothesis is
  needed, because a nonempty set in a well-order has a least element (`csInf_mem`).

## Controls (§ V)

Each control satisfies the remaining hypotheses and fails the conclusion; its comment names the first
step of the proof that is not justified without the missing hypothesis.

| Theorem | Hypothesis killed | Control |
| --- | --- | --- |
| `descent_lands` | `WellFoundedLT` | predecessor on `ℤ` |
| `climb_lands_of_wfGT` | `WellFoundedGT` | successor on `ℕ` |
| `climb_never_finite` | injectivity | `min (x + 1) 5` on `ℕ` reaches 5 at step 5 |
| `exists_lower_adjoint_of_wellFoundedLT` | well-ordering | `jumpR` on `ℝ` (`jumpR_no_lower_adjoint`) |
| `gc_upper_fixed_iff'` | `x ≤ f x` | `round` on `ℝ` (`round_gc`): adjoint fixed points differ |

The capped successor shows that in `climb_never_finite` the injectivity hypothesis carries the weight:
`ℕ` is not well-founded upward, and a non-injective map on it still lands.

## Fences

- These are generic statements about self-maps. Nothing here says which corpus operator satisfies
  which hypothesis; each such reading is a separate theorem in the operator's own file.
- `template_descent` needs both the Galois connection and the inflationary hypothesis. An operator can
  land in finitely many steps without being an adjoint, so "lands" does not imply "has an adjoint".
- Footprints: `descent_lands`, `climb_lands_of_wfGT`, `template_descent` and
  `exists_lower_adjoint_of_wellFoundedLT` carry `Classical.choice`; the § I and § II theorems and
  `climb_never_finite` do not. The purity block at the end of the `.lean` file is the record.

## Prior-art search (2026-12-05)

1. Corpus: `ZeroParadox/**/*.lean` grepped for every declaration name above and for `nextFixed` and
   `IsGreatest {p | `. Not located as of 2026-12-05: a generic statement of any of them. Related
   corpus results on specific maps: `NInf.no_lower_adjoint` (`ZeroParadox/Die.lean`) and
   `endVal_no_lower_adjoint` (`ZeroParadox/Valuation/DepthIsWait.lean`).
2. Pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`): `GaloisConnection.l_bot`, `.u_top`,
   `.l_u_le`, `.le_u`, `.monotone_u`, `.l_le`; `Function.iterate_le_id_of_le_id`,
   `Function.id_le_iterate_of_id_le` (`Mathlib/Order/Iterate.lean`, both used in the proofs);
   `OrderHom.nextFixed` and `OrderHom.isGreatest_gfp` (`Mathlib/Order/FixedPoints.lean`, complete
   lattices, no iterates); `iSup_iterate_mem_fixedPoints` (`Mathlib/Order/IsNormal.lean`, normal
   functions); `csInf_mem` for `WellFoundedLT`. `exact?` with `import Mathlib`, run on all ten
   statements: nine returned "could not close the goal" (both § I theorems, `gc_upper_deflationary`,
   `descent_lands`, `climb_lands_of_wfGT` and its weaker form, `template_descent`,
   `climb_never_finite`, `exists_lower_adjoint_of_wellFoundedLT`), an uninformative null. The tenth,
   the lower-adjoint deflationary statement, returned `GaloisConnection.l_le gc (hu y)`; that
   declaration was dropped and replaced by an `example`. An earlier run on `gc_upper_fixed_iff'`'s
   statement also returned "could not close the goal".
3. GitHub code search. Lean: `GaloisConnection WellFoundedLT iterate`, 30 results, the first page
   Mathlib `Order/SuccPred/Basic.lean` (`gc_pred_succ`) and copies; `"GaloisConnection" "IsGreatest"
   fixed iterate`, 0; `deflationary monotone iterate "WellFoundedLT" fixed`, 0;
   `"sInf {x | y ≤ u x}"`, 0; `"GaloisConnection" "WellFoundedLT" csInf`, 55, the first page Mathlib
   conditionally-complete-lattice files and copies; `"exists_lower_adjoint" OR "lowerAdjoint_of"`, 0;
   `"no_upper_adjoint"`, 0; `"f ⊥ ≠ ⊥" GaloisConnection`, 0; `"l_bot" "¬ ∃" GaloisConnection`, 3, uses
   of `l_bot` in google-deepmind/formal-papers, none a non-existence statement. Isabelle:
   `"lower_adjoint" "upper_adjoint" bot`, 6, including Alasdair/IsabelleAlgebra
   (`Simple_Galois.thy` at `59df03eca322b840e7f429d8b8d9b3e6db1bf644`), whose matched fragment
   defines `upper_adjoint g` as the existence of `f` with `galois_connection f g` and states a
   `greatest_fixpoint_fusion` theorem under it, a different result; `galois adjoint fixpoint wf`, 2,
   unrelated (CSP semantics). Agda: `"Galois connection" bottom adjoint`, 2, including
   bobatkey/approx-diff (`agda/src/galois.agda` at `f736c0364cfb0a060f239534c98bd95ebc82615c`), whose
   matched fragment proves a left adjoint `⊥-preserving`, the positive form of § I;
   `"lower adjoint" well-founded`, 0. Coq: `galois_connection well_founded fixpoint`, 0. Not located
   as of 2026-12-05, searched as above: a formal statement of `descent_lands`, `template_descent` or
   `exists_lower_adjoint_of_wellFoundedLT`.
4. Literature, retrieved: ProofWiki, "All Infima Preserving Mapping is Upper Adjoint of Galois
   Connection": for a complete lattice `S`, an ordered set `T` and an all-infima-preserving
   `g : S → T`, there is `d : T → S` with `(g, d)` a Galois connection and
   `d t = min (g⁻¹[t↑])`, the minimum of the preimage of the upper closure of `t`. That is the formula
   of `exists_lower_adjoint_of_wellFoundedLT`; the file's version trades completeness and infima
   preservation for a well-order and cofinality. The page cites Gierz, Hofmann, Keimel, Lawson,
   Mislove and Scott, *A Compendium of Continuous Lattices* (1980), and Mizar `WAYBEL_1:14`; neither
   was retrieved for this file.

Classification: textbook order theory. The corpus contribution is the reading of each corpus operator
against these statements, which lives with the operators, not here.
