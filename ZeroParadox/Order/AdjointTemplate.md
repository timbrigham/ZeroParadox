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
  upper adjoint, not sufficient. The `example` on `Bool × Bool` in § V is a monotone map that fixes
  ⊥ of `Bool × Bool` and still has no upper adjoint. The theorem gives a sufficient condition for the
  non-existence of an upper adjoint (the map is not a lower adjoint); it does not say the map cannot
  be undone. Successor on
  `ℕ` moves 0, and its lower adjoint, truncated predecessor, undoes it: `(n + 1) - 1 = n` (the
  `example` after `no_lower_adjoint_of_moves_top`).
- **Same fixed points** (§ II). If `f` never lowers (`x ≤ f x`) and has an upper adjoint `g`, then `g`
  never raises (`gc_upper_deflationary`) and `g a = a ↔ f a = a` (`gc_upper_fixed_iff'`). The
  lower-adjoint analogue, "the lower adjoint of a map that never lowers itself never raises", is
  Mathlib's `GaloisConnection.l_le` applied once, so the file records it as an `example`, not a
  declaration.
- **Where iteration lands** (§ III). On a carrier with no infinite strictly descending chain
  (`WellFoundedLT`: ℕ, the ordinals), a monotone map that never raises reaches, in finitely many steps,
  the greatest fixed point at or below the seed, and stays (`descent_lands`). Combined with § II, the
  upper adjoint of a map that never lowers lands on the greatest fixed point OF THE MAP at or below the
  seed (`template_descent`). The order dual is `climb_lands_of_wfGT`: on a carrier with no infinite
  strictly ascending chain the climb lands instead. So a finite arrival in a direction is guaranteed by
  the carrier being well-founded in that direction, not by climbing versus descending. The condition is
  sufficient, not necessary: `ℕ` is not well-founded upward, and on it `max x 5` is monotone and
  inflationary and reaches from every seed, at step 1, the least fixed point at or above the seed, and
  stays (the `example` after the successor control in § V).
- **The climb that never lands** (§ III). An injective map that moves the seed never reaches a fixed
  point at a finite step (`climb_never_finite`). Think of it as a loop whose step function is
  one-to-one: it cannot settle, because settling would require two different states to map to the same
  one.
- **Lower adjoints on a well-order** (§ IV). On a well-ordered conditionally complete linear order with a
  least element, every monotone map whose values are cofinal has a lower adjoint,
  `y ↦ sInf {x | y ≤ u x}` (`exists_lower_adjoint_of_wellFoundedLT`). No continuity hypothesis is
  needed, because a nonempty set in a well-order has a least element (`csInf_mem`). The converse holds
  on any preorder: an upper adjoint is monotone and cofinal, and `l y` is the least element of
  `{x | y ≤ u x}` (Mathlib `GaloisConnection.isLeast_l`). On this carrier class the two conditions are
  therefore exactly having a lower adjoint; both directions are `example`s after the theorem.

## Controls (§ V)

Each control fails the conclusion; its comment names the first step of the proof that is not justified
without the missing hypothesis. Every row except `jumpR` satisfies all the remaining hypotheses, and
the file proves each of them: monotone and deflationary or inflationary by the `example` beside each
iteration control; non-injectivity and `f a ≠ a` for the capped successor in its own `example`;
`jumpNN_mono`, `jumpNN_cofinal` and the `ConditionallyCompleteLinearOrderBot ℝ≥0` instance for
`jumpNN`; monotonicity of constant 0 inside its control; the Galois connections by the
truncated-predecessor `example` and `round_gc`; and the `ℕ` instances (`WellFoundedLT`,
`ConditionallyCompleteLinearOrderBot`) by an `example` of their own.

| Theorem | Hypothesis killed | Control |
| --- | --- | --- |
| `descent_lands` | `WellFoundedLT` | predecessor on `ℤ` |
| `climb_lands_of_wfGT` | `WellFoundedGT` | successor on `ℕ` |
| `climb_never_finite` | injectivity | `min (x + 1) 5` on `ℕ` reaches 5 at step 5 |
| `exists_lower_adjoint_of_wellFoundedLT` | `WellFoundedLT` only | `jumpNN` on `ℝ≥0` (`jumpNN_no_lower_adjoint`) |
| `exists_lower_adjoint_of_wellFoundedLT` | `WellFoundedLT` and the least element | `jumpR` on `ℝ` (`jumpR_no_lower_adjoint`) |
| `exists_lower_adjoint_of_wellFoundedLT` | cofinality | constant 0 on `ℕ` |
| `template_descent` | `x ≤ f x` | truncated predecessor with successor on `ℕ` |
| `gc_upper_fixed_iff'` | `x ≤ f x` | `round` on `ℝ` (`round_gc`): adjoint fixed points differ |

`ℝ≥0` has a least element and is not `WellFoundedLT`, and an `example` shows the theorem applies to
`jumpNN` once `WellFoundedLT` is supplied (vacuously, since the hypothesis is refuted, so what it
shows is that nothing else is missing); that row isolates the well-ordering. `ℝ` fails `WellFoundedLT`
and also has no least element (an `example` each). The two are not independent there: on a nonempty
linear order `WellFoundedLT` already gives a least element. So `jumpR` isolates neither, and `jumpNN`
is the isolating control.

The capped successor shows that in `climb_never_finite` the injectivity hypothesis carries the weight:
`ℕ` is not well-founded upward, and a non-injective map on it still lands.

## Fences

- These are generic statements about self-maps. Nothing here says which corpus operator satisfies
  which hypothesis; each such reading is a separate theorem in the operator's own file.
- `template_descent` assumes both the Galois connection and the inflationary hypothesis; the control
  table shows that dropping `x ≤ f x` breaks the conclusion. An operator can land in finitely many
  steps without being an adjoint, so "lands" does not imply "is an upper adjoint" (has a lower
  adjoint): the constant-0 map on `ℕ` is monotone and deflationary, reaches at step 1 the greatest
  fixed point at or below every seed and stays there, and has no lower adjoint (the `example`s in § V).
- Footprints: `descent_lands`, `climb_lands_of_wfGT`, `template_descent` and
  `exists_lower_adjoint_of_wellFoundedLT` carry `Classical.choice`; the § I and § II theorems and
  `climb_never_finite` do not. The named controls (`jumpR`, `jumpNN`, `round_gc` and their lemmas) carry
  it too. The purity block at the end of the `.lean` file is the record. What a choice-free proof of
  `descent_lands` would prove is case 15 of `ZeroParadox/Category/ChoiceCannotBe.lean` § IV; its order dual is
  listed there after that case, with no number of its own.

## Instances in the corpus

Pointers only; each declaration's own docstring carries its statement.

- `ZeroParadox/Ordinal/SnapNucleus.lean`: `snapNucleus_no_upper_adjoint`, `snapLower`, `snapLower_gc`,
  `snapLower_epsilon0`, `snapLower_epsilon0_add_one`, and the not-a-left-inverse control after them.
- `ZeroParadox/Ordinal/CnfLogFibres.lean`: `opow_no_upper_adjoint`, `opow_lower_gc`.
- `ZeroParadox/Ordinal/NormalBand.lean` § III-b: `add_no_upper_adjoint`, `two_mul_lower_gc`,
  `mul_two_lower_gc`, and the `example`s on Mathlib's `Ordinal.sub_le` and `Ordinal.mul_div_gc`.
- `ZeroParadox/Order/Snap.lean`: `sup_lower_gc_linear`, `machinePhase_snap_adjoints`,
  `m3_join_no_lower_adjoint`.
- `ZeroParadox/Category/RoundingDie.lean`: `ceil_floor_gc`.
- `ZeroParadox/Computability/Kleene.lean`: `firstRecPhi_no_upper_adjoint`.
- `ZeroParadox/Settheory/Model.lean`: `enat_succ_no_upper_adjoint`, `enat_pred_gc`, `enat_pred_descent`.

The order theory stays textbook; these lines record which corpus operator fills which cell.

## Prior-art search (2026-12-05)

1. Corpus: `ZeroParadox/**/*.lean` grepped for every declaration name above and for `nextFixed` and
   `IsGreatest {p | `. Not located as of 2026-12-05: a generic statement of any of them. Related
   corpus results on specific maps: `NInf.no_lower_adjoint` (`ZeroParadox/Die.lean`) and
   `endVal_no_lower_adjoint` (`ZeroParadox/Valuation/DepthIsWait.lean`).
2. Pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`): `GaloisConnection.l_bot`, `.u_top`,
   `.l_u_le`, `.le_u`, `.monotone_u`, `.l_le`; `Function.iterate_le_id_of_le_id`,
   `Function.id_le_iterate_of_id_le` (`Mathlib/Order/Iterate.lean`, both used in the proofs);
   `OrderHom.nextFixed` and `OrderHom.isGreatest_gfp` (`Mathlib/Order/FixedPoints.lean`, complete
   lattices, no iterates); `Order.IsNormal.iSup_iterate_mem_fixedPoints`
   (`Mathlib/Order/IsNormal.lean`, normal functions); `csInf_mem` for `WellFoundedLT`.
   Closer neighbours, each checked with `#check` at the pin:
   - `WellFoundedLT.antitone_chain_condition` and `WellFoundedGT.monotone_chain_condition`
     (`Mathlib/Order/OrderIsoNat.lean`): an antitone (monotone) sequence in a `WellFoundedLT`
     (`WellFoundedGT`) partial order is eventually constant. That is the "lands and stays" half of
     `descent_lands` and `climb_lands_of_wfGT`, applied to the sequence of iterates.
   - `OrderHom.prevFixed` (`Mathlib/Order/FixedPoints.lean`): for a monotone self-map of a complete
     lattice and a point `x` with `f x ≤ x`, the greatest fixed point at or below `x`. That is the
     point `descent_lands` lands on.
   - `OrdinalApprox.gfpApprox` and `OrdinalApprox.prevFixed_eq_iInf_gfpApprox`
     (`Mathlib/SetTheory/Ordinal/FixedPointApproximants.lean`): the ordinal-indexed descent whose
     infimum is `prevFixed`, the transfinite form. The module docstring cites Cousot and Cousot,
     *Constructive Versions of Tarski's Fixed Point Theorems* (1979), and says the proof follows
     Echenique (2005) loosely.
   - `Function.Injective.isFixedPt_apply_iff`: for injective `f`, `f x` is fixed iff `x` is. Induction
     on it gives `climb_never_finite`.
   - `GaloisConnection.isLeast_l`: `l a` is the least element of `{b | a ≤ u b}`, the converse
     direction of § IV (an `example` in the file).
   - `Monotone.map_csInf`: on a `WellFoundedLT` conditionally complete linear order, a monotone map
     preserves the infimum of every nonempty set. That is why § IV needs no infimum-preservation
     hypothesis.

   How `descent_lands` differs from these: it reaches the fixed point in finitely many steps, assumes
   no completeness, and assumes `WellFoundedLT` instead. `prevFixed` needs a complete lattice and
   gives no step count; `gfpApprox` reaches it by an ordinal-indexed sequence.

   `exact?` with `import Mathlib` returned "could not close the goal", an uninformative null, on each
   of these nine statements: `no_upper_adjoint_of_moves_bot`, `no_lower_adjoint_of_moves_top`,
   `gc_upper_deflationary`, `gc_upper_fixed_iff'`, `descent_lands`, `climb_lands_of_wfGT`,
   `template_descent`, `climb_never_finite`, `exists_lower_adjoint_of_wellFoundedLT`. On the § II
   `example` (the lower adjoint of an inflationary map is deflationary) it returned
   `GaloisConnection.l_le gc (hu y)`.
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
   `"lower adjoint" well-founded`, 0. Coq: `galois_connection well_founded fixpoint`, 0. Nearest
   Lean neighbour found: google-deepmind/formal-papers-2016 at
   `459786991364940c08db1e2b3740e01a94f35419`, `arxiv/1602.00912/Papers/arxiv_1602_00912/Defs.lean`,
   read in source (not elaborated here). `gfp_eq_sInf_iterate_finite` states that on a finite complete
   lattice the greatest fixed point of a monotone map is the infimum of its iterates from ⊤ of `L`;
   `lfp_eq_sSup_iterate_finite` is the dual from ⊥ of `L`. It differs from `descent_lands` in
   assuming finiteness and completeness, seeding at the top element only, and stating an infimum
   rather than a landing step.
   Reservoir package index (2,032 packages, loaded 2026-11-22), searched by name and description
   only, no package source read: `galois` 6 hits, all Galois theory or unrelated; `adjoint` 0;
   `fixpoint` 0; `fixed point` 0; `fixed-point` 2, harfe/fixed-point-theorems and vltanh/FixedPoint,
   both topological (Brouwer, Kakutani, Schauder), not order-theoretic; `lattice` 17, none an order-theory fixed-point library except
   pauldavidrowe/orderTheory, a textbook-exercise repository not opened for this file.
   Not located as of 2026-12-05, searched exactly as in this item and no further: a formal statement
   of `descent_lands`, `template_descent` or `exists_lower_adjoint_of_wellFoundedLT`.
4. Literature, retrieved: ProofWiki, "All Infima Preserving Mapping is Upper Adjoint of Galois
   Connection": for a complete lattice `S`, an ordered set `T` and an all-infima-preserving
   `g : S → T`, there is `d : T → S` with `(g, d)` a Galois connection and
   `d t = min (g⁻¹[t↑])`, the minimum of the preimage of the upper closure of `t`. That is the formula
   of `exists_lower_adjoint_of_wellFoundedLT`; the file's version trades completeness and infima
   preservation for a well-order and cofinality. The page cites Gierz, Hofmann, Keimel, Lawson,
   Mislove and Scott, *A Compendium of Continuous Lattices* (1980), not retrieved, and Mizar
   `WAYBEL_1:14`, retrieved (mizar.uwb.edu.pl, current `waybel_1.html`, theorem `Th14`): for non-empty
   posets `S` and `T` and `g : S → T` with `S` complete and `g` infs-preserving, there is
   `d : T → S` with `[g, d]` Galois and, for every `t`, `d . t is_minimum_of g " (uparrow t)`, the
   preimage under `g` of the upper set of `t`. It is the same statement as the ProofWiki page.
5. Literature, retrieved: J. Müller, *On the enumeration of Tarski fixed points*, arXiv:2308.07923v2,
   Lemma 2: for a decreasing isotone map on a
   finite lattice, iterating it `h(L)` times from `x`, where `h(L)` is the lattice height, gives the
   greatest fixed point preceding `x`. That is `descent_lands` on a finite lattice, with an explicit
   step bound; `descent_lands` assumes only `WellFoundedLT` and gives no bound.

Classification: textbook order theory. The corpus contribution is the reading of each corpus operator
against these statements, which lives with the operators, not here.
