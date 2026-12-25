# A modality on a chain: the recognized structure, its scope, and what is owed outward

Argument, scope and credit for `ZeroParadox/Ordinal/SnapNucleus.lean`. The Lean file holds the
declarations, the Engineer's Take and the per-declaration glosses.

## The recognized structure

A **nucleus** on a meet-semilattice is an inflationary, idempotent, meet-preserving endomap — the
point-free (locale-theoretic) form of a **Lawvere–Tierney topology** / a modality
(`Mathlib/Order/Nucleus.lean`; nLab: *nucleus*, *sublocale*). This is the object
`ZeroParadox/Category/DifferenceGeneratesSystem.lean` identifies with "a predicated difference
generates a system."

## The framework instance

The snap-step `α ↦ ω^α` is a normal ordinal operator (`isNormal_opow`). Its **next-fixed-point**
operator `Ordinal.nfp (α ↦ ω^α)` — "iterate the step from a seed until it settles" — is inflationary
(`Ordinal.le_nfp`), idempotent (`Ordinal.nfp_fp` at a normal `f`), and, because the ordinals are a
**linear order** (a chain), automatically **meet-preserving** (a monotone map on a chain sends `min` to
`min`).

All three nucleus conditions hold, so `snapNucleus : Nucleus Ordinal` is a genuine nucleus, and it sends
the ordinal bottom ⊥ to ε₀ (`epsilon0_eq_nfp_bot`). So the framework's own snap is a concrete instance of
the difference-generator: **⊥ the seed, the snap the modality, ε₀ the fixed point it generates.**

⚠ ⊥ is the *least* seed, not a distinguished one — every seed at or below the closure reaches the same
closure (`nfp_seed_independent_below_epsilon0`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`). **The
modality carries the content, not the seed.**

This realizes, on the framework's own objects, the move from bottom as a noun (the floor) to bottom as a
verb (an action): the nucleus *is* that verb, ⊥ the noun it acts on, ε₀ what it produces.

## Honest scope — the frame versus the semilattice

A `Nucleus` requires only `SemilatticeInf` — which the ordinals have — so the individual snap-nucleus is
genuine on the bare ordinals, no top needed.

What the ordinals lack is a **top / frame** structure (they ascend without bound), and that is needed
only for the *lattice of all such nuclei* to itself be a locale — the "systems form a lattice"
meta-level. That missing top is not an absence but a **boundary of a higher type**: the point at infinity
the unbounded ascent manufactures. `Reading:` **INVERSION** — the framework reads that boundary as
filling the ⊥ role of the next stage (DA-2's occupancy, a commitment; that this ⊥ is a new one, C-DA2, is
retired: `CLAIMS.md`), by the antipodal exchange `rInv_swaps` fixes between the zero and infinity poles. ⚠ That
is a CHART claim about two measurements of one object, never a point identity: in that carrier `some 0`
and `∞` are provably distinct, which is what makes the swap non-trivial.
Completing the meta-lattice by that boundary is a separate construction, not attempted here.

## Axiom footprint

`snapNucleus` and the results about it are STATEMENT-CARRIED (`ZeroParadox/Category/ChoiceCannotBe.md`):
each statement, only assumed, already reports `Classical.choice` (the statement controls
`snapNucleusNonemptyStatement` and `snapNucleusBotStatement`, `#print axioms` in the PurityCheck section of
`ZeroParadox/Ordinal/SnapNucleus.lean`).
The choice is **not** in the `Ordinal` type — `#print axioms Ordinal` reports `[propext, Quot.sound]`. It
enters through the *order instance and the operations*: `Ordinal.instLinearOrder`, `Ordinal.nfp`,
`Ordinal.omega0` and `Ordinal.epsilon` each measure `[propext, Classical.choice, Quot.sound]` (`#print
axioms` in the PurityCheck sections of `ZeroParadox/Ordinal/OrdinalChoiceEssential.lean` and
`ZeroParadox/Ordinal/PricedInterface.lean`), and `snapNucleus` is built from `nfp` over `omega0 ^ ·` on
that order.

The open question is a restatement on a carrier whose statements are choice-free. Its state, part by
part (each theorem's footprint below is printed by the PurityCheck section of the file declaring it; the
statement-only measurements, "whose statement carries choice", were made 2026-10-08):

* **The ascent below ε₀ is restated, choice-free.** On `ONote`, ZP-N proves the ascent (`exp_lt_term`,
  `omegaPow_no_fixedpoint`, and `tower_strictMono`, the counterpart of `fundamentalSeq_strictMono`).
  `tower_cofinal` (`ZeroParadox/Ordinal/SnapNucleusConstructive.lean`: every notation is strictly
  below some tower stage) is the corpus's choice-free counterpart of Kraus–Nordvall Forsberg–Xu
  Theorem 22 (below). In the 2-adic, valuation-side chart, `synCollapse_epsN`
  (`ZeroParadox/Ordinal/SyntacticCollapse.md`) restates the tower's convergence content: the syntactic
  valuation of the tower stages grows past every bound, and on the tower that valuation is the 2-adic
  one (`synVal_tower_eq_valuation`, `ZeroParadox/Ordinal/CnfBridge.lean`, whose statement carries
  choice). `tower_strictMono`, `tower_cofinal` and `synCollapse_epsN` each print `[propext]`, which
  bounds statement and proof alike. That is the ascent, not the nucleus.
* **The results that name ε₀ cannot be stated on `ONote`**: no notation is an upper bound for the
  tower (`tower_no_upper_bound`, from `tower_cofinal`, both `[propext]`), so the carrier has no point
  where ε₀ would sit. The natural counterpart route for the nucleus is therefore **blocked** there
  (`no_snap_closure`: no idempotent endomap of the notation carrier has the ε-numbers as closed
  points), and that obstruction is about **expressive reach, not choice**. It concerns `ONote` only
  and says nothing about a carrier that reaches ε₀. One such carrier is constructive and outside
  Lean: Kraus, Nordvall Forsberg and Xu (MFCS 2021, arXiv:2104.02549) build Brouwer trees with
  exponentiation at every base (Thm 18), and their cubical Agda development defines ε₀ as the limit
  of the ω-tower and proves ε₀ = ω^ε₀ (the development uses Agda's `{-# TERMINATING #-}` pragma to work
  around one known Agda bug and one termination-checker limitation, KNX p. 3, which does not say which
  results use it; the same paragraph adds that such recursive calls, when proving a proposition, are
  justified by the eliminator presentation of Dijkstra's thesis (*Quotient Inductive-Inductive
  Definitions*, Nottingham 2017, KNX's reference 21), "although it would be non-trivial to reduce our
  mutual definitions to eliminators", and the page states just before that pen-and-paper proofs of
  all their results are in the appendix); every Cantor normal form lies below it (Thm 22). A lemma that
  ε₀ is the *least* fixed point of `ω^·` was not located there as of 2026-10-08 (searched: the paper,
  and the Agda module `BrouwerTree.Arithmetic.Properties`, pinned to a commit in
  `ZeroParadox/Ordinal/ConstructiveOrdinals.md` § Prior art).
  A second constructive carrier outside Lean is the Coq library *hydra-battles* (P. Castéran, with
  contributions by É. Contejean, F. Hatat and P. Manoury, *Hydra Battles in Coq*, draft of
  4 November 2020). Its book states that, except for the `Schutte` library, the development is
  axiom-free and respects the rules of intuitionistic logic, and that the `Equations` plug-in used
  in Chap. 6 imports axioms (p. 9). Its notation `T2`, for the ordinals below Γ₀ (that the
  notation system `Gamma0` built on it is a correct implementation of [0, Γ₀) is Project 8.7 of the
  2020 draft, p. 157), proves `epsilon0_fxp : epsilon0 = phi zero epsilon0` from `epsilon_fxp`,
  which is closed by `reflexivity` (p. 155). Our reading of why reflexivity suffices: `epsilon b` is
  defined as `[one, b]` (p. 148), and the `phi` definition on p. 155 returns `[b1, b2]` unchanged
  when its first argument is below `b1`. Its order on Veblen-normal-form terms (the subtype `G0`)
  is well-founded (`lt_wf`, p. 157). There the fixed-point equation holds by computation. A
  leastness lemma was located there only in the classical `Schutte` library as of 2026-11-01
  (searched at `ed8e604`: `least_fixpoint` across the repository, `theories/ordinals/Gamma0/Gamma0.v`
  and `theories/gaia/nfwfgaia.v`): `epsilon0_lfp : least_fixpoint lt phi0 epsilon0` in
  `theories/ordinals/Schutte/AP.v`, which imports `Coq.Logic.Epsilon`. Outside `Schutte`,
  `epsilon0_as_lub` in `theories/ordinals/Gamma0/Gamma0.v` is a least-strict-upper-bound statement over
  the terms below ε₀: every normal-form strict upper bound of them is at least ε₀. It is not the
  ω-tower-supremum statement, which this corpus states in Lean as `epsilonZero_eq_iSup`
  (`ZeroParadox/Ordinal/Gentzen.lean`).
* **The defined reading, in Lean: `E0Note`.** `ZeroParadox/Ordinal/PricedInterface.lean` adjoins one
  point ⊤ above the notations (`E0Note := WithTop SynONote`), and `e0Repr` sends ⊤, and only ⊤, to ε₀
  (`e0Repr_eq_epsilon0_iff`). There the tower operator fixes ⊤ **by definition**
  (`e0OmegaPow_top`, `rfl`), and ⊤ is its **only** fixed point by a theorem
  (`e0OmegaPow_fixedpoint_iff`). Each prints `[propext]` in that file's PurityCheck section, which
  bounds statement and proof alike. So this is a choice-free Lean restatement of the fixed-point equation and its
  uniqueness on `E0Note`, with existence set by definition rather than derived, on an order that is not
  well-founded (the `example` stating `¬ WellFoundedLT E0Note`). That file states no leastness
  declaration. Its crossing into `Ordinal`, `e0Repr`, carries `Classical.choice` (its purity block).
  On `E0Note` a snap nucleus exists trivially: the constant-⊤ map is a `Nucleus` whose closed points are
  exactly the fixed points of `e0OmegaPow` (the `example` after `e0OmegaPow_fixedpoint_iff`).
* **Open: the derived reading.** A well-founded Lean carrier whose statements are choice-free, on which ε₀'s fixed point is derived,
  by a choice-free derivation, rather than set by definition, leastness included, was not located as of 2026-10-13. Searched: this
  corpus, 2026-10-08 and again 2026-10-13 (`ZeroParadox/**/*.lean` for carriers built over ordinal notations; `E0Note` is the
  only one reaching ε₀); and on 2026-10-13, `theoremsearch` on "epsilon zero is the least fixed point of omega
  exponentiation on a well-founded ordinal notation system, constructive proof" (formal and
  informal), "no ordinal below epsilon_0 satisfies omega^a = a, and omega^epsilon_0 = epsilon_0,
  proved for a notation type with a well-founded order" (formal) and "intuitionistic ordinal notation
  reaching epsilon_0 as a term: well-foundedness and the fixed point of the omega map without
  excluded middle" (informal), and one web search, "Lean 4 constructive ordinal notation epsilon_0
  fixed point well-founded without Classical.choice"; each returned Mathlib's `Ordinal` and
  `ONote` material (its well-foundedness `NONote.lt_wf` goes through `repr`), or work outside Lean. The crossing of any such result
  into Mathlib's `Ordinal` carries choice, because the target statements are STATEMENT-CARRIED
  (above). A later check of the same item against two Lean carriers of MaxWellApexLab/OrdinalAnalysis
  (commit `87baec7`, 2026-10-17) is recorded in `ZeroParadox/Ordinal/ConstructiveOrdinals.md`: on
  both, the fixed point is set by a normal-form convention, so neither is the derived reading.

## Credit outward

`nfp`-as-closure/nucleus is textbook fixed-point theory (its classical ordinal form is Veblen 1908, credited in
`ZeroParadox/Order/LeastFixedPoint.md`; nuclei = point-free
Lawvere–Tierney), which Mathlib happens not to package for `nfp`. The framework contribution is the
**instance** — its own ⊥ / snap / ε₀ triad exhibited as this modality — and the **placement** (seeded at
⊥ of `Ordinal`, `epsilon0_eq_nfp_bot`; that seed is the denotation of `towerNONote 0`, which `cnfToZp2`
sends to 0 of `ℤ_[2]`, `seed_maps_to_bot_both`, a point least in the norm preorder of `ℤ_[2]` and
greatest in its `q2Val` preorder, `z2_two_views`; Reading: that 0 is the pole, a chart claim), not a new
theorem of the general theory.
