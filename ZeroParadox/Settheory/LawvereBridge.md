# What Lawvere's theorem gives the self-application fixed point, what it does not, and where its hypothesis holds

Argument, fence and the located bridge for `ZeroParadox/Settheory/LawvereBridge.lean`. The Lean file
holds the declarations, the Engineer's Take and the per-declaration glosses.

**Experimental probe** in the bottom-diagram mapping campaign — not a finalized layer. Curated results
are indexed in `ZeroParadox/MANIFEST.md`.

## The dereference

The whole arc has been one pattern recurring at deeper and deeper dereferences: a *specific* object is
only ever a witness of a *general* schema (instance-vs-requirements,
`ZeroParadox/Settheory/RequirementsGap.lean`), and that gap is scale-invariant up a tower
(`ZeroParadox/Settheory/MetaFork.lean`). This probes the deepest layer reachable: the general case at
the top is **Lawvere's fixed-point theorem** (`lawvere_fixedpoint`, `ZeroParadox/Settheory/Wall.lean`).
Whether the framework's self-referential fixed point (`AbstractSelfApp`) is an instance of it is the
question this file locates, not a result it states.

Lawvere's theorem is an implication: **if** a point-surjection `e : A → (A → B)` exists, **then** every
`f : B → B` has a fixed point. Measured against `AbstractSelfApp`'s three fields (`selfApp`,
`fixed_bot`, `unique_fp`):

- **Lawvere gives the SHAPE, where its hypothesis holds.** The fixed point it produces is `e a a`,
  self-application at a diagonal point (`lawvere_fixedpoint_selfApp`). That statement mentions no
  `ZPSemilattice` and no ⊥.
- **On a nontrivial ZPSemilattice the hypothesis is false.** On any `ZPSemilattice` with a point other than ⊥,
  no point-surjection into its function space exists (`nontrivial_lattice_no_witness`,
  `ZeroParadox/Category/Lawvere.lean`). So Lawvere's theorem says nothing there, and ⊥ of the
  `ZPSemilattice` is a fixed point of `selfApp` by the class field `fixed_bot`, the only one by the class
  field `unique_fp` (`selfApp_pinnable`). Both are commitments of the class. Uniqueness is content no
  existence result supplies (`existence_without_uniqueness`), and it is the fork collapse of
  `RequirementsGap` / `fork_collapse_iff`.
- **The engine yields the WALL faces, by contrapositive.** Run at a fixed-point-*free* map (negation),
  the implication refutes the point-surjection: Russell / Turing (`russell_via_engine`, `no_self_decider`;
  `ZeroParadox/Settheory/Wall.lean`). Cantor is the same contrapositive at `B = Prop`, a corollary of
  `lawvere_fixedpoint` at `Not`; the Lean proof (`cantor_via_engine`, same file) inlines that step, calling
  the engine `negation_no_fixedpoint` directly. Lawvere's hypothesis at `B = Prop`, a point-surjection
  `A → (A → Prop)`, is refuted for every type `A` (`lawvere_trigger_refuted`). Separately, on a
  `ZPSemilattice` with a point other than ⊥, Lawvere's hypothesis at `B = L` fails too
  (`nontrivial_lattice_no_witness`), so there Lawvere's route does not produce the ν fixed point the
  framework assumes, and `fixed_bot` assumes it instead: the same `QuineAtomHost` commitment, one level down.
- **In the computability chart the hypothesis holds.** The universal machine `eval` is point-surjective
  onto the partial computable functions (`eval_point_surjective`,
  `ZeroParadox/Computability/ComputableCrossing.lean`), and the recursion theorem gives a fixed point
  there (`computable_fixedpoint_up_to_eval`, `selfref_fixedpoint_exists_computable`). The occupant is a
  Kleene code, a term of another type than ⊥ of the `ZPSemilattice`. That Rogers' general form, over
  every computable self-map on codes, is a Lawvere instance is cited (Yanofsky 2003, Theorem 5; Bauer
  2017, Theorem 5.2 and Corollary 5.3), not checked in Lean; the narrower case of computable
  `eval`-respecting maps is checked in Lean (`hasWitnessRel_evalClass` with `fixedPoint_of_witnessRel`).
  The same derivation, Rogers' form from the relative diagonal step, is in Lean as MeTTapedia's `kleene`
  (`Logic/Diagonal/Kleene.lean`, zariuq/MeTTapedia@7d2656ba), carrying `Classical.choice` through Mathlib's
  computability library.

## Honest status — the fence

None of this reduces the framework to Lawvere. How each face formalized here relates to Lawvere's
theorem is collected in ZP-R, Section III, in the box "Lawvere's theorem, face by face", with Lawvere as
the translation key between the faces; ZP-R conjectures nothing global.

What is proved: Lawvere's fixed point has the shape of a self-application (`lawvere_fixedpoint_selfApp`);
the framework's self-application fixed point is `∃!` by its class fields (`selfApp_pinnable`); existence
does not force uniqueness (`existence_without_uniqueness`); the engine's hypothesis is refuted at `B = Prop`
for every type (`lawvere_trigger_refuted`), and at `B = L` on every nontrivial `ZPSemilattice`
(`nontrivial_lattice_no_witness`).
`AbstractSelfApp.fixed_bot` / `unique_fp` remain assumed class fields, not derived from a reflexive
object.

## The hard bridge — located, not crossed

To *derive* `fixed_bot` from Lawvere rather than assume it, you would need a **reflexive object** — a
point-surjection `e : D → (D → D)` — so that `selfApp := fun x => e x x` and Lawvere's theorem would then give
`selfApp` a fixed point. The theorems show where this fails.

**The wall.** `reflexive_object_refuted`: on any `D` carrying a fixed-point-free self-map, no reflexive
object exists — Lawvere's own engine, run at that map, refutes it (Cantor). Type theory supplies such
maps (`no_reflexive_object_bool` at `Bool`), so `AbstractSelfApp.fixed_bot` *cannot* be sourced from a
Set-level reflexive object; assuming it is forced, not lazy. ⚠ The hypothesis is load-bearing and the
refutation is NOT universal over types: `PUnit` **is** a reflexive object — `PUnit → PUnit` is a
singleton, so any `e` into it is surjective — and it admits no fixed-point-free endomap, which is exactly
the carrier `reflexive_object_refuted` excludes.

**The monotone / domain regime removes the MONOTONE obstruction, not the gap.** On a complete lattice
every monotone map has a fixed point (`instance_always_exists`, Knaster–Tarski), so no MONOTONE map can
serve as `reflexive_object_refuted`'s witness. A non-monotone one still can: on any nontrivial complete
lattice, `x ↦ if x = ⊥ then ⊤ else ⊥` is fixed-point-free and refutes every `e : D → (D → D)`. Nor does
the regime build a reflexive object; none is constructed here. Absence of a fixed-point-free monotone
endomap does not suffice for one: the two-element chain is the witness (the last `example` of § VII
in `ZeroParadox/Settheory/LawvereBridge.lean`). That example is not new: it is the first finite stage of
Soto-Andrade and Varela's two-element example ("Self-reference and fixed points", Acta Applicandae
Mathematicae 2(1), 1984, §2.5, pp. 15–16), the case Y = 2 of Trimble's "Cantor's theorem for posets"
(nLab personal web, ncatlab.org/toddtrimble), and the case P = 2 of Bergman's Corollary 7 of arXiv:0801.0751
(Corollary 3.2 in the journal version, Tbilisi Math. J. 1 (2008), 89–103). Trimble and Bergman state it for order-preserving maps; the Lean
example allows any map, by counting two points against three monotone self-maps. On uniqueness,
`monotone_regime_derives_pinned` takes the fork collapse `lfp f = gfp f` as a hypothesis, which by
`fork_collapse_iff` is equivalent to `∃! x, f x = x`: uniqueness is restated, not derived, and `id` on a
nontrivial lattice is monotone with many fixed points (`existence_without_uniqueness`). Nothing there
connects to `AbstractSelfApp`, where existence and uniqueness stay the class fields `fixed_bot` and
`unique_fp`. A
Scott `D∞` domain (`D ≅ [D → D]`) would be a reflexive object in that regime; a Scott `D∞` construction in
the pinned Mathlib was not located as of 2026-10-06 (case-insensitive search of `Mathlib/` for `D∞`,
`DInfty`, `D_infty`, "reflexive object" and Scott inverse limits; the four hits are unrelated `∞`
notation), so that route is unbuilt.

**Where the hypothesis does hold.** The computability chart, as above: `eval` is point-surjective
(`eval_point_surjective`) and the occupant of the fixed-point role there is a Kleene code. The reading of
the recursion theorem as Lawvere's theorem at that reflexive object is cited, not proved in Lean.
