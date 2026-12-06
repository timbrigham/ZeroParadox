# Category-relative verdicts: what each face fails, and what the shared shape is not

Argument, the face table and its fences for `ZeroParadox/Category/Lawvere.lean`. The Lean file holds
the declarations, the Engineer's Take and the per-declaration glosses.

## The completeness verdict — the face table

| Face | self-map | In **Set** (all endos) | Status |
|---|---|---|---|
| lattice / abstract (`selfApp`) | `selfApp` | NO witness — posited | `nontrivial_lattice_no_witness` ✓ |
| set theory (Quine atom) | `x ↦ {x}` | NO witness: `ZFSet` is nontrivial (∅ ≠ {∅}) | `no_witness_of_nontrivial` ✓ |
| 2-adic (`×2` in ℚ₂) | `x ↦ 2x` | NO witness — posited | `q2_no_witness` ✓ |
| computability (Kleene quine) | computable endo | **NO witness — same as the others** | `computability_face_fixedPoint` ✓ (genuine, in the effective category, up to `eval`; its Lawvere form cited: Bauer 2017, multi-valued) |

⚠ **ALL FOUR FACES FAIL THE SET TEST IDENTICALLY**, and the computability row is not special in
that column. `Code` is a nontrivial total type, so `no_witness_of_nontrivial` forbids the witness
there exactly as for the lattice and the 2-adics — checkable in one line:

```lean
example : ¬ ZeroParadox.HasLawvereWitness Nat.Partrec.Code :=
  ZeroParadox.no_witness_of_nontrivial (b₀ := Nat.Partrec.Code.zero) (b₁ := Nat.Partrec.Code.succ)
    (by simp)
```

What distinguishes the computability row is not its Set verdict but the **second category** it also
lives in.

## The honest verdict

The test is **category-relative**. In **Set** — raw types, all endofunctions — **no** face is a
Lawvere fixed point: Cantor forbids the witness for every nontrivial total type (lattice and 2-adic
proven; for set theory `no_witness_of_nontrivial` applies to `ZFSet` directly, since ∅ ≠ {∅} (the
`example : ¬ HasLawvereWitness ZFSet` in `ZeroParadox/Settheory/QuineDichotomy.lean`); no
equation between a lattice element and a set is stated; the charts are compared through the die's
Quine-atom role, occupied or not chart by chart,
`ZeroParadox/Settheory/QuineDichotomy.lean`).

The computability face is a **genuine** Lawvere/recursion fixed point in the **effective** category,
up to `eval`, where the fixed-point-free **diagonal** `fun x => g (e x x)` is not ADMISSIBLE. The
recursion fixed point is checked (`computability_face_fixedPoint`); its Lawvere form is cited, in a
multi-valued form (Bauer 2017, Theorem 5.2 and Corollary 5.3), not checked in Lean.

⚠ **That is NOT the claim that no fixed-point-free computable endomap exists.** One does:
`fun c => Code.pair c c` is total, computable, and returns its own input for no `c`
(`code_pair_diag_fixedPointFree`). What fails, up to `eval`, is the diagonal CONSTRUCTION, not the
existence of fixed-point-free maps; under literal equality that same map refutes the witness (the
`example` after `no_witnessRel_of_admissible_fpf` in `ZeroParadox/Category/DiagonalWitness.lean`). Per
`ZeroParadox/Category/DiagonalWitness.md`, removing the obstruction **does not by itself supply the
witness**; the implication runs one way, and the fixed point on that side is Rogers' theorem, cited
rather than derived.

### What the escape IS, and what it is not

The Set refutation of § IV runs a **diagonal built from a fixed-point-free map**. Up to `eval` there
is no such computable map: `no_computable_evalFixedPointFree` (`ZeroParadox/Category/DiagonalWitness.lean`)
shows no computable self-map on codes is eval-fixed-point-free, so up to `eval` the diagonal has **no
computable representative**, is not admissible, and the obstruction cannot fire. Under literal
equality it fires (`fun c => Code.pair c c`, above). **The restriction is on MORPHISMS.**

⚠⚠ **NOT on codomains, and this file said otherwise until it was refuted by elaboration.** The claim
was that `eval` lands in `ℕ →. ℕ` rather than `Code → Code`, "so the Set refutation never applied".
One line kills it:

```lean
example : ¬ ZeroParadox.HasLawvereWitness (ℕ →. ℕ) :=
  ZeroParadox.no_witness_of_nontrivial (b₀ := fun _ => Part.some 0) (b₁ := fun _ => Part.none)
    (by intro h; have := congrFun h 0; exact Part.some_ne_none 0 this)
```

The partial-function type is nontrivial too, so the Set refutation lands on it exactly as on `Code` —
changing the codomain buys nothing. `eval_point_surjective` carries `Nat.Partrec f`, so the
point-surjection reaches only the **computable** partial functions; were it onto all of `ℕ →. ℕ`, that
example would contradict it.

**Prior art for the shape:** Lawvere (1969) § 2 p. 9 raises the recursive case as an open question
rather than deriving it; the derivation is Yanofsky (2003) Theorem 5, printed p. 18, which states it
in the up-to-`eval` form (φ_{h(n₀)} = φ_{n₀}) — the source itself carries this arc's qualifier.
Another Lean formalization of the engine and its negative reading, in MeTTapedia's history from 2026-10-02 (after
this file and `ZeroParadox/Category/LawvereDecidable.lean`): MeTTapedia `Logic/Diagonal/Lawvere.lean` (`lawvere`,
`not_surjective_of_fixedPointFree`, `subsingleton_of_surjective [DecidableEq Value]`, the last with no axioms
where our `no_witness_of_nontrivial_decidable` prints `[propext]`), and `CategoryTheory/LawvereFixedPoint.lean`
for the cartesian closed form (`lawvere_closed`, carrying `Classical.choice` through Mathlib's category theory),
zariuq/MeTTapedia@7d2656ba.

## What the keystone unifies, and what it does not

The keystone unifies a **shape** — the diagonal — not a single mechanism. The total faces carry a
*posited* fixed point sharing the diagonal shape; the computability face carries one *genuinely
produced* by the diagonal, in its own category, up to `eval` (its Lawvere form cited: Bauer 2017,
multi-valued).

The cross-face identification is a shared **shape**, confirmed precise. It is:

- **NOT** a cross-category object identity — that reading is retired as ill-typed (object equality across
  categories does not typecheck and is not invariant under equivalence). MC-1 names the bottom family; what separates
  its members is proved property by property (`seam_unique_among_named`, for the named bottoms, in a lattice with no top).
- **NOT** a single-mechanism theorem.
- and the lattice / 2-adic faces are **provably not** Set-level Lawvere instances.

This is the sharpened, partly-proven replacement for the bare Tier-6 conjecture.
