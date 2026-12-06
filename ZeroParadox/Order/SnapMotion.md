# The join map as a position and as a motion: prior art, directions and fences

Ride-along for `ZeroParadox/Order/SnapMotion.lean`. The Lean file holds the declarations, the Engineer's Take
and a `Statement:` per declaration; this file holds the standard framing, the search record and the fences.

## Standard framing

- `x ↦ x ⊔ a` is a **closure operator** (Mathlib `ClosureOperator`, built here by `ClosureOperator.mk'` as
  `joinClosure`). On a frame, where it also preserves finite meets, it is the **closed nucleus** of `a`, whose
  sublocale is the closed sublocale `↑a` (the name used by the Lean and Agda formalizations below). Nothing
  here assumes meets: the carrier is a `SemilatticeSup`, so `joinClosure` is a closure operator and not a
  nucleus.
- Its closed points are its image (Mathlib `ClosureOperator.setOfPred_isClosed_eq_range_closure`, the `example`
  in § I); `fixedPoints_joinMap` and `range_joinMap` each state that set is `Set.Ici a`.
- A closure operator is determined by its closed points: Mathlib `ClosureOperator.ext_isClosed`, pointed at by
  an `example` in § V, not re-proved. `isLeast_closure_bot` is `ClosureOperator.closure_min` at `bot_le`.
- Covers of ⊥ are atoms: Mathlib `bot_covBy_iff`; the subtype equivalence in § V is
  `Equiv.subtypeEquivRight` of it, an `example`, not a named declaration.

## Which direction each implication runs

- Position to motion: `a ↦ (· ⊔ a)` is one-to-one (`joinMap_injective`), with no least element assumed.
- Motion to position: with ⊥ of `α`, evaluation at ⊥ of `α` recovers `a` (`joinMap_bot`, first conjunct), so
  it is a left inverse of that map. Without ⊥ the map is still one-to-one; the inverse is then not evaluation
  at a point.
- `joinMap_eq_id_iff`: the join map is the identity iff `a` is ⊥ of `α`, both directions. In ZP-A's class this
  is `da2_bottom_characterization` (the `example` in § IV).
- `joinMotion_faces`: under the one motion `Motion.ofFun (· ⊔ a)`, the source ⊥ of `α` leaves iff `a ≠ ⊥`, and
  the target `a` steps to itself only. At ONE point the two faces exclude each other
  (`Motion.not_selfOnlyAt_and_leavesAt`); they hold at two different points, ⊥ of `α` and `a`.
- `zp_snap_as_motion` is one way: from `t_snap_given`'s binders to the three conjuncts.

## Controls (§ III, § V)

`Unit` (the join map is `id`, nothing leaves); `Bool` (`false` leaves, `true` stays); the constant map (every
point is the only fixed point of SOME map); every point is ⊥ of `α` sent through SOME closure, its join closure;
`Set Bool` (off a source that is not fixed, two distinct covers share the target `univ`). `snapNucleus_ne_joinMap`:
the ε₀ closure on `Ordinal` (Mathlib `Ordinal.nfp` of `ω ^ ·`, as `snapNucleus`) sends ⊥ of `Ordinal` to ε₀
and is not `x ↦ x ⊔ ε₀`, so for that closure the image of ⊥ of `Ordinal` does not determine the map, as it
does for a join map (the image of ⊥ of `α` is `a`, `joinMap_bot` first conjunct, and `a` determines the map,
`joinMap_injective`). Reading: "a position is a fixed point of a motion" carries content only once the
motion is named.

## Search record (2026-11-29)

Corpus: grep of `ZeroParadox/` for `joinMap`, `fix_joinMap`, `stepsOffBot`, `closure_ext_of_closed`,
`ext_isClosed`, `zp_snap_as_motion`, `snap_motion_faces`, `x ⊔ a)`, `fun x => x ⊔`, `position.*motion`: no
hit. Root `.md`: `BOTTOMELEMENT.md` and `SNAP.md` carry the noun / verb / hinge aspect vocabulary, no
declaration.

Pinned Mathlib (tag `v4.35.0`, rev `56a00585`, from `lake-manifest.json`): `exact?` on each of the eight statements in a scratch probe: it returned
`ClosureOperator.ext_isClosed` for the closed-points statement and closed none of the other seven (fixed
points, image, injectivity, `= id` iff ⊥, least fixed point, `c ⊥` least closed, the cover / atom subtype
equivalence). Grep of `Mathlib/Order` (case-insensitive) for `closed sublocale`, `closedSublocale`,
`closed nucleus`, `Nucleus.*sup`: no closed-nucleus definition located there; the grep did not cover the
rest of Mathlib.

Code search (GitHub, `-repo:timbrigham/ZeroParadox`), read at a fixed commit where marked:

| query | hits | `incomplete_results` | finding |
|---|---|---|---|
| `"fixedPoints (fun x => x ⊔" extension:lean` | 0 | false | |
| `"ClosureOperator" "⊔ a" mk' extension:lean` | 1 | false | chris-dare-dev/k3-spherical-twists, another closure (`satClosure`), snippet only |
| `closure operator join "∨ a" extension:agda` | 1 | false | unrelated |
| `closure "x ∨ a" agda extension:md` | 1 | false | fairflow/lax-logic-in-lean `docs/`, "closed `c_a(x) = x ∨ a`", snippet only |
| `Lemma closure join "sup" fixed Qed extension:v` | 286 | false | jwiegley/category-theory, read below |
| `"sup a" closure fixed points lemma extension:thy` | 24 | false | first page: topological closures and separation logic, none of this construction |
| `"closed nucleus" extension:lean` | 12 | false | four repositories, below |
| `"closed nucleus" agda extension:md` | 2 | false | ayberkt/formal-topology-in-UF, read below |
| `repo:zariuq/MeTTapedia ClosureOperator` | 26 | false | first page: other closures (relational, knowledge, Moore families), snippets only; uses `ClosureOperator.ext_isClosed` |
| `repo:agda/agda-categories closure` | 12 | false | relation closures only (`Relation.Binary.Construct.Closure`) |

Read whole at a fixed commit:

- **jwiegley/category-theory @ 1fe535f8, `Instance/Proset/Monad.v` (Coq).** `max_closure k`, the closure
  `n ↦ max k n` on `(ℕ, ≤)`, and `max_closed_iff`: its algebras are exactly the `n` with `k ≤ n`. That is the
  `ℕ` instance of `fixedPoints_joinMap` / `joinClosure_isClosed_iff`. The file cites Mac Lane, *CWM* 2nd ed.,
  § VI.1 p. 139 and § VI.2 p. 141, for "a monad in a partial order is a closure operation" and its algebras
  as the closed points; those pages were not read here.
- **ayberkt/formal-topology-in-UF @ ae404b68, `FormalTopology/ClosedNuclei.lagda.md` (cubical Agda).** The
  closed nucleus `ʻ U ’`, `V ↦ U ∨ V`, on a frame, with meet preservation, inflation and idempotence; and
  `ζ j = j ⊥` with `δ⊣ζ`: on `Patch′` (shown there equivalent to the patch frame, in a module assuming a
  spectral frame with a basis), the map sending `U` to its closed nucleus is left adjoint to evaluation at
  the frame's least element. That is the frame form of the motion-to-position direction (`joinMap_bot`), with more
  structure than this file assumes.
- **eigensoup/pftop @ 32729a8, `Math/Sublocales/OpenClosed.lean` (Lean).** `closedNucleus u : Nucleus L`,
  `x ↦ u ⊔ x` on a `Frame`, and its `coe_apply`; no fixed-point statement in the file.

Snippets only, not read at a commit: Bergschaf/Localic-Caratheodory-Extensions `Leroy/Sublocale.lean`
("the closed nucleus `x ↦ U ⊔ x`"); fairflow/lax-logic-in-lean `LaxLogic/Belief/Collapse.lean`,
`nucleus_eq_sup_bot`, stated in its snippet as every nucleus on a Boolean algebra being `x ↦ x ⊔ j ⊥`, and
`BooleanIso.lean`, `nucleusOrderIsoBot`; lefttosolve2/open-math-agents `statements/arxiv-2504.14475.lean`,
`closedNucleus`.

- **martinescardo/TypeTopology @ acb7c0bc, `source/Locales/Sublocale/Nucleus.lagda` (Agda; Tosun 2021,
  "Based on `ayberkt/formal-topology-in-UF`").** `closed-nucleus X U`, `- ↦ U ∨ -` on the frame of opens of
  a locale, with `∨-is-nucleus` (inflationary, idempotent, preserves binary meets); no fixed-point or up-set
  statement in the file.

Reservoir (local index, query `locale`): 0 hits.

theoremsearch: two informal phrasings (the join map as a closed nucleus with fixed points `↑a`; the closed
sublocale as the up-set of `a`) retrieved nucleus and sublocale definitions (Spitters, arXiv math/0703561,
Def. 11; Arrieta and Suarez, arXiv 2602.15583, § 2.2, writing `c(a) = ↑a` for the closed sublocale) and
no statement of the fixed-point set; one formal phrasing returned Mathlib `ClosureOperator.ext_isClosed` and
`ClosureOperator.setOf_isClosed_eq_range_closure` (a deprecated alias, at the pin, of
`setOfPred_isClosed_eq_range_closure`).

Status: every fact in § I, § II and § V is standard order theory; the formalized instances above predate
this file. What this file adds is the statement in the die's `Motion` vocabulary (§ III), the `ZPSemilattice`
form (§ IV), and the `snapNucleus` control. No novelty is claimed.
