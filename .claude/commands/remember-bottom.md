---
description: Re-orient on the three levels of "bottom" and the disambiguation rule (Zero Paradox)
---

You have (or may have) drifted on what "bottom" means. Re-orient now.

First, re-read the canonical sources for full context:
- `.claude-local/notes/bottom_three_levels_2026-06-30.md` (the distinction + naming status)
- memory `feedback_explicit_chart_nomenclature` (the standing rule: name the structure behind every ⊥)

**The three levels of "bottom" (descriptive — names are DEFERRED, do NOT present candidate labels as fixed terminology):**

1. **The structureless referent** — the one ⊥ itself: timeless / spaceless / descriptionless /
   measurementless / structureless / infinite. What every other bottom reduces to / is an interpretation
   *of*. One. (Working term only: "actual ⊥".)
2. **A specific structured instance** — a "face": `0 ∈ ℚ₂`, the Quine atom, the Kleisli initial object,
   the Hilbert zero-object seam, ε₀'s generation, the Markov attractor, etc. **Many.** The reading that they are one object is
   retired as ill-typed (object equality across categories does not typecheck and is not invariant under equivalence). Each is a real bottom *in its own domain*. (Working term: "a face" / "a
   bottom (instance)".)
3. **The family/collection** of all instances + the slot schema characterizing them — the metalevel object
   (`ZeroParadox/BottomCannotBe.lean` + the slot×construction matrix + the harvest catalog). A SET, **not
   itself a bottom** — it talks *about* bottoms. (Working term: "Bottom-Meta".)

**The honest relationships (keep these apart — this is the whole point):**
- Every instance is a **MEMBER** of the family — proved per domain. The *choice of criteria* is a design
  principle; membership against them is proved.
- The **correspondence half is formally realized**, differently per category (the three full positions
  are stated together in `floor_positions_full`): a zero object, initial and terminal, in `ModuleCat ℂ` (`fD_zero_isInitial`,
  `hilbert_bottom_isZero`); initial and not terminal in `KleisliCat PMF` (`fC_zero_isInitial`,
  `kleisli_bottom_not_terminal`); in `TopCat` terminal (it has one point; `padic_bottom_isTerminal`), not
  initial (`padic_bottom_not_initial`), and separately the limit of the ball tower (`floorConeIsLimit`).
  `mc1_correspondence` bundles the two `IsInitial` fields, the no-return field and the `TopCat` set
  equation; `floorConeIsLimit` sits outside it.
- What separates the instances is proved property by property (`seam_unique_among_named`, for the named
  bottoms, in a lattice with no top); object equality across categories does not typecheck and is not invariant under equivalence.
- The **cross-category IDENTITY half is RETIRED as ill-typed** (2026-07-15). `x = y` across distinct
  categories is not a well-formed proposition, so it was never a claim the framework held and it is not
  "unproved" — it is not statable. The only oneness is the shared *shape* (the diagonal fixed point),
  apophatic, never a formal identity.

**Do NOT say** the identity is "a modeling commitment," "offered," "one object we commit to," "partly
committed," or "not proved." All of those present an ill-typed non-claim as a proposition awaiting a
proof. This command previously carried exactly that framing and was corrected on 2026-07-19; if you find
it again anywhere, it is stale. Authoritative statement: `tools/process/naming-and-labels.md` § "MC-1 status convention"
(CLAUDE.md carries the rule as R-NAMING, which has no section of that name) and the
opening of `BOTTOMELEMENT.md`.

**The standing rule (this is why the command exists):** never reference "bottom" with the bare word when
the level is ambiguous. **Always say which level** — even using the descriptive form, since names are not
finalized. The bare word sliding between senses (especially "proved at the family level" vs "committed at
the referent level") is the long-standing source of confusion.

Naming is intentionally parked (standardizing three names at once was a headache); do not re-litigate names
unless Tim asks. Present the *distinction*, not fixed labels.

After re-reading, confirm re-orientation in 2–3 lines: state the three levels back briefly and that you
will disambiguate every "bottom" reference by level going forward. Then resume the work.
