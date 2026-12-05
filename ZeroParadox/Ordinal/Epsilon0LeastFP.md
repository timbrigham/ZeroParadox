# Least in which order, Veblen's Corollary 1 to Theorem 4, and three traps around the seed range

Argument, prior art and fences for `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`. The Lean file holds the
declarations, the Engineer's Take and the per-declaration glosses.

## What is confirmed, and what "least" means

Experiment G1 (T6 compute-the-invariant), independent of the MC-1 arc. ε₀ is the first step from ⊥ of
`Ordinal` in the fixed-point order: the **least fixed point** of `α ↦ ω^α`, `Ordinal.epsilon 0`, index
zero in the epsilon enumeration, Veblen coordinates (1,0). ⊥ of `Ordinal` is not itself a fixed point
(`bot_is_not_a_step`), so that order starts above it; "step" there means a stable landing (the first ⚠
below), not the order successor of ⊥ of `Ordinal`, which is `1` (the second ⚠ below). ε₀, that
first step in the fixed-point order, is also the **supremum** of the ω-tower (`epsilonZero_eq_iSup`); the two faces hold at once
(`epsilon0_min_eq_max`). `epsilon0_least_fixedpoint` proves the lower-bound half of the first face.

⚠ **"Minimum step" means a STABLE LANDING** — a fixed point of `α ↦ ω^α` — and in that sense ε₀ IS the
minimum distinct step above ⊥ of `Ordinal`. `nothing_between_is_a_step` makes it checkable: **no**
ordinal strictly under ε₀ is fixed by the operator, and `bot_is_not_a_step` says ⊥ of `Ordinal` is not
one either. The ordinals in
between — `ω`, `ω^ω`, … — are **stages of the ascent, not landings**: the operator fixes none of them,
so nothing stops there. That is also why `snapNucleus ⊥ = ε₀` (`ZeroParadox/Ordinal/SnapNucleus.lean`)
reaches it in one application — a closure operator's image *is* its fixed points, so the first landing
is the least one.

⚠ **What is NOT claimed is ORDER-adjacency** (`⊥ ⋖ ε₀`), and `epsilon0_least_fixedpoint` must not be
cited as if it proved a covering relation. Ordinals sit strictly between (`epsilonZero_tower_lt` with
`fundamentalSeq_strictMono`, `ZeroParadox/Ordinal/Gentzen.lean`); applied to `Ordinal`, `HasFirstStep`
is witnessed by `1`. Both readings are true and they are about **different orders**: least in the
FIXED-POINT order, not least in the ordinal order.

⚠ **And `epsilon0_least_fixedpoint` alone is only the lower-bound half.** `IsLeast {o | ω^o = o} ε₀`
needs membership too (`epsilon0_is_fixedpoint`); the bundled form is `epsilon0_min_eq_max`
(`ZeroParadox/Ordinal/Epsilon0MinMax.lean`). Cite that when the full `IsLeast` is wanted.

**Result: CONFIRMED.** `epsilon0_is_fixedpoint` (`ω ^ ε₀ = ε₀`) and `epsilon0_least_fixedpoint` (any `o`
with `ω^o = o` has `ε₀ ≤ o`) together pin ε₀ as the least fixed point. So the snap closure is minimal —
the framework's "snap at the minimum fixed-point closure" (Veblen-angle) as a two-line theorem. Both
reuse Mathlib (`omega0_opow_epsilon`, `epsilon_zero_le_of_omega0_opow_le`), cited not reproved.

## The rungs are the structure — the seed is not load-bearing

`nothing_between_is_a_step` says **no point strictly below ε₀ is a landing**. The seed-independence
theorems say the complementary thing: **every point at or below ε₀ reaches the SAME landing.**

**Provenance.** `ZeroParadox/Ordinal/Epsilon0MinMax.md` (**Tim, 2026-07-31**) already states the
implication `a ≤ nfp F 0 → nfp F a = nfp F 0`, describes the same route — ⚠ **though not identically:
that argument uses two `nfp_le_fp` applications with `nfp_fp`, where the proof here uses one plus
`epsilon0_least_fixedpoint`** — fences **normality** as load-bearing (*"the displayed implication is
false without it"*), and draws the same conclusion, *"⊥ is **a** seed, not a distinguished one"*,
claiming no novelty for it. **What the declarations add is only that the prose becomes checkable.**

## Prior art — the statement is CLASSICAL, seed-range and all

Veblen, *Continuous increasing functions of finite and transfinite ordinals*, Trans. Amer. Math. Soc. 9
(1908), read from source and filed in the project's paper library:

* **Corollary 1 to Theorem 4** (p. 284) has **two** clauses, labelled **(A)** and **(B)** here (the
  labels are editorial; Veblen's text has none): *"If `f'` is the first derived function of `f`, `f'(1)`
  is the least upper bound of `f(1), f[f(1)], ⋯`, and if `f'(x) < a < f'(x+1)`, then `f'(x+1)` is the
  least upper bound of `f(a), f[f(a)], ⋯`."* (A) is the first clause, (B) the second. **Veblen indexes
  from 1** (Corollary 4 to Theorem 4: *"ε(x) stands for the ε-number ε_{x-1}"*), so `1` is his least
  ordinal and `f'(1)` the first fixed point. At `f = ωˣ`,
  **clause (A) is `nfp (ω^·) 1 = ε₀`** — which is `nfp_seed_independent_below_epsilon0` at `1`.
  Clause (B) is the between-consecutive-rungs case.
* **Corollary 4 to Theorem 4**: *"The first derived function of ωˣ is the function ε"* — what licenses reading (A) at
  `f = ωˣ`.

⚠ **Veblen's "derived function" is `deriv`, NOT `nfp`.** They are different objects:
`nfp (ω^·) 1 = ε₀` while `Ordinal.epsilon 1 = ε₁`. Mathlib's bridge is `epsilon_eq_deriv`
(`Mathlib/SetTheory/Ordinal/Veblen.lean`); the corpus uses it, it is not the corpus's.

**Residual delta against Veblen: the seed `0`, and the strict interior `1 < a < ε₀`.** Veblen's indexing
starts at `1`, so `a = 0` is outside his range — Mathlib's `epsilon_zero_eq_nfp` is its home — and the
interior is routine monotone filling between (A) and (B).

Veblen credits these outward to **Cantor**, *Beiträge zur Begründung der transfiniten Mengenlehre*,
Math. Ann. 49 (1897) — footnotes on the corollary page: *"Cantor, loc. cit., § 20."* and *"Cantor,
theorems G and H, p. 245."* ⚠ **In those two footnotes the OCR renders `§` as a backslash and the dagger
markers as `t` / `I`** (other `§` on the page survive), so a literal pattern misses them. Grep loosely.

**Mathlib carries this statement shape twice** — `Ordinal.nfp_add_eq_mul_omega0` and
`Ordinal.nfp_mul_eq_opow_omega0` (`Mathlib/SetTheory/Ordinal/FixedPoint.lean`), same naming idiom and
same `le_antisymm` + `nfp_le_fp` route. ⚠ **Absent from the pin is the SEED-RANGED ω-power entry**
(searched 2026-08-07): `Ordinal.epsilon_zero_eq_nfp` (seed `0`) and `Ordinal.epsilon_succ_eq_nfp` (successor
seeds) both exist. At the current pin the latter is deprecated in favour of
`Ordinal.epsilon_add_one_eq_nfp`, `ε_(o + 1) = nfp (ω^·) (ε_o + 1)`. **So this closes a FORMALIZATION
gap in Mathlib, not a mathematical one** — the classical anchor is clause (A) of Corollary 1 to
Theorem 4 plus monotonicity, and the declaration is that in Lean.

Lemma locations: `FixedPoint.lean` supplies `nfp_le_fp` and `nfp_fp`; `isNormal_opow` is in
`Exponential.lean`; the ε₀ lemmas are in `Veblen.lean`.

## Why state it at all

`ε₀ = nfp (ω^·) ⊥` (`epsilon0_eq_nfp_bot`) is read across the corpus as *the snap seeded at the bottom*,
⊥ of `Ordinal`, and `ZeroParadox/Order/LeastFixedPoint.lean` calls that the genuine ascent μ, seed ⊥ of
`Ordinal` ≠ closure ε₀.
**That ascent is genuine.** What the declarations add is that **within `[0, ε₀]` the seed carries no
information**: seeding at `1`, at `ω`, at `ω^ω` gives the same ε₀.

**The general fact is that `nfp (ω^·) a` is the least ε-number `≥ a`**, and that statement is complete
on its own. It is Lemma 2.1 of M. Aschenbrenner, L. van den Dries and J. van der Hoeven, *The surreal
numbers as a universal H-field*, arXiv:1512.02267v3 (2016), § 2, "Remarks on ε-numbers", whose proof
takes `sup_n α_n` with `α_0 = α` and `α_(n+1) = ω^(α_n)` (read in the arXiv HTML rendering, 2026-11-30;
cited, not claimed). Below ε₀ it is constantly ε₀; `Ordinal.epsilon_add_one_eq_nfp` gives
`nfp (ω^·) (ε₀ + 1) = ε₁`.

⚠ **Three traps around that statement, all mathematical:**

* **No ε-number can test it.** Every ε-number is a fixed point, so `nfp (ω^·) ε₁ = ε₁` and likewise at
  every rung — the whole family is blind to the difference between the general fact and *"above ε₀ the
  seed does all the work"*, which is false. Test above ε₀ with a **non**-fixed point such as `succ ε₀`.
* **The intervals between rungs do not cover the seeds.** The intervals `(ε_o, ε_(o+1)]`
  (`successor_cell_eq_Ioc`) miss the first cell `[0, ε₀]` (`first_cell_eq_Iic`; index 0 is neither a
  successor nor a limit, `Order.not_isSuccLimit_bot`) and every **limit**-index ε-number, e.g. `ε_ω`,
  which lies in no such interval (`Ordinal.veblen_right_strictMono`). The cells, as fibres of the landing
  map, do partition the seeds: every landing is some `ε_o` with a unique index (`Ordinal.veblen_injective`;
  the `example` after `limit_cell_eq_singleton` in `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`). For any
  normal map the landings are the values of its derivative, itself normal (`Ordinal.mem_range_deriv`,
  `Ordinal.isNormal_deriv`).
* **Normality is essential**: the implication fails for a non-normal operator.

`Reading:` **INVARIANT** (conjectural) — the framework reads this as the ratified **"iterative bottoms"**
picture: the rungs of the succession are bottoms *relative to their iteration*, **never ⊥ of
`Ordinal`**, and ⊥ of `Ordinal` sits at the low end of `[0, ε₀]` without being distinguished
within it. The same **shape** is a
theorem in another carrier, `every_node_is_a_floor` (`ZeroParadox/Valuation/LocalFloor.lean`).

⚠ **SHAPE, never instance-of.** Different carriers, different mechanisms — self-similarity there, the
absence of fixed points strictly below ε₀ here — and the two theorems conclude **different
propositions**. `ℕ → Fin 2` is not `Ordinal`; only the moral is shared.

⚠ **`ε₀ ≠ ⊥` in `Ordinal` is untouched bedrock** (`epsilon0_ne_bot`), and the ratified vocabulary
exists precisely because the rungs are **not** ⊥ of `Ordinal`. **Nothing here identifies any rung
with ⊥ of `Ordinal`**; a rung is ⊥ of its own up-set `Set.Ici rung`, which is a different carrier.

⚠ **"Iterative bottom" is the ratified term for the ITERATION sense.** Do not substitute "local bottom"
*there* — that phrase is taken for the per-domain MC-1 family
(`ZeroParadox/Category/GlobalZero.lean`). (`ZeroParadox/Valuation/LocalFloor.lean` uses it for a third,
subtree-local sense; that is that file's own usage and not what the iteration rule governs.)

## The step axis: prior art (2026-12-04)

The step axis varies the base `b` of the iterated map `b ^ ·` with the seed mostly held at 0, ⊥ of
`Ordinal`; the seed axis (`first_cell_eq_Iic`) holds the map `ω ^ ·` fixed and varies the seed.

Declarations: `nfp_natOpow_eq_omega0`, `epsilon0_le_nfp_opow_of_omega0_le`,
`nfp_opow_eq_omega0_or_epsilon0_le`, `nfp_opow_eq_omega0_iff`, `nfp_opow_eq_epsilon0`,
`epsilon0_lt_nfp_opow_of_epsilon0_le`, `lt_nfp_opow_of_one_lt`, `nfp_opow_eq_epsilon0_of_seed_le`,
`nfp_epsilon_opow_eq_epsilon_succ`.

* **Standard name.** For `1 < b`, `nfp (b ^ ·) 0`, the limit of `0, 1, b, b ^ b, …` from the seed 0,
  ⊥ of `Ordinal`, is the tetration `b↑↑ω` (Bancerek, below, Def. 4, p. 251: the tower starts at 1, the
  `nfp` iterates at 0, and the two have one supremum). At base 1 the two readings also agree:
  `nfp (1 ^ ·) 0 = 1` (the CONTROL `example` for `epsilon0_le_nfp_opow_of_omega0_le`) and `1↑↑ω = 1`
  (his (17), p. 251). Base 0 is where they part: the iterates from 0 alternate `0, 1, 0, 1, …`, and
  their supremum, the `nfp`, is 1 (elaborated in a scratch probe on 2026-12-04, not a corpus
  `example`), while Bancerek's tower alternates between 1 and 0 ((20), p. 251) and his ω-stage is
  `lim` of that sequence (Def. 4 (v)), not its supremum.
* **Bancerek.** G. Bancerek, "Epsilon Numbers and Cantor Normal Form", *Formalized Mathematics* 17(4)
  (2009), 249–256, DOI 10.2478/v10037-009-0032-8, Mizar MML `ORDINAL5`, read. (40), p. 253: for every
  epsilon number `e`, the first epsilon number greater than `e` is `e↑↑ω`. Def. 7, pp. 253–254, indexes
  the epsilon numbers as Mathlib's `Ordinal.epsilon` does, and (42), p. 254, is `ε_(succ α) = ε_α↑↑ω`.
  `nfp_epsilon_opow_eq_epsilon_succ` is (42) at the seed 0, carried to every seed at or below
  `ε_(o+1)`; at `o = 0` the base ε₀ lands at ε₁ (the `example` after it), and from the seed
  `succ ε_(o+1)` the base `ε_o` does not land at `ε_(o+1)` (CONTROL `example`). (29), p. 252: `n↑↑ω = ω` for
  every natural `n > 1`, which is `nfp_natOpow_eq_omega0` at the seed 0, formal prior art in the Mizar
  library; the in-library neighbour at the Mathlib pin is `Ordinal.opow_omega0`
  (`1 < a → a < ω → a ^ ω = ω`, `Mathlib/SetTheory/Ordinal/Principal.lean`). (26), p. 252: `1 < α`
  and `1 < β` give `α < α↑↑β`.
* **Bournez and Guilmant.** O. Bournez and Q. Guilmant, "Surreal fields stable under exponential and
  logarithmic functions", arXiv:2201.08199v1, read. Definition 1.7, p. 5, defines the canonical
  sequence of an epsilon number. Inside it the paper asserts, without proof ("we can write"), that
  `ε_α` for a successor `α` is the supremum of `ε_(α−1), ε_(α−1)^ε_(α−1), …`, and `ε₀` the supremum
  of `ω, ω^ω, …`, over an enumeration of the epsilon numbers it presupposes ("Recall that there is
  some enumeration"). That sequence is the iterates of `ε_(α−1) ^ ·` from the seed 1, after the seed
  itself, so the asserted identity is `nfp_epsilon_opow_eq_epsilon_succ` at the seed 1, inside its
  seed range.
* **The range `ω ≤ b < ε₀`** landing exactly at ε₀ (`nfp_opow_eq_epsilon0`, and from every seed at or
  below ε₀, `nfp_opow_eq_epsilon0_of_seed_le`): no classical statement retrieved. Leads, not
  retrieved: Wikipedia's "Epsilon number" page and Hessenberg 1906 (*Grundbegriffe der Mengenlehre*).
* **Mathlib at the pin.** The base-ω forms are `Ordinal.epsilon_zero_eq_nfp` and
  `Ordinal.epsilon_add_one_eq_nfp`. The general-operation neighbours are in
  `Mathlib/SetTheory/Ordinal/Principal.lean`, stated for an arbitrary operation `op`:
  `Ordinal.nfp_le_of_isPrincipal` (`a < o → IsPrincipal op o → nfp (op a) a ≤ o`) and
  `Ordinal.op_eq_self_of_isPrincipal` (`op a o = o` when `a < o`, `op a` is normal, and `o` is
  `op`-principal and a successor limit). At `op = (· ^ ·)` the first gives an UPPER BOUND, `nfp (b ^ ·) b ≤ o`
  for every exponentially principal `o` above `b`, and the second `b ^ o = o` when that `o` is also a
  successor limit and `b ^ ·` is normal; with `Ordinal.isPrincipal_opow_omega0` that is
  `nfp (b ^ ·) b ≤ ω` for `b < ω` (elaborated in a scratch probe, 2026-12-04). The premise is missing
  at ε₀: the file's TODO, "Prove that the exponential principal ordinals are `0`, `1`, `2`, `ω`, or
  `ε_ x`", is open at the pin. So the library gives an upper bound behind a premise it does not
  supply, and the exact landing (`nfp_opow_eq_epsilon0`, `nfp_epsilon_opow_eq_epsilon_succ`) is the
  corpus's theorem. Not located as of 2026-12-04: an `nfp` EQUALITY for a general base `b ^ ·`
  (where the iteration lands), a lemma `b ^ ε = ε` for a general base, and a proof that an epsilon
  number is exponentially principal; searched as follows: grep of the whole pinned Mathlib for `^ ε_`,
  `^ ε₀` and `^ epsilon` (one hit, `Ordinal.omega0_opow_epsilon`, base ω); for `nfp` in
  `Veblen.lean`, `Exponential.lean` and `Principal.lean` of `Mathlib/SetTheory/Ordinal/` (base-ω and
  Veblen-family equalities, and the general-operation bound above); for `IsPrincipal (· ^ ·)` and
  `IsPrincipal (fun` across the whole pinned Mathlib (hits: `Ordinal.isPrincipal_opow_omega0` at ω,
  in `Principal.lean`; `Ordinal.isPrincipal_opow_omega` at `ω_ o`, `Ordinal.isPrincipal_opow_ord` and
  `Ordinal.IsInitial.isPrincipal_opow`, in `Mathlib/SetTheory/Cardinal/Ordinal.lean`; none at an
  epsilon number); `exact?` at the pin on `b < nfp (b ^ ·) 0` for `1 < b` and on
  `nfp (ε₀ ^ ·) 0 = ε_1`, both no result; GitHub code search
  `nfp epsilon opow "epsilon_add_one_eq_nfp" language:Lean` (6 results, `incomplete_results: false`,
  all copies of Mathlib's `Veblen.lean`) and `"opow_epsilon" "Order.succ" nfp language:Lean` outside
  Mathlib (0).
* `lt_nfp_opow_of_one_lt`: for every base `1 < b` and every seed `a`, `b < nfp (b ^ ·) a`; at the seed
  0 it is Bancerek's (26) at `β = ω`. The proof of `nfp_opow_eq_epsilon0_of_seed_le` is the seed
  argument of `nfp_seed_independent_below_epsilon0` at base `b`. Neither is claimed as new
  mathematics.

## The closed form for every base `b ≥ ω` (2026-12-04)

Declarations: `opow_le_of_omega0_opow_eq`, `nfp_opow_eq_nfp_omega0_opow_succ`,
`nfp_opow_zero_eq_nfp_omega0_opow_succ`, `nfp_opow_one_eq_nfp_omega0_opow_succ`,
`isLeast_nfp_opow_zero`, with anonymous `example`s for the bases ω and ε₀, the agreement with
`band_opow`, and two CONTROLs.

For every ordinal base `b ≥ ω`, the step `b ^ ·` lands at `nfp (ω ^ ·) (succ b)` from every seed at
or below that target; from the seed 0, ⊥ of `Ordinal`, that landing is the least epsilon number
strictly above `b` (`isLeast_nfp_opow_zero`). No band index is needed: at `ω ≤ b < ε₀` the target is
ε₀ (`nfp_seed_independent_below_epsilon0` at `succ b`), which is `nfp_opow_eq_epsilon0`; at
`ε_o ≤ b < ε_(o+1)` it is `ε_(o+1)` (the `example` built from `band_opow`); at an epsilon-number base
`b = ε_o` it is `ε_(o+1)` by Mathlib's `Ordinal.epsilon_add_one_eq_nfp`, which is
`nfp_epsilon_opow_eq_epsilon_succ`. The CONTROLs: the non-strict form fails at the base ε₀, where the
least fixed point of `ω ^ ·` at or above ε₀ is ε₀ itself and the step `ε₀ ^ ·` overshoots it; and
`ω ≤ b` is needed, since the base 2 lands at ω (`nfp_natOpow_eq_omega0`), which `ω ^ ·` does not fix.

**Prior art.** Veblen 1908 (cited above), Corollary 5 to Theorem 4, p. 284, read on the page image of
the filed PDF: *"The first derived function of α^x (α > ω) is the function f, where f(x) stands for
the ε-number ε_{β+(x−1)} if ε_β is the first ε-number larger than α."* It is stated without proof.
Veblen indexes from 1, so `f(1) = ε_β` is the first fixed point of `α^x`, and his Corollary 1,
clause (A), read at the function `α^x`, makes that fixed point the least upper bound of
`α^1, α^(α^1), ⋯`, the climb from the seed 1. So
`nfp_opow_one_eq_nfp_omega0_opow_succ` is Corollary 5 at `x = 1`, with ε_β written as
`nfp (ω ^ ·) (succ b)`. The corpus adds the base `b = ω` (Veblen's hypothesis is strict; that base is
his Corollary 4) and every seed up to the target, the seed 0 included. Corollary 5's values at
`x > 1` are not stated in this file. Mathlib's base-ω forms at the pin are `Ordinal.epsilon_zero_eq_nfp`
and `Ordinal.epsilon_add_one_eq_nfp`; the closed form puts every base `b ≥ ω` on the right side of
the latter. Not located as of 2026-12-04, an `nfp` equality for a general base `b ^ ·` in a Lean
library, searched as follows: LeanExplore, one natural-language query (hits: Mathlib's
`Ordinal.epsilon_succ_eq_nfp`, `Ordinal.nfp_mul_eq_opow_omega0` and base-ω neighbours); theoremsearch,
one phrasing with `formality: "both"` (all six hits Mathlib base-ω lemmas); GitHub code search
`nfp opow epsilon language:Lean` (32 results, `incomplete_results: false`; the 20 on the first page
are copies of Mathlib's or Lean 3 mathlib's `Veblen.lean` and `Principal.lean`) and
`nfp opow "Order.succ" epsilon language:Lean` (0). The step-axis search above covers the same gap
at the pin. Not claimed as new mathematics.

## The first cell from the inside: additive principality, the tail, the edge

Declarations: `eps0_isPrincipal_add`, `add_eps0`, `tailIso`, `tail_type`, `isPrincipal_add_edge`,
`eps0_no_cover_below`, `eps0_edge`, with anonymous `example`s for the ω caveats, the controls (ω·2,
ω + 1) and the exponential closure.

**Fence: these do not single out ε₀.** `tailIso` and `tail_type` are stated for every additively
principal ordinal, and `isPrincipal_add_edge` for every additively principal ordinal above 1; the file instantiates each at ω as well as at ε₀. What
separates ε₀ from ω in this subsection is only the exponential closure `a < ε₀ → ω ^ a < ε₀`, which ω
fails at `a = 1`. ε₀ ≠ 0 and ε₀ ≠ ⊥ of `Ordinal` (`epsilon0_ne_zero`, `epsilon0_ne_bot`) are untouched.

**Prior art, searched 2026-11-29.** Everything except the tail isomorphism is library material:

* Mathlib pin, `Mathlib/SetTheory/Ordinal/Principal.lean`: `isPrincipal_add_omega0_opow`,
  `IsPrincipal.add_eq_right`, `isPrincipal_add_iff_add_left_eq_self` (absorption characterizes
  additive principality), `add_omega0_opow`, `isSuccLimit_of_isPrincipal_add`, `isPrincipal_add_omega0`.
  `Mathlib/SetTheory/Ordinal/FixedPoint.lean`: `apply_lt_nfp`, which with `epsilon_zero_eq_nfp`
  (`Veblen.lean`) is the exponential closure. `Order.covBy_succ` is the cover above. The named
  declarations here are one-line specializations. The corpus also carries additive principality as local
  `have`s (ε₀'s in `repr_lt_epsilon0`, `ZeroParadox/Ordinal/PricedInterface.lean`; ε of `succ o`'s in
  `epsilon_add_one_add_epsilon_succ` here), and ε₀'s limit status as anonymous `example`s
  (`ZeroParadox/Order/SnapCannotBe.lean`, `ZeroParadox/Information/Dial.lean`).
* Rocq, `rocq-community/hydra-battles` at `ed8e6048018a61b4fe6d7d6f96daf0d63da2eba8`,
  `theories/ordinals/Schutte/AP.v` (read): `AP` is DEFINED by absorption, `zero < α ∧ ∀ β < α, β + α = α`;
  `epsilon0_AP`, `phi0_lt_epsilon0` (the exponential closure), `is_limit_phi0`, `AP_omega`.
* Isabelle AFP `thys/Ordinal/OrdinalOmega.thy` (mirror-afp-devel) has an "Additive principal ordinals"
  subsection (located by code search, not read past the hit). Agda: `hyperpolymath/ordinal-notation`
  mentions additive principality for Brouwer trees (hits read at the fragment level only).
* The tail isomorphism `Iio o ≃o Ico a o` for additively principal `o`: not located as of 2026-11-29,
  searched as follows: pinned Mathlib grep of `Mathlib/SetTheory/Ordinal/` and `Mathlib/Order/` for
  `≃o` with `Ico`/`Ici`; `exact?` against `import Mathlib` on the order-type statement and on `Nonempty (Iio o ≃o Ico a o)` (both: could not close; `exact?` also fails on the one-step forms of `eps0_no_cover_below` and the exponential closure, which need the composition shown in the file); GitHub code search
  `"IsPrincipal" "Ico" "≃o" language:Lean` (4 results, `incomplete_results: false`, none relevant),
  `"isPrincipal_add" "Ico" language:Lean` (1, unrelated), `repo:zariuq/MeTTapedia IsPrincipal` (9, all
  frame/typing `IsPrincipal`, unrelated); theoremsearch, three phrasings (one `formality: "formal"`):
  the formal hits were Mathlib's `isPrincipal_add_iff_add_left_eq_self` and `isPrincipal_add_omega0_opow`;
  the informal hits included the classical "indecomposable ordinal" facts (e.g. arXiv 2507.22476,
  Proposition 12) but no statement of the final-segment order type. It is the classical fact that a
  final segment of an additively indecomposable ordinal has that ordinal's order type, here in Lean by
  `x ↦ a + x`, the same route as `cellIso`. Its arithmetic form is "right indecomposability", M. S.
  Kurilić, arXiv:2401.00550, Fact 2.4 (b) (read): for a limit ordinal α, "β + γ = α ∧ γ > 0 ⇒ γ = α",
  listed there as equivalent to (c) "β + α = α, for each β < α".
