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
  least upper bound of `f(a), f[f(a)], ⋯`."* (A) is the first clause, (B) the second. **Veblen's
  indexing in Corollaries 1, 2, 4 and 5 to Theorem 4 starts at 1** (p. 284; Corollary 4: *"ε(x) stands
  for the ε-number ε_{x-1}"*), so `f'(1)` is the first fixed point. At `f = ωˣ`,
  **clause (A) is `nfp (ω^·) 1 = ε₀`** — which is `nfp_seed_independent_below_epsilon0` at `1`.
  Clause (B) is the between-consecutive-rungs case.
* **Corollary 4 to Theorem 4**: *"The first derived function of ωˣ is the function ε"* — what licenses reading (A) at
  `f = ωˣ`.

⚠ **Veblen's "derived function" is `deriv`, NOT `nfp`.** They are different objects:
`nfp (ω^·) 1 = ε₀` while `Ordinal.epsilon 1 = ε₁`. Mathlib's bridge is `epsilon_eq_deriv`
(`Mathlib/SetTheory/Ordinal/Veblen.lean`); the corpus uses it, it is not the corpus's.

**Residual delta against Veblen: the seed `0`, and the strict interior `1 < a < ε₀`.** Veblen's indexing
starts at `1`, so `a = 0` is outside his range — Mathlib's `epsilon_zero_eq_nfp` is its home — and the
interior is routine monotone filling between (A) and (B). The seed 0 is stated formally in Rocq: Gaia
(formal neighbours below) has `epsilon_fam_pr2'` (`sset14.v` line 135), the first epsilon number as
`epsilon_fct` of the seed 0. As a direct statement in Rocq, Gaia gives the interior at the single seed
`succ ω`, `epsilon_fam_pr2''` (line 140); its `epsilon_fam_pr2` (line 129) is the seed 1, Veblen's
own clause (A), and its `epsilon_fam_pr3` (line 152), every seed in `(ε_o, ε_(o+1)]` landing at
`ε_(o+1)`, covers the cells above ε₀, not the interior. The whole interior follows in Gaia, in the
landing form, from two lemmas (composed by reading, not elaborated): `epsilon_fct_pr0` (lines 85 to 87),
that `epsilon_fct x` is the least fixed point of `ω ^ ·` at or above `x`, bounds `epsilon_fct x` above
by `epsilon_fct 1` for every seed `x` at or below `epsilon_fct 1`, and `epsilon_fct_pr3` (line 106),
that `epsilon_fct 1` is an epsilon number at or below every epsilon number, bounds it below, since
`epsilon_fct x` is itself an epsilon number by the first. In Mizar
the whole interior is stated directly, Bancerek (cited
below), p. 253: (35) at α = 0, with (36) naming the first ε greater than 0 as ω↑↑ω, says that the first
ε greater than β is the first ε greater than 0 for every β with 0 < β < the first ε greater than 0;
(34) says the first ε greater than α is monotone in α. That is the leastness form, "the first ε greater
than α" being defined in Def. 6 as the least epsilon number above α, not the landing of an iteration.

Veblen credits Corollaries 4 and 5 outward to **Cantor**, *Beiträge zur Begründung der transfiniten
Mengenlehre*, Math. Ann. 49 (1897), in footnotes on the corollary page: *"Cantor, loc. cit., § 20."* on
Corollary 4 and *"Cantor, theorems G and H, p. 245."* on Corollary 5. Corollary 1 carries no Cantor
footnote. ⚠ **In those two footnotes the OCR renders `§` as a backslash and the dagger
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
on its own. Lemma 2.1 of M. Aschenbrenner, L. van den Dries and J. van der Hoeven, *The surreal
numbers as a universal H-field*, arXiv:1512.02267v3 (2016), § 2, "Remarks on ε-numbers", states that
for every α there is a least ε-number `≥ α`; its proof identifies that ε-number as `sup_n α_n` with
`α_0 = α` and `α_(n+1) = ω^(α_n)`, which is `nfp (ω^·) α` (read in the arXiv HTML rendering, 2026-11-30
and 2026-12-04; cited, not claimed). Its classical form, for the countable ordinals (Cantor's first and
second number classes), is Cantor 1897 (cited above), § 20, Theorems A to D, pp. 242–243: A, for `γ` of the first or second number class that is not a root of `ω^ξ = ξ`, the limit
`E(γ)` of `γ₁ = ω^γ`, `γ₂ = ω^(γ₁)`, … is an ε-number (at such `γ`, `E(γ)` is `nfp (ω^·) γ`); B,
`ε₀ = E(1)` is the least ε-number; C, if `ε' < γ < ε''` with `ε''` the next ε-number after `ε'`, then
`E(γ) = ε''`; D, `E(ε' + 1)` is the next ε-number after `ε'`. A to D state neither the seed 0 nor
that `E(γ) = ε₀` for `1 < γ < ε₀`. Below ε₀ the landing is constantly ε₀; `Ordinal.epsilon_add_one_eq_nfp` gives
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

## The step axis: prior art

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
  `lim` of that sequence (Def. 4 (v)), the Mizar limit; his (6) states that a non-decreasing sequence
  has its union, the supremum, as its `lim`, and this sequence is not non-decreasing, so (6) does not
  apply to it.
* **Bancerek.** G. Bancerek, "Epsilon Numbers and Cantor Normal Form", *Formalized Mathematics* 17(4)
  (2009), 249–256, DOI 10.2478/v10037-009-0032-8, Mizar MML `ORDINAL5`, read. (40), p. 253: for every
  epsilon number `e`, the first epsilon number greater than `e` is `e↑↑ω`. Def. 7, pp. 253–254, indexes
  the epsilon numbers as Mathlib's `Ordinal.epsilon` does, and (42), p. 254, is `ε_(succ α) = ε_α↑↑ω`.
  `nfp_epsilon_opow_eq_epsilon_succ` is (42) at the seed 0, carried to every seed at or below
  `ε_(o+1)`; at `o = 0` the base ε₀ lands at ε₁ (the `example` after it), and from the seed
  `succ ε_(o+1)` the base `ε_o` does not land at `ε_(o+1)` (CONTROL `example`). (29), p. 252: `n↑↑ω = ω` for
  every natural `n > 1`, which is `nfp_natOpow_eq_omega0` at the seed 0, formal prior art in the Mizar
  library (classically, the second sentence of Veblen's Corollary 5, quoted in the closed-form section
  below); the in-library neighbour at the Mathlib pin is `Ordinal.opow_omega0`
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
  below ε₀, `nfp_opow_eq_epsilon0_of_seed_le`): classical, Cantor 1897, Theorems G and H, with
  Veblen's Corollaries 4 (the base ω) and 5 (`ω < b`); formally, Gaia's `least_critical_pow` at the
  seed 0; see the closed-form section below.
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
  `ε_ x`", is open at the pin. So at the pin the library gives an upper bound behind a premise it
  does not supply, and the exact landing (`nfp_opow_eq_epsilon0`, `nfp_epsilon_opow_eq_epsilon_succ`)
  is proved in Lean in the corpus; its classical owner is Cantor's G and H (closed-form section below).
  Upstream, after the pin, Mathlib PR #43633 (merged by Bors, 2026-10-17) removes that TODO and adds,
  among other declarations, `Ordinal.omega0_lt_and_isPrincipal_opow_iff` (`ω < o ∧ IsPrincipal (· ^ ·) o ↔ ω ^ o = o`) and
  `Ordinal.isPrincipal_opow_iff_zero_or_two_or_omega0_or_omega0_opow_eq` in `Principal.lean`, and
  `Ordinal.isPrincipal_opow_epsilon` and `Ordinal.isPrincipal_opow_iff_zero_or_two_or_omega0_or_epsilon`
  in `Veblen.lean`; the PR notes that the TODO's `1` was wrong. On current Mathlib, G's power clause,
  `b ^ ε = ε` for every epsilon number ε and base `1 < b < ε`, follows by the composition stated at the
  end of the subsection on Cantor's G and H below, which uses three other declarations added by the same
  PR (composed by reading, not elaborated, since current Mathlib is past the pin).
  Not located at the Mathlib pin as of 2026-12-04: an `nfp` EQUALITY for a general
  base `b ^ ·` (where the iteration lands), a lemma `b ^ ε = ε` for a general base, and a proof that
  a general epsilon number is exponentially principal; searched as follows: grep of the whole pinned Mathlib for `^ ε_`,
  `^ ε₀` and `^ epsilon` (one hit, `Ordinal.omega0_opow_epsilon`, base ω); for `nfp` in
  `Veblen.lean`, `Exponential.lean` and `Principal.lean` of `Mathlib/SetTheory/Ordinal/` (base-ω and
  Veblen-family equalities, and the general-operation bound above); for `IsPrincipal (· ^ ·)` and
  `IsPrincipal (fun` across the whole pinned Mathlib (the declarations found:
  `Ordinal.isPrincipal_opow_omega0` at ω, in `Principal.lean`; `Ordinal.isPrincipal_opow_omega` at
  `ω_ o`, `Ordinal.isPrincipal_opow_ord` and `Ordinal.IsInitial.isPrincipal_opow`, in
  `Mathlib/SetTheory/Cardinal/Ordinal.lean`, all at initial ordinals, which for `ω_ o` with `o ≥ 1`
  are epsilon numbers; none at a general epsilon number); `exact?` at the pin on `b < nfp (b ^ ·) 0` for `1 < b` and on
  `nfp (ε₀ ^ ·) 0 = ε_1`, both no result; GitHub code search
  `nfp epsilon opow "epsilon_add_one_eq_nfp" language:Lean` (6 results, `incomplete_results: false`,
  all copies of Mathlib's `Veblen.lean`) and `"opow_epsilon" "Order.succ" nfp language:Lean` outside
  Mathlib (0). Outside the Mathlib pin: classically, Cantor's Theorem G states `α ^ ε = ε` for every
  `α < ε` of his first or second number class, which read literally fails at `α = 1` (`1 ^ ε = 1`)
  and holds for `2 ≤ α` (G's power clause also fails at the ordinal 0 of Mathlib's `Ordinal`, where
  `0 ^ ε = 0`); formally, Gaia's `ord_epsilon_p9` states it with
  `2 ≤ a`, and `ly_pow_lt` in koteitan/googology-lean proves that an epsilon number is closed under
  exponentiation, at universe 0. All three are in the closed-form section below.
* `lt_nfp_opow_of_one_lt`: for every base `1 < b` and every seed `a`, `b < nfp (b ^ ·) a`; at the seed
  0 it is Bancerek's (26) at `β = ω`. The proof of `nfp_opow_eq_epsilon0_of_seed_le` is the seed
  argument of `nfp_seed_independent_below_epsilon0` at base `b`. Neither is claimed as new
  mathematics.

## The closed form for every base `b ≥ ω`

Declarations: `opow_le_of_omega0_opow_eq`, `nfp_opow_eq_nfp_omega0_opow_succ`,
`nfp_opow_zero_eq_nfp_omega0_opow_succ`, `nfp_opow_one_eq_nfp_omega0_opow_succ`,
`isLeast_nfp_opow_zero`, with anonymous `example`s for the bases ω and ε₀, the agreement with
`band_opow`, and two CONTROLs.

For every ordinal base `b ≥ ω`, the step `b ^ ·` lands at `nfp (ω ^ ·) (succ b)` from every seed at
or below that target; from the seed 0, ⊥ of `Ordinal`, that landing is the least epsilon number
strictly above `b` (`isLeast_nfp_opow_zero`), the object Bancerek defines as "the first ε greater than α" at `α = b`
(Def. 6, p. 253, of the paper cited above). No band index is needed: at `ω ≤ b < ε₀` the target is ε₀
(`nfp_seed_independent_below_epsilon0` at `succ b`), so with the closed form this is
`nfp_opow_eq_epsilon0`; at `ε_o ≤ b < ε_(o+1)` it is `ε_(o+1)` (the `example` built from
`band_opow`); at an epsilon-number base `b = ε_o` it is `ε_(o+1)` by Mathlib's
`Ordinal.epsilon_add_one_eq_nfp`, so with the closed form this agrees with
`nfp_epsilon_opow_eq_epsilon_succ`. The CONTROLs: the non-strict form fails at the base ε₀, where the
least fixed point of `ω ^ ·` at or above ε₀ is ε₀ itself and the step `ε₀ ^ ·` overshoots it; and
`ω ≤ b` is needed, since the base 2 lands at ω (`nfp_natOpow_eq_omega0`), which `ω ^ ·` does not fix.

**Prior art: Cantor.** The classical owner, with proofs, is G. Cantor, "Beiträge zur Begründung der
transfiniten Mengenlehre (Zweiter Artikel)", *Math. Ann.* 49 (1897), § 20, Theorems G and H,
pp. 245–246, read on the page images of the filed scan. G: *"Ist ε irgend eine ε-Zahl und α eine
beliebige Zahl der ersten oder zweiten Zahlenclasse, die kleiner ist als ε: α < ε, so genügt ε den
drei Gleichungen: α + ε = ε, αε = ε, α^ε = ε."* (our translation: if ε is any ε-number and α any
number of the first or second number class smaller than ε, then ε satisfies the three equations
α + ε = ε, αε = ε, α^ε = ε). H: *"Ist α irgend eine Zahl der zweiten Zahlenclasse, so hat die
Gleichung α^ξ = ξ keine anderen Wurzeln als die ε-Zahlen, welche grösser sind als α."* (our
translation: if α is any number of the second number class, the equation α^ξ = ξ has no roots other
than the ε-numbers greater than α). G's third equation is `opow_le_of_omega0_opow_eq`, stated in Lean
as the inequality `c ^ e ≤ e` for every `c < e`: the equation fails at `c = 0` and `c = 1`, the
inequality holds there too, and it is the form the `≤` half consumes. H is the content of the
`≥` half: the landing point `x` of `b ^ ·` lies above `b` and has `ω ^ x ≤ b ^ x = x`, so it lies at
or above the least epsilon number above `b`. `opow_eq_self_iff_omega0_opow_eq_self_and_lt`
(subsection below) is G and H together for every ordinal base `b` with `ω ≤ b`, extending Cantor's
statement for bases of his second number class to every such base, countable or not (G's power clause
alone needs only `1 < b`); with the `nfp` landing at the least
fixed point at or above its seed, G and H give the closed form.

**Prior art: Veblen.** Veblen 1908 (cited above), Corollary 5 to Theorem 4, p. 284, read on the page
image of the filed PDF: *"The first derived function of α^x (α > ω) is the function f, where f(x)
stands for the ε-number ε_{β+(x−1)} if ε_β is the first ε-number larger than α. The first derived
function of nˣ (n finite) is the function φ, where φ(1) = ω and φ(x) = ε_{x−2} when 1 < x."* Veblen
gives no proof there; his footnote at the end of that corollary reads *"Cantor, theorems G and H,
p. 245."*, the two theorems above. Veblen indexes from 1, so `f(1) = ε_β` is the first fixed point
of `α^x`, and the first clause of his Corollary 1 (labelled (A) above; the label is editorial), read
at the function `α^x`, makes that fixed point the least upper bound of `α^1, α^(α^1), ⋯`, the climb
from the seed 1. So `nfp_opow_one_eq_nfp_omega0_opow_succ` is Corollary 5 at `x = 1`, with ε_β
written as `nfp (ω ^ ·) (succ b)`. Corollary 5's hypothesis is strict; Veblen states the base ω
separately, as his Corollary 4. Corollary 5's values at `x > 1` are not claimed here. Its second
sentence, read for `n ≥ 2` (the only finite bases for which `nˣ` is increasing: on Veblen's arguments,
whose indexing in Corollaries 1, 2 and 5 to Theorem 4 starts at 1, the maps `0ˣ` and `1ˣ` are
constant) with the same clause of Corollary 1, gives
`nfp (n ^ ·) 1 = ω`, which is `nfp_natOpow_eq_omega0` at the seed 1 and the classical side of the
CONTROL above that the base 2 lands at ω.

**What the corpus adds** is two Lean theorems over Mathlib's `nfp`, for every base `b ≥ ω`:
`nfp_opow_eq_nfp_omega0_opow_succ`, the landing from every seed up to the target, which states
`nfp (b ^ ·) a = nfp (ω ^ ·) (succ b)` for every seed `a ≤ nfp (ω ^ ·) (succ b)`; and
`isLeast_nfp_opow_zero`, the `IsLeast` form, which states that `nfp (b ^ ·) 0` is the least `e` with
`ω ^ e = e` and `b < e`; plus their links to the band theorems of this file (`nfp_opow_eq_epsilon0`,
the `example` built from `band_opow`, `nfp_epsilon_opow_eq_epsilon_succ`). Its other parts are in Gaia (formal neighbours
below). Gaia states the seed 0, ⊥ of `Ordinal`: the target as the least fixed point of `a ^ ·` at or
above 0, in `least_critical_pow`. The landing of the iteration from every seed up to the target, the
seed 0 included, follows in Gaia by composing `least_critical_pow` with `normal_ofs_fix` (`sset12.v`
line 882) at `a ^ ·` (composed by reading, not elaborated). The `IsLeast` form, over the fixed points
of `ω ^ ·` at or above `succ a`, is `epsilon_fct_pr0` (`sset14.v` lines 85 to 87) at the seed
`succ a`; it reaches the landing of `a ^ ·` by composition with `least_critical_pow`,
`inverse_epsilon_pr` and `normal_ofs_fix` (composed by reading, not elaborated). Cantor states G and H within his first and second number classes, the countable ordinals; the Lean
statement, like Gaia's, covers every ordinal base `b ≥ ω`, countable or not, by the same argument.
That reach comes from `b` ranging over all ordinals, not from the universe level: `Ordinal.{0}`
already contains uncountable ordinals. Credit runs from the corpus to Cantor, Veblen and Gaia: the
declarations formalize Cantor's G and H plus the `nfp` landing, and Gaia formalized the seed-0 least
form first. Mathlib's base-ω forms at the pin are `Ordinal.epsilon_zero_eq_nfp` and
`Ordinal.epsilon_add_one_eq_nfp`; the closed form's right side, `nfp (ω ^ ·) (succ b)`, generalizes
the seed `ε_o + 1` of the latter to `succ b`. Not claimed as new mathematics.

**Formal neighbours**, read at the named commits:

* **Closest formal prior art: Gaia** (Rocq), rocq-community/gaia at
  `a51eccd7f63c295de562165d6d1c9b8ccd763948`, `theories/ordinals/sset14.v`, by José Grimm (INRIA,
  Marelle team, per the file header), set theory in the style of Bourbaki; source read, types not
  elaborated. Definitions in `theories/ordinals/sset12.v`: `least_fixedpoint_ge f x y` says that `y`
  is the least fixed point of `f` at or above `x`; `the_least_fixedpoint_ge f x` is the supremum of
  the iterates of `f` from `x`, Gaia's counterpart of `nfp`; `first_derivation f` enumerates the
  fixed points of `f`; `oopow x` is `ω ^ x`. In `sset14.v`, `epsilon_fct` is
  `the_least_fixedpoint_ge oopow` and `epsilon_fam` is `first_derivation oopow`, indexed from 0.
  * `least_critical_pow`: for every ordinal `a` with `ω ≤ a`,
    `least_fixedpoint_ge (opow a) \0o (epsilon_fam b)`, where `b` is the index with
    `epsilon_fam b = epsilon_fct (osucc a)` (`inverse_epsilon_pr`): the least fixed point of `a ^ ·`
    at or above 0 is the least epsilon number at or above `succ a`. Its content is
    `nfp_opow_zero_eq_nfp_omega0_opow_succ` together with the leastness of `isLeast_nfp_opow_zero`,
    at the seed 0, with leastness taken among the fixed points of `a ^ ·` rather than among the
    epsilon numbers above `a`.
  * `normal_ofs_fix` (`sset12.v` line 882): for every normal `f` and ordinal `x`,
    `least_fixedpoint_ge f x (the_least_fixedpoint_ge f x)`, the general fact that Gaia's counterpart of
    `nfp` from the seed `x` is the least fixed point at or above `x`.
  * `pow_fix_enumeration2`: for `ω ≤ a` and every ordinal `x`,
    `first_derivation (opow a) x = epsilon_fam (b +o x)`, the whole derivative of `a ^ ·`: Veblen's
    Corollary 5 in full, with the base ω (his Corollary 4) included, and the values at `x > 1` not
    claimed here.
  * `pow_fix_enumeration1`: for `2 ≤ a < ω`, the derivative of `a ^ ·` is `ω` at 0 and
    `epsilon_fam (x -o 1)` after: the second sentence of Veblen's Corollary 5.
  * `ord_epsilon_p9`: for an epsilon number `x` and `a < x`, `a + x = x`, `a * x = x` when `1 ≤ a`,
    and `a ^ x = x` when `2 ≤ a`: Cantor's G with the hypotheses under which it holds.
    `ord_epsilon_p13`: if `a ^ x = x` and `ω ≤ a`, then `x` is an epsilon number and `a < x`:
    Cantor's H for an infinite base.
* robdockins/ordinals at `f2bc5edd078df0061ebdac8ffdc1407b7a97488b`,
  `lean/ConstructiveOrdinals/Arith.lean`: `knuthUp2_epsilon_number {a : Ordinal.{u}} (ha : ω ≤ a) :
  knuthUp 2 a ω ≈ ω ^ knuthUp 2 a ω`, whose docstring names the Rocq original
  `Arith.KnuthUp2_epsilon_number`. Over that repository's own constructive ordinal type, with
  `knuthUp 2 a = fold 1 (fun b => a ^ b)` (the iteration of `a ^ ·` from 1), it says that for every
  base `a ≥ ω` the tower `a↑↑ω` is a fixed point of `ω ^ ·`, up to that type's equivalence `≈`. It
  does not state that the tower is the least epsilon number above `a`, and it states no `nfp`
  equality and no seed other than 1. It is derived in the same file from `knuthUp_omega_fix`, which
  at `n = 1` says `a ^ (a↑↑ω) ≈ a↑↑ω` for every `a > 0`, a fixed point of `a ^ ·` for a general
  base; `knuthUp_saturates` at `n = 1` says `a↑↑c ≤ a↑↑ω` for every ordinal `c` of that type. Neither
  identifies the tower with the least epsilon number above `a`. The Mizar counterpart of
  `knuthUp_omega_fix` at `n = 1` is Bancerek's (31), p. 252: `α ^ (α↑↑ω) = α↑↑ω` for `0 ∈ α`.
* koteitan/googology-lean at `6da2de5cb3dae4a02004b0e06d1ae41131a067d9`,
  `Googology/Trans/PoR/InaccPsi/R2/OTerm.lean`: `eN (x : Ordinal.{0}) : Ordinal.{0} :=
  nfp (fun a => ω ^ a) (x + 1)`, documented as "the least ε-number above x", with `eN_E` (a fixed
  point of `ω ^ ·`), `lt_eN` and `eN_le` (below every epsilon number above `x`): the corpus's target
  `nfp (ω ^ ·) (succ b)` as a named definition, at universe 0. `…/R2/LyStep.lean`:
  `ly_pow_lt {x y u : Ordinal.{0}} (hu : InE u) (hx : x < u) (hy : y < u) : x ^ y < u`, where the
  proof unfolds `InE u` to `ω ^ u = u`: an epsilon number is closed under exponentiation, by the same
  route as `opow_le_of_omega0_opow_eq` (`x ^ y ≤ (ω ^ x) ^ y = ω ^ (x * y)`). Neither file has an
  `nfp` of a base other than ω.

**Search record.** Searches run 2026-12-04. Located: the seed-0 least form, in Rocq, in Gaia's
`least_critical_pow` (formal neighbours above). The general-base `nfp` EQUALITY in Lean,
`nfp (b ^ ·) a = nfp (ω ^ ·) (succ b)`, was not located as of 2026-12-04 in the sources searched as
follows: `exact?` at the Mathlib pin on `ω ≤ b → nfp (b ^ ·) 0 = nfp (ω ^ ·) (succ b)`,
on `ω ^ e = e → c < e → 1 < c → c ^ e = e` (run 2026-12-04, curried and with the three premises as
hypotheses) and on `ω ≤ b → b ^ e = e → ω ^ e = e` (all three:
could not close the goal); LeanExplore, two phrasings (results: Mathlib's base-ω `nfp` lemmas,
`Ordinal.nfp_le_of_principal`, which is the name in LeanExplore's index and not a declaration at the
pin, where the lemma is `Ordinal.nfp_le_of_isPrincipal`, and the `nfp_mul_*` lemmas); theoremsearch, four phrasings, one at
`formality: "formal"` (hits included Mathlib base-ω, Veblen-family, `nfp_mul_*` and `nfp_add_*`
lemmas and the Aschenbrenner, van den Dries and van der Hoeven Lemma 2.1 cited above; none a
general-base statement); Reservoir's local index for
`ordinal`, `epsilon` and `googology`; GitHub code search outside this repository, all with
`incomplete_results: false`: `nfp opow epsilon omega0_le extension:lean` (22 results) and
`"opow_eq_self" epsilon extension:lean` (63), both Mathlib copies and googology-lean,
`epsilon exp fixpoint omega Lemma extension:v` (209, among them rocq-community/gaia
`theories/ordinals/sset14.v`, the Gaia entry above), two Isabelle `extension:thy` queries (0 each)
and one Agda `extension:agda` query (0); and, read at a commit, the three formal neighbours above
(Gaia, robdockins/ordinals and koteitan/googology-lean) and three further repositories: iehality/Hydra at `fde0d1ef01eae3df9e361a27595459ff40d74827`, rocq-community/hydra-battles at
`ed8e6048018a61b4fe6d7d6f96daf0d63da2eba8` (`epsilon0_fxp`, `epsilon0_lfp`, base ω only) and the
Isabelle AFP `thys/Ordinal/OrdinalOmega.thy` and `OrdinalVeblen.thy` at mirror-afp-devel
`f2b4e54831ba40d94977c6d2ca96442e738c7969` (base ω and the Veblen hierarchy, no general-base
result).

### Cantor's G and H as one biconditional

Declarations: `omega0_opow_eq_self_and_lt_of_opow_eq_self` (H, for a base `b ≥ ω`),
`opow_eq_self_of_omega0_opow_eq_self` (G's power clause, for a base `b > 1`) and
`opow_eq_self_iff_omega0_opow_eq_self_and_lt` (the two together), with six CONTROL `example`s: the base 2
against `ω ≤ b` (for the biconditional and for H), `b = x = ε₀` against the strict `b < x` in the
biconditional, `b = ε₁`, `x = ε₀` against `b < x` in G, and the base 1 against `1 < b`, at ε₀ and at
every fixed point of `ω ^ ·`. The named declarations' statements are the `#check` lines in
`ZeroParadox/Ordinal/Epsilon0CannotBe.lean` § VII.
Gaia states the two directions in Rocq as separate lemmas, `ord_epsilon_p9` (sset14.v line 320) and
`ord_epsilon_p13` (line 413), read at the commit above. The biconditional was not located as one
statement in `sset14.v`, the Gaia file of the epsilon numbers, as of 2026-12-04, searched as follows:
a grep of it at that commit for `<->`, run 2026-12-04, which matches 23 lines, in lemmas that include `expilon_prop` (line 71), `countable_epsilon` (line 200) and
`critical_productP` (line 245), none with `^o` on the matched line. It follows from those two lemmas
for `ω ≤ a`: `ord_epsilon_p13` gives that `a ^ x = x` makes `x` an epsilon number with `a < x`, and
`ord_epsilon_p9` the converse, its power clause needing `2 ≤ a`, which `ω ≤ a` supplies (composed by
reading, not elaborated).
Not located as of 2026-12-04 in Mathlib, at the pin or on master at `07be4bec`: H, or the
biconditional, for a general base; searched as follows: a grep of the pinned `Mathlib/SetTheory/` for
`opow_eq_self` (no hit) and of `Mathlib/SetTheory/Ordinal/` for fixed-point equations `_ ^ y = y`
(the hits: `Ordinal.omega0_opow_epsilon`, base ω, and `Ordinal.opow_omega0` and
`Ordinal.natCast_opow_omega0` in `Principal.lean`, finite bases at the fixed point ω; none of an
arbitrary ordinal base); `exact?` at the pin on six goals, the biconditional, H and each of its two
conjuncts, G in its inequality form, and G in its equality form
`ω ^ e = e → c < e → 1 < c → c ^ e = e`, rerun 2026-12-04 (all six: could not close the goal); and a read of
`Principal.lean` and `Veblen.lean` at `07be4bec`, which carry `Ordinal.omega0_lt_and_isPrincipal_opow_iff`
and `Ordinal.op_eq_self_of_isPrincipal`, and no statement that a fixed point of `b ^ ·` is fixed by
`ω ^ ·`. On master, G for every epsilon number ε and base `1 < b < ε` follows by composing
`op_eq_self_of_isPrincipal` with `Ordinal.isNormal_opow`, `Ordinal.omega0_lt_of_omega0_opow_eq_self`,
`Ordinal.isPrincipal_opow_iff_omega0_opow_eq_self` and `Ordinal.isSuccLimit_of_isPrincipal_opow`,
the last three added by PR #43633; the hypothesis `2 < o` of the last follows from `ω < ε` (composed by
reading, not elaborated).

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
