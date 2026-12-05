# The band theorem for any normal function, and two readings of "a complete set of operators"

Argument, prior art and fences for `ZeroParadox/Ordinal/NormalBand.lean`. The Lean file holds the
declarations and the per-declaration glosses; `band_opow` is in `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`,
beside `nfp_epsilon_opow_eq_epsilon_succ`.

## Terms

* A **normal function** is a map on the ordinals that is strictly increasing and continuous at limits,
  Mathlib's `Order.IsNormal`. `α ↦ ω ^ α` is one (`Ordinal.isNormal_opow`); the successor map
  `x ↦ x + 1` is not (the CONTROL `example` in § I of the Lean file).
* `nfp f a` is the least fixed point of `f` at or above the seed `a` (Mathlib `Ordinal.nfp`). At
  `f = ω ^ ·` it is the die's ordinal UP (`ordinalTowerMotion`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`).
* `deriv f` is the **derivative** of `f`, the map enumerating its fixed points in increasing order
  (Mathlib `Ordinal.deriv`, `Ordinal.mem_range_deriv`); Veblen calls it the *first derived function*.
* A **cell** (ZP shorthand, also "band") is the set of seeds whose `nfp f` is one value of `deriv f`.

## Reading (Tim)

Reading (Tim), 2026-12-04, verbatim: *"Your comment on exponentiation And normal functions. I think that
you are correct.. The more that I've talked about that the more I think inside of the die we are going
to end up with a complete set of operators"*.

## § I. The band of a normal function

Declarations: `nfp_eq_deriv_zero_of_le`, `nfp_eq_deriv_add_one_of_band`, `seed_eq_of_nfp_eq_deriv_limit`,
`cell_zero_eq_Iic`, `cell_add_one_eq_Ioc`, `cell_limit_eq_singleton`, `exists_unique_nfp_eq_deriv`.
The ε-number cells of `ZeroParadox/Ordinal/Epsilon0LeastFP.lean` are the case `f = ω ^ ·`, through
`Ordinal.epsilon_eq_deriv` (the `example` after `successor_cell_eq_Ioc` there).

**Prior art: the statement is CLASSICAL.** Veblen, *Continuous increasing functions of finite and
transfinite ordinals*, Trans. Amer. Math. Soc. 9 (1908), read from the filed copy, p. 284, Corollary 1 to
Theorem 4: *"If `f'` is the first derived function of `f`, `f'(1)` is the least upper bound of
`f(1), f[f(1)], ⋯`, and if `f'(x) < a < f'(x+1)`, then `f'(x+1)` is the least upper bound of
`f(a), f[f(a)], ⋯`."* Veblen states it for an arbitrary continuous increasing `f`, and indexes from 1, so
his `f'(1)` is `deriv f 0`. `nfp_eq_deriv_add_one_of_band` is the second clause with the endpoint
`a = deriv f (o + 1)` added; the seed range below the first fixed point and the limit cell are not in the
corollary. **This closes a formalization gap, not a mathematical one.** The Mathlib engine is
`Ordinal.deriv_add_one` (`deriv f (o + 1) = nfp f (deriv f o + 1)`) with `Ordinal.nfp_le_fp` and
`Ordinal.deriv_fp`.

Not located at the Mathlib pin as of 2026-12-04, searched as follows: a seed-ranged band
`deriv f o < a ≤ deriv f (o + 1) → nfp f a = deriv f (o + 1)` for a general normal `f`, its first-cell
and limit-cell companions, and the cell sets; grep of the pinned Mathlib for `nfp_eq_deriv`, `= nfp f (deriv`
and `deriv f o < a` (one hit, `Ordinal.deriv_add_one` itself); `exact?` against `import Mathlib` on the
successor band, the first band and `∃ o, nfp f a = deriv f o` (no result); GitHub code search
`veblen deriv nfp language:Lean NOT path:Mathlib` (8 results, `incomplete_results: false`, copies of Mathlib's
`Veblen.lean` and one corpus file). The nearest formal neighbour located is `enum_fixpoints_zero` in the Rocq
repository `robdockins/ordinals` (`Ordinal/Fixpoints.v`), the analogue of Mathlib's `Ordinal.deriv_zero_right`,
read at the fragment level only.

⚠ **Normality is load-bearing, and both halves of it are.** The successor map is strictly increasing with no
fixed point at all; `x ↦ if x < ω then x else x + 1` is strictly increasing and not continuous at ω, and its
`nfp` from ω is not a fixed point (both CONTROL `example`s in § I). The first step that fails without
continuity is `Ordinal.nfp_fp`, that the supremum of the climb is a fixed point.

## § II. Every Veblen level

`nfp_veblen_band`: every level `veblen β` is normal (`Ordinal.isNormal_veblen`) and its derivative is the
next level (`Ordinal.veblen_add_one`), so the band holds between consecutive values of `veblen (β + 1)`. The
`example`s instantiate it one rung up (the epsilon function between consecutive values of `veblen 2`) and at
the diagonal `x ↦ veblen x 0` (normal, `Ordinal.isNormal_veblen_zero`) between consecutive values of
`Ordinal.gamma`.

## § III. A family of maps indexed by a base

`nfp_eq_of_sandwich` and `nfp_op_band` are about a map that VARIES inside a family `op b`, with the seed
range fixed. That is a different statement from § I and does not follow from normality alone: it needs the
floor base `p` to climb to `q` and `q` to absorb every base below it (CONTROL: `g = ω ^ ·`, `h = ε₀ ^ ·`,
`q = ε₀`, which drops only `h q ≤ q`). Instances: `band_add` (consecutive powers of ω), `band_mul`
(consecutive `ω ^ ω ^ α`), `band_opow` (consecutive ε-numbers). In each the band's ends are consecutive
principal ordinals of the operation; Mathlib's `Ordinal.IsPrincipal`, `Ordinal.add_omega0_opow` and
`Ordinal.mul_omega0_opow_opow` supply the absorption for the first two. Prior art for the exponentiation
instance is Bancerek 2009 (`ZeroParadox/Ordinal/Epsilon0LeastFP.md`, step axis); the addition and
multiplication instances are routine Cantor-normal-form arithmetic and are not claimed as new.

⚠ **The seed range depends on the operation.** For addition the seed 0, ⊥ of `Ordinal`, is inside the band;
for multiplication it is a fixed point of every `b * ·` and lies outside it (`Ordinal.nfp_mul_zero`, the
CONTROL `example` after `band_mul`), so `band_mul` asks `0 < a`. And the base at the top of a band escapes it
in all three (the CONTROL `example`s after `band_add` and `band_opow`).

## § IV. The derivative keeps the operation kind

`deriv_iterate_one_add`, `opow_ne_add`, `opow_ne_mul`, with Mathlib's `Ordinal.deriv_add_eq_mul_omega0_add`
and `Ordinal.deriv_mul_eq_opow_omega0_mul` as `example`s. Veblen 1908, p. 284, Corollaries 2 and 3 to
Theorem 4 (read): *"The first derived function of `a + x` is `a·ω + (x − 1)`"* and *"The first derived
function of `a·x` is `a^ω·x`"*; p. 285, Corollary 2 to Theorem 6 (read): for `f(x) = γ + x`,
`f(x, α) = γ·ω^α + (x − 1)`, his α-th derived function, with his 1-based arguments. `deriv_iterate_one_add`
is the finite-α case at `γ = 1`. The step between kinds is `nfp`, not `deriv`: Mathlib's
`Ordinal.nfp_add_zero` and `Ordinal.nfp_mul_one` (the `example`s in § IV).

`Reading:` so the derivative climbs within a kind and `nfp` of the iterated operation climbs between kinds,
addition to multiplication to exponentiation; no statement that `ω ^ ·` is generated from addition by `nfp`
is formalized here.

## § V. The two readings of "complete", and what was measured

**Reading 1, CLOSURE: taking fixed points of an operator in the set gives an operator in the set.**
* For the class of ALL normal functions this holds, and it is Mathlib's: the derivative of any map is normal
  (`Ordinal.isNormal_deriv`), so is the common-fixed-point enumeration of a small family
  (`Ordinal.isNormal_derivFamily`), and normal maps compose (`Order.IsNormal.comp`). Pointers in § V.
* The Veblen ladder `{veblen o}` is closed under the derivative (`Ordinal.veblen_add_one`, and from any normal
  start `Ordinal.veblenWith_add_one`) and § I re-applies on every rung (§ II).
* Where it FAILS: the ladder is not closed under diagonalization. `x ↦ veblen x 0` is normal and is no level
  `veblen o` (`diagonal_ne_veblen`).

**Reading 2, GENERATION: a finite basis generates every operator, the way NAND is functionally complete.**
* Finite basis, finitely many derivative steps: from `ω ^ ·` this gives exactly the finite levels
  (`veblen_natCast_eq_deriv_iterate`) and never `veblen ω` (`veblen_omega0_ne_deriv_iterate`). **FALSE as a
  finite completeness statement:** level ω needs an infinitary step, the common fixed points of all lower
  levels (`Ordinal.veblen_of_ne_zero`, the `example` in § V).
* Finite basis, transfinitely many steps: every `veblen o` is generated, because that is Mathlib's
  definition of `veblen`; true and tautological, and the ladder runs through every ordinal index, Γ₀
  included, so on this reading nothing stops.
* Closure from below, where a level may be indexed only by an ordinal already reached: this stops at Γ₀,
  which Mathlib's docstring names the Feferman–Schütte ordinal. Every `Γ_ o` is principal under `veblen`,
  so levels and arguments below it give values below it (`isPrincipal_veblen_gamma`), and Γ₀ is at or
  below every positive ordinal so principal (`gamma_zero_le_of_isPrincipal_veblen`; CONTROL: ε₀ is not
  principal, `veblen 1 0 = ε₀`). Γ₀ is the least fixed point of the diagonal `x ↦ veblen x 0`
  (`Ordinal.gamma_zero_eq_nfp`), and the diagonal is no level `veblen o` (`diagonal_ne_veblen`).
* Mathlib's `Veblen.lean` TODO, *"Prove that the ordinals principal under `veblen` are the gamma ordinals
  (and 0)"*: `isPrincipal_veblen_gamma` is the direction "every gamma ordinal is principal"; the converse is
  not attempted here. Formal prior art for the Γ₀ closure located by code search: `VF_Γ₀` in
  `robdockins/ordinals` (`lean/ConstructiveOrdinals/Notation/VW.lean`, a constructive setting), read at the
  fragment level only. Rathjen (arXiv:2010.12453, Definition 2.5) and Arai (arXiv:2211.08619, Definition
  2.1) are leads, not retrieved.

`Reading:` both poles hold at once. The class of normal functions is closed under taking fixed points, and
so is the Veblen ladder under the derivative; what the ladder is not closed under is the diagonal. The two
stops are different kinds of stop. At ω an OPERATOR is out of reach: `veblen ω` is no finite derivative
iterate of `ω ^ ·`, and it is the common-fixed-point enumeration of all lower levels. At Γ₀ a VALUE is out
of reach: starting from 0, with levels indexed only by ordinals already reached, values stay below Γ₀, and
Γ₀ is the least fixed point of the diagonal. In an engineer's register: the instruction set is closed under
"take fixed points", and a program that may name only the instructions it has already built never gets
past Γ₀.

## Fences

* ε₀ ≠ 0 and ε₀ ≠ ⊥ of `Ordinal` (`epsilon0_ne_zero`, `epsilon0_ne_bot`) are untouched. The seed 0 is ⊥ of
  `Ordinal`; for `f = ω ^ ·` the first value of the derivative is ε₀, a landing, never that ⊥.
* "Complete" is Tim's word. Neither reading is a completeness theorem; what is measured is listed above.
* Nothing here is claimed as new mathematics: § I is Veblen's corollary in Lean for a general `f`, § III's
  instances are classical arithmetic, and the Γ₀ facts are Feferman–Schütte closure in Mathlib's vocabulary.
