# The band theorem for any normal function, and two readings of "a complete set of operators"

Argument, prior art and fences for `ZeroParadox/Ordinal/NormalBand.lean`. The Lean file holds the
declarations and the per-declaration glosses; `band_opow` is in `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`,
beside `nfp_epsilon_opow_eq_epsilon_succ`.

## Terms

* A **normal function** is a map on the ordinals that is strictly increasing and continuous at limits,
  Mathlib's `Order.IsNormal`. `α ↦ ω ^ α` is one (`Ordinal.isNormal_opow`). The successor map
  `x ↦ x + 1` is strictly increasing, fixes no ordinal, and its `nfp` from 0 is not fixed by it (the first
  CONTROL `example` in § I of the Lean file); so it is not normal, since for normal `f` the `nfp` is a fixed
  point (`Ordinal.nfp_fp`).
* `nfp f a` is the supremum of the iterates `f^[n] a` (Mathlib `Ordinal.nfp`). For normal `f` it is the
  least fixed point of `f` at or above the seed `a` (`Ordinal.nfp_fp` takes normality; without continuity
  the supremum need not be fixed, the second CONTROL in § I). At `f = ω ^ ·` it is the climb of the
  ω-exponential tower from the seed (ZP shorthand: the die's ordinal UP, `ordinalTowerMotion`,
  `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`).
* `deriv f` is the **derivative** of `f` (Mathlib `Ordinal.deriv`); for normal `f` it enumerates the fixed
  points of `f` in increasing order (`Ordinal.mem_range_deriv` takes `IsNormal f`). Veblen calls it the
  *first derived function*.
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
`f(a), f[f(a)], ⋯`."* Veblen states it for the continuous increasing `f` of his § 2 (p. 283: "From here
on, the functional symbols f, ... shall be used only for continuous increasing functions satisfying these
additional conditions", arguments and values below the first ordinal of a number class). His arguments
start at 1, so both the index and the seed shift: his `f'(1)` is the climb from the seed 1, which is
`deriv f 0` when `f 0 ≠ 0`; when `f` fixes 0, as every `b * ·` does, `deriv f 0 = 0` lies outside his
domain. `nfp_eq_deriv_add_one_of_band` is the second clause with the endpoint `a = deriv f (o + 1)`
added; the seed range below the first fixed point and the limit cell are not in the corollary. **This
closes a formalization gap, not a mathematical one.** The Mathlib engine is `Ordinal.deriv_add_one`
(`deriv f (o + 1) = nfp f (deriv f o + 1)`) with `Ordinal.nfp_le_fp` and `Ordinal.deriv_fp`.

Not located as of 2026-12-04, searched as follows: a seed-ranged band
`deriv f o < a ≤ deriv f (o + 1) → nfp f a = deriv f (o + 1)` for a general normal `f`, its first-cell
and limit-cell companions, and the cell sets. Grep of the pinned Mathlib for `nfp_eq_deriv`, `= nfp f (deriv`
and `deriv f o < a` (one hit in total, `Ordinal.deriv_add_one` itself); `exact?` against `import Mathlib` on the
successor band, the first band and `∃ o, nfp f a = deriv f o` (no result); GitHub code search
`veblen deriv nfp language:Lean NOT path:Mathlib` (8 results, `incomplete_results: false`, copies of Mathlib's
`Veblen.lean` and one corpus file), and in the `extension:lean` form, `"nfp_le_fp" "deriv_add_one"
extension:lean` excluding Mathlib and this repository (22 results, `incomplete_results: false`: Mathlib
copies, and instances for several specific functions in koteitan/googology-lean, among them `eps`, `epsV`,
`Xi` and `GG`). The nearest formal neighbours
located are in the Rocq repository `robdockins/ordinals` at commit f2bc5edd (source read, not elaborated):
`enum_fixpoints_zero` and `enum_fixpoints_succ` (`Ordinal/Fixpoints.v`), the analogues of Mathlib's
`Ordinal.deriv_zero_right` and `Ordinal.deriv_add_one`.

⚠ **Continuity at limits is load-bearing.** Both CONTROLs are strictly increasing and drop only continuity:
the successor map has no fixed point at all; `x ↦ if x < ω then x else x + 1` is not normal, and its
`nfp` from ω is not a fixed point (both CONTROL `example`s in § I). Continuity fails at ω: its value there
is ω + 1, while the supremum of its values below ω is ω. The first step that fails without
continuity is `Ordinal.nfp_fp`, that the supremum of the climb is a fixed point. No control here drops
strict monotonicity.

## § II. Every Veblen level

`nfp_veblen_band`: every level `veblen β` is normal (`Ordinal.isNormal_veblen`) and its derivative is the
next level (`Ordinal.veblen_add_one`), so the band holds between consecutive values of `veblen (β + 1)`. The
`example`s instantiate it one rung up (the epsilon function between consecutive values of `veblen 2`) and at
the diagonal `x ↦ veblen x 0` (normal, `Ordinal.isNormal_veblen_zero`) between consecutive values of
`Ordinal.gamma`.

## § III. A family of maps indexed by a base

`nfp_eq_of_sandwich` and `nfp_op_band` are about a map that VARIES inside a family `op b`, with the seed
range fixed. That is a different statement from § I and does not follow from normality alone: it uses the
floor base `p` climbing to `q`, and needs `q` to absorb every base below it (CONTROL: `g = ω ^ ·`,
`h = ε₀ ^ ·`, `q = ε₀`, which drops only `h q ≤ q`). Instances: `band_add` (consecutive powers of ω), `band_mul`
(consecutive `ω ^ ω ^ α`), `band_opow` (consecutive ε-numbers). In each the band's ends are consecutive
principal ordinals of the operation; Mathlib's `Ordinal.IsPrincipal`, `Ordinal.add_omega0_opow` and
`Ordinal.mul_omega0_opow_opow` supply the absorption for the first two. At the floor base the seed-ranged
statements are Mathlib's: `Ordinal.nfp_add_eq_mul_omega0` (`b ≤ a * ω → nfp (a + ·) b = a * ω`) and
`Ordinal.nfp_mul_eq_opow_omega0` (`0 < b ≤ a ^ ω → nfp (a * ·) b = a ^ ω`). Prior art for the
exponentiation instance is Bancerek 2009 (`ZeroParadox/Ordinal/Epsilon0LeastFP.md`, step axis); the addition
and multiplication instances are routine Cantor-normal-form arithmetic and are not claimed as new.

⚠ **The seed range depends on the operation.** For addition the seed 0, ⊥ of `Ordinal`, is inside the band;
for multiplication it is a fixed point of every `b * ·` and lies outside it (`Ordinal.nfp_mul_zero`, the
CONTROL `example` after `band_mul`), so `band_mul` asks `0 < a`. And the base at the top of a band escapes it
for addition and for exponentiation (the CONTROL `example`s after `band_add` and `band_opow`).

## § IV. The derivative keeps the operation kind for addition and multiplication

`deriv_iterate_one_add`, `opow_ne_add`, `opow_ne_mul`, with Mathlib's `Ordinal.deriv_add_eq_mul_omega0_add`
and `Ordinal.deriv_mul_eq_opow_omega0_mul` as `example`s. Veblen 1908, p. 284, Corollaries 2 and 3 to
Theorem 4 (read): *"The first derived function of `a + x` is `a·ω + (x − 1)`"* and *"The first derived
function of `a·x` is `a^ω·x`"*; p. 285, Corollary 2 to Theorem 6 (read): for `f(x) = γ + x`,
`f(x, α) = γ·ω^α + (x − 1)`, his α-th derived function, with his 1-based arguments. `deriv_iterate_one_add`
is the finite-α case at `γ = 1`. Its transfinite form is formalized in the Isabelle AFP entry *Ordinal*
(isabelle-prover/mirror-afp-devel at 0a585a11, `thys/Ordinal/OrdinalVeblen.thy`, source read, not run):
`oVeblen_1_plus`, `oVeblen ((+) 1) x = ((+) (ω ** x))` for every x of that entry's countable ordinals
(`thys/Ordinal/OrdinalDef.thy`, "Countable Ordinals"). The step between kinds is `nfp`,
not `deriv`: Mathlib's `Ordinal.nfp_add_zero` and `Ordinal.nfp_mul_one` (the `example`s in § IV).

For `ω ^ ·` the derivative leaves the kind: it is the epsilon function (`Ordinal.epsilon_eq_deriv`,
`ε_ o = deriv (ω ^ ·) o`), whose value at 0 is ε₀, above ω (`Ordinal.omega0_lt_epsilon`), while every
`c ^ ·` takes 0 to 1 (`Ordinal.opow_zero`).

`Reading:` so for addition and multiplication the derivative climbs within a kind, and `nfp` of the iterated
operation climbs between kinds, addition to multiplication to exponentiation; no statement that `ω ^ ·` is generated from addition by `nfp`
is formalized here.

## § V. The two readings of "complete", and what was measured

**Reading 1, CLOSURE: taking fixed points of an operator in the set gives an operator in the set.**
* For the class of ALL normal functions this holds, and it is Mathlib's: the derivative of any map is normal
  (`Ordinal.isNormal_deriv`), so is the common-fixed-point enumeration of a small family
  (`Ordinal.isNormal_derivFamily`), and normal maps compose (`Order.IsNormal.comp`). Pointers: the `#check` lines in § V of
  `ZeroParadox/Ordinal/NormalBand.lean`.
* The Veblen ladder `{veblen o}` is closed under the derivative (`Ordinal.veblen_add_one`, and from any normal
  start `Ordinal.veblenWith_add_one`) and § I re-applies on every rung (§ II).
* Where it FAILS: the ladder is not closed under diagonalization. `x ↦ veblen x 0` is normal and is no level
  `veblen o` (`diagonal_ne_veblen`).

**Reading 2, GENERATION: a finite basis generates every operator, the way NAND is functionally complete.**
* Finite basis, finitely many derivative steps: from `ω ^ ·` this gives exactly the finite levels
  (`veblen_natCast_eq_deriv_iterate`) and never `veblen ω` (`veblen_omega0_ne_deriv_iterate`). **FALSE for
  the basis `{ω ^ ·}` with the derivative as the only step:** level ω needs an infinitary step, the common
  fixed points of all lower levels (`Ordinal.veblen_of_ne_zero`, the `example` in § V). Every basis with
  unary and binary rules (finitary terms, `OpTerm`), atoms and rules indexed by countable types, finite ones
  included, misses some level `veblen o` with `o < ω₁` (`exists_level_not_generated`, § VI below); rules of
  infinite arity, such as that infinitary step, are outside that statement. Veblen 1908, p. 285, Theorem 6 (read) builds
  this hierarchy: `f(x, α)` enumerates the common solutions of `f(x, β) = x` for every `β < α`, and its
  Corollary 4 takes `f(x) = ω^x`. `veblen_natCast_eq_deriv_iterate` is its finite-α case for `ω ^ ·`,
  `veblen_omega0_ne_deriv_iterate` is the negative fact beside it, and `Ordinal.veblen_of_ne_zero` is its
  clause at `α = ω`.
* Finite basis, transfinitely many steps: every `veblen o` is generated, because that is Mathlib's
  definition of `veblen`; true and tautological, and the ladder runs through every ordinal index, Γ₀
  included, so on this reading nothing stops.
* Closure from below, where levels and arguments may only be ordinals already reached: this stops at Γ₀,
  which Mathlib's docstring names the Feferman–Schütte ordinal. Every `Γ_ o` is principal under `veblen`
  (positive and principal is the standard *strongly critical*, below), so levels and arguments below it give
  values below it (`isPrincipal_veblen_gamma`; CONTROL: a fixed point of a single level is not enough, ε₀ is
  not principal, `veblen 1 0 = ε₀`), and Γ₀ is at or below every positive ordinal principal under `veblen`
  (`gamma_zero_le_of_isPrincipal_veblen`; CONTROL: `0 < c` is needed, 0 is vacuously principal). The nearest
  Mathlib statements are `Ordinal.gamma_zero_le_of_veblen_le` (`veblen o 0 ≤ o → Γ₀ ≤ o`) and
  `Ordinal.mem_range_gamma` (`o ∈ range Γ_ ↔ veblen o 0 = o`). Γ₀ is the least fixed point of the diagonal
  `x ↦ veblen x 0` (`Ordinal.gamma_zero_eq_nfp`), and the diagonal is no level `veblen o`
  (`diagonal_ne_veblen`).
* Mathlib's `Veblen.lean` TODO, *"Prove that the ordinals principal under `veblen` are the gamma ordinals
  (and 0)"*: `isPrincipal_veblen_gamma` is the direction "every gamma ordinal is principal", and the converse
  is not attempted here. **Both directions are already formalized over Mathlib's `veblen`**, in
  koteitan/googology-lean at commit 6da2de5c (source read, not elaborated). There `SC γ`
  (`Googology/Notation/InaccPsi/Hyp.lean`) is "`0 < γ` and principal under `veblen`"; `SC.veblen_zero`
  (`Googology/Notation/InaccPsi/Correct.lean`, at every universe) gives `veblen γ 0 = γ`, so with Mathlib's
  `Ordinal.mem_range_gamma` every positive ordinal principal under `veblen` is a gamma ordinal; and
  `lsGamma_SC`, `lsSC_gamma` (`Googology/Trans/PoR/InaccPsi/R2/LsGamma.lean`) and `taGam_le_SC`
  (`Googology/Trans/PoR/InaccPsi/R2/TaVeb.lean`, `Γ₀ ≤ Q` for every such `Q`) state both directions and the
  minimality of Γ₀ at `Ordinal.{0}`. koteitan/oa-of-pi-n-collection-lean at commit 0e927360
  (`PiNColl/Theta/Basic.lean`, source read, not elaborated) has `IsStronglyCritical.veblen_lt`, at every
  universe, the statement of `isPrincipal_veblen_gamma` by the same proof steps. NormalBand joins that work.
  What is ours is narrow: `gamma_zero_le_of_isPrincipal_veblen` stated at every universe and proved directly
  by `Ordinal.nfp_le` (the same bound also follows from `SC.veblen_zero` with
  `Ordinal.gamma_zero_le_of_veblen_le`), and the two CONTROLs.
* Further formal and written neighbours. robdockins/ordinals at commit f2bc5edd (source read, not elaborated),
  in its own ordinal setting: `lean/ConstructiveOrdinals/Veblen/Classical.lean` defines
  `StronglyCriticalOrdinal` and proves `strongly_critical_fixpoint` (strongly critical iff `veblen f β 0 ≈ β`)
  and `Γ_enumerates` (under excluded middle, Γ enumerates the strongly critical ordinals);
  `VF_veblen_closed` and `VF_Γ₀` (`lean/ConstructiveOrdinals/Notation/VW.lean`) are the notation-system
  closure and its order type. rocq-community/hydra-battles at commit ed8e6048
  (`theories/ordinals/Schutte/Critical.v`, source read, not elaborated), over Schütte's axiomatic ordinals:
  `strongly_critical` in fixed-point form and `Gamma0` as the least strongly critical ordinal; the file has no
  characterization of Γ₀ by closure under the Veblen function. paulklemstine/Lean at commit 97c0b276
  (`Catalog_backup_dedup/Pythagorean/ProofTheoreticOrdinalsEpsilon.lean`, source read, not elaborated):
  `gamma0_isLeast_veblenClosed`, Γ₀ as the least limit whose initial segment is closed under the
  one-argument diagonal `veblen · 0`, a diagonal closure only, weaker than the two-argument closure from
  below in Reading 2. Arai (arXiv:2211.08619, Definition 2.1, read from the filed copy) gives the
  standard name: α > 0 is *strongly critical* if `φ_b(ξ) < α` for all `b, ξ < α`, and `Γ_a` is the a-th
  strongly critical number. Rathjen (arXiv:2010.12453) is a lead, not retrieved.

`Reading:` COINCIDENCE at Γ₀: never the value of an application to levels and arguments already reached,
and the supremum of those values. The class of normal functions is closed under taking fixed points, and
so is the Veblen ladder under the derivative; what the ladder is not closed under is the diagonal. The two
stops are different kinds of stop. At ω an OPERATOR is out of reach: `veblen ω` is no finite derivative
iterate of `ω ^ ·`, and it is the common-fixed-point enumeration of all lower levels. At Γ₀ a VALUE is
never reached by application: starting from 0, an application of `veblen` to levels and arguments already
reached never reaches Γ₀ (`isPrincipal_veblen_gamma` at `o = 0`), while Γ₀ is the supremum of the diagonal
iterates among those applications, the least fixed point of the diagonal (`Ordinal.gamma_zero_eq_nfp`). In an
engineer's register: the class of normal functions is closed under "take fixed points", and a program that
starts from 0 and applies `veblen` only at levels and arguments it has already computed outputs only values
below Γ₀, and Γ₀ is the limit of its outputs, reached by a supremum step and by no application.

## § VI. Generation by a countable term language

`OpTerm ι κ μ` is the type of terms built from atoms indexed by `ι`, unary rules by `κ` and binary rules by
`μ`; `OpTerm.eval b s c` reads a term as a map on `Ordinal`. What is proved:

* GENERATION gives CLOSURE: the term values are closed under every unary rule (`generated_closed_un`), with
  no `Classical.choice`. One direction only.
* CLOSURE does not give GENERATION: the normal maps are closed under `deriv` and composition, and for
  countable `ι`, `κ`, `μ` some normal map, a level `veblen o`, is the value of no term
  (`normal_closed_not_countably_generated`, from `exists_level_not_generated`, with `o < ω₁`). The engine is
  that `o ↦ veblen o` is injective (`veblen_level_injective`, from Mathlib's `Ordinal.veblen_zero_inj`) and
  that `Set.Iio ω₁` is not countable (`not_countable_Iio_omega_one`).
* `deriv` as one more rule: `withDeriv s` adjoins it; with `ω ^ ·` among the atoms the terms reach every
  `veblen n`, `n : ℕ`, and still miss a level below ω₁ (`finite_levels_and_miss`), because `Option κ` is
  countable when `κ` is.
* Any `Small.{u}` set of maps on `Ordinal.{u}` misses some level (`exists_veblen_not_mem_of_small`); the
  countable case places the miss below ω₁.
* CONTROL: atoms indexed by `Ordinal` itself reach every level, and `Ordinal` is not countable (an
  `example`); the countability of the index types is load-bearing. The identity is normal and is its own
  derivative (an `example`), a member of the closure.

Prior art: the argument is the standard cardinality one, countably many terms against uncountably many
distinct levels. Not located as one formal statement as of 2026-12-08, searched by GitHub code search in
Lean, Agda, Coq and Isabelle, theoremsearch and LeanExplore; the nearest are closure-only statements
(robdockins/ordinals at f2bc5edd, `veblen_normal`; the Isabelle AFP entry *Ordinal*, `oVeblen`). Footprints:
`OpTerm` none, `OpTerm.eval` and `generated_closed_un` `[propext, Quot.sound]`, the rest also
`Classical.choice`, which comes with Mathlib's ordinal and cardinal API here and was not measured further.

## Fences

* ε₀ ≠ 0 and ε₀ ≠ ⊥ of `Ordinal` (`epsilon0_ne_zero`, `epsilon0_ne_bot`) are untouched. The seed 0 is ⊥ of
  `Ordinal`; for `f = ω ^ ·` the first value of the derivative is ε₀, a landing, never that ⊥.
* "Complete" is Tim's word. Neither reading is a completeness theorem; what is measured is listed above.
* Nothing here is claimed as new mathematics: § I is Veblen's corollary in Lean for a general normal `f`,
  plus the endpoint, the first-cell seed range and the limit cell, which are not in the corollary;
  § III's instances are classical arithmetic, and the Γ₀ facts are Feferman–Schütte closure in Mathlib's
  vocabulary, already formalized over Mathlib's `veblen` in koteitan/googology-lean (§ V).
