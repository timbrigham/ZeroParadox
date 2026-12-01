# Which way the bound runs: Kolmogorov complexity against an `InfinitudeFloor` valuation

Directions, controls, footprints and prior art for `ZeroParadox/Valuation/KolmogorovValuation.lean`. The
Lean file holds the declarations, the Engineer's Take and the per-declaration glosses.

## The directions

Write `K` for plain Kolmogorov complexity (`Kolmogorov.plainK`, kolmogorov-complexity-lean, pinned at
`7e711168`), `K(· | ·)` for conditional complexity (`Kolmogorov.condK`), and `code` for `encENat`, the
bit-string code of `ℕ∞` (`⊤` is `[false]`, a finite `k` is `true :: Nat.bits k`).

| Direction | Holds? | Declaration | Hypotheses |
|---|---|---|---|
| `K(code (cx n)) ≤ K(n) + c` | yes | `plainK_cx_code_le` | code computable, `U` optimal |
| `K(n) ≤ K(code (cx n)) + c` | no | `not_plainKNat_le_cx_code` | a fibre of `cx` infinite, `U` optimal |
| `K(code (cx n) \| n) ≤ c` | yes | `condK_cx_code_given_object_le` | code computable, `U` optimal |
| `K(n \| code (cx n)) ≤ c` | no | `not_condK_object_given_cx_code_le` | a fibre of `cx` infinite, every `U` |
| both plain bounds, at `n = 2 ^ k` | yes | `plainKNat_two_pow_within_const` | `U` optimal |

The first row is the standard fact that complexity does not increase under a computable map, here the
library's `plainKNat_invariance` applied to `n ↦ code (cx n)`. The implication runs from the object
to its valuation: a description of `n` plus a constant-size program describes `cx n`. The second row
is the same bound read backwards, and it fails as soon as one value of `cx` is taken infinitely often,
because the injective family `Nat.bits` along that fibre has unbounded complexity
(`exists_complex_injective`) while its codes are one fixed string. The conditional rows say the same
in the conditional chart.

`v2_kolmogorov_one_way` states all four rows for the 2-adic valuation `v2` on ℕ (`natV2InfinitudeFloor`,
floor `0` of ℕ, `cx := v2`, members `2 ^ (n + 1)`), whose fibre over `0` of `ℕ∞` holds every odd number
(`v2_fibre_zero_infinite`) and whose code is computable (`v2_code_computable`, through
`v2nat_diag_computable`).

Along `2 ^ k` both plain bounds hold, because `v2nat (2 ^ k) (2 ^ k) = k` (`v2nat_two_pow`,
`ZeroParadox/Ordinal/DyadicCollapse.lean`, with `v2nat_odd` beside it, both cited) and
`k ↦ 2 ^ k` is computable: on that chain the valuation has a computable section.

## The floor

`floor_cx_top_code_finite`: in every `InfinitudeFloor`, on any carrier, `cx floor = ⊤` (that is
`infinitude_forces_infinite_complexity`), the code of `⊤` is the one-bit string `[false]`, and for an
optimal `U` its plain complexity is finite. Valuation `⊤`, description length a constant, at one point.
No computability hypothesis is used.

## Why computability is a hypothesis

Following the commitments-in-hypotheses convention, the test is whether it can be false. The class
`InfinitudeFloor` asks nothing about computability, and `exists_code_not_le_plainKNat` exhibits, for every
optimal `U`, a choice-built `g : ℕ → BitString` violating the first row's bound. That control is on an
arbitrary code map, not on the `cx` of an `InfinitudeFloor ℕ`; an `InfinitudeFloor ℕ` whose code
violates the bound is not built here. So `plainK_cx_code_le` and `condK_cx_code_given_object_le` take
`Computable fun n => encENat (I.cx n)` as an explicit argument, and `natV2InfinitudeFloor` discharges it.

## Controls

- `codeAvoidingMap` (every output begins `false :: false`, so it prints no code): there every code has
  `plainK` equal to `⊤`, and the second row's bound holds with `c = 0` (`codeAvoiding_reverse_holds`).
  Optimality of `U` is load-bearing in the second row.
- An injective `cx` has no infinite fibre, so the second and fourth rows say nothing about it.
- `exists_code_not_le_plainKNat`, above.

## The refuted R-BRIDGE route

The `CLAIMS.md` row R-BRIDGE records as refuted the route from unbounded valuation depth to a
complexity-to-length ratio tending to 1, with counterexample `Sₙ = 2ⁿ`. This file does not restate that
route and does not show it to be the reverse of the first row; § VII is a statement about the same chain
`2 ^ k`.

## Footprints (2026-12-01, `#print axioms`)

`v2Step` and `codeAvoidingMap`: no axioms. `decENat`: `[propext]`. `encENat`, `natV2InfinitudeFloor` and
every theorem: `[propext, Classical.choice, Quot.sound]`. Where the choice enters is not traced here.

## Prior art (2026-12-01; lightweight, the full prior-art gate follows)

- kolmogorov-complexity-lean, read at the pin: `plainK_map_le` (`KolmogorovMathlib/Complexity/Properties.lean`)
  and `plainKNat_invariance` (`KolmogorovMathlib/Complexity/NatComplexity.lean`) are the
  computable-map bound, cited and not re-declared; `condK_comp` (`Properties.lean`) is its conditional
  form. `finite_setOf_condK_le` (`KolmogorovMathlib/MonotoneComplexity/Omega/BusyBeaverInfra.lean`) is
  the closest to `finite_setOf_condK_le_cond`: it is stated for the empty condition along an injective
  coding, and `finite_setOf_condK_le_cond` states it for an arbitrary condition `y`, by the membership
  argument of `exists_complex_injective` (`KolmogorovMathlib/Complexity/Incompressibility.lean`).
- `exact?` on three shapes (the first row for an arbitrary computable `g : ℕ → BitString`; the
  finiteness at an arbitrary condition; `Computable (fun n => padicValNat 2 n)`): no result. A null
  is about the probe.
- A `Primrec` or `Computable` lemma for `padicValNat`, `multiplicity` or `factorization` in the pinned
  Mathlib, and for `v2nat` in the corpus: not located as of 2026-12-01, searched by grep over the
  pinned Mathlib source for either word on a line with any of the three, and over `ZeroParadox/` for
  `Computable` and `Primrec`.
- GitHub code search: `Kolmogorov padicValNat language:Lean` (0); `padicValNat Computable language:Lean`
  (710, first page read: every hit a `noncomputable def` using `padicValNat`, none a computability
  lemma); `Kolmogorov complexity valuation` (38848, first page read: prose, none formal).
- theoremsearch (both): "Kolmogorov complexity does not increase under a computable function"
  returned, among others, S. Epstein, arXiv 1907.01018, Lemma 1 (prefix complexity, total computable
  `f`), and J. N. Y. Franklin and C. P. Porter, arXiv 2004.02851, Theorem 2.2 (invariance); statement
  text only was read.
- A formal statement pairing the bound from an object to its 2-adic valuation with the failure of the
  reverse: not located as of 2026-12-01, searched as above.
