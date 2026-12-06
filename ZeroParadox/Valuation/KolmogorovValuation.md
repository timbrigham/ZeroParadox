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
| `K(2 ^ k) ≤ K(k) + c` and `K(k) ≤ K(2 ^ k) + c` | yes | `plainKNat_two_pow_within_const` | `U` optimal |

The last row compares the numbers `2 ^ k` and `k`; it is not stated against the code
`code (cx (2 ^ k)) = true :: Nat.bits k`.

The first row is the standard fact that complexity increases by at most an additive constant under a
computable map (Shen, Uspensky and Vereshchagin, Theorem 3, under Prior art), here the library's
`plainKNat_invariance` applied to `n ↦ code (cx n)`. The implication runs from the object
to its valuation: a description of `n` plus a constant-size program describes `cx n`. The second row
is the same bound read backwards, and it fails as soon as one value of `cx` is taken infinitely often,
because the injective family `Nat.bits` along that fibre has unbounded complexity
(`exists_complex_injective`) while its codes are one fixed string. The conditional rows say the same
in the conditional chart.

The two bounds of the first four rows, and the failures of their reverses, are stated for any code map
`g : ℕ → BitString` in place of `n ↦ code (cx n)` (Lean § VIII): `plainK_code_le_plainKNat` and `condK_code_given_object_le` (`g` computable, `U` optimal),
`not_plainKNat_le_plainK_code` (a fibre of `g` infinite, `U` optimal) and
`not_condK_object_given_code_le` (a fibre of `g` infinite, every `U`). The `example` after
`not_plainKNat_le_plainK_code` obtains the second row from it at `g n = code (cx n)`, and the next one
applies it to the constant map `n ↦ code 0` and states that no `InfinitudeFloor ℕ` has `cx` constantly
`0`.

Uses of `plainK_code_le_plainKNat`: `ZeroParadox/Valuation/KolmogorovComputableBounds.lean`,
`ZeroParadox/Computability/IterateComplexity.lean`, `ZeroParadox/Information/EnsembleTape.lean`.

`v2_kolmogorov_one_way` states all four rows for the 2-adic valuation `v2` on ℕ (`natV2InfinitudeFloor`,
floor `0` of ℕ, `cx := v2`, members `2 ^ (n + 1)`), whose fibre over `0` of `ℕ∞` holds every odd number
(`v2_fibre_zero_infinite`) and whose code is computable (`v2_code_computable`, through
`v2nat_diag_computable`).

Along `2 ^ k`, `plainKNat_two_pow_within_const` bounds `K(2 ^ k)` and `K(k)` by each other up to a
constant, because `v2nat (2 ^ k) (2 ^ k) = k` (`v2nat_two_pow`,
`ZeroParadox/Ordinal/DyadicCollapse.lean`, with `v2nat_odd` beside it, both cited) and
`k ↦ 2 ^ k` is computable: on that chain the valuation has a computable section.

## The floor

`floor_cx_top_code_finite`: in every `InfinitudeFloor`, on any carrier, `cx floor = ⊤` (that is
`infinitude_forces_infinite_complexity`) and the code of `⊤` is the one-bit string `[false]`. Its third
conjunct, finite plain complexity of that code for an optimal `U`, holds of every bit string
(`plainK_le_length`), so the content is the first two: valuation `⊤` at a point whose code is one bit.
No computability hypothesis is used.

## Why computability is a hypothesis

Following the commitments-in-hypotheses convention, the test is whether it can be false. The class
`InfinitudeFloor` asks nothing about computability, and `exists_code_not_le_plainKNat` exhibits, for every
optimal `U`, a choice-built `g : ℕ → BitString` violating the first row's bound. The general form
`plainK_code_le_plainKNat` is stated for any code map, so that `g` is its necessity control: the
`example` after it shows `g` is not computable and breaks the bound, so the hypothesis cannot be dropped.
That the code of some `InfinitudeFloor ℕ` breaks the bound is `exists_infinitudeFloor_breaks_bridge`
(`ZeroParadox/Information/EnsembleTape.lean`). So `plainK_code_le_plainKNat`, `condK_code_given_object_le`, `plainK_cx_code_le` and
`condK_cx_code_given_object_le` take computability as an explicit argument, and `natV2InfinitudeFloor`
discharges it.

## Controls

- `codeAvoidingMap` (every output begins `false :: false`, so it prints no code): there every code has
  `plainK` equal to `⊤`, and for `v2` the second row's bound holds with `c = 0`
  (`codeAvoiding_reverse_holds`, stated at `natV2InfinitudeFloor`).
  Optimality of `U` is load-bearing in the second row.
- An injective `cx` has no infinite fibre, so the second and fourth rows say nothing about it.
- `exists_code_not_le_plainKNat`, above, and the necessity `example` after `plainK_code_le_plainKNat`.

## The refuted R-BRIDGE route

See the R-BRIDGE row of `CLAIMS.md` (refuted, counterexample `Sₙ = 2ⁿ`); this file does not restate it.
`plainKNat_two_pow_within_const` is a statement about the same chain `2 ^ k`.

## Footprints (2026-12-01, `#print axioms`)

`v2Step` and `codeAvoidingMap`: no axioms. `decENat`: `[propext]`. `encENat`, `natV2InfinitudeFloor` and
every theorem: `[propext, Classical.choice, Quot.sound]`. Where the choice enters is not traced here.

## Prior art (2026-12-01)

- kolmogorov-complexity-lean, read at the pin: `plainK_map_le` (`KolmogorovMathlib/Complexity/Properties.lean`)
  and `plainKNat_invariance` (`KolmogorovMathlib/Complexity/NatComplexity.lean`) are the
  computable-map bound, cited and not re-declared; `condK_comp` (`Properties.lean`) is its conditional
  form. `finite_setOf_condK_le` (`KolmogorovMathlib/MonotoneComplexity/Omega/BusyBeaverInfra.lean`) is
  the closest to `finite_setOf_condK_le_cond`: it is stated for the empty condition along an injective
  coding, and `finite_setOf_condK_le_cond` states it for an arbitrary condition `y`, by the membership
  argument of `exists_complex_injective` (`KolmogorovMathlib/Complexity/Incompressibility.lean`).
  Closer still is the library's `private theorem finite_condK_le`
  (`KolmogorovMathlib/StrongMerging/Upper/Profiles.lean`), `{P | condK D P y ≤ r}.Finite` at an
  arbitrary condition `y`, the same statement; being `private`, it cannot be cited from this file.
- Textbook home of the first row: A. Shen, V. A. Uspensky and N. Vereshchagin, *Kolmogorov Complexity
  and Algorithmic Randomness* (AMS, 2017), Theorem 3: for every algorithm `A` some `c` has
  `C(A(x)) ≤ C(x) + c` whenever `A(x)` is defined. M. Ferbus-Zanda and S. Grigorieff, "Is randomness
  native to computer science?", arXiv 0801.0289, Proposition 7: `K(f(x)) ≤ K(x) + O(1)` for partial
  computable `f`, and `K(f(x)) = K(x) + O(1)` when `f` is also injective. Both arrows along `2 ^ k`
  (`plainKNat_two_pow_within_const`) are that injective clause at `f(k) = 2 ^ k`. A. Alpeev,
  "Kolmogorov complexity and the Garden of Eden theorem", arXiv 1212.1901, Proposition 5: for
  computable `f` and `x = f(y)`, `log |f⁻¹(x)| ≥ C(y) − C(x) − O(log |C(y) − C(x)|)`. It runs from a
  complexity gap to a large fibre, for computable `f`: the converse, or necessity, form of the second
  row's failure, which runs from an infinite fibre to an unbounded gap with no computability
  hypothesis. The prior-art review of 2026-12-01 read the textbook in its PDF and the two arXiv
  statements as statement text through theoremsearch, PDFs not retrieved. Credit runs one way: the
  first row and the `2 ^ k` row are instances of SUV Theorem 3 and Ferbus-Zanda and Grigorieff
  Proposition 7, formalized over kolmogorov-complexity-lean. The second and fourth rows are counting
  arguments (`exists_complex_injective`, `finite_setOf_condK_le_cond`), not instances of these facts.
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
  returned, among others, J. N. Y. Franklin and C. P. Porter, arXiv 2004.02851, Theorem 2.2 (the
  invariance theorem).
- A formal statement pairing the bound from an object to its 2-adic valuation with the failure of the
  reverse: not located as of 2026-12-01, searched as above.
