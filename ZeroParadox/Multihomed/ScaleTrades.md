# ScaleTrades: which end of a scaling attracts, under a change of chart

Ride-along companion to `ZeroParadox/Multihomed/ScaleTrades.lean`. The parts are known (Sources); this page sorts them by one
question: from a fixed point in one chart to a fixed point in another, is attracting or repelling kept, or exchanged?
Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XLII.

## What is proved

`K` and `L` are nontrivially normed fields with compact closed balls, and `×a` is multiplication by `a ≠ 0` on `OnePoint K`, with
`∞` fixed (`lmScale a`). From `p` to `q`, `Kept` says that `p` attracts iff `q` does and `p` repels iff `q` does; `Exchanged` says that
one attracts and the other repels.

A fixed point attracts if it has a neighbourhood all of whose orbits tend to it (`IsAttractingFixedPt`). It repels if it has a neighbourhood
that every other point in it leaves at some step (`IsRepellingFixedPt`). Both are in `ZeroParadox/Multihomed/TwoAdicBend.lean`; some
sources below define them otherwise.

| Change | Motion | From, to | Result |
|---|---|---|---|
| a homeomorphism carrying one map to the other | any | `p` to its image | kept (`conj_kept`) |
| another multiplier, norms on the same side of 1 | `×a`, `×b` | each end to the same end | kept (`scale_table`) |
| another multiplier, norms on opposite sides of 1 | `×a`, `×b` | each end to the same end | exchanged (`scale_table`) |
| the map run backwards, `×a⁻¹` (`scale_apply_inv_apply`) | `×a`, norm not 1 | each end to the same end | exchanged (`scale_inverse`) |
| the coordinate `1/z`, which also gives `×a⁻¹` (`lm_onePointInv_conj_scale`) | `×a` | `0` to `∞` | kept (`scale_inverse`; an `example` at norm 1) |
| none | `×a`, norm not 1 | `0` to `∞` | exchanged (`scale_inverse`) |
| `ℝ` to `ℚ_[2]` | `×2` | each end to the same end | exchanged (`double_real_q2`) |
| `ℝ` to `ℚ_[2]` | `×2` | `0` to `∞` | kept (`double_real_q2`) |
| `ℝ` to `ℚ_[3]` | `×2` | `0` to `0` | neither: 2 has norm 1 there (`double_real_q3`) |
| the map run backwards | `x ↦ x + 1` over `ℝ` | `∞` to `∞` | attracts both ways (`real_addOne_attracts_both`) |
| `ℝ` to `ℚ_[p]`, any prime `p` | `x ↦ x + 1` | `∞` to `∞` | neither: over `ℚ_[p]` it does not attract (`padic_addOne_not_attracts`) and does not repel (`padic_addOne_not_repels`) |

- § I. If attracting and repelling are exchanged from `p` to `q`, no homeomorphism carrying the one map to the other sends `p` to `q`;
  the second map is injective and `q` is not isolated (`exchanged_no_conj`). The converse fails: the `ℝ` to `ℚ_[2]` row, `0` to `∞`, is
  kept, and `OnePoint ℚ_[2]` and `OnePoint ℝ` are not homeomorphic (`no_homeo_sphere_real`, `ZeroParadox/Givens.lean`).
- § II. The norm decides each end: `0` of `K` attracts iff `‖a‖ < 1` and repels iff `1 < ‖a‖`, and `∞` the reverse
  (`scale_ends_iff`). `scale_table` is the comparison of two such lists, off norm 1.
- § IV. For a nonzero fraction `r` with `|r| ≠ 1`, attracting and repelling are exchanged between `ℝ` and `ℚ_[p]` for at least one prime
  `p`, at both ends (`forced_exchange`). For `|r| > 1` the prime gives `r` norm below 1, so it divides the numerator
  (`exists_padic_norm_lt_one`); for `|r| < 1` it gives norm above 1, so it divides the denominator (`exists_one_lt_padic_norm`). Over any
  number field, if the product of the sizes at the infinite places, with multiplicity, is above 1, some finite place has size below 1
  (`finite_place_lt_one`), by the product formula, also used in `ZeroParadox/Valuation/PlaceForcing.lean`.
- § V. Over `ℝ`, for `m ≠ 0` and `x ≠ 0`, `n` steps of `×m` add `n * log |m|` to `log |x|`. For `|m| < 1` the size tends to 0 and its
  logarithm to `-∞`; for `1 < |m|` both tend to `+∞` (`real_log_step`). On `[0, ∞]` the logarithm sends `0`, `1`, `∞` to `-∞`, `0`, `+∞` and turns `x⁻¹` into `-log x`; 1 is the only
  point equal to its own inverse (`log_ends`). The multipliers of norm 1 are an open set in every `ℚ_[p]` and not in `ℝ`
  (`norm_one_open_padic_not_real`).
- § VI. Seen through `d ↦ 1 / (1 + d)`, `×c` is the Beverton-Holt map `s ↦ ν s / (1 + (ν - 1) s)`, capacity 1 and growth rate `ν = c⁻¹`,
  at every `s` of `K` with `c + (1 - c) s ≠ 0` (`settingStep_formula`). For `c ≠ 1` it fixes exactly 1 and 0. At every `c ≠ 0`, 1 attracts or
  repels as `0` does for `×c`, and 0 as `∞` does (`settingStep_ends_iff`). For `c = 2`, 1 repels over `ℝ` and attracts over `ℚ_[2]`
  (`settingStep_two_charts`). Where the distance of `K` is ultrametric and `‖c‖ < 1`, every orbit not starting at 0 has norm exactly 1 from
  some step on (`settingStep_norm_one`; `c = 2` over `ℚ_[2]`: `q2_settingStep_norm_one`).

`Statement:` INVERSION. Take `×a` with norm not 1. The coordinate `1/z` and running the map backwards both turn it into `×a⁻¹`
(`lm_onePointInv_conj_scale`, `scale_apply_inv_apply`). The first sends `0` to `∞`, and attracting and repelling are kept. The second leaves
`0` and `∞` in place, and at each of them attracting becomes repelling and repelling becomes attracting (`scale_inverse`).

`Statement:` CARRIER. `OnePoint ℝ` and `OnePoint ℚ_[2]` are not homeomorphic (`no_homeo_sphere_real`). Doubling on each are two motions on two
carriers (`double_real_q2`); so are the two maps of § VI for `c = 2` (`settingStep_two_charts`).

## Controls

- Kept and exchanged are not the only outcomes: `×2` over `ℝ` and over `ℚ_[3]` at `0` (`double_real_q3`).
- "At least one prime" in § IV is not "every prime": `2/3` has size below 1 over `ℝ` and over `ℚ_[2]`, and above 1 over `ℚ_[3]` (an `example`).
- `|r| ≠ 1` is needed there: `-1` has norm 1 over `ℝ` and over every `ℚ_[p]` (an `example`).

Axiom footprints: the `PurityCheck` section at the end of the Lean file.

## Not proved here

- § IV for multipliers that are not fractions, or how many primes exchange the two.
- § VI over `ℝ` in continuous time, and any statement about `×c` with a multiplier that itself moves.

## Sources

Searched 2026-12-29. A null result says nothing about what exists.

- § I. That a change of coordinate keeps attracting and repelling is standard. In Lean, over a nontrivially normed field:
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit `147a587f`,
  `PaperLib/Dynamics/Complex/Multiplier/Invariance.lean`, `Function.Semiconj.isAttractingPeriodicPt` and `isRepellingPeriodicPt`. There
  attracting and repelling go by the size of the derivative of the `n`-th iterate. The change of coordinate must be differentiable at the point
  with nonzero derivative, and the `n`-th iterate of the second map differentiable at the image point. Read, not built.
- The map run backwards. M. Choudhuri, G. Faraco and A. K. Yadav, arXiv:2209.05236, p. 2, Definition 1: for an invertible map, a fixed point attracts iff it
  repels for the inverse. Their attracting point has a neighbourhood `U` with compact closure that the map sends into `U`, and the images of `U`
  meet in that point alone. Under the definitions of this page the equivalence fails: for `x ↦ x + 1` over `ℝ`, `∞` attracts both ways
  (`real_addOne_attracts_both`), so it does not repel for the inverse (`not_both`).
- One rational map over `ℝ` and every `ℚ_[p]`. B. Dragovich, A. Khrennikov and D. Mihajlović, "Linear Fractional p-Adic and Adelic
  Dynamical Systems", arXiv:math-ph/0612058, for determinant 1; attracting and repelling go by the size of the derivative. P. 8, if one of the two
  fixed points attracts, the other repels; p. 9, which one does at each place depends on a size there; p. 10, they attract or repel at finitely many
  primes only. Pp. 9-10, Case A, is the map of § VI for every multiplier that is the square of a rational `d` other than 0, 1 and -1: their
  `x / (d (c x + d))` with their `c` equal to `(1 - d²) / d`, compared at the real place and at every prime. `c = 2` of § VI is not a rational square, so it is
  outside that family.
- The nearest table located. T. Ward and Y. Yayama, arXiv:0801.1195, p. 4, Table 1: multiplication by `2 ^ a * 3 ^ b`, stable or unstable in the real, 2-adic and
  3-adic directions. Every row has at least one of each.
- § IV. The product formula is Mathlib's `NumberField.prod_abs_eq_one`. V. Chothi, G. Everest and T. Ward, "S-integer dynamical systems: periodic
  points", J. reine angew. Math. 489 (1997), accepted copy: p. 2, expanding and contracting directions; p. 4, (4), the product formula.
- § IV, the exchange itself. N. D. Burke and I. F. Putnam, "Markov partitions and homology for n/m-solenoids", Ergodic Theory Dynam. Systems 37
  (2017), doi:10.1017/etds.2015.71; pages of the preprint of 14 July 2015. Pp. 2-3: for primes `p < q`, multiplication by `q / p` expands over
  `ℚ_p` and `ℝ` and contracts over `ℚ_q`. P. 3: the same for `n / m`, `2 ≤ m < n` coprime, with all primes of `m` in place of `p` and all primes
  of `n` in place of `q`. P. 4: the inverse system is the one of `m / n`. That is the exchange for `n / m` and `m / n`, at every
  prime dividing `n`. `forced_exchange` gives one prime, for every nonzero fraction with `|r| ≠ 1`, integers and negative fractions included, at both ends of
  `OnePoint`.
- § V. Mathlib's `ENNReal.log`, `ENNReal.log_inv` and `IsUltrametricDist.isOpen_sphere`; the rest is elementary.
- § VI. The Beverton-Holt map and its linear form in the reciprocal are standard in population models. In Lean, over `ℝ`:
  [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) at commit `2424417b`,
  `library/Domains/Biology/Ecology/BevertonHoltCushingHenson.lean`, which cites S. Stević, doi:10.1155/DDNS/2006/37264, for the reciprocal.
  Its theorem assumes growth rate above 1, positive capacities and a positive start; `c = 2` here has growth rate 1/2. Read, not built.
- § VI over both kinds of field. E. T. Aliev and U. A. Rozikov, "Dynamical systems of Möbius transformation: real, p-adic and complex
  variables", arXiv:2304.04001: p. 6, Theorem 2, over `ℝ`, and p. 11, Theorem 10, over `ℂ_p`, for `(x + a) / (b x + c)`. In both, when there are two fixed points in the
  field, orbits off the exceptional points tend to one fixed point or the other according to whether one ratio has size below or above 1, in the absolute value of that field.
  The map of § VI for `c = 2` is their `a = 0`, `b = -1`, `c = 2`.
- § VI over `ℚ_[p]`. C. Liu, arXiv:2501.05682, on the sigmoid Beverton-Holt map `a z ^ N / (z ^ N + 1)`. P. 2, Proposition 1.1, conjugates
  by the reciprocal. Liu treats `N ≥ 2` and credits `N = 1`, for `a ≠ 1` the map of § VI up to a scaling, to A. H. Fan, M. T. Li, J. Y. Yao and D. Zhou, Adv. Math. 214
  (2007), which was not opened here.

Not located as of 2026-12-29: one table asking of each change of chart whether the ends move and whether attracting is kept; and the map of § VI
compared over `ℝ` and `ℚ_[p]` for one rational `c` that is not the square of a rational. Searched as follows: the pinned Mathlib; theoremsearch, informal and formal phrasings; GitHub code search
for Lean, Agda, Rocq and Isabelle; pinned public repositories; Metamath's `set.mm`; Reservoir; local papers; and the open web.
