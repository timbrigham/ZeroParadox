# Iterates and the pole corners: which way the Kolmogorov bound runs

Directions, controls, scope and prior art for `ZeroParadox/Computability/IterateComplexity.lean`. The Lean
file holds the declarations and their glosses. `K` is plain Kolmogorov complexity (`Kolmogorov.plainK`,
kolmogorov-complexity-lean), `K(· | ·)` conditional complexity (`Kolmogorov.condK`), `K(n)` is
`plainKNat U n`, and `U` is a decompressor (`Kolmogorov.Map`). Every row and `Statement:` below that
mentions `K` takes `U` optimal (`isOptimalConditional U`) as a hypothesis, except
`condK_succ_iterate_zero` and `not_condK_succ_iterate_bounded`, which hold for every `U`.

## The iterate bound (§ I, § II)

| Statement | Holds? | Declaration | Hypotheses |
|---|---|---|---|
| `K(f^[n] x \| x) ≤ K(n) + c`, all `n`, `x` | yes | `condK_iterate_le` | `f : BitString → BitString` computable |
| the same through a code `enc` with left inverse `dec` | yes | `condK_iterate_le_of_code` | `enc`, `dec`, `f` computable, `dec ∘ enc = id` |
| the same with `enc := Nat.bits ∘ encode` | yes | the first `example` after `condK_iterate_le_of_code` | `[Primcodable α]`, `[Inhabited α]`, `f` computable |
| the same on every `Primcodable` carrier | yes | the second `example` after `condK_iterate_le_of_code` | `[Primcodable α]`, `f` computable |
| `K(f^[n] x \| x) ≤ Nat.size n + c` | yes | `condK_iterate_le_size` | `f` computable |
| for every `C` some `n` has `K(f^[n] x \| x) + C ≤ n`, every `x` | yes | `condK_iterate_add_le_steps` | `f` computable |
| `K(f^[n] x \| x) ≤ c` (no `K(n)` term) | no | `not_condK_succ_iterate_bounded` | successor on ℕ, every `U` |
| `K(f^[n] x \| x) ≤ K(n) + c` for every step | no | `exists_step_not_condK_iterate_le` | some `f`, not computable |

`Statement:` `condK_iterate_le` runs `U` with the empty condition to print `Nat.bits n`, then runs `f`
that many times from the condition `x` (`iterateDecomp`); optimality turns that decompressor into an
additive constant. The arrow runs from a description of the step count `n` to the iterate, given the
start: given the start, the output after `n` steps needs at most `K(n) + c` further bits. The bound is
conditional; the unconditional form `K(f^[n] x) ≤ K(x) + K(n) + c` is not what is proved here.
`Nat.size n` is the binary length of `n` (`Nat.size_eq_bits_len`).

`Statement:` `condK_iterate_add_le_steps` sets the step count against the bound: the number of steps
grows past the conditional complexity of where they lead by any margin `C`.

`Reading:` the step count `n` grows without bound while the information the run adds to its start is
at most `K(n) + c`, so the bound limits the information added and does not say none is added, since
`K(n)` is itself unbounded. The step count is not running time: a computable step may take any number
of machine steps. Bennett's logical depth, below, is a running time of near-shortest programs, and no
theorem here bounds or computes it.

The `K(n)` term is needed: for the successor on ℕ coded by `Nat.bits`, from `0`, the conditional
complexity of the `n`-th iterate given the start is exactly `K(n)` (`condK_succ_iterate_zero`), so it
is unbounded (`not_condK_succ_iterate_bounded`). The `example` after it states both the bound (through
`condK_iterate_le_of_code`) and the equality, so the bound is met for that step.

The copy-coupling counterpart is `clock_vs_copy` (`ZeroParadox/Information/ConservationRandomInput.lean`
§ III): with the step count set to the successes of a Martin-Löf random fair tape,
`condK_iterate_le_size` keeps the iterate within `Nat.size` of the success count plus `c`, which
`Nat.size_le_size` and `tapeSuccesses_le` lift to `Nat.size t + c`, while a run appending the tape's first
`t` bits to its start breaks every `K(t) + c`.

## Both bounds, or one (§ III)

| Statement | Holds? | Declaration | Hypotheses |
|---|---|---|---|
| `K(g n) ≤ K(n) + c` | yes | `code_bridge_cases`, first conjunct | `g : ℕ → BitString` computable |
| `K(n) ≤ K(g n) + c` | yes | `plainK_code_within_const_of_leftInverse` | computable `h` with `h (g n) = n` |
| `K(n) ≤ K(g n) + c` | no | `code_bridge_cases`, third conjunct | a fibre of `g` infinite |

The third row is `not_plainKNat_le_plainK_code` (`ZeroParadox/Valuation/KolmogorovValuation.lean`
§ VIII). The first is `plainK_code_le_plainKNat`, same section. The `example` after `code_bridge_cases`
instantiates two branches: `Nat.bits` with left inverse `decodeBits`, and the constant map `_ ↦ []`.
The `Nat.bits` bound back holds with `c = 0` for every `U`, since `plainKNat U n` is defined as
`plainK U (Nat.bits n)`. The second `example` exercises the left-inverse branch where it is not
definitional: `n ↦ List.replicate n false` with left inverse `List.length`.

## The four pole corners on bit strings (§ IV)

`cornerWord f` applies `f : Pole → Pole` to each letter of a bit string, reading `false` as `zero` and
`true` as `infty` (`poleBit`, `bitPole`).

`Statement:` `pole_corner_kolmogorov`: for every `f : Pole → Pole`, `K(cornerWord f w) ≤ K(w) + c`; and
`K(w) ≤ K(cornerWord f w) + c` for some `c` and all `w` iff `f` is bijective. With
`Pole.reversibility_split` (the `example` after it) this is: the bound back holds for `cornerId` and
`swap` and fails for `cornerZero` and `cornerInfty`.

The proof cases on `Pole.four_corners_exhaustive`. `cornerWord cornerId` is the identity and
`cornerWord swap` is its own inverse (`cornerWord_swap_swap`), so for the two bijective corners the
inverse map is computable and the bound back is the forward bound applied to it. The two collapses
send `w` to `List.replicate w.length b` (`cornerWord_cornerZero`, `cornerWord_cornerInfty`), and
`not_plainK_le_plainK_replicate` shows the bound back fails: at length `2 ^ k` an incompressible `w`
(`exists_incompressible_string`) has `K(w) ≥ 2 ^ k`, while `List.replicate (2 ^ k) b` is computed from
`k` and has complexity at most `k + c`.

### What instantiates, and what does not

- The corners live on the two-point type `Pole`. Every fibre of a map out of a finite type is finite,
  so `not_plainKNat_le_plainK_code` and the third row of § III, which need an infinite fibre, do not
  apply to any `f : Pole → Pole` itself. The corners enter only through `cornerWord`, their letterwise
  action on bit strings, and `pole_corner_kolmogorov` is stated there.
- Even there the fibres are finite (the `example` CONTROL at the end of § IV: a fibre of
  `cornerWord cornerZero` lies in the strings of one length). What fails the bound back for the
  collapses is unbounded fibre SIZE (`2 ^ n` strings of length `n` share one image), not an infinite
  fibre. The two failures in this file have different mechanisms: § III by an infinite fibre of a map
  out of ℕ, § IV by fibres of unbounded finite size.
- What a collapsing corner's image costs: the zero corner sends `w` to the length-`|w|` prefix of the
  all-false tape, ⊥ of `ℕ → Bool`, and the infinity corner to the length-`|w|` prefix of the all-true
  tape, ⊤ of `ℕ → Bool`; each image is within one constant of `K(|w|)` both ways (the first two of the
  three `example`s after `pole_corner_kolmogorov` in
  `ZeroParadox/Computability/ComputationCannotBe.lean` § XIII, one per collapsing corner, through
  `const_prefix_within_const` at `false` and at `true`, `ZeroParadox/Information/EnsembleTape.md` § II).

## Two directions, and the other chart

- The forward bound (object to image) holds for all four corners and every computable map. The
  reverse bound (image back to object) is the one that separates them.
- Run backwards, the collapse's one-way arrow is the decompression of `replicate n b` back to `w`.
  `not_plainK_le_plainK_replicate` states that no constant `c` has `K(w) ≤ K(replicate |w| b) + c` for
  all `w`; how many further bits are needed is not stated.
- Under `swap`, conjugation exchanges the two collapses (`Pole.swap_conj`), and the two collapse
  cases of `pole_corner_kolmogorov` are the same lemma at `b = false` and `b = true`: INVARIANT under
  that exchange.

## Controls

- `exists_step_not_condK_iterate_le` and the `example` after it: a step built by choice from
  `exists_incompressible_string` breaks the iterate bound at `n = 1` and is not computable, so the
  computability hypothesis of `condK_iterate_le` cannot be dropped. First unjustified step without it:
  `iterateDecomp U f` is no longer partial recursive, so optimality gives no constant.
- `not_condK_succ_iterate_bounded`: dropping the `K(n)` term fails for the successor.
- The constant map `_ ↦ []` in § III, and the finite-fibre `example` in § IV, above.

## Fences

- The first conjunct of `code_bridge_cases` is the forward bound, unconditional for computable
  `g : ℕ → BitString`. The second and third are sufficient conditions on the bound back, not a
  classification. A computable injective `g` whose range is not decidable has no infinite fibre and
  no total computable left inverse (with one, `y ∈ range g` iff `g (h y) = y` would be decidable), so
  neither applies to it; its bound back is covered in the literature through a partial computable
  inverse (Ferbus-Zanda and Grigorieff, Proposition 7 part 2, below), and is not formalized here.
  § IV's collapses are maps on bit strings, not maps out of ℕ, so they are outside the type of
  `code_bridge_cases`.
- A correspondence between the four corners and ways information can move is not proved here. What
  is proved is `pole_corner_kolmogorov`: on the letterwise action, the bound back holds iff the corner
  is bijective.

## Footprints (2026-12-01, `#print axioms`)

`iterateDecomp`, `poleBit`, `bitPole`, `cornerWord`: no axioms. `exists_size_add_lt` and the four
`cornerWord_*` equations: `[propext, Quot.sound]`. Every other theorem: `[propext, Classical.choice,
Quot.sound]`; where the choice enters is not traced here.

## Prior art (2026-12-01)

- Standard name: the iterate bound `condK_iterate_le` is an instance of Shen, Uspensky and
  Vereshchagin, Theorem 18 (pp. 34-35, read in the PDF), where `C` is plain complexity, this page's `K`:
  its third inequality, `C(F(x, y) | y) ≤ C(x | y) + O(1)` for computable `F`, taken at
  `F(n, y) := f^[n] y` (computable by `computable_iterate`, § I), then its first,
  `C(x | y) ≤ C(x) + O(1)`, give `C(f^[n] y | y) ≤ C(n) + O(1)`, with `n` coded as `Nat.bits n`.
  The forward bounds of § III and § IV (the first conjunct of `code_bridge_cases`, the
  forward conjunct of `pole_corner_kolmogorov`) are instances of `K(f(x)) ≤ K(x) + O(1)` for
  computable `f` (the same book, Theorem 3, p. 5, read in the PDF; Ferbus-Zanda and Grigorieff,
  arXiv 0801.0289, Proposition 7 part 1, as cited in `ZeroParadox/Valuation/KolmogorovValuation.md`).
  The computable-inverse case of § III and § IV matches Proposition 7 part 2 (`K(f(x)) = K(x) + O(1)` for
  injective `f`) and P. W. Adriaans, arXiv 1809.09871, Lemma 3 (computable bijection with computable
  inverse, both bounds); statement text through theoremsearch only, PDFs not retrieved.
- Unbounded fibre size against the complexity drop: A. Alpeev, arXiv 1212.1901, Proposition 5
  (`log |f⁻¹(x)| ≥ C(y) − C(x) − O(log |C(y) − C(x)|)` for computable `f`, `x = f(y)`), statement text
  only. It runs from a complexity gap to a large fibre, the converse direction of § IV's failure.
- Information added by deterministic computation: P. Adriaans, "Differential information theory",
  arXiv 2111.04335, statement text through theoremsearch only, PDF not retrieved: a theorem stating
  that the maximum differential information a deterministic Turing machine generates in time `t` is
  `log₂ t`, reached by the unary counter, and a lemma stating that the descriptive complexity of a
  deterministic computation's output after halting is at most one bit above that at the start. Both
  are informal statements about Turing-machine runs, the first in machine time `t`, not about the step
  count of a computable map; adjacent to § I and to the successor control.
- Logical depth: C. H. Bennett, "Logical depth and physical complexity" (1988), the slow-growth law,
  named from the literature and not read. theoremsearch returned depth statements of Antunes, Souto,
  Teixeira and Vitányi (arXiv 1301.4451, 1310.6976) and Antunes, Matos, Souto and Vitányi (arXiv
  0809.2546), statement text only; none is the iterate bound.
- kolmogorov-complexity-lean at the pin, read: `condK_map_le`, `condK_comp`, `plainK_map_le`
  (`KolmogorovMathlib/Complexity/Properties.lean`), `plainKNat_invariance`, `exists_plainKNat_gt`
  (`NatComplexity.lean`), `exists_incompressible_string` (`Incompressibility.lean`). `condK_map_le`
  maps the described string only and cannot feed the condition into the map.
  `condK_partrec_cond_map_le` (`KolmogorovMathlib/AlgorithmicStatistics/BoundedLists/OmegaPrefix/Part01.lean`) feeds the
  condition `y` into a partial recursive `g y p`, and bounds `condK V w y` by the length of the
  program `p`, not by a conditional complexity. The iterate bound goes through optimality directly
  with `iterateDecomp`. A grep of the package for `iterate` returned no
  iterate lemma. `condK_triangle` (`ConditionalComplexity/Continuity.lean`) carries a logarithmic term
  and is not used.
- Mathlib: `Primrec.nat_iterate` exists; a `Computable` iterate lemma was not located as of
  2026-12-01 (grep of `Mathlib/Computability` for `theorem nat_iterate`), so `computable_iterate` is
  built from `Computable.nat_rec`.
- `exact?` on the iterate bound, the bound back under a left inverse, the `replicate` failure and the
  `Computable₂` iterate, with `KolmogorovValuation` and `PoleCorners` imported: all four "could not
  close the goal". A null is about the probe.
- GitHub code search: `"logical depth" language:Lean` (35, first page: circuit depth in
  SamuelSchlesinger/complexitylib-v1 and google/anneal, not Bennett's notion); `Kolmogorov iterate
  language:Lean` (137, first page: Kolmogorov-Sinai entropy, none algorithmic); `"logical depth"
  Kolmogorov` in Coq, Isabelle, Agda (0); `"Kolmogorov complexity" language:Isabelle` (1, prose).
- LeanExplore "Kolmogorov complexity of iterate of computable function": iterate and computability
  lemmas only.
- Closest formal neighbour, returned by GitHub code search `iterate Kolmogorov condK computable
  extension:lean -repo:timbrigham/ZeroParadox` (21 hits on 2026-12-01, `incomplete_results: false`):
  corpetty/information-book at commit `95a47fa946ecd417c1c7cb9cdfe55e4a5a25b0c5`, source read at that
  commit, not elaborated here. `formal/Complexity/Conditional.lean`: `Conditional.K_iterate_le`, for
  computable `f : ℕ → ℕ`, `K(f^[t] x) ≤ K(x) + K(t) + c`, with `K` that library's complexity for its
  universal prefix machine; `K_iterate_le_log`, the same with `2 log₂ (t + 1)` in place of `K(t)`;
  `iterate_computable`, computability of `n ↦ f^[n.unpair.1] n.unpair.2`, the counterpart of
  `computable_iterate`; `condK_map_le`, `K(f x | x) ≤ c` for computable `f`.
  `formal/Complexity/Limits.lean`: `Limits.not_iterate_bound_kolmogorov`, for that library's universal
  interpreter no `c` gives `K(tick^[t] x) ≤ K(x) + Nat.size t + c`, the form with no delimiter.
  What this file adds beside it: a Lean statement of the conditional form `K(f^[n] x | x) ≤ K(n) + c`
  (the start as the condition, not `K(x)` added), plain complexity over kolmogorov-complexity-lean, a
  bit-string or coded carrier, and the successor equality `condK_succ_iterate_zero` as the control
  that the `K(n)` term is attained.
- cslib-community/cslib-frontier `CslibFrontier/Computability/Kolmogorov/Uncomputability.lean` lists
  `exists_complexity_universal_comp_le` (`K(f x) ≤ K(x) + O(1)` for computable `f`), the one-map form
  of the forward bound; code-search snippets only, as recorded in
  `ZeroParadox/Valuation/KolmogorovComputableBounds.md`, not read at a commit.
- A formal statement of the conditional form `K(f^[n] x | x) ≤ K(n) + c`: not located as of
  2026-12-01, searched as follows: the searches above, the `language:Lean` queries and the
  `extension:lean` query. Repositories reached only as code-search snippets were not read at an
  archive (no download), so no "none located" is recorded for them.
