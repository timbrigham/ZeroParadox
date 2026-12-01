# Iterates and the pole corners: which way the Kolmogorov bound runs

Directions, controls, scope and prior art for `ZeroParadox/Computability/IterateComplexity.lean`. The Lean
file holds the declarations and their glosses. `K` is plain Kolmogorov complexity (`Kolmogorov.plainK`,
kolmogorov-complexity-lean), `K(· | ·)` conditional complexity (`Kolmogorov.condK`), `K(n)` is
`plainKNat U n`, and `U` is an optimal decompressor throughout.

## The iterate bound (§ I, § II)

| Statement | Holds? | Declaration | Hypotheses |
|---|---|---|---|
| `K(f^[n] x \| x) ≤ K(n) + c`, all `n`, `x` | yes | `condK_iterate_le` | `f : BitString → BitString` computable |
| the same through a code `enc` with left inverse `dec` | yes | `condK_iterate_le_of_code` | `enc`, `dec`, `f` computable, `dec ∘ enc = id` |
| `K(f^[n] x \| x) ≤ Nat.size n + c` | yes | `condK_iterate_le_size` | `f` computable |
| for every `C` some `n` has `K(f^[n] x \| x) + C ≤ n`, every `x` | yes | `condK_iterate_add_le_steps` | `f` computable |
| `K(f^[n] x \| x) ≤ c` (no `K(n)` term) | no | `not_condK_succ_iterate_bounded` | successor on ℕ, every `U` |
| `K(f^[n] x \| x) ≤ K(n) + c` for every step | no | `exists_step_not_condK_iterate_le` | some `f`, not computable |

`Statement:` `condK_iterate_le` runs `U` with the empty condition to print `Nat.bits n`, then runs `f`
that many times from the condition `x` (`iterateDecomp`); optimality turns that decompressor into an
additive constant. The arrow runs from a description of the step count `n` to the iterate, given the
start: after `n` steps the output holds no more than the start plus `K(n)` bits.
`Nat.size n` is the binary length of `n` (`Nat.size_eq_bits_len`).

`Statement:` `condK_iterate_add_le_steps` sets the step count against the bound: the number of steps
grows past the conditional complexity of where they lead by any margin `C`.

`Reading:` running time accumulates without bound while the information the run adds to its start is
at most `K(n) + c`. This is the formal core of the phrase "computation creates running time, not
information". Bennett's logical depth, below, is a different quantity: it is a running time of
near-shortest programs, and no theorem here bounds or computes it.

The `K(n)` term is needed: for the successor on ℕ coded by `Nat.bits`, from `0`, the conditional
complexity of the `n`-th iterate given the start is exactly `K(n)` (`condK_succ_iterate_zero`), so it
is unbounded (`not_condK_succ_iterate_bounded`). The `example` after it states both the bound (through
`condK_iterate_le_of_code`) and the equality, so the bound is met for that step.

## Both bounds, or one (§ III)

| Statement | Holds? | Declaration | Hypotheses |
|---|---|---|---|
| `K(g n) ≤ K(n) + c` | yes | `code_bridge_cases`, first conjunct | `g : ℕ → BitString` computable |
| `K(n) ≤ K(g n) + c` | yes | `plainK_code_within_const_of_leftInverse` | computable `h` with `h (g n) = n` |
| `K(n) ≤ K(g n) + c` | no | `code_bridge_cases`, third conjunct | a fibre of `g` infinite |

The third row is `not_plainKNat_le_plainK_code` (`ZeroParadox/Valuation/KolmogorovValuation.lean`
§ VIII). The first is `plainK_code_le_plainKNat`, same section. The `example` after `code_bridge_cases`
instantiates the two branches: `Nat.bits` with left inverse `decodeBits`, and the constant map `_ ↦ []`.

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
- `Reading:` a correspondence between the four corners and "the four ways information can move" is not
  proved here. What is proved is the single statement above: on the letterwise action, bijective
  corner iff the bound runs both ways. Whether the two collapses read as "the zero pole" and "the
  infinity pole" of information is interpretation.

## Two directions, and the other chart

- The forward bound (object to image) holds for all four corners and every computable map. The
  reverse bound (image back to object) is the one that separates them.
- Run backwards, the collapse's one-way arrow is the decompression of `replicate n b` back to `w`: it
  needs about `n` further bits, and that is the failure `not_plainK_le_plainK_replicate` measures.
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

## Footprints (2026-12-01, `#print axioms`)

`iterateDecomp`, `poleBit`, `bitPole`, `cornerWord`: no axioms. `exists_size_add_lt` and the four
`cornerWord_*` equations: `[propext, Quot.sound]`. Every other theorem: `[propext, Classical.choice,
Quot.sound]`; where the choice enters is not traced here.

## Prior art (2026-12-01)

- Standard name: the forward bounds are instances of "complexity does not increase under a computable
  map", `K(f(x)) ≤ K(x) + O(1)` (Shen, Uspensky and Vereshchagin, Theorem 3, and Ferbus-Zanda and
  Grigorieff, arXiv 0801.0289, Proposition 7, both as cited in
  `ZeroParadox/Valuation/KolmogorovValuation.md`), applied to the map `(n, x) ↦ f^[n] x`. The
  computable-inverse case of § III and § IV matches Proposition 7 part 2 (`K(f(x)) = K(x) + O(1)` for
  injective `f`) and P. W. Adriaans, arXiv 1809.09871, Lemma 3 (computable bijection with computable
  inverse, both bounds); statement text through theoremsearch only, PDFs not retrieved.
- Unbounded fibre size against the complexity drop: A. Alpeev, arXiv 1212.1901, Proposition 5
  (`log |f⁻¹(x)| ≥ C(y) − C(x) − O(log |C(y) − C(x)|)` for computable `f`, `x = f(y)`), statement text
  only. It runs from a complexity gap to a large fibre, the converse direction of § IV's failure.
- Logical depth: C. H. Bennett, "Logical depth and physical complexity" (1988), the slow-growth law,
  named from the literature and not read. theoremsearch returned depth statements of Antunes, Souto,
  Teixeira and Vitányi (arXiv 1301.4451, 1310.6976) and Antunes, Matos, Souto and Vitányi (arXiv
  0809.2546), statement text only; none is the iterate bound.
- kolmogorov-complexity-lean at the pin, read: `condK_map_le`, `condK_comp`, `plainK_map_le`
  (`KolmogorovMathlib/Complexity/Properties.lean`), `plainKNat_invariance`, `exists_plainKNat_gt`
  (`NatComplexity.lean`), `exists_incompressible_string` (`Incompressibility.lean`). `condK_map_le`
  maps the described string only and cannot feed the condition into the map, so the iterate bound goes
  through optimality directly with `iterateDecomp`. A grep of the package for `iterate` returned no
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
  lemmas only. A formal iterate bound of this shape: not located as of 2026-12-01, searched as above.
