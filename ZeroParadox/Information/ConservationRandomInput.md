# Conservation of information under computable maps with random input: directions, controls and prior art

Ride-along for `ZeroParadox/Information/ConservationRandomInput.lean`. The Lean file holds the
declarations, the controls and the glosses; this file holds the directions of each implication, the
controls, the prior art and the fences.

Write `C(y | x)` for `condK U y x`, `C(s)` for `plainK U s`, `K(t)` for `plainKNat U t`, `w↾t` for
`cantorPrefix w t`, and `Nat.size t` for the binary length of `t`. Every complexity bound takes an
optimal `U` (`isOptimalConditional U`). A tape is a point of `ℕ → Bool`; ⊥ of `ℕ → Bool` is the
all-false tape.

## What the file states, as conditionals

- § I. `condK_read_le_condK`: if `F` is computable as a map of the pair `(s, x)`, then
  `C(F s x | x) ≤ C(s | x) + c` with one `c` for all `s`, `x`. `condK_read_le_plainK`: the same with
  `C(s)` on the right.
- § II. `tapeCopyState w t x` is `x ++ w↾t`. `condK_le_condK_append`: `C(s | x) ≤ C(x ++ s | x) + c`,
  one `c` for all `s`, `x`. `plainK_le_condK_append`: for each fixed `x`, `C(s) ≤ C(x ++ s | x) + c_x`.
  `copy_within_const`: for each fixed `x`, `C(tapeCopyState w t x | x)` and `C(w↾t)` are within one
  constant of each other, both ways, for every tape and every `t`. `MLRandom_copy_breaks_count`: if
  `w` is Martin-Löf random for the fair coin, then at every `x` no `c` has
  `C(tapeCopyState w t x | x) ≤ K(t) + c` for all `t`. `bot_copy_within_count`: at ⊥ of `ℕ → Bool`
  one `c` keeps that bound for all `t` and `x`. `copy_within_count_of_computable`: if the prefix map
  `n ↦ w↾n` is computable, one `c` (depending on `w`) keeps that bound for all `t` and `x`; the
  `example` after it states that a Martin-Löf random fair tape fails this hypothesis.
- § III. `tapeSuccesses w t` counts the `true` bits in `w↾t` and is at most `t` (`tapeSuccesses_le`).
  `clock_vs_copy`: if `f` is computable and `w` is Martin-Löf random for the fair coin, then the run
  firing `f` once per success stays within `Nat.size t + c` of its start for all `t`, `x`, and the copy
  run breaks every `K(t) + c` at every `x`. `MLRandom_copy_breaks_size`: under the same randomness
  hypothesis, at every `x` no `c` has `C(tapeCopyState w t x | x) ≤ Nat.size t + c` for all `t`.
  `clock_vs_copy_size`: the two runs against that one bound `Nat.size t + c`, the clock within it and
  the copy breaking it at every `x`.
- § IV. `ensemble_copy_has_heavy_branch`: one `c` such that at every depth `t` and start `x` some
  string `s` of length `t` has `t ≤ C(x ++ s | x) + c`.

The clock half is `condK_iterate_le` and `condK_iterate_le_size`
(`ZeroParadox/Computability/IterateComplexity.lean`) applied at the count. The `example` in § III
instantiates `condK_iterate_le` at `n := N w t` for every count function `N`, computable or not; it is
not re-declared. `K(n) ≤ Nat.size n + c` is the library's `plainKNat_le_length` with `programLength`
the list length, and is not re-declared.

## Directions

- § I runs from computability of `F` to the bound. Read backwards: a map breaking the bound is not
  computable. The CONTROL after `condK_read_le_plainK` is such a map.
- `plainK_le_condK_append` runs the other way only because the copy is invertible given `x` (drop the
  first `|x|` symbols). The clock coupling is a map of the tape through its count, which is not
  injective on tapes; the second `example` of § III states that equal counts give equal clock states,
  and the `example` at the end of § II states that the copy separates tapes with different prefixes.
- `MLRandom_copy_breaks_count` and `MLRandom_copy_breaks_size` run from randomness of the tape to
  failure of the bounds `K(t) + c` and `Nat.size t + c`. `copy_within_count_of_computable` runs from
  computability of the prefix map to the bound `K(t) + c`. Read backwards: a tape whose copy breaks
  `K(t) + c` has a non-computable prefix map, and a tape whose copy keeps `K(t) + c` (or
  `Nat.size t + c`) is not Martin-Löf random for the fair coin. Tapes that are neither computable nor
  random are not decided by these theorems.
- `clock_vs_copy_size` puts both runs on one ruler, `Nat.size t + c`; `clock_vs_copy` measures the copy
  against `K(t) + c`, which is at most `Nat.size t` plus a constant (`plainKNat_le_length`), so the
  `Nat.size` form is the stronger statement about the copy. The clock conjunct of both holds for every
  tape (the last `example` of § IV); only the copy conjunct uses randomness.
- `clock_vs_copy` is a conjunction over ONE tape. Which conjunct applies to a given process is the
  coupling, and the coupling is a modelling choice written into the statement: "the coin only decides
  how many times `f` fires" is the term `f^[tapeSuccesses w t] x`, and "the run writes the coin bits"
  is the term `tapeCopyState w t x`. No theorem here derives either coupling.

## Controls

- A non-computable `F`: at a Martin-Löf random fair `w`, `(s, x) ↦ w↾|s|` breaks the bound of `condK_read_le_condK`
  (the `example` after `condK_read_le_plainK`, through `MLRandom_prefix_breaks_bridge` and
  `const_prefix_within_const`). The first unjustified step without computability is "a decompressor
  can apply `F` to its output".
- Uniformity in `x` of `plainK_le_condK_append`: no single `c` serves every start (the `example` after
  it: at `x = s` the right side is bounded through `condK_self` and `condK_map_le`, the left side is
  not, by `exists_incompressible_string`). A start that already holds the bits makes the copy free.
- ⊥ of `ℕ → Bool`: the copy run keeps `K(t) + c` (`bot_copy_within_count`); so does every tape with a
  computable prefix map (`copy_within_count_of_computable`). Randomness of the tape is sufficient for
  § III's conjunct about the copy, and the copy alone does not break the bound. A tape neither computable
  nor random also breaks it, by a chain not elaborated here: a copy keeping `K(t) + c` at some `x` gives
  `C(w↾t) ≤ log t + c'` (`plainK_le_condK_append`, `plainKNat_le_length`), which forces `w` computable
  (SUV Problem 49, p. 42, read in the PDF; the library's `computable_of_plainK_prefix_le_log`,
  `KolmogorovMathlib/Complexity/InfiniteSequences/PrefixComplexity.lean`, statement read at the pin,
  module without an `.olean` in this build). Its `seqPrefix w n` and `w↾n` are the same first `n` bits
  (scratch probe, 2026-12-01).
- The clock on the whole ensemble: every tape keeps `Nat.size t + c` (the last `example` of § IV), so
  no branch is heavy for the clock, against `ensemble_copy_has_heavy_branch` for the copy.
- Computability of the step `f` in the clock half: `exists_step_not_condK_iterate_le`
  (`ZeroParadox/Computability/IterateComplexity.lean`). Optimality of `U`: `codeAvoiding_reverse_holds`
  (`ZeroParadox/Valuation/KolmogorovValuation.lean`). Neither is rebuilt here.

## Prior art (2026-12-01)

- Textbook home of § I, read in the PDF: A. Shen, V. A. Uspensky and N. Vereshchagin, *Kolmogorov
  Complexity and Algorithmic Randomness* (AMS, 2017), Theorem 18 (p. 34). Its third inequality,
  `C(f(x, y) | y) ≤ C(x | y) + O(1)` for computable `f`, is `condK_read_le_condK`; its first,
  `C(x | y) ≤ C(x) + O(1)`, is the `condK_le_plainK` step of `condK_read_le_plainK`.
- kolmogorov-complexity-lean at the pin, source read: `condK_map_le`
  (`KolmogorovMathlib/Complexity/Properties.lean`), `C(f x | y) ≤ C(x | y) + c` for one-argument
  computable `f`; § I is its two-argument form, where `F` may read the condition.
  `condK_partrec_cond_map_le` (`KolmogorovMathlib/AlgorithmicStatistics/BoundedLists/OmegaPrefix/Part01.lean`):
  for an optimal `V` and a partial recursive `g` of the condition `y` and a program `p`, one `C` has
  `condK V w y ≤ |p| + C` whenever `w ∈ g y p`; it reads the condition, and bounds by the length of a
  program rather than by a conditional complexity. `plainKNat_le_length`
  (`KolmogorovMathlib/Complexity/NatComplexity.lean`). The ensemble-level standard form, statements
  read, modules not built here so not elaborated:
  `KolmogorovMathlib/Complexity/Information/RandomConservation.lean`, whose module docstring is titled
  "Conservation of information under random processes", with `randomPair_probability_bound` (the library's
  "Exercise 59(a)": if `Pr_r[C(y | ⟨r, x⟩) ≤ k] ≥ 2^-l` over uniform `n`-bit `r`, then
  `C(y | ⟨n, ⟨l, x⟩⟩) ≤ k + l + c`) and `condK_le_condK_pair_add_two_plainK`
  (`C(y | x) ≤ C(y | ⟨w, x⟩) + 2C(w) + c`); and
  `KolmogorovMathlib/Complexity/Information/ConservationBounds.lean`, with
  `relativized_conservation_compose` (the relativized deterministic statement) and
  `levin_information_conservation` (Exercise 59, the probabilistic conservation law, with mutual
  information `info`). SUV, p. 45 (read in the PDF), after Problem 59: "conservation laws for
  information (about something) in algorithmic or random processes". This file is one tape at a time; the library's
  results are over the uniform ensemble.
- Literature, statement text through theoremsearch, PDFs not read. A. Kozachinskiy and M. Vyalyi,
  arXiv 1902.07175, Proposition 6: `C(f(x, y) | y) ≤ C(x | y) + O(1)` for computable `f`, the statement
  of `condK_read_le_condK`. S. Epstein, "On the Algorithmic Information Between Probabilities", arXiv
  2303.07296: Theorem 1 is the computable-channel form over finite sequences, `i(fp : q) <+ i(p : q)`;
  Theorems 4 and 5 are the random-transition form, `I(ΛP : Q) <+ I(P : Q)` for a computable random
  transition `Λ`.
- GitHub code search, 2026-12-01, `-repo:timbrigham/ZeroParadox`. Lean `"conservation of information"
  Kolmogorov` (4 hits, `incomplete_results: false`, all in AlexeyMilovanov/kolmogorov-complexity-lean,
  the pinned library's upstream: the two modules above, `KolmogorovMathlib/Complexity/Information.lean`,
  and Exercise 58 in `KolmogorovMathlib/Complexity/IncompressibleStrings/Deficiency.lean`). Lean `condK_map_le` (21, `false`): the
  library, and corpetty/information-book at commit 95a47fa, source read at that commit:
  `formal/Complexity/Conditional.lean` has `Conditional.condK_map_le` (`K(f x | x) ≤ c` for computable
  `f`) and `Conditional.K_iterate_le` (`K(fᵗx) ≤ K(x) + K(t) + c` for computable `f`), both in prefix
  complexity on that repository's universal prefix machine, the second the clock-half bound in
  unconditional prefix form; `formal/Complexity/Dynamics.lean` has `Dynamics.K_iterate_le`, a bound in
  a purpose-built description system `iterate S f` whose cost is `S.cost + Nat.size t`, and that
  file's own review note says the universal-machine form `K(fᵗx) ≤ K(x) + log t + c` is false there
  (`Limits.not_iterate_bound_kolmogorov`). Lean `K_iterate_le` (12, `false`): the same
  repository plus unrelated cardinality lemmas. Lean `"randomized" "Kolmogorov" "conditional
  complexity"` (1, `false`, the library's root file). Lean `condK random tape iterate` excluding the
  library (0, `false`). Lean `"Martin-Löf random" condK` excluding the library (0, `false`). Agda
  `Kolmogorov complexity computable map conditional` (0, `false`); Agda `Kolmogorov complexity
  conservation randomized` (0, `false`); literate Agda `Kolmogorov complexity agda` with `extension:md`
  (390, `false`, first ten unrelated prose); `"Kolmogorov" "conditional complexity" agda` with
  `extension:md` (0, `false`). Coq `Kolmogorov complexity Lemma Qed` (8, `false`, none on conditional
  complexity or conservation); Coq `conditional Kolmogorov complexity computable Lemma Qed` (0,
  `false`). Isabelle `Kolmogorov complexity` (1, `false`, an informal remark in a P-vs-NP attempt);
  Isabelle `Kolmogorov conditional complexity theorem` (0, `false`). The known-adjacent repositories of
  `tools/process/prior-art.md` § 2-CS not read: their listed overlaps do not include complexity.
- Other rungs: corpus grep of `ZeroParadox/` for every declaration name here and for `successes`,
  `copyState` (no prior declaration). `exact?` on the shapes of `condK_read_le_condK`,
  `condK_le_condK_append` and `plainK_le_condK_append` at the pin, run with the two imports of this file
  only: each "could not close the goal". theoremsearch: two informal phrasings (the two-argument map
  bound; probabilistic conservation of mutual information) and one with `formality: "formal"` (complexity of an iterate against the step
  count: Mathlib computability lemmas only). LeanExplore: two phrasings, no Kolmogorov hit. Reservoir
  `kolmogorov`: the pinned library and an unrelated extension-theorem package. Each null is evidence
  about its query only.

## Footprints (2026-12-01, `#print axioms`)

`tapeCopyState`, `tapeSuccesses`: no axioms. `tapeSuccesses_le`: `[propext]`. Every other declaration,
the three added 2026-12-01 included (`copy_within_count_of_computable`, `MLRandom_copy_breaks_size`,
`clock_vs_copy_size`): `[propext, Classical.choice, Quot.sound]`. Where the choice enters is not traced
here.

## Fences

- `Reading:` (Tim's) the coin as a variable internal to the run that is invisible from outside, a
  universe-local variable. What the file proves is narrower: under the clock coupling the state given
  the start costs at most `Nat.size t + c` for every tape, and under the copy coupling it costs `C(w↾t)`
  up to a constant that depends on the start `x`. The `Reading:` is not a theorem here, and it is not a
  statement about hidden variables in physics.
- Information here is relative to the condition: the uniformity CONTROL of § II shows a start holding
  the bits makes them free. Which condition an observer holds is not modelled.
- No statement here integrates against `fairTape` or gives the `fairTape` mass of a set; the fair coin
  enters only through the hypothesis `MLRandom (trials (1 / 2) _)`. The ensemble statement of § IV
  quantifies over the `2 ^ t` strings of length `t`.
