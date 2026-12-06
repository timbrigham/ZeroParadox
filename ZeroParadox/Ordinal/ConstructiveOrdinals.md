# ZP-N, the ε₀ snap on ordinal notations: the probe, the result and its fences

Ride-along documentation for [`ZeroParadox/Ordinal/ConstructiveOrdinals.lean`](ConstructiveOrdinals.lean).
The Lean file holds the declarations, the Engineer's Take and a statement per declaration; this file holds
the probe, the result, its fences, the scope and the prior art. Where the two would overlap, **the Lean is
authoritative**.

## The probe

The probe (2026-06-15) showed that ZP-L's `Classical.choice` at ε₀ is *inherited* from Mathlib's classically-built `Ordinal` machinery (the order
instance and the operations, NOT the type, which measures `[propext, Quot.sound]`), but the
syntactic notation substrate (`ONote.cmp`) is choice-free (`propext`-only). Its `Ordinal`-side
measurements are reprinted by the purity blocks of `ZeroParadox/Ordinal/OrdinalChoiceEssential.lean` and
`ZeroParadox/Ordinal/PricedInterface.lean`; `ONote.cmp` is printed in neither, and its definition
re-measured `[propext]` on 2026-10-09. This file (ZP-N) rebuilds the approach to ε₀ from below (the
snap-from-below) **syntactically**, never touching `repr`/`Ordinal`, so the three ascent results below are
choice-free; `tower_NF` is not (side finding below).

Key move: ω^x at the notation level is just `oadd x 1 0` (the CNF term with leading exponent x,
coefficient 1, remainder 0) — no general `opow` needed. ε₀ itself is NOT an `ONote` element (the
notations name exactly the ordinals < ε₀); ε₀ is their limit. So the snap threshold is characterised
*from below*: the ω-tower climbs without bound, and **no notation is a fixed point of ω^·** — the fixed
point (ε₀) is what the notation system does not name: no notation bounds the tower
(`tower_no_upper_bound`, `ZeroParadox/Ordinal/SnapNucleusConstructive.lean`), and across the crossing
every notation denotes below ε₀ (`repr_lt_epsilon0`, `ZeroParadox/Ordinal/PricedInterface.lean`).

## Result (proved, this build)

The snap-from-below is **choice-free**: `exp_lt_term`, `omegaPow_no_fixedpoint`, `tower_strictMono` all
report `[propext]` only — no `Classical.choice` — in contrast to every ε₀ result in ZP-L (all carry
`Classical.choice`, which enters through the Mathlib `Ordinal` order instance and operations their statements mention). What that shows is narrow and worth
stating narrowly: **the snap's downward structure is constructive** (the ω-tower climbs without bound; no
notation is a fixed point of `ω^·`).

**It does NOT classify ZP-L's footprint as "representational, not intrinsic"**. That is an
*eliminability* claim, and
the question does not apply to those ε₀ results as stated, because their statements themselves carry
the choice, as the statement control in the next sentence shows: they are **STATEMENT-CARRIED**
(`ZeroParadox/Category/ChoiceCannotBe.md`). ZP-L's `epsilonZero_fixedPoint`, `epsilonZero_eq_nfp`,
`epsilonZero_tower_lt` and `epsilonZero_le_fixedPoint` (`ZeroParadox/Ordinal/Gentzen.lean`), and the
invariants `epsilon0_ne_zero`, `epsilon0_ne_bot`, `epsilon0_is_fixedpoint`
(`ZeroParadox/Ordinal/Epsilon0LeastFP.lean`) and `epsilon0_eq_nfp_bot`
(`ZeroParadox/Ordinal/Epsilon0MinMax.lean`), each only assumed in a theorem that proves `True`, already
report `Classical.choice` (statement control, measured 2026-10-08; for `epsilon0_eq_nfp_bot` the
live record is the named statement control `epsilon0EqNfpBotStatement`, printed in that file), so no re-proof of them can drop it.

A restatement cannot be had on `ONote`, which does not name ε₀: inside the carrier no notation bounds
the tower (`tower_no_upper_bound`, `ZeroParadox/Ordinal/SnapNucleusConstructive.lean`, `[propext]`), and
across the crossing every notation denotes below ε₀ (`repr_lt_epsilon0`,
`ZeroParadox/Ordinal/PricedInterface.lean`, whose statement carries choice); what `ONote` carries is the ascent, whose statements (`omegaPow_no_fixedpoint`, `tower_strictMono`), measured the same way, report
`[propext]` only. The restatement has two readings. The **defined** one is in Lean: on `E0Note`
(`ZeroParadox/Ordinal/PricedInterface.lean`), the notations with one top adjoined, the fixed point of
`e0OmegaPow` (ω^· extended to fix ⊤ by definition) is unique by theorem (`e0OmegaPow_fixedpoint_iff`, `[propext]`) and exists by definition
(`e0OmegaPow_top`, proved by `rfl`), on an order that is not well-founded (the `example` stating
`¬ WellFoundedLT E0Note`). The **derived** one is open: a well-founded Lean carrier whose statements
are choice-free, on which ε₀'s fixed point is derived, by a choice-free derivation, rather than set by definition, leastness included,
was not located as of 2026-10-13 (the record of that search is `ZeroParadox/Ordinal/SnapNucleus.md`
§ Axiom footprint), and again as of 2026-11-01, searched as follows: `ZeroParadox/**/*.lean` for
`WellFounded`, `IsWellOrder` and `Acc` together with ε₀ / `epsilon` / `nfp` (every hit naming the ordinal
ε₀ is on `Ordinal`, on a type built from it such as `WithBot Ordinal`, or on `E0Note`; another hit, re-run
2026-11-30, uses the name `ε₀'` for a point of an abstract carrier `L'`, in `t_iz_complete`,
`ZeroParadox/Valuation/SemilatticeInstance.lean`); the pinned Mathlib for `ε₀` / `epsilon0` / `epsilon_zero` (the hits naming the ordinal ε₀, as
opposed to real-valued variables of that name, are only `SetTheory/Ordinal/Veblen.lean`, on `Ordinal`, and `SetTheory/Ordinal/Notation.lean`, whose
`fastGrowingε₀` docstring says ε₀ "is not an `ONote`"); and LeanExplore for a well-founded notation carrying a
fixed point of ω^· (hits on `Ordinal`, `ONote`'s well-foundedness, and generic fixed-point
theorems). This file's own earlier corpus search for that item as then worded, 2026-10-08, grepped
`ZeroParadox/**/*.lean` for `WellFounded`, `IsWellOrder` and `Acc`; the Mathlib pin's notation systems
were surveyed 2026-08-02 in `ZeroParadox/Ordinal/SnapNucleusConstructive.md`. Leastness is proved on
`Ordinal` with choice (`epsilon0_min_eq_max`); how such a footprint splits between a statement as
written and its proof is measured in `ZeroParadox/Ordinal/OrdinalChoiceEssential.lean` § III, with the
STATEMENT-CARRIED bin defined in `ZeroParadox/Category/ChoiceCannotBe.md`. The crossing into
`Ordinal`, `e0Repr`, carries choice.

The item was checked against two carriers of MaxWellApexLab/OrdinalAnalysis at commit
`87baec70db931cda0df00167d68bd16defb4f7bf` (namespace `OrdinalAnalysis`, paths under `OrdinalAnalysis/Ordinal/`,
each declaration re-read at that commit 2026-10-17). They are its two poles, and neither is the derived reading: on
both, the fixed point is set by a normal-form convention, and they differ in whether that convention is checked
against `Ordinal`:

* **Set.** `ThetaNote` (`Theta/Basic.lean` line 482), the one-level ϑ notation due to Rathjen and Weiermann as
  presented in Freund, arXiv:2204.09321, Definition 3.1, is well-founded (`ThetaNote.wellFoundedLT`,
  `Theta/WellFounded.lean` line 315). Its
  `omegaPow` fixes exactly the principal terms (`ThetaNote.omegaPow_eq_self_iff`, `Theta/Arith.lean` line 878), and
  the direction making a principal term fixed is the normal-form convention itself: it is
  `ThetaTerm.ofList_singleton_prin` (`Theta/Arith.lean` line 57), `ofList [x] = x` for principal `x`, proved by
  `simp [ofList, h]` from `ofList`'s defining clause. The fixed point is set, not derived.
* **Set, checked against `Ordinal`, choice in the statement.** `Gamma0Note`, the Veblen normal forms below Γ₀
  (`Veblen/Gamma0Note.lean` line 177), is well-founded (`Gamma0Note.lt_wf`, line 229). Its `omegaPow` is
  `veblenNote 0` (line 287), and `VNote.veblenNote` (line 121) returns its second argument itself when that argument
  passes the syntactic fixed-point test for the first argument (line 125), so an ε-number term is fixed by a convention of the same kind.
  What this carrier adds is a check of that convention through `repr` into Mathlib's `Ordinal`:
  `VNote.veblen_repr_eq_of_test` (line 80) proves, for normal-form `a` and `b₁` (premises `NF a`, `NF b₁`), that the
  `repr` of a term `vadd b₁ b₂ 1 0` passing the test is a fixed point of Mathlib's `veblen (repr a)` (for the `a` the
  test is run against). The failing direction is `VNote.repr_lt_veblen_of_test` (line 89): from premises
  `NF a`, `NF (vadd b₁ b₂ n c)` and the negated test `¬ (n = 1 ∧ c = 0 ∧ cmp a b₁ = Ordering.lt)`, it concludes the
  strict `repr (vadd b₁ b₂ n c) < veblen (repr a) (repr (vadd b₁ b₂ n c))`. `Gamma0Note.omegaPow_epsilonNote` (`Veblen/Epsilon.lean` line 75) is
  proved through `repr`, and `Gamma0Note.epsilonNote_zero_repr` (line 44) states `repr (epsilonNote 0) = Ordinal.epsilon 0`. Its order is defined
  through `repr` (`Veblen/Gamma0Note.lean` line 201), so statements written with that order carry
  `Classical.choice`, as on `Ordinal`; its `LinearOrder` (line 251) is built from the comparator `cmp` by
  `linearOrderOfCompares` over that same order.

It does not close the item: on both carriers the fixed point is set, and on the second, where the convention is
checked against `Ordinal`, the statements written with its order carry choice.

Two further corrections. `Ordinal` itself is `[propext, Quot.sound]` — **choice is not in the
type**; it enters through `Ordinal.instLinearOrder`, `nfp`, `omega0`, `epsilon`. And a choice-free result *about the ascent* is
suggestive for the ε₀ results without being a re-proof of them.

Side finding: `tower_NF` (well-formedness) *does* carry `Classical.choice` — because Mathlib's `NF`
predicate is defined through `repr` into `Ordinal`. The snap facts do not depend on `NF`, so they stay
choice-free; but even "this notation is well-formed" inherits choice in Mathlib, through `NF`'s definition
(`#print axioms ONote.NF` reports `[propext, Classical.choice, Quot.sound]`, while its type `ONote → Prop`
reports none; measured 2026-10-09). That is one site
where choice enters, not the only one: ε₀'s leastness is not routed through `tower_NF`, and its choice
is carried by its own statement (`ZeroParadox/Ordinal/SnapNucleus.md` § Axiom footprint).

## Scope

This is the snap *from below* (ε₀ is the unreachable fixed point). On `ONote` the matching
*minimality* ("ε₀ is the LEAST fixed point") cannot be stated, because it quantifies over the limit,
which no notation names (`tower_no_upper_bound`; across the crossing, `repr_lt_epsilon0`). Leastness is proved on `Ordinal` (`epsilon0_min_eq_max`, with choice); its
derivation on a well-founded Lean carrier whose statements are choice-free is part of the derived reading of the open
item under Result above, where the searched scope and its dates are stated.

A search for leastness alone, on a well-founded Lean carrier whose statements are choice-free, located no lemma stating that the fixed point of ω^· at ε₀ is
least, as of 2026-11-30, searched as follows: `ZeroParadox/**/*.lean` for `IsLeast` / `IsLeastFixedPointFrom` /
`_le_fixedPoint` / `PinnedLimit` (every hit that carries ε₀ is on `Ordinal`, on its subtypes such as `Set.Icc` and
`EpsilonOrZero`, or on `WithBot Ordinal` / `WithTop Ordinal`, each ordered through `Ordinal`; the schema
`IsLeastFixedPointFrom` is defined in `ZeroParadox/Order/LeastFixedPoint.lean`, and the same grep, re-run
2026-11-30, finds its instances at ε₀ only on `Ordinal` and `WithBot Ordinal`, so among the hits above);
`exact?` on the shape `ω ^ o = o → ε₀ ≤ o`, in a file importing `ZeroParadox.Ordinal.Epsilon0LeastFP`, which returns
`epsilon0_least_fixedpoint` (`ZeroParadox/Ordinal/Epsilon0LeastFP.lean`, on `Ordinal`); the pinned Mathlib
`SetTheory/` for leastness stated at `epsilon` (one hit, `Ordinal.epsilon_zero_le_of_omega0_opow_le`, on
`Ordinal`, `[propext, Classical.choice, Quot.sound]`; the generic leastness lemmas, such as `Ordinal.nfp_le_fp`,
are stated for any monotone map on `Ordinal`); LeanExplore (hits on `Ordinal` only); GitHub code search in Lean (no carrier hit) and Agda
(Brouwer-tree hits, outside this Lean scope); and MaxWellApexLab/OrdinalAnalysis at commit `87baec70`, its 386
`.lean` files read from the commit's archive and grepped for `IsLeast` and "least fixed point". GitHub code search is
no evidence about that repository: `repo:MaxWellApexLab/OrdinalAnalysis epsilonNote` returned no hit (total count 0,
results marked incomplete) although `epsilonNote` is defined at that commit in `Veblen/Epsilon.lean`, which was read
whole there and holds no leastness lemma.

The closest located candidate is `ThetaNote.theta_isLeast` (`Theta/Hull.lean` line 295, Freund's Proposition 3.9):
for every notation `a`, `theta a` is the least element of the set of `c` such that `a` lies in the hull `Cset a c`
and every element of that hull below `Omega` is below `c`. Its carrier `ThetaNote` is well-founded
(`ThetaNote.wellFoundedLT`), with its order computed syntactically (`ThetaTerm.ltb`, `Theta/Basic.lean` line 188),
not through `Ordinal`. Its set is a hull-closure condition, not the fixed points of `omegaPow`, and three things are
unchecked here: whether leastness of `theta zero` among those fixed points (the principal terms, by
`ThetaNote.omegaPow_eq_self_iff`) follows from it; whether `theta zero` denotes ε₀ (no statement relating `ThetaNote`
to `Ordinal`'s ε₀ was located in `Theta/`); and its footprint, which was not run here. The repository's own
axiom record, `AxiomCheck.lean` in its scripts folder, records `[propext, Classical.choice, Quot.sound]` for `theta_isLeast` and for
`ThetaNote.linearOrder`; that is a record of proofs and definitions, not a statement control. The other carriers
are in `ZeroParadox/Ordinal/SnapNucleus.md` § Axiom footprint.

## Prior art

`ONote`, its comparator `ONote.cmp`, its denotation `ONote.repr` and the normal-form predicate `NF` are
Mathlib's (`Mathlib/SetTheory/Ordinal/Notation.lean`). ZP-N's `omegaPow`, `tower` and the three
choice-free theorems are built on them.

The closest located source for the mathematics is N. Kraus, F. Nordvall Forsberg and C. Xu, "Connecting
Constructive Notions of Ordinals in Homotopy Type Theory", MFCS 2021 (LIPIcs 202), arXiv:2104.02549,
formalised in cubical Agda; the extended version is N. Kraus, F. Nordvall Forsberg and C. Xu,
"Type-Theoretic Approaches to Ordinals", arXiv:2208.03844. Their MFCS abstract states a related split: in a constructive
setting the classically equivalent notions of ordinal "split apart", and "for Cantor normal forms, most
properties are decidable, whereas for wellfounded extensional transitive orders, most are undecidable".
Read from the arXiv:2104.02549v2 PDF:

* **Theorem 1** (p. 6): on their Cantor normal forms `Cnf`, `<` is trichotomous and `≤` connex; for the
  set-theoretic ordinals `Ord` these statements are equivalent to excluded middle. ZP-N works on the
  decidable side, with Mathlib's comparator `ONote.cmp`.
* **Theorem 9** (p. 9, proof p. 18): `Cnf` has no suprema or limits, shown with the tower ω↑↑k; limits of
  bounded increasing sequences would give WLPO. Its counterpart here is "ε₀ is not a notation" above, and
  `tower_no_upper_bound` in `ZeroParadox/Ordinal/SnapNucleusConstructive.lean`.
* **Theorem 18** (p. 11, definition p. 12): exponentiation with base ω on `Cnf` is ω^a :≡ ω^a ✚ 0,
  where the bold ✚ is their notation for the tree constructor, not addition (footnote 3, p. 11): the
  term with remainder 0. ZP-N's `omegaPow x := oadd x 1 0` is the same move, with Mathlib's coefficient
  set to 1.
* **Theorem 22** (p. 13): every `Cnf`, embedded into their Brouwer trees `Brw`, lies below
  `limit (λk. ω↑↑k)`, which they call ε₀. `Brw`'s order is well-founded (their Theorem 4, p. 7), so `Brw`
  names ε₀ on a well-founded carrier, in Agda rather than Lean. Their Agda module `BrouwerTree.Arithmetic.Properties`
  (bitbucket.org/nicolaikraus/constructive-ordinals-in-hott, commit
  `2308dc82dca10c8bfc04030974b5e506f710783e`, `BrouwerTree/Arithmetic/Properties.agda` line 811)
  states `ε₀≡ω^ε₀ : ε₀ ≡ ω^ ε₀`, and the proof of Theorem 22 (p. 26) uses ε₀ = ω^ε₀; a leastness
  lemma was not located there (`ZeroParadox/Ordinal/SnapNucleus.md` § Axiom footprint).

Two Lean carriers of MaxWellApexLab/OrdinalAnalysis, `ThetaNote` and `Gamma0Note`, are named against the open
item under Result above.

The Coq precedent on the same carrier is *hydra-battles*, credited to the hydra-battles authors, as in
`ZeroParadox/Ordinal/SnapNucleusConstructive.md` § Prior art, which also holds the credit for the
comparator and the order construction.

**The delta, stated narrowly.** Their split is decidability and constructive taboos (excluded middle,
WLPO) in homotopy type theory; ZP-N's is a `Classical.choice` footprint in Lean, measured by
`#print axioms` against Mathlib's `Ordinal`. The instruments differ: a taboo result says a statement
implies excluded middle or WLPO, while a footprint is about one proof, or, under the statement control,
about one statement's type. Their `Cnf` is the binary trees cut out by a predicate `isCNF` (§ 3.1, p. 4), analogous to
Mathlib's `NONote`, the notations cut out by `NF`; their trees are binary, while an `ONote` node
`oadd e n a` also carries a coefficient `n`. The side finding above arises because Mathlib's `NF` is
defined through `repr` into `Ordinal`; `isCNF` is stated with the lexicographic order on trees. What is ZP-N's is the measurement on these Lean declarations, not the
mathematics.
