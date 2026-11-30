# The Gödel-number family, infinitely many fixed points, and a self-printing universal code

Ride-along for `ZeroParadox/Computability/Kleene.lean`: its long header, § VI and § VIII. The Lean
file holds the declarations, the Engineer's Take and the per-declaration docstrings.

The sections from "Formal Overview" to the § VI status line are the long header of the Lean file.
In them, "this file", "below", "the end of this file" and every bare § number refer to
`ZeroParadox/Computability/Kleene.lean`.

## Formal Overview (AI-assisted)

Relates four structural roles of ⊥, of which three are proved equivalent:

  (1) Quine atom       — set-theoretic self-reference (ZF + AFA)
  (2) Bottom element   — order-theoretic minimum (ZP-A)
  (3) Join identity    — algebraic generator (ZP-A A4)
  (4) Kleene fixed point — computational self-reference (Mathlib: fixed_point₂)

The central result (T-COMP) establishes (1) ↔ ((2) ∧ (3)) via T-EXEC. Its proof term is
`t_exec_triple_iff`, a ZP-J result that does not mention computation; (3) ↔ (2) is a second
theorem, `da2_bottom_characterization` (`ZeroParadox/Order/Snap.lean`), and the two together make
the three pairwise equivalent (the `example` after `t_comp`); ⊥ is then the element those three
pick out. **(4) is not a clause of that theorem** — it is present
by typeclass requirement, as the class field `botCode_is_quine`. The KleeneStructure typeclass
was motivated by reading (1)–(4) as naming the same structural role in four formal languages. That
reading splits in two. Its identity half is retired: no code is equated with ⊥, and (4) is compared
with (1)–(3) through the die's Quine-atom role, which under the `eval` step no single code occupies
and, for computable `eval`-respecting maps, a class of codes does (Key insight, below). Its running
half, whether ⊥ of `L` actually executes, is the execution chart's question; the DA-1 row of `CLAIMS.md` gives that chart's reading, DA-1's precondition, beside the slot chart's theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER. No field asserts
either half, and no theorem in this corpus relates `botCode` to `bot` (not located as of
2026-11-01, searched as follows: `ZeroParadox/**/*.lean` for `botCode`, for `KleeneStructure`, and
for "computational face" / "same structural"; no hit states a relation between `botCode` and
`bot`). For a generic carrier `L` no Lean `=` between them typechecks, since `botCode` is a `Code`
and `bot` an element of `L`; at `L := Code`, under an assumed instance (none is declared in this
corpus), one does (`ZeroParadox/Computability/ComputationCannotBe.lean` § IV, the two `example`s). Note the two
sides also differ in shape: (1)–(3) pick out a unique element, while the computational
fixed points form an infinite family (§ VI).

## Structure

- § I   The Kleene fixed point — statement and computational Quine definition
- § II  KleeneStructure — Bridging Computation and AFA
- § III T-COMP: three proved equivalent, and where the fourth face sits
- § IV  DA-1 closure — the witnesses the description-instantiation argument rests on
- § V   MachinePhase instance — DA-1's concrete witness for ZP-E's machine
- § VI  Function-Gödel-number correspondence — period = index, non-computability boundary
- § VII The two spellings of a code's Gödel number
- § VIII Infinitely many fixed points, padding, and a self-printing universal code

## Key insight (April 26, 2026)

The reading this insight recorded was that ⊥ in the computational instantiation (ZP-C D7) is
not a state OF a Turing machine but the universal Turing machine U in its ground state, and that
U is not a description awaiting an external executor but its own executor. No theorem in this
file establishes it, and it splits in two. Its identity half (that ⊥ IS a particular machine or
code) is retired, below. Its running half splits again: whether ⊥ of `L` actually executes is the execution chart's question; the DA-1 row of `CLAIMS.md` gives that chart's reading, DA-1's precondition, beside the slot chart's theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER; that, if it executes, nothing outside it is the executor is DA-1's Path 1
reading (ZP-E § IV), which rules out an external executor and not an inert ⊥.

What Lean supplies underneath: Kleene's second recursion theorem (Mathlib:
Nat.Partrec.Code.fixed_point₂) guarantees a fixed point exists for any partially
computable transformation. The AFA Quine atom (CC-2, a set x = {x}) and the Kleene computational
quine (`IsComputationalQuine c`, that is `eval c = selfApply c`) are compared through a role, not
an identity: the die's Quine-atom role `Motion.SelfOnlyAt` (`ZeroParadox/Die.lean`), a point that
steps to itself and to nothing else, occupied or provably empty chart by chart. On codes, with OVER `a → b` when `eval b = F a`, no
code occupies it for any `F : Code → ℕ →. ℕ` (`evalStepMotion_not_selfOnlyAt`); on classes of
codes up to equal `eval`, in the quotient of `evalStepMotion (eval ∘ G)`, some class does for
computable `eval`-respecting `G : Code → Code` (`codes_vs_classes`); restricted to
self-printing codes, with `F` the map `selfPrintOrDelegate`, some self-printing universal code does
(`exists_selfPrintsStepMotion_selfOnlyAt`).
The set-side charts are in `ZeroParadox/Settheory/Wall.lean` (no `ZFSet` occupies it) and
`ZeroParadox/Settheory/Coalgebra.lean` (a coalgebra point does). No equation across `Code` and `L`
is stated; one would be ill-typed. So the reading that the class's `botCode` is ⊥'s computational
witness keeps no identity half: each code chart has its own occupancy, step by step, as above. Whether ⊥ of `L` actually executes is the execution chart's question; the DA-1 row of `CLAIMS.md` gives that chart's reading, DA-1's precondition, beside the slot chart's theorems conditional on AX-B1 and the dial, with the two charts' correspondence a `Reading:` CARRIER.

**Prior art for relating hyperset fixed points to self-application** (closest located as of
2026-11-03). Barwise & Moss 1996, *Vicious Circles*, § 3.4, pp. 42-43: they review Kleene's
recursion theorem (Theorem 3.2, p. 43), derive from it a program of no inputs that outputs itself
(Proposition 3.3, p. 43), and write that "there may be applications of the techniques of this book to
the semantical issues raised by self-application" (p. 42). They write that computability theory does
not depend on set theory "in any essential way" (p. 42), footnote 5 excepting the semantics of
computation, where one might choose non-well-founded sets. In Chapter 20 (Proposition 20.1 and the application
after it, pp. 313-314), in a setting that assumes a strongly inaccessible cardinal κ (p. 312), they use
a version of the Recursion Theorem, for self-sufficient sets of formulas (their Theorem 5.1, p. 62),
then the uniqueness part of AFA, to show that each set has a name, a code in the class notation
system of a self-sufficient set of formulas (p. 313). On those pages they state no comparison of a set-side occupant with a
code-side one, so the role comparison above is not credited to them. Searched as follows: the book's
index and contents, § 3.4 and Chapter 20 pp. 311-315 (scans), theoremsearch (three phrasings),
LeanExplore, GitHub code search and the open web.

**Prior art for a code-side self-singleton** (cited, not claimed). Rogers 1967, § 11.4, "First
Illustration", p. 185: with `m E n` when `m ∈ W_n` (`W_n` the set of inputs on which code `n` halts), he notes
"a rough analogy" between `E` and set membership and asks whether a unit set `W_m = {m}` exists,
answered yes from § 11.2 (the example after Corollary I, p. 181, by the recursion theorem). The same
page builds an infinite ascending chain of unit sets; his Theorem 11-VII, p. 186, gives an infinite
descending one, distinct `m_0, m_1, ...` with `W_{m_i} = {m_{i+1}}`; and his Exercise 11-24, p. 215, asks for
distinct `m`, `n` with `m ∈ W_n` and `n ∈ W_m`. His footnote, p. 185: for `E`, pairing, sum, choice
and infinity hold, and power, extensionality and foundation fail; the non-recursive-enumerability of
the complement of `K` "can be viewed as a counterpart to the Russell paradox". This is a further code
chart beside those above, with OVER `a → b` when `eval a` halts on input `⌜b⌝`, `b`'s Gödel number, the converse
of `E` (`a → b` iff `⌜b⌝ E ⌜a⌝`): there a code steps to itself only exactly when it is Rogers' unit
set `W_m = {m}` (read in Mathlib's numbering of codes), and infinitely many codes
do (the two `example`s after `exists_selfPrintsStepMotion_selfOnlyAt`). Prior art for the infinitely
many, cited: Rogers' Theorem 11-IV (Kleene), p. 182, whose fixed-point function is one-one and
which combines his strengthenings (1)-(3) of p. 181, the third being "for any `f`, an infinite set of
fixed-point values can be recursively enumerated"; applied to the `f` of his example on p. 181,
`W_{f(x)} = {x}`, it gives infinitely many `m` with `W_m = {m}`. That application is ours; we did not
locate it in Rogers (Ch. 11 pp. 179-189, 192-196 and Exercises pp. 213-215 read, 2026-11-03). That
chart is not the `eval`-step chart, where no single code occupies the role, nor the class chart.

## Dependencies

ZP-J (T-EXEC, `t_exec`: IsQuineAtom q → q = ⊥, one direction; the biconditional is `t_exec_iff`,
`ZeroParadox/Settheory/SetTheoryAFA.lean`; bot_self_mem).
Mathlib: Nat.Partrec.Code.fixed_point₂ (Kleene's second recursion theorem).
Mathlib: Nat.Partrec.Code.fixed_point (Rogers' fixed-point theorem).

## Axiom footprint

This section's footprints were measured 2026-10-09 (§ VIII dates each of its own); the live record is
the `PurityCheck` section of `ZeroParadox/Computability/Kleene.lean`.

Not every proved theorem here carries `Classical.choice`: `encodeCode_self` has no axioms.
A carried footprint is a fact about the statement or proof as written, never evidence that
choice is needed (`ZeroParadox/Category/ChoiceCannotBe.md`). `Code` and `eval` are axiom-free;
`selfApply` reaches choice through `Nat.Partrec.Code.instDenumerable`, the instance from which
`Encodable.encode` is resolved at `Code` (that instance is built from `encodeCode` and
`Nat.Partrec.Code.ofNatCode`, whose footprints are in `ZeroParadox/Computability/Kleene.md` § VIII); the `Encodable.encode`
projection itself has no axioms (§ VII). Routes into Kleene's and Rogers'
statements: `ZeroParadox/Computability/Kleene.md` § VIII. ZP-J's `t_exec` has no axioms.

Note a distinction that is easy to get backwards. Several results here are ZP-J
theorems restated under a stronger hypothesis — `t_comp` (proof term
`t_exec_triple_iff`), `kleene_quine_is_bot` (`t_exec`), `da1_computational`
(`bot_is_quine_atom`). The `[KleeneStructure L]` hypothesis is inert *on those proof
routes*, and the fences below say so. It is **not** absent from their axiom footprints:
`#print axioms` traverses the statement, and the hypothesis reaches
`IsComputationalQuine` → `selfApply` → `Nat.Partrec.Code.instDenumerable`. So all three report the full
triple, as the `PurityCheck` section at the end of `ZeroParadox/Computability/Kleene.lean` shows. Inert-in-the-proof and
absent-from-the-footprint are different properties; do not infer either from the other.

§ VI theorems: all fully proved — self_halting_undecidable, isComputationalQuine_undecidable,
quine_period_is_goedel, quine_goedel_injective, and infinite_quine_family.
No sorry stubs remain in ZPK.

## § VI. Function-Gödel-Number Correspondence

Every computational quine c has a Gödel number encode(c) that is not external
metadata — it is *a* period of the function computed by c in the selfApply sense. (Not
*the* period: nothing here shows it is the least one, and a constant code is periodic
with every period.)
The computational quines form an infinite family with distinct Gödel numbers. Within
that family a code is recovered from its Gödel number, since encoding is injective on
all of `Code`. That does not make the function and the index mutually determining: the
index is only *a* period of the function, and constant codes are periodic with every
period, so the function does not fix the index. Reading that family as the DA-2 instantiation
succession — one occupant of the ⊥ role, ⊥ of that instantiation's `ZPSemilattice`, per
instantiation, each with its own code — is the
framework's interpretation and is NOT what the theorems below establish; see the fence
immediately following for what actually witnesses the family.

**Honest fence on what "computational quine" does and does not pin.**
`IsComputationalQuine` is the *periodicity* condition eval c n = eval c (encode c + n).
A constant code satisfies it trivially — a constant ignores its input and is periodic
with every period — and the proof of `infinite_quine_family` below witnesses the family
with exactly those (`hconst_quine`, `Code.const k`). So the predicate is strictly weaker
than "self-referential": genuine Kleene fixed points satisfy it (`computational_quine_exists`,
via the second recursion theorem, and that witness is real), and so do constants. The
(function, index) pairing is therefore a signature of the *code*, and should not be read
on its own as a signature of self-reference.

**And on the shape of the family.** These fixed points are genuinely many and genuinely
distinct — `infinite_quine_family` and `quine_goedel_injective` prove it — while the
set-theoretic side has exactly one self-containing element (`quine_unique`). A unique
element and an infinite indexed family are different shapes, so the correspondence here
is between the *succession* of instantiations and the family, not an identification of
one element with one code. That identity reading is retired (§ II); no theorem in this file
identifies a `Code` with an element of a lattice, and the type boundary makes such an
identification unstatable.

**Prior art, and a distinction that must not be collapsed.** That a computational object
is named by many indices rather than one is standard: the **Padding Lemma** — every
partial recursive function has infinitely many indices — is its classical home, and an
external computability reader mentioned it as possibly related when asked about ZP-K.
It is the right reference for the direction it actually gives: **a function does not
determine an index**, since infinitely many indices compute it. (Rogers 1967 states it as
Theorem 1-III, p. 22, "Each partial recursive function has ℵ₀ distinct indices", proved by
adding to a machine instructions for states it can never enter; his Exercise 2-10(d), p. 41,
gives it for every numbering meeting his condition 2, which by Exercise 2-10(c) is the
condition for an s-m-n theorem. On p. 83 he calls the technique "padding".)
It is **not** what `infinite_quine_family` proves, and the two must not be conflated:
padding supplies infinitely many indices for the *same* function, whereas this family is
witnessed by the constant codes, and `Code.const 0` and `Code.const 1` compute *different*
functions. So the family here is broad, not a padding orbit. Cite padding for the
index-multiplicity point; do not cite it for this theorem.

Three formal results capture this structure:
  (1) quine_period_is_goedel — the Gödel number IS a period (definitionally; not shown
      to be the least one)
  (2) self_halting_undecidable and isComputationalQuine_undecidable — the boundary
      between computation and self-reference is genuinely non-computable, not merely
      unimplemented; machinePhaseKleene's Classical.choose is this instance's choice of botCode; a
      computable instance with a constant code also satisfies the class (the example after
      machinePhaseKleene), so the noncomputable marker belongs to the instance, not to DA-1's
      computational path
  (3) infinite_quine_family — the quine family is infinite: unboundedly many distinct
      (function, index) pairs exist. Its witnesses are the constant codes, so it bounds
      the family from below without showing those members occupy any instantiation's ⊥ role

## § VIII. Infinitely many fixed points, padding, and a self-printing universal code

Fences and controls for § VIII of `ZeroParadox/Computability/Kleene.lean`.

**Many fixed points for every transformation.** `fixed_point₂_unbounded` strengthens Mathlib's
`Nat.Partrec.Code.fixed_point₂` (Kleene's second recursion theorem): for partial computable
`F`, a code `c` with `eval c = F c` exists above any bound on its Gödel number, so
`fixed_points_infinite` gives an infinite set of them. The proof applies `fixed_point₂` to a
modified `F'` that agrees with `F` above the bound and, at or below it, sends each code to a
constant code computing something different from it at input `0`; no fixed point of `F'` can
then sit at or below the bound. The arrow runs from the recursion theorem to the infinite
family, for every `F` at once. That a computable transformation has infinitely many fixed points is
the standard corollary of the recursion theorem; what is added here is its proof in Lean on
Mathlib's `Code`.

**Padding.** `padding` is `fixed_points_infinite` at an `F` that ignores the code: every
partial recursive function has infinitely many codes. This is the Padding Lemma of § VI's
prior-art note, the one that gives many indices for the SAME function. It is still not what
`infinite_quine_family` proves, whose witnesses compute different functions. In the Mathlib
pin, no lemma stating it was located as of 2026-10-04 (searched in
`Mathlib/Computability/` for `padd`, `Infinite`, `infinitely`, `unbounded`, `fixed_point`,
and across `Mathlib/` for `padding lemma`, `recursion theorem`, `infinitely many`, and
`Set.Infinite` with `Code`).

**A self-printing universal code.** Channel `k` of a code means its inputs `Nat.pair k n`, for
every `n`. `SelfPrints c` says `c` returns its own Gödel number on channel `0`; `Universal c` says
`c` agrees with the code numbered `e` on channel `e + 1`.
`selfref_universal_exists` and `selfref_universal_infinite` get both at once from fixed
points of `selfPrintOrDelegate`. These are statements about the partial function `eval c`,
equalities of `Part ℕ` values; they state presence and existence of such codes, and nothing
here says a code is run. The self-printing half has a textbook form: Barwise & Moss 1996,
Proposition 3.3, p. 43, a program of no inputs that outputs itself, obtained from the recursion
theorem (their Theorem 3.2, Kleene's). Here the code instead returns its own Gödel number on every
input of channel `0`, and is also universal; Proposition 3.3 states no universal half.

**Where `Classical.choice` enters `selfref_universal_exists`; each bullet dates its measurement.** For the
statement of `selfref_universal_exists` as written, the choice is not removed: that statement
carries choice, so no proof of it is choice-free. The channel spelling of the statement (second
bullet) is choice-free, and as of 2026-10-04 no proof of it without choice was found; see the
last bullet for the 2026-10-27 result. Measured as follows, by `#print axioms` in a scratch file
importing this one.
- The statement carries choice (measured 2026-10-04). `SelfPrints` and `Universal` each measure
  `[propext, Classical.choice, Quot.sound]`. `Universal` names `Denumerable.ofNat Code`, which is
  `Nat.Partrec.Code.ofNatCode` by `rfl` (`ofNatCode_eq`); `ofNatCode` carries choice, and its
  well-founded recursion is justified by `Nat.unpair_left_le`, `Nat.unpair_right_le` and
  `Nat.div2_val`, each carrying it. `Nat.Partrec.Code.instDenumerable` carries it, while
  `encodeCode`, `eval`, `Nat.pair`, `Nat.unpair` and `Denumerable.ofNat` itself do not.
- The channel spelling of the statement is choice-free (measured 2026-10-04): with `encodeCode` for the Gödel number
  and the channel of code `d` written `Nat.pair (encodeCode d + 1) n`, the predicate pair and the
  existence statement measure no axioms.
- As of 2026-10-04, no proof of the channel spelling was found without choice. Measured 2026-10-04: Mathlib's
  `fixed_point₂` carries choice in its statement: its hypothesis `Partrec₂ f` measures the
  triple. Its instance `Primcodable (Code × ℕ)` is `Primcodable.prod` over
  `Primcodable.ofDenumerable Code`, and both `Primcodable.prod` and that instance's
  `Denumerable Code` argument, `Nat.Partrec.Code.instDenumerable`, measure the triple (the
  `example` before the `PurityCheck` section of `ZeroParadox/Computability/Kleene.lean` checks the
  route by `rfl`; that section prints the footprints), while `Partrec` measures
  `[propext]` and `Nat.Partrec` none. `exists_code`, `eval_part`,
  `eval_curry`, `primrec₂_curry` and `evaln` each carry it. Mathlib's other recursion theorem,
  `fixed_point : Computable f → ∃ c, eval (f c) = eval c` for `f : Code → Code`, avoids
  `Partrec₂` and still carries choice in its statement: that statement, restated as a `Prop`,
  measures the triple, while `Computable` itself measures `[propext]`. `Computable` at `Code` uses
  the instance `Primcodable.ofDenumerable Code` (`#synth Primcodable Code`), and the choice comes
  from its `Denumerable Code` argument, `Nat.Partrec.Code.instDenumerable`, which measures the
  triple (as does `ofNatCode`, above). `Primcodable.ofDenumerable` itself measures
  `[propext, Quot.sound]`. Measured 2026-10-22: `Partrec₂` is stated through `Primcodable.prod`,
  which measures the triple (above), and the constant `Partrec₂` itself measures the triple
  (`#print axioms Partrec₂` in the `PurityCheck` section of
  `ZeroParadox/Computability/KleeneChoiceFree.lean`). Measured 2026-10-22,
  with no `Code` in it: a statement whose only content is a `Partrec₂` hypothesis at
  `ℕ → ℕ →. ℕ` carries the triple, and the same with a unary `Partrec` hypothesis at `ℕ →. ℕ`
  does not; a unary `Partrec` hypothesis at the pair carrier `ℕ × ℕ →. ℕ` carries the triple, so
  the choice enters with the pair instance (`Primcodable.prod`, `Encodable.Prod.encodable`), not
  with having two arguments (`stmtPartrec₂Hyp`, `stmtPartrecHyp`, `stmtPartrecProdHyp`, § V of
  `ZeroParadox/Computability/KleeneChoiceFree.lean`).
  The measurements above are footprints of named Mathlib declarations. A universal code whose
  correctness is proved without `eval_part` was not located in the Mathlib pin as of 2026-11-03,
  searched as follows: `Mathlib/Computability/` for `universal` (three hits: the `Halting.lean`
  header, the docstring calling `eval` a universal partial recursive function in
  `PartrecCode.lean`, and an unrelated line in `Primrec/List.lean`) and for `eval_part` and
  `exists_code` (the codes obtained there come from `exists_code.1` applied to a `Partrec` proof
  built with `eval_part`, as in `Halting.lean`); the nearest object located,
  `Turing.PartrecToTM2.tr` (`Mathlib/Computability/TuringMachine/ToPartrec.lean`), is one fixed
  `TM2` machine interpreting `Turing.ToPartrec.Code`, proved correct by `Turing.PartrecToTM2.tr_eval`
  without `eval_part`; it is not a `Nat.Partrec.Code`. Such a universal code is built in this
  corpus, `universal_code_cf` in `ZeroParadox/Computability/UniversalChoiceFree.lean` (footprint
  in its `PurityCheck` section).
  Every proof of the statement of `selfref_universal_exists`, as written, carries choice.
- Built 2026-10-22 in this corpus: a recursion theorem whose statement and proof are choice-free,
  for a transformation given as a code rather than as a `Partrec₂` function, `kleene_cf` in
  `ZeroParadox/Computability/KleeneChoiceFree.lean` (footprints in its `PurityCheck` section). The
  construction is Kleene's own and constructive versions are already machine-checked, in Coq and,
  over an axiomatised naming system, in Lean 4 (prior-art pointers at the end of § V of that file);
  this corpus proves the s-m-n step (`cf_eval_curry`) and the diagonal of Kleene's ψ-form
  (`cf_eval_diag`) on Mathlib's `Code`, and adds the measurement there. Close's
  `diag_closure_spec` is an assumed field; its counterpart on Mathlib's `Code`, which evaluates the
  code `e_f` returns, needs a universal code, which `KleeneChoiceFree.lean` does not build; one is
  built in `ZeroParadox/Computability/UniversalChoiceFree.lean` (`universal_code_cf`).
  MeTTapedia's `kleene` (`Logic/Diagonal/Kleene.lean`, zariuq/MeTTapedia@7d2656ba) derives Mathlib's
  `Nat.Partrec.Code.fixed_point` statement from the relative diagonal step and carries `Classical.choice`;
  `kleene_cf` in `ZeroParadox/Computability/KleeneChoiceFree.lean` is a different statement (the
  transformation given as a code) at `[propext, Quot.sound]` (measured 2026-11-29).
- As of 2026-10-25, `ofNatCodeCF` and both inverse laws (`cf_encodeCode_ofNatCodeCF`,
  `cf_ofNatCodeCF_encodeCode`) carry no `Classical.choice`, and `ofNatCodeCF_eq_ofNatCode` proves
  `ofNatCodeCF = ofNatCode` (§ VI of `ZeroParadox/Computability/KleeneChoiceFree.lean`, footprints
  in its `PurityCheck` section). `ofNatCode`, `instDenumerable` and `Universal` carry
  `Classical.choice` (`#print axioms Nat.Partrec.Code.ofNatCode` in that `PurityCheck` section;
  `#print axioms Nat.Partrec.Code.instDenumerable` and `#print axioms Universal` in the
  `PurityCheck` section of `ZeroParadox/Computability/Kleene.lean`). The bare statement
  `ofNatCodeCF = ofNatCode` carries `Classical.choice` whatever its proof (the statement control
  `stmtOfNatCodeCFEq`, § VI).
- As of 2026-10-27, measured in § IX of `ZeroParadox/Computability/UniversalChoiceFree.lean`
  (footprints in its `PurityCheck` section). The statement of `selfref_universal_exists`, assumed
  alone in the statement control `stmtSelfrefUniversal`, carries `Classical.choice`: it is
  STATEMENT-CARRIED. The decoder spelling, `∃ c, SelfPrintsCF c ∧ UniversalCF c`, with
  `encodeCode` for the Gödel number and `ofNatCodeCF` for the decoder, measures
  `[propext, Quot.sound]` as a statement (`stmtSelfrefUniversalCF`) and has a proof at that
  footprint, `selfref_universal_exists_cf`. The channel spelling of the second bullet,
  `∃ c, SelfPrintsCF c ∧ UniversalEnc c`, has a proof at `[propext, Quot.sound]`,
  `selfref_universal_exists_enc`. The spellings agree code by code (`selfPrints_iff_cf`,
  `universal_iff_cf`, `universalCF_iff_enc`). The decoder spelling's unbounded form is
  `selfref_universal_unbounded_cf`, and its `Set.Infinite` form is
  `selfref_universal_infinite_cf`.

**Controls.** `universal_not_selfprints`: universality alone does not give self-printing.
The `example`s beside it: no constant code is universal, so the constant codes, which meet
`IsComputationalQuine` (`infinite_quine_family`), never meet `SelfPrints ∧ Universal`; and
`Code.zero` is self-printing, because its Gödel number is `0`, while not universal. Each half
of the conjunction is met by some code without the other.

**One code per behaviour, among self-printing codes.** `selfprints_behaviour_injective`: two
codes that are BOTH self-printing and have the same `eval` are equal, because channel `0` reads
the Gödel number back out of the behaviour and `Encodable.encode` is one-to-one. The hypothesis
is cheap: `Code.zero`, the constant-zero code, is self-printing (its Gödel number is `0`). So
the infinite family of self-printing universal codes is not one function reached by many codes:
any two of them differ on channel `0`. Contrast `padding`, where infinitely many codes share one
function. `Reading:` computational self-reference has a uniqueness, at the level of behaviour.

**Two self-printing universal codes differ only on channel `0`.**
`selfPrints_universal_address`: two self-printing universal codes give the same values on every
channel `e + 1`, the interpreter channels, and two distinct ones give different values on
channel `0`, which returns each code's own Gödel number; that second half is `Encodable.encode`
being one-to-one. As codes they may differ in any way; the statement is about their values. The
control beside it shows that `Universal` carries the first half: `Code.zero` is self-printing
and not universal, and it disagrees with a self-printing universal code on a channel `e + 1`.
`Reading:` replicas share everything but the address; the next instance adds only the address.
That is a claim about relative complexity, and it stays a reading: Kolmogorov complexity is in the
build through `ZeroParadox/Information/BrudnoBridge.lean`, whose theorems are about tapes, and
`selfPrints_universal_address` states values on channels, not complexities.

**Occurrence controls.** `Occurs` (`ZeroParadox/Computability/Occurrence.lean`) is
`(eval c n).Dom` by `occurs_iff_halts`. `selfprints_occurs` and `zero_occurs` show it holding
of every self-printing code on channel `0` and of `Code.zero` on every input: it is a static
property of a (code, input) pair and does not distinguish self-reference from a constant.
How occurrence is read, and that the identification is a modelling choice, is stated at
`occurs_iff_halts` and `da1_closed_concrete` in
`ZeroParadox/Computability/ComputationCannotBe.lean`.
