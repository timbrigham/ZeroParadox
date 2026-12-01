# Why the 0-spine is standing still, and whose result this already is

Argument, scope and prior art for `ZeroParadox/Valuation/LocalFloor.lean`. The Lean file holds the
declarations, the Engineer's Take and the per-declaration glosses.

## The discriminator is a nonzero digit

`zero_branch_same` and `one_branch_new` make the file's prose claim checkable: a child's local floor
is a NEW floor only when the step branches away. Descending 0-ward returns the same floor.

> **You only get a new bottom if you actually branch away. Going 0-ward is standing still.**

⚠ **The distinctness is earned, not stipulated.** `localBotEnd` is deliberately NOT injective, so
`one_branch_new` is a fact about digits rather than about a label. The alternative construction —
bolt an instantiation counter onto the state and let the index do the work — would prove novelty by
stipulation, and would be exactly as empty as a trivially-inhabited requirements class.

⚠ **SCOPE, and it is narrower than "branches in general".** The content is about the **0-spine**:
appending `0` lands on the same end because an all-zero tail is the floor's own tail. `one_branch_new`
is the single-digit case, and nothing here treats an arbitrary branching pattern.

**What it settles for the framework.** It QUALIFIES the commitment that the snap-arc returns to a new
bottom (the role, not ⊥ of `Ordinal`), neither confirming nor refuting it, at one level: the local floors
`localBotEnd v` of the subtrees of the rooted binary tree `tree` (`ZeroParadox/Valuation/PadicTree.lean`,
nodes `v : List (Fin 2)`), each a point of `End`, the ends `ℕ → Fin 2`. A child's local floor is a different point
of `End` exactly when the appended digit is `1` (`one_branch_new`), and the same point when it is `0`
(`zero_branch_same`). `ε₀ ≠ ⊥` of `Ordinal` is untouched bedrock (`epsilon0_ne_bot`), and nothing here identifies any rung
with ⊥ of `Ordinal`.

## Prior art — neither statement is new, and the closest forms are in the pinned Mathlib

* **`Nat.ofDigits_append_zero`** (`@[simp]`) is the exact trailing-zero shape; `Nat.ofDigits_append`
  is the general form. ⚠ **Analogue, not corollary** — those are statements about `List ℕ → ℕ`,
  these about equality of `ℕ → Fin 2` functions, and "corollary" would assert a derivation across
  a type boundary.
* **`Turing.ListBlank` / `Turing.BlankExtends`**, Mathlib's quotient of finite lists by trailing
  `default`: the 0-branch case is that quotient's defining relation, and `localBotEnd v` is the image of
  the class of `v` under `Turing.ListBlank.nth` (the bridge below).
* **Cobos & Navas**, arXiv:1911.00929v2, p. 8 § 3, the digit-word→natural encoding
  `N(w) = a₀ + a₁p + ⋯`.

**Both theorems can be proved through the `ListBlank` quotient, by different steps of it** (scratch
probes, not in the corpus; the corpus proofs are the hand proofs in the Lean file).
Mathlib supplies the carrier bridge: `Turing.ListBlank.nth : ListBlank Γ → ℕ → Γ` maps the quotient
into `ℕ → Fin 2`, and `localBotEnd v` is `(Turing.ListBlank.mk v).nth` (measured 2026-11-30 in a scratch
probe, not in the corpus, through `Turing.ListBlank.nth_mk` and a case split on `n < v.length`).

* **`zero_branch_same`, through `Quotient.sound`** (related lists give equal classes). Measured
  2026-08-18: a short unfolding plus `Quotient.sound (Or.inr ⟨1, by simp⟩)` derives it; the class equality
  `Turing.ListBlank.mk (v ++ [0]) = Turing.ListBlank.mk v` at `Fin 2` compiled by that term on 2026-11-30.
* **`one_branch_new`, through `Quotient.exact` and `Turing.ListBlank.ext`.** Measured 2026-11-30 in a
  scratch probe (not in the corpus): `Quotient.exact`, the reverse step (equal classes give related
  lists), turns `ListBlank.mk (v ++ [1]) = ListBlank.mk v` into a `BlankRel`, whose two cases are refuted
  by a hand case analysis (list length; `[1] = List.replicate n default`). `Turing.ListBlank.ext` (equal
  `nth` functions give equal classes), used in contrapositive form, carries the two classes'
  distinctness to their `nth` functions. The case analysis is the probe's own.

The two routes take `Quotient.sound` (the 0-branch) and `Quotient.exact` (the 1-branch) from Lean core
(`Init.Core`), and `Turing.BlankRel`, `Turing.ListBlank.ext` and `Turing.ListBlank.nth_mk` from Mathlib
(`Mathlib.Computability.TuringMachine.Tape`), each module read 2026-11-30 from the environment's module index.

`#print axioms` is `[propext, Classical.choice, Quot.sound]` for both corpus theorems, and was the same for
both quotient-route probes (2026-11-30, scratch), so the purity caveat of the `CovBy` precedent (`firstStep_unique`, `ZeroParadox/Reals/OrderedField.lean`) does not apply. The hand proofs are kept (adopting the quotient route would
import the Turing-machine tape module into a `Valuation/` file for two lemmas), and the standard name
is cited instead, which is the `CovBy` precedent. The digit-lemma entry above is an analogue as stated; the Cobos & Navas entry names the encoding only.
