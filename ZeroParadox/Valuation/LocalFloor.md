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
bottom — neither confirming nor refuting it. A new bottom is obtained exactly when the step branches
away. `ε₀ ≠ ⊥` of `Ordinal` is untouched bedrock (`epsilon0_ne_bot`), and nothing here identifies any rung
with ⊥ of `Ordinal`.

## Prior art — neither statement is new, and the closest forms are in the pinned Mathlib

* **`Nat.ofDigits_append_zero`** (`@[simp]`) is the exact trailing-zero shape; `Nat.ofDigits_append`
  is the general form. ⚠ **Analogue, not corollary** — those are statements about `List ℕ → ℕ`,
  these about equality of `ℕ → Fin 2` functions, and "corollary" would assert a derivation across
  a type boundary.
* **`Turing.ListBlank` / `Turing.BlankExtends`** — Mathlib's quotient of finite lists by trailing
  `default` — is `localBotEnd`'s construction under another name, and the 0-branch case is that
  quotient's defining relation. ⚠ **This is the second time this corpus has been adjacent to
  `Turing.*` without saying so**; the first was `Occurrence.lean`'s carrier being exactly Mathlib's
  `StateTransition`.
* **Cobos & Navas**, arXiv:1911.00929v2, p. 8 § 3 — the digit-word→natural encoding
  `N(w) = a₀ + a₁p + ⋯`. Filed in the project's paper library.

**Both theorems are corollaries of the `ListBlank` quotient, one through each direction of it.**
Mathlib supplies the carrier bridge: `Turing.ListBlank.nth : ListBlank Γ → ℕ → Γ` maps the quotient
into `ℕ → Fin 2`, and `localBotEnd v` is `(Turing.ListBlank.mk v).nth` (measured in the 2026-11-30 probe
below, through `Turing.ListBlank.nth_mk` and a case split on `n < v.length`).

* **`zero_branch_same`, the equality direction.** Measured 2026-08-18: a short unfolding plus
  `Quotient.sound (Or.inr ⟨1, by simp⟩)` derives it.
* **`one_branch_new`, the distinctness direction.** Measured 2026-11-30 in a scratch probe (not in the
  corpus): `Quotient.exact` turns `ListBlank.mk (v ++ [1]) = ListBlank.mk v` into a `BlankRel`, whose two
  cases fail on list length and on `[1] = List.replicate n default`; `Turing.ListBlank.ext` then carries
  that distinctness to the `nth` functions. The list case analysis is still proved by hand; Mathlib
  supplies the quotient and `ListBlank.ext`, not the distinctness of these two classes.

`#print axioms` is `[propext, Classical.choice, Quot.sound]` on both routes for both theorems, so the
`CovBy` purity caveat does not apply. The hand proofs are kept — adopting the quotient route would
import the Turing-machine tape module into a `Valuation/` file for two lemmas — and the standard name
is cited instead, which is the `CovBy` precedent. The digit-lemma and Cobos & Navas entries above are analogues as stated.
