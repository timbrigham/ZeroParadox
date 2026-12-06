import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import Mathlib.Tactic

/-!
# ZP-G: Category Theory

## Engineer's Take

In category theory terms, this is essentially the most abstract form of a
directed graph. Objects are nodes. Morphisms are directed edges. Zero is the
initial object. It has exactly one outbound edge to every other node in the
graph. It has no inbound edges from anything outside itself. Both of those
are structural axioms, not consequences. The paradox comes from being a step
structure. The one-directionness itself is precisely why you can't return to
the initial state. Zero is simultaneously the universal source and the one
thing you can never get back to.

---

## Formal Overview (AI-assisted)

Formal verification of ZP-G v1.1 (Category Theory layer).
Self-contained in category theory with one named import (I-KC, Kolmogorov complexity).

Axioms: AX-G1 (initial object exists; no terminal object), AX-G2 (source asymmetry).
Theorems: T1 (initial uniqueness), T2 (universal constituent), T3 (unreachability),
T4 (forward-only chains), T6-a/b/c (surprisal properties), T6 (informational singularity),
T7 (Categorical Zero Paradox).
T5 (functors preserve initial objects) deferred to ZP-H T-H1.
D7' (native categorical surprisal) modelled as abstract class parameter (I-KC import).
-/

namespace ZeroParadox

open CategoryTheory CategoryTheory.Limits

/-! ## I. ZPCategory — AX-G1 + AX-G2 -/

-- [ZP-CUSTOM] extends: Mathlib CategoryTheory.Limits.IsInitial | reason: Mathlib has IsInitial and IsTerminal as separate structures; it has no typeclass bundling them together with AX-G2 (source asymmetry: hom(X,0) = ∅ for non-isomorphic X). ZPCategory bundles both ZP-G axioms so they can be assumed uniformly across all ZP-G theorems without threading separate hypotheses.
/-! ### NO-GO gauges for this file's two classes.

**`ZPCategory` HAS TEETH, non-members PROVED** in § I-b, both off Mathlib: `no_zpcat_top` (every
`Preorder` with an `OrderTop`, at `Unit`, `Bool`, `Fin 3`, `Finset (Fin 4)`) and `no_zpcat_int` (`ℤ`,
for want of a least element — an initial object in a `Preorder` is exactly that). ⚠ They pin "no top"
and "a least element exists", **not** `NoMaxOrder` — having no top still permits maximal elements.

**`ZPSurprisal` is DEGENERATE.** Measured 2026-08-09: `surp := fun _ => 0` discharges `surp_id` by
`rfl`, so a category in which nothing is surprising satisfies the class. Cite a specific `surp` and
its properties, never `[ZPSurprisal C]`. -/

/-- ZPCategory bundles the two ZP-G foundational axioms onto a given category.
    AX-G1: there is an initial object 0; there is no terminal object.
    AX-G2: hom(X, 0) = ∅ for any X not isomorphic to 0 (source asymmetry). This is the standard
    notion of a *strict initial object* (Carboni–Lack–Walters 1993): every morphism into 0 is an
    isomorphism. Strict initials are the norm (toposes, extensive and cartesian closed categories);
    with AX-G1 (no terminal) this is a *non-trivial* strict initial — a strict initial that is also
    terminal forces a trivial category. -/
class ZPCategory (C : Type*) [Category C] where
  zpInitial : C
  zpIsInitial : IsInitial zpInitial
  ax_g1_no_terminal : ∀ t : C, IsEmpty (IsTerminal t)
  ax_g2 : ∀ (X : C), IsEmpty (X ≅ zpInitial) → IsEmpty (X ⟶ zpInitial)

-- Statement: Mathlib's strict-initial class: every morphism into an initial object is an iso.
-- CITED, not ZP-proved: the library home of the notion AX-G2 is paired with above.
#check @CategoryTheory.Limits.HasStrictInitialObjects
-- Statement: its accessor: under that class, any `f : A ⟶ I` with `I` initial is an iso.
#check @CategoryTheory.Limits.IsInitial.isIso_to

/-! ## I-b. Non-members of `ZPCategory`, proved

A preorder is a category (`Preorder.smallCategory`), so these are ordinary carriers, and each
obstruction is one Mathlib lemma: `CategoryTheory.Limits.isTerminalTop`
(`Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean`) and `IsInitial.orderBot`
(`Mathlib/CategoryTheory/Limits/Preorder.lean`). They are what the NO-GO gauge above cites. -/

/-- **`Statement:` no `Preorder` with a top element carries a `ZPCategory`** — `isTerminalTop` makes
    `⊤` terminal, and AX-G1 forbids a terminal object. -/
theorem no_zpcat_top (α : Type*) [Preorder α] [OrderTop α] : IsEmpty (ZPCategory α) :=
  ⟨fun Z => (Z.ax_g1_no_terminal (⊤ : α)).elim isTerminalTop⟩

/-- **`Statement:` `ℤ` carries no `ZPCategory`** — `IsInitial.orderBot` turns the initial object into
    a least integer, and `⊥ - 1` is smaller. Independent of `no_zpcat_top`: `ℤ` has no top either. -/
theorem no_zpcat_int : IsEmpty (ZPCategory ℤ) :=
  ⟨fun Z => by
    haveI : OrderBot ℤ := IsInitial.orderBot Z.zpIsInitial
    exact absurd (bot_le : (⊥ : ℤ) ≤ ⊥ - 1) (by omega)⟩

-- Statement: four finite instantiations of `no_zpcat_top` — each has a top, so each is a non-member.
example : IsEmpty (ZPCategory Unit)             := no_zpcat_top Unit
example : IsEmpty (ZPCategory Bool)             := no_zpcat_top Bool
example : IsEmpty (ZPCategory (Fin 3))          := no_zpcat_top (Fin 3)
example : IsEmpty (ZPCategory (Finset (Fin 4))) := no_zpcat_top (Finset (Fin 4))

-- Statement: the other direction, for a preorder: if every element has something strictly above it
-- (the shape of ZP-A's `HasNoTop`), no object is terminal. That condition gives AX-G1's no-terminal
-- half on carriers that satisfy it; it is a hypothesis here, not a property of every ZP-A carrier.
-- Standard: in a preorder a terminal object is a greatest element (Mathlib `IsTerminal.orderTop`,
-- `Mathlib/CategoryTheory/Limits/Preorder.lean`; nLab, *terminal object*).
example (α : Type) [Preorder α] (h : ∀ x : α, ∃ y, x < y) : ∀ t : α, IsEmpty (IsTerminal t) :=
  fun t => ⟨fun ht => by
    obtain ⟨y, hy⟩ := h t
    exact lt_irrefl _ (lt_of_lt_of_le hy (leOfHom (ht.from y)))⟩
-- Statement: AX-G1's initial-object half on every `ZPSemilattice`, in ZP-A's induced order, is the
-- `example` after `th1_fa` in `ZeroParadox/Multihomed/CategoricalBridge.lean`, with its `Unit` control.

/-! ## II. ZPSurprisal — I-KC Import (D7') -/

-- [ZP-CUSTOM] no Mathlib analog | reason: No formalization of Kolmogorov complexity was located in the Mathlib then pinned (`5450b53`) as of 2026-10-04; the search is recorded in `ZeroParadox/Information/Disjunctive.md`. Outside Mathlib, K is now in the build: the Lake dependency AlexeyMilovanov/kolmogorov-complexity-lean (commit 7e7111685355e3e7925c32621788e977ca53108f) defines `plainK` and `KPPlain`, and `ZeroParadox/Information/BrudnoBridge.lean` restates, for `trials` and `MLRandom`, its entropy-rate theorems (SUV Thm 148 and Problems 238, 239, which this corpus labels Brudno; the dependency does not use the name) and its prefix-complexity Levin–Schnorr criterion (SUV Thm 94(d)), SUV being Shen, Uspensky, Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*, AMS 2017 (facebookresearch/atlas-lean also defines `K`, commit acf9c1f8, read at its source by a prior-art gate on 2026-10-31 and not a dependency). ZPSurprisal is not tied to that K: it is an import stub for the I-KC axiom (D7') that models conditional K-complexity as an abstract ℕ-valued morphism assignment. The one field (surp_id: identity morphisms have zero surprisal) is the only structurally usable I-KC axiom in the ZP-G theorems; no further K-complexity content is formalized for them.
/-- ZPSurprisal models the I-KC import: conditional Kolmogorov complexity K(x_B | x_A).
    D7' assigns surprisal I(f) = K(x_B | x_A) to each morphism f: A → B.
    K is well-defined up to additive constant c; structural claims (zero/undefined/finite)
    are constant-invariant. T6-a (I(id_A) = 0) is an I-KC axiom, not Lean-derivable. -/
class ZPSurprisal (C : Type*) [Category C] [ZPCategory C] where
  surp : {A B : C} → (A ⟶ B) → ℕ
  surp_id : ∀ (A : C), surp (𝟙 A) = 0

/-! ## III. T1–T4 — Core Categorical Theorems -/

/-- T1 — Uniqueness of the Initial Object.
    Any two initial objects in C are uniquely isomorphic.
    Standard category theory; immediate from IsInitial.uniqueUpToIso. -/
theorem t1_initial_unique {C : Type*} [Category C] [ZPCategory C]
    {A B : C} (hA : IsInitial A) (hB : IsInitial B) : Nonempty (A ≅ B) :=
  ⟨hA.uniqueUpToIso hB⟩

-- Statement: T1 at full strength, unique up to unique isomorphism: some `A ≅ B` equals every
-- `A ≅ B`. `t1_initial_unique` states only `Nonempty (A ≅ B)`, and its `[ZPCategory C]` is unused.
example {C : Type*} [Category C] {A B : C} (hA : IsInitial A) (hB : IsInitial B) :
    ∃ i : A ≅ B, ∀ j : A ≅ B, j = i :=
  ⟨hA.uniqueUpToIso hB, fun _ => Iso.ext (hA.hom_ext _ _)⟩

/-- T2 — Universal Constituent (AX-G1 / D3).
    The initial object 0 maps uniquely to every object X. -/
theorem t2_universal_constituent {C : Type*} [Category C] [ZPC : ZPCategory C] (X : C) :
    ∃ f : ZPC.zpInitial ⟶ X, ∀ g : ZPC.zpInitial ⟶ X, f = g :=
  ⟨ZPC.zpIsInitial.to X, fun g => ZPC.zpIsInitial.hom_ext _ g⟩

/-- T3 — Unreachability of 0 (AX-G2).
    For any X not isomorphic to 0, hom(X, 0) = ∅. Direct from AX-G2. -/
theorem t3_unreachability {C : Type*} [Category C] [ZPC : ZPCategory C]
    (X : C) (hne : IsEmpty (X ≅ ZPC.zpInitial)) :
    IsEmpty (X ⟶ ZPC.zpInitial) :=
  ZPC.ax_g2 X hne

/-- T4 — Chains are Forward-Only (AX-G2).
    `Statement:` for one object `X` not isomorphic to 0 there is no morphism `X ⟶ 0`; the argument
    `_f : 0 ⟶ X` is unused, so this is `t3_unreachability` with an ignored argument, and no chain is
    stated. `Reading:` applied at the last object of a chain out of 0, it is the PDF's forward-only chain. -/
theorem t4_chains_forward_only {C : Type*} [Category C] [ZPC : ZPCategory C]
    (X : C) (hne : IsEmpty (X ≅ ZPC.zpInitial))
    (_f : ZPC.zpInitial ⟶ X) :
    IsEmpty (X ⟶ ZPC.zpInitial) :=
  t3_unreachability X hne

/-! ## IV. T6 — Informational Singularity (D7', I-KC) -/

/- T6-b/c: what the Lean states, and the withdrawn PDF argument
   The PDF's T6-b states strict inequality: I(f) > 0 when A ≠ B (the empty program
   cannot reproduce x_B from x_A when they encode distinct states). The PDF's T6-c
   argues monotone accumulation from subadditivity of K, an upper bound:
     K(x_n|x_0) ≤ ∑ K(x_{k+1}|x_k) + O(n·c).
   The dependency's forms and the measured limits: `ZeroParadox/Category/Category.md`.
   Neither claim is captured by ZPSurprisal. That typeclass abstracts only the
   structural skeleton of K — surp_id (zero identity surprisal) and surp : hom → ℕ
   (non-negative by type). The Lean proofs of T6-b and T6-c reduce to Nat.zero_le _,
   which is trivially true for any ℕ-valued function, not K-specifically derived.
   This is the same category as DA-1 Path 3's Kolmogorov content in the formal document **ZP-E** (DA-1 insert § IV) —
   a PDF cross-reference, not a Lean file: that prose was generated by the ZP-E build script, and
   with the ZP-E PDF it is in the v6.0 archive; it exists in no Lean source.
   The archived ZP-G argument that surprisal accumulates along chains is withdrawn; see
   RELEASES.md v7.0 and Category.md. What is proved here is non-negativity only. K itself is
   now in the build (`plainK`, `KPPlain` from kolmogorov-complexity-lean at commit 7e71116;
   see `ZeroParadox/Information/BrudnoBridge.lean`), but T6-b/c are not proved from it and
   ZPSurprisal is not tied to it; Path 3's argument is likewise not formalized (searched in
   three phrasings, 2026-11-07; the record is ZP-J's DA-1 paragraph, in the v6.0 archive).
   The I-KC import marks this boundary: structural implications are Lean-verified; this AIT content is not.
   T6-b/c are not load-bearing for any subsequent formal result. The load-bearing
   singularity claim — that surprisal diverges along sequences approaching ⊥ — is
   separately proved in t2_diverges using Q₂'s specific structure, without K. -/

/-- T6-a — Surprisal of Identity is Zero.
    I(id_A) = K(x_A | x_A) = 0 (up to c): the empty program reproduces x_A given x_A.
    From I-KC (ZPSurprisal.surp_id). -/
theorem t6a_identity_surprisal {C : Type*} [Category C] [ZPCategory C]
    [ZPS : ZPSurprisal C] (A : C) :
    ZPS.surp (𝟙 A) = 0 :=
  ZPS.surp_id A

/-- T6-b — Non-Negative Surprisal.
    I(f) = K(x_B | x_A) ≥ 0: program length is non-negative.
    Trivially true since surp : ... → ℕ. -/
theorem t6b_surprisal_nonneg {C : Type*} [Category C] [ZPCategory C]
    [ZPS : ZPSurprisal C] {A B : C} (f : A ⟶ B) :
    0 ≤ ZPS.surp f :=
  Nat.zero_le _

/-- T6-c — Surprisal Sum is Non-Negative.
    The total surprisal ∑ I(X_k → X_{k+1}) over a morphism chain of length n is ≥ 0.
    Proved by non-negativity of ℕ (Nat.zero_le). This establishes a lower bound only;
    the divergence claim (surprisal → ∞ along sequences approaching 0) is a separate
    result proved in t2_diverges, which uses the specific structure of Q₂. -/
theorem t6c_surprisal_sum_nonneg {C : Type*} [Category C] [ZPCategory C]
    [ZPS : ZPSurprisal C] {n : ℕ}
    (objs : Fin (n + 1) → C)
    (morphs : ∀ k : Fin n, objs k.castSucc ⟶ objs k.succ) :
    0 ≤ Finset.sum Finset.univ (fun k => ZPS.surp (morphs k)) :=
  Nat.zero_le _

/-- T6 — Informational Singularity of 0.
    Part I: outward surprisal from 0 is defined and non-negative (T6-b).
    Part II: inward surprisal to 0 is undefined — no morphism X → 0 exists for X ≇ 0 (T3).
    The initial object is an informational singularity: accessible outward, a dead end
    inward. Uniqueness among objects is not stated here (the `example` below gives its structural
    half). The singularity is structural (domain-absent), not numerical (divergence). -/
theorem t6_informational_singularity {C : Type*} [Category C] [ZPC : ZPCategory C]
    [ZPS : ZPSurprisal C]
    (X : C) (hne : IsEmpty (X ≅ ZPC.zpInitial)) :
    (∀ f : ZPC.zpInitial ⟶ X, 0 ≤ ZPS.surp f) ∧
    IsEmpty (X ⟶ ZPC.zpInitial) :=
  ⟨fun f => t6b_surprisal_nonneg f, t3_unreachability X hne⟩

-- Statement: T6's "unique object", its structural half: every `X` not isomorphic to 0 receives a
-- morphism from an object not isomorphic to it (0 itself). With `t3_unreachability` (no `X` not
-- isomorphic to 0 maps into 0), the inward dead end singles out 0 up to isomorphism; this example alone
-- does not. Part I's outward conjunct above is `Nat.zero_le`.
example {C : Type*} [Category C] [Z : ZPCategory C] (X : C) (hX : IsEmpty (X ≅ Z.zpInitial)) :
    ∃ Y : C, IsEmpty (Y ≅ X) ∧ Nonempty (Y ⟶ X) :=
  ⟨Z.zpInitial, ⟨fun i => hX.false i.symm⟩, ⟨Z.zpIsInitial.to X⟩⟩

/-! ## V. T7 — The Categorical Zero Paradox (Closing Theorem) -/

/-- T7 — The Categorical Zero Paradox.
    Assembly of T2, T3, T4, T6. 0 is simultaneously the universal categorical source
    (Part I) and the unique object unreachable from outside (Part II). Chains from 0 are
    forward-only (Part III). 0 is an informational singularity: defined outward,
    undefined inward (Part IV). The paradox is a structural inversion, not a contradiction.
    Dependencies: AX-G1, AX-G2, D3, D5, D7', I-KC, T2, T3, T4, T6. BA-G1 not a dependency. -/
theorem t7_categorical_zero_paradox {C : Type*} [Category C] [ZPC : ZPCategory C]
    [ZPS : ZPSurprisal C] :
    (∀ X : C, ∃ f : ZPC.zpInitial ⟶ X, ∀ g : ZPC.zpInitial ⟶ X, f = g) ∧
    (∀ X : C, IsEmpty (X ≅ ZPC.zpInitial) → IsEmpty (X ⟶ ZPC.zpInitial)) ∧
    (∀ X : C, IsEmpty (X ≅ ZPC.zpInitial) → ∀ _f : ZPC.zpInitial ⟶ X,
      IsEmpty (X ⟶ ZPC.zpInitial)) ∧
    (∀ X : C, IsEmpty (X ≅ ZPC.zpInitial) →
      (∀ f : ZPC.zpInitial ⟶ X, 0 ≤ ZPS.surp f) ∧ IsEmpty (X ⟶ ZPC.zpInitial)) :=
  ⟨t2_universal_constituent, ZPC.ax_g2,
   fun X hne _f => t3_unreachability X hne,
   fun X hne => t6_informational_singularity X hne⟩

/-! T5 — Functors Preserve Initial Objects. Deferred to ZP-H T-H1.
    For each instantiation functor F ∈ {F_A, F_B, F_C, F_D}, F(0) is initial in the codomain.
    Verified by direct universal property check in ZP-H. No Lean theorem here — a vacuous
    `True := trivial` stub would misrepresent the theorem list. -/

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox CategoryTheory

#print axioms t1_initial_unique
#print axioms t2_universal_constituent
#print axioms t3_unreachability
#print axioms t4_chains_forward_only
#print axioms t6a_identity_surprisal
#print axioms t6b_surprisal_nonneg
#print axioms t6c_surprisal_sum_nonneg
#print axioms t6_informational_singularity
#print axioms t7_categorical_zero_paradox
#print axioms no_zpcat_top
#print axioms no_zpcat_int

end PurityCheck

/-! ## Appendix — ForkCat: A Concrete ZPCategory Instance

Closes the vacuity risk identified in peer review: every ZPG theorem is universally
quantified over [ZPCategory C] with no concrete C exhibited. ForkCat provides one.

Objects: zero (initial), left, right. Morphisms: identities plus zero → left and
zero → right, nothing else. Zero is initial; no terminal object exists; AX-G2 holds.
-/

section ForkCat

open ZeroParadox CategoryTheory CategoryTheory.Limits

/-- Three objects: the initial zero and two non-initial leaves. -/
inductive ForkObj : Type | zero | left | right deriving DecidableEq

/-- Morphisms: one identity per object, plus two arrows out of zero. Nothing else. -/
inductive ForkHom : ForkObj → ForkObj → Type
  | idZ : ForkHom .zero  .zero
  | toL : ForkHom .zero  .left
  | toR : ForkHom .zero  .right
  | idL : ForkHom .left  .left
  | idR : ForkHom .right .right

instance {X Y : ForkObj} : Subsingleton (ForkHom X Y) :=
  ⟨fun f g => by cases f <;> cases g <;> rfl⟩

private def forkId : ∀ (X : ForkObj), ForkHom X X
  | .zero  => .idZ
  | .left  => .idL
  | .right => .idR

private def forkComp : ∀ {X Y Z : ForkObj}, ForkHom X Y → ForkHom Y Z → ForkHom X Z
  | _, _, _, .idZ, .idZ => .idZ
  | _, _, _, .idZ, .toL => .toL
  | _, _, _, .idZ, .toR => .toR
  | _, _, _, .toL, .idL => .toL
  | _, _, _, .toR, .idR => .toR
  | _, _, _, .idL, .idL => .idL
  | _, _, _, .idR, .idR => .idR

instance forkCategory : Category ForkObj where
  Hom   := ForkHom
  id    := forkId
  comp  := forkComp
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  assoc   := fun f g h => by cases f <;> cases g <;> cases h <;> rfl

instance (Y : ForkObj) : Unique (ForkObj.zero ⟶ Y) where
  default := match Y with | .zero => .idZ | .left => .toL | .right => .toR
  uniq    := fun f => by cases f <;> rfl

noncomputable instance forkZPCategory : ZPCategory ForkObj where
  zpInitial        := .zero
  zpIsInitial      := IsInitial.ofUnique ForkObj.zero
  ax_g1_no_terminal := by
    intro t; exact ⟨fun ht =>
      match t with
      | .zero  => nomatch (ht.from .left)
      | .left  => nomatch (ht.from .right)
      | .right => nomatch (ht.from .left)⟩
  ax_g2 := by
    intro X hX
    match X with
    | .zero  => exact hX.elim (Iso.refl ForkObj.zero)
    | .left  => exact ⟨fun f => nomatch f⟩
    | .right => exact ⟨fun f => nomatch f⟩

end ForkCat
