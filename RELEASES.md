> **A note on transparency:** This file lives in the public repository but is intentionally unlinked from the main project index. It is the release history for GitHub releases and Zenodo snapshots. The main entry point for the Zero Paradox is the [Formal Index](README.md).

# Zero Paradox: Release History

Each GitHub release triggers an automatic Zenodo snapshot with a permanent DOI. This file is the human-readable record of what warranted each release and what the next threshold is.

---

## v1.0 - 2026-05-07

**Why this release:** First public Zenodo snapshot. Ten formal layers fully verified sorry-free in Lean 4 + Mathlib. Zenodo integration established via `.zenodo.json`.

**What is included:**
- ZP-A through ZP-K (ten layers; ZP-F intentionally skipped)
- All formal PDFs and illustrated companions
- Lean 4 source with clean build (no sorries)
- Full scripts/ transparency copy of PDF build tooling

**Document versions at this release:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.13 |
| ZP-B p-Adic Topology | v1.6 |
| ZP-C Information Theory | v1.12 |
| ZP-D State Layer | v1.8 |
| ZP-E Bridge Document | v3.12 |
| ZP-G Category Theory | v1.7 |
| ZP-H Categorical Bridge | v1.11 |
| ZP-I Inside Zero | v1.8 |
| ZP-J Self-Reference | v1.1 |
| ZP-K Computational Grounding | v1.3 |

**Next threshold:** v1.1 on first substantive reviewer feedback round; v2.0 if a new formal layer is added or a major theorem status changes.

---

## v1.1 - 2026-05-09

**Why this release:** ZP-F (The Counterexamples) added - the Archimedean counterexample layer completing the ZP-F / ZP-B Ostrowski classification pair.

**What changed:**
- ZP-F added: formal layer, Lean proof (sorry-free), and illustrated companion
- Ostrowski classification notes cross-referenced in ZPF.lean and ZPB.lean
- Foreword v1.7: ZP-K Classical.choice dependency scoped as Lean infrastructure
- ZP-J companion v1.1: CC-2 status corrected to metatheoretic commitment within ZF+AFA
- ABOUTME: Riemann sphere as early geometric intuition

**Document versions at this release:**
| Document | Version |
|----------|---------|
| ZP-F The Counterexamples | v1.0 (new) |
| ZP-F Illustrated Companion | v1.7 (new) |
| ZP-J Illustrated Companion | v1.1 |
| Foreword | v1.7 |

**Next threshold:** v1.2 on first substantive reviewer feedback round addressed; v2.0 if a new formal layer is added or a major theorem status changes.

---

## v2.0 - 2026-05-24

**Why this release:** Two new formal Lean layers added (ZP-L and ZP-M), clearing the stated v2.0 threshold. ZP-L establishes ε₀ as the exact ordinal snap threshold with 24 sorry-free theorems. ZP-M formally bridges the Kleene quine (ZP-K) and ordinal fixed-point (ZP-L) as the same diagonalization pattern.

**What changed:**
- ZP-L Incomputability Convergence: new formal layer — axiom footprint convergence, Roger fixed-point stability, ε₀ as snap threshold, 2-adic tower convergence to 0, Kleene-ordinal snap bridge, canonical snap map (24 theorems, sorry-free, May 2026)
- ZP-M Kleene-Ordinal Bridge: new formal Lean layer — snapEmbed type bridge (MachinePhase → ℤ_[2]), hfp closure theorem, zpm_triangle (ordinal-2adic-phase triangle co-proved), both_fixed_points_exist (Kleene and ε₀ fixed points in same formal context), Remark R-M.1 (DA-1 Path 2 retrospective analysis). Lean source only at this release; formal PDF document pending.
- ZP-K Computational Grounding: v1.3 → v1.6 — Lean proof completed sorry-free; ZPK.lean covers IsKleeneFixedPoint, selfApply_partrec, T-COMP four-way equivalence, da1_closed_concrete
- ZP-E Bridge Document: v3.12 → v3.15 — multiple adversary-review precision fixes; DA-1 Path 2 forward reference to ZP-M R-M.1 added
- ZP-B, ZP-C, ZP-D, ZP-F, ZP-G, ZP-H, ZP-I, ZP-J: accumulated adversary-review fixes and companion updates across all layers
- README: ZPM added to Lean verification table; Classical.choice necessity added to Question Register; purity note updated
- scripts/: three AR-2026-05-23 prose fixes synced (scope overclaim in Philosophical Question, reachability claim in Foreword, false universal in ZP-K companion)

**Document versions at v2.0:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.13 |
| ZP-B p-Adic Topology | v1.8 |
| ZP-C Information Theory | v1.13 |
| ZP-D State Layer | v1.9 |
| ZP-E Bridge Document | v3.15 |
| ZP-F The Counterexamples | v1.1 |
| ZP-G Category Theory | v1.8 |
| ZP-H Categorical Bridge | v1.12 |
| ZP-I Inside Zero | v1.9 |
| ZP-J Self-Reference | v1.2 |
| ZP-K Computational Grounding | v1.6 |
| ZP-L Incomputability Convergence | v1.0 (new) |
| ZP-M Kleene-Ordinal Bridge | Lean source only (ZPM.lean) at v2.0 — PDF added in v2.1 |

**Next threshold:** v2.1 on first substantive reviewer feedback round addressed after v2.0; v3.0 if another new formal layer is added (ZP-N constructive ordinal validation is the current candidate).

---

## v2.1 - 2026-05-28

This entry was written to this file but never tagged; no v2.1 release or Zenodo snapshot exists.

**Why this release:** ZP-J v2.0 is a major document update (seven new sections added: Aczel DC-free connection, ValuationStructure→AbstractSelfApp→AFAStructure abstraction chain, concrete instances, APG decoration uniqueness). The ZPJ Lean sub-layer is correspondingly expanded with a complete sorry-free chain from valuation structure through APG decoration uniqueness — the most substantial new formal content since v2.0.

**What changed:**
- ZP-M Kleene-Ordinal Bridge: Lean source only → v1.0 full document — formal PDF and illustrated companion added. snapEmbed type bridge (MachinePhase → ℤ_[2]), hfp gap closed (hfp_from_epsilon_zero), zpm_triangle (all three triangle edges co-proved), both_fixed_points_exist, Remark R-M.1 (DA-1 Path 2 boundary). Companion v1.0 with triangle diagram and diagonalization pattern diagram.
- ZP-J Self-Reference: v1.2 → v2.0 — Sections VII-X added covering the DC-free Aczel fixed-point connection (ZPJ_AczelConn), the full abstraction chain (ZPJ_SelfApp, ZPJ_Scale, ZPJ_ScaleBridge, ZPJ_Model, ZPJ_OntBridge), and APG decoration uniqueness (ZPJ_APG). Companion v1.4 → v1.6 with five new sections matching the document. All adversary-reviewed.
- ZPJ Lean sub-layer (new sorry-free files): `ZPJ_SelfApp` (AbstractSelfApp typeclass), `ZPJ_Scale` (ValuationStructure + ℤ_[2] parallel), `ZPJ_ScaleBridge` (ValBridge drops ZPSemilattice constraint; formal ℤ_[2] instance closes AFA/ZFC gap), `ZPJ_Model` (ℕ∞ concrete instance with inverted order), `ZPJ_OntBridge` (OntologicalStates direct AbstractSelfApp path), `ZPJ_APG` (Accessible Pointed Graph definition + DecorationUniverse + decoration uniqueness proved via strong induction on reach cardinality)
- ZP-A Lattice Algebra: v1.13 → v1.14 — CC-2 label updated from "Conditional Claim" to "Forced Metatheoretic Commitment"; three-layer Lean scope note distinguishing ZFC-clean results, AFAStructure-conditional results, and prose-level set-theoretic commitment
- Foreword: v1.8 → v2.1 — orthogonal/contact-point framing for the ZFC/AFA relationship; CC-2 row updated to Forced Metatheoretic Commitment with Foundation/AFA dual framing
- Philosophical Question: v1.3 → v1.5 — §II addition: orthogonal framing, contact point v₂(0)=∞, machine-verified ZPJ_ScaleBridge result, AFA dependency made precise
- LEAN_CUSTOM_REGISTRY.md: new public document — register of all custom Lean definitions, typeclasses, and instances with Mathlib relationship and engineering rationale for each
- `[ZP-CUSTOM]` inline comments: 23 structured comments added across 13 Lean files, greppable format for register regeneration
- Companion fixes (across all layers): version numbers stripped from companion body prose and cross-document references per CLAUDE.md standing rule; ZP-C v1.13→v1.14, ZP-D v1.9→v1.10, ZP-E v3.15→v3.16, ZP-G v1.8→v1.9, ZP-H v1.12→v1.13 (Open Items Register header cleanup)
- scripts/: all modified build scripts synced to scripts/ folder

**Document versions at v2.1:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.14 |
| ZP-B p-Adic Topology | v1.8 |
| ZP-C Information Theory | v1.14 |
| ZP-D State Layer | v1.10 |
| ZP-E Bridge Document | v3.16 |
| ZP-F The Counterexamples | v1.2 |
| ZP-G Category Theory | v1.9 |
| ZP-H Categorical Bridge | v1.13 |
| ZP-I Inside Zero | v1.9 |
| ZP-J Self-Reference | v2.0 |
| ZP-K Computational Grounding | v1.6 |
| ZP-L Incomputability Convergence | v1.0 |
| ZP-M Kleene-Ordinal Bridge | v1.0 (new) |

**Next threshold:** v2.2 on next substantive reviewer feedback round; v3.0 on new formal layer (ZP-N constructive ordinal validation remains the current candidate).

---

## v2.2 - 2026-05-31

**Why this release:** K-series vocabulary round (K-11 through K-24) applied across all layers — systematic replacement of imprecise terms (topological isolation → clopen separation, first atomic state → minimum nonzero state, null state → ⊥). New sorry-free Lean proofs in ZPJ_APG. ZP-E companion Goodstein/proof-theoretic context for ε₀. Full palette standardization pass — all 16 PDFs rebuilt from zp_utils to ensure consistent colors and formatting across the document set.

**What changed:**
- ZP-B p-Adic Topology: v1.8 → v1.9 — K-17 vocab fix ("First Atomic State" → "minimum nonzero state, ε₀")
- ZP-C Information Theory: v1.14 → v1.17 — K-19/K-21 vocab fixes; null state → ⊥ throughout body prose; palette rebuild; companion v2.4 → v2.6; version strings removed from Remark R5 label_box
- ZP-D State Layer: v1.10 → v1.11 — K-11/K-18 vocab fixes; companion v1.9 → v1.11
- ZP-E Bridge Document: v3.16 → v3.19 — K-22 vocab fix; null state → ⊥ and version refs removed from body prose; palette rebuild; companion v1.10 → v1.11 (Goodstein/proof-theoretic context for ε₀); version string removed from T-BUF li() call
- ZP-F The Counterexamples: v1.2 → v1.4 — K-16 vocab fix; null state → ⊥ in preamble; palette rebuild; companion v1.10 → v1.12
- ZP-G Category Theory: v1.9 → v1.11 — local make_doc override removed; version subheader style fixed; version refs stripped from body prose; palette rebuild; companion v1.5 → v1.8
- ZP-H Categorical Bridge: v1.13 → v1.15 — K-13 vocab fix; CC-1 framing updated (derived theorem in ZP-J, not freestanding modelling commitment); version ref stripped; palette rebuild; companion v1.5 → v1.13
- ZP-I Inside Zero: v1.8 → v1.10 — null state → ⊥ and version refs removed from body prose; palette rebuild; companion updated
- ZP-J Self-Reference: v1.2 → v2.1 — Sections VII-X added; version changelog removed from preamble; version strings stripped from section headers and endnote; ZPJ_APG.lean val_iterate and scale_iterate_unique_fp proved sorry-free; companion v1.4 → v1.23
- ZP-J AFA Addendum: v1.0 → v1.2 — COMP_BLUE header banner added; version changelog removed from preamble; palette rebuild
- ZP-K Computational Grounding: v1.3 → v1.7 — Lean proof completed sorry-free; version changelog removed from preamble; stale version refs stripped; palette rebuild; companion v1.6 → v1.8
- ZP-L Incomputability Convergence: v1.0 — palette rebuild; companion v1.0 → v1.4
- ZP-M Kleene-Ordinal Bridge: v1.0 — palette rebuild; companion v1.0 → v1.2
- Foreword: v2.1 → v2.5 — porthole precision, ZF/ZFC scope, fix() coverage; palette rebuild
- Philosophical Question: v1.3 → v1.11 — bridge → connecting argument, scope fixes; palette rebuild
- README/GUIDE: Question Register Open Questions link; vocabulary and prose precision pass; version table updated
- LEAN_CUSTOM_REGISTRY.md: [ZP-CUSTOM] inline comments across 13 Lean files
- zp_utils: build gate added enforcing banned vocabulary and version-in-prose rules on all future PDF builds

**Document versions at v2.2:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.14 |
| ZP-B p-Adic Topology | v1.9 |
| ZP-C Information Theory | v1.17 |
| ZP-D State Layer | v1.11 |
| ZP-E Bridge Document | v3.19 |
| ZP-F The Counterexamples | v1.4 |
| ZP-G Category Theory | v1.11 |
| ZP-H Categorical Bridge | v1.15 |
| ZP-I Inside Zero | v1.10 |
| ZP-J Self-Reference | v2.1 |
| ZP-J AFA Addendum | v1.2 |
| ZP-K Computational Grounding | v1.7 |
| ZP-L Incomputability Convergence | v1.0 |
| ZP-M Kleene-Ordinal Bridge | v1.0 |

**Next threshold:** v2.3 on next substantive reviewer feedback round; v3.0 on new formal layer.

---

## v2.3 - 2026-06-10

**Why this release:** Accumulated documentation and formal-content work since v2.2 - the ZP-J Wheel Addendum (the wheel of fractions proved a wheel, conjecture to theorem) and the diagonal fixed point keystone surfaced across the README and Foreword - a meaningful, reader-facing state of the framework.

**What changed:**
- ZP-J Wheel Addendum: new v1.0 formal document - the wheel of fractions ⊙_S A = (A×A)/≡_S is a wheel (Carlström Definition 1.1, all eight axioms / 14 unbundled fields) for any commutative ring A and multiplicative submonoid S; choice-free (`[propext, Quot.sound]`); `inf_ne_bot` porthole (∞ ≠ ⊥ given 0 ∉ S). Machine-verified in `ZPJ_WheelFrac.lean` (Lean source predates this release). Carlström citation verified against the 2001:11 primary source. Linked in README and GUIDE.
- Foreword: v2.5 → v2.7 - §IV gains the diagonal fixed point keystone (⊥ as the same self-referential fixed point across the layers; Quine atom / Kleene quine / v₂(0)=∞ / categorical initial as faces; the Gödel inversion), anchored to Lawvere's fixed-point theorem as the recognized unification of the classical diagonal family. Honesty fence throughout - ZP situated in the Lawvere lineage, not claimed as a proved instance.
- README: front-matter overhaul (five rounds) - Central Result reordered (plain claim + scope lead, derivation chain folded); Framework tables condensed, Lean-verification table moved above the PDF table; Axiomatic Commitments table, closed Question Register items, and the Purity note folded into collapsible blocks; MC-1 surfaced as a visible note; internal labels de-jargoned from the cold-reader path.
- Naming conventions (CLAUDE.md + README): CC-2 presented as "the Quine atom" (additive); the keystone named "the diagonal fixed point."
- `.zenodo.json`: ZP-J clause updated to include the wheel of fractions; ZP-F phrasing aligned to "ordered fields" (with a matching README tweak).

**Document versions at v2.3:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.14 |
| ZP-B p-Adic Topology | v1.9 |
| ZP-C Information Theory | v1.17 |
| ZP-D State Layer | v1.11 |
| ZP-E Bridge Document | v3.19 |
| ZP-F The Counterexamples | v1.4 |
| ZP-G Category Theory | v1.11 |
| ZP-H Categorical Bridge | v1.15 |
| ZP-I Inside Zero | v1.10 |
| ZP-J Self-Reference | v2.1 |
| ZP-J AFA Addendum | v1.2 |
| ZP-J Wheel Addendum | v1.0 (new) |
| ZP-K Computational Grounding | v1.7 |
| ZP-L Incomputability Convergence | v1.0 |
| ZP-M Kleene-Ordinal Bridge | v1.0 |

**Next threshold:** v3.0 on a new formal layer (ZP-N constructive ordinal validation candidate); a v2.4 doc release if the OQ-G3 / MC-1-theorem work lands (MC-1's correspondence upgraded from modeling commitment to theorem).

---

## v2.4 - 2026-06-11

**Why this release:** The OQ-G3 / MC-1 work landed - the snap floor is now realized as genuine functors into the real domain categories, MC-1's correspondence half is formal, and the choice-free core is surfaced as a checkable artifact - the v2.4 doc release the v2.3 threshold anticipated, plus accumulated cleanup.

**What changed:**
- MC-1 remediation / OQ-G3: the snap floor realized as sorry-free Lean `CategoryTheory.Functor` terms into the real Mathlib categories - F_B into `TopCat` (⊥ = the inverse limit of the clopen-ball tower, ⋂ B(0,2⁻ⁿ) = {0}), F_D into `ModuleCat ℂ` (⊥ = `StateSpace 0`, the initial zero object; embeddings proved isometric), F_C into `KleisliCat PMF` (⊥ = `Fin 0` initial, with no stochastic map returning to it - AX-G2 realized as a theorem). Bundled as `mc1_correspondence`. MC-1's correspondence half is upgraded from a modeling commitment to a formal result; the literal cross-category identity stays a chosen commitment (the residue). New Lean files `ZPH_TopFunctor`/`ZPH_HilbFunctor`/`ZPH_InfoFunctor`/`ZPH_MC1`. The earlier ℕ-shaped proxy categories are superseded; the ZP-H "OQ-G3 fully closed" docstring overclaim was corrected.
- ZP-H Native Categories Addendum: new v1.0 formal document presenting the above ("The Snap Floor in Native Categories"). Linked in README and GUIDE.
- The Choice-Free Core: new v1.0 framework-wide addendum, plus the checkable artifact `ZeroParadox/AxiomProfile.lean` - the central theorem T-SNAP is machine-verified to depend on no axioms at all; the lattice (ZP-A) and the Quine-atom self-reference (ZP-J) are choice-free; `Classical.choice` is confined to the analytic realizations, inherited from Mathlib, with its necessity there open. Surfaced in README (Central Result, Formal Verification, Question Register) and recorded as the lead outreach artifact.
- Question Register restructure: split into genuinely-open questions, a new **Design Commitments** table (Temperature T parameter, DP-2, MC-1 identity), and resolved-with-commitment. DA-1 moved to resolved (closed given DP-2; "Path 2" reframed as a foundational commitment, not a gap); OQ-G3 moved to resolved (functor construction closed). Verification-status and Classical.choice rows sharpened.
- Engineer's Takes: filled in Tim's voice for the four new functor files, ZP-L, and AxiomProfile; a hard pre-release gate added to CLAUDE.md (no release while any `TODO (Tim)` Engineer's Take is unfilled).
- Naming convention (CLAUDE.md): MC-1 status convention (correspondence derived / identity a commitment; additive, no new readable name).
- Cleanup: `.gitignore` now ignores all `*.log`; `.zenodo.json` description updated (choice-free core + the native-category functors).

**Document versions at v2.4:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.14 |
| ZP-B p-Adic Topology | v1.9 |
| ZP-C Information Theory | v1.17 |
| ZP-D State Layer | v1.11 |
| ZP-E Bridge Document | v3.19 |
| ZP-F The Counterexamples | v1.4 |
| ZP-G Category Theory | v1.11 |
| ZP-H Categorical Bridge | v1.15 |
| ZP-H Native Categories Addendum | v1.0 (new) |
| ZP-I Inside Zero | v1.10 |
| ZP-J Self-Reference | v2.1 |
| ZP-J AFA Addendum | v1.2 |
| ZP-J Wheel Addendum | v1.0 |
| ZP-K Computational Grounding | v1.7 |
| ZP-L Incomputability Convergence | v1.0 |
| ZP-M Kleene-Ordinal Bridge | v1.0 |
| ZP Choice-Free Core Addendum | v1.0 (new) |

**Next threshold:** v3.0 on a new formal layer (ZP-N constructive-ordinal validation, which doubles as the unit test for the Classical.choice-necessity question); a v2.5 doc release on the next substantive reviewer-feedback round or accumulated documentation work.

---

## v2.5 - 2026-06-17

This entry was written to this file but never tagged; no v2.5 release or Zenodo snapshot exists, and v2.6 supersedes it.

**Why this release:** ZP-P "The Fixed-Point Fork" added as a synthesis layer, plus the new ZP-J Wheel illustrated companion and a project-wide rendered-version cleanup (C1). A minor doc release per the v2.4 threshold: ZP-P proves no new foundational result, so v3.0 stays reserved for a new foundational layer.

**What changed:**
- ZP-P The Fixed-Point Fork: new synthesis layer (PDF + Lean `ZPP.lean` / `ZPP_Coalgebra.lean` / `ZPP_Ostrowski.lean`, wired into `Basic.lean`). The μ/ν fork schema (least and greatest fixed point collapse to one point iff the self-map has a unique fixed point) is choice-free `[propext, Quot.sound]`; the categorical-parent instance (the leaf-free functor's W-type empty / M-type inhabited) and the number-system instance (ℝ vs ℚ₂ via Ostrowski) are theorem-backed, with `Classical.choice` confined to the non-well-founded / analytic realizations and inherited from Mathlib. Three tiers (schema / instances / unification); hard fence (cross-instance identity = type boundary) and soft fence (not every fork is μ/ν). Renamed from ZP-O to avoid O/0 collision in a zero-themed framework. Engineer's Takes filled in Tim's voice (the choice boundary: the framework-defining theorems are choice-free, the tooling realizations carry inherited choice).
- ZP-J Wheel Illustrated Companion v1.0: new plain-language companion for the wheel of fractions (division by zero made total; ∞ = /0, ⊥ = 0·/0; wheel-vs-meadow diagram).
- ZP-J Self-Reference companion v1.24 → v1.25: APG directed-graph diagram and depth/analogy fixes (Dan feedback); §6 future-work bridge retired (the 2-adic argument is now formalized); ValBridge common-ancestor framing and a ℤ₂ model added; ScaleBridge wired into the maintained build with its Engineer's Take.
- C1 cleanup: rendered self-version references stripped across 11 documents (a document's own version now appears only on the subtitle / footer meta line); glyph and vocab fixes; the no-rendered-changelog rule codified in CLAUDE.md.
- Hotfix: a leaked private-note phrase removed from the `ZPJ_WheelFrac.lean` docstring (surfaced in Bergstra correspondence).
- `.zenodo.json`: updated to fourteen layers (ZP-P added, with the choice fence).

**Document versions at v2.5:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.14 |
| ZP-B p-Adic Topology | v1.10 |
| ZP-C Information Theory | v1.18 |
| ZP-D State Layer | v1.12 |
| ZP-E Bridge Document | v3.20 |
| ZP-F The Counterexamples | v1.4 |
| ZP-G Category Theory | v1.12 |
| ZP-H Categorical Bridge | v1.16 |
| ZP-H Native Categories Addendum | v1.0 |
| ZP-I Inside Zero | v1.11 |
| ZP-J Self-Reference | v2.2 |
| ZP-J AFA Addendum | v1.3 |
| ZP-J Wheel Addendum | v1.0 |
| ZP-J Wheel Illustrated Companion | v1.0 (new) |
| ZP-K Computational Grounding | v1.7 |
| ZP-L Incomputability Convergence | v1.1 |
| ZP-M Kleene-Ordinal Bridge | v1.1 |
| ZP-P The Fixed-Point Fork | v1.1 (new) |
| ZP Choice-Free Core Addendum | v1.0 |

**Next threshold:** v3.0 on a new foundational layer (ZP-N constructive-ordinal validation, the unit test for the Classical.choice-necessity question); a further v2.x doc release on the next substantive reviewer-feedback round or accumulated documentation work.

---

## v2.6 - 2026-06-24

**Why this release:** Consolidates the un-tagged v2.5 (ZP-P "The Fixed-Point Fork" layer) with the subsequent framework-wide prior-art / transparency pass and the keystone investigation - the Lawvere face-split and the well-foundedness boundary - into one Zenodo snapshot. v2.5 was written to this file but never tagged; v2.6 supersedes it and reflects the current state of main.

**What changed (since the last tagged release, v2.4):**
- **ZP-P "The Fixed-Point Fork"** (the 14th layer, originally staged as v2.5): the mu/nu fork schema (least vs greatest fixed point collapse to one point iff the self-map has a unique fixed point) choice-free `[propext, Quot.sound]`; the categorical-parent (W-type empty / M-type inhabited) and number-system (R vs Q_2 via Ostrowski) instances theorem-backed. Renamed from ZP-O to avoid an O/0 collision. Now at v1.3 after the Veltri correction below.
- **Prior-art pass + Claims Ledger:** a new "Convergence with established work" ledger in CLAIMS.md maps each ZP face to the established prior art that owns it - Lawvere/Yanofsky, Aczel/Forti-Honsell/Paulson, Ostrowski, Gentzen, Kleene, Lambek/Adamek-Rutten/Veltri/Ahrens, Carboni-Lack-Walters/Fritz, van der Put/Kozyrev, Carlstroem, Chaitin - each with an honest delta and credit pointing outward. Citations added across ZP-D (van der Put / Kozyrev p-adic ball-indicator ONB), ZP-G/H (strict initial objects / Markov categories), and ZP-P (Veltri FSCD 2021, which corrected the nu-side choice claim from "structural" to a Mathlib artifact).
- **Keystone arc:** the new ZP-J Keystone Addendum plus Lean (ZPJ_Lawvere, ZPJ_Boundary, ZPJ_BoundaryBridge). The Lawvere face-split is machine-checked (in Set no face is a Lawvere instance - Cantor; the computability face is a genuine recursion-theorem instance). The binary snap is framed as a crossing of the well-foundedness boundary (Taylor / Adamek-Milius-Moss) - relation level plus a QPF mu/nu bridge, best-effort, with the full Taylor coalgebraic version flagged open (Mathlib lacks the next-time operator, Pataraia's theorem, and the General Recursion Theorem). Honest fences throughout: the single-carrier picture carries no new commitment beyond the framework's existing bottom/epsilon-0 identification (MC-1 / OQ-E2), and the endpoints are proved (the floor non-well-founded via the real bottom, axiom-free).
- **FMC defined and applied:** fmc.md publishes the Forced Metatheoretic Commitment rubric (argued-not-proved, with a named falsifier - a disciplined form of intrinsic justification); the FMC uniformity sweep softened AFA-necessity language from "forced/derived" to "argued" across ZP-A, ZP-E, the Foreword, and companions.
- **Transparency + reproducibility:** CLAIMS.md is the claim-level ledger (proved / argued / committed / open tiers, verified against live `#print axioms` via AxiomProfile.lean); a README "Reproducing the verification" section (clone, toolchain pin, lake build, axiom profile).
- **C8 dual-date templating:** every document's meta line now renders "Initial / Current" dates from a single source (drift-proof); rendered self-version changelogs retired across the corpus.
- **Process controls:** a prior-art review gate (synthesis-layer detection routing to a deep literature-scout review); Lean namespace standardization (namespace = filename stem); a line-ending policy (.gitattributes, eol=lf) so build-script hash fingerprints are byte-stable across machines.

**Document versions at v2.6:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.17 |
| ZP-B p-Adic Topology | v1.11 |
| ZP-C Information Theory | v1.19 |
| ZP-D State Layer | v1.14 |
| ZP-E Bridge Document | v3.22 |
| ZP-F The Counterexamples | v1.5 |
| ZP-G Category Theory | v1.14 |
| ZP-H Categorical Bridge | v1.17 |
| ZP-H Native Categories Addendum | v1.1 |
| ZP-I Inside Zero | v1.12 |
| ZP-J Self-Reference | v2.3 |
| ZP-J AFA Addendum | v1.4 |
| ZP-J Wheel Addendum | v1.2 |
| ZP-J Keystone Addendum | v1.1 (new) |
| ZP-K Computational Grounding | v1.8 |
| ZP-L Incomputability Convergence | v1.2 |
| ZP-M Kleene-Ordinal Bridge | v1.2 |
| ZP-P The Fixed-Point Fork | v1.3 |
| Zero Paradox Foreword | v2.10 |
| ZP Philosophical Question | v1.12 |
| ZP Choice-Free Core Addendum | v1.2 |

**Next threshold:** v3.0 on a new foundational layer (ZP-N constructive-ordinal validation, the unit test for the Classical.choice-necessity question) or a theorem status change; a further v2.x on the next substantive reviewer-feedback round or accumulated documentation work.

---

## v3.0 - 2026-07-09

**Why this release:** A major structural reorganization of the Lean source into a domain-based layout, plus a framework-wide citation-integrity and legibility pass - the "make the whole thing inspectable" milestone. (This took precedence over the ZP-N layer the v2.6 threshold anticipated; a structural revision of this size is itself a major-version trigger.)

**What changed (since v2.6):**
- **Domain-based Lean source layout.** The Lean source (~140 files) was reorganized from a flat `ZeroParadox/ZPx_*.lean` layout to a domain-based directory structure - `ZeroParadox/<Domain>/<Name>.lean` (Order, Valuation, Ordinal, Settheory, Category, Computability, State, Information, Multihomed, Reals, Algebra) - and the per-layer namespaces (`ZeroParadox.ZPA`, `ZeroParadox.ZPJ`, ...) were flattened to a single `ZeroParadox`. Old `ZPx_*` paths and namespace prefixes are retired; the complete old->new file and declaration map is recorded in `ssot.json`. CI-verified: the full reorganized source builds clean. SHA-pinned permalinks and prior Zenodo snapshots remain valid.
- **Citation-integrity pass.** An SSOT-driven sweep corrected stale post-reorg Lean references (dead file paths and dead per-layer namespaces) across the ledgers and 18 rebuilt PDFs, adversary-verified with zero residual stale references across the entire PDF corpus. The epsilon-0 / Gentzen framing was corrected in README/CLAIMS (a deliberate citation of Gentzen 1936, not an open gap), and the Bottom Element map legend was clarified (check-mark = Lean-verified; a resolved open-probe value removed).
- **File-reference citation convention.** A standing rule: file references in checkable surfaces carry full repository paths (grep-verifiable, so a future move fails loud, not silent); declaration names stay bare (globally unique, checkable via `#print axioms`).
- **`historical/` folder retired.** The hand-maintained archive of 179 superseded PDFs was removed - git history and each release's Zenodo DOI snapshot are a more complete and authoritative record. Git history is left fully intact (SHA-pinned permalinks and DOIs depend on it).
- **Tooling surfaced for transparency.** The single-source-of-truth registry (`ssot.json`) and a `tools/` directory (registry + web-rendering scripts) are now in the public repo.

**Document versions at v3.0:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.19 |
| ZP-B p-Adic Topology | v1.11 |
| ZP-C Information Theory | v1.20 |
| ZP-D State Layer | v1.15 |
| ZP-E Bridge Document | v3.23 |
| ZP-F The Counterexamples | v1.5 |
| ZP-G Category Theory | v1.15 |
| ZP-H Categorical Bridge | v1.17 |
| ZP-H Native Categories Addendum | v1.2 |
| ZP-I Inside Zero | v1.13 |
| ZP-J Self-Reference | v2.5 |
| ZP-J AFA Addendum | v1.6 |
| ZP-J Wheel Addendum | v1.3 |
| ZP-J Keystone Addendum | v1.2 |
| ZP-K Computational Grounding | v1.9 |
| ZP-L Incomputability Convergence | v1.3 |
| ZP-M Kleene-Ordinal Bridge | v1.3 |
| ZP-P The Fixed-Point Fork | v1.5 |
| Zero Paradox Foreword | v2.11 |
| ZP Philosophical Question | v1.13 |
| ZP Choice-Free Core Addendum | v1.3 |

**Next threshold:** ZP-N (constructive-ordinal validation - the unit test for the Classical.choice-necessity question) as a new foundational layer, or a theorem status change (candidate -> derived); a further v3.x on the next substantive reviewer-feedback round or accumulated documentation work.

---

## v4.0 - 2026-07-13

**Why this release:** Two new synthesis layers - ZP-Q (The Frame-Change) and ZP-N (The Constructive Snap, the constructive-ordinal validation the v3.0 threshold anticipated) - together with a snap dictionary-and-map (SNAP.md) and a by-specialty restructure of the reading order.

**What changed (since v3.0):**
- **ZP-Q The Frame-Change** (new synthesis layer, ZP-P sequel): ⊥→ε₀ read as a change of point of view. The order-theoretic frame-flip universal is proved (`fork_is_frameflip`, choice-free); per-domain instances are built (valuation / p-adic Riemann sphere via `snap_is_frameflip`, category via `catseam_is_frameflip`); the categorical Lawvere universal meets a proven Cantor wall; the cross-domain identity is fenced as a type boundary. Lean: ForkFrameChange, SnapFrameChange, SeamFrameChange.
- **ZP-N The Constructive Snap** (new layer, choice-free companion to ZP-L): the ε₀ snap from below, rebuilt syntactically on ordinal notations (ONote) without touching Mathlib's choice-saturated `Ordinal`. Three snap results choice-free (`propext` only, free of `Quot.sound`): `exp_lt_term`, `omegaPow_no_fixedpoint`, `tower_strictMono`. Finding: ZP-L's `Classical.choice` at ε₀ is representational, not intrinsic. Lean: ConstructiveOrdinals.lean.
- **SNAP.md - The Binary Snap (⊥ → ε₀) Dictionary and Map**: a reference companion to The Bottom Element (BOTTOMELEMENT.md); that maps the object ⊥, this maps the transition off it, with every witness resolved against the live Lean source.
- **Reading order restructured** to a by-specialty hub-and-spoke (number theory, proof theory, computability, set theory, category theory, order and analysis), replacing the single linear path (README/GUIDE).
- **Computability frame-change** (CodeDataFrameChange.lean): the code-data (Gödel) involution, its fixed locus the self-application diagonal, the Kleene quine on it (`codedata_is_frameflip`); the involution axiom-free, the fixed-locus characterization `propext`-only.
- **p-adic dynamics probes**: the Vladimirov/Taibleson operator on ℤ_p, additive characters, the Kozyrev-wavelet eigenvalue, and the odometer-Koopman commutation - the p-adic dynamics wing dual to the F_B categorical leg.
- **Documentation hygiene**: removed the redundant Mermaid diagrams from BOTTOMELEMENT.md and SNAP.md (they broke on the GitHub Pages live site and restated the docs' own tables); register.md, README, GUIDE synced.

**Document versions at v4.0:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.19 |
| ZP-B p-Adic Topology | v1.11 |
| ZP-C Information Theory | v1.20 |
| ZP-D State Layer | v1.15 |
| ZP-E Bridge Document | v3.23 |
| ZP-F The Counterexamples | v1.5 |
| ZP-G Category Theory | v1.15 |
| ZP-H Categorical Bridge | v1.17 |
| ZP-H Native Categories Addendum | v1.2 |
| ZP-I Inside Zero | v1.13 |
| ZP-J Self-Reference | v2.5 |
| ZP-J AFA Addendum | v1.6 |
| ZP-J Wheel Addendum | v1.3 |
| ZP-J Keystone Addendum | v1.2 |
| ZP-K Computational Grounding | v1.9 |
| ZP-L Incomputability Convergence | v1.3 |
| ZP-M Kleene-Ordinal Bridge | v1.3 |
| ZP-N The Constructive Snap | v1.0 (new) |
| ZP-P The Fixed-Point Fork | v1.5 |
| ZP-Q The Frame-Change | v1.0 (new) |
| Zero Paradox Foreword | v2.11 |
| ZP Philosophical Question | v1.13 |
| ZP Choice-Free Core Addendum | v1.3 |

**Next threshold:** v4.1 on the next reviewer-feedback round or accumulated document updates; v5.0 if a further formal layer is added or a theorem status changes.

---

## v5.0 - 2026-07-22

This entry was written to this file but never tagged; no v5.0 release or Zenodo snapshot exists, and as of 2026-11-05 the latest tagged release is v4.0.

**Why this release:** A new formal layer - ZP-R (Cross-Category Fixed Point), with its Diagonal Family Addendum - locating the framework's self-application fixed point ⊥ across the diagonal-family faces; together with the machine-checked claim graph (ClaimsMirror.lean), the snap-nucleus meta-lattice, and a round of bedrock corrections that struck a false premise shared by three documents.

**What changed (since v4.0):**
- **ZP-R Cross-Category Fixed Point** (new synthesis / placement layer): locates where the self-application role is filled by a Lawvere fixed point across three faces - refuted in Set (Cantor), a fork rather than a reflexive object in the monotone / domain regime, and realized in the computability face (the crossing). Existence-as-Lawvere, uniqueness, and location are each proved but face-local and non-composable; ZP-R conjectures nothing global (CLAIMS.md, the ZP-R row). Choice-free spine, choice-carrying computability realization. Lean: RequirementsGap, MetaFork, LawvereBridge, ComputableCrossing.
- **ZP-R Diagonal Family Addendum** (new): the complete diagonal-family roster tied to ⊥ by the μ/ν fork - wall faces (Cantor, Russell, Turing, Tarski, Curry) where self-reference cannot close, and floor faces (Quine atom, Kleene quine, Löb / Gödel 2nd, Rice) where it closes, Löb / Gödel 2nd from a hypothesized Löb diagonal; the fixed point is ⊥ of the ZPSemilattice only in the fork / AFA face, and a Kleene code, up to eval, in the computability face (README.md, the Diagonal Family Addendum row). Unification credited to Lawvere (1969) / Yanofsky (2003); the contribution is the formalization and its tie to the self-application role (the footprint per face is in the Addendum's abstract), and abstract Löb and Gödel 2 are also formalized by Popescu & Traytel (Isabelle, 2019) and Saitou & Noguchi (Lean 4, arXiv:2609.13780), with the cross-face identity a type boundary. Supersedes the private ZP-W "Zero as a Wall" draft.
- **ClaimsMirror.lean - the claim graph made checkable**: a machine-checked mirror of the SSOT claim store. Each claim marked proved / corroborated / deep is restated and discharged from the existing machinery, so a claim's status is a verified link to a green declaration rather than a label; the three non-theorems are represented by their deliberate absence. Nineteen claim nodes are linked to their declarations.
- **The snap-nucleus meta-lattice**: the snap lifted to a nucleus on WithTop Ordinal (snapNucleus sends ⊥ to ε₀), the double-negation nucleus (closed points the Boolean core), and the lattice of systems (Nucleus Frame / Sublocale Coframe) unlocked by the point at infinity.
- **Bedrock corrections (premise / theorem-status)**: a false premise shared by three documents - "a well-founded ⊥ would admit an external interpreter" / "well-founded implies a finite membership tree" (ω is well-founded and infinite) - was struck, with Foundation-incompatibility rebased on the self-membership of the Quine atom ⊥ = {⊥} (no_quine_atom, choice-free). Corrected in ZP-E (v3.24), ZP-A (v1.20), and the Foreword (v2.12); CC-2 relabelled a Forced Metatheoretic Commitment. ZP-I (v1.14) purity corrected - the p-adic convergence spine carries Mathlib's Classical.choice and is not axiom-free.
- **Constructive-ordinal deepening (ZP-N v1.0 to v2.0)**: the classical dependency located and shown load-bearing (comparability of arbitrary well-orders implies excluded middle, cited to Kraus / Nordvall Forsberg / Xu), the axiom-footprint instrument shown uninformative for ε₀ results, and a carrier of notations denoting the ordinals up to ε₀ with its crossing price measured (README.md, the ZP-N row). Whether ZP-L's ε₀ results are eliminable remains unclassified.
- **The choice reference index (ChoiceCannotBe.lean) and roots enumeration**: a check-only index of the framework's relationship to Classical.choice, plus five general statements proved with choice that imply excluded middle or its weak form by a choice-free reduction (ChoiceCannotBe.lean § IV) - among them comparability of arbitrary well-orders implies excluded middle, and the general fixed-point-free endomap principle implies weak excluded middle - while the core declarations printed in AxiomProfile.lean § I are choice-free (README.md, the Choice-Free Core row).
- **Prior-art audit**: ten confirmed citation gaps closed across seven Lean files.
- **Precision fixes and infrastructure**: ZP-C (v1.21), ZP-J AFA Addendum (v1.7), ZP-L (v1.4), the ZP-B companion, and SNAP.md; review signals moved to a per-file SHA-256 scheme and a severity-tiered review cap.

**Document versions at v5.0:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.20 |
| ZP-B p-Adic Topology | v1.11 |
| ZP-C Information Theory | v1.21 |
| ZP-D State Layer | v1.15 |
| ZP-E Bridge Document | v3.24 |
| ZP-F The Counterexamples | v1.5 |
| ZP-G Category Theory | v1.15 |
| ZP-H Categorical Bridge | v1.17 |
| ZP-H Native Categories Addendum | v1.2 |
| ZP-I Inside Zero | v1.14 |
| ZP-J Self-Reference | v2.5 |
| ZP-J AFA Addendum | v1.7 |
| ZP-J Wheel Addendum | v1.3 |
| ZP-J Keystone Addendum | v1.2 |
| ZP-K Computational Grounding | v1.9 |
| ZP-L Incomputability Convergence | v1.4 |
| ZP-M Kleene-Ordinal Bridge | v1.3 |
| ZP-N The Constructive Snap | v2.0 |
| ZP-P The Fixed-Point Fork | v1.5 |
| ZP-Q The Frame-Change | v1.1 |
| ZP-R Cross-Category Fixed Point | v1.0 (new) |
| ZP-R Diagonal Family Addendum | v1.0 (new) |
| Zero Paradox Foreword | v2.12 |
| ZP Philosophical Question | v1.13 |
| ZP Choice-Free Core Addendum | v1.3 |

**Next threshold:** v5.1 on the next reviewer-feedback round or accumulated document updates; v6.0 if a further formal layer is added or a theorem status changes.

---

## v6.0 - 2026-11-24

**Why this release:** The first release since v4.x. It carries the content drafted for v5.0, which was never tagged - a new formal layer, ZP-R, with its Diagonal Family Addendum - together with four months of Lean development, a theorem status change (AX-1 retired, its content split between Theorem T-SNAP and a separately stated occurrence commitment), and a run of corrections to the shipped prose that ended in the 2026-11-21 rendered-PDF claim sweep.

**The last release with the layer documents as PDFs.** The project's results now live in the Lean formalization, and keeping the layer documents (ZP-A through ZP-R, with their companions and addenda) in step with it has stopped being workable. v6.0 is the final release to include them. From v6.1 the layer documents are no longer published as PDFs; these PDFs stay available in this release's archive.

**What changed (since v4.x):**
- **ZP-R Cross-Category Fixed Point and its Diagonal Family Addendum** (new; drafted for v5.0, first released here): the framework's self-application fixed point is a role filled per face, and ZP-R asks where that role is filled by a Lawvere fixed point across three faces - refuted in Set on every carrier except a one-element one (Cantor), free of a monotone obstruction on complete lattices (Knaster-Tarski), and realized in the computability face (Rogers / Kleene). ZP-R conjectures nothing global. The Addendum maps the faces formalized here by the μ/ν fork: wall faces (Cantor, Russell, Turing, Tarski, Curry) where self-reference cannot close, and floor faces (the Quine atom, the Kleene quine, Löb / Gödel 2nd, Rice) where it does, Löb / Gödel 2nd from a hypothesized Löb diagonal; Gödel's first incompleteness is not formalized here. The unification is credited to Lawvere (1969) and Yanofsky (2003) (README.md, the ZP-R rows).
- **AX-1 retired, and occurrence stated separately.** The shape of the Binary Snap is Theorem T-SNAP; that the snap occurs follows from the occurrence commitment (instantiation occurs) together with DA-1 (closed given DP-2), and `tsnap_holds_but_nothing_moves` shows T-SNAP does not carry it. The base theory is stated as ZFC⁻ + AFA (Choice kept), adopting AFA is CC-2's commitment, and its Lean abstraction is the `QuineAtomHost` requirements class (`ZeroParadox/Settheory/QuineHost.lean`). AX-G1's no-terminal half is recorded as ZP-G's own commitment, since ZP-A's two-state carriers have a top.
- **MC-1 as a family.** The reading that ⊥ of each layer's carrier is numerically one object is retired as ill-typed; membership in the bottom family is proved category by category (`floor_positions_full`, `mc1_correspondence`).
- **The claim graph made checkable** (`ZeroParadox/ClaimsMirror.lean`): each claim the claim store marks proved is restated and discharged from existing declarations, so its status is a link to a green declaration rather than a label.
- **The Minimal Core** (MINIMAL_CORE.md, `ZeroParadox/Miniature.lean`): a new front door - engine, wall, floor, the snap in both directions and the fan-out in one self-contained Lean file on the smallest objects that carry it, with its own CI build.
- **Choice located and measured.** `ZeroParadox/Category/ChoiceCannotBe.lean` indexes the framework's relationship to `Classical.choice`; its § IV collects cases where a general statement proved with choice implies excluded middle or its weak form by a choice-free reduction. Choice-free formalizations: Pataraia's fixed-point theorem and its induction principle with no axioms (`ZeroParadox/Order/PataraiaChoiceFree.lean`; first published in full by Escardó, ACS 11 (2003), and the file is an independent Lean rendering of the argument as formalized in Agda in TypeTopology by Escardó and Escardó–de Jong), a universal code for Mathlib's `Nat.Partrec.Code` at `[propext, Quot.sound]` (`universal_code_cf`), and APG decoration existence. An Axiom Ledger CI workflow, built on a vendored corpus auditor (`ZeroParadox/Vendored/CorpusAudit/`), checks the axiom footprints of the choice-free computability files. ZP-N (v1.0 to v2.9) locates ZP-L's classical dependency in Mathlib's order instance and adds a carrier of notations denoting the ordinals up to ε₀ (README.md, the ZP-N row).
- **The die** (`ZeroParadox/Die.lean`, indexed by `ZeroParadox/DieCannotBe.lean`): a working class outline - an order-free motion, a partial self-map whose values are its own fixed points paired with a step relation - with its switches, premises, controls and obstructions, and per-domain instances landed as die motions (T-H3's conjuncts, the orbit, collapse and limit families, orthogonal projection, the qubit).
- **Further Lean development:** p-adic analysis extending the v4.x probes (ball integrals of additive characters on ℤ_p), Kolmogorov complexity in the build through `ZeroParadox/Information/BrudnoBridge.lean`, digit-tape halting and depth readings, and decoration existence alongside uniqueness for every graph, into every `DecorationUniverse` (ZP-J and its AFA Addendum).
- **Toolchain:** the corpus was ported to Lean and Mathlib v4.35.0 (2026-11-07), with the axiom footprints checked across the port.
- **Corrections to shipped prose.** Successive claim sweeps from July to November narrowed sentences in the PDFs, companions and Lean docstrings to what the Lean states; in July a false premise shared by ZP-A, ZP-E and the Foreword ("well-founded implies a finite membership tree"; ω is well-founded and infinite) was struck. The 2026-11-21 sweep extracted every root PDF as text and tested each mathematical sentence against the Lean and CLAIMS.md, and independent verifiers re-checked every finding graded serious. The confirmed findings were corrected in the published documents' text, checked against the Lean, and re-verified on the rendered text before this release. The open minor findings, including candidates not yet verified, are tracked for the errata pass, which verifies each candidate first, then fixes it or files it as a public issue titled "[Erratum]" on the repository. Findings that sit inside the layer PDFs close with those documents at v6.1.
- **Documents withdrawn:** the ZP Philosophical Question PDF and ABOUTME.md were moved out of the public tree (2026-10-09), and the three HTML diagrams were retired.
- **Licensing:** the code is relicensed under the Apache License, Version 2.0 (2026-10-25); the documents stay under CC BY-NC-ND 4.0, and NOTICE states which paths fall under which.
- **Published process:** the deterministic prose checkers (`tools/verify/`) are tracked in the repository and run in CI, the review briefs are published under `.claude/commands/`, and a public erratum issue template was added.

**Document versions at v6.0:**
| Document | Version |
|----------|---------|
| ZP-A Lattice Algebra | v1.39 |
| ZP-B p-Adic Topology | v1.33 |
| ZP-F The Counterexamples | v1.29 |
| ZP-C Information Theory | v1.41 |
| ZP-D State Layer | v1.22 |
| ZP-E Bridge Document | v3.88 |
| ZP-G Category Theory | v1.35 |
| ZP-H Categorical Bridge | v1.50 |
| ZP-H Native Categories Addendum | v1.16 |
| ZP-I Inside Zero | v1.45 |
| ZP-J Self-Reference | v2.24 |
| ZP-J AFA Addendum | v1.25 |
| ZP-J Wheel Addendum | v1.11 |
| ZP-J Keystone Addendum | v1.31 |
| ZP-K Computational Grounding | v1.40 |
| ZP-L Incomputability Convergence | v1.38 |
| ZP-M Kleene-Ordinal Bridge | v1.21 |
| ZP-N The Constructive Snap | v2.9 |
| ZP-P The Fixed-Point Fork | v1.37 |
| ZP-R Cross-Category Fixed Point | v1.29 (new) |
| ZP-R Diagonal Family Addendum | v1.25 (new) |
| ZP-Q The Frame-Change | v1.30 |
| Zero Paradox Foreword | v2.54 |
| ZP Tools | N/A |
| ZP Choice-Free Core Addendum | v1.22 |

**Note on the version number:** A v5.0 entry was drafted on 2026-07-22 but never tagged. Our own reviews were finding errors in already-published documents, and we chose not to mint another permanent snapshot until the serious ones were cleared. No v5.0 release or Zenodo deposit exists. Since then a release blocks on any open serious content defect, and minor findings are tracked for errata.

**Note on the v4.35.0 GitHub release:** An automated workflow published a GitHub release named "v4.35.0" on 2026-11-08, when the Lean toolchain was updated, and that release created Zenodo version 10.5281/zenodo.24054445. It is a snapshot of the repository at the toolchain update, not a curated release, and it has no entry in this file. The workflow now creates a tag only.

**Next threshold:** v6.1 removes the layer PDFs; findings inside them close with them, and the errata pass covers the open minor findings in everything else. v7.0 if a further formal layer is added or a theorem status changes.

---

## v7.0 - unreleased (in preparation)

**Why this release:** The project's results live in the Lean, and v7.0 makes the repository say so: the layer documents are no longer published as PDFs, and the front door points at the Lean and at the pages beside it.

**What changed:**
- **The step the v6.0 release announced for v6.1 arrives as v7.0.**
- **The layer PDFs left the repository.** The layer documents ZP-A through ZP-R with their addenda, the illustrated companions, the Foreword, ZP Tools and Methods and the Choice-Free Core Addendum were published as PDFs through v6.0. They are archived in the [v6.0 release](https://github.com/timbrigham/ZeroParadox/releases/tag/v6.0) ([DOI 10.5281/zenodo.24521118](https://doi.org/10.5281/zenodo.24521118)), which stays citable, and in the git history. Their build scripts, shared rendering layer and fonts left with them, and so did `register.md`, the version registry of those documents.
- **Where the results live now:** the Lean under `ZeroParadox/`, indexed by `ZeroParadox/MANIFEST.md` and by the characterization indexes (`BottomCannotBe.lean`, `SnapCannotBe.lean`, `Epsilon0CannotBe.lean`, `ChoiceCannotBe.lean`, `ComputationCannotBe.lean`, `DieCannotBe.lean`); the `.md` page beside a Lean file; `CLAIMS.md` for each claim's status; and `MINIMAL_CORE.md`, `BOTTOMELEMENT.md` and `SNAP.md`. README's layer table maps each layer handle (ZP-A, ZP-B, ...) to the Lean that carries it.
- **Open minor findings inside the layer PDFs** close with those documents and are not corrected in them; the errata pass covers the open minor findings everywhere else.
- **Correction to the archived ZP-G Category Theory.** In the ZP-G PDF of every release from v1.0 through v6.0, Proposition T6-c ("Surprisal Accumulates Along Chains") argued that the surprisal of an arrow, the conditional Kolmogorov complexity K(x_B | x_A), accumulates along a chain of arrows, and its proof cited subadditivity, K(x_n | x_0) ≤ ∑ K(x_{k+1} | x_k) + O(n·c). That inequality bounds the end-to-end complexity from above, so it cannot show that anything grows. The strict clause of T6-b it relies on, surprisal at least 0 "with strict inequality when A ≠ B", does not survive the additive constant the document fixes: for an optimal machine U (`isOptimalConditional U`) and a computable f, one constant bounds K_U(f(x) | x) over all x, distinct strings included (`Kolmogorov.condK_comp`). A uniform bound alone does not rule out strict positivity; what defeats the strict clause is that complexity is fixed only up to that additive constant, and up to it a bounded conditional complexity cannot be told apart from 0. So the PDF's statement that the gap was "Lean scope, not mathematical correctness" was wrong, and the accumulation conclusions in T6 Parts I and III and T7 Part IV are withdrawn. What replaces them is what `ZeroParadox/Category/Category.lean` states: `t6b_surprisal_nonneg` and `t6c_surprisal_sum_nonneg` give only that surprisal and its sums along a chain are at least 0 (`Nat.zero_le`), and `t6_informational_singularity` and `t7_categorical_zero_paradox` pair that with the inward half, no arrow into the initial object from an object not isomorphic to it (`t3_unreachability`). `ZeroParadox/Category/Category.md` gives the Kolmogorov forms from the pinned dependency: the upper bounds `Kolmogorov.condK_triangle` and `Kolmogorov.condK_trans_nat`, and the counting form of T6-b (`Kolmogorov.card_condK_le_boundedPrograms_length`, `Kolmogorov.length_boundedPrograms_succ_eq`). No Lean declaration was wrong; the error was in the PDF's argument.
- **Still to come before the tag:** the licence switch announced in the v6.0 release text, there for v6.1 (the repository's own code and documents under the Apache License 2.0 alone; third-party material keeps its own licence).

**Next threshold:** to be set when v7.0 is cut.
