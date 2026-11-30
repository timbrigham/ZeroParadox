# The Zero Paradox: A Reader's Guide

*Plain-language introduction and reading paths for all audiences.*

[![Minimal Core](https://github.com/timbrigham/ZeroParadox/actions/workflows/minimal_core.yml/badge.svg)](https://github.com/timbrigham/ZeroParadox/actions/workflows/minimal_core.yml) [![Complete Project](https://github.com/timbrigham/ZeroParadox/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/timbrigham/ZeroParadox/actions/workflows/lean_action_ci.yml) [![Sponsor](https://img.shields.io/badge/Sponsor-%E2%9D%A4-ff69b4?logo=githubsponsors&logoColor=white)](https://github.com/sponsors/timbrigham) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20060860.svg)](https://doi.org/10.5281/zenodo.20060860)

For a dictionary and map of ⊥ - the object the whole framework is built on - see [The Bottom Element](BOTTOMELEMENT.md). For the formal framework, Lean verification, and complete question register, see the [Formal Index](README.md).

> **Start here - [The Minimal Core](MINIMAL_CORE.md).** The whole shape the framework is built on - engine, wall, floor, the snap in both directions, and the fan-out - in one self-contained Lean file, on the smallest objects that can carry it. Written to be read either way: plain-language idea first, checkable file behind it. The shortest path to what the project is about.

---

## What This Is

In the Zero Paradox, what supplies an atom above ⊥ of the discrete state chart (a state with nothing between it and ⊥; c₁ in `MachinePhase`) is the framework's discrete state model (a bare join-semilattice alone can be densely ordered, and in a dense order no element has a first step, so there is no such atom; the real numbers are the familiar dense case, and since they have no least element, a dense case with one is the non-negative reals under max, where 0 is least and has no atom above it). The discrete state model is itself the assumption: it is AX-B1, a precondition, the choice of the discrete chart (which chart steps off its least element at a nonzero dial is a theorem, `stepOff_mass`; both charts, `two_charts_snap`), and for a general join-semilattice the cover is a hypothesis (`t_snap_given_cover`); in the two-state carrier `MachinePhase` the atom is checked (`t_snap_derived_cover`). The result is machine-verified in Lean 4. The supporting structure examines the bottom role across several mathematical frameworks: each field fills the same structural role with its own bottom, named as ⊥ of its own carrier and order (in computability by Kleene codes up to equal output, not by a least element), and the reading that these are numerically one object is retired as ill-typed. The framework's commitments are catalogued in [Axiomatic Commitments](README.md#axiomatic-commitments) in README.md.

Each layer of the proof is internally closed before any cross-framework claim is made.

No snap-specific axioms appear anywhere in the framework. The Binary Snap - the transition from ⊥ of the discrete state chart (c₀ in `MachinePhase`) to an atom above it (c₁), whose shape is derived rather than assumed - is a theorem proved in ZP-E: it takes its join from A4, the standard bottom-element axiom of join-semilattice theory (∀ x, ⊥ ∨ x = x), and its atom from AX-B1.

---

## What This Is Not

- **Not a physical theory** - the framework is silent on which specific state emerges first; physical theories would arise by specifying that
- **Not a claim about consciousness or the hard problem** - the framework is silent on these questions
- **Not a claim that zero is paradoxical in all of mathematics** - the paradox is local to this framework's structure
- **Not a logical contradiction** - what is established is internal coherence: the central theorem and the supporting layer theorems are verified in Lean 4 given the explicitly stated commitments and preconditions (see "Scope of the claim" under [The Result](README.md#the-result))

**On vocabulary.** The framework aims for precision by using the *established* term for each structure it describes - the recognized name from the relevant field, not a coinage of its own. (Its own results carry reference labels - T-SNAP, MC-1, and the like - as any formal development assigns; those are identifiers for specific results, not invented vocabulary for existing structures.) A deliberate consequence is that its language draws on concepts from many backgrounds: set theory, category theory, proof theory, computability, valuation theory, and others. Borrowing a field's precise vocabulary is not a claim to results in that field; the framework's assertions are confined to the mathematics it formally establishes, and where its structures resemble ideas in other domains, those resemblances are named as such, never asserted as results there.

---

## Entry Point

**Ask questions about the framework**

This repository is connected to a Copilot Space - a GitHub AI chat with the repository's pages and Lean source indexed. It has been given project-specific context, so it can help orient you to the layer structure and terminology.

[Open Copilot Space](https://github.com/copilot/spaces/timbrigham/1) - GitHub account required.

---

| File | Description |
|------|-------------|
| [The Minimal Core](MINIMAL_CORE.md) | The whole shape in one self-contained Lean file, plain-language idea first. Start here. |
| [The Bottom Element (⊥)](BOTTOMELEMENT.md) and [The Binary Snap (⊥ → ε₀)](SNAP.md) | Dictionaries and maps of ⊥ and of the transition off it, with what is proved versus open. |
| [Claims Ledger](CLAIMS.md) | Every claim's status, with its Lean witness. |

The layer documents (ZP-A through ZP-R), the Foreword and the illustrated companions were published as PDFs through v6.0. They are archived in the [v6.0 release](https://github.com/timbrigham/ZeroParadox/releases/tag/v6.0) ([DOI 10.5281/zenodo.24521118](https://doi.org/10.5281/zenodo.24521118)) and are no longer in this repository; those of their results that are Lean-verified live in the Lean, indexed by [`ZeroParadox/MANIFEST.md`](ZeroParadox/MANIFEST.md).

---

## Reading Paths

**Before any path:** [The Bottom Element (⊥)](BOTTOMELEMENT.md) - a dictionary and map of the object the whole framework is built on - and its companion [The Binary Snap (⊥ → ε₀)](SNAP.md) - the same for the snap, the transition off ⊥. Together they orient you to ⊥ and the snap, and to what is proved versus still open about each, before you follow any route below.

**General reader:** [The Minimal Core](MINIMAL_CORE.md) → [The Bottom Element (⊥)](BOTTOMELEMENT.md) → [The Binary Snap (⊥ → ε₀)](SNAP.md) → [Forced but Not Proved](fmc_guide.md) (what the confidence labels mean)

**Mathematician:** the formal layers are best read by field, not in one linear sequence. See the [Reading Order (by Specialty)](README.md#reading-order-by-specialty) in the formal index, which routes each specialty (number theory, proof theory, computability, set theory, category theory, order and analysis) through its own layers, the bridge that connects it, and the shared role, filled in each field by ⊥ of that field's own carrier (in computability by Kleene codes up to equal output, not by a least element).

**Category theory extension:** ZP-G ([Category.lean](ZeroParadox/Category/Category.lean)) → ZP-H ([CategoricalBridge.lean](ZeroParadox/Multihomed/CategoricalBridge.lean)) → the native categories ([MC1Bridge.lean](ZeroParadox/Multihomed/MC1Bridge.lean)) (self-contained after ZP-E)

**For process and methods:** [`tools/process/`](tools/process/) and the account of the published checks in the [Formal Index](README.md#formal-verification-lean-4)

---

## Illustrated Companion Documents

The illustrated companions were plain-language PDFs with diagrams, one for each of the layer documents ZP-A through ZP-M and one for the Wheel addendum. They are archived with the layer documents in the [v6.0 release](https://github.com/timbrigham/ZeroParadox/releases/tag/v6.0) ([DOI 10.5281/zenodo.24521118](https://doi.org/10.5281/zenodo.24521118)). They may lag the Lean; for current theorem names and statuses, the Lean and the [Claims Ledger](CLAIMS.md) are authoritative.

The plain-language pages in this repository are [The Minimal Core](MINIMAL_CORE.md), [The Bottom Element (⊥)](BOTTOMELEMENT.md), [The Binary Snap (⊥ → ε₀)](SNAP.md), and the `.md` page beside many Lean files (listed in [`ZeroParadox/MANIFEST.md`](ZeroParadox/MANIFEST.md) as ride-along docs), which gives that file's idea, prior art and limits.

---

## Supporting Documents

| File | Description |
|------|-------------|
| [`tools/process/`](tools/process/) | How the framework is developed and checked: the gates, the verdict ledger, and the AI-assisted workflow. |
| [Forced but Not Proved: A Reader's Guide](fmc_guide.md) | Plain-language guide to the framework's confidence labels. What "proved," "forced," "chosen," and "open" mean, and why some results are chosen rather than proved. The accessible companion to [Forced Metatheoretic Commitment](fmc.md). |

---

## Notes on Development

This framework was developed by a human researcher in collaboration with Claude (Anthropic, April 2026). Claude served as research assistant, formal scribe, and gap identifier. All mathematical content and theoretical direction originated with the researcher. See [`tools/process/`](tools/process/) for how the work is done and checked.

The scripts in the [`scripts/`](scripts/) folder generate the Markdown maps and the CI reports; [the scripts index](scripts/README.md) lists them. The build scripts for the PDFs are in the archive of the [v6.0 release](https://github.com/timbrigham/ZeroParadox/releases/tag/v6.0), the last release to carry the PDFs.

If you find this work valuable and would like to support its continued development, you can do so via [GitHub Sponsors](https://github.com/sponsors/timbrigham).

---

## Repository and Version History

This project is hosted on GitHub at [timbrigham/ZeroParadox](https://github.com/timbrigham/ZeroParadox). The repository uses Git for version control, allowing you to explore the evolution of the theorems and documents over time.

To view older versions of documents as the framework progressed:
- **Via GitHub web interface**: Navigate to the repository, click on a file, then "History" to browse commits.
- **Locally**: Use `git log` to see commit history and `git checkout <commit-hash>` to view specific versions.

Previous document versions are preserved in the git history and browsable at each release's Zenodo snapshot, keeping the full development history recoverable. The layer PDFs, the Foreword and the companions are in the [v6.0 release](https://github.com/timbrigham/ZeroParadox/releases/tag/v6.0), the last to carry them.

---

*For the formal framework, axiomatic commitments, question register, and Lean verification, see the [Formal Index](README.md).*
