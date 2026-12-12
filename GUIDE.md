# The Zero Paradox: A Reader's Guide

*Plain-language introduction and reading paths for all audiences.*

[![Minimal Core](https://github.com/timbrigham/ZeroParadox/actions/workflows/minimal_core.yml/badge.svg)](https://github.com/timbrigham/ZeroParadox/actions/workflows/minimal_core.yml) [![Complete Project](https://github.com/timbrigham/ZeroParadox/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/timbrigham/ZeroParadox/actions/workflows/lean_action_ci.yml) [![Sponsor](https://img.shields.io/badge/Sponsor-%E2%9D%A4-ff69b4?logo=githubsponsors&logoColor=white)](https://github.com/sponsors/timbrigham) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20060860.svg)](https://doi.org/10.5281/zenodo.20060860)

For a dictionary and map of ⊥ - the object the whole framework is built on - see [The Bottom Element](BOTTOMELEMENT.md). For the formal framework, Lean verification, and complete question register, see the [Formal Index](README.md).

> **Start here - [The Minimal Core](MINIMAL_CORE.md).** The shape the framework is built on - the engine (Lawvere's diagonal argument), the wall (where that argument rules out a fixed point) and the floor (where it forces one), the snap in both directions, and the fan-out (a point with three successors, none contained in another) - in one self-contained Lean file, on the smallest objects that can carry it. Written to be read either way: plain-language idea first, checkable file behind it. The shortest path to what the project is about.

---

## What This Is

This project is a set of machine-checked proofs, written in the Lean 4 proof assistant on top of its mathematics library Mathlib, about one recurring structure: the starting point of an ordered system, and what it takes to leave it.

Picture a system whose states are ordered, with one state below all the others. Order theory calls that state the least element, or bottom element, and writes it ⊥ (read "bottom"). Because many systems have one, this project aims to say whose bottom it means each time. The plainest example is `MachinePhase`, a machine with two states: c₀, the machine exists and has fetched no instruction, and c₁, execution has begun. Under the order the project uses for it (`machinePhaseZPS`), its bottom, ⊥ of `MachinePhase`, is c₀; the same two states also carry an order whose bottom is c₁, so the order, not the list of states, fixes which state is the bottom.

The central result reads like a function contract: given the preconditions, the outcome follows.

- **The structure.** A join-semilattice with a least element: any two states have a least state above both of them (their join), and ⊥ sits below everything. In the Lean this is the class `ZPSemilattice`.
- **The chart.** We evaluate in the discrete chart, where a state with anything above it has a next state, with nothing strictly between. This precondition is AX-B1, and it is a choice of representation, not an axiom. The theorem uses it at one place only: ⊥ has a next state above it (in the Lean, the hypothesis `BotHasFirstStep`), which in this chart holds exactly when something lies above ⊥. The continuous chart stands beside it and is not denied: there, as in the real numbers, no state has a next one.
- **The dial.** A chance of changing state: the bias `p` of a coin flipped once per stage, set above zero.
- **The outcome.** For almost every sequence of coin flips, some forward map from the flips into the semilattice, chosen per sequence, gives a run that leaves ⊥ for a next state above it (`snap_ae_of_firstStep`, which uses `Classical.choice`). That step is a join, and no join from a state above ⊥ leads back down to it (`t_snap_given`, `t_snap_irreversible`, which depend on no axioms at all). The project calls this step the Binary Snap, and its shape is Theorem T-SNAP.

Run it backwards to see what each precondition does. What runs do in any `ZPSemilattice` at each dial setting, the dial at zero included, is stated with its conditions in `dial_jump_into_L`, where, for a map φ from `Bool` sending false to ⊥ of the `ZPSemilattice` and true to another point, the image under φ of the run of almost every tape is ⊥ of the `ZPSemilattice` at every stage at dial zero, and at a dial above zero is, at some stage, a point other than ⊥ of the `ZPSemilattice`, which need not be a cover of ⊥ of the `ZPSemilattice` (`ZeroParadox/Information/Dial.lean`; it uses declarations from modules marked experimental, listed in `ZeroParadox/Information/Dial.md`, Fences). On the non-negative reals under `max`, a densely ordered carrier with least element 0, there is no next state, so a first step from 0 to a next state above it has probability zero at every dial setting (`two_charts_snap`). On a one-point carrier nothing lies above ⊥, so there is no next state and nothing leaves ⊥ at any dial setting (`stepOff_mass`). For a general join-semilattice the next state is a hypothesis (`t_snap_given_cover`); in the two-state carrier `MachinePhase` it is checked (`t_snap_derived_cover`).

No snap-specific axioms appear anywhere in the framework. The theorem fixes the step's shape and does not say the step happens: it stays true in a model where nothing ever moves (`tsnap_holds_but_nothing_moves`). Whether the step occurs is stated once, in the [DA-1 row of the Claims Ledger](CLAIMS.md#da-1-instantiation-alignment). The full statement, with every hedge, is [The Result in Full](RESULT.md).

Each layer of the proof is internally closed before any cross-framework claim is made. The supporting structure examines one fixed-point role across several mathematical frameworks, a point the framework's step sends to itself and to nothing else, and settles field by field what fills it: in order theory, the least element of a `ZPSemilattice` under a supplied self-application map (every `ZPSemilattice` carries one, `abstractSelfApp_always_inhabited`, so it says nothing about the carrier); in 2-adic valuation, 0 of ℤ_[2] under doubling, least under the 2-adic norm and greatest under the valuation (`z2_two_views`); in set theory with AFA's pattern, the host's Quine atom under membership; in computability, a class of Kleene codes up to equal output rather than a single code (`codes_vs_classes`, which states the step and its conditions); under well-founded membership, nothing; and in category theory the corresponding face is a different property, an initial object, proved in `ModuleCat ℂ` and `KleisliCat PMF` (in `TopCat` the floor is terminal, not initial). The reading that these are numerically one object is retired as ill-typed. The framework's commitments are catalogued in [Axiomatic Commitments](README.md#axiomatic-commitments) in the formal index.

---

## What This Is Not

- **Not a physical theory** - the framework is silent on which specific state emerges first; physical theories would arise by specifying that. Its linear algebra shared with quantum information (the CHSH bound, the Peres-Mermin square) is shared mathematics, stated about real matrices and functions, and makes no claim about physical systems
- **Not a claim about consciousness or the hard problem** - the framework is silent on these questions
- **Not a claim that zero is paradoxical in all of mathematics** - the paradox is local to this framework's structure
- **Not a logical contradiction** - what is established is internal coherence: the central theorem and the supporting layer theorems are verified in Lean 4 given the explicitly stated commitments and preconditions (see "Scope of the claim" in [The Result in Full](RESULT.md))

**On vocabulary.** The framework aims for precision by using the *established* term for each structure it describes - the recognized name from the relevant field, not a coinage of its own. (Its own results carry reference labels - T-SNAP, MC-1, and the like - as any formal development assigns; those are identifiers for specific results, not invented vocabulary for existing structures.) A few working names are the project's own: the Binary Snap, the discrete chart, the dial and the die. Each is glossed where it appears, with the standard term first where one exists (the snap is a step from a least element to a cover of it; the dial is the bias of a coin; the die is an idempotent partial map beside a step relation). A deliberate consequence is that its language draws on concepts from many backgrounds: set theory, category theory, proof theory, computability, valuation theory, and others. Borrowing a field's precise vocabulary is not a claim to results in that field; the framework's assertions are confined to the mathematics it formally establishes, and where its structures resemble ideas in other domains, those resemblances are named as such, never asserted as results there.

---

## Entry Point

Three ways in, the same three the formal index opens with:

- **See it run.** [The Minimal Core](MINIMAL_CORE.md) puts the shape in one Lean file you can check with one command. Lean checks every step, and accepts a step left unproved (`sorry`, a placeholder) only with a warning; the Minimal Core check fails on that warning too, so a green check means every step was proved and accepted by Lean's kernel. The axioms each result rests on are listed, not hidden.
- **See what is proved.** The [Claims Ledger](CLAIMS.md) gives every claim its status, with the Lean behind it and the axioms it uses. The short version is the status table in the [formal index](README.md#whats-proved), which groups the claims as proved, proved under a stated condition, argued, chosen, or open.
- **See how it is kept honest.** Lean checks the proofs; `#print axioms` reports what each one depends on; deterministic checkers gate commits and pushes once their git hooks are installed; and AI-agent review steps, each run in a separate context from the one that wrote the text, record their verdicts in a ledger kept outside this repository, so a clone does not contain those verdicts. Those reviews are not human refereeing. The formal index has the [details](README.md#how-its-kept-honest).

**Ask questions about the framework.** This repository is connected to a Copilot Space - a GitHub AI chat with the repository's pages and Lean source indexed. It has been given project-specific context, so it can help orient you to the layer structure and terminology. [Open Copilot Space](https://github.com/copilot/spaces/timbrigham/1) - GitHub account required.

---

| File | Description |
|------|-------------|
| [The Minimal Core](MINIMAL_CORE.md) | The shape in one self-contained Lean file, plain-language idea first. Start here. |
| [The Bottom Element (⊥)](BOTTOMELEMENT.md) and [The Binary Snap (⊥ → ε₀)](SNAP.md) | Dictionaries and maps of ⊥ and of the transition off it, with what is proved versus open. |
| [The Result in Full](RESULT.md) | The central result with every hedge, the derivation chain, and the scope of the claim. |
| [Claims Ledger](CLAIMS.md) | Every claim's status, with its Lean witness. |

The layer documents (ZP-A through ZP-R), the Foreword and the illustrated companions were published as PDFs through v6.0. They are archived in the [v6.0 release](https://github.com/timbrigham/ZeroParadox/releases/tag/v6.0) ([DOI 10.5281/zenodo.24521118](https://doi.org/10.5281/zenodo.24521118)) and are no longer in this repository; those of their results that are Lean-verified live in the Lean, indexed by [`ZeroParadox/MANIFEST.md`](ZeroParadox/MANIFEST.md).

---

## Reading Paths

**Before any path:** [The Bottom Element (⊥)](BOTTOMELEMENT.md) - a dictionary and map of the object the whole framework is built on - and its companion [The Binary Snap (⊥ → ε₀)](SNAP.md) - the same for the snap, the transition off ⊥. Together they orient you to ⊥ and the snap, and to what is proved versus still open about each, before you follow any route below.

**General reader:** [The Minimal Core](MINIMAL_CORE.md) → [The Bottom Element (⊥)](BOTTOMELEMENT.md) → [The Binary Snap (⊥ → ε₀)](SNAP.md) → [The Result in Full](RESULT.md) → [Forced but Not Proved](fmc_guide.md) (what the confidence labels mean)

**Mathematician:** the formal layers are best read by field, not in one linear sequence. See the [Reading Order (by Specialty)](README.md#reading-order-by-specialty) in the formal index, which routes each specialty (number theory, proof theory, computability, set theory, category theory, and order, lattice and state) through its own layers, the bridge that connects it, and the shared role, settled field by field: filled in order theory by the least element of a `ZPSemilattice` under a supplied self-application map (every `ZPSemilattice` carries one, `abstractSelfApp_always_inhabited`, so it says nothing about the carrier), by 0 of ℤ_[2] under doubling in 2-adic valuation (least under the 2-adic norm and greatest under the valuation, `z2_two_views`), by the host's Quine atom in set theory with AFA's pattern, and in computability by a class of Kleene codes up to equal output rather than a single code (`codes_vs_classes`, which states the step and its conditions); filled by nothing under well-founded membership; and in category theory replaced by a different property, an initial object.

**Category theory extension:** ZP-G ([Category.lean](ZeroParadox/Category/Category.lean)) → ZP-H ([CategoricalBridge.lean](ZeroParadox/Multihomed/CategoricalBridge.lean)) → the native categories ([MC1Bridge.lean](ZeroParadox/Multihomed/MC1Bridge.lean)) (self-contained after ZP-E)

**Current research:** the [Where It's Going](README.md#where-its-going) list in the formal index - the die, the two charts and the dial, and the linear algebra shared with quantum information - each with a pointer to its Lean.

**For process and methods:** [`tools/process/`](tools/process/) and the account of the published checks in the [Formal Index](README.md#formal-verification-lean-4)

---

## Illustrated Companion Documents

The illustrated companions were plain-language PDFs with diagrams, one for each of the layer documents ZP-A through ZP-M and one for the Wheel addendum. They are archived with the layer documents in the [v6.0 release](https://github.com/timbrigham/ZeroParadox/releases/tag/v6.0) ([DOI 10.5281/zenodo.24521118](https://doi.org/10.5281/zenodo.24521118)). They may lag the Lean; for current theorem names and statuses, the Lean and the [Claims Ledger](CLAIMS.md) are authoritative.

The plain-language pages in this repository are [The Minimal Core](MINIMAL_CORE.md), [The Bottom Element (⊥)](BOTTOMELEMENT.md), [The Binary Snap (⊥ → ε₀)](SNAP.md), [The Result in Full](RESULT.md), and the `.md` page beside many Lean files (listed in [`ZeroParadox/MANIFEST.md`](ZeroParadox/MANIFEST.md) as ride-along docs), which gives that file's idea, prior art and limits.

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
