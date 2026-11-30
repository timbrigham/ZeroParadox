# Document workflow — README/GUIDE, releases, and keeping prose in step with the Lean

**Opens when:** you are editing README.md or GUIDE.md, preparing a release, or stating a Lean
encoding or status in prose.

`CLAUDE.md` carries the triggers and the one-line rules. This is the checklist material — the part
you consult while doing the work rather than the part that has to fire in the moment.

## 1. Where the documents went (v7.0)

**The layer documents (ZP-A through ZP-R), their addenda, the illustrated companions, the Foreword,
Tools and Methods and the Choice-Free Core Addendum were PDFs through v6.0. They left the tree at
v7.0** (Tim's rulings 57-62, 133-138), together with their build scripts, `zp_utils.py`, the fonts,
the PDF rendering standards, `register.md`, `check_hashes.py` and `pdf_same.py`. The v6.0
release and its Zenodo deposit (DOI 10.5281/zenodo.24521118) are the archive of record; git history
keeps every byte. The rules that governed them — `R-REGISTER`, `R-DIAGRAM`, `R-COMPANION` — were
deleted with them (ruling 138); `tools/process/MOVED.md` maps their headings.

What replaces them as the reader's surface: the Lean under `ZeroParadox/` (indexed by
`ZeroParadox/MANIFEST.md` and the `*CannotBe.lean` indexes), the `.md` page beside a Lean file,
`CLAIMS.md`, `BOTTOMELEMENT.md`, `SNAP.md` and `MINIMAL_CORE.md`.

**A PDF does not re-enter the tree.** The `no_pdf` push leg blocks an added or modified `*.pdf`, and
`check_release_ready.py` fails a tracked PDF or a relative PDF link in README or GUIDE. A future
paper published as a PDF is not banned (ruling 59); it lives outside this tree.

⚠ **GUIDE.md carries no version numbers except one: the fixed archive reference "v6.0", the release
that archives the PDFs** (orchestrator's expression call recorded with ruling 139). It cannot drift: the
v6.0 release is permanent and nothing syncs it. Any other version number appearing in GUIDE.md is a
regression to revert, not drift to sync.

## 2. No changelogs in published prose

Git history and `RELEASES.md` are the changelog of record. A published page or docstring describes
what it **is**, not its history: no `"New in v1.6"`, `[new in v1.7]`, `"Supersedes v1.4"`, no
"this line used to say". ⚠ **Cross-document citations are allowed** (*"T-SNAP derived in ZP-E
v2.0"*) — a citation is not a self-changelog. **Editorial review enforces this as a kill.**

## 3. Prose precision — the five categories

Apply when drafting or reviewing any general-reader prose making claims about mathematical
structures, properties or comparisons: README, GUIDE, the root `.md` pages and the `.md` beside the
Lean. It does **not** apply to formal theorem statements, which are held to a separate standard via
Lean.

1. **Precision errors** — the wrong technical term for the property actually being claimed. Common
   risk: describing a **valuative** property (`v₂(0) = +∞`) in **topological** vocabulary
   ("topologically isolated"), or metric language for an algebraic property. Verify the term names
   the correct property in the correct sub-field.
2. **Invented terminology** — informal or coined phrases used as if recognized. Anything
   non-standard that *sounds* technical confuses readers who know the real vocabulary. Use the
   standard term, or flag the usage as informal/metaphorical.
3. **Directional ambiguity** — is the sentence *describing* a property a structure has (and calling
   that bad), or *prescribing* what it should have (and saying it falls short)? Any "X is Y" near a
   comparison between two structures must make the normative/descriptive split explicit.
4. **Context-free structural claims** — asserting as universally true something true only inside the
   ZP framework. Claims about zero or ⊥ that hold here may be false in most frameworks. Scope them.
5. **Scope overclaiming** — universal quantifiers ("any domain", "every structure") applied to a
   ZP-specific limitation. Narrow to what is actually proved.

## 4. README.md and GUIDE.md

**README.md is the formal index** (mathematicians and reviewers). **GUIDE.md is the general-reader
hub** (plain language and reading paths). Both are public, and each must carry a cross-pointer to the
other near the top.

**Preserve the existing section order in both.** Do not add top-level sections, reorder, or remove
terminal sections — License, Citation, Contact in README; the footer pointer in GUIDE — without
agreement.

### Formatting

- **Display text uses clean names** — no file extensions, no version numbers. Two exceptions
  (expression calls recorded with ruling 139): a link to a Lean file may show the `.lean` extension
  (`[Lattice.lean](ZeroParadox/Order/Lattice.lean)`), and the fixed archive reference `v6.0` may
  appear (`[v6.0 release](...)`). A full repository path in code form is a file reference, not a
  display name, and keeps its extension.
- **Link targets resolve to a tracked path** — a Lean file, a `.md` page, or an external URL (the
  v6.0 release or its DOI for the archived PDFs). Never a relative `*.pdf`.
- **Regular hyphens (`-`), not em dashes.** Mathematical arrows (`→`) are fine.

### Pre-commit checklist

- [ ] Every relative link target resolves (read each `](...)` target against the tree)
- [ ] No relative PDF link (`check_release_ready.py` fails one)
- [ ] No file extensions and no version numbers in display text (except `.lean` on a link to a Lean
      file, a code-form full path, and the archive reference `v6.0`)
- [ ] No em dashes
- [ ] README: Axiomatic Commitments current (AX-1 is retired: its shape is T-SNAP, **not** an axiom); Question Register
      reflects actual status
- [ ] GUIDE: "What This Is Not" section present; Reading Path **targets resolve**
- [ ] Cross-pointer to the other file present near the top of each

### Sync triggers — audit both files when any of these occur

An open question is closed · a claim's status changes · a layer's Lean home moves · a page is added
or archived.

**In README.md:**
1. **Layer table** — each row's Lean links resolve and name the file that carries the layer
2. **Question Register** — every item that changed status is updated; newly closed items added
3. **Layer descriptions** — "Open" / status language still accurate against `CLAIMS.md`

**In GUIDE.md:**
1. **Reading Paths** — the link *targets* resolve

---

## Routed from `CLAUDE.md`, 2026-08-23

## GitHub Releases and Zenodo Snapshots

GitHub Releases trigger automatic Zenodo snapshots with permanent DOIs. `RELEASES.md` is the human-readable record of each release.

### Release naming

`v<major>.<minor>` - e.g. `v1.0`, `v1.1`, `v2.0`

### What triggers a release

- **Major version** (`v1.0 → v2.0`): a new formal layer added, or a theorem status changes (candidate → derived), or a significant structural revision to the framework
- **Minor version** (`v1.0 → v1.1`): a substantive reviewer feedback round addressed, or accumulated updates that represent a meaningful state of the framework

**Do not release on:** every individual PR. Releases should feel like milestones worth timestamping.

**Lean-only changes are an open question, not an automatic trigger (either way).** When a Lean milestone lands without a status change recorded in `CLAIMS.md`, do not assume it warrants a release, and do not assume it doesn't - raise it as an explicit question for Tim. Example: the wheel of fractions (§VIII conjecture → theorem, ZPJ_Wheel/ZPJ_WheelFrac) landed 2026-06-06 as a Lean-only change and was flagged, not auto-released.

### Release workflow

When Tim initiates a release: draft the `RELEASES.md` entry + `.zenodo.json` → PR → after merge, **run the Release-Readiness Gate (`check_release_ready.py <tag>` must exit 0) and confirm its judgment checklist** → draft the GitHub Release body → **wait for explicit approval** → execute:
```
gh release create <tag> --target main --title "<tag> - <title>" --notes-file ".claude-local\release_<tag>_body.md"
```
⚠ **THIS IS TIM'S COMMAND TO RUN, NOT AN AGENT'S — `gh` is denied for agents (2026-08-22).** That is
deliberate rather than incidental: `gh release create` mints a **permanent Zenodo DOI**, and a
permanent public act is not an agent decision. An agent's role ends at drafting the body and getting
the Release-Readiness Gate to exit 0. `gitRobot` can create the annotated tag (`tag_create`) but has
no way to push one and no release verb at all.
After release, confirm the Zenodo snapshot minted (query `https://zenodo.org/api/records/<conceptID>`). The README DOI badge is the **concept DOI** (`10.5281/zenodo.20060860`), which auto-resolves to the latest version — so **no per-release badge edit is needed** (confirmed v2.6, 2026-06-24). Only verify the snapshot exists; do not chase a badge update.

**Release-Readiness Gate — mandatory hard gate before drafting the release body / cutting any tag.** Run from the repo root:
```
python tools/verify/check_release_ready.py <tag>
```
It must **exit 0** before the release body is drafted. **Do not look up what it checks here — run it**: it prints every mechanical line with its verdict, its warnings, an INFO block of review coverage read from the verdictLedger, and a **judgment checklist** of the non-mechanizable items. The gate cannot hook `gh release create` (no git event for tag creation), so enforcement is procedural: **the gate must exit 0 AND its judgment checklist must be confirmed before the release body is drafted.** Lives in `tools/verify/`, tracked in place like every other checker. Spec: `.claude-local/notes/release_readiness_gate_2026-06-24.md`.

**`.zenodo.json` check — mandatory before every release:** Read `.zenodo.json` and verify the `description` field accurately reflects the current state of the framework. Update it in the same PR as `RELEASES.md` if anything is stale. Zenodo reads this file at release creation time; it cannot be updated retroactively via the repo (only via the Zenodo web UI).

**Engineer's Take check — mandatory before every release (hard gate):** Before cutting any release, grep the Lean sources for outstanding Engineer's Take placeholders — at minimum `TODO (Tim)` and `TODO: Engineer's Take` across **`ZeroParadox/**/*.lean`** (also scan for any `## Engineer's Take` heading followed immediately by an empty section). **The glob MUST be recursive.** `check_release_ready.py` uses the recursive form. Every ZP-X Lean file included in the release must have its Engineer's Take filled in Tim's own voice. **A release is BLOCKED until all are filled.** Claude never writes these — they must be Tim's own language (see the Engineer's Take convention) — so this gate catches the omission, it does not fill it. Surface the list of unfilled takes to Tim and wait for his prose.

**RELEASES.md format:** `## vX.Y - YYYY-MM-DD` header, then **Why this release** (one sentence), **What changed** (bullets), **Next threshold**. Entries through v6.0 also carry a **Document versions** table; from v7.0 there are no layer documents to version. Match existing entries in RELEASES.md for exact formatting.

## Vocabulary Reference Guide — Standing Update Rule

A vocabulary reference guide lives at `.claude-local/vocabulary_reference.md` (the trigger is in `R-CAPTURE`). It is the authoritative list of:
- Terms to avoid or replace (technically loaded words used incorrectly, or invented ZP jargon)
- Terms requiring a plain-language gloss for non-specialist audiences
- ZP-internal vocabulary and how to describe it externally

**Standing rule:** Whenever a vocabulary problem is surfaced — by Dan, by an adversary review kill-list, or by any external reviewer — update `.claude-local/vocabulary_reference.md` in the same session before the session ends. Add a row to the Update Log with the date, source, and term. Do not leave vocabulary fixes as one-off edits without capturing the general rule.

This rule applies to both directions:
- A term flagged as wrong (e.g., "isolated," "membership status") → add to Section 1
- A term flagged as needing a gloss (e.g., "valuation," "clopen") → add or verify in Section 2

## Line endings

**Line endings are LF, enforced by `.gitattributes`** (`* text=auto eol=lf`; binaries marked
`binary`). Do not commit CRLF in tracked text files, and do not rely on `core.autocrlf` — the
attributes override it. `check_invariants` blocks a push carrying CRLF in a tracked text file.

---

## Routed from `CLAUDE.md`, 2026-08-23

## Lean↔prose consistency — AI-Assisted Workflow

There is no automated tooling that verifies theorem status labels in prose ("Status: DERIVED", "Open") match the actual Lean proof state. This is a known gap. `ZeroParadox/ClaimsMirror.lean` closes it for the claims `CLAIMS.md` marks proved; everywhere else it is closed by the session workflow: at every session where a Lean proof changes status or a new result is added, cross-check README, `CLAIMS.md` and the `.md` beside the Lean as part of the same work.

**Lean encoding descriptions can also go stale.** Prose descriptions of Lean *encodings* (type names, constructor names, how a concept is represented in code) can drift when the Lean source is refactored. Before stating any Lean encoding in README, a `.md` page or correspondence — verify it against the actual source file. Do not rely on memory or prior documentation. Example: `Fin 2` was replaced by `OntologicalStates` in ZPB.lean; stale references persisted in README.md, CLAUDE.md, and build scripts until caught by a reviewer question in May 2026.

### File-Reference Citation Convention (standing rule — Tim 2026-07-08, post-reorg)

References to Lean **files** in reviewer-facing / checkable surfaces must carry the **full repository path** (`ZeroParadox/<Domain>/<Name>.lean`), never a bare basename. A full path is grep-verifiable against the filesystem — it resolves or it does not — so a move/rename fails **loud**; a bare basename fails **silent** (plausible but pointing nowhere). For a "check it yourself" repo, loud is the point.

By reference kind and surface:
- **Declaration names** (`t_snap_derived`, `mc1_correspondence`): keep **bare** — a decl name is globally unique in the codebase and self-locating via `#print axioms ZeroParadox.<name>`. Never prefix a decl with a path or a (dead) per-layer namespace.
- **File references in checkable surfaces** — CLAIMS.md, BOTTOMELEMENT.md, README/GUIDE: **full path**, as a markdown link href where the medium supports it.
- **File references in flowing general-reader prose**: a bare basename is acceptable where a full path would clutter the sentence for a non-programmer — the checkable surfaces carry the path and the file is one grep away.

**Rollout is additive, not a big-bang rewrite.** Every new or edited reference uses a full path immediately. The authoritative old→new file map is `ssot.json` (`new.file`).

**Enforcement:** `tools/verify/check_paths.py` verifies repo-relative file references in tracked files resolve against the filesystem.

## Transparency notices on unlinked files — RETIRED 2026-08-15 (Tim).

**The rule was: any tracked file unlinked from both README.md and GUIDE.md must carry a
transparency blockquote. It is gone.** It bound seven files and exactly one honoured it, for months,
with nothing noticing — which is past this file's own *fix the trigger* rung and into *discipline
will not work here*.

⚠ **THE TRIGGER WAS MEASURING THE WRONG THING, and that is the transferable part.** It asked
*is this linked?* when what anyone actually cared about is *would a reader be misled about why
this exists?* An instruction file cannot carry a header at all, because a notice prepended to a
prompt **becomes part of the prompt**.

**What replaces it: nothing mechanical, and that is deliberate.** Where a document's STATUS could
mislead (speculative, superseded, a development artifact), say so in its own opening because it is
true, not because a linkage rule fired.
