# Repository layout, guiding principles, and the private working folder

**Body for `CLAUDE.md` § `R-CONTEXT`.** The rule is there; the guiding principles, the
repository inventory, the document-versioning conventions and the transparency position
on the private working folder are here.

---

## Guiding Principles (from Project Instructions)

- **Logical Rigor First:** The primary goal is logical consistency and rigor. 
- **Prose Role:** Use prose only to restate mathematics into accessible language. 
- **Ontology Focus:** Finalized documents must be structured as an ontology. 
- **Persistence:** All completed work must be committed back to the repository immediately to prevent data loss.

## Repository Nature

This is a **mathematical publication repository** first. It is no longer true that there is "no build system, test suite, or source code" — there is a Lean 4 corpus with CI, and as of 2026-08-15 a tracked verification suite — but the Lean and the pages that explain it are the point, and the tooling exists to keep them honest. The repository contains:

- The Lean 4 corpus under `ZeroParadox/`, with `MANIFEST.md` as its by-folder index
- Markdown documentation (README.md, GUIDE.md, CLAIMS.md, the `.md` pages beside the Lean, the files under `tools/process/`)
- (superseded versions are preserved in git history and per-release Zenodo snapshots; the `historical/` folder was retired in v3.0. The layer PDFs, their companions and their build scripts left the tree at v7.0; the v6.0 release is their archive)
- `scripts/` — the CI reports and the Markdown generators
- `tools/verify/` — the checkers, pipeline and baselines that gate every commit and push
- `tools/registry/`, `tools/render/` — the declaration extractor and the diagram generators

## Private Working Folder

A `.claude-local/` folder exists locally. **It is its OWN git repository** — its own history, a `master` branch, and a private remote (`ZeroParadoxLocal`) — and the public repo additionally ignores that path, so none of it appears here. This is intentional.

⚠ **"Gitignored" is TRUE and INCOMPLETE, and the missing half is the half that matters** (Tim, 2026-08-22). The parent really does ignore the path — that is what keeps it out of the public repo. **It is ALSO its own repository with a private remote, and that remote is what provides the off-machine copy.** Reason only from the ignore entry and you conclude the sole copy is on disk and that protecting it is someone else's problem — which is exactly what happened on 2026-08-22, when three commits sat unpushed while the `PostToolUse` robocopy that used to catch them had been dead since agents lost the ability to run that command. **Commit AND push it; the handoff's PART 0b step 4 is the procedure, and the push is what makes the copy exist.** It serves as a private working space for the project's core collaborators during active development, before material is ready for public discourse. It contains:

- Reviewer feedback and correspondence (e.g. `feedback/`)
- Draft outputs and working scripts
- Session notes and development artifacts

Transparency is a core value of this project. The existence of this private folder is acknowledged here precisely for that reason: readers of the public repo can see that private collaboration is occurring, understand its purpose, and know that the mathematical content and editorial decisions will be surfaced publicly as the work matures. Nothing in `.claude-local/` affects the formal mathematics — that lives entirely in the committed Lean.

## Document Versioning Conventions

- Root files keep **flat (version-free) filenames**; there are no layer PDFs in the tree since v7.0
- Superseded versions are **not** archived to a folder (the `historical/` folder was retired in v3.0); git history + each release's Zenodo snapshot are the record
- README.md and GUIDE.md link to tracked paths (the Lean, the `.md` pages) or to the v6.0 release for the archived PDFs

---

## Routed from `CLAUDE.md`, 2026-08-23

## scripts/ holds the CI reports and the Markdown generators. There is no mirror. (2026-08-15; narrowed at v7.0.)

The scripts in `scripts/` are the working copies. **Edit the file in `scripts/` and commit it like any
other source file — there is no copy step.** If a script is new, add a row for it to `scripts/README.md`
in the same commit. Since v7.0 the folder holds the three CI reports and the four Markdown
generators; the PDF build scripts, `zp_utils.py`, `scan_pdfs.py` and the fonts left with the PDFs
(Tim's rulings 57-62, 133-138) and are in the v6.0 archive and in git history.

⚠ **Ask what a script FEEDS, not what it emits.** `build_bottom_matrix.py` emits nothing tracked
while SUPPLYING the whole data table of `BOTTOMELEMENT.md` through `build_dictionary_map.py`; it
moved here 2026-08-29 so a clone can regenerate the page.

⚠ **WHY THE MIRROR WAS RETIRED, and the failure is the general argument against mirrors.** The rule
asked a human to remember a copy step on every commit, and the integrity check fingerprinted only the
PRIVATE copy — so the PUBLISHED script sat outside it entirely, and one drifted for three months
unnoticed. A mirror plus a discipline is strictly worse than one file: it adds a way to be wrong
and removes the way to detect it.
