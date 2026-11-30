# README / GUIDE maintenance, the retired transparency rule, and superseding versions

**Body for `CLAUDE.md` § `R-INDEXES`.** The rule is there; the per-file checklists, the
measured retirement of the transparency-notice rule, and the supersede procedure are here.

---

## README.md and GUIDE.md Maintenance

**README.md is the formal index** (mathematicians and reviewers); **GUIDE.md is the general-reader
hub**. Both are public and each carries a cross-pointer to the other near the top. **Preserve the
section order in both** — do not add top-level sections, reorder, or drop terminal sections without
agreement.

**TRIGGER — audit BOTH files when any of these happens:** an open question is closed · a claim's
status changes · a layer's Lean home moves · a page is added or archived.

⚠ **Since v7.0 there is no version table to keep in step.** The layer PDFs, `register.md` and
`check_hashes.py` left the tree (Tim's rulings 57-62, 133-138); README's layer table points at the
Lean, and the v6.0 release is the archive of the PDFs. Check that every link *target* in both files
resolves.

⚠ **GUIDE.md carries NO version numbers, deliberately, and that is a property to preserve.**
**Never** "sync" a version into it; a version number appearing in GUIDE.md is a regression to revert.

📖 **THE CHECKLISTS AND FORMATTING RULES — `tools/process/document-workflow.md`.** The per-file
pre-commit checklist, the display-name and table conventions, the per-trigger audit lists, and the
the per-trigger audit lists. **Open it before committing a README or GUIDE edit** —
these are the conventions a reviewer will send the diff back for.

## Superseding Document Versions

The `historical/` folder was **retired in v3.0**. Superseded versions are preserved by two records more
complete and authoritative than a hand-maintained archive: **git history** (every prior PDF stays in the
commit record) and each release's **Zenodo DOI snapshot** (the full repo - including the then-current root
PDFs - captured at a permanent, browsable DOI). The archive folder had drifted a month out of date; these
do not. Do NOT recreate `historical/`, and do NOT rewrite git history to purge old binaries (SHA-pinned
permalinks and DOI-referenced commits depend on it).

Since v7.0 no layer PDF is in the tree to supersede: a page is edited in place and git plus the release snapshots are the record. A PDF from v6.0 or earlier is recoverable from git (`read(op='show', args=['<commit>:ZP-X_Title.pdf'])`) and lives permanently in the Zenodo snapshot of the release that last carried it.
