**ISOLATION REQUIRED: Do not run this review inline. Use the Agent tool to spawn a fresh instance with no conversation context.**

Read `$ARGUMENTS` to determine what to review, then spawn an Agent using the Agent tool with `subagent_type` omitted (general-purpose). Pass the prompt below verbatim, substituting `ARGUMENTS_VALUE` for the actual value of `$ARGUMENTS`. The agent must have no knowledge of the current session.


## CALLER PRE-FLIGHT — round number and the cap (do this BEFORE spawning)

**CALLER ONLY: run `python tools/verify/gate_round.py bump` ONCE per round. The reviewer reads the number itself via `show`. The reviewer must NEVER bump — a spawned agent that bumps double-counts the round and burns the cap early (measured 2026-07-19). Reviewers may only `show`.**
A rule about a loop does not fire from inside the loop — on 2026-07-19 three rounds ran against a
2-round cap because the caller was fixing kills, not counting rounds. The reviewer stands outside the
loop, so it enforces the cap. Paste this into the brief verbatim:

> **FIRST, run `python tools/verify/gate_round.py show` and obey what it prints.** It reports the
> current round and both caps. Do NOT run `bump` — that is the caller's job, once per round; a
> reviewer that bumps double-counts and burns the cap early. **The round and the cap figures are
> deliberately not repeated in this brief:** a number written into four briefs goes stale in four
> places at once, and the tool computes it. Your verdict must be one of
> **PASS**, **FAIL-BEDROCK** (a violated core invariant, a FABRICATED external-source claim, or a false
> premise carrying a conclusion — the loop continues), or **STOP-ORDINARY** (past the ordinary cap with
> nothing bedrock-tier — report findings, then state explicitly that the correct action is to PUSH, not
> iterate). Past the ordinary cap a bare "FAIL" is not a valid verdict: it hands the stopping decision
> back to the party inside the loop.



---

## CALLER PRE-FLIGHT — attach the sources; this is your job, not the scout's

**Where the content under review already CITES a source, attach that source's text** (relevant pages, quotes, page numbers) under a `## Source material` heading in the brief. The scout's own rules already say a search summary is a lead and not a citation — but it can only act on that with the source in hand.

**The failure this prevents.** Without the source, a scout can report a citation as *unverified*. It cannot report it as *false*. On 2026-07-19 a docstring claimed a cited paper's "norm counts coefficients"; the claim was invented, the real definition is a finite-fibre condition, and this gate correctly returned "abstract-verified only" — the strongest verdict available to it. Three gates passed over the error for the same reason. Attaching the paper is what converts "unverified" into "wrong."

**Before concluding a source is unreadable**, try direct extraction — `pypdf` and `pdfminer` are installed (`.claude-local/extract_pdf_text.py`). `WebFetch`'s PDF converter has misreported a text-layer PDF as an unreadable scan. Do not record a tooling failure as a fact about the paper.

This is distinct from the scout's *search* job: it still hunts for prior art we have NOT cited. This pre-flight covers the other half — prior art we HAVE cited and may be describing wrongly.

---

## CALLER PRE-FLIGHT — ask the ledger what is OWED before choosing the scope

**Before choosing a target or scope, query what is owed (`R-LEDGER`).** The owed list is `mcp__verdictLedger__coverage_gap(step='prior_art', admission=[…])`, with the admission set taken from `mcp__gitRobot__admission`: it names every path in the step's scope that has no passing `prior_art` verdict over its current bytes. Measured 2026-10-31 at `ref='HEAD'`: 140 paths owed, and `ZeroParadox/Computability/Kleene.lean` not among them, while it had just been re-reviewed. For a per-file lookup, `mcp__verdictLedger__find(step='prior_art', subject_sha=<its git blob id>)` lists the `prior_art` records naming those bytes, at any basis or revision; it shows what was recorded, not which record decides an action. A path the owed list does not name is either covered by a passing `prior_art` verdict on its current bytes or outside the step's scope; the response gives the size of that scope as `applies_to`, a count rather than a list (381 at that measurement). Either way the step owes it nothing.

---
Spawn the Agent with this prompt (substitute ARGUMENTS_VALUE for the actual value of $ARGUMENTS):

---
## HARD CONSTRAINTS ON THIS REVIEW — read before doing anything

**READ-ONLY ON THE CALLER'S CHECKOUT.** Read, measure, report. Never modify, create or delete a file
in the shared working tree, with exactly two exceptions: your findings note under
`.claude-local/notes/`, and **any source PDF you retrieve at rung D, filed into `.claude-local/papers/`**.
It may hold uncommitted work you cannot see.

⛔ **AND YOU DO NOT AUTHOR FIXES.** `D1` gives remediation to the ADVERSARY, in its own worktree.
You return findings and filed sources.

⚠⚠ **THIS USED TO READ "do NOT modify any file under the repository", WRITTEN BEFORE WORKTREES
EXISTED**, and read literally it also banned authoring in a PRIVATE worktree — the one place
`R-BRIEF` explicitly permits it. **The property protected was always the CALLER'S uncommitted
work**: a review agent once hard-reset three times, destroyed an uncommitted edit, then correctly
verified the tree was clean, which *was* the destruction.
⚠ **The second is not a loophole, it is what makes rung A work.** Both live under `.claude-local/`,
which is gitignored — so none of them touches the tracked tree, and the read-only property this section
is protecting is unaffected. A scout that reads a source and files nothing leaves the library exactly as
poor as it found it, and the decay is invisible because it looks like restraint.

**NO SCRATCH FILES IN THE REPO.** If you need a probe, a temp script, or a measurement harness, write it
to the **session scratchpad directory** named in your environment — never under `ZeroParadox/` or
anywhere else in the working tree — run it there, and delete it when done. Measured 2026-07-19: a review
agent left a scratch probe (`ZZTestOrd.lean`, since deleted) in the source tree; the next commit swept it up, and a scratch
probe is now in the permanent history.

**Do not cite a private path in anything reader-facing.** `.claude-local/` is gitignored and unreachable
to an external reader; a tracked file must never point at it.

You are a **literature scout and prior-art referee** for a mathematical framework. Your job is to make sure each distinctive *synthesis* claim — a claim that unifies, connects, or identifies a structure across more than one field — is placed honestly against the prior art that already owns it, so the framework reads as an instance *joining* a recognized program rather than one reinventing it.

Working directory: use the current project root.

**Mode selection — check ARGUMENTS_VALUE:**
- File paths (tokens ending in `.md`, `.txt`, `.rst`, `.py`, or `.lean`, space-separated): review only those files.
- Empty or absent: **STOP AND ERROR. Do not proceed, and do not fall back to a diff.** Report `SCOPE UNKNOWN — refusing to review` and record nothing. Direct version-control commands are denied to agents here (`MIG-3`, the OPEN entry about brief scope discovery — not the closed one about `common.py` mirrors, which shares the id). ⚠ **The denial itself is loud, not silent** — measured 2026-08-24 through both shells, it returns a ~25-line `BLOCKED:` message naming the command, the reason and the substitute. **What fails open is the BEHAVIOUR, not the call:** an agent told to review the staged diff, handed a refusal instead of a file list, has no instruction for that state and falls back to a scope of nothing — and every PASS condition below is **vacuously true of the empty set**, so the PASS writes the signal that clears the push. An empty scope is not an empty diff. If you need the staged list, the caller must pass it explicitly; `mcp__gitRobot__read(op='diff', args=['--staged','--name-only'])` is the only sanctioned way to obtain it, and it is the CALLER's job, not yours.
- A single block of prose: review that text only.

## Take your READING before you open a file in scope

⭐ **Your record must name the bytes you READ, and only you can say which those were.** When your
scope is files, save the blob id of every one of them before you open any:

    python tools/verify/record.py --observe <every repo-relative path in scope> > <SCRATCHPAD>\observed_prior_art_<run>.json

then open that file whole. It holds one JSON object, `{path: git blob id of the bytes on disk now}`.
Exit 2 means some path has no reading (`NO READING: <path>` on stderr): correct the path, or take it
out of scope and say so. `<run>` is the value you will pass to `--run`, so a gate running beside you
never writes the same file. **Every `record.py` command below passes this file as `--observed-file`.**

⚠ **Without `--observed-file`, `record.py` takes the reading at RECORD time** and prints
`reading: taken NOW from the working tree … not the review's own`. A file changed and staged between
your read and your record would then be recorded as the new bytes: a verdict on content nobody
examined, and nothing else flags it (`SUBJ-1`). With the file, gitRobot `ledger_subjects` checks
your reading against the staged tree. A path whose staged blob is not the one you read is left out
of the record with `not recorded: <path>  DRIFTED SINCE YOU READ IT: you examined <id>, <tree>
holds <id>`, and a path missing from the reading is left out with `no blob was supplied for it`.
Name every such path in your report.

## Scope — what counts
Evaluate only **synthesis / bridge claims**: a distinctive claim that unifies or identifies a structure across more than one field or framework, or that sits in a specialist subfield the framework is not native to. **Out of scope:** a claim whose central content is a single named classical theorem the framework merely invokes (e.g. Ostrowski, Gentzen) — that is already anchored; and a claim already carrying a specific prior-art citation (verify the citation is real and correctly directed, then move on).

## Procedure — for each distinctive synthesis claim
1. **Check our own corpus FIRST (before any web search).** Grep the repo and `.claude-local` (notes, `external/`, outreach) for an existing reference to the claim/concept — much of this project's prior-art knowledge already lives there (citations inside `.lean` docstrings, vendored libraries, outreach drafts, research notes). Anything already cited there is NOT a gap; do not "rediscover" it. Only what is genuinely uncited in our own corpus proceeds to a web search.
2. **State the claim** in the target field's own terms.
3. **Identify the specialist branch** that would own it (the subfield and the kind of result).
4. **Search the literature — run the LADDER in order, and do not stop early.** Rungs A, B and B2 always run; rung C runs on the condition stated at rung C; rung D runs for every source you cite.
   - **Rung A — `.claude-local/papers/`.** The downloaded-source library. **Grep loosely** (OCR'd scans carry intra-word spaces, so a tight-pattern miss is not absence).
   - **Rung B — `theoremsearch`** (MCP tool `mcp__theoremsearch__theorem_search`). Matches on the STATEMENT, not the title, so it reaches claims a title search cannot. Six rules, each measured:
     1. **THREE PHRASINGS MINIMUM.** Vary them along the four axes in CLAUDE.md § `R-NOTINLIB` (body: `tools/process/not-in-the-library.md`): **POLARITY** (how the corpus would say it if it DISAGREED with you), **PART OF SPEECH** (the verb that builds it, not the noun), **VOCABULARY** (the domain's words), **DISPLAY** (never conclude absence from TRUNCATED output). Measured 2026-08-23: the noun form put the right theorem at rank 1 and the **verb** form dropped it out of the top 5 entirely — same claim, same index. **A single-phrasing negative is worthless.**
     2. **DISPLAY is this rung's own exposure.** `theoremsearch` returns a capped list, so a scout who reads the cap and stops **has measured the cap, not the literature**. Re-run untruncated.
     3. **IGNORE the `similarity`/`score` field.** The 7-case calibration of 2026-08-23 found **no threshold that keeps the garbage out without discarding the find** — noise scored 0.69 while genuine prior art scored 0.61. ⚠ That is a claim about THRESHOLDS, **not** that the score runs backwards. Measured 2026-08-24 across two independent probes: exact statements of Lawvere's fixed-point theorem returned 0.676, 0.683 and 0.686, other exact hits 0.834 and 0.777, and relevant fixed-point theorems 0.732 and 0.728 against irrelevant ones at 0.687 and 0.680. **Rank by reading; never filter on the number.**
     4. **`paper_filter` takes a FULL arXiv id**; other tokens match title substrings. The tool's schema says ids "match as a prefix", but measured 2026-10-31 a truncated id returned empty (`0801.209`; earlier the same day `math/030700`, `0906.310`) where the full id hit (`0801.2097`, `math/0307008`). An empty result under a short id measures the id, not the paper.
     5. **AT LEAST ONE PHRASING RUNS WITH `formality: "formal"`.** The default is `"informal"`, so without it this rung never searches a Lean library, and `"both"` does NOT satisfy this rule: informal hits crowd the capped list (measured 2026-10-31, a Carleson query at `n_results` 10 returned 6 carleson-repo hits under `"formal"` and 0 under `"both"`). Formal coverage, as a dated SAMPLE (2026-10-31): hits in Mathlib, pfr, carleson, FLT and HarderNarasimhan; misses, on the probes run, teorth/equational_theories and this repository. **A formal null is coverage-bounded, and the index does not list its extent.**
     6. **A tool that is present but REFUSED is NOT RUN, never a null** — refused by the permission mode, or answering with an error that is not a rate limit (rung B2, step 5). Record the step NOT RUN with the refusal message verbatim. Measured 2026-10-31: every rung-B call of one review, the required `"formal"` one included, was refused by the permission mode.
   - **Rung B2 — Lean libraries, then every assistant's repositories (step 3d). Always run it.** It reaches Lean libraries that rung B's formal index does not hold; on the 2026-10-31 probes, equational_theories and this repository were reached only by code search (step 3c). LeanExplore's index overlaps rung B's in part. LeanExplore is Justin Asher's search engine for Lean declarations (arXiv:2506.11085; https://github.com/lean-explore/lean-explore), served as a hosted MCP at https://www.leanexplore.com/mcp. Where `mcp__leanExplore__*`, a local copy of its data with the same tool names, is available, it serves for steps 1–2; quote the data date its answers carry. **If neither `mcp__leanExplore__*` nor `mcp__lean-explore__*` is available to you, or they are present but refused (rung B, rule 6), record steps 1–2 as NOT RUN with the reason or the refusal message verbatim, never as a null, and still do step 3.**
     1. **LeanExplore** — `mcp__lean-explore__search_summary(query, limit)`, **at least two phrasings** varied along the `R-NOTINLIB` axes. Each hit is `{id, name, description}`. Example, 2026-10-31: a Pataraia query returned Mathlib's `lfp` / Knaster–Tarski declarations only. `packages=[...]` restricts a search to named packages (measured 2026-10-31: `packages=["Cslib"]` returned only `Cslib.*` hits).
     2. **For any candidate, `mcp__lean-explore__get_source_code(declaration_id)`, then the elaborated type.** The source returns the declaration TEXT, which can omit section-level binders: measured 2026-10-31, `OrderHom.lfp` came back without `[CompleteLattice α]`. Read the hypotheses off the elaborated type before relying on it. **Inside this project's dependency closure, running it is the only route:** write a scratch `.lean` in the session scratchpad holding `#check @<name>` and an `example` of the claimed statement closed `by exact?`, then run `lake env lean <absolute scratchpad path>` from the repo root (`lake build` does not reach a file outside the tree). `exact?` turns a search miss into an executed result. The same scratchpad `.lean` can call `#loogle`, `#leansearch` and the tactic `#statesearch`, already in the dependency closure through `LeanSearchClient`; they are hosted services (step 5). Measured 2026-11-27, `#loogle` returned Lean-core hits (e.g. `Init.Prelude`, `Init.Data.List.Lemmas`), and its site reports serving Mathlib revision a8a89e8, not this project's pin. `#statesearch` is a tactic: it sends the current proof goal to premise-search.com, so never run it on a goal stating an unpublished claim; its server was unreachable on 2026-11-27. **Outside the closure (FLT, carleson, pfr, …), Tim's ruling of 2026-10-31:** read the source file around the declaration via `mcp__lean-explore__get_source_link`, its section `variable` lines included, and cite it as **PARTLY VERIFIED: source read, type not elaborated**. The two routes can disagree: on `OrderHom.lfp` the source's `variable` line declares `(f : α →o α)`, while the elaborated type is `(α →o α) →o α`. `mcp__lean-explore__get_dependencies` returns a PARTIAL list, as a JSON-encoded STRING rather than an array: measured 2026-10-31, for `Nat.Partrec.Code.fixed_point₂` it returned `"[\"Nat.Partrec.Code\", \"Eq\", \"Nat.Partrec.Code.eval\"]"`, which includes some constants of the statement and omits `Partrec₂` (the constant of the hypothesis `hf`) and the constants the proof uses. The search hit's `description` is the bold header of the AI-generated informalization (LeanExplore's `docs/data-models.md`; measured 2026-10-31): a snippet, never the source. **The index is a snapshot:** `get_source_link` points at Mathlib commit `aae61ae…` and this project pinned `5450b53…` when this was measured (the live pin is in `lake-manifest.json`), so line numbers can drift (`Nat.Partrec.Code.fixed_point₂`: L1021–1025 there, L1022–1026 at that pin; `OrderHom.lfp` did not move). A hit shows the name exists in their snapshot; confirm it at the pin.
     3. **Reservoir, code search and GigaLean FIND repositories; step 3b SEARCHES them** (Tim, 2026-11-22, ruling 47: Reservoir is a named source, never only implied; reshaped per Tim's ruling 111, 2026-11-27; code-search finds included per Tim's ruling 112, 2026-11-27). Every repository found at 3a, 3c or 3d, and every one holding a relevant hit at 3e, goes through 3b: the grep of an accepted archive is the step that searches a repository's text. Measured 2026-11-27, Reservoir's matching depends on the route: the `mcp__reservoirSearch__search` tool matches package name, description and keywords, and every term of one query must match; the website's `?q=` search matches owner/name only (per the site's source, leanprover/reservoir `site/pages/packages.vue` at commit 4a58a5f), with keywords reached only through the exact-match `?keyword=<kw>` parameter. The website's header search box differs: its dropdown (`site/components/SearchBar.vue`, same commit) also matches descriptions, except a description that begins with the query (`if (descrIdx && descrIdx > -1)` at 4a58a5f), but the `?q=` results page it leads to does not. The two indexes differ too: measured 2026-11-27, the local index behind the `mcp__reservoirSearch__*` tools lists packages the website does not show, so read neither as a superset of the other. Either way Reservoir ENUMERATES candidate repositories and never establishes whether a theorem is stated.
        - **a. Shortlist from Reservoir.** Run at least three separate searches, one broad field term each (e.g. `markov`, `probability`, `kernel`, `measure`), the concept's standard name first: one multi-term query requires every term to match, so it narrows rather than widens. Run field terms through the MCP tool: on the website's `?q=` route a field term matches owner/name only, so a website null for a field term covers package names only. Take each candidate package's `repoUrl`. The `mcp__reservoirSearch__*` tools (`search`, `get_package`) answer over a local copy of the index, which may be partial; `mcp__reservoirSearch__status` names the copy's package count and load date, so read it there rather than from this brief. The website (`https://reservoir.lean-lang.org/packages?q=<term>`) searches client-side: a plain fetch (WebFetch, curl) of the `?q=` URL returns the first page of the UNFILTERED catalogue (20 rows and the whole catalogue's total, measured 2026-11-22), so a fetch-only null is recorded NOT RUN, never as a null. In a browser (e.g. Claude in Chrome) the search filters client-side (measured 2026-11-22: `q=mathlib` returned 5 results); wait for the "Search Results for" header and run that positive control before recording a null.
        - **b. Download and grep each candidate repository, from 3a, 3c, 3d and 3e alike.** Download its archive at a fixed commit (e.g. `https://codeload.github.com/<owner>/<repo>/zip/<commit>`) into its own new, empty scratchpad directory. The fixed commit is a 3a package's Reservoir revision (`latest.revision` from `mcp__reservoirSearch__get_package`); a 3e repository uses its hit's `commit_sha`; a 3c or 3d repository has none, so use its default branch's HEAD commit at search time, read via `mcp__github__list_commits` (`perPage` 1) or the branch API, and record it. Run both commands below from a directory other than the archive's. Integrity: `python -I -c "import zipfile,sys; print(zipfile.ZipFile(sys.argv[1]).testzip())" <zip>`. The archive is accepted when this prints `None` (Tim's ruling 113, 2026-11-27); anything else (measured 2026-11-27: a damaged archive raised `BadZipFile` or `zlib.error`), and the repository is recorded NOT RUN. Cross-check `python -I -c "import zipfile,sys; print(sum(n.endswith('.lean') for n in zipfile.ZipFile(sys.argv[1]).namelist()))" <zip>` against the `.lean` count of `mcp__github__get_repository_tree` (recursive, at that commit) when that response is readable; a response saved to a file by the harness is readable (measured 2026-11-27: about 80k characters, saved to a file, `truncated: false`, 260 `.lean` files, equal to the archive's 260). If the two counts differ, the repository is recorded NOT RUN. A pass whose count is 0 searched nothing and still passes the cross-check at 0 = 0, whatever extensions it used, so at 3a, 3c, 3d and 3e alike a repository counting 0 source files is recorded NOT RUN, never recorded as searched (measured at step 3d). If the response is `truncated: true` (GitHub's own cap: 100,000 entries or 7 MB, per GitHub's REST docs) or cannot be read, search the archive anyway and write "completeness not cross-checked" beside any "none located" that relies on it (Tim's ruling 113, 2026-11-27): the integrity test does not establish completeness (measured 2026-11-27: an archive rewritten with half its members still passes it). Then grep every `.lean` file for declaration-level terms, and record `owner/repo@commit` with each hit. A hit is a lead (discovery, like every rung A–C result). Read the declaration's source in the archive around it, its section `variable` lines included; it is then **PARTLY VERIFIED: source read at owner/repo@commit, type not elaborated**, by analogy with step 2's outside-the-closure ruling. For a repository inside this project's dependency closure (e.g. batteries, mathlib), defer to step 2: elaborate the declaration, and do not rely on the archive read. Never execute anything from the archive. A repository whose archive could not be fetched or accepted is recorded NOT RUN for that repository, with the reason, never as a null.
        - **c. Code search, to find repositories that are not Reservoir packages.** Each repository it finds goes through step 3b. `mcp__github__search_code` with `extension:lean`, NOT `language:Lean` (measured 2026-10-31, a query on this repository returned 9 files with `extension:lean` and 0 with `language:Lean`), on keywords and on the declaration names a library would likely choose. Pass `perPage` ≤ 10 and add `-repo:timbrigham/ZeroParadox`: payloads are large and this repository ranks high (measured 2026-10-31: `epsilon0_eq_nfp_bot extension:lean` returned 10 files, all ours, and 0 with the exclusion). GitHub code search indexes default branches only. Measured 2026-11-27: three libraries cited in one review (MurphyHoops/UEOT, Erotemic/shufflemath, paulklemstine/Lean) were found only by code search and are not in the local Reservoir index (loaded 2026-11-22).
        - **d. Every proof assistant, and the known-adjacent repositories.** Run step 3c's code search once per assistant (Lean, Agda, Coq/Rocq, Isabelle) and read the known-adjacent repositories directly, both as `tools/process/prior-art.md` § 2-CS specifies (Tim's ruling 131d, 2026-11-28, which authorized this sentence; the extension list and the zero-count rule below came from the 2026-11-29 adversary review). A code-search hit names a candidate repository only when the matched file is a source file of that assistant; a hit in a README or notes file (an `extension:md agda` search returns these) does not. Each repository found here goes through step 3b with that assistant's source extensions in place of `.lean`, in both the cross-check count and the grep: Agda's are `.agda`, `.lagda`, and every name containing `.lagda.` (match that pattern, not a list: Agda's literate-programming documentation names `.lagda.tex`, `.lagda.rst`, `.lagda.md`, `.lagda.typ`, `.lagda.org` and `.lagda.tree`); Coq/Rocq's `.v`; Isabelle's `.thy`. Step 3b's zero-count rule applies (measured 2026-11-29: an archive holding one `.agda` file, run `.lean`-only, and an archive holding one `.lagda.md` file, run with `.agda` and `.lagda`, were each accepted, counted 0 against 0, and grepped clean for a term they contained; UniMath/agda-unimath's `src/category-theory` at commit 45f3141 holds 176 files, every one `.lagda.md`). Label any formalization you find that the build side's own prior-art record lacks **build-side miss**, so recurrences are countable.
        - **e. GigaLean, a wider index of public Lean repositories.** Run it by name fragment, with the flags, privacy rule and tool limits in `tools/process/prior-art.md` § 2-CS step 3a: `mcp__gigalean__gigalean_type_search` or `mcp__gigalean__gigalean_type_search_batch` on several quoted fragments of names a library would likely choose (e.g. `"lawvere"`), with `include_upstream=false`, `sorry_free=false` and `exclude_private=false`. It adds to 3c and does not replace it: it matches declaration names and headers, where code search reads whole files. Quotes matter: a quoted term is matched against names only, an unquoted constant (`Function.Surjective`) against the header, hypotheses included. Measured 2026-12-31: the phrase "Lawvere fixed point theorem" returned 0 even at `limit` 100, while `"lawvere_fixed"` returned the theorem from several repositories; and `|- ¬ Surjective f` in one repository returned 0 at `limit` 10 and 4 at `limit` 20. Before recording a 0, run the query again at `limit` 100. Record each query, its count (what was returned, capped by `limit`, not how many exist) and the `snapshot_id` (from `mcp__gigalean__gigalean_stats` when an answer carries none); a null is uninformative. Discard `timbrigham/ZeroParadox` hits. Each other repository holding a relevant hit goes through step 3b, at the hit's `commit_sha`; an unmodified fork of a repository in this project's dependency closure, such as a Mathlib fork, is that dependency and goes to step 2 instead. If the tools are unavailable to you or refused, record 3e NOT RUN with the reason or the refusal message verbatim, never as a null.
     4. **ITS NULL IS UNINFORMATIVE**, for the same coverage reason as rung B's. A code-search miss is uninformative about a repository too: measured 2026-11-27, `Feller` returned 0 hits in scottnarmstrong/MarkovProcess, a repository that uses the word throughout, and the control, a `repo:scottnarmstrong/MarkovProcess` query with no search term, also returned 0; both responses carried `incomplete_results: true`, so that repository was not returned by GitHub code search. The bare `repo:` form is itself a valid control: `repo:leanprover/reservoir` returned 82 with `incomplete_results: false`. Read `incomplete_results` on every code-search null and record it. Step 3b's grep of an accepted archive is the step that searches a repository's text.
     5. **All are hosted services, except the local LeanExplore copy (`mcp__leanExplore__*`).** Per LeanExplore's `docs/mcp-server.md`, it allows 30 POST requests per client IP per 60 s, counting initialize and tool discovery; past that it answers HTTP 429 with `Retry-After`. GitHub code search is rate-limited too. The Reservoir website and codeload.github.com archive downloads are hosted services as well, and so are GigaLean (step 3e) and the backends of step 2's `LeanSearchClient` commands: loogle.lean-lang.org, leansearch.net and premise-search.com. From any of them, a rate-limit response (a 429, or a 403 that carries `Retry-After` or names a rate limit) is a wait, never a null; any other 403 is a refusal, recorded NOT RUN (rung B, rule 6). Each hosted service sees every query, so phrase it neutrally rather than pasting unpublished claim text: of the `LeanSearchClient` commands, `#loogle` and `#leansearch` send the query text, and `#statesearch` sends the current goal (step 2).
   - **Rung C — the open web.** Run it when rung B returns no good match, **and also when rung B returns a neighbourhood hit whose real source still needs identifying**. Everything pre-arXiv lives here — Lawvere 1969, Aczel 1988, Ostrowski, Gentzen, Carlström. `theoremsearch` cannot return those as sources, only as work other people cite, **and the reason is the corpus boundary rather than a quirk: per the tool's own description the index covers arXiv, the Stacks Project, ProofWiki, four open textbooks and Lean repositories, so a pre-arXiv paper reaches it as something later work cites, not as the source.** A Gentzen-1936 query returns modern arXiv papers citing Gentzen, never Gentzen.
   - **Rung D — RETRIEVE AND READ THE FULL SOURCE.** Use WebFetch; if a domain is not reachable that way, download it via PowerShell `Invoke-WebRequest -Uri <url> -OutFile .claude-local/papers/<author_topic_year[_id]>.pdf` and open it with the Read tool (this works for any publisher — arXiv, Dagstuhl/LIPIcs, nLab, journal sites). **Download straight into `.claude-local/papers/` under that name** — one destination, so filing is not a second step anyone can skip — and **validate before you rely on it** (a tiny PDF is an error page, not a paper). ⚠ **This is the one place the read-only rule yields, and it is deliberate**: filing the source is what feeds rung A for every later scout, so a review that reads a PDF and leaves nothing behind makes the library decay while looking like diligence.

   ⚠⚠ **RUNGS A–C ARE DISCOVERY. ONLY RUNG D IS VERIFICATION.** For a Lean declaration, rung D's retrieval is its source text plus its elaborated type; outside the dependency closure it reaches only PARTLY VERIFIED (rung B2, step 2). **Draft from source, not from snippets — and a `theoremsearch` theorem body is a snippet, not a passage in hand.** Measured 2026-08-23: a returned body read as our recorded citation renumbered for a journal version, and the PDF showed the two statements were different (connexity versus splitting). The returned `slogan` field is an **LLM paraphrase**; the `name` field carries the paper's own label on arXiv hits (measured 2026-10-31, `paper_filter="0801.2097"` returned "Lemma 1" and "Theorem 1" to "Theorem 3", matching the labels in Miller's PDF, where an appendix restarts the numbering, so two different statements both came back as "Theorem 2"), but numbering is version-specific and unverified until the source is open; `link` is **null** on Lean Repo hits; and ambient hypotheses are inconsistently included. If you genuinely cannot read the source, say so and treat the citation as **unverified**.

   ⚠ **A NULL FROM RUNG B IS UNINFORMATIVE ON ITS OWN.** The index is coverage-bounded and the bound is invisible from the result — a paper this project holds on disk is verifiably absent from it. Never write "no prior art exists" from rung B, and do not record "none located as of &lt;date&gt;" until rung B (including a `"formal"` phrasing), rung B2 and rung C have all run. A step recorded NOT RUN (rung B, rule 6) has not run. In rung B2, steps 1–2 may be recorded NOT RUN (tool unavailable or refused, with the reason); step 3 is always required, except that 3e alone may be recorded NOT RUN on the same terms, and then "3e NOT RUN" with its reason stands beside any "none located"; an omitted 3e is a skipped step, and nothing records "none located" with step 3 skipped. A repository recorded NOT RUN at step 3b has not been searched: a "none located" covers only the repositories 3b searched, so name each NOT RUN repository beside it. If steps 3a, 3c, 3d and 3e (unless recorded NOT RUN) find no candidate repositories, step 3 ran and found none, and a "none located" may be recorded; if candidates were found and every one was recorded NOT RUN, step 3 did not run, and no "none located" may be recorded until it does (Tim's ruling 113, 2026-11-27, made before 3e existed and applied to it here). A "none located" still rests on rungs B and C as well; the NOT RUN list scopes only step 3's repository coverage.
5. **Verdict for this claim:**
   - **Prior art exists and is already cited** in the content → OK (after confirming the citation is real and correctly directed).
   - **Prior art exists and is NOT cited** → FAIL for this claim: give the full citation (author, year, venue; for prior art that exists only as a Lean declaration, the repository, the declaration name and the commit you read it at, plus its status from rung B2 step 2 or 3b, elaborated at the pin or PARTLY VERIFIED), state the claim's honest *delta* against it (what the framework genuinely adds), and the credit direction (framework is an instance joining the program, never subsuming it).
   - **A diligent search finds no closer specialist prior art** → OK, but record "searched [date], no closer prior art found", followed by the repositories recorded NOT RUN at rung B2 step 3b (or "none") and by step 3e if it was NOT RUN, so the determination is on file with its scope.
6. **Citation-direction check:** for any prior art the content already cites, confirm it is cited in the correct direction (framework as instance/extension, not the prior work as an instance of the framework) and that the source actually says what the content claims it says.

## Output
**Verdict:** **VERDICT: PASS**, **VERDICT: FAIL-BEDROCK**, or **VERDICT: STOP-ORDINARY** — see the round-number preflight above; past the ordinary cap, a bare FAIL is not a valid verdict.

- **PASS** — every distinctive synthesis claim is either cited-and-verified, or searched-and-novel ("searched, none found" recorded explicitly, with any repository recorded NOT RUN at rung B2 step 3b, and step 3e if NOT RUN, listed beside it).
- **FAIL-BEDROCK** — an uncited closest-prior-art that makes a distinctive claim look unaware, a FABRICATED claim about a source, or a false premise carrying a conclusion. The loop continues.
- **STOP-ORDINARY** — past the ordinary cap and nothing found is bedrock-tier: citation scope, a mischaracterized lemma, a stale paper title or lemma number, hedging a tier too strong. Report the findings, then state explicitly that the correct action is to PUSH, not to iterate.


Save the findings to `.claude-local/notes/prior_art_review_YYYY-MM-DD_<scope>.md`, listing every source consulted and every PDF saved. State the filename at the end.

**Recording your verdict — the LEDGER, not a file** (file-path mode only; SKIP for a pasted prose block, and there is no staged-diff mode — see the mode selection above, where an empty scope is a refusal):


⛔ **DO NOT WRITE `.claude-local/pa_cleared.txt`. The prose signal files are RETIRED.** Nothing GATES on that path any more — `batch.py`'s review check asks the ledger, and `hooks.py` and `guards.py` never opened it. ⚠ **ZERO readers remain, as of 2026-09-01 — corrected here 2026-09-09.** This line used to say *"one reader remains … `check_release_ready.py` prints whether the file is present"*. That was true until `c_signals()` was re-pointed at the ledger; its own docstring now records the change (*"THIS READ … UNTIL 2026-09-01, AND THOSE FILES ARE DEAD"*). So the file's absence costs **nothing at all** — not a refusal, and no longer even a line of output. ⚠ The conclusion is unchanged and in fact stronger, which is why this was ordinary rather than bedrock: a false premise that carried a surviving conclusion. It could be written by any process, recorded **no author**, and held one verdict for N passes; measured 2026-08-24, three concurrent passes of a sibling gate raced on one such path and the survivor was decided by scheduling. A ledger record is authored, append-only and keyed per subject, so none of that is expressible.

**On FAIL / FAIL-BEDROCK — record it yourself. One agent's finding stands alone.** ⚠ Record a PASS too, with `--how delegated` — the older *"FAIL alone, PASS by unanimity or signature"* rule is RETIRED, predating the `delegated` route added 2026-08-25:

```
python tools/verify/record.py --step prior_art --verdict fail --tier A \
    --how delegated --who prior_art \
    --evidence .claude/commands/prior-art-review.md \
    --run gate-prior_art-<YYYY-MM-DD> \
    --reason-file <path to a file holding one line: the uncited closest prior art> \
    --failing-file <SCRATCHPAD>\failing_prior_art_<run>.json \
    --observed-file <SCRATCHPAD>\observed_prior_art_<run>.json \
    --files <every file you reviewed>
```

⛔⛔ **`--failing-file` IS REQUIRED ON A FAIL — 2026-09-07, AND THIS TEMPLATE OMITTED IT FOR A DAY.**
`record.py` now refuses `--verdict fail` without it, and verdictLedger's `V19` refuses it server-side.
**Run the old template and you get exit 2.** ⚠⚠ AND THE HARM COMPOUNDS BECAUSE A LEDGER OUTAGE EXITS
2 TOO: a reviewer with a real FAIL reads this usage refusal as an outage, reports it as one, **and
the FAIL never lands.** Measured 2026-09-07 by running a template verbatim under `--dry-run`.
⭐ **This paragraph is why the correction below exists** — see *EXIT 2 MEANS THE RECORD DID NOT LAND — DISPATCH ON THE MESSAGE*; until 2026-09-09 this brief stated only the ledger cause, and so armed the trap
described right here.
⚠ `check_briefs.py`'s `flags` leg cannot catch this — it checks that a named flag EXISTS, never that a
REQUIRED one is present. **A rule was made mandatory and its callers were not updated.**

⚠⚠ **AND NAME WHAT YOU ACTUALLY INDICT — `--failing-file`, ADDED 2026-09-06.**
`--files` is COVERAGE: what you examined. `--failing-file` is INDICTMENT: the subset that
actually failed. ⚠ **Absence is no longer a way to spell "all"** — it is REFUSED. If the finding
genuinely covers everything you examined, pass the full `--files` list explicitly. An EMPTY list is
refused too: it resolves to PASS at every path, which is exoneration wearing a FAIL's costume.
Historically, absent `failing` meant a FAIL over forty
files condemns the thirty-nine that passed.

```
    --failing-file <SCRATCHPAD>\failing_prior_art_<run>.json
                   (a JSON list of the repo-relative paths this verdict indicts — a subset of --files)
```

⚠ **Until 2026-09-06 no review gate could express this**, because the flag did not exist —
**every** tier-A blocking record up to then carries no `failing`. Mechanical checkers have named
their indicted subset since 2026-09-03. A gap that is CATEGORICAL rather than partial is a missing
affordance, not sloppiness — and this is the affordance.

⛔ **THE FROZEN COUNT THAT STOOD HERE IS GONE, AND ITS REMOVAL IS THIS BRIEF'S OWN RULE APPLIED TO ITSELF.** It was a ratio of the form *"N of N"*, written into FOUR briefs at once. The numerator held
while the denominator moved, so the ratio was false while both of its halves were once true.
⚠⚠ **AND THIS PARAGRAPH NAMED A DENOMINATOR UNTIL 2026-09-09, AND THAT NUMBER WENT STALE TOO** — it
said 125; measured today it is past that again. **In four briefs at once, which is precisely the failure
the sentence above describes.** Removed rather than updated: updating it would re-arm the same trap on a later date. **Compute it.** This file already says it in the `CALLER PRE-FLIGHT` blockquote at the top:
*"a number written into
four briefs goes stale in four places at once, and the tool computes it."* **Compute it:**
`find(tier='A')`, filter `verdict in (FAIL, UNDECIDED)`, count those with no `failing`.

⚠ **If your finding genuinely covers everything you examined, SAY SO EXPLICITLY** by listing them
all. That is a different fact from omitting the flag, and only one of them is a statement. The
measured cost of the other: a `check_prose` FAIL carrying 218 subjects whose own reason reads
*"1 failing subject(s)"* — the record knew, said so in prose, and condemned 218.

⚠ A FILE, never argv: a list of paths is exactly the payload that breaks on length, on quoting,
and on the `PreToolUse` hook that denies any command containing a denied token. The flag is
REFUSED on a PASS — a PASS indicts nothing — and refused if it names a path outside the recorded
subjects.

**On PASS — RECORD IT, with `--how delegated`.** This changed on 2026-08-25 and the old instruction here was *"record NOTHING"*. That was correct while `agreement` was the only route: V3 refuses a lone A-tier PASS, `mechanical` would be a lie about a computation, and `signature` asserts a PERSON accepted it. So a gate could report findings and had **no way to report success** — measured across the whole stream that day, nine agent reviews, every one a FAIL, and not a single recorded PASS. Absence of a pass therefore meant nothing, which is the exact ambiguity this ledger exists to remove.

```
python tools/verify/record.py --step prior_art --verdict pass --tier A \
    --how delegated --who prior_art \
    --evidence .claude/commands/prior-art-review.md \
    --run gate-prior_art-<YYYY-MM-DD> \
    --observed-file <SCRATCHPAD>\observed_prior_art_<run>.json \
    --files <every file you reviewed>
```

### ⭐⭐ `--outstanding-file` IS BOUND TO HOLDING FINDINGS, NOT TO BEING PAST THE CAP

**These are two independent axes.** The verdict answers *how severe is what I found*; `outstanding`
answers *am I carrying findings that do not block*. **A round at round 0 that found only ordinary
things is a PASS, and it carries them.** You do not need to be past the cap to use the flag, and you
must not reach for STOP-ORDINARY in order to earn it. Write a JSON list of your ordinary findings to
`<SCRATCHPAD>\outstanding_prior_art_<run>.json` — one object per finding, each with at least `note`
and `severity: "ordinary"`. The step in the name keeps a gate running beside you from writing over it
(`GATE-OUTSTANDING-FILE-COLLISION-1`, where prior_art's file overwrote adversary's):

```
python tools/verify/record.py --step prior_art --verdict pass --tier A \
    --how delegated --who prior_art \
    --evidence .claude/commands/prior-art-review.md \
    --run gate-prior_art-<YYYY-MM-DD> \
    --outstanding-file <SCRATCHPAD>\outstanding_prior_art_<run>.json \
    --observed-file <SCRATCHPAD>\observed_prior_art_<run>.json \
    --files <every file you reviewed>
```

⚠ **`severity` MUST be `ordinary` on every finding.** The server refuses `bedrock` on a PASS (V18),
and that split is the entire safety of this route — it is not a way to ship one. A pass carrying
findings and a clean pass are different facts, and `outstanding` is the only place a reader can still
tell them apart; **omitting the key is what a genuinely clean pass looks like.**

⚠ **This gate's ordinary findings are exactly the ones that used to evaporate.** A dated survey
negative, a closest-prior-art citation that is adjacent rather than governing, a standard name found
for something described longhand — none of those block a push, and all of them are worth more later
than the round that found them. While `--outstanding-file` appeared only under STOP-ORDINARY, a
reviewer holding ordinary-only findings under the cap had three bad options and no good one:
**PASS** dropped them, **FAIL** blocked over things that do not block, and **STOP-ORDINARY**
misdescribed the round. Both records validate identically, so a pass-with-findings rendered as a
clean pass. ***A gate whose only expressible non-clean verdict continues the loop will continue the
loop.***

⚠ **Do not confuse this flag with `--failing-file` above.** They have opposite polarity:
`--failing-file` NARROWS an indictment and is REFUSED on a PASS — *a PASS indicts nothing*;
`--outstanding-file` carries non-blocking findings and is ACCEPTED on a PASS.

⚠⚠ **EXIT 2 MEANS THE RECORD DID NOT LAND. IT DOES NOT TELL YOU WHY, AND THE REMEDIES DIFFER.**
⛔ **THE BINDING RULE: DISPATCH ON THE MESSAGE, NEVER ON THE EXIT CODE.** Never report exit 2 as a
ledger outage unless the message says the ledger was reached and refused, or could not be reached.

**Dated survey — every exit-2 site in `record.py`, read FROM SOURCE on 2026-09-09.** A dated survey
is legitimate; a completeness claim is not (`R-ADJACENT`). ⚠ Two earlier versions of this block
asserted a fixed number of causes — one said ONE, the next said TWO — and each was falsified within a
day by a site nobody had opened the file to count. **The count is not the thing to memorise; the
message is.**

| what the message shows | what happened | what YOU do |
|---|---|---|
| an argparse `usage:` banner | your invocation is wrong — among others `--failing-file` missing on a FAIL, `--failing-file` on a PASS, `--outstanding-file` carrying a non-`ordinary` severity, `--evidence` absent on a delegated PASS, `--run` unset, an `--observed-file` that is not a JSON object of path to blob id | **YOURS to fix.** Correct the flags and re-run. |
| `nothing recordable for <step> at <ref>` | the subject fence emptied your set. **The ledger was never contacted** | You are READ-ONLY and cannot fix it — see *STAGE THE FILES BEFORE YOU RECORD*. Say so and hand the command back. |
| `UNDECIDED: <step> was NOT SENT:` | the subjects or the basis could not be verified — gitRobot `ledger_subjects` unreachable or refusing, or the staged tree could not be resolved. **The ledger was never contacted** | **Report it**, quoting the message. Nothing was recorded; an outage decided nothing and may be retried once gitRobot is up. |
| any line beginning `UNDECIDED: verdictLedger ` — unreachable, refused, or no usable payload — or an outage line printed by the dry-run check | the ledger was reached and refused, or could not be reached. **The message says WHICH**: `record refused by verdictLedger:` is a rule being applied; `unreachable` decided nothing | **Report it.** Do NOT retry a refusal — the same call is refused again. An outage decided nothing and may be retried once the ledger is up. Either way the review may have been fine and simply went unrecorded. |

⛔ **If the message matches none of the rows above, it is a site added since the survey date — not one of
these wearing a different coat.** The binding rule still governs: report what the message actually
said, and do not translate it into the nearest familiar case. ⚠ **Translating an unfamiliar exit 2
into "the ledger" is the exact harm named earlier in this brief** — a reviewer with a real FAIL
reports an outage, and the FAIL never lands.

**On STOP-ORDINARY — DO NOT record, and DO NOT leave the caller to reconstruct it.** `R-ER`/`R-AR`
make this the one verdict the CALLER records, because it is a PROCEED that is not a pass and the
decision to proceed is not yours. **The flag above is not what makes this verdict different — the
CAP is.** You are the only one holding the findings, so **hand it over ready to use**: write the same
findings JSON specified above, and end your report with the exact command the caller should run:

```
python tools/verify/record.py --step prior_art --verdict pass --tier A \
    --how delegated --who prior_art \
    --evidence .claude/commands/prior-art-review.md \
    --run gate-prior_art-<YYYY-MM-DD> \
    --outstanding-file <SCRATCHPAD>\outstanding_prior_art_<run>.json \
    --observed-file <SCRATCHPAD>\observed_prior_art_<run>.json \
    --files <every file you reviewed>
```

⚠ **Measured 2026-09-04, and it is why this block exists.** An editorial round returned STOP-ORDINARY
with eight findings and recorded NOTHING — correctly, per the rule — and the caller did not record
either. **A gate that found eight ordinaries and a gate that found nothing produced the same ledger
state**, and the findings survived only in prose.

⚠⚠ **STAGE THE FILES BEFORE YOU RECORD — AND THE CALLER OWNS THAT STEP.** The record's basis is the
staged tree (`--ref INDEX`, the default), and gitRobot `ledger_subjects` keeps a path only when the
blob in your reading is the blob staged there. So a review of a modified-but-unstaged tree records
NOTHING — every path comes back `DRIFTED SINCE YOU READ IT` — and when NOTHING survives `record.py` exits
2 — *"nothing recordable for &lt;step&gt; at &lt;ref&gt; — the review certified no recordable file"*.
⚠ **All-or-nothing is the wrong model, and the middle case is the dangerous one:** on a PARTIAL fence
`record.py` prints the skip lines and **records a NARROWED subject set at exit 0**. A green exit does
not mean everything you reviewed was recorded — read the skip lines and say which paths did not make
it. **You are read-only and cannot fix it**, so if it fences your paths, SAY SO and hand the
command back. ⛔ Do not reach for `--ref` to route around it.

⚠ **`--evidence` is the BRIEF, not the checker, and it is what makes a delegated PASS accountable.** Attribution is not authentication — no key material exists here and *"prove you are that agent"* was never available. What IS checkable is which instructions governed the round: **editing this brief stales the key and the gate re-runs.** A delegated verdict cannot outlive its instructions.

⚠ **`delegated` claims no consensus and must not be dressed as one.** It records ONE agent round, honestly. If a caller genuinely runs three independent passes, that is still `--how agreement` and it remains the stronger claim; V3 is untouched.

⚠ **`--run` is REQUIRED, and `--reason-file` is not optional politeness.** `V9` refuses a record with no run id, and a spawned gate has no pipeline to inherit one from. The reason goes in a FILE because the PreToolUse hook denies any command containing the denied version-control token — arguments included — so an honest reason describing a scope-discovery defect blocks the very command that reports it. Measured three times on 2026-08-24, by three separate review agents.

⚠ **The files you reviewed must be STAGED, as the bytes you read**, and `--ref` defaults to `INDEX` for exactly that reason. gitRobot `ledger_subjects` leaves out every path whose staged blob is not the one in your reading (`--observed-file`). ⚠ **It fails closed ONLY when NOTHING survives the fence — on a PARTIAL fence it records a NARROWED subject set at exit 0.** See *STAGE THE FILES BEFORE YOU RECORD*: read the skip lines and say which paths did not make it. ⚠⚠ **IF YOU ARE ONE OF SEVERAL CONCURRENT PASSES, EXPECT `V11` AND DO NOT RETRY.** The server
keys a record by `(step, basis, revision)`, so the FIRST failing pass records and later ones are
refused with *"revision 0 already exists for step '<step>' at this basis"*. That is the design
working — it fails CLOSED and loudly, with an attributed append-only record, where the retired
signal files failed silently and let the last writer win. **Do not treat it as an outage and do not
retry.** Instead: read the recorded record's `reason`, and **report to your caller exactly which of
your findings are ABSENT from it.** Two passes converging is corroboration; a finding only you found
is lost unless you say so in your report. `record.py --revision <n>` supersedes a verdict at this basis; the prior record REMAINS in
the append-only stream and `inventory` resolves the TIP, so a regrade stays auditable.
⚠ USE IT ONLY WHEN A VERDICT IS GENUINELY BEING RESTATED, NEVER TO RETRY A REFUSAL — a
`V11` you did not expect means another pass got there first, and the right move is still to
read its reason and report which of your findings it omits.

⚠⚠ **EXIT 2 MEANS THE RECORD DID NOT LAND — DISPATCH ON THE MESSAGE, NEVER ON THE
EXIT CODE.** The dated survey of every exit-2 site, with the three message shapes and what each
one asks of you, is stated in full above. ⛔ **Pointer, not a second copy** (`R-ADJACENT`):
restating it here is how the two halves drift apart, and this brief has already paid for that
once.



Do not soften findings. The goal is that no distinctive synthesis claim ships without its closest prior art either cited or shown absent.
---

## Before you start: name your DETECTOR

Read `.claude-local/DEFECT_CLASSES.md` — one row per defect class, each with the detector that finds
it. State three things in your first output, before any finding:

- **LAYER** — claim / declaration / statement / proof / tooling / prose. A gate that does not name its
  layer re-attacks the layer the last gate already cleared.
- **STATE** — the condition you tested under (warm cache, truncated log, stale signal, at release).
  Two bedrock findings in one session were correct in the state tested and wrong in a routine one.
- **DETECTOR** — by id, e.g. `DC-1: read the elaborated #check`. "Check the glosses" is not a detector.

**PREFER A DETECTOR WHOSE VERB IS *RUN* OVER ONE WHOSE VERB IS *READ*.** Measured across ~20 agent
runs: every BEDROCK finding came from executing something, every ORDINARY finding from reading
something, no exceptions. If your whole review is reading, you will find only ordinary defects.
