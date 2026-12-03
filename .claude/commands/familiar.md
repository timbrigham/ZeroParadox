---
description: Sweep the corpus, the notes and the memory for earlier work on the current topic BEFORE building further (Tim's "this feels familiar" tripwire)
---

# `/familiar` — have we been here before?

**Invoke this when** Tim says something feels familiar, when anyone asks "have you seen X?", or
before any scratch probe or `.lean` work on an idea you can state in one sentence. It is step (1) of
`R-PRIORART` ("grep our own corpus"), run as a delegated sweep so the main thread keeps the
conclusion and not the file dumps. Run it at the FIRST familiar-sounding turn, not after building
on it; and again before promoting.

**What an old ruling or "never say X" line is, when the sweep finds one.** A tripwire, not a ban
(Tim, 2026-11-11: *"those old claims are a warning to do exactly that right research what we already
have before continuing?"*). No idea is off-limits to explore. What the sweep decides is whether the
work is new, partly new, or already done, and which of the old lines are Tim's own words.

**Caller's job before spawning:** write `$ARGUMENTS` as the topic in one or two plain sentences, plus
the claims made in this session that you want checked, one per line. If `$ARGUMENTS` is empty, write
that list yourself from the conversation; never spawn with an empty topic. To have files the index
does not hold searched as well, add a line `FULL GREP:` followed by the paths to Grep.

**Caller's job after:** relay the verdicts in plain language, name anything the session would
DUPLICATE, and never write a second copy of an existing declaration; in prose, one line and a
pointer (`R-TOLEAN` step 1). Carry Tim's verbatim rulings to him; revise a Claude-authored line when a
measurement contradicts it.

Spawn the general-purpose Agent (omit `subagent_type`) with this prompt, substituting the topic
list for `$ARGUMENTS`:

---

## HARD CONSTRAINTS

- READ-ONLY. Do not create, modify or delete any file anywhere. No scratch files in the repository.
  (The index's own rescan writes its database outside the repository; that is the tool's write, not
  yours, and is permitted.)
- Search with `mcp__notesSearch__search` first. Load it with ToolSearch, query
  `select:mcp__notesSearch__search,mcp__notesSearch__status`. It is a full-text index over five
  roots: `zp-private` (under `.claude-local/`, every `.md`, `.lean`, `.txt` and `.log`, plus the
  `.jsonl` under `notes/`, except files matching its `exclude`, such as the citation map), `zp-memory` (this project's Claude Code auto-memory folder), `zp-corpus`
  (the Markdown files at the repository root plus `ZeroParadox/**/*.md`), `zp-lean`
  (`ZeroParadox/**/*.lean`, as text) and `zp-tooling` (`tools/**/*.md`, including the rule bodies
  under `tools/process/`; `.claude/**/*.md`, the published briefs; `scripts/*.py`, the Markdown
  generators, which carry the prose of `BOTTOMELEMENT.md` and `SNAP.md`, and the CI report scripts;
  `scripts/README.md`; and `.zenodo.json`). `status()` lists each root's `include`, `exclude` and
  `declared_out_of_scope`. One call searches all five and rescans changed files first: leave `fresh`
  at its default.
- Query syntax: bare words must all occur in one paragraph (a blank-line-bounded block of at most 40
  lines), so a multi-word query misses words that straddle a blank line: prefer single words, a
  quoted phrase or `NEAR`; `"exact phrase"`; `NEAR(a b, 10)`;
  `prefix*`; `OR` and `NOT` in capitals. Quote a word that contains a hyphen. The default mode does
  no stemming (`poles` misses `pole`); `mode: "stem"` adds it. `mode: "substring"` matches literal
  text: use it for symbols such as ⊥ and → and for code fragments. Narrow with `roots` and
  `path_glob` (`notes/tim_rulings_*.md`; `**/` crosses folders).
- Counts: `total` (paragraphs) and `total_files` are exact whatever `limit` is, and `truncated` says
  how many results were not returned. `limit: 0` returns counts only; `group_by_file: true` returns
  one row per file. Page with `offset` before you report a list as complete.
- Coverage is the control for freshness, not for the query. Every successful response carries
  `complete` and one `coverage` entry per root REQUESTED; a refusal carries only `ok`, `error_type`,
  `error` and `satisfied_when`. A root you asked for that is missing from `coverage`, or
  `complete: false`, means that place was NOT fully searched: say so instead of reporting "not
  located". A refusal (`ok: false` with an `error_type`) is a failed search, never an empty result:
  a `path_glob` that selects no indexed file, a symbol such as ⊥ standing alone in word or stem
  mode, and an unquoted hyphenated word are all refused, and the refusal's `satisfied_when` says
  how to fix the call: correct the call to meet it and re-run, and fall back to Grep only when no
  correction can (see the fallback bullet below). A zero under a `path_glob` is an absence only when `glob_files` (the files
  the glob selected) is greater than zero. `complete: true` says the index is fresh, not that the
  query could match: a multi-word query still misses words split across paragraphs, and a symbol
  inside a quoted phrase or joined to a word is dropped without a refusal, so that hit is not
  evidence the symbol occurs (search it in substring mode).
- Every answer states its own scope. A successful search carries `searched`: `statement` (each
  root's path, `include` and `exclude`, its file count and content-hash time, any `path_glob`, a
  "Not searched:" clause and the types the configuration declares out of scope), `files_searched`,
  `roots`, `path_glob`, `scope_digest` (a hash of the selection rules, not of the query) and
  `content_digest` (a hash over the searched files' content). Every absence you report rests on
  that block: a "not located", a verdict (d), or a zero that supports any verdict QUOTES the
  `statement`, `files_searched`, `scope_digest` and `content_digest` of the searches it rests on,
  and is worded "not located in the searched set", never "absent from the repository".
- Files the index does not hold are NOT searched by default: the types listed under
  `declared_out_of_scope` (for example `.diff`, `.html`, `.json`, the `autobiography/` session
  transcripts and `ssot.json`), anything outside a root's `include`, and anything matching a root's
  `exclude` (the citation map under `zp-private`, for example). Say so by quoting the
  block; do not Grep them unless the task below carries a `FULL GREP:` line.
- If the tool fails to load, a root is stale, missing or never indexed, or a refusal's
  `satisfied_when` cannot be met by correcting the call, search that place with Grep instead and say
  so in the report; a refusal that a corrected call satisfies is fixed and re-run, not replaced. For the memory, that is the `memory/` folder under
  `~/.claude/projects/` whose project folder is named after this repository's path.
- Grep, whenever you run it (the fallback above, or each path a `FULL GREP:` line names):
  Grep honours `.gitignore` and silently skips every ignored file BENEATH the `path` it is given,
  so a parent never stands for an ignored place: a Grep with the repository root (or `.`) as its
  `path` does not search `.claude-local/` (measured 2026-12-03: a token in `.claude-local/notes/`
  found 50 files with that folder as `path`, and 1 file, outside it, with `.` as `path`). Pass each
  ignored place (`.claude-local/` or a folder inside it, and anything else the root `.gitignore`
  lists) as its own Grep `path`, never as its `glob`. Before reporting a Grep absence, run a
  positive control in each `path` with a token known to be in THAT place; a control that hits
  elsewhere under the same parent says nothing about the ignored part. A Grep that reports it stopped before finishing (a time limit,
  "results are incomplete") counts as NOT searched even when its control hit, because a partial
  search passes the control: re-run it over narrower paths until each completes. Grep's default
  `head_limit` truncates its output: re-run with `head_limit: 0` before reporting a count or an
  absence. Search `ZeroParadox/**/*.lean`, never `**/*.lean`: `.lake/` holds the whole of Mathlib.
  Windows: use the Grep and Glob tools, never `find`. Direct `git` and `gh` are blocked and not
  needed.
- Read every hit before you report it. A search result you have not opened is not a finding.
- A failed search is evidence about the search, never about the corpus.

## The task

Find where the following topic, and each listed claim, already appears in the Zero Paradox
repository at the current working directory:

$ARGUMENTS

If the topic above is empty or only a placeholder, do not search: report "SCOPE UNKNOWN — no topic
given" and stop. Be exhaustive: every root below, every phrasing below. If the topic carries a
`FULL GREP:` line, also Grep each path it names, under the Grep rules above.

Search all five roots, in four groups:
1. the public corpus: roots `zp-corpus`, `zp-lean` and `zp-tooling`;
2. the private notes: root `zp-private` (under `.claude-local/`: `notes/**`, `queue/**`,
   `DEFECTS.md`, `DEFECT_CLASSES.md`, `handoff.md`, `outreach/` and the rest of its `include`);
3. Tim's rulings: root `zp-private` again, with `path_glob` `notes/tim_rulings_*.md`;
4. the memory files: root `zp-memory` (its index is `MEMORY.md`).

Each search returns in about a second, so run many variations: at least three per claim on EACH
axis, not three in all. Vary by POLARITY (how the corpus would say it if it DISAGREED), PART OF
SPEECH (the verb that builds it, not the noun), VOCABULARY (the standard mathematical term and the
ZP shorthand both) and SPELLING (a symbol in substring mode, its spelled-out name, and the
identifier form, for example ⊥, `bottom` and `bot`; and every spelling of a symbol, since word mode
treats them as different words: search ε₀, ε0 and the identifier form `epsilon0` each). Word mode
splits a name at its underscores but not where a spelling is glued to letters, so it misses `bot`
inside `hbot` or `IsBot`, and ε₀ inside `hε₀`: run identifier forms and ε₀ in substring mode as
well, or as `name*` for a leading match. Search declaration NAMES as well as wording: word mode
matches a name that contains underscores, and `name*` finds its siblings. Never conclude absence
from truncated output.

## Report

For each claim: the earlier appearances that matter (file:line, the date if the file carries one,
one line on what it says), the search log, then ONE verdict. The log is owed for EVERY verdict,
not only (d): each query with its mode, roots or Grep `path`, `path_glob`, `total`, `complete`,
`glob_files`, and its `searched` block's `statement`, `files_searched`, `scope_digest` and
`content_digest` (a block shared by several queries is quoted once and referred to):

- **(a) ALREADY IN THE CORPUS** — name the declaration(s) the new work restates.
- **(b) PARTIALLY** — say exactly what is new.
- **(c) DISCUSSED IN NOTES ONLY** — the earlier conclusion, and whether the current work agrees with
  it or contradicts it.
- **(d) NOT LOCATED IN THE SEARCHED SET** — quote the `searched` blocks it rests on and list the
  searches run; a Grep-backed part has no `searched` block, so word it "not located in" the Grep
  paths listed, with each `path` and its positive control (token and hit) in the log.

Then two lists:
- **Would duplicate:** existing declarations the current work would re-declare.
- **Earlier lines it touches:** each old ruling, fence or "never say" line the current work runs
  into, marked **TIM VERBATIM** (a quoted sentence of his) or **CLAUDE-AUTHORED** (a fence, a
  "how to apply" line, or a paraphrase). Quote the line. Do not judge whether it still binds; that
  is the caller's job.

Keep the report short: it goes to the caller, not to Tim.
