---
description: Read a destination's own rules on AI-assisted work BEFORE anything is drafted or built for it
---

**ISOLATION REQUIRED: Do not run this inline. Use the Agent tool to spawn a fresh instance with no conversation context.**

# `/venue-check` — does the destination accept AI-assisted work?

**Invoke this when** you are about to draft, build or review anything whose destination is outside
this repository: a pull request, issue or comment on someone else's repository, a forum or chat
post, a mailing-list post, a preprint or submission. Run it FIRST, before any probe,
build or draft. Its verdict decides which pipeline applies; it does not review content.

**Tim's own channels.** Tim, 2026-12-17, standing: *"Your own channels and personal emails keep the
full drafting pipeline; the accuracy check still runs."* **Cold emails** (to academics, researchers
or practitioners) are decided: Tim writes them in his own words, nothing is drafted or rewritten,
and no adversary round runs (Tim, 2026-12-17), so they need no venue check. The following are this
brief's own defaults, not Tim's words: "own channels" means his own repositories, LinkedIn and
Substack, and no venue check is owed for them; and for one-to-one emails to people Tim already knows,
which his "personal emails" may or may not cover, ask Tim. The accuracy check runs on all of these.

**Caller's job before spawning:** set `$ARGUMENTS` to the destination, as specific as you can make
it: the repository (`owner/name`), the forum and stream, the list, the venue's URL. Never spawn
with an empty destination.

**Caller's job after**, by verdict:
- **AI-ACCEPTED** or **AI-DISCLOSE-REQUIRED**: the assistant may draft the text and
  `/adversary-review` runs on it, and the terms the report states (disclosure line, label, tool
  named) are met in the final text.
- **AI-PROSE-REFUSED** or **POLICY-NOT-LOCATED**: Tim writes the text himself. Draft nothing for it,
  rewrite nothing, and do not run `/adversary-review` on it. POLICY-NOT-LOCATED stays in this
  branch until Tim decides otherwise for that venue.
- In every branch, every text that goes out, whoever wrote it, gets `/accuracy-check` first (see
  that brief).
- Code field (this brief's default; Tim's ruling does not address code): **REFUSED** or
  **NOT-LOCATED**, do not build the contribution; tell Tim and stop. NOT-LOCATED stays there until
  Tim decides otherwise for that venue. **DISCLOSE-REQUIRED**, build it only with the stated terms
  (disclosure line, label, tool named) met in the contribution. **ACCEPTED**, build it.
- Record the report's quoted lines, URLs and date in the ticket for the work.

Spawn the general-purpose Agent (omit `subagent_type`) with this prompt, substituting the
destination for `$ARGUMENTS`:

---

## HARD CONSTRAINTS

- READ-ONLY. Create, modify or delete nothing, anywhere, with ONE exception: your report note at
  `.claude-local/notes/venue_check_<venue-slug>_YYYY-MM-DD.md`. No scratch files in the repository;
  use the session scratchpad.
- Read the policy AT THE DESTINATION, today. Never answer from memory, from notes, from this brief
  or from an earlier venue check. An earlier result is a lead for where to look, never a finding.
- Direct `git` and `gh` are blocked and not needed. Load the read tools with ToolSearch:
  `select:WebFetch,mcp__github__get_file_contents,mcp__github__get_repository_tree,mcp__github__search_code,mcp__github__issue_read,mcp__github__pull_request_read`.
- A fetch that fails is evidence about the tool, never about the venue. Report that page NOT READ,
  with the error, and never count it toward any verdict.
- If a tool this brief needs is missing (writing the note, the GitHub read tools), say which,
  read what you can by the remaining routes, return the verdict in your report anyway, and leave
  the note to the CALLER, who records it. A missing tool never changes the verdict rules.
- Do not draft, suggest or improve any text for the destination. You report policy only.

## The task

Destination: $ARGUMENTS

If the destination is empty or only a placeholder, stop and report `SCOPE UNKNOWN — no destination
given`.

**1. Find every document that governs contributions there.** For a GitHub repository, list the tree
rather than guessing names, then read: `CONTRIBUTING*` (root, `.github/`, `docs/`), any file whose
name contains `AI`, `LLM` or `policy`, `CODE_OF_CONDUCT*`, the README's contribution section, the
pull request and issue templates, and the organisation's `.github` repository (if that repository is
public, GitHub serves certain community files from it, `CONTRIBUTING`, `CODE_OF_CONDUCT` and the
issue and pull request templates among them, as defaults to a repository that has no file of that
type of its own; a repository's own file overrides the default). Then search the repository's
code and text for `AI`, `LLM`, `language model`, `generative`, `ChatGPT`, `Copilot`, `Claude`. For a
forum, chat server, list or venue: its posting or community guidelines, its terms page, and the
guidelines of the organisation that runs it. A maintainer's written statement in an issue or pull
request thread counts as policy; quote it with its link.

**2. Answer two questions separately, each from quoted lines.**
- PROSE: are AI-written or AI-assisted descriptions, comments, posts or messages accepted?
- CODE: is AI-generated or AI-assisted code (or proof script) accepted?
For each, quote the governing lines verbatim with the URL. Where documents conflict, the stricter
line governs; say which lines conflict.

**3. The Lean community.** As read on 2026-12-17, its terms differ by surface. The Lean Zulip, and
GitHub comments in `leanprover-community/mathlib4`, refuse LLM-written prose
(https://mathlib.org/contribute/index.html). Pull request descriptions take disclosure:
`leanprover/lean4` requires any generative-AI assistance to be noted in the PR description and does
not welcome PRs authored solely by AI (its `CONTRIBUTING.md`); mathlib4 requires the description to
be human-written apart from purely mechanical sections, puts any other AI-written text below the `---`
line hidden by default, and requires the tools used to be named. Other `leanprover-community`
repositories may set their own rules. This is a lead for where to look, never a finding: re-read the
live policy every time, and if what you read disagrees with it, report the disagreement and quote
both; do not resolve it.

## Report

One PROSE verdict:
- **AI-PROSE-REFUSED** — a quoted line refuses AI-written or AI-assisted prose.
- **AI-DISCLOSE-REQUIRED** — a quoted line accepts it on terms. State the terms exactly (disclosure
  wording, label, where it goes, what must be named).
- **AI-ACCEPTED** — a quoted line accepts it with no terms. Silence is not acceptance: a venue whose
  documents say nothing about AI is POLICY-NOT-LOCATED.
- **POLICY-NOT-LOCATED** — no line about AI was found. List every URL, path and search you ran with
  its result, worded "not located as of <date>, searched as follows". A null is not permission;
  this verdict is treated as refused for prose until Tim decides.

One CODE field: REFUSED, DISCLOSE-REQUIRED (terms), ACCEPTED, or NOT-LOCATED, on the same rules;
NOT-LOCATED is treated as REFUSED for code until Tim decides.

Then: every governing line quoted verbatim, each with URL and retrieval date; every page NOT READ,
with its error; and the note's path. Keep it short: it goes to the caller.
