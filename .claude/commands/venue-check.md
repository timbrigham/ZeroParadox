---
description: Read a destination's own rules on AI-assisted work BEFORE anything is drafted or built for it
---

**ISOLATION REQUIRED: Do not run this inline. Use the Agent tool to spawn a fresh instance with no conversation context.**

# `/venue-check` — does the destination accept AI-assisted work?

**Invoke this when** you are about to draft, build or review anything whose destination is outside
this repository: a pull request, issue or comment on someone else's repository, a forum or chat
post, a mailing-list post, a preprint or submission. Run it FIRST, before any probe,
build or draft. Its verdict decides which pipeline applies; it does not review content.

**Tim's own channels.** The AskUserQuestion option Tim selected, 2026-12-17, label *"Standing:
accepted (Recommended)"*, text *"Your own channels and personal emails keep the full drafting
pipeline; the accuracy check still runs."* **Cold emails** (to academics, researchers
or practitioners) are decided: Tim writes them in his own words, nothing is drafted or rewritten,
and no adversary round runs (Tim, 2026-12-17), so they need no venue check. The following are this
brief's own defaults, not part of Tim's ruling: "own channels" means his own repositories, LinkedIn and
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
  rewrite nothing, and do not run `/adversary-review` on it. A target-reader review at these venues
  reports findings only and supplies no wording (accepted as proposed, Tim, 2026-12-17).
  POLICY-NOT-LOCATED stays in this branch until Tim decides otherwise for that venue.
- In every branch, every text that goes out, whoever wrote it, gets `/accuracy-check` first (see
  that brief).
- Code field: **REFUSED**, do not build the contribution; tell Tim and stop. **NOT-LOCATED**, build
  nothing for that venue until Tim says go: the AskUserQuestion option Tim selected, 2026-12-17,
  label *"Hold until I decide (Recommended)"*, text *"Same as prose: nothing gets built for that
  repo until you say go. One consistent rule."* **DISCLOSE-REQUIRED**, build it only when the stated
  terms (disclosure line, label, tool named) are met in the contribution. **ACCEPTED**, build it.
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

**3. The Lean community.** Its terms differ by surface. The lines below are quoted verbatim as
retrieved on 2026-12-17 (source spelling kept). They are a lead for where to look, never a finding:
re-read the live policy every time, and if what you read disagrees with them, report the
disagreement and quote both; do not resolve it.
- https://mathlib.org/contribute/index.html, section "Use of AI": *"Please do not use an LLM when
  writing comments on Zulip."* ... *"This guideline includes GitHub repositories such as
  leanprover-community/mathlib4. The other repositories in the leanprover-community GitHub
  organization may have their own rules on LLM use, but we strongly recommend that any LLM-generated
  text is clearly marked as such, ideally with a 🤖 emoji appearing before any LLM-generated
  text."* *"PR descriptions are meant for human
  contributors and experts to read, and must also be human-written. As a temporary exception, it is
  allowed to use AI for a section of the PR description that is purely mechnical and trivial (i.e.,
  there is a unique way to do it correctly) --- for example, a list of lemmas renamed in a PR. Any
  other AI-written parts must be put below the `---` (see this document for details) and hidden by
  default (e.g., in a `details` element)."* *"Similarly, issues must be human-written. If you
  include AI-generated content, you must hide it by default (e.g. in a `details` element); the
  human-written part must be understandable on its own."* *"If you use artificial intelligence ...
  you must explain this in the PR description. Explain which tool(s) you used and how you used
  it."* *"If your PR contains a substantial amount of
  LLM-generated code, add the `LLM-generated` label by adding the comment `LLM-generated`."*
- https://raw.githubusercontent.com/leanprover/lean4/master/CONTRIBUTING.md: *"The lean4 repository
  currently accepts pull requests only from the Lean FRO team and a small set of regular
  contributors. Pull requests from anyone else are closed automatically."* *"Any assistance by
  Generative AI contributing to the final PR must be noted in the PR description."* *"PRs authored
  solely by AI are not welcome and may be closed without further comment."*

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

One CODE field: REFUSED, DISCLOSE-REQUIRED (terms), ACCEPTED, or NOT-LOCATED, on the same rules.
REFUSED stops a build; DISCLOSE-REQUIRED builds only when its terms are met; NOT-LOCATED, as for
prose, holds the build until Tim decides (Tim, 2026-12-17).

Then: every governing line quoted verbatim, each with URL and retrieval date; every page NOT READ,
with its error; and the note's path. Keep it short: it goes to the caller.
