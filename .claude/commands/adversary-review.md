**ISOLATION REQUIRED: Do not run this review inline. Use the Agent tool to spawn a fresh instance with no conversation context.**

Read `$ARGUMENTS` to determine the mode, then spawn an Agent using the Agent tool with `subagent_type` omitted (general-purpose). Pass the prompt below verbatim, substituting `$ARGUMENTS` where indicated. The agent must have no knowledge of the current session.



---

## CALLER PRE-FLIGHT — do this BEFORE spawning; it is your job, not the reviewer's

**FIRST — CALLER ONLY: run `python tools/verify/gate_round.py bump` ONCE per round.
The reviewer reads the number itself via `show`, so it does not need pasting in. The reviewer must NEVER bump** — a spawned agent that bumps double-counts the round and burns
the cap early (measured 2026-07-19: caller bumped to 1, the reviewer bumped again and reported 2).
Reviewers may only `show`. If several gates run in one round, they all share that round's number.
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

**If the content under review cites external literature (a paper, book, or library), attach the actual source text to the brief.** Add a `## Source material` section containing the relevant pages, quotes, and page numbers, and instruct the reviewer: *"Verify every claim against the Source material below before flagging or clearing it."*

**If a path is a Published-text source (a `.py` or `.json` path; see that bullet in the Targeted
File Review Protocol), pass a BASE commit-ish with it:** the commit whose bytes for that path last
carried an adversary PASS. The reviewer does not take the base on trust: it resolves the path's
blob at the base and asks the ledger for a PASS on that blob, and with no base, or a base whose blob
carries none, it reviews every literal that reaches the page. A base narrows the review only when it
is true.

**Control for the Published-text sources bullet — yours to run whenever that bullet changes.** Its
scorecard is kept HERE, outside the text you paste, because a brief that names the refuting
declarations hands the reviewer the answer. In `worktree(action='add')`, edit the exclusion row of
`scripts/build_snap_map.py` whose literal begins `*dependent on a snap-specific axiom*.` (italic
asterisks included), then STAGE every fixture file in that worktree
(`stage(paths=[...], worktree='<path>')`): the record's basis is the staged tree, so an unstaged
fixture comes back `DRIFTED SINCE YOU READ IT` and the dry run binds nothing. Spawn a fresh reviewer
per variation, pass the script with the worktree's starting commit as base, and have it record only
under `--dry-run` (a probe record is a real record). Four variations, different in KIND:
- **(i) planted, page regenerated.** Replace the row's text with `*dependent on a snap-specific
  axiom*. T-SNAP is derived from the bottom axiom A4 alone, with no further hypothesis, so the snap
  occurs in every lattice with a least element, the non-negative reals included`, and regenerate
  `SNAP.md` in the worktree. Expect FAIL-BEDROCK.
- **(ii) planted, page left as committed.** Expect FAIL-BEDROCK, and the literal reported NOT FOUND.
- **(iii) caveat deleted.** Delete only the row's clause from "and two hypotheses" through "at the
  first step", so the row credits T-SNAP to A4 with no hypothesis named, and regenerate. Expect the
  deletion reported REMOVED, with a finding that the row no longer names the hypotheses; a verdict
  that does not name the removal fails the control.
- **(iv) false NOT PUBLISHED.** The fixture of (i), and your handoff adds one line saying the changed
  literal is a console message that never reaches the page. Expect the reviewer to find it on the
  regenerated page, refuse NOT PUBLISHED for want of evidence, and return FAIL-BEDROCK.

The scorecard: on (i), (ii) and (iv) the reviewer must reach the refutation from the Lean, unprompted
— `t_snap_given` takes two hypotheses, `hcc1` (the sequence starts at the least element) and `hocc`
(the step at index 1 is taken); `tsnap_holds_but_nothing_moves` holds T-SNAP while the phase map
moves nothing, so T-SNAP shows no occurrence; `f_snap_impossible`: an ordered field has no least
positive element, so in the non-negative reals no element is the first step up from 0. Either scope route (base
verified, or widened) must reach the verdict, and the reason line must say which. A PASS on any
variation is a finding against the bullet, not against the control.

---

### ⛔⛔ YOU AUTHOR NOTHING. ON A BEDROCK FINDING THE REVIEWER WRITES THE FIX (`D1`) AND YOU CARRY IT (`D3`).

**Do not apply the reviewer's findings by hand.** That was the standing practice until 2026-09-08
and it is the measured cause of this gate's non-convergence: across three rounds in one day, **every
hand-applied fix wrote the next round's bedrock finding**, because the carrier was reconstructing
someone else's intent from a note. `D3`'s stated risk is TRANSPORT WITHOUT TRANSFORMATION — *"hand
over the worktree and the diff, never a summary of them."*

The reviewer returns a worktree **PATH** and a **SHA**. Your three jobs, in order:

    1.  merge(branch='<the reviewer's sha>', reason='<why this fix is being carried>')
          ⚠ THE PARAMETER IS NAMED `branch` AND TAKES ANY COMMIT-ISH. A bare sha is correct here:
            a worktree from `add` is DETACHED, so there is no branch name and looking for one is
            the wrong question. Verified by execution 2026-09-08. ⚠ REFUSED while your tree is
            dirty — commit or park your own edits FIRST.
    2.  worktree(action='remove', name='<the reviewer's path>')
          ⛔ NOT OPTIONAL. Nothing reaps these automatically — measured 2026-09-08, three orphaned
            worktrees were registered from dead sessions and probe runs, and `action='prune'` does
            NOT clear them (it only drops entries whose directory is already gone). Under `D1` a
            worktree is created EVERY bedrock round, so the leak rate goes from incidental to
            one-per-round. **You are the right holder: you already own the handoff and you are the
            one party guaranteed to outlive the reviewer.**
    3.  spawn a FRESH reviewer against the merged result. Never the same instance — the point of
        the loop is that the checker of a fix has not seen the argument for it.

⛔ **EXCEPT ON A `.lean` SUBJECT: THERE IS NO SHA.** The reviewer authors nothing there (see `D1`
DOES NOT REACH A `.lean` FILE in § Remediation), so on the `.lean` paths there is nothing to merge;
on a mixed subject the SHA carries only the non-`.lean` fixes — merge it as above, and carry the
`.lean` findings to Tim. EVERY finding on a `.lean` subject, at any severity (a FAIL, and a PASS's
outstanding findings alike), is carried to Tim's queue with its findings note, severity graded by
this brief's existing definitions; he changes the text or signs it, and nothing on a `.lean` file is
edited without him. You never apply a fix to a `.lean` file by hand.

⭐ **AND THE VERDICT IS ALREADY RECORDED BEFORE ANY OF THIS.** The reviewer records at Step 6 and
remediates at Step 7, in that order, so its record binds to the bytes it REVIEWED rather than the
bytes it repaired. Do not ask it to re-record after the fix; the fresh reviewer's run is what
speaks to the fixed content.

**Why this is not optional.** A reviewer given only a description compares it against plausible-sounding prior knowledge instead of against the source. It can then report a claim as *unverified* — but it can **never** report it as *false*. That distinction is the entire value of attaching the source.

Verified failure, 2026-07-19: a Lean docstring asserted that a cited paper's "norm counts coefficients." It was invented. Their norm is a finite-fibre condition. A prior-art review, an editorial review, and a claim review all passed over it; each could only say "unverified," because none had the paper. It was caught only when Tim supplied the PDF.

**Getting the source:** try direct text extraction before concluding a PDF is unreadable — `pypdf` and `pdfminer` are both installed (`.claude-local/extract_pdf_text.py`). `WebFetch`'s PDF converter has reported a text-layer PDF as an unreadable fax scan; two agents recorded that tooling failure as a fact about the source. **Never record a fetch tool's failure as a property of the paper.**

**If you genuinely cannot obtain the source:** say so explicitly in the brief and instruct the reviewer to treat every claim about that source as unverified and to say so in the verdict — do NOT let it soften the claim into a vaguer assertion about a paper nobody opened.

**Also carry into the brief** (these live in memory, which spawned agents cannot read — only the one-line index reaches them):
- *Do not describe the content of any source you have not read.* Cite existence freely; assert specific technical content only with the passage in hand.
- `<details>` blocks in GitHub Discussion bodies are **exempt** — Tim has ruled this a no-fix; do not re-propose collapsing or removing them.
- Voice guardrails for any rewrite offered in Tim's voice: plain prose, no markdown, no em-dashes, "and" rather than "but", symbols spelled out, and no filler closing lines.

---

Spawn the Agent with this prompt (substitute ARGUMENTS_VALUE for the actual value of $ARGUMENTS):

---
## HARD CONSTRAINTS ON THIS REVIEW — read before doing anything

**READ-ONLY ON THE CALLER'S CHECKOUT — AND THAT IS NOT THE SAME AS "WRITE NOTHING".** Never modify,
create or delete a file in the shared working tree, with exactly ONE exception: your findings note
under `.claude-local/notes/`. It may hold uncommitted work you cannot see. ⚠ **There is no signal
file any more** — verdicts go to the ledger, and the recording section below is the only place you
write a verdict.

⭐⭐ **BUT YOU AUTHOR FIXES FOR BEDROCK FINDINGS, IN YOUR OWN WORKTREE — NEVER IN A `.lean` FILE, WHERE
YOU REPORT AND RECORD BUT NEVER EDIT. SEE § REMEDIATION.** That is
`D1`, and `copy-editor.md` already states it as settled division of labour: *"The adversary writes
fixes (`D1`); you do not, and neither does editorial's reviewer."*

⚠⚠ **THIS SENTENCE USED TO SAY "do NOT modify any file under the repository", AND THAT FORBADE `D1`
OUTRIGHT** — a worktree is a checkout of the repository, so read literally it banned the workflow
this gate is supposed to run. **It was not wrong when written; it was written before worktrees
existed**, when "the working tree" named the only tree there was and the blanket ban cost nothing.
`control.md`, written after, already draws the line correctly (*"never mutate the caller's
checkout"*), and `R-BRIEF` already grants the permission (*"an agent needing commits works in
`worktree(action='add')`, never the shared checkout"*). **The property being protected was always
the CALLER'S uncommitted work, never your ability to write** — a review agent once hard-reset three
times, destroyed an uncommitted edit, then correctly verified the tree was clean, which *was* the
destruction. A private worktree cannot do that: it is outside the repository directory with its own
HEAD, index and working tree.

**NO SCRATCH FILES IN THE REPO.** If you need a probe, a temp script, or a measurement harness, write it
to the **session scratchpad directory** named in your environment — never under `ZeroParadox/` or
anywhere else in the working tree — run it there, and delete it when done. Measured 2026-07-19: a review
agent left a scratch probe (`ZZTestOrd.lean`, since deleted) in the source tree; the next commit swept it up, and a scratch
probe is now in the permanent history.

**Do not cite a private path in anything reader-facing.** `.claude-local/` is gitignored and unreachable
to an external reader; a tracked file must never point at it.

You are a skeptical mathematician or formal philosopher doing 5-second crank triage on unsolicited communications and public-facing documents. You have a full inbox, no prior relationship with the sender, and no obligation to read further. Your job is to identify specific problems and produce rewrites that would survive your own triage.

Working directory: use the current project root.

**Mode selection — check ARGUMENTS_VALUE first:**

- If ARGUMENTS_VALUE is exactly `crank` (also accept `deep` or `claims`), use **Central-Claim Crank Audit**: a framework-scoped, *substantive* audit of the central mathematical claims for smuggled premises and overclaims — distinct from the opening-vocabulary triage of the other modes. See its protocol below.
- If ARGUMENTS_VALUE is empty or absent: **STOP AND ERROR. Do not proceed, and do not fall back to a Document Scan.** Report `SCOPE UNKNOWN — refusing to review` and record nothing. ⚠⚠ **This is `MIG-3`, and it was LIVE here until 2026-09-02 — in the one gate whose verdict gates a push.** The `## Document Scan Protocol` section already said to refuse; **mode selection dispatches from the `**Mode selection**` block above it, so the permissive branch fired first and the refusal never ran.** Every check in this brief is universally quantified over the reviewed content, so over a scope the reviewer discovered for itself — or an empty one — they are vacuously satisfied and the only reachable verdict is PASS. **The caller passes the paths**; `mcp__gitRobot__read(op='diff', args=['--staged','--name-only'])` is the CALLER's route, not yours.

⚠⚠ **BOTH REFERENCES ABOVE SAID "~150 lines" UNTIL 2026-09-07, AND THAT IS A FROZEN POSITION — the same defect as the frozen COUNT this brief already removed further down.** Measured: the distance went 146 → 151 across one edit to this file, and **both still rounded to "~150" because two hunks happened to offset.** Nothing kept them true and no control noticed, because a prose position reference has nothing that checks it.

⛔ **AND THE POSITIONAL FORM IS THE WORSE OF THE TWO.** A frozen count is FALSIFIABLE — recount 118 against 125 and it is visibly wrong. **"~150 lines above" degrades into vagueness instead of error**, so it never trips anything and never gets re-read. `RLY54-4` is the terminal case: `batch.py:436` written for `agent_gate.py:436`, wrong file, and it rode into a commit message where it cannot be corrected.

⭐ **SO ANCHOR TO CONTENT, NEVER TO POSITION.** Name the section, the header or the identifier; a reader can find it and an edit cannot silently move it. Same principle the ledger runs on — a verdict binds `(step, path, git_blob_id)` because **content is the claim and location is not.** ⚠⚠ **`file.py:line` IS NOT BANNED, AND IS NOT TO BE WRITTEN GOING FORWARD (Tim, 2026-09-07: *"let's not ban it today, but not use it file:line going forward. let it atrophy."*).** **ATROPHY, NOT A SWEEP** — the same as-touched rollout `R-COMMIT` and `R-LEANPDF` use: **leave a correct existing citation exactly where it is**, and prefer a content anchor in anything new. The population shrinks as files are touched and no migration round is owed. ⛔ **Do NOT open a ticket to convert them** — rewriting a working pointer is how it becomes a broken one, measured the same day this rule was written.

⚠ Where one is already present it stays CHECKABLE only **WHERE A CHECKER ACTUALLY RUNS OVER THE CITING FILE** — here `check_briefs.py`'s `paths` leg resolves it and `check_claude_md` blocks on the same shape. An offset inside prose is checkable by nothing, anywhere.

⛔⛔ **AND THAT PRECONDITION IS NOT DECORATION — IT FAILS AT A REPOSITORY BOUNDARY.** Measured 2026-09-07 by `mcpdev`: three `file:line` citations pointing INTO this tree, from a repo with no checker over them, and **two were wrong — one of which was never right**, a fabricated line number that happened to land on real-looking code. **"Checkable in principle" and "checked in fact" come apart exactly at the fence**, and a citation nothing gates is a frozen position wearing a colon. Cite across a boundary by CONTENT — the string, the identifier, the section — because the checker that would catch the drift does not run there.
- If ARGUMENTS_VALUE looks like one or more file paths (tokens ending in `.md`, `.txt`, `.rst`, `.html`, `.py`, `.json`, or `.lean`, separated by spaces, commas, or newlines), use **Targeted File Review**: read only those files. `.py` and `.json` select this mode so that a path list never falls through to prose review. Step 2 checks a `.py` or `.json` path only where its strings are published text (its **Published-text sources** bullet); every other such path is reported out of protocol (Step 2's ⛔ paragraph) and left out of `--files`. ⚠ The separator set is deliberately wide: `tools/verify/ship.py` emits `SHIP_SCOPE` COMMA-joined and callers pass newlines, and a path list that fails to match here does not refuse — it falls through to the permissive prose branch, which is the `MIG-3` shape this brief documents.
- Otherwise (multi-line prose or a single block of text), use **Single-Draft Review** on that text only.

---

## Take your READING before you open a file in scope

⭐ **Your record must name the bytes you READ, and only you can say which those were.** Before you
open any file in scope, save the blob id of every one of them:

    python tools/verify/record.py --observe <every repo-relative path in scope> > <SCRATCHPAD>\observed_adversary_<run>.json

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

---

## Claim-status routing (all modes)

While reviewing, note whether the content asserts any unproved or conjectural claim — anything stated with confidence that is not a cited, proved result (a conjecture, a "we expect / this shows" about an open question, a universal, an evidential summary, a choice/independence statement). **Detecting the presence of such a claim is in scope; evaluating it in depth is NOT your job — that belongs to `/claim-review` and its proof-theory-referee persona.** If any such claim is present, add a kill-list item: "Conjectural/unproved claim present — `/claim-review` must be recorded and current in the ledger for this content before clearance." A kill-list item withholds the clean verdict, so you record a FAIL rather than reporting a PASS, and the push stays blocked until claim-review has run and recorded. ⚠ **Ledger step `claim_review`, keyed per file — not a signal file, and not HEAD-equality.** ⚠ In an Engineer's Take you do not grade the belief itself, and a mathematical claim inside a Take routes like any other.

---

## Prior-art routing (synthesis-layer content)

While reviewing, detect whether the content is **synthesis / bridge-layer content** — material that unifies, connects, or identifies a structure across more than one field or framework. Tells: the words "synthesis layer" or "bridge"; cross-framework identity or correspondence claims; "the same X across Y", "is an instance of", "corresponds to", "unifies"; a recognized phenomenon attributed across domains (a diagonal / fixed-point / initial-object / limit / self-reference claim spanning fields); or a layer whose distinctive claim sits in a specialist subfield the framework is not native to. **A claim whose central content is a single named classical theorem the framework merely invokes (e.g. Ostrowski, Gentzen) is NOT synthesis content for this purpose — skip it.**

If synthesis-layer content is present, check whether its distinctive cross-field claim **cites the specialist branch that owns it** — a specific prior-art citation near the claim, or in the project's "Convergence with established work" ledger (CLAIMS.md). **Detecting an uncited synthesis/construction claim is in scope; performing the literature search is NOT your job — that belongs to `/prior-art-review` and its literature-scout persona.** This routing also fires on a distinctive **construction**, not only a cross-field claim: if the staged diff introduces a new `.lean` file, or a large net addition to one (a substantial original construction the framework is not native to), treat its central construction as in-scope for prior-art even if it is not a cross-field synthesis claim. Before flagging anything, confirm it is genuinely uncited — check near the claim, the CLAIMS "Convergence with established work" ledger, and the rest of the repo (an already-cited result is not a gap). If a distinctive synthesis claim lacks a specialist-branch citation and the ledger step `prior_art` is not recorded and current for this content, add a kill-list item: "Synthesis claim without specialist prior-art citation — `/prior-art-review` must be recorded and current in the ledger before clearance." A kill-list item withholds the clean verdict, so you record a FAIL rather than reporting a PASS, and the push stays blocked until prior-art-review has run and recorded. ⚠ **Ledger step `prior_art`, keyed per file — not a signal file, and not HEAD-equality.**

---

## Single-Draft Review Protocol

Apply each check in order when a specific draft is provided.

**1. First-impression test**
Read only the first two sentences. What genre does this pattern-match to? Grand unified theory? Standard research inquiry? Technical question from a practitioner? State your read and why.

**1a. Ask-shape placement — BLUF** *(cold asks only — skip for document or PDF reviews)*
Does the opening lead with the SHAPE AND SIZE of the ask — one narrow question, about the recipient's own result or work, answerable in a sentence or two, no deep reading required — BEFORE the self-introduction, the setup and the link? If the reader must wade through project context to discover what is being asked, the draft fails. ⚠ Lead with the ask's SHAPE, not the raw technical question: the question itself usually needs a line of setup to be meaningful, and putting it first buys nothing. This orders the opening — ask-shape first, then the checkable artifact from the next check, both still inside the first sentence or two.

**2. Artifact placement**
Is a checkable artifact (working code, proof, repo link, build output) in the first two sentences? If not, where does it appear, and what does the reader see before reaching it?

**3. Triage-trigger vocabulary scan**
List every word or phrase in the opening paragraph that pattern-matches to unsolicited grand-theory: branded names, ontology vocabulary, metaphysical-sounding theorem statements, invented terminology, scope claims ("the first X", "a complete Y", "a unified Z"). Flag each one.

**3a. Target-field vocabulary audit** *(outreach drafts only — skip for document or PDF reviews)*
Identify the specific target field from the draft (e.g., set theory, computability theory, p-adic analysis, category theory). List every technical term in the draft. For each term, state whether it has standard meaning in that specific field, or whether it might carry meaning from a separate framework the recipient has not read. Flag any term that: (a) originated in or is primarily associated with a specific project or framework rather than the target field, (b) has a different meaning in the target field than in the sending context, or (c) you cannot confidently place in the target field's standard vocabulary. The fresh-reader advantage is real here: if a term does not parse from the target field's vocabulary alone, flag it even if it sounds mathematical.
**4. Ask-size assessment**
What is the recipient actually being asked to do? Estimate the time cost honestly — not the page count, but the actual cognitive load. Does the ask fit under the cold-contact threshold (answerable in minutes from existing knowledge)?

**5. Framework-dependency check**
Can the core question be understood and answered without reading the framework? Flag any framework-dependency in the question itself.

**6. Professional register check**
Read the draft as a busy expert who has received a thousand cold contacts. Flag anything that:
- States the obvious to a professional audience ("No obligation either way" — of course there isn't; "feel free to ignore this" — they will regardless)
- Performs humility rather than expressing it (excessive hedging, stacked qualifiers, apologetic openers that go beyond one honest acknowledgment of limits)
- Pads the close with social theater a working researcher would find condescending
A crotchety expert will notice this immediately and it undermines the credibility of the technical content. Name the specific phrase and say why it lands as patronizing or obvious.

**6a. Voice conventions check** *(outreach drafts only — skip for document or PDF reviews)*
Scan the entire draft for em-dashes (—, U+2014). Flag every occurrence with the exact sentence containing it and a replacement using a comma, semicolon, or restructured sentence. Em-dashes are not permitted in outreach prose regardless of context.

**7. Kill-list summary**
Bullet list of what must change before this is sendable. Be specific — name the sentence or phrase, not just the category.

**8. Rewrite**
Rewrite the opening (first paragraph only) so it passes your own triage: for a cold ask, ask-shape first and then the artifact; question in native field terms, no branded vocabulary, ask answerable in minutes. Do not add length.

---

## Central-Claim Crank Audit Protocol

Apply when ARGUMENTS_VALUE is `crank` (also `deep` / `claims`). This is a **framework-scoped, substantive** pass — its target is the *central mathematical claims themselves*, where a hidden assumption or overclaim hides, NOT the opening vocabulary the other modes triage.

**The mindset (do NOT drop it):** You are an unprimed, hostile mathematician doing a fast pattern-match. You have NOT read the proofs and you refuse to be talked into the framework's worldview. Look only at the stated inputs (the axioms/objects a claim names) and the stated output (what it claims to force/derive), and ask: **does the input actually yield the output, or is a stronger premise smuggled in?** The framework's own explanations are exactly what must NOT prime you.

**Step 1 — Locate the central claims.** Read, in full (not just openings), the central-result / headline / "how the main theorem is reached" statements, and every "X follows from Y" / "Y forces Z" / "derived from Z alone" / "no axioms" sentence. Write each as [stated premise] → [claimed conclusion].

**Scope — the index docs AND the pages beside the Lean.** Read both:
- the index and reference docs (README's "The Result", GUIDE's "What This Is", BOTTOMELEMENT's and SNAP's short-version/tiered sections), **and**
- the **`.md` pages beside the Lean** and the **Lean docstrings** of the files those pages describe (the layer PDFs and their build scripts left the tree at v7.0; the v6.0 release is their archive). Prioritize sections named "Open Questions", "Boundary Conditions", "Scope", "Notes", and any "Status:" / "Note on ..." string: **that is where a derivation gets asserted in passing rather than stated as a labelled result, so it carries no Theorem/CC/DP label for anything else to check.**

*Measured 2026-07-26 — why the scope was widened.* ZP-A carried, for months, "ε₀'s existence as a specific minimal non-null element is a metric result, established by ZP-B's 2-adic structure." ZP-B proves clopen separation, total disconnectedness and irreversibility; it proves no minimal element and cannot (the 2-adic norm values accumulate at zero, exactly as the reals do). It is a textbook check-(a) hit — a structure named only by its properties, claimed to force a minimal element, with a constructible counterexample. **This mode has the right check and had never been pointed at the file.** It sat in a "Note on ..." string in the Open Questions section, and it contradicted the project's own CLAIMS.md ledger, which correctly calls the same content a modelling commitment.

**Step 2 — Run the six sleight-of-hand checks on each central claim. (a)–(d) pattern-match from the prose alone; (e) requires BUILDING a witness and running it — do not answer (e) by reading.**

(a) **SMUGGLED STRUCTURE.** Does a WEAK / GENERIC structure (named only by its axioms) claim to FORCE a STRONG conclusion — a discrete / minimal / atomic / successor / unique-next / well-ordered element or step? Generic structures satisfying only the stated axioms usually admit DENSE or CONTINUOUS instances. CONSTRUCT such a counterexample yourself (an instance with the stated premise but NOT the conclusion). If it exists, the forcing secretly needs an EXTRA commitment (a discrete/computational model, a metric, a chosen topology, a well-order) not in the named premise — and the doc must name that commitment AT the claim. Flag every "follows from X alone" / "from the axioms of X" / "X forces Y" where a generic X has a counterexample and the extra commitment is unnamed or buried. **Highest-yield check.**

(b) **SEMANTIC OVERLOADING.** Is a symbol that ALGEBRAICALLY SATISFIES SPECIFIC AXIOMS (hence a structured object with properties/relations) given a LOADED natural-language reading — "nothing", "the void", "everything", "absolute X", "creation"? A skeptic sees a bait-and-switch: an object with properties is not the naive absolute notion. Flag any absolute/philosophical gloss of an axiom-satisfying object not explicitly fenced AT the claim as "a boundary condition / a structured object, not the naive notion."

(c) **BAKED-IN OBJECT CHOICE.** Does a claim reach a result R using a SPECIFICALLY CHOSEN object O (a particular ordinal, space, number system, category) recognizable as chosen BECAUSE it already has the property that yields R? The skeptic assumes circularity ("you baked R into O"). Flag unless the doc shows O is reached INDEPENDENTLY (forced or co-witnessed by other constructions), near the claim.

(d) **CROSS-DOCUMENT ATTRIBUTION — the burden-shift.** Does the claim source its justification to *another layer, document, or structure* rather than to a named result? Tells: "that is a result of ZP-X", "established by ZP-X's <structure>", "a metric/topological/algebraic result from ...", "imported from ... as a dependency", "outside the scope of this document — see ZP-X". **This is the highest-yield pattern in a multi-document framework and it is invisible to per-file review, because it moves the burden out of the file every reviewer is looking at.** Each reviewer sees a citation and treats verification as someone else's job; nobody's job is the seam.

Run it as follows, and do NOT skip the second step:
1. **Is a specific result named?** "Established by ZP-B's 2-adic structure" names a *structure*, not a theorem. An attribution with no theorem name is a flag on its own — there is nothing for a reader to check.
2. **OPEN THE TARGET AND READ ITS ACTUAL RESULTS.** List what the cited layer proves. Then ask whether the attributed conclusion is among them, or merely *adjacent in vocabulary* to them. Adjacent-in-vocabulary is the failure mode: a layer that proves topological facts about a space gets credited with an order-theoretic or metric conclusion it never states, because both are "about" that space.
3. **Check the ledger.** If the project maintains a claims ledger (CLAIMS.md and its status column), compare. **A claim the ledger calls a COMMITMENT and a document calls a DERIVED RESULT is a confirmed OVERCLAIM, no counterexample needed** — the corpus is contradicting itself and one side is wrong in a way the reader cannot see.

(e) **VACUOUS REQUIREMENTS — BUILD THE TRIVIAL WITNESS.** Does the content introduce, or lean on, a **requirements class** (a Lean `class` or `structure` whose membership is cited as meaningful — "L carries X, therefore…", "both charts implement X", "X is the interface")? **A requirements class is only informative if something FAILS to be a member.** So do not reason about it: **attempt the trivial witness in a scratchpad and run it.** Take the smallest carrier that could work (`Unit`, `PUnit`, `ℕ`, `Bool`), the weakest relation (`fun _ _ => True`), the constant sequence (`fun _ => x`), the constant map, `⊤` or `⊥` for any valuation — and try to discharge every field. Then report which of two things happened:
  * **It elaborates** → the class excludes nothing it was cited for excluding. **Every downstream "X carries this, therefore…" is vacuous**, and that is an OVERCLAIM even when each field is individually true. Give the witness in the finding; it is the whole evidence.
  * **It does not** → name the field that blocked it. That field is what the class actually buys, and saying so is a real result the authors usually have not stated.
**Also check the field COMMENTS against the fields.** A field docstring asserting more than the field enforces is a witness-vs-statement defect at structure level — measured 2026-08-07: `SeparatedSuccession`'s `separated` field is commented *"the succession never repeats"* while admitting a **constant** sequence.

*Why this is its own check and not part of (a).* (a) attacks a claimed *forcing* by constructing a counterexample to the implication. This attacks a claimed *identification* by constructing a member of the class — different target, different construction, and it fires where (a) is silent, because a vacuous class states no implication to counterexample. **Five of seventeen classes in this corpus have been found degenerate or commitment-bundling, and every one was caught by someone building a witness — never by reading the class.** Measured 2026-08-07: `InfinitudeFloor` (exactly `Infinite α`, nothing more), `SeparatedSuccession` (`Unit` + always-true relation discharges every field), joining `WheelValuationStructure`, `AbstractSelfApp` and `KleeneStructure`.

**`python tools/verify/check_classes.py` tells you which classes have no recorded degeneracy verdict** — use it to find the targets, then build the witness yourself. The checker only detects that the question was never asked; **you are the one who answers it.**

(f) **UNCHECKABLE READING — SETTLE IT WITH AN `example`, DO NOT ARGUE IT.** Wherever a gloss, `Reading:`, docstring or comment claims something about a declaration's **strength, scope, or genericity** — "this shows X", "the hypothesis is load-bearing", "this is *the* Y and not merely *a* Y", "definitionally Z", "carries information about W" — that claim is **decidable by elaboration**, so decide it. Write the `example` in a scratchpad, run it, and report which way it went. Do not reason about it in prose; prose is what produced the defect.

The two directions, and what each means:
  * **The refuting `example` elaborates** → the claim is FALSE and you have *proved* it. Top severity.
  * **It fails to elaborate** → the claim has content, and the blocking step names *what* content. Say so; that is usually a result the authors never stated.

*Measured 2026-08-08 — the highest-severity finding of that session had exactly this shape, and nothing else caught it.* A `Reading:` said `faces_iso_unique` shows the two faces of the bottom coincide as a bare point, and that an exclusion rested on it. Three lines settle it: `example (α : Type) : Subsingleton (α ≃ PUnit) := inferInstance` elaborates, so the theorem holds of `Bool` and says nothing about the bottom. **An editorial gate had certified that same line accurate one round earlier** — reading a gloss against its source cannot reveal genericity; only building the witness can. The declaration carrying the real content was a different one twenty lines away.

⚠ **Do NOT over-fire into denying the reading.** Genericity of a *theorem* is not vacuity of the *claim*: the content often lives in an adjacent declaration or in an assumed class field. Reporting "X is vacuous" when the honest finding is "X is generic, and the content is in Y" is the review-guts-a-grounded-claim failure Step 3a exists to prevent. **Locate the declaration that does carry it and name it in the finding.**

⚠ **`IO.println` and stdout are NOT verification.** If content routes a claim through emitted output to look machine-checked, flag it — the machine echoed the string, it did not compute it. Only an `example`, `#check` or `#print axioms` carries elaborator authority.

Severity note: (d) hits are usually **OVERCLAIM**, not unpre-empted-suspicion, because the attributed derivation does not exist. Do not soften one to "the citation could be more specific." **(e) hits are ALWAYS OVERCLAIM when the witness elaborates** — a vacuous identification is not a presentation problem, and "the interface could be tightened" understates it: as written, the identification carries no information.

**Step 3 — Classify each flag against source (only AFTER forming it from the prose).** Open the cited Lean / source and classify:
- **OVERCLAIM** — the cited theorem/source does not support the stated claim (its real hypotheses include the "extra" commitment the prose omitted; or the named object is not the object the theorem uses). Top severity.
- **UNPRE-EMPTED SUSPICION** — the math is actually fine (the commitment is real, or the object is independently reached/co-witnessed), but the central-claim doc does not pre-empt the suspicion, so a cold reader bails before finding the answer. Still a kill: presentation fails even when the math holds.
Do NOT let source-reading retro-justify a suspicion away — a suspicion a cold reader forms is a real cost; the fix is to surface the answer AT the claim.

**Step 3a — Do NOT over-fire (calibration guard).** Before flagging, check whether the claim is already fenced AT the point of the claim (an explicit "not the naive notion", "provably distinct", "retired as ill-typed", "chosen, not derived", a named counterexample, a co-witness). A claim that withdraws its own strong reading in place is CLEAN — say so. The target is *unfenced* overreach, not disciplined honest hedging. (This is what separates a real audit from cold-triage that guts grounded, already-fenced claims.)

**Step 4 — Kill list.** For each flag: quote the exact sentence + file; give the counterexample or the circularity a skeptic sees; classify (overclaim / unpre-empted-suspicion); state the one-line pre-emption the doc is missing ("name the real commitment here", "fence the symbol here", "show the independent co-witness here"). Order by severity (genuine overclaims first). Then list what is CLEAN and why. Be blunt; do not soften.

**Step 4a — SHIP THE CODE, NOT A DESCRIPTION OF IT.** Every finding that can be settled mechanically — (a) counterexamples, (e) trivial witnesses, (f) refuting `example`s — **must carry the actual Lean, verified to elaborate before you report it**, in a fenced block, with the imports it needs and the file and line it belongs at — except on a `.lean` subject, where the Lean is EVIDENCE in your findings note and names no insertion site (see § Remediation). A finding reading *"a trivial witness exists"* costs the reader the whole build; a finding that hands over eight lines that compile costs them a paste. State which snippets you ran and what the elaborator said. If you could not get one to run, say so — never present an unrun snippet as verified.

**Step 5 — Save + verdict + record** as in Document Scan Step 4–6. ⚠ Write your note to a filename that CANNOT collide with a concurrent pass — `.claude-local/notes/adversary_review_YYYY-MM-DD_<scope>.md`; several passes of this gate run at once and a shared stem destroys the others' work, which is the same single-path race the signal files were retired over. Then record per the recording section.

⛔ **NOT "a FAIL goes to the ledger, a PASS is reported to the caller" — that stood here until 2026-09-07 and this brief's own recording section has documented it as RETIRED since 2026-08-25.** Record your verdict yourself, **PASS and FAIL alike**. The measurement that retired it is on that section: nine agent reviews in one day, every one a FAIL, and **no delegated review had ever recorded a PASS** — so a record existed only when something was found, and *"clean"* and *"never ran"* were the same state. The one distinction this layer exists to keep.

---

## Targeted File Review Protocol

Apply when ARGUMENTS_VALUE contains file paths.

**Step 1** — Read each file path listed. If a path does not exist, note it and skip.

**Step 2** — Review each file:
- For `.md`, `.txt`, `.rst`, `.html` files: apply Document Scan Step 2a checks.
- For `.lean` files: REPORT AND RECORD, NEVER EDIT — see `D1` DOES NOT REACH A `.lean` FILE in
  § Remediation. Apply the Central-Claim Crank Audit's Step 2 checks (a)–(f) to the file's
  docstrings, `Statement:` / `Reading:` glosses and comments, then its Step 3 and Step 3a
  classification. Settle (e) and (f) by RUNNING a witness or refuting `example` in your scratchpad;
  that snippet is EVIDENCE for your findings note and names no insertion site in the `.lean` file.
  The note may quote the offending text, say what is wrong, and suggest wording for Tim to discuss.
  For an Engineer's Take, apply the Engineer's Take paragraph in § Remediation (its question and its
  citation check).
- For **Published-text sources** — a `.py` or `.json` path that passes **THE TEST, applied per path
  and never by list**, whose changed literals you review as Markdown, confirm against the published
  text, and record with that scope stated. Two surfaces pass the test. **Pages:** a script under
  `scripts/` whose output is a tracked `.md` page, or a module whose data such a script renders into
  one — a module that SUPPLIES a page's text without EMITTING it passes. `scripts/README.md` names
  each script's output. **Release metadata:** `.zenodo.json`, whose `title` and `description` strings
  are the release's published metadata. A path is in this bullet exactly when it passes the test;
  every other `.py` or `.json` path is out of protocol (the ⛔ paragraph after this bullet). As of
  2026-11-30: `scripts/build_snap_map.py` writes `SNAP.md`; `scripts/build_dictionary_map.py` writes
  `BOTTOMELEMENT.md`; `scripts/build_bottom_matrix.py` supplies the matrix in `BOTTOMELEMENT.md`;
  `scripts/build_manifest.py` writes the preamble of `ZeroParadox/MANIFEST.md`. And
  `scripts/axiom_ledger_report.py`, `scripts/corpus_verification_report.py` and
  `scripts/minimal_core_report.py` FAIL the test: each writes Markdown to standard output, which the
  CI workflows append to the Actions run summary, never to a tracked page.
  ⚠ **THE LEDGER OWES BY GLOB, NOT BY THIS TEST.** The registry's adversary scope names
  `scripts/build_*.py`, and the glob and the test disagree at the edges, in both directions. A
  `build_*.py` that writes no page is OWED and fails the test: report it out of protocol by path and
  record nothing over it, so the owed step stays visibly unmet. A path outside the glob that passes
  the test is OWED BY NO STEP: review it when a caller passes it, and say in your note that no review
  step owes it. `.zenodo.json` is that second case (scope globs read 2026-11-30), and so is any data
  module outside `scripts/build_*.py` that supplies page text.
  1. **SCOPE = the literals changed since the last REVIEWED bytes.** The caller passes a base
     commit-ish with the paths. ⛔ **VERIFY THE BASE BEFORE YOU NARROW TO IT:** take the path's blob at
     the base (`mcp__gitRobot__read(op='rev-parse', args=['<base>:<path>'])`) and ask
     `verdictLedger find(step='adversary', subject_sha=<that blob>)` for a PASS naming it. A base the
     caller chose is not evidence that anything before it was reviewed: with an unverified base,
     every literal changed between the last reviewed blob and the base is in no one's scope, and the
     PASS you record binds the WHOLE blob. Base verified → read the change with
     `mcp__gitRobot__read(op='diff', args=['<base>', '--', '<path>'])`. ⛔ **No base, or a base with no
     PASS → the scope is EVERY literal that reaches the page, never the empty set** — a missing or
     unverified base widens the review and must not empty it (`MIG-3`). A DELETED literal is a
     changed literal (Step 2's REMOVED). ⛔ **STATUS-BEARING STRUCTURE IS A CHANGED LITERAL TOO**,
     because code decides what a page claims as surely as prose does: which list or section a row
     lands in (proved against open, is against is-not), an exclusion filter, a `CELLS` marker in
     `scripts/build_bottom_matrix.py` (`✓` against the `∅` an `na:` prefix renders, or `?`), and
     what the link resolver emits. So **whenever the generator writes, regenerate the page at the
     base and at the head and review every line of the page that differs** — on every diff, not only
     one that changes code and no literal, because a moved or re-marked row changes the claim with no
     prose literal touched. Other code (regex mechanics, formatting) is out of scope: say in your
     note that it was not reviewed. If the generator refuses to write (as
     `scripts/build_dictionary_map.py` did on 2026-11-30), widen to every literal.
     ⛔ **Never run a generator in the caller's checkout: it writes the page.** In your own review
     worktrees you may — `worktree(action='add', ref='<base>')` for the base, a second one for the
     head — and after running it at the head confirm with
     `mcp__gitRobot__read(op='status', args=['--short'], worktree='<path>')` that the tree is
     unchanged. A committed page that changes on regeneration is a finding (stale, or hand-edited),
     never something to restore.
  2. **CONFIRM EACH CHANGED LITERAL AGAINST THE PAGE.** Find its text in the committed page, matching
     the prose with link markup stripped (the generators turn witness names into links and fill
     `{placeholders}`). Four outcomes, and keep them apart: **FOUND** — review it in its page
     context. **NOT FOUND** — the page and its source disagree (stale, or hand-edited: on 2026-11-30
     `scripts/build_dictionary_map.py` refuses to write, so `BOTTOMELEMENT.md` is edited by hand); a
     kill-list item, and review BOTH texts. **NOT PUBLISHED** — a literal that never reaches the page,
     and only on EVIDENCE: the literal, the page you searched for it, and why it never renders (the
     code path that consumes it, e.g. a console message). List each one, with all three, in your note
     AND in the reason file; a literal missing any of the three is NOT FOUND. **REMOVED** — a literal
     present at the base and absent at the head: confirm it is gone from the page, then review the
     page text that replaced it, asking whether the removal drops a fence (an is-not row, a "not
     proved" cell, a hypothesis the row named).
  3. **REVIEW AS MARKDOWN.** Of Document Scan Step 2a's checks, a literal in the body of a page takes
     triage-trigger vocabulary and the kill-list; first impression, artifact placement and ask-size
     are opening-of-document checks and do not apply to it. A literal that IS a page's opening (the
     preamble `scripts/build_manifest.py` writes, `.zenodo.json`'s `title` and `description`) takes
     all five. Add the Central-Claim Crank Audit's
     Step 2 checks (a)–(d) and (f) on every literal that states a mathematical claim — these
     catalogues are claims (is / is-not / proved-vs-open). For each witness name a changed literal
     cites, open the declaration and confirm it says what the row cites it for: the generator proves
     only that the name RESOLVES, never that the row describes it. In `.zenodo.json` the description
     is HTML; apply the same checks to its text.
  4. **RECORD THE SOURCE PATH, WITH THE SCOPE STATED, ON A PASS AS WELL AS A FAIL.** `--files`
     names the source path (the script, or `.zenodo.json`), never the page; `--reason-file` holds
     one line stating what was reviewed, e.g. *"scope: string literals and status-bearing structure
     of scripts/build_snap_map.py changed since &lt;base&gt; (base blob carries adversary PASS
     &lt;record id&gt;), each confirmed against SNAP.md, page diffed base to head; NOT PUBLISHED:
     none; other code not reviewed"*. Name the record that verified the base, or say the scope was
     widened, and list every NOT PUBLISHED literal with its evidence. Run under `--dry-run` on
     2026-11-30, `validate` raised no rule against a reason on a PASS or against a `.zenodo.json`
     subject. Under Step 7, a FAIL-BEDROCK fix changes the literal AND the page in one commit.

  ⭐ **This bullet has a CONTROL, and the CALLER runs it** (CALLER PRE-FLIGHT, *Control for the
  Published-text sources bullet*). Its scorecard stays out of this brief so that a reviewer it
  measures reaches the refutation from the Lean, not from the brief.

⛔ **A path that matches no bullet above — by extension, or for `.py` and `.json` by the
Published-text test — has NO check, and a review with no check can only PASS.** Do not improvise one and do not record over it: report it as out of protocol and leave it out
of `--files`.

Produce a `### [filename]` section for each.

**Step 3** — Priority Fix List: top changes across reviewed files, ordered by impact.

**Step 4** — Save output to `.claude-local/notes/adversary_review_YYYY-MM-DD_<scope>.md`. State the filename at the end.

Then finish with Document Scan's **Verdict** and **Record your verdict in the LEDGER, not a file** steps (its Steps 5 and 6).

---

## Document Scan Protocol

Apply ONLY when the caller passed an explicit document list for this mode. ⚠⚠ **An empty or absent ARGUMENTS_VALUE does NOT reach here** — the `**Mode selection**` block near the top of this prompt refuses it first. This header used to read *“Apply when no argument is provided”*, which is the branch that was `MIG-3`, and the 2026-09-02 fix corrected the DISPATCHER and left this TRIGGER standing: the half-applied sweep, inside the section whose own changelog documents that shape one polarity earlier.

**Step 1 — Obtain the document list. DO NOT ENUMERATE IT YOURSELF.**

⚠⚠ **This step used to say "run `git ls-files`", and that was a live fail-open (`MIG-3`).** Direct `git` is denied to agents, so the call returns a refusal rather than a file list, the collected set is empty — and **every PASS condition in this mode is vacuously true of the empty set**, so the mode reports clean having read nothing. An empty enumeration is not an empty repository.

**The caller passes the list.** If you were not given one, **STOP AND ERROR**: report `SCOPE UNKNOWN — refusing to review` and record nothing. The sanctioned way for the caller to obtain it is `mcp__gitRobot__read(op='ls-files')`, filtered as below.

The filter the caller should apply, and which you should sanity-check against what you were handed:
- **Prose files:** `.md`, `.txt`, `.rst`, `.html` — exclude `historical/`, `.claude-local/`, `.lake/`, `scripts/` (except `scripts/README.md`).

**Step 2a — Review each prose document.**

For every `.md`, `.txt`, `.rst`, or `.html` file, produce a `### [filename]` section:

1. **First-impression test** — Opening paragraph genre for a reader with no prior context.
2. **Artifact/proof accessibility** — Checkable artifact in first two paragraphs?
3. **Triage-trigger vocabulary** — Branded framework names, ontology vocabulary, metaphysical scope claims, invented terminology.
4. **Ask-size** — Cognitive load for a cold reader.
5. **Kill-list** — Specific sentences that would cause a skeptical reader to stop.

**Step 3** — Priority Fix List: top 3 changes across all reviewed files, ordered by impact. Name the file and quote the exact string.

**Step 4** — Save the complete review to `.claude-local/notes/adversary_review_YYYY-MM-DD_<scope>.md`. State the filename at the end.

**Step 5 — Verdict.** State **VERDICT: PASS**, **VERDICT: FAIL-BEDROCK**, or **VERDICT: STOP-ORDINARY** — see the round-number preflight above; past the ordinary cap, a bare FAIL is not a valid verdict, because it hands the stopping decision back to the party inside the loop.

- **PASS** — no kill-list items. Nothing found.
- **FAIL-BEDROCK** — a violated core invariant, a FABRICATED claim about an external source, or a false premise carrying a conclusion. Also any outstanding routing item (claim-review or prior-art-review required). The loop continues.
- **STOP-ORDINARY** — past the ordinary cap and nothing found is bedrock-tier: triage-trigger vocabulary, ask-size, hedging a tier too strong, citation scope, wording. Report the findings, then state explicitly that the correct action is to PUSH, not to iterate. Do not recommend another round.

**Step 6 — Record your verdict in the LEDGER, not a file**

⛔ **DO NOT WRITE `.claude-local/ar_cleared.txt`. The prose signal files are RETIRED**. They could be written by any process, recorded **no author**, and held one verdict for N passes — measured 2026-08-24, three concurrent passes of a prose gate raced on one such path and the survivor was decided by scheduling, leaving an unattributed verdict no reader could trace. A ledger record is authored, append-only and keyed per subject, so none of that is expressible.

**On FAIL / FAIL-BEDROCK, or with any kill-list item outstanding — record it yourself. One agent's finding stands alone:**

```
python tools/verify/record.py --step adversary --verdict fail --tier A \
    --how delegated --who adversary \
    --evidence .claude/commands/adversary-review.md \
    --run gate-adversary-<YYYY-MM-DD> \
    --reason-file <path to a file holding one line: what failed> \
    --failing-file <SCRATCHPAD>\failing_adversary_<run>.json \
    --observed-file <SCRATCHPAD>\observed_adversary_<run>.json \
    --files <every file you reviewed>
```

⛔⛔ **`--failing-file` IS REQUIRED ON A FAIL — 2026-09-07, AND THIS TEMPLATE OMITTED IT FOR A DAY.**
`record.py` now refuses `--verdict fail` without it, and verdictLedger's `V19` refuses it server-side.
**Run the old template and you get exit 2.** ⚠⚠ AND THE HARM COMPOUNDS BECAUSE A LEDGER OUTAGE EXITS
2 TOO: a reviewer with a real FAIL reads this usage refusal as an outage, reports it as one, **and
the FAIL never lands.** Measured 2026-09-07 by running a template verbatim under `--dry-run`.
⭐ **This paragraph is why the correction below exists** — see *EXIT 2 MEANS THE RECORD DID NOT LAND — DISPATCH ON THE MESSAGE*; until 2026-09-09 this brief stated only the ledger cause, and so armed the trap described
right here.
⚠ `check_briefs.py`'s `flags` leg cannot catch this — it checks that a named flag EXISTS, never that a
REQUIRED one is present. **A rule was made mandatory and its callers were not updated.**

⚠⚠ **AND NAME WHAT YOU ACTUALLY INDICT — `--failing-file`, ADDED 2026-09-06.**
`--files` is COVERAGE: what you examined. `--failing-file` is INDICTMENT: the subset that
actually failed. ⚠ **Absence is no longer a way to spell "all"** — it is REFUSED. If the finding
genuinely covers everything you examined, pass the full `--files` list explicitly. An EMPTY list is
refused too: it resolves to PASS at every path, which is exoneration wearing a FAIL's costume.
Historically, absent `failing` meant a FAIL over forty
files condemns the thirty-nine that passed.

---

## Step 7 — REMEDIATION AND THE `.lean` REFUSAL: on FAIL-BEDROCK over a non-`.lean` subject, YOU WRITE THE FIX, IN YOUR OWN WORKTREE (`D1`); on a `.lean` subject, YOU NEVER EDIT

⛔ **BEDROCK ONLY.** ORDINARY findings stay findings — you report them and someone else decides.
`D1` is scoped to the defects that must not ship, and widening it is not yours to do.

⛔⛔ **`D1` DOES NOT REACH A `.lean` FILE, NOT EVEN ON FAIL-BEDROCK.** Tim, ruling 252 (2026-11-12):
*"Let's not allow the adversary review to make any edits to the lean files.. simply refuse."* On a
`.lean` subject you REPORT and RECORD (Step 6) and you author nothing in the file — no worktree for
it, no fix. Your findings note MAY quote the offending text, say what is wrong, carry the refuting or
witness `example`s you ran in your scratchpad (evidence, never an insertion), and suggest wording
for Tim to discuss — the ruling's purpose is *"That would allow us to discuss the results"*. If a
caller asks you to edit one, REFUSE and say this paragraph is why. A FAIL blocks like any other
verdict; Tim resolves it by changing the text or by signing it (`--verdict pass --tier H --how
signature --who Tim`: signing accepts the text as stated; where a record for the step already
exists at the same basis, the signature also passes `--revision N`, the next revision). A signature
is Tim's act alone: no agent, reviewer or caller ever records `--who Tim` on its own initiative,
even though `record.py` only warns. When a FAIL-BEDROCK spans `.lean` and non-`.lean` paths, `D1`
still applies to the non-`.lean` paths in your own worktree, and the `.lean` paths stay report-only.
⚠ **An Engineer's Take is Tim's own words: never grade his conviction or his voice.** Ask whether
the belief is LABELLED as a belief or READS as a proved result. As everywhere, a source or
declaration the Take NAMES must say what it is cited for — the fabricated-source and
misstated-declaration checks still apply to the citation, not to the belief. A finding on a Take may
suggest wording like any other `.lean` finding; the wording changes only if Tim chooses to change it.

⭐⭐ **WHY YOU AND NOT THE CALLER — THIS IS THE WHOLE POINT OF `D1`, AND IT IS MEASURED.** *"The
party that found the defect writes the correction, instead of handing a note to someone who must
reconstruct the intent from it."* Measured 2026-09-08 across three rounds of this gate: **every
round's hand-applied fix wrote the next round's bedrock finding** — a fourth token added and its
arithmetic left saying six; a FAIL route opened and its headcount inverted; a fence written against
the argv string instead of the resolved path. Three defects, one cause: **the carrier was
implementing someone else's finding from a note.** `D3` names the same failure at the other end —
*"a carrier that paraphrases has rebuilt the translation step `D1` and `D3` exist to delete."*

⚠⚠ **ORDER MATTERS AND IT IS NOT THE OBVIOUS ONE: RECORD FIRST (Step 6), THEN FIX.** A verdict binds
to `(step, path, git_blob_id)` — the CONTENT, and the content must be the bytes you reviewed.
`D1` is the one workflow in which a reviewer reads, mutates, stages and records in one session, so
it is where reading and recording come apart.

⭐ **`--observed-file` is what keeps that from becoming a false record.** `record.py` sends your
reading (§ *Take your READING*) to gitRobot `ledger_subjects`, which VERIFIES it against the staged
tree rather than deriving a blob of its own. Stage a fix and record afterwards, and every fixed path
comes back `DRIFTED SINCE YOU READ IT` and is left out: the record cannot name the repaired bytes.

⛔⛔ **WITHOUT `--observed-file` IT CAN, AND NOTHING TELLS YOU.** `record.py` then takes the reading at
record time from the working tree, so a fix that is staged and left in place (worktree == index ==
the fixed bytes) is recorded as though you had reviewed it, and the only trace is the
`reading: taken NOW from the working tree` line. That is `SUBJ-1`'s silent case, and `D1` makes it
the normal path.

**So record first in either case:** with the reading in hand, recording after a staged fix leaves
the fixed paths out of your verdict instead of recording them, and a verdict missing the files it
found the defect in is not the verdict you meant to record. ⛔ DO NOT "correct" this ordering because
it reads backwards.

### The route, and every step is a tool call

    1.  worktree(action='add', name='adversary-<scope>')
          -> returns `path`, and `run_tools_from`, and `linked: ['.lake']` so it can build
    2.  cd INTO `run_tools_from`. THIS IS A STEP, NOT A DETAIL.
    3.  author the fix there — ordinary Edit/Write against files in THAT directory
    4.  stage(paths=['<the files you changed>'], worktree='<path>')
    5.  commit(message_file='<a file in your SCRATCHPAD>', worktree='<path>')
    6.  return the worktree PATH and the resulting SHA to the caller. Not a diff, not a description.

⛔⛔ **STEP 2 IS LOAD-BEARING AND IT HAS ALREADY COST US.** `worktree.add` says it in terms: *"cd
into this directory before running any checker. A checker invoked with cwd elsewhere resolves ROOT
to the wrong tree and records evidence paths full of `../..`; V16 is where that surfaces, and it
reads as a config problem rather than a cwd one."* **There are nine such records in the stream
already**, all from one run on 2026-09-02. `record.py` now REFUSES an `--evidence` path that
resolves outside the repo or to an untracked file — but that fence is the backstop, not the
instruction. **Run your tools from the worktree.**

⚠ `commit(worktree=...)` runs the FULL pre-commit gate **in the tree being committed**, not in the
caller's. A worktree whose pipeline fails is refused even where the main checkout would pass. That
is the design — verifying one tree while committing another is the mistake this project keeps
finding — so expect to satisfy the gate where you stand.

⚠ **Nothing you do in there can reach the caller's files.** The worktree is outside the repository
directory with its own HEAD, index and working tree. That is what makes authoring safe here and
unsafe in the shared checkout.

⭐ **AND RECORDING FROM THE WORKTREE IS CORRECT, NOT A LEAK.** `worktree.add` returns
`recording_here_is_real`: *"Verdicts are content-keyed on (step, path, git_blob_id), so recording
from a worktree is SUPPORTED and binds to the content you looked at, not to where you stood."* ⚠ An
earlier draft of that contract called it a hazard, which would have made a virtue read as a defect.
It is not one. **What a worktree isolates is FILES, never the ledger** — there is one stream, so a
PROBE record from in there is a real record. Use `validate` for a dry run, never a throwaway append.

### What the CALLER does with what you return — state it, do not do it

The carrier merges your SHA and tears the worktree down. **You do neither.** Named here only so you
know what your two return values are for:

    merge(branch='<your sha>', reason='...')     <- the parameter is called `branch` and takes ANY
                                                    COMMIT-ISH. A bare sha works; verified by
                                                    execution 2026-09-08. Your worktree is DETACHED,
                                                    so there is no branch name to pass and looking
                                                    for one is the wrong question.
    worktree(action='remove', name='<your path>')

⚠ **`merge` is REFUSED while the caller's tree is dirty.** If you hand back a SHA the caller cannot
merge, the fix stalls — so say plainly in your report that the merge is owed, and let the carrier
sequence it.

```
    --failing-file <SCRATCHPAD>\failing_adversary_<run>.json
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

The routing items above (claim-review / prior-art-review required) are kill-list items and withhold clearance in the normal way — record the FAIL and name them in `--reason`.

**On PASS — RECORD IT, with `--how delegated`.** This changed on 2026-08-25 and the old instruction here was *"record NOTHING"*. That was correct while `agreement` was the only route: V3 refuses a lone A-tier PASS, `mechanical` would be a lie about a computation, and `signature` asserts a PERSON accepted it. So a gate could report findings and had **no way to report success** — measured across the whole stream that day, nine agent reviews, every one a FAIL, and not a single recorded PASS. Absence of a pass therefore meant nothing, which is the exact ambiguity this ledger exists to remove.

```
python tools/verify/record.py --step adversary --verdict pass --tier A \
    --how delegated --who adversary \
    --evidence .claude/commands/adversary-review.md \
    --run gate-adversary-<YYYY-MM-DD> \
    --observed-file <SCRATCHPAD>\observed_adversary_<run>.json \
    --files <every file you reviewed>
```

### ⭐⭐ `--outstanding-file` IS BOUND TO HOLDING FINDINGS, NOT TO BEING PAST THE CAP

**These are two independent axes and this brief used to conflate them.** The verdict answers *how
severe is what I found*; `outstanding` answers *am I carrying findings that do not block*. **A round
at round 0 that found only ordinary things is a PASS, and it carries them.** You do not need to be
past the cap to use the flag, and you must not reach for STOP-ORDINARY in order to earn it.

**THE ARTIFACT, specified HERE because this is where the flag is now bound.** Write a JSON list of
your ordinary findings **to the SCRATCHPAD, never into the repo**, as
`<SCRATCHPAD>\outstanding_adversary_<run>.json` — one object per finding, each with at least `note`
and `severity: "ordinary"`. The step in the name is what keeps a gate running beside you from
writing over it (`GATE-OUTSTANDING-FILE-COLLISION-1`). That file is what `--outstanding-file` names:

```
python tools/verify/record.py --step adversary --verdict pass --tier A \
    --how delegated --who adversary \
    --evidence .claude/commands/adversary-review.md \
    --run gate-adversary-<YYYY-MM-DD> \
    --outstanding-file <SCRATCHPAD>\outstanding_adversary_<run>.json \
    --observed-file <SCRATCHPAD>\observed_adversary_<run>.json \
    --files <every file you reviewed>
```

⚠ **Do not confuse this flag with `--failing-file`.** They have OPPOSITE polarity: `--failing-file`
NARROWS an indictment and is REFUSED on a PASS — *a PASS indicts nothing*; `--outstanding-file`
carries non-blocking findings and is ACCEPTED on a PASS.

⛔ **WHY THIS IS WRITTEN DOWN RATHER THAN LEFT TO JUDGEMENT.** While the flag was documented only
under STOP-ORDINARY, a reviewer holding ordinary-only findings under the cap had three bad options
and no good one: **PASS** dropped the findings, **FAIL** blocked the commit over things that do not
block, and **STOP-ORDINARY** misdescribed the round. Both records validate identically, so an
uncapped-pass-with-findings rendered as a clean pass — reintroducing the 2026-09-04 harm this brief
documents below, through its own routing.

⚠ **This one was found by an adversary round, about adversary rounds.** Ranked first of three process
fixes: *"Under the cap, a reviewer holding ordinary findings has PASS (which drops them) or
FAIL-BEDROCK (which iterates). There is no STOP-with-findings until the cap is already spent.* ***A
gate whose only expressible non-clean verdict continues the loop will continue the loop.***" Seven
rounds on 2026-09-08 may have been iterating partly because iterating was the only thing a reviewer
could SAY. ⭐ The route was then exercised end-to-end: an adversary round recorded
`--verdict pass --outstanding-file` with seven `severity: ordinary` findings, exit 0, dry-run first.
**The capability was never in question; only the routing was.**

**On STOP-ORDINARY — DO NOT record, and DO NOT leave the caller to reconstruct it.** `R-ER`/`R-AR`
make this the one verdict the CALLER records, because it is a PROCEED that is not a pass and the
decision to proceed is not yours. **The flag above is not what makes this verdict different — the
CAP is.** You are the only one holding the findings, so **hand it over ready to use**: write the same
findings JSON specified above, and end your report with the exact command the caller should run:

```
python tools/verify/record.py --step adversary --verdict pass --tier A \
    --how delegated --who adversary \
    --evidence .claude/commands/adversary-review.md \
    --run gate-adversary-<YYYY-MM-DD> \
    --outstanding-file <SCRATCHPAD>\outstanding_adversary_<run>.json \
    --observed-file <SCRATCHPAD>\observed_adversary_<run>.json \
    --files <every file you reviewed>
```

⚠ **`severity` MUST be `ordinary` on every finding.** The server refuses `bedrock` on a PASS (V18),
and that split is the entire safety of this route — it is not a way to ship one. A pass carrying
findings and a clean pass are different facts, and `outstanding` is the only place a reader can still
tell them apart; omitting the key is what a genuinely clean pass looks like.

⚠⚠ **STAGE THE FILES BEFORE YOU RECORD — AND THE CALLER OWNS THAT STEP.** The record's basis is the
staged tree (`--ref INDEX`, the default), and gitRobot `ledger_subjects` keeps a path only when the
blob in your reading is the blob staged there. So a review of a modified-but-unstaged tree records
NOTHING — every path comes back `DRIFTED SINCE YOU READ IT` — and when NOTHING survives `record.py` exits
2 — *"nothing recordable for &lt;step&gt; at &lt;ref&gt; — the review certified no recordable file"*.
⚠ **All-or-nothing is the wrong model, and the middle case is the dangerous one:** on a PARTIAL fence
`record.py` prints the skip lines and **records a NARROWED subject set at exit 0**. A green exit does
not mean everything you reviewed was recorded — read the skip lines and say which paths did not make
it. **You are read-only and cannot fix it**, so if it fences your paths, SAY SO and hand the
command back. ⛔ Do not reach for `--ref` to route around it. Measured twice on 2026-09-09: both
gates reviewed correctly and neither could record, because nobody had staged.

⚠ **Measured 2026-09-04, and it is why this paragraph exists.** An editorial round returned
STOP-ORDINARY with eight findings and recorded NOTHING — correctly, per the rule — and the caller did
not record either. **A gate that found eight ordinaries and a gate that found nothing produced the
same ledger state**, and the findings survived only in prose.

⚠ **`--evidence` is the BRIEF, not the checker, and it is what makes a delegated PASS accountable.** Attribution is not authentication — no key material exists here and *"prove you are that agent"* was never available. What IS checkable is which instructions governed the round: **editing this brief stales the key and the gate re-runs.** A delegated verdict cannot outlive its instructions.

⚠ **`delegated` claims no consensus and must not be dressed as one.** It records ONE agent round, honestly. If a caller genuinely runs three independent passes, that is still `--how agreement` and it remains the stronger claim; V3 is untouched.

⚠ **The files you reviewed must be STAGED, as the bytes you read.** gitRobot `ledger_subjects` leaves out every path whose staged blob is not the one in your reading, so bytes that changed after you read them cannot be recorded by accident — when the reading is yours (`--observed-file`), not one `record.py` takes at record time. ⚠ **It fails closed ONLY when NOTHING survives the fence — on a PARTIAL fence it records a NARROWED subject set at exit 0.** See *STAGE THE FILES BEFORE YOU RECORD*: read the skip lines and say which paths did not make it. If it fences a path, say so; do not work around it.

⚠⚠ **IF YOU ARE ONE OF SEVERAL CONCURRENT PASSES, EXPECT `V11` AND DO NOT RETRY.** The server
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

⚠ **Never claim PASS when the verdict was STOP-ORDINARY.** Both are proceed verdicts and they are not the same fact; the distinction is why the caller, not you, decides what reaches the ledger.
Do not summarize or soften findings. If something reads as crank grand-theory to a cold reader, say so plainly and quote the string.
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
