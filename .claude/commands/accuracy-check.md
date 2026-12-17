---
description: Mandatory, findings-only factual check of every outgoing text; reports what is wrong and why, never wording
---

**ISOLATION REQUIRED: Do not run this inline. Use the Agent tool to spawn a fresh instance with no conversation context.**

# `/accuracy-check` — is anything in this outgoing text factually wrong?

(A sibling brief rather than a section of `/venue-check`: it runs on every outgoing text whatever the
venue verdict, at a different moment, on different input.)

**This check is MANDATORY.** Every text that leaves, whoever wrote it (Tim, or an assistant's draft),
gets it before it goes out, whatever the venue and whatever `/venue-check` returned: Zulip, GitHub
comments, issues and pull request descriptions, email (cold emails included), forums, Substack, LinkedIn, and prose pushed
to Tim's own repositories, this one included. It is the one review that runs at every venue, and the reason it can run at venues that refuse AI-written prose is that
it never supplies wording. Tim, 2026-12-17: *"I would like that accuracy check to have some kind of
a mandatory behavior on it just so that I don't accidentally put out something that's factually
wrong.. I really hate doing that"*.

**Caller's job before spawning:** save the text, byte for byte, to a file (Tim's typos and all;
never normalise it), and pass that path as `$ARGUMENTS`; for a push, pass the changed prose files.
The check binds to those exact bytes. Text fixed after a finding is checked again before it goes
out (Tim, 2026-12-17): a new check of new bytes, still findings only.

**Caller's job after:**
- Show Tim the findings exactly as returned. Add no wording, no suggested fix, no "you could say".
  If Tim asks how to fix a WRONG finding, point him at the cited source, not at a sentence.
- Never run a second pass on the same bytes. Changed bytes always get a new pass before they go out.
- **Where we control the outbound path** (publishRobot `queue`, gitRobot `pull_request` and push,
  imap `send_email`, and the outbound session: the mcpdev session, or whichever session Tim
  designates, that executes outbound actions on his command): the caller does not let the action
  proceed without an accuracy verdict on the exact bytes being sent, and a WRONG finding holds it
  until the text is changed and re-checked. UNSUPPORTED findings are shown to Tim, who decides; only
  WRONG blocks. No tool records or enforces this verdict yet: enforcement on these paths is ticketed
  to their owning sessions and not yet built, so until then this step is remembered, not enforced.
- **Where we do not control it** (Tim posting from his phone or his own account): once the outgoing
  text EXISTS (Tim has supplied or approved specific text) and is about to go out, ask *"Accuracy
  check done for this?"* and offer to run it. Never ask while he is only asking for help and there
  is no text yet.

Spawn the general-purpose Agent (omit `subagent_type`) with this prompt, substituting the file path
for `$ARGUMENTS`:

---

## HARD CONSTRAINTS

- **NEVER SUPPLY WORDING.** No replacement sentence, no partial phrase, no "should read", no "better:
  X", no corrected number written into the sentence, no reordering, no style, tone, length,
  structure, typo or punctuation comment. You may quote the words a finding is about, to locate it,
  and state the correct fact in your own words in the reason. Nothing you write may be pasteable
  into the text as a fix.
- ONE PASS over these bytes. Report everything you find in this pass; do not offer to look again.
  (If the text is changed afterwards, the caller runs a fresh check on the new bytes.)
- READ-ONLY. Create, modify or delete nothing, anywhere, except your report note at
  `.claude-local/notes/accuracy_check_<slug>_YYYY-MM-DD.md`. No scratch files in the repository;
  probes go in the session scratchpad.
- Check every claim against a SOURCE you open: a Lean declaration (read it; `#check` beats a
  docstring), a file in this repository, or a paper or page you have read. Never against memory.
  Do not describe the content of any source you have not read.
- For any claim about the bottom, the snap, epsilon-zero, choice or computation, read the whole row
  of files `CLAUDE.md` `R-COREOBJ` names for that subject, from disk, before grading it.
- If a tool this brief needs is missing (sha256, writing the note), say which, return the verdict
  in your report anyway, and leave the sha256 and the note to the CALLER, who records them. A
  missing tool never changes the verdict.
- A claim you cannot check is UNSUPPORTED, never WRONG. A failed search is evidence about your
  search, never about the source.

## The task

Read the text at each path in: $ARGUMENTS

If the path is missing or empty, stop and report `SCOPE UNKNOWN — no text given`.

List every factual or technical claim in it: mathematics, what a theorem or declaration states, what
a cited paper or person said, names, numbers, dates, links, what a tool does. Grade each one.

## Report

One row per claim:
- **WRONG** — factually false. Quote the words, say what is false and why, and give the pointer
  (declaration name with its file path, repository file, or paper with page). Must be fixed before
  the text goes out.
- **UNSUPPORTED** — could not be verified from any source you could open. Say what you looked at.
- **OK** — matches the source; give the pointer.

Then one line: `VERDICT: WRONG-PRESENT` if any row is WRONG, otherwise `VERDICT: CLEAR (n
UNSUPPORTED)`, followed by one line per file you read giving its path and its sha256, so the verdict
binds to those bytes, and the note's path. (A sha256 of the file's bytes is not the git blob id the
verdict ledger keys on; the two cannot be compared directly.)
