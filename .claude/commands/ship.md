**`/ship` — the single command for production work.** Three actions, in order. Two are script calls;
the middle one spawns the agents, because a Python script cannot create an agent.

---

## 1. Run the script. It does ALL the mechanical work.

```
python tools/verify/ship.py pre --target <stable-slug>
```
(add `--ranges <base>..<tip>` when shipping something already committed)

One call performs: `batch.py precommit` (build green · `#print axioms` per new declaration ·
`ssot.json` row per new declaration · four gating checkers at zero new), the gate-round bump, and
the plan. **Non-zero exit means STOP** — never spend a gate round reviewing a tree that cannot commit.

It also runs the **standing self-improvement pass** (`selfheal.py`) and prints a one-line summary.
That pass **suggests and never corrects**: it counts recurring PROCESS and AGENT-BEHAVIOUR shapes
across `DEFECTS.md` and flags any at 3+ occurrences that still has no class row in
`DEFECT_CLASSES.md`. **If it flags something, raise it with Tim as a proposed process change** —
do not silently file a class row, and do not silently ignore it. Full output:
`python tools/verify/selfheal.py`. ⚠ Its counts are a **reading list, not a finding list**; two
matches may be one incident described twice.

It ends with three machine-readable lines. **Use them; do not re-derive them by eye:**
```
SHIP_SCOPE=<comma-separated reviewable files>
SHIP_GATES=<comma-separated gate keys that are OWED>
SHIP_ROUND=<n>
```

⚠ **DO NOT EDIT ANYTHING IN `SHIP_SCOPE` WHILE THE GATES ARE READING IT.** Nothing stops you at
the keystroke. **What catches it is the content key:** a verdict binds `(step, path, git_blob_id)`,
and each gate takes its reading with `record.py --observe` when it reads, so a file edited and
staged afterwards comes back `DRIFTED SINCE YOU READ IT` and is left out of that gate's record, and
the ledger reports the step owed for the new bytes. The round is then wasted rather than corrupted —
which is the right failure, and still a wasted round.

## 2. Spawn exactly the gates in `SHIP_GATES` — one Agent call each, all in one message.

For each gate: **read its command file** (`.claude/commands/<gate>.md`) and pass the prompt
**verbatim** from after the "Spawn the Agent with this prompt" marker — never a hand-written brief.
Substitute `ARGUMENTS_VALUE` with `SHIP_SCOPE` (or the gate's own mode, e.g. `crank`). Add the
caller pre-flight: `SHIP_ROUND` and the cap, the permitted verdicts, and the three warnings below.

**Tell Tim which gates are running and their parameters before they start** — command file, scope,
mode, round, permitted verdicts, what gets recorded and by whom, what this round must attack.

**Three warnings every brief must carry:**
1. **Take the reading from the FILE ON DISK (`record.py --observe`), never `git show "HEAD:<path>"`**
   — that means different things before and after a commit and yields a reading stale the instant
   the commit lands.
2. **Never `reset --hard` / `checkout -- .` / `clean` / `stash` the shared tree.** Assume the caller
   holds uncommitted work. Needs commits? `mcp__gitRobot__worktree(action='add')`. A run destroyed the caller's
   uncommitted file this way and reported success.
3. **Sources are on disk in `.claude-local/papers/`** — check before calling one unobtainable; never
   record a fetch failure as a fact about a source.

⚠ **Adversary's crank mode routes off the ledger's `prior_art` step.** Tell it prior-art is running
concurrently and to check that step at the END of its run, or it raises a routing kill for a gate
running beside it. ⚠ The prose signal files are retired — do not send it looking for `pa_cleared.txt`.

⚠ **Reviewers may only `gate_round.py show`.** A reviewer that bumps burns the cap.

## 3. Run the script again. It validates everything.

```
python tools/verify/ship.py post
```
Asks gitRobot for the **TAG** admission set and verdictLedger whether it is satisfied — `can_push`
over each `--ranges` range, or `inventory` of the staged tree — and prints the services' own lines,
so *"cleared"* is never read as *"clean"*. Exit 0 means the ledger reports that set satisfied, 1
that it does not, 2 that a service could not be asked. ⚠ The tag set is not the push set (today
it admits `rely` and `release_ready` and not `prior_art`; `gitRobot admission(action=...)` gives
either), so `post` and a push can disagree in both directions; whether a push will go is
`mcp__gitRobot__preflight()`'s answer.

Then:
```
mcp__gitRobot__stage(paths=[...])                    # NAMED paths; -A is refused outright
mcp__gitRobot__read(op='status', args=['--short'])   # every staged path must be one you meant
mcp__gitRobot__commit(message_file='<path>')         # the message comes from a FILE, never argv
mcp__gitRobot__preflight(reason='<why>')             # then poll preflight_status() until it lands
mcp__gitRobot__push(branch='illustrated', reason='<why>')
python tools/verify/batch.py close                   # if a batch was open
```
⚠ **Direct version-control commands are denied to agents** (R-ROBOT; a fail-closed `PreToolUse` hook reads the whole command string). This block used to list four raw ones, so `/ship` dead-ended at the step that commits and pushes — which reads as a broken tool rather than a working control. The mediated calls above are the whole substitute set.
⚠ **Never pipe a push through `head`/`grep -q`, and never write a `|| git push --no-verify`
fallback.** If the hook blocks, read it and fix the cause.

---

**Verdicts.** FAIL-BEDROCK → fix, bump, return to 2 (cap 5). STOP-ORDINARY → a PROCEED verdict that is NOT a pass,
so it goes to the CALLER, who records it (`record.py --outstanding-file`) and carries the
findings as outstanding; the correct action is to PUSH, not iterate (cap 2). ⚠ **Editing
after a STOP-ORDINARY stales every RECORD and restarts the obligation** — either re-run the gates or push what was certified and
ledger the rest. Not both. **Ledger every finding** in `.claude-local/DEFECTS.md`, fixed or not.

**Not wired into the git hook, deliberately.** A gate run is 15-25 minutes; four in a pre-push hook
would hang git for over an hour and be disabled within a day. **`/ship` produces the ledger records; the
hook refuses work that lacks them.** Without the hook `/ship` is optional; without `/ship` the hook
is a wall with no door.
