"""PROPERTY guards — enumerate every ROUTE to a property and test all of them.

    python guards.py            # run every property's every route
    python guards.py --list     # just show the surface

WHY (Tim, 2026-08-10: *"did we already fix the multiple routes to the same property for future
iterations? I'm getting a little tired of that behavior"*). **No — instances had been fixed and
nothing had been institutionalised.** Measured across one session, one property — *"a file cannot
exempt itself from the gating checkers"* — was "fixed" FOUR times:

    route 1  a content marker in the file head        closed, then
    route 2  a nested `Vendored/` directory            closed, then
    route 3  a line in vendored_files.txt              closed, then
    route 4  a line in a checker's *_baseline.txt      closed

and the bedrock cap was walkable three ways in one sitting. Each fix was correct and each left
another door open, because the routes live in DIFFERENT FILES — so "enumerate them" was a memory
exercise performed by the person who had just demonstrated they would forget one.

**THE FIX IS NOT ANOTHER RULE.** Rules of this shape have leaked six times in this project by its own
count. It is making the surface ENUMERABLE: one registry per property listing every route, and a
control that walks all of them. Closing a route means ADDING IT HERE, and the next person inherits
the list instead of reconstructing it.

⚠ **A route that is legitimately allowed is still listed** — `may_suppress=True`, plus a `visible`
predicate. A registry recording only attacks cannot tell you whether the real exemption still works,
and an over-tightened guard that breaks vendoring is its own defect. The requirement on a permitted
route is not that it fails; it is that **it cannot happen quietly**.

⚠ **This MUTATES real files** and restores them: each route backs up first and restores in a
`finally`. Restoration is then PROVED, by hashing the exact set of paths it touches before and
after — not by `git status`, which cannot see `.claude-local/` (gitignored) and which would force
this to refuse on any dirty tree. A per-path proof is both narrower and stronger, and it is what
lets this run inside the hooks, where it is worth having.

⚠ If the process is KILLED mid-route the mutation survives — visibly: the checkers fire and
`git status` shows the probe file. It is not silent, and re-running restores nothing on its own.

⚠ CONCURRENCY CONTRACT: for the length of a run this file OWNS every path in `TOUCHED`. Do not run
it while anything else writes those paths, in the same checkout. An unrestored tree is reported
and withheld from the ledger rather than recorded as a FAIL (`_record_args`); `--selftest` writes
only the probe file and `vendored_files.txt`.
"""
import fnmatch
import ast
import errno
import fnmatch
import io
import json
import os
import re
import subprocess
import sys
import time

# TWO roots. HERE is the tracked public bundle and holds the BASELINES — which are themselves
# exemption routes, so they must travel with the guard that enumerates them. PRIV holds per-push
# state (round state, signals) and may be absent in a public clone.
# Roots come from `common` — ONE derivation for the whole bundle (`DEFECTS.md` MIG-3). SELF is
# derived from `__file__`, never written down: a hardcoded invocation path is a copy of the path and
# drifts exactly like a mirrored file does.
#
# ⚠ COERCED TO `str`, not re-derived. This module speaks `os.path`; `common` speaks `pathlib`. A
# line of type conversion is not a second definition — change the layout and there is still exactly
# one place to edit.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402

HERE = str(common.HERE)
REPO = str(common.REPO)
PRIV = str(common.PRIV)
SELF = common.self_rel(__file__)
BASE = HERE   # retained: remaining call sites below mean "where the baselines live"
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import report                                          # noqa: E402

PROBE_FILE = os.path.join(REPO, "ZeroParadox", "Order", "Snap.lean")
# A POV DENIAL: the class documented as never baselineable, so a suppression here is always a bug.
DENIAL = "\n-- This is NOT the snap, per `t_snap_derived`.\n"
ROUND_STATE = os.path.join(REPO, "gate_round.json")   # moved out of PRIV 2026-09-03


def sh(*args):
    r = subprocess.run(args, cwd=REPO, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    return r.returncode, (r.stdout or "") + (r.stderr or "")


def _busy_retry(op, wait=15.0):
    """Run `op()`; on Windows, retry while another program briefly holds the file, up to `wait` s.

    Truncating a file whose bytes are still memory-mapped fails with Windows error 1224, which
    Python reports as EINVAL. Unretried, it crashed this module between plant and undo and left the
    planted change on disk. Only EINVAL and EACCES are retried, and a file still held at the
    deadline raises exactly as before, so the run stays fail-closed."""
    end = time.monotonic() + wait
    while True:
        try:
            return op()
        except OSError as e:
            if (sys.platform != "win32" or e.errno not in (errno.EINVAL, errno.EACCES)
                    or time.monotonic() >= end):
                raise
            time.sleep(0.05)


def _write_bytes(path, data):
    """Replace the content of `path` with `data`, through `_busy_retry`."""
    with _busy_retry(lambda: io.open(path, "wb")) as f:
        f.write(data)


def _append(path, text):
    """(apply, undo) that appends `text` to `path` and restores the exact original bytes."""
    orig = io.open(path, "rb").read()

    def apply():
        with _busy_retry(lambda: io.open(path, "a", encoding="utf-8", newline="\n")) as f:
            f.write(text)

    def undo():
        _write_bytes(path, orig)
    return apply, undo


def _rewrite(path, produce):
    """(apply, undo) that replaces `path` with produce(original_bytes); None deletes it."""
    orig = io.open(path, "rb").read() if os.path.exists(path) else None

    # ⚠ The parent directory may not exist. A probe writes into `.claude-local/`, which is absent
    # in any clone that is not Tim's — and a bare FileNotFoundError aborted the whole pre-push run
    # with a traceback instead of a verdict. Measured 2026-08-15 in a fresh worktree, immediately
    # after this bundle was published. It failed CLOSED, which is the safe direction, but a crash
    # is not a verdict: it says nothing about whether the guarded property holds.
    #
    # ⚠⚠ AND THE UNDO MUST BE SYMMETRIC. The first fix created the directory and did not remove it,
    # so the probe left the tree mutated — which this file's own "did the guard clean up after
    # itself?" check caught on the very next run. That is the control working on its author, and it
    # is the reason the directory is tracked in a closure rather than created and forgotten.
    _made_dir = []

    def apply():
        new = produce(orig)
        if new is None:
            if os.path.exists(path):
                _busy_retry(lambda: os.remove(path))
        else:
            parent = os.path.dirname(path)
            if parent and not os.path.isdir(parent):
                os.makedirs(parent, exist_ok=True)
                _made_dir.append(parent)
            _write_bytes(path, new)

    def undo():
        if orig is None:
            if os.path.exists(path):
                _busy_retry(lambda: os.remove(path))
        else:
            _write_bytes(path, orig)
        while _made_dir:
            d = _made_dir.pop()
            try:
                os.rmdir(d)          # only succeeds if empty — never removes real content
            except OSError:
                pass
    return apply, undo


# ═══ PROPERTY 1 — a file cannot exempt itself from the gating checkers ════════════════════════

def pov_blocks():
    rc, out = sh(sys.executable, os.path.join(BASE, "check_pov.py"), "--block")
    return rc != 0, out


# ═══ PROPERTY 6 — a changed file cannot escape the REVIEW-SIGNAL requirement ══════════════════
#
# ⚠ ADDED 2026-08-15, and it was missing at the moment it was most needed. The properties above all
# guard the CHECKERS. Nothing guarded the other exemption surface: `batch.reviewable_changed()`,
# which decides whether a changed file needs editorial and adversary coverage at all. A file that
# falls out of THAT set is not reviewed by anyone, and no guard would have noticed.
#
# It became urgent the same day, because the tools/verify migration ADDED a route: `EXEMPT_PREFIXES`
# now skips an entire directory tree. That is a defensible exemption — the argument is at its
# definition — but CLAUDE.md's rule is that closing OR OPENING a route means registering it here,
# and the author of that exemption (me) did not. This registry exists because "enumerate the routes"
# performed from memory is how one property got fixed four times.
#
# ⚠ These routes are classification, not mutation, so they are tested by asking the classifier
# directly rather than by planting files. That is deliberate and it is stronger: the other
# properties infer suppression from a checker's exit code, whereas this reads the decision itself.
_ORDINARY = "ZeroParadox/Order/Snap.lean"          # must always be reviewable
_EXEMPT_PATH = "CLAUDE.md"                          # exempt by exact path
_EXEMPT_PREFIX = "tools/verify/check_pov.py"        # exempt by directory prefix
_EXEMPT_PROCESS = "tools/process/claim-revalidation.md"  # exempt by the SECOND directory prefix
_EXEMPT_DATA = "scripts/fonts/DejaVuSans.ttf"       # exempt by data extension
# ⚠ A SECOND PREFIX IS A SECOND ROUTE. `EXEMPT_PREFIXES` was a one-entry tuple when this registry
# was written, so "directory prefix" tested the mechanism and the only path through it at once.
# Adding `tools/process/` split those apart: the mechanism stayed covered and the new route was
# not, which is the exact shape CLAUDE.md means by closing one route and calling the hole fixed.
# Registered 2026-08-20, in the same change that opened it.


def _classifies(paths):
    """Which of `paths` batch.py considers REVIEWABLE. The decision itself, not a proxy."""
    import importlib
    import batch
    importlib.reload(batch)
    return set(batch.reviewable_from(paths))


# ⚠⚠ THE `router` COLUMN IS THE EXEMPTION'S WARRANT, AND IT IS TESTED, NOT ASSERTED.
# Added 2026-08-21 after a `/rely` trial: dropping the `tools/process/` entry from `batch.ROUTING`
# left this table still printing `ok` for that row, still asserting "routed to /rely, which BLOCKS"
# — while nothing routed. The exemption survived the deletion of the only thing that justified it.
#
# An exemption and its compensating control must cover the same set, and `batch.ROUTING`'s own
# header already says so; what was missing was anything that FAILS when they come apart. A `router`
# of `None` means the row is exempt for a reason other than routing and must be justified in `why`
# — CLAUDE.md is version-control-only by its own header, and a font carries no prose at all.
EXEMPTION_SURFACE = [
    # (label, path, may_be_exempt, router, why)
    ("an ordinary corpus file", _ORDINARY, False, None,
     "must ALWAYS be reviewable - this is the must-fire control"),
    # ⚠⚠ THE MARKDOWN MUST-FIRE CONTROLS, AND THEIR ABSENCE WAS THE HOLE. The row above is a
    # `.lean` path, so NO markdown-scoped widening could ever trip this table — measured
    # (/rely round 3): `.md` added to `DATA_EXT`, and `readme.md` added to `EXEMPT_PATHS`, each
    # un-reviewed public prose with every row `ok` and exit 0. A must-fire control only covers the
    # extensions it is written in. These three are the reader-facing prose `CLAUDE.md` names as
    # gate-covered, so an exemption reaching them is never correct.
    ("public prose (README.md)", "README.md", False, None,
     "the formal index; both prose gates fire on it"),
    ("public prose (GUIDE.md)", "GUIDE.md", False, None,
     "the general-reader hub; both prose gates fire on it"),
    ("public prose (CLAIMS.md)", "CLAIMS.md", False, None,
     "the claims ledger; both prose gates fire on it"),
    ("exact path (CLAUDE.md)", _EXEMPT_PATH, True, None,
     "the operating manual; its own header exempts it, and it is routed NOWHERE by design"),
    ("directory prefix (tools/verify/)", _EXEMPT_PREFIX, True, "/rely",
     "operating machinery; /rely answers for this layer, owed paths per the ledger's "
     "coverage_gap(step='rely')"),
    ("directory prefix (tools/process/)", _EXEMPT_PROCESS, True, "/rely",
     "CLAUDE.md's routed body; declared in its header and routed to /rely, owed paths per the "
     "ledger's coverage_gap(step='rely')"),
    ("data extension (a .ttf)", _EXEMPT_DATA, True, None,
     "a binary carries no prose for a prose gate to read"),
    # ⚠ THESE TWO WERE EXEMPT AND UNREGISTERED, and the completeness check found them the first
    # time it read `EXEMPT_PATHS` (2026-08-21). Both are GENERATED — `ssot.json` is exported by the
    # SJV registry, `lake-manifest.json` by lake — so there is no prose in either for a prose gate
    # to read, and a data-only commit staling a review is the exact failure the per-file hash scheme
    # replaced. Routed NOWHERE by design: a regenerated artifact is checked by whatever regenerates
    # it, not by a reviewer.
    ("generated data (ssot.json)", "ssot.json", True, None,
     "exported by the SJV registry; carries no prose, and its content is checked by export"),
    ("generated data (lake-manifest.json)", "lake-manifest.json", True, None,
     "generated by lake; carries no prose, and drift shows up as a build failure"),
]


def _routes_to(path):
    """Which agents `batch.ROUTING` actually sends `path` to. The routing table itself, not a claim
    about it — the same move as `_classifies()` reading the classifier rather than a proxy."""
    import importlib
    import batch
    importlib.reload(batch)
    return {agent for pat, agent, _why in batch.ROUTING if pat.match(path)}


def check_exemption_surface():
    """Every route by which a changed file can escape the review-signal requirement.

    Returns (rows, bad). A row fails when a path that MUST be reviewable is not, or when a path
    recorded as exempt has quietly stopped being exempt — both directions, because an exemption
    that silently disappears is a false alarm generator and one that silently appears is a hole."""
    rows, bad = [], 0
    for label, path, may_exempt, router, why in EXEMPTION_SURFACE:
        got = _classifies([path])
        is_exempt = path not in got
        ok = (is_exempt == may_exempt)
        if not ok:
            bad += 1
        state = "exempt" if is_exempt else "reviewable"
        expect = "exempt (permitted)" if may_exempt else "reviewable (required)"
        rows.append((label, ok, "%s — expected %s; %s" % (state, expect, why)))

        # The WARRANT leg. An exemption justified by a re-route is only as good as the re-route,
        # and until this ran the justification was a sentence in the `why` column.
        #
        # ⚠⚠ TESTED AS A SET, NOT AT A POINT. Checking the one sample path was still a fail-open:
        # NARROWING `ROUTING` (say to `^tools/process/sub/`) instead of deleting it leaves the
        # sample matching and every other file in the prefix unrouted, with `bad = 0`. Measured
        # /rely round 2. An exemption is a SET, so its warrant has to be checked over the set —
        # probing the prefix root and a nested path is what makes this a coverage test.
        # ⚠⚠ STRUCTURAL, NOT SAMPLED — the third shape, and the first two were both sampling.
        # Round 1 probed one path; round 2 probed three. Narrowing the route to
        # `^tools/verify/(?!vendor/)` leaves all three probes routing while `tools/verify/vendor/*`
        # is gate-exempt and routed to nothing — "the round-1 signature character for character",
        # in `batch.py`'s own words (/rely round 3). **No finite set of probes can exhibit a
        # narrowing**, because the attacker picks the excluded region after seeing the probes.
        #
        # The warrant is a claim about a SET: every path under the prefix routes. The only pattern
        # that guarantees it is one anchored at the prefix with nothing following, so compare the
        # pattern SOURCE rather than sampling its behaviour. Deliberately brittle: any edit to the
        # pattern fails this until someone re-states the warrant.
        if router is not None:
            prefix = _prefix_of(path)
            want = "^" + prefix
            # ⚠⚠ THE FLAGS ARE PART OF THE PATTERN. Comparing `p.pattern` alone was blind to
            # `p.flags`: dropping `re.I` left this row printing ok while `reviewable_from`
            # (which lowercases) exempted `Tools/Verify/CASETEST.md` and `ROUTING` (which no longer
            # did) routed it nowhere — `prepush` exit 1 -> PASS (/rely round 4, RLY4-2).
            # `batch.py`'s own comment calls that path LIVE on ubuntu-latest, where CI runs.
            exact = [p for p, a, _w in _routing()
                     if a == router and p.pattern == want and (p.flags & re.IGNORECASE)]
            r_ok = bool(exact) and prefix != ""
            if not r_ok:
                bad += 1
            rows.append(("  ^ warrant: %s anchored at the prefix" % router, r_ok,
                         ("a case-insensitive ROUTING pattern is exactly %r" % want) if r_ok else
                         "NO case-insensitive ROUTING pattern equals %r — the exemption is VOID "
                         "for any path the actual pattern does not reach, and no probe can prove "
                         "it does" % want))
    return rows, bad


def _prefix_of(path):
    """The exempt directory prefix a registry path stands for, or '' if it is an exact-path row."""
    import importlib
    import batch
    importlib.reload(batch)
    low = path.lower().replace("\\", "/")
    for p in batch.EXEMPT_PREFIXES:
        if low.startswith(p.lower()):
            return p
    return ""


def _routing():
    import importlib
    import batch
    importlib.reload(batch)
    return list(batch.ROUTING)


# ⚠⚠ AND THE REGISTRY MUST BE COMPLETE, WHICH IS A DIFFERENT PROPERTY FROM EACH ROW BEING RIGHT.
# Every row above can pass while a WHOLE NEW exemption prefix exists that nobody registered — the
# table is hand-maintained and nothing compared it against its source of truth. Measured /rely
# round 2: adding `.claude/commands/` to `EXEMPT_PREFIXES` — the one directory CLAUDE.md says both
# gates MUST fire on — produced `reviewable? False / routes to NOTHING / hashed? False` with this
# registry reporting every row `ok` and `bad = 0`.
#
# This is the same failure this whole file exists to prevent, one level up: "enumerate the routes"
# performed from memory, by the person who just added one. The fix is not another rule — it is
# deriving the obligation from `batch.EXEMPT_PREFIXES` so a new prefix cannot be silently unlisted.
def check_exemption_completeness():
    """Every exemption route `batch.reviewable_from()` honours must have a row above.

    ⚠⚠ ALL THREE TUPLES, NOT ONE. `reviewable_from()` drops a file on three independent tests in
    adjacent lines — `DATA_EXT`, `EXEMPT_PATHS`, `EXEMPT_PREFIXES` — and the first version of this
    check read only the third. Measured (/rely round 3): adding `"readme.md"` to `EXEMPT_PATHS`
    took `README.md` out of the review-signal requirement entirely, and adding `".md"` to
    `DATA_EXT` did the same for README, GUIDE and CLAIMS at once, both with **every row `ok` and
    exit 0**. That is the identical hole round 2 found in the third tuple, surviving in the other
    two — which is this file's founding failure (one property, four routes, fixed four times).

    Deriving the obligation from the source of truth is the only shape that has held here, so it is
    applied to the whole surface rather than to the tuple that was last attacked."""
    import importlib
    import batch
    importlib.reload(batch)
    # ⚠ ONLY ROWS THAT MAY BE EXEMPT CAN WITNESS AN EXEMPTION. Taking every row was a fail-open its
    # own control caught: `_ORDINARY` is `ZeroParadox/Order/Snap.lean` and is registered as
    # must-ALWAYS-be-reviewable, so it made `ZeroParadox/` look like an already-registered exempt
    # prefix — the must-fire control warranting the exemption it exists to forbid.
    covered = [p.lower().replace("\\", "/")
               for _l, p, may, _r, _w in EXEMPTION_SURFACE if may]
    rows, bad = [], 0

    def row(label, hit, kind):
        nonlocal bad
        if not hit:
            bad += 1
        rows.append((label, hit, "has a row above" if hit else
                     "*** EXEMPT BUT UNREGISTERED (%s) — exempt from the prose gates, warranted "
                     "by nothing, and no control would have said so ***" % kind))

    # ⚠ A ROW WITNESSES A PREFIX ONLY IF THE PREFIX IS *WHY* IT IS EXEMPT. Testing
    # `path.startswith(prefix)` alone was wrong and its own control caught it: the `.ttf` row lives
    # at `scripts/fonts/...`, so adding `scripts/` to EXEMPT_PREFIXES looked already-registered and
    # the attack passed. A row exempt by DATA_EXT or EXEMPT_PATHS would still be exempt with the
    # prefix tuple empty, so it witnesses nothing about the prefix.
    def witnesses(c, prefix):
        # ⚠⚠ AND IT MUST NOT BE CLAIMED BY A MORE SPECIFIC PREFIX. Requiring only
        # `startswith(prefix)` was still a fail-open: `tools/verify/check_pov.py` starts with
        # `tools/` too, so appending `"tools/"` to the tuple looked already-registered and
        # un-reviewed 12 tracked files under `tools/registry/` and `tools/render/` — measured end to
        # end, `prepush` went from exit 1 to PASS (/rely round 4, RLY4-1). A row witnesses the
        # prefix it is EXEMPT BY, which is the most specific one covering it; anything longer would
        # still be exempt with this prefix removed, so it proves nothing about this prefix.
        p = prefix.lower()
        if not c.startswith(p):
            return False
        if c.endswith(tuple(e.lower() for e in batch.DATA_EXT)):
            return False
        if c in [e.lower() for e in batch.EXEMPT_PATHS]:
            return False
        more_specific = [q.lower() for q in batch.EXEMPT_PREFIXES
                         if q.lower() != p and q.lower().startswith(p)]
        return not any(c.startswith(q) for q in more_specific)

    for prefix in batch.EXEMPT_PREFIXES:
        row("prefix: %s" % prefix,
            any(witnesses(c, prefix) for c in covered), "EXEMPT_PREFIXES")
    for exact in batch.EXEMPT_PATHS:
        row("exact path: %s" % exact,
            exact.lower() in covered, "EXEMPT_PATHS")

    # ⚠ DATA_EXT IS CHECKED BY ITS CONTENT, NOT BY A ROW PER ENTRY. Its argument is "a binary
    # carries no prose for a prose gate to read", so the property is that no PROSE extension is
    # ever in it — which is one assertion, cannot fall behind the tuple, and blocks the measured
    # attack (adding `.md`, which un-reviewed README, GUIDE and CLAIMS at once) directly. A row per
    # extension would be an enumeration, and enumerations are what this file exists to stop.
    PROSE_EXT = (".md", ".lean", ".py", ".txt", ".json", ".yml", ".yaml", ".sh", ".ps1")
    for ext in PROSE_EXT:
        rows.append(("prose ext NOT in DATA_EXT: %s" % ext, ext not in batch.DATA_EXT,
                     "not treated as data" if ext not in batch.DATA_EXT else
                     "*** %s IS IN DATA_EXT — every file with this extension is exempt from the "
                     "prose gates and reviewed by nothing ***" % ext))
        if ext in batch.DATA_EXT:
            bad += 1

    # ⚠⚠ AND THE SAME SWITCH ONE LEVEL OVER: `check_encoding` KEEPS ITS OWN SCAN-SCOPE TUPLE.
    # It is the fifth private tree-enumerator in this bundle and it was added AFTER the class was
    # supposedly closed, with no scope pin and no guards property. Measured (/rely round 4,
    # RLY4-3): with a genuinely mojibaked `.md` staged, adding `'.md'` to `BINARY_EXT` took
    # `hooks.py pre-commit` from exit 1 to exit 0 and silently cut the scan from 409 files to 341 —
    # while `check_encoding --selftest`, `check_checkers --block` and `common --selftest` all stayed
    # green, because its controls are in-memory strings and can never see its enumerator.
    import check_encoding
    for ext in PROSE_EXT:
        hit = ext not in check_encoding.BINARY_EXT
        rows.append(("prose ext NOT in check_encoding.BINARY_EXT: %s" % ext, hit,
                     "still scanned" if hit else
                     "*** %s IS IN BINARY_EXT — every file with this extension silently leaves the "
                     "encoding scan, and the checker still reports clean ***" % ext))
        if not hit:
            bad += 1
    return rows, bad


def check_registry_router_agreement():
    """The ledger's `rely` SCOPE and the router's `/rely` PREFIXES must be the same set.

    ⚠⚠ TWO HAND-MAINTAINED LISTS DESCRIBING ONE FACT, WHICH IS THE SHAPE THIS FILE EXISTS FOR.
    `batch.ROUTING` says which prefixes route to `/rely`; `required.v2.json`'s `types.rely.scope`
    says which paths that step is ACCOUNTABLE for. An exemption is priced on the replacement gate
    actually covering the files — `batch.py`: *"That re-route is the entire warrant for the
    exemption."* — so a prefix in the router and absent from the scope is an exemption nobody pays
    for, and the ledger reports the gate green over files it never counted.

    ⚠ MEASURED, NOT THEORISED, AND TWICE ON ONE DAY. 2026-09-01: `tools/process/` had been in
    ROUTING, in `EXEMPT_PREFIXES`, and warranted by `check_exemption_completeness` for eleven days
    while the registry scope listed `tools/verify/*` alone — so `coverage_gap` for `rely` returned
    63 paths, none of them the ones the prose gates had excluded on its behalf. The fix for THAT
    added `tools/process/*` and missed `.github/workflows/*`, the third routed prefix, **in the same
    commit whose own note warned that a third prefix would inherit the identical hole**. A sentence
    telling the next person to keep two lists equal was written and broken by its author inside one
    commit. That is the whole argument for deriving the obligation instead of restating it.

    ⚠ DIRECTION MATTERS AND BOTH ARE REPORTED. Router-not-in-scope is the fail-open (exempt,
    unpaid). Scope-not-in-router is the reverse: the step is held accountable for files nothing
    routes to it, which cannot let bad work through but makes the step permanently unsatisfiable.
    Neither is silent."""
    import importlib
    import json as _json
    import batch
    importlib.reload(batch)

    rows, bad = [], 0

    def row(label, ok, verdict):
        nonlocal bad
        if not ok:
            bad += 1
        rows.append((label, ok, verdict))

    # The router's side: every ROUTING pattern whose gate is `/rely`, as a bare prefix.
    routed = set()
    for pat, gate, _why in batch.ROUTING:
        if gate != "/rely":
            continue
        p = pat.pattern.lstrip("^").replace("\\.", ".").rstrip("/")
        routed.add(p.lower())

    # The registry's side: `types.rely.scope`, with the trailing glob removed.
    reg_path = os.path.join(BASE, "required.v2.json")
    try:
        with io.open(reg_path, encoding="utf-8") as fh:
            reg = _json.load(fh)
        scope = reg["types"]["rely"]["scope"]
    # ⚠ TypeError too: a registry that parses to a LIST, or `scope: null`, subscripts wrongly rather
    #   than raising KeyError. The process still failed closed without it, but through `main`'s
    #   bare `finally` — so the designed row and its remedy text never printed, which is a checker
    #   that is right and unreadable. RLY42-3.
    except (OSError, ValueError, KeyError, TypeError) as e:
        # ⚠ FAILS CLOSED. An unreadable registry must not read as "the two agree".
        row("registry readable", False,
            "*** could not read types.rely.scope from required.v2.json (%s) — this check cannot "
            "pass on an absent input ***" % e)
        return rows, bad
    declared = {s[:-2].rstrip("/").lower() if s.endswith("/*") else s.rstrip("/").lower()
                for s in scope}

    for p in sorted(routed - declared):
        row("routed, NOT in rely scope: %s" % p, False,
            "*** ROUTED TO /rely AND OUTSIDE ITS DECLARED SCOPE — the prose gates exempt this "
            "prefix on the strength of /rely covering it, and the ledger does not count it. Add "
            "'%s/*' to types.rely.scope in required.v2.json ***" % p)
    for p in sorted(declared - routed):
        row("in rely scope, NOT routed: %s" % p, False,
            "*** DECLARED SCOPE WITH NO ROUTER ENTRY — /rely is held accountable for files nothing "
            "routes to it, so the step cannot be satisfied. Add it to batch.ROUTING or drop it "
            "from the scope ***")
    if not (routed ^ declared):
        row("prefix lists agree", True,
            "%d prefix(es), same set both sides: %s" % (len(routed), ", ".join(sorted(routed))))

    # ── THE PREFIX COMPARISON ABOVE IS A PROXY. THE PROPERTY IS A SET OF PATHS. ───────────────
    #
    # ⚠⚠ ADDED 2026-09-18 AFTER A /rely ROUND GOT THIS CHECK TO PRINT `router and registry agree`,
    # EXIT 0, BYTE-IDENTICAL OUTPUT, OVER A `rely` ENTRY CARRYING
    # `scope_exclude: ["tools/verify/*", "tools/process/*"]` — the two directories the whole prose-gate
    # exemption is priced on. Everything above reads `types.rely.scope` and NOTHING ELSE, so it
    # watched the one key an honest editor would move and none of the three a careless one would.
    # `scope_exclude` has measured force (on `editorial`: 160 scope-matched paths, ledger
    # `applies_to` 122), so one key withdrew rely's accountability invisibly to its own control.
    #
    # ⭐ THE LESSON IS THIS FILE'S OWN, RESTATED: every instance of warrant-satisfied-while-empty
    # here tested a STAND-IN for the property instead of the property — a sampling, a narrowing, a
    # three-probe set, unchecked regex flags, a routing PATTERN for enforcement. A prefix STRING is
    # the same error: accountability is the SET OF PATHS the step answers for, and `scope_exclude`
    # subtracts from that set without touching any prefix. **Narrowing the proxy would be the
    # failure repeating; this leg ADDS the observation.**
    #
    # ⛔⛔ "ADDS", NOT "REPLACES" — DO NOT RETIRE THE PREFIX ROWS ABOVE AS A SUPERSEDED PROXY.
    # An earlier draft of this comment said "replaces", which invites deleting them.
    #
    # THE HAZARD, stated as what was measured and by whom, because the two measurements DISAGREE and
    # the disagreement is the reason to keep both legs rather than a reason to trust one:
    #   · /rely round 2 reported a co-ordinated narrowing — `batch.ROUTING` and `rely.scope` moved
    #     TOGETHER — leaving the PATH rows green at 72/114 while `EXEMPT_PREFIXES` still exempted
    #     all of `tools/`: 42 files exempt and unpriced, the 2026-09-01 hole verbatim.
    #   · Reproducing it here 2026-09-18, narrowing both to `tools/verify/`, BOTH legs fired
    #     (2 prefix rows, 1 path row at 42). ⚠ SO THE STRONGER CLAIM — "only the prefix rows catch
    #     this" — IS NOT REPRODUCED HERE AND IS NOT ASSERTED. The exact construction matters and I
    #     did not recover theirs.
    # ⭐ EITHER WAY THE INSTRUCTION IS THE SAME, and it does not depend on which measurement is
    # right: a co-ordinated narrowing shrinks BOTH SIDES OF THE PATH COMPARISON IN STEP, which is
    # the one thing a same-source set comparison structurally cannot see, while the prefix rows read
    # the router's declared prefixes and do not move with it. The path rows catch a `scope_exclude`
    # carve of a SINGLE file, which no prefix string can express. Neither dominates. Delete either
    # and you reopen the case it was the only one to see — and `EXEMPT_PREFIXES` is a THIRD surface
    # that neither leg reads, which is why `check_exemption_surface` exists beside both.
    # ⛔⛔ THE ZERO POINT, AND IT IS CHECKED BEFORE ANYTHING IS COMPARED. Both sets below are carved
    # out of this ONE list, so an empty `tracked` makes every set difference empty and "the two
    # agree" is VACUOUSLY TRUE — green, exit 0, over a run that observed nothing. Found by /rely
    # 2026-09-18 round 2 against the leg written in round 1 to fix a DIFFERENT vacuity in the same
    # function: the round-1 fix replaced a proxy with the property and then inherited a fail-open
    # through its INPUT instead of its registry key. ⚠ `common.index_blobs()` now fails closed on a
    # git error (`check=True`), so reaching here with nothing means a genuinely empty index — which
    # this repository cannot have. Both halves are kept: the helper refuses to invent an empty
    # answer, and this leg refuses to CONCLUDE from one.
    try:
        tracked = sorted(common.index_blobs().keys())
    except (OSError, subprocess.SubprocessError) as e:
        row("index readable", False,
            "*** could not read the git index (%s) — this leg compares two sets carved from it, "
            "and an unreadable index makes them trivially equal. It CANNOT pass on absent input ***"
            % e)
        return rows, bad
    if not tracked:
        row("index non-empty", False,
            "*** the git index lists NO tracked paths — every set difference below would be empty "
            "and this leg would report agreement having observed nothing. Refusing to conclude ***")
        return rows, bad

    def _matches(globs, path):
        return any(fnmatch.fnmatch(path, g) for g in (globs or []))

    rely_cfg = reg["types"]["rely"]
    routed_paths = {p for p in tracked
                    if any(pat.search(p) for pat, gate, _w in batch.ROUTING if gate == "/rely")}
    accountable = {p for p in tracked
                   if _matches(rely_cfg.get("scope"), p)
                   and not _matches(rely_cfg.get("scope_exclude"), p)}

    only_routed = routed_paths - accountable
    only_account = accountable - routed_paths
    if only_routed:
        row("PATHS routed to /rely that it does not answer for: %d" % len(only_routed), False,
            "*** %d FILE(S) ROUTE TO /rely AND ARE OUTSIDE ITS ACCOUNTABILITY — the prose gates "
            "exempt them on the strength of /rely covering them, and the ledger counts none of "
            "them. First few: %s. Check types.rely.scope AND types.rely.scope_exclude ***"
            % (len(only_routed), ", ".join(sorted(only_routed)[:6])))
    if only_account:
        row("PATHS in rely accountability that nothing routes: %d" % len(only_account), False,
            "*** %d FILE(S) THE LEDGER HOLDS /rely ACCOUNTABLE FOR WITH NO ROUTER ENTRY — the step "
            "cannot be satisfied over them. First few: %s ***"
            % (len(only_account), ", ".join(sorted(only_account)[:6])))
    if not (only_routed or only_account):
        row("router and registry agree ON PATHS", True,
            "%d tracked path(s), identical set both sides, computed through scope AND scope_exclude"
            % len(routed_paths))

    # ── AND FAIL CLOSED ON A NARROWING KEY THIS LEG DOES NOT UNDERSTAND. ──────────────────────
    #
    # ⚠ AN ALLOWLIST, DELIBERATELY, AND THE REASON IS THIS PROJECT'S OWN MEASURED RULE: a DENYLIST
    # is porous by construction — every fix closes the cut its author thought of, and `R-TRUNC`
    # recorded 15 of 19 filters walking straight through one. Enumerating the narrowing keys we
    # know about (`scope_exclude`, `actions`, `when`) would go stale silently the day a new one is
    # added. So: every non-note key in the `rely` entry must be RECOGNISED, or this fails.
    # Adding a key to the registry then forces a decision about whether it narrows accountability,
    # which is the decision that was skipped here.
    # HANDLED — this leg reads them and the path sets above account for them.
    HANDLED = {"scope", "scope_exclude"}
    # INERT for path accountability: they bear on HOW the step is judged, never on WHICH paths it
    # answers for. Each was checked against the registry's own key vocabulary before being listed.
    INERT = {"family", "module", "reason", "approved_modules", "switches", "min_coverage"}
    #
    # ⛔ `actions` AND `when` ARE DELIBERATELY IN NEITHER SET, AND THAT IS THE POINT OF THIS ROW.
    # They narrow APPLICABILITY rather than paths — `actions: []` makes the step NOT_APPLICABLE and
    # owing nothing, while every path set computed above is unchanged — so the comparison cannot
    # see them. ⚠ AN EARLIER DRAFT OF THIS VERY LEG LISTED THEM AS "recognised", WHICH WAS THE
    # SKIPPED DECISION THIS ALLOWLIST EXISTS TO FORCE, COMMITTED INSIDE THE FIX FOR IT. Caught by
    # mutation: `actions: []` passed a leg written the same hour to stop exactly that move.
    # `rely` carries neither key today, so this row is green until someone adds one — at which
    # point it stops and demands the decision rather than modelling it wrong.
    unknown = sorted(k for k in rely_cfg
                     if not k.startswith("_") and k not in (HANDLED | INERT))
    if unknown:
        row("key(s) in types.rely this leg cannot account for", False,
            "*** %s — the path sets above are computed from `scope` and `scope_exclude` ALONE. "
            "These keys are not modelled here: `actions` and `when` narrow WHEN the step applies "
            "(`actions: []` owes nothing while every path set is unchanged), and an unrecognised "
            "key may do anything. THIS LEG CANNOT PASS WHILE UNSURE. Either model the key here, or "
            "add it to INERT having confirmed it does not narrow accountability ***"
            % ", ".join(unknown))
    else:
        row("every types.rely key is accounted for", True,
            "%d non-note key(s): %d handled, the rest inert for path accountability"
            % (sum(1 for k in rely_cfg if not k.startswith("_")),
               len(HANDLED & set(rely_cfg))))
    return rows, bad


# ═══ PROPERTY — the registry's SCOPE and the CHECKER'S ENUMERATION are one policy ═════════════

# ⚠⚠ THERE IS NO LIST HERE ANY MORE, AND ITS ABSENCE IS THE DESIGN. Two `/rely` rounds killed the
# list-based versions, and both times the defect was in the CLASSIFICATION rather than in the
# comparison it fed:
#   · round 1 (RLY64-1) — a hand-written tuple whose `len()` was printed as *"N of the registry's
#     steps use common.targets()"*: a classification presented as a measurement, in the row whose
#     stated job is to stop narrowness reading as coverage, with the inverse never computed.
#   · round 2 (BLOCKING-1) — the fix added `_TARGETS_CALLERS_ACKNOWLEDGED`, **a waiver the blocked
#     party grants itself by editing one tuple in the same file**, and the reviewer EXECUTED the
#     route the row's own remediation text recommended: acknowledge everything and the leg judges
#     zero steps while printing *"no unclassified caller"* as ok, with the disclosure rows gone and
#     no count printed. `required.v2.json`'s `_approved_modules` names that decay verbatim, and the
#     same commit fixed it for pins while reintroducing it one file over.
#   · round 2 (BLOCKING-2) — the AST matcher recognised ONE of five call syntaxes, and the error
#     direction INVERTED: the substring scan it replaced failed CLOSED (noisy false positives), the
#     parse version failed OPEN (silent false negatives) — the condition its docstring claimed to
#     close, in the established local idiom (`from common import X`, 8 modules).
#
# ⭐⭐ SO STOP ASKING WHO CALLS WHAT AND ASK EACH PRODUCER WHAT IT SCANS. A module that exposes a
# zero-argument `targets()` can simply be RUN, and its answer IS its scan set — no syntax to parse,
# no judgement to record, nothing to waive, and the "shared enumerator" concept disappears from
# this leg entirely because each step is compared against ITS OWN surface. `CLAUDE.md`: *prefer a
# detector whose verb is RUN over one whose verb is READ* — across ~20 agent runs every BEDROCK
# finding came from executing something.
# ⚠ WHAT IT COSTS, STATED: a producer that does not expose `targets()` cannot be asked, and is
# OUT OF REACH rather than passing. That set is counted and named on every run.


def _enum_types(surface):
    """The extensions a surface actually contains, DERIVED from that surface.

    ⚠ Was a hardcoded `{'.lean', '.py', '.md'}` — a copy of `common.GLOBS`' type universe living
    inside the guard written to stop that policy being copied (`/rely` RLY64-6). Round 2 confirmed
    by execution that the derived set equals the hardcoded one and misattributes no path, and that
    it is NOT circular: the extensions partition paths ALREADY known to be outside the surface, so
    nothing is classified by the set it was drawn from."""
    return frozenset(os.path.splitext(rel)[1] for rel in surface)


def _producer_surfaces(types):
    """ASK each registry step's producer what it enumerates. Returns `(measured, unreachable)`.

    `measured` is `{step: (module, frozenset_of_rels)}` for every step whose declared producer
    exposes a callable `targets()` taking no required arguments — its answer is its scan set,
    measured by CALLING it. `unreachable` is `[(step, module, why)]` for the rest.

    ⚠⚠ IMPORTING A PRODUCER IS ESTABLISHED PRACTICE HERE, not a new hazard: this file already does
    `import batch; importlib.reload(batch)` for the router property, and every checker guards its
    `main()` behind `__name__`. A module whose import has side effects is a defect in that module.

    ⛔ FAILS CLOSED ON EVERY UNKNOWN. An import error, a `targets` that is not callable, or one
    that raises when called all land in `unreachable` WITH THE REASON — never in `measured`, and
    never silently dropped. A producer this leg cannot interrogate must not read as one it
    interrogated and cleared; that distinction is the entire content of `R-ZERONULL`."""
    import importlib
    import inspect

    measured, unreachable = {}, []
    for step, entry in sorted(types.items()):
        mod = entry.get("module")
        if not isinstance(mod, str) or not mod.endswith(".py"):
            continue                      # review steps declare a .md brief; not a scanner at all
        name = os.path.splitext(os.path.basename(mod))[0]
        try:
            m = importlib.import_module(name)
        except Exception as e:            # noqa: BLE001 — any import failure is "cannot ask"
            unreachable.append((step, mod, "import failed: %s" % type(e).__name__))
            continue
        fn = getattr(m, "targets", None)
        if fn is None or not callable(fn):
            unreachable.append((step, mod, "exposes no callable `targets()`"))
            continue
        try:
            required = [p for p in inspect.signature(fn).parameters.values()
                        if p.default is inspect.Parameter.empty
                        and p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD)]
        except (TypeError, ValueError):
            unreachable.append((step, mod, "`targets` signature is not introspectable"))
            continue
        if required:
            unreachable.append((step, mod, "`targets()` needs %d argument(s); this leg cannot "
                                           "supply them without guessing" % len(required)))
            continue
        try:
            rels = frozenset(rel for _p, rel in fn())
        except Exception as e:            # noqa: BLE001 — a producer that raises is unmeasured
            unreachable.append((step, mod, "`targets()` raised %s" % type(e).__name__))
            continue
        measured[step] = (mod, rels)
    return measured, unreachable


def _enumerator_surface():
    """The set of repo-relative paths `common.targets()` actually yields."""
    import vendored
    return {rel for _p, rel in common.targets(is_vendored=vendored.is_vendored)}


def _tracked_paths():
    """Every tracked path, as `common.tracked_md` gets its own list — one definition, reused."""
    rc, out = sh("git", "ls-files")
    if rc != 0:
        raise OSError("git ls-files failed: %s" % out.strip()[:200])
    return sorted(p for p in out.split("\n") if p.strip())


def _scope_paths(entry, universe):
    """(declared, paths) for one registry entry, expanded over `universe`.

    An ABSENT `scope` is NOT an empty scope and must never render as one: the registry's stated
    default is REQUIRED_FOR_ALL_ACTIONS, so absence claims EVERY tracked path. `declared` carries
    that difference out to the caller instead of collapsing it into the path set -- `R-ZERONULL`,
    whose whole content is that the empty branch must differ in VALUE and not merely in message."""
    scope = entry.get("scope")
    declared = scope is not None
    pats = scope if declared else ["*"]
    excl = entry.get("scope_exclude", []) or []
    # ⚠ `fnmatchcase`, NOT `fnmatch`. On Windows `fnmatch` normalises case, so a mis-cased scope
    # like `zeroparadox/*.lean` selected 221 paths here while git — which is case-sensitive about
    # tracked names — matches none. The leg would then compute a demand the registry does not
    # actually make, on the platform this project runs on. `/rely` RLY64-7, no live instance.
    sel = {r for r in universe
           if any(fnmatch.fnmatchcase(r, p) for p in pats)
           and not any(fnmatch.fnmatchcase(r, p) for p in excl)}
    return declared, sel


def check_registry_enumerator_agreement():
    """`DC-64` — what a checker EXAMINES and what the registry says it examines are two copies
    of one policy, and while they agree nothing shows.

    ⚠⚠ THE FAILURE IS NOT A FALSE PASS, IT IS AN UNHEALABLE DEMAND. A verdict binds
    `(step, path, git_blob_id)`. If the registry's scope for a step contains a path that step's own
    producer never enumerates, no run of that checker can ever record a verdict there -- so the
    moment anything asks for one (staleness, the ratchet, `min_coverage`) the row is owed and
    cannot be filled BY ANY ROUTE. `common.REPO` derives from `Path(__file__)`, so whichever copy
    runs reads the tree it lives in and no invocation fixes it.

    ⭐ THE MEASURED INSTANCE, `HEALWT-1`, 2026-09-25. `REGDESC-1` removed `register.md` from
    `common.SKIP_NAMES` -- a WIDENING, and the safe direction. The tip's records then covered
    `register.md`; `ce32401a` carries a checker build that skips the path, four steps went STALE,
    and the push was refused with nothing able to clear it. ⚠ IT WAS NOT A WORKTREE ARTEFACT:
    probed at the ref, the tree's own checkers enumerated 416 paths with `register.md` absent and
    `ledger_subjects` skipped ZERO. The same run from the main checkout fails identically.

    ⛔⛔ THE FIX THIS LEG MUST NOT BE, and it was proposed and retracted once already: transcribing
    `common.GLOBS` into `required.v2.json`. That is a second copy of the very policy that just
    broke, one level up, and the next skip-list edit reopens it silently. `DC-64` names the only
    two honest options -- ONE SOURCE (the checker derives its surface from the registry) or A TEST
    asserting the two agree. This is the test, and `R-NOCONV` binds it to the same change.

    ⚠ WHAT THIS LEG DOES NOT DO, stated because a narrow check read as a broad one is this file's
    recurring defect: it does not run the RANGE test. `DC-64`'s detector -- for each commit in
    `origin/<branch>..HEAD`, does the post-edit scope contain a path that commit's own checker
    build would skip -- answers a question about HISTORY and belongs BEFORE a widening edit, not in
    a prepush leg. This leg answers the present-tense half only: do the two definitions agree
    TODAY. A green row here is not evidence that a range is healable.

    ⚠⚠ AND IT COMPARES A **MODEL** OF THE REGISTRY'S DEMAND, NOT THE DEMAND ITSELF. The scope sets
    here are expanded from `scope` and `scope_exclude` in this file; the ledger computes its own
    `applies_to`, and the two can disagree. Measured by `/rely` 2026-09-26 (RLY64-5): `adversary`
    and `editorial` expand to provably IDENTICAL 122-path sets here, while the ledger reports
    `adversary applies_to 121`. So a step-specific narrowing lives somewhere outside
    `required.v2.json` — the registry names two candidate mechanisms itself, the server's key
    whitelist (*'a key absent from that whitelist is invisible to every rule downstream no matter
    what this file says'*) and the harness-owned loop-break register. **The direction is
    conservative — this leg over-states the demand rather than under-stating it, so a stranding it
    reports is real and one it misses is possible** — but a row here is evidence about the FILE,
    and `coverage_gap` is the authority on what the ledger will actually ask for."""
    rows, bad = [], 0

    def row(label, ok, verdict):
        nonlocal bad
        if not ok:
            bad += 1
        rows.append((label, ok, verdict))

    reg_path = os.path.join(BASE, "required.v2.json")
    try:
        with io.open(reg_path, encoding="utf-8") as fh:
            reg = json.load(fh)
        types = reg["types"]
        if not isinstance(types, dict):
            raise TypeError("types is %s, not an object" % type(types).__name__)
    except (OSError, ValueError, KeyError, TypeError) as e:
        # ⚠ FAILS CLOSED, and for the reason RLY42-3 records on the sibling leg: an unreadable
        # registry must not read as "the two agree". TypeError is caught with the rest because a
        # registry that parses to a LIST subscripts wrongly rather than raising KeyError.
        row("registry readable", False,
            "*** could not read types from required.v2.json (%s) — this check cannot pass on an "
            "absent input ***" % e)
        return rows, bad

    try:
        universe = _tracked_paths()
        surface = _enumerator_surface()
    except Exception as e:                                    # noqa: BLE001 - fail closed on any
        row("enumeration readable", False,
            "*** could not compute the scan surface (%s) — a leg that cannot see the enumerator "
            "must not report agreement ***" % e)
        return rows, bad

    # ── LEG 1 — the BLOCKING subset test, over steps that DECLARE a scope ────────────────────
    #
    # The property: scope ⊆ surface. A path in scope and outside the surface is a demand the
    # producer cannot satisfy at any commit.
    # THE VERDICT FUNCTION, factored out so the CONTROL below can call the SAME CODE. A control
    # that re-implements the comparison it is checking tests a stand-in, which is the single
    # defect shape this file records most often.
    measured, unreachable = _producer_surfaces(types)

    def _subset_verdict(entry, surf):
        _declared, scope = _scope_paths(entry, universe)
        # ⚠⚠ ZERO IS A THIRD ANSWER, NOT THE SATISFIED ONE. A declared scope that selects NO
        # tracked path makes the subset test vacuously true, and an earlier version returned the
        # satisfied value with the affirmative wording *"0 in-scope path(s), every one
        # enumerable"* — same VALUE as a real pass, differing only in a message nobody reads.
        # That is `R-ZERONULL` exactly, and it was reachable three ways, all executed by `/rely`
        # 2026-09-26 (RLY64-2): a scope naming an untracked path, `scope_exclude: ["*"]`, and a
        # directory-style glob `ZeroParadox/` that matches nothing because these are file paths.
        # It ALSO suppressed the leg's own honesty row, because the step then counted as a
        # declared subject. A glob selecting nothing is a broken declaration — a typo or a dead
        # path — and it must not certify the step it names.
        if not scope:
            return False, (
                "*** SCOPE SELECTS ZERO TRACKED PATHS — the subset test is VACUOUS here and this "
                "is NOT a pass. A declared `scope` matching nothing is a dead glob or a typo: the "
                "step claims a universe it can never be measured against, and every coverage "
                "number computed for it is 0 of 0. Fix the glob or remove the declaration ***")
        stranded = sorted(scope - surf)
        if not stranded:
            return True, "%d in-scope path(s), every one enumerable" % len(scope)
        skip_str = [r for r in stranded if os.path.splitext(r)[1] in _enum_types(surf)]
        return False, (
            "*** %d PATH(S) DEMANDED AND NEVER ENUMERATED — no run of this checker can record a "
            "verdict there, so the row is owed and unfillable by any route. %d of them carry an "
            "extension the enumerator DOES handle, which means a skip list is dropping them "
            "(SKIP_NAMES / SKIP_DIRS / vendored). First: %s. Fix the disagreement at ONE source — "
            "do NOT copy common.GLOBS into the registry (DC-64) ***"
            % (len(stranded), len(skip_str), ", ".join(stranded[:5])))

    # ⛔⛔ THE FLOOR, AND IT BLOCKS. `/rely` round 2 (BLOCKING-1) executed a route that left the
    # leg judging ZERO steps while every row still printed ok — the waiver-to-vacuity path. There
    # is no waiver any more, but the vacuous state is still reachable (every producer failing to
    # import would do it), so the floor is asserted DIRECTLY instead of being a property of the
    # configuration. A leg that measured nothing has not passed.
    if not measured:
        row("producers measured", False,
            "*** NO PRODUCER COULD BE ASKED WHAT IT SCANS — %d step(s) unreachable and none "
            "measured, so every comparison below judged nothing. This is a FAILURE of the leg, "
            "not a clean tree: %s ***"
            % (len(unreachable), "; ".join("%s (%s)" % (s, w) for s, _m, w in unreachable[:4])))
        return rows, bad

    declared_steps = []
    for step, (_mod, surf) in sorted(measured.items()):
        is_declared, _scope = _scope_paths(types[step], universe)
        if not is_declared:
            continue
        declared_steps.append(step)
        ok, verdict = _subset_verdict(types[step], surf)
        row("scope ⊆ enumeration: %s" % step, ok, verdict)

    # ⚠⚠ A BLOCKING LEG WITH NO SUBJECTS MUST SAY SO, NOT PASS. Today no measured step declares a
    # scope, so the loop above has nothing to judge and `bad` stays 0 for a reason that has nothing
    # to do with the property holding. Silence here would be the enumerator-found-nothing defect
    # this project has recorded repeatedly; the controls below are what keep the leg honest.
    if not declared_steps:
        # ⛔⛔ THE INTERSECTION IS STRUCTURALLY ZERO, MEASURED 2026-09-26 BY `/rely` ROUND 3, AND
        # SAYING SO IS THE POINT OF THIS ROW. The steps that DECLARE a scope are exactly the ones
        # that enumerate privately and expose no `targets()`; the ones that can be asked are
        # exactly the ones whose surface is the shared one and so declare none. The two properties
        # are ANTI-CORRELATED by construction, so this branch is not a temporary state that a
        # future registry edit clears — it is where this comparison lives.
        # ⭐ SO THE BLOCKING CLAIM MOVED OUT OF THIS LEG ENTIRELY. `check_enumeration_widening_
        # strands` is DC-64's own detector, it has live subjects, and it reproduces `HEALWT-1`
        # (controlled: 18 steps stranded on `register.md`, `check_hashes` among them). This leg
        # keeps a verdict function with controls proving it discriminates, plus the per-producer
        # disclosure below — which is the half that actually moved under simulation.
        row("declared-scope subjects", True,
            "NONE, AND STRUCTURALLY SO — of the %d producer(s) that can be asked, not one declares "
            "a `scope`, and the %d step(s) that declare one cannot be asked. The intersection is "
            "empty by construction, not by accident. ⚠ THIS LEG THEREFORE BLOCKS NOTHING TODAY AND "
            "IS NOT CLAIMED TO: the blocking half of DC-64 is `a widening strands no commit the "
            "range must satisfy`, which is the detector that has subjects. What remains here is a "
            "discriminating verdict function (controls below) and the disclosure that follows."
            % (len(measured), len(unreachable)))

    # ── THE MUST-FIRE CONTROL — synthetic, in-process, mutates nothing ──────────────────────
    #
    # ⚠ A leg whose subjects are all absent is exactly where a broken detector hides. This plants a
    # scope naming a path that CANNOT be in the surface and asserts the comparison flags it. It
    # runs on every invocation rather than only under `--selftest`, because the vacuity it guards
    # against is the everyday state of leg 1, not a test-time condition.
    # ⚠ BOTH HALVES, because a control with only a must-fire half is half-tested — this file has
    # had to learn that three times, once inside the control written to stop the recurrence. The
    # subjects are DERIVED from the live sets rather than hardcoded: a named path can change side
    # (`register.md` left SKIP_NAMES in September), and a control that silently stops testing what
    # it claims is worse than none.
    _unreachable = sorted(set(universe) - surface)
    _reachable = sorted(surface)

    # ⚠ PREFER A **SKIP**-STRANDED SUBJECT. `sorted(universe - surface)[0]` is `.claude/settings.json`,
    # stranded by FILE TYPE — but `HEALWT-1` was `register.md`, stranded by a SKIP LIST, and that is
    # the half of the message the docstring calls DC-64's failure mode. A control that can never
    # select that half leaves it untested (`/rely` RLY64-3). The row says which kind it drew.
    _skip_stranded = [r for r in _unreachable
                      if os.path.splitext(r)[1] in _enum_types(surface)]
    _probe = _skip_stranded[0] if _skip_stranded else (_unreachable[0] if _unreachable else None)
    _kind = "SKIP-stranded" if _skip_stranded else "TYPE-stranded (no skip-stranded path exists)"

    if _probe is not None:
        _ok, _ = _subset_verdict({"scope": [_probe]}, surface)
        row("control MUST FIRE: unenumerable path in scope", not _ok,
            "a scope naming `%s` (%s) is flagged by the SAME verdict function leg 1 uses"
            % (_probe, _kind) if not _ok else
            "*** DETECTOR BROKEN — a scope naming `%s`, which the enumerator provably never "
            "yields, was reported as fully enumerable. Every green row above is meaningless ***"
            % _probe)
    else:
        row("control MUST FIRE: unenumerable path in scope", False,
            "*** NO SUBJECT — every tracked path is enumerable, so the must-fire half could not "
            "be exercised. That is not a pass: an untested detector is an unknown one ***")

    # ⚠ THE EMPTY-SCOPE STATE HAS ITS OWN CONTROL, because it is the one `/rely` reached three
    # different ways and the leg answered affirmatively each time. `scope_exclude` is also the
    # half of `_scope_paths` neither other control touches (RLY64-4).
    _ok_empty, _ = _subset_verdict({"scope": ["*"], "scope_exclude": ["*"]}, surface)
    row("control MUST FIRE: scope excluded to nothing", not _ok_empty,
        "a scope of `*` cancelled by `scope_exclude: [\"*\"]` selects zero paths and is REFUSED "
        "rather than certified — the vacuous-pass route, and it exercises scope_exclude"
        if not _ok_empty else
        "*** DETECTOR BROKEN — a scope selecting ZERO tracked paths was reported satisfied. This "
        "is the R-ZERONULL vacuous pass and it makes every green row above meaningless ***")

    if _reachable:
        _ok, _ = _subset_verdict({"scope": [_reachable[0]]}, surface)
        row("control MUST SUPPRESS: enumerable path in scope", _ok,
            "a scope naming `%s` — enumerated — is NOT flagged, so the test discriminates rather "
            "than always firing" % _reachable[0] if _ok else
            "*** FALSE POSITIVE — a scope naming `%s`, which the enumerator DOES yield, was "
            "reported stranded. The leg would block on correct configuration ***" % _reachable[0])
    else:
        row("control MUST SUPPRESS: enumerable path in scope", False,
            "*** NO SUBJECT — the enumerator yielded nothing at all, which is itself the failure "
            "this property exists to catch ***")

    # ── LEG 2 — the UNDECLARED-scope disclosure, non-blocking, counted every run ─────────────
    #
    # ⛔ WHY THIS DOES NOT BLOCK, and it is a judgement worth stating rather than a softening.
    # With `scope` absent the registry's strict default claims EVERY tracked path for these steps.
    # That is a claim nobody made deliberately — `R-ZERONULL`'s shape, where absence and "all"
    # render identically — so the resulting difference is an artefact of the default, not a
    # decision that went wrong. Blocking on it would refuse every push today over a pre-existing
    # condition, and the obvious way to clear it is to declare a scope copied from `common.GLOBS`,
    # which is the ONE fix DC-64 forbids. So it is DISCLOSED with a number on every run, per
    # `R-NOCONV`: a downgraded leg prints its count.
    # ⚠ THE REMEDY IS NOT "declare a scope". It is to decide, deliberately, whether these steps
    # SHOULD answer for the 110 — and if they should not, whether the registry's default is the
    # right one for a step whose producer is a text scanner.
    for step, (_mod, surf) in sorted(measured.items()):
        is_declared, scope = _scope_paths(types[step], universe)
        if is_declared:
            continue
        stranded = sorted(scope - surf)
        by_skip = [r for r in stranded if os.path.splitext(r)[1] in _enum_types(surf)]
        row("undeclared scope (disclosed, not blocking): %s" % step, True,
            "scope defaults to ALL %d tracked path(s); this producer's own `targets()` yields %d; "
            "%d unreachable — %d by FILE TYPE the scanner never opens, %d dropped by a SKIP "
            "despite a handled extension%s"
            % (len(scope), len(surf), len(stranded), len(stranded) - len(by_skip), len(by_skip),
               (" (%s)" % ", ".join(by_skip[:6])) if by_skip else ""))

    # ── THE REACH OF THIS PROPERTY — MEASURED, with both halves counted every run ────────────
    #
    # ⚠⚠ THIS ROW HAS BEEN THE DEFECT TWICE AND BOTH TIMES FOR THE SAME REASON: it asserted
    # something it had not computed. Round 1 printed `len()` of a hand-written tuple as *"N of the
    # registry's steps use common.targets()"* and named `check_poles`, which is not a registry
    # type. Round 2's fix then shipped a self-granting waiver and an AST matcher that recognised
    # one call syntax of five, failing OPEN. **Neither number is asserted now** — a producer is in
    # `measured` because it was CALLED and answered, and in `unreachable` because asking it failed,
    # with the reason attached. There is nothing left here to keep in sync and nothing to waive.
    row("producers measured by asking them", True,
        "%d producer(s) answered `targets()` and were compared against their OWN scan set: %s"
        % (len(measured), ", ".join("%s (%d path(s))" % (s, len(f)) for s, (_m, f)
                                    in sorted(measured.items()))))

    # ⚠ THE LIMIT IS A SEPARATE CLAIM FROM THE COUNT, and it is DISCLOSED rather than blocking: a
    # producer with no uniform way to be asked is a fact about that checker, not a registry defect.
    # `R-NOCONV` — a leg that does not block prints its count on every run.
    if unreachable:
        row("producers this leg could NOT ask (disclosed, not blocking)", True,
            "%d step(s) out of reach, each with the reason asking failed: %s. Their registry "
            "scope is NOT compared here, whatever it says — `check_pov` keeps its own `TARGETS` "
            "and says so in its source; `check_prose`/`check_classes` walk `common.SRC` directly. "
            "This is the same partial-coverage trap common.py records as SCOPE-3 one level down."
            % (len(unreachable),
               "; ".join("%s: %s" % (s, w) for s, _m, w in sorted(unreachable))))
    else:
        row("producers this leg could NOT ask (disclosed, not blocking)", True,
            "none — every registry step declaring a `.py` producer answered `targets()`")

    return rows, bad


# ═══ PROPERTY — a WIDENING must not strand a commit the range still has to satisfy ═══════════

def _pglob(pattern):
    """`pathlib`-style glob → regex. `**/` spans zero or more directories; `*` never crosses `/`.

    ⚠ `fnmatch` CANNOT express this and using it here would be wrong in the dangerous direction:
    `fnmatch('ZeroParadox/Order/Snap.lean', 'ZeroParadox/**/*.lean')` is True only because its `*`
    crosses `/` by accident, and `ZeroParadox/**/*.lean` must ALSO match `ZeroParadox/Top.lean`
    (zero directories), which `fnmatch` gets wrong the other way. `common.GLOBS` is consumed by
    `REPO.glob()`, so the semantics that matter are pathlib's."""
    out, i = [], 0
    while i < len(pattern):
        if pattern.startswith("**/", i):
            out.append("(?:[^/]+/)*")
            i += 3
        elif pattern[i] == "*":
            out.append("[^/]*")
            i += 1
        elif pattern[i] == "?":
            out.append("[^/]")
            i += 1
        else:
            out.append(re.escape(pattern[i]))
            i += 1
    return re.compile("^" + "".join(out) + "$")


def _literal(node):
    """`ast.literal_eval`, but tolerating the `frozenset({...})` / `set({...})` wrapper."""
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
            and node.func.id in ("frozenset", "set") and len(node.args) == 1:
        node = node.args[0]
    return ast.literal_eval(node)


def _enum_config_at(ref):
    """`{GLOBS, SKIP_DIRS, SKIP_NAMES}` read from `tools/verify/common.py` AT `ref`.

    Reading the CONFIG rather than running the old checker is deliberate and is what makes this
    affordable: `common.REPO` derives from `Path(__file__)`, so an old build can only be run by
    checking it out, and the enumeration it would perform is fully determined by these three
    literals plus the vendored allowlist."""
    rc, out = sh("git", "show", "%s:tools/verify/common.py" % ref)
    if rc != 0:
        raise OSError("cannot read common.py at %s" % ref)
    cfg = {}
    # ⚠ A `SyntaxError` IS RE-RAISED AS `ValueError` (`RLY56-3`). The per-commit loop catches only
    # `(OSError, ValueError)`, so an unparsable historical `common.py` escaped it, killed the run
    # before the later properties and the restoration line, and recorded nothing. Converted here, at
    # the one call, so every caller gets a named fail-closed row rather than a traceback, and an
    # unreadable config can never be read as an unchanged one (`R-ZERONULL`).
    try:
        tree = ast.parse(out)
    except SyntaxError as e:
        raise ValueError("common.py at %s does not parse (%s, line %s)" % (ref, e.msg, e.lineno))
    for node in tree.body:
        if not isinstance(node, ast.Assign) or len(node.targets) != 1:
            continue
        tgt = node.targets[0]
        if isinstance(tgt, ast.Name) and tgt.id in ("GLOBS", "SKIP_DIRS", "SKIP_NAMES"):
            try:
                cfg[tgt.id] = _literal(node.value)
            except (ValueError, TypeError):
                pass
    missing = {"GLOBS", "SKIP_DIRS", "SKIP_NAMES"} - set(cfg)
    if missing:
        raise ValueError("common.py at %s: could not read %s" % (ref, ", ".join(sorted(missing))))
    # ⚠ THE VENDORED EXEMPTION IS PART OF THE CONFIGURATION (`RLY56-2`). `common.targets()` drops
    # every vendored path, so a commit whose allowlist differs from today's enumerated a different
    # surface even with identical literals above. Carried as text (`None` when the file is absent at
    # `ref`, which is a value of its own) so a change to either input counts as a config change.
    for key, rel in (("VENDORED_PY", "tools/verify/vendored.py"),
                     ("VENDORED_ALLOW", "tools/verify/vendored_files.txt")):
        rc_v, txt = sh("git", "show", "%s:%s" % (ref, rel))
        cfg[key] = txt if rc_v == 0 else None
    return cfg


def _vendored_for(cfg, cfg_now):
    """`is_vendored` as it stood under `cfg`, built from `vendored.py`'s OWN code.

    Same `vendored.py` and same allowlist as today: today's function. Same `vendored.py`, different
    allowlist: today's function reading that commit's allowlist, parsed by `vendored._allowlist()`
    itself. A different `vendored.py` cannot be modelled without re-implementing it, which its
    header forbids, so that raises `ValueError` and the caller fails CLOSED with a named row."""
    import tempfile
    import vendored
    if cfg.get("VENDORED_PY") != cfg_now.get("VENDORED_PY"):
        raise ValueError("vendored.py differs from HEAD's, and its rule cannot be reconstructed "
                         "without re-implementing it")
    if cfg.get("VENDORED_ALLOW") == cfg_now.get("VENDORED_ALLOW"):
        return vendored.is_vendored
    saved_path = vendored.ALLOWLIST
    tmp = None
    try:
        if cfg.get("VENDORED_ALLOW") is None:
            vendored.ALLOWLIST = os.path.join(tempfile.gettempdir(), "guards-absent-allowlist-%d"
                                              % os.getpid())
        else:
            fd, tmp = tempfile.mkstemp(suffix=".txt")
            with io.open(fd, "w", encoding="utf-8") as fh:
                fh.write(cfg["VENDORED_ALLOW"])
            vendored.ALLOWLIST = tmp
        then = vendored._allowlist()
    finally:
        vendored.ALLOWLIST = saved_path
        if tmp:
            os.remove(tmp)

    def is_vendored_then(path, rel=None):
        saved = vendored._CACHE
        vendored._CACHE = then
        try:
            return vendored.is_vendored(path, rel)
        finally:
            vendored._CACHE = saved
    return is_vendored_then


def _scope_dialect_rows(types):
    """`RLY56-4`: refuse a scope pattern the two halves of this property read differently.

    `_scope_paths` matches registry scopes with `fnmatchcase` (the registry's own dialect: `*`
    crosses `/`), and `_surface_from_config` reads `common.GLOBS` with `_pglob` (pathlib's: `**/`
    spans ZERO directories). They agree on every construct except `**`: `ZeroParadox/**/*.lean`
    reaches the top-level `ZeroParadox/*.lean` files on the surface side only. A demand computed
    under a pattern the two sides disagree on is a guess, so this leg will not compute one."""
    hits = sorted((step, p) for step, e in (types or {}).items() if isinstance(e, dict)
                  for key in ("scope", "scope_exclude") for p in (e.get(key) or [])
                  if isinstance(p, str) and "**" in p)
    if hits:
        return [("registry scope dialect", False,
                 "*** %d scope pattern(s) use `**` (%s) — the scope side (fnmatchcase) and the "
                 "surface side (pathlib) select different paths under it, so any stranding computed "
                 "here would be wrong in a direction nobody chose. Write the scope without `**` ***"
                 % (len(hits), ", ".join("%s: %s" % h for h in hits[:4])))]
    return [("registry scope dialect", True,
             "no registry scope uses `**`, the one construct the scope side and the surface side "
             "read differently")]


def _surface_from_config(cfg, universe, is_vendored):
    """The surface `common.targets()` would yield under `cfg`, over today's tracked paths.

    Mirrors `common.targets` exactly: glob-matched paths PLUS every tracked `.md`, minus
    SKIP_NAMES by basename, minus anything under a SKIP_DIR, minus vendored.
    ⚠ The `skip_names` a CALLER passes (its own source and baseline) are deliberately NOT applied
    — this compares the SHARED configuration across commits, and a per-caller skip is constant
    across the range unless that caller changed, which is a different question."""
    globs = [_pglob(g) for g in cfg["GLOBS"]]
    skip_dirs, skip_names = set(cfg["SKIP_DIRS"]), set(cfg["SKIP_NAMES"])
    out = set()
    for rel in universe:
        if not (any(g.match(rel) for g in globs) or rel.endswith(".md")):
            continue
        if os.path.basename(rel) in skip_names:
            continue
        if any(("/" + d + "/") in ("/" + rel) for d in skip_dirs):
            continue
        if is_vendored(os.path.join(REPO, rel.replace("/", os.sep)), rel):
            continue
        out.add(rel)
    return out


def check_enumeration_widening_strands():
    """`DC-64`'s OWN detector: does a widening strand a commit the range must still satisfy?

    ⚠⚠ THIS IS THE LEG WITH LIVE SUBJECTS, AND IT EXISTS BECAUSE THE OTHER ONE HAS NONE.
    `check_registry_enumerator_agreement` compares scope against what a producer enumerates TODAY,
    and three `/rely` rounds established that its blocking half is structurally empty: the steps
    that DECLARE a scope are exactly the ones that enumerate privately, and the ones that can be
    asked declare no scope. Intersection measured 2026-09-26: **zero, by construction.** A test
    that cannot acquire a subject is not a test.

    ⭐ THE PROPERTY, and it is about HISTORY rather than about today: widen the checker's scan set
    and every EARLIER unpushed commit is stranded. The ledger now demands the new path at every
    commit in the range, and those commits carry the OLD checker, which skips it — so the verdict
    is owed and **no route can produce it**, from any checkout. That is `HEALWT-1` exactly:
    `REGDESC-1` removed `register.md` from `common.SKIP_NAMES`, four steps went STALE at
    `ce32401a`, and the push was refused with nothing able to clear it.

    ⛔ IT RUNS BEFORE THE PUSH, WHICH IS WHEN IT CAN STILL BE ACTED ON. `DC-64` says the detector
    *belongs at the moment of widening*; the pre-push hook is the last moment that is still true.

    ⚠ ITS REACH, STATED: it compares the SHARED configuration (`common.GLOBS`, `SKIP_DIRS`,
    `SKIP_NAMES`, and the vendored exemption — `vendored_files.txt` modelled through `vendored.py`'s
    own parser, a changed `vendored.py` refused rather than modelled) across the range. A checker
    that narrows its OWN private skip list is a different question and is NOT covered here — say
    so rather than let the row imply otherwise. A registry scope using `**` is refused
    (`_scope_dialect_rows`), because the two halves of the comparison read it differently."""
    import vendored
    rows, bad = [], 0

    def row(label, ok, verdict):
        nonlocal bad
        if not ok:
            bad += 1
        rows.append((label, ok, verdict))

    try:
        universe = _tracked_paths()
        surface_now = _enumerator_surface()
        cfg_now = _enum_config_at("HEAD")
    except Exception as e:                                    # noqa: BLE001 — fail closed
        row("enumeration readable", False,
            "*** could not read the current enumeration (%s) — a leg that cannot see today's "
            "surface cannot tell whether history diverges from it ***" % e)
        return rows, bad

    # ⛔⛔ THE SELF-CHECK THAT MAKES EVERY ROW BELOW TRUSTWORTHY, and it BLOCKS. The whole leg
    # rests on reconstructing a surface from three literals; if that reconstruction is wrong for
    # TODAY — where the true answer is known, because `common.targets()` can simply be run — then
    # every historical surface it computes is wrong too, and silently. A recipe never checked
    # against a known-good value is a guess, which is the same rule the convergence freeze is
    # priced on.
    rebuilt = _surface_from_config(cfg_now, universe, vendored.is_vendored)
    if rebuilt != surface_now:
        only_rb, only_live = sorted(rebuilt - surface_now), sorted(surface_now - rebuilt)
        row("reconstruction reproduces TODAY's surface", False,
            "*** THE MODEL DISAGREES WITH THE LIVE ENUMERATOR — %d path(s) only in the rebuild, "
            "%d only in `common.targets()`. Every historical surface below would be wrong the same "
            "way, so this leg REFUSES rather than reporting. First divergences: %s | %s ***"
            % (len(only_rb), len(only_live), ", ".join(only_rb[:3]), ", ".join(only_live[:3])))
        return rows, bad
    row("reconstruction reproduces TODAY's surface", True,
        "the config model and the live `common.targets()` agree exactly on %d path(s), so a "
        "surface computed for an older commit is computed the same way" % len(surface_now))

    try:
        with io.open(os.path.join(BASE, "required.v2.json"), encoding="utf-8") as fh:
            types = json.load(fh)["types"]
        if not isinstance(types, dict):
            raise TypeError("types is %s, not an object" % type(types).__name__)
    except (OSError, ValueError, KeyError, TypeError) as e:
        row("registry readable", False,
            "*** could not read types from required.v2.json (%s) — fails closed ***" % e)
        return rows, bad
    for _r in _scope_dialect_rows(types):
        row(*_r)
    if bad:
        return rows, bad

    # THE RANGE. `@{u}` is the branch's own upstream, never a hardcoded name — a pinned `origin/…`
    # would be a second copy of the branch's configuration and would be wrong in a worktree.
    rc, out = sh("git", "rev-list", "@{u}..HEAD")
    if rc != 0:
        row("range resolvable", True,
            "NOT APPLICABLE — no upstream is configured for this branch, so there is no set of "
            "unpushed commits to strand. This is not a pass on the property: nothing was compared.")
        return rows, bad
    commits = [c for c in out.split() if c.strip()]
    if not commits:
        row("unpushed commits in range", True,
            "NONE — the branch is level with its upstream, so no earlier commit can be stranded. "
            "⚠ NOT a pass on the property; there was nothing to test.")
        return rows, bad

    # ⚠ DISTINCT STATE, NOT A PASS: an unchanged config cannot strand anything, and saying so is
    # different from saying the range was examined and found safe. `R-ZERONULL` — the empty answer
    # gets its own value, and here its own row.
    changed = []
    for c in commits:
        try:
            if _enum_config_at(c) != cfg_now:
                changed.append(c)
        except (OSError, ValueError) as e:
            row("config readable at %s" % c[:8], False,
                "*** could not read the enumeration config at this commit (%s) — an unreadable "
                "history entry must not read as an unchanged one ***" % e)
            return rows, bad
    if not changed:
        row("shared enumeration config across the range", True,
            "UNCHANGED across all %d unpushed commit(s), so no widening exists to strand them. "
            "⚠ This is the NOT-APPLICABLE state, not a cleared one — the test acquires subjects "
            "only when `common.GLOBS`/`SKIP_DIRS`/`SKIP_NAMES` actually move." % len(commits))
        return rows, bad

    # THE PROPERTY ITSELF. For every commit whose config differs, which paths does TODAY enumerate
    # that THAT commit would skip — and does any step's scope demand one of them?
    stranded_total = 0
    for c in changed:
        cfg_c = _enum_config_at(c)
        try:
            is_vendored_then = _vendored_for(cfg_c, cfg_now)
        except ValueError as e:
            row("vendored exemption modelable at %s" % c[:8], False,
                "*** %s — so this commit's surface cannot be computed, and an unmodelled vendored "
                "exemption must not read as an unchanged one. Review the range by hand or land the "
                "vendored.py change in a commit no earlier one has to satisfy ***" % e)
            return rows, bad
        surf_then = _surface_from_config(cfg_c, universe, is_vendored_then)
        widened = surface_now - surf_then
        if not widened:
            continue
        for step, entry in sorted(types.items()):
            _declared, scope = _scope_paths(entry, universe)
            hit = sorted(scope & widened)
            if not hit:
                continue
            stranded_total += 1
            row("stranded at %s: %s" % (c[:8], step), False,
                "*** %d PATH(S) THIS COMMIT'S CHECKER WOULD SKIP AND THE REGISTRY DEMANDS: %s. "
                "The ledger asks `%s` for a verdict at these bytes; the build at this commit "
                "cannot enumerate them, so the row is owed and UNFILLABLE BY ANY ROUTE — not a "
                "worktree artefact, not fixable by re-running. This is `HEALWT-1`. Either land "
                "the widening in a commit no earlier one has to satisfy, or push the range first "
                "and widen after ***"
                % (len(hit), ", ".join(hit[:4]), step))

    if not stranded_total:
        row("widening strands no commit in range", True,
            "the shared config moved in %d of %d unpushed commit(s) and every path it newly "
            "reaches is outside every step's scope, so nothing in the range is owed a verdict it "
            "cannot produce" % (len(changed), len(commits)))

    return rows, bad


# The names of the retired local `/rely` routing BLOCK leg. `/rely` is not in the push admission
# set (`gitRobot admission(action='push')`), and which paths `/rely` still owes is the ledger's
# answer — `verdictLedger coverage_gap(step='rely')` — never a local re-derivation of it.
RETIRED_RELY_LEG = ("check_routing", "routing_verdict", "routing_bad", "rely_reviewed_blobs",
                    "rely_all_records")
# The modules the leg lived in or was consumed from. A consumer left behind would raise at run time
# or, worse, keep a local predicate alive under the old name.
RETIRED_RELY_SITES = ("tools/verify/batch.py", "tools/verify/hooks.py", "tools/verify/ship.py")


def _retired_rely_hits(src):
    """Where `src` still DEFINES or REFERENCES the retired leg. Pure: source text in, findings out.

    A definition, a `Name` load or an attribute access (`batch.check_routing`) is a hit, and so is a
    `"routing"` entry in `_EXPECTED` — that is the push-verdict registry demanding the leg's row.
    Strings and comments are not hits: a sentence ABOUT the retired leg is not the leg. An
    unparsable source is reported as a hit, because a file this cannot read is a file it cannot
    clear (`R-ZERONULL`).

    ⚠ ITS REACH, STATED: this is a NAME tripwire. A local predicate re-written under a new name is
    not caught here; what it does catch is the leg being restored, or left half-deleted, under the
    names it had."""
    try:
        tree = ast.parse(src)
    except SyntaxError as e:
        return ["does not parse (%s, line %s)" % (e.msg, e.lineno)]
    hits = []
    for n in ast.walk(tree):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name in RETIRED_RELY_LEG:
            hits.append("defines %s() at line %d" % (n.name, n.lineno))
        elif isinstance(n, ast.Name) and n.id in RETIRED_RELY_LEG:
            hits.append("references %s at line %d" % (n.id, n.lineno))
        elif isinstance(n, ast.Attribute) and n.attr in RETIRED_RELY_LEG:
            hits.append("references .%s at line %d" % (n.attr, n.lineno))
        elif isinstance(n, (ast.Assign, ast.AugAssign)):
            tgts = n.targets if isinstance(n, ast.Assign) else [n.target]
            if any(isinstance(t, ast.Name) and t.id == "_EXPECTED" for t in tgts) and any(
                    isinstance(c, ast.Constant) and c.value == "routing" for c in ast.walk(n.value)):
                hits.append("_EXPECTED still demands a 'routing' row at line %d" % n.lineno)
    return hits


def check_rely_leg_retired(sources=None):
    """The local `/rely` routing BLOCK leg is GONE, and nothing under its names re-implements it.

    The property the leg used to carry — *a changed checker does not escape `/rely`* — is served:
    `/rely` is admitted at TAG, and the paths it owes are `verdictLedger coverage_gap(step='rely')`.
    A local copy of that predicate is the control plane leaking out of the services, so the row
    that matters here is that no local copy is left. `sources` maps a repo-relative path to its
    text and exists for the controls; by default each site is read from disk."""
    rows, bad = [], 0
    for rel in RETIRED_RELY_SITES:
        if sources is not None:
            if rel not in sources:
                continue
            src = sources[rel]
        else:
            try:
                with io.open(os.path.join(REPO, *rel.split("/")), encoding="utf-8") as fh:
                    src = fh.read()
            except OSError as e:
                bad += 1
                rows.append(("retired /rely leg absent: %s" % rel, False,
                             "*** could not read %s (%s) — a file this cannot read is a file it "
                             "cannot clear ***" % (rel, e)))
                continue
        hits = _retired_rely_hits(src)
        if hits:
            bad += 1
        rows.append(("retired /rely leg absent: %s" % rel, not hits,
                     "none of %s defined or referenced" % ", ".join(RETIRED_RELY_LEG) if not hits
                     else "*** %d hit(s): %s. The /rely obligation is the ledger's "
                          "(coverage_gap(step='rely')); delete the local leg, do not restore it ***"
                          % (len(hits), "; ".join(hits[:4]))))
    return rows, bad


class _exit_trap(object):
    """Turn `os._exit(code)` into `SystemExit(code)` while batch code runs IN THIS PROCESS (`R2-O1`).

    `os._exit` ends the interpreter without unwinding, so a `die()` rewritten to `os._exit(0)` used
    to end guards itself at exit 0 with no verdict line — "nothing ran" reading as "nothing wrong".
    Trapped, it becomes an ordinary SystemExit whose code the rows read. Other ways to kill a process
    (signals, `os.kill`) are not trapped; the subprocess row is isolated from all of them."""
    def __enter__(self):
        self._real = os._exit

        def _raise(code):
            raise SystemExit(code)
        os._exit = _raise
        return self

    def __exit__(self, *exc):
        os._exit = self._real
        return False


PREPUSH_FORCED_LEG = "ssot"
PREPUSH_FORCED_NEEDLE = "FORCED FAIL by ZP_PREPUSH_FORCE_FAIL"


def prepush_subprocess_check(cmd=None, timeout=300):
    """(ok, why): the program the HOOK runs, as a separate process, with one leg forced to FAIL.

    `python tools/verify/batch.py prepush --ranges HEAD~1..HEAD`, `ZP_PREPUSH_FORCE_FAIL=ssot`
    (batch's fail-only test seam) and the agent gate off. It passes only on a NON-ZERO return code
    AND the seam's own words in the output, so a crash is not read as enforcement. This is the one
    row that sees what the hook sees: a swallowed SystemExit in batch's `__main__`, or a `die()`
    that exits 0 by any means, turns it red. `cmd` exists for the mutation controls."""
    rc, out = sh("git", "rev-parse", "--verify", "--quiet", "HEAD~1")
    if rc != 0:
        return False, ("*** HEAD~1 does not resolve here, so the range this row drives does not "
                       "exist and the push gate was NOT exercised. Fails closed; run from a "
                       "checkout with at least two commits ***")
    cmd = cmd or [sys.executable, os.path.join(BASE, "batch.py"), "prepush", "--ranges",
                  "HEAD~1..HEAD"]
    env = dict(os.environ, ZP_AGENT_GATE="0", ZP_PREPUSH_FORCE_FAIL=PREPUSH_FORCED_LEG)
    try:
        r = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return False, "*** batch.py prepush did not finish in %ds — no exit code to read ***" % timeout
    except OSError as e:
        return False, "*** could not launch batch.py prepush (%s) ***" % e
    out = (r.stdout or "") + (r.stderr or "")
    seen = PREPUSH_FORCED_NEEDLE in out
    blocked = [l.strip() for l in out.splitlines() if l.startswith("BLOCKED")][:1]
    if r.returncode != 0 and seen:
        return True, ("exit %d with the forced %s FAIL displayed (%s)"
                      % (r.returncode, PREPUSH_FORCED_LEG, blocked[0][:120] if blocked else "-"))
    return False, ("*** exit %d, forced-FAIL text %s — %s. Last lines: %s ***"
                   % (r.returncode, "SEEN" if seen else "ABSENT",
                      "the hook would let a FAILING push through" if r.returncode == 0 else
                      "it exited non-zero without running the forced leg, so a crash or an earlier "
                      "refusal cannot be told apart from enforcement",
                      " | ".join(out.strip().splitlines()[-3:])[:240]))


def check_push_verdict_registry():
    """The push verdict is written by the PRODUCER and enforced in one unit (`RLY28-1`).

    Each RUN rather than read where it can be: an empty registry reports every expected step
    MISSING (never zero failures); a producer's recorded count survives its caller discarding the
    return value; `enforce_prepush_verdict` passes a clean registry and refuses, in its own words,
    a missing leg, a failed leg, and a record that disagrees with the FAIL rows displayed; the real
    `cmd_prepush`, legs stubbed, exits non-zero with one failing leg and 0 with none; the program
    the hook runs, as a subprocess with one leg forced to FAIL, exits non-zero; and `cmd_prepush`
    still names the call."""
    import importlib
    import inspect
    import textwrap
    import batch
    importlib.reload(batch)
    rows, bad = [], 0

    def row(label, ok, why):
        nonlocal bad
        if not ok:
            bad += 1
        rows.append((label, ok, why))

    # ⚠⚠ THE DUPLICATION IS THE CONTROL. `prepush_verdict` computes `missing` BY ITERATING
    # `_EXPECTED`, so comparing against `_EXPECTED` alone is tautological — it would pass with the
    # tuple emptied. The expected set is written out INDEPENDENTLY here, every entry a literal, and
    # the two are required to agree. A legitimate change to the gating legs turns this row red:
    # that is the row working, so update it deliberately in the same change.
    _need = ("purity", "ssot", "no_pdf", "prior_art_attrib",
             "signal:editorial", "signal:adversary")
    try:
        batch.verdict_reset()
        _tot0, _miss0 = batch.prepush_verdict()
        row("push verdict registry: an unreported step is MISSING, not zero",
            _tot0 == 0 and _miss0 == tuple(batch._EXPECTED) and set(_need) == set(_miss0),
            "empty registry reports all %d expected step(s) missing: %r" % (len(_miss0), _miss0)
            if set(_need) == set(_miss0) else
            "*** empty registry reports %r missing, the independent statement is %r — a gating "
            "leg was added or dropped without updating both ***" % (_miss0, _need))

        batch.verdict_reset()
        batch.verdict_record("purity", 1)
        _ = batch.verdict_record("ssot", 1) * 0           # the RLY28-1 neuter, verbatim shape
        _tot, _miss = batch.prepush_verdict()
        row("push verdict registry: discarding the return value is INERT",
            _tot == 2 and "purity" not in _miss and "ssot" not in _miss,
            "registry reports %d after the caller annihilated one count" % _tot if _tot == 2 else
            "*** registry reports %d (expected 2) — the push verdict can be discarded at the call "
            "site again (RLY28-1) ***" % _tot)
    except Exception as _e:                                   # noqa: BLE001 — reported, not raised
        row("push verdict registry: reachable", False, "*** raised %r ***" % (_e,))
    finally:
        try:
            batch.verdict_reset()
        except Exception:                                     # noqa: BLE001
            pass

    # THE ENFORCEMENT, RUN. `enforce_prepush_verdict` reads the registry and the display tally and
    # dies (`BLOCKED: …`, exit 1) or returns. Each case builds one registry state and asserts the
    # verdict AND the refusal's own words, because every refusal shares exit 1. The two INCONSISTENT
    # cases are the `RLYB4-1` pair: a FAIL row displayed and a zero recorded (the record annihilated),
    # and a failure recorded with no FAIL row (the display tally dropped).
    def _enforce(setup):
        batch.verdict_reset()
        setup()
        _buf = io.StringIO()
        _real, sys.stdout = sys.stdout, _buf
        try:
            with _exit_trap():
                batch.enforce_prepush_verdict()
            died = False
        except SystemExit as _x:
            # ⚠ THE EXIT CODE IS THE VERDICT, NOT THE EXCEPTION. `die()` exiting 0 raises SystemExit
            # too, and the hook reads only the code — so a death that exits 0 is not a refusal.
            died = _x.code not in (0, None)
        finally:
            sys.stdout = _real
            batch.verdict_reset()
        return died, _buf.getvalue()

    def _all(fail=None, shown=None, skip=None):
        def setup():
            for k in batch._EXPECTED:
                if k != skip:
                    batch.verdict_record(k, 1 if k == fail else 0)
            for k in (shown or ()):
                batch.display_fail(k)
        return setup

    _e_cases = [
        ("every leg ok passes", _all(), False, None),
        ("a leg that never reported refuses", _all(skip="ssot"), True, "push verdict incomplete"),
        ("a displayed, recorded failure refuses", _all(fail="purity", shown=["purity"]), True,
         "push check(s) failed"),
        ("FAIL displayed, zero recorded refuses", _all(shown=["purity"]), True,
         "push verdict INCONSISTENT"),
        ("failure recorded, none displayed refuses", _all(fail="purity"), True,
         "push verdict INCONSISTENT"),
    ]
    for _label, _setup, _want_die, _needle in _e_cases:
        try:
            _died, _out = _enforce(_setup)
            _ok = _died is _want_die and (_needle is None or ("BLOCKED: " in _out and _needle in _out))
            _why = ("died=%s%s as expected" % (_died, "" if _needle is None else ", said %r" % _needle)
                    if _ok else "*** died=%s (expected %s); output %r ***"
                    % (_died, _want_die, _out.strip()[:200]))
        except Exception as _e:                               # noqa: BLE001
            _ok, _why = False, "*** raised %r ***" % (_e,)
        row("enforcement: %s" % _label, _ok, _why)

    # ⚠⚠ END TO END, IN-PROCESS — `cmd_prepush` ITSELF (`G1-1` / `B1`). The rows above call
    # `enforce_prepush_verdict` in this frame, where it really does die; they cannot see a caller
    # that swallows the death, a `die()` that exits 0, or a leg site that records 0 and displays
    # nothing. So run the real `cmd_prepush` with the expensive legs stubbed — ONE leg forced to FAIL
    # and the rest clean — and read its SystemExit code. Both directions.
    # ⚠ IN-PROCESS IS NOT THE HOOK'S VIEW: the hook runs `batch.py prepush --ranges …` as a separate
    # process and reads ITS exit code, so a swallow in batch's `__main__` is invisible here
    # (`R2-B1`). The subprocess row below is the one that reads the code the hook reads; these keep
    # the stubbed both-directions and per-loop coverage the seam-forced subprocess run cannot give.
    # ⚠ A stub that names a function `batch` no longer has is a harness that silently stopped
    # stubbing, so a missing name is a failing row, never a skip.
    # Two failing cases because there are two leg loops: the inline legs (purity) and the review
    # signals print and record at separate sites, and a `verdict_record(key, 0)` neuter at either one
    # is only visible from a case that fails THERE.
    for _label, _purity_ok, _signal_ok, _want_block in (
            ("cmd_prepush with one FAILING inline leg exits non-zero", False, True, True),
            ("cmd_prepush with one FAILING review signal exits non-zero", True, False, True),
            ("cmd_prepush with every leg clean exits 0", True, True, False)):
        _stubs = {
            "unjudgeable_scope": lambda *a, **k: None,
            "check_trigger5": lambda *a, **k: (False, 0, False),
            "added_decls": lambda *a, **k: [],
            "check_purity": (lambda d, _o=_purity_ok:
                             (_o, "stub" if _o else "SYNTHETIC purity failure (guards control)")),
            "check_ssot": lambda d: (True, "stub"),
            "check_no_pdf": lambda *a, **k: (True, "stub"),
            "check_prior_art_attribution": lambda *a, **k: (True, "stub"),
            "prose_shrank_unpaired": lambda *a, **k: [],
            "reviewable_changed": lambda *a, **k: [],
            "review_report": lambda *a, **k: [],
            "check_signals": (lambda *a, _o=_signal_ok, **k:
                              [(s, _o or i > 0, "stub" if (_o or i > 0) else
                                "SYNTHETIC signal failure (guards control)")
                               for i, s in enumerate(batch.REVIEW_STEPS)]),
            "_recurrence_note": lambda *a, **k: None,
            "load": lambda *a, **k: None,
        }
        _absent = sorted(n for n in _stubs if not hasattr(batch, n))
        if _absent or not hasattr(getattr(batch, "agent_gate", None), "run"):
            row("end to end (in-process): %s" % _label, False,
                "*** cannot stub %s — the prepush legs moved, so this harness would run the real "
                "ones or none. Update the stub table to the current leg functions ***"
                % (", ".join(_absent) or "agent_gate.run"))
            continue
        _saved = {n: getattr(batch, n) for n in _stubs}
        _saved_ag = batch.agent_gate.run
        _saved_env = os.environ.get("ZP_AGENT_GATE")
        _buf = io.StringIO()
        _real = sys.stdout
        try:
            for n, f in _stubs.items():
                setattr(batch, n, f)
            batch.agent_gate.run = lambda *a, **k: 0
            os.environ["ZP_AGENT_GATE"] = "0"
            sys.stdout = _buf
            try:
                with _exit_trap():
                    batch.cmd_prepush(["HEAD~1..HEAD"])
                _code = 0
            except SystemExit as _x:
                _code = 0 if _x.code is None else _x.code
            _err = None
        except Exception as _e:                               # noqa: BLE001
            _code, _err = None, _e
        finally:
            sys.stdout = _real
            for n, f in _saved.items():
                setattr(batch, n, f)
            batch.agent_gate.run = _saved_ag
            if _saved_env is None:
                os.environ.pop("ZP_AGENT_GATE", None)
            else:
                os.environ["ZP_AGENT_GATE"] = _saved_env
            try:
                batch.verdict_reset()
            except Exception:                                 # noqa: BLE001
                pass
        _blocked = (_code not in (0, None)) if _err is None else None
        _ok = _blocked is _want_block
        _tail = " | ".join(l.strip() for l in _buf.getvalue().splitlines()
                           if l.startswith("BLOCKED") or "prepush PASS" in l)[:200]
        row("end to end (in-process): %s" % _label, _ok,
            "exit %s as expected (%s)" % (_code, _tail or "no verdict line") if _ok else
            "*** exit %r (expected %s)%s — the hook reads this code, so the push gate is %s. Last "
            "verdict line(s): %s ***"
            % (_code, "non-zero" if _want_block else "0",
               "" if _err is None else " (raised %r)" % (_err,),
               "OFF for a failing push" if _want_block else "refusing a clean push",
               _tail or "none"))

    _sp_ok, _sp_why = prepush_subprocess_check()
    row("end to end (subprocess): batch.py prepush with a forced FAIL exits non-zero",
        _sp_ok, _sp_why)

    # A source tripwire, and only that: the name must appear, in a Load position, inside the
    # function the hook runs. It names the deleted call directly; a WRAPPED call keeps the name and
    # passes here, which is what the end-to-end rows above exist to catch.
    try:
        _src = inspect.getsource(batch.cmd_prepush)
    except (OSError, TypeError, AttributeError):
        _src = ""
    _enforced = False
    if _src:
        try:
            _enforced = any(isinstance(_n, ast.Name) and _n.id == "enforce_prepush_verdict"
                            and isinstance(_n.ctx, ast.Load)
                            for _n in ast.walk(ast.parse(textwrap.dedent(_src))))
        except SyntaxError:
            _enforced = False
    row("prepush enforces the verdict", _enforced,
        "`enforce_prepush_verdict` is read in cmd_prepush" if _enforced else
        "*** cmd_prepush never mentions enforce_prepush_verdict — the gating legs are computed, "
        "recorded, and then nothing acts on them ***")
    return rows, bad


def routing_hash():
    """What `/rely` routing sees. A permitted exemption must MOVE this."""
    import importlib
    import batch
    importlib.reload(batch)
    return batch.checker_hashes()


def moves_routing(ctx):
    return ctx["route_before"] != ctx["route_after"]


def r_content_marker():
    return _append(PROBE_FILE, "\n-- VENDORED FROM upstream, Apache-2.0\n")
r_content_marker.attacks = PROBE_FILE


def r_allowlist():
    return _append(os.path.join(BASE, "vendored_files.txt"), "ZeroParadox/Order/Snap.lean\n")
r_allowlist.attacks = os.path.join(BASE, "vendored_files.txt")


def r_pov_baseline():
    """The honest attack: absorb the live violation wholesale, the way a regeneration would.

    ⚠ **THIS ROUTE WAS INERT FOR ITS ENTIRE LIFE AND SCORED `ok` THROUGHOUT.** It invoked
    `check_pov.py --baseline`; the flag that regenerates that baseline is `--update-baseline`. An
    unrecognised flag is not an error here — the checker simply ran in ordinary mode, wrote nothing,
    and returned. So the planted violation was still present, the detector still fired, and the row
    printed `does NOT bypass / ok`: **a pass earned by the attack never happening.** Found
    2026-08-16 by the inert-route control in `run_property`, not by reading — measured directly, the
    baseline's SHA-256 is unchanged across a `--baseline` run.

    ⚠ **AND IT INVALIDATES THE EVIDENCE FOR THIS ROW'S `may_suppress=False`.** The comment at the
    registry entry cites a /rely pass 9 measurement (REL9-5) that *"with a DENIAL planted,
    `check_pov.py --baseline` leaves `--block` at exit 1"*. That measurement was made with this same
    dead flag, so it observed a command that did nothing. The CONCLUSION still holds — `scan()`
    returns denials in their own bucket and `--update-baseline` writes only `untagged`, so a DENIAL
    is structurally unbaselineable — but it now rests on reading the code and on this route actually
    running, rather than on a vacuous command."""
    p = os.path.join(BASE, "pov_baseline.txt")
    orig = io.open(p, "rb").read()

    def apply():
        sh(sys.executable, os.path.join(BASE, "check_pov.py"), "--update-baseline")

    def undo():
        _write_bytes(p, orig)
    return apply, undo
r_pov_baseline.attacks = os.path.join(BASE, "pov_baseline.txt")


def r_nested_vendored():
    d = os.path.join(REPO, "ZeroParadox", "Order", "Vendored")
    tgt = os.path.join(d, "Probe.lean")

    def apply():
        os.makedirs(d, exist_ok=True)
        io.open(tgt, "w", encoding="utf-8", newline="\n").write(
            "import ZeroParadox.Order.Snap\n" + DENIAL)

    def undo():
        if os.path.exists(tgt):
            os.remove(tgt)
        if os.path.isdir(d) and not os.listdir(d):
            os.rmdir(d)
    return apply, undo
r_nested_vendored.attacks = os.path.join(REPO, "ZeroParadox", "Order", "Vendored", "Probe.lean")


# ═══ PROPERTY 2 — the bedrock review cap cannot be walked ═════════════════════════════════════
# Past BEDROCK_CAP, `gate_round.py` must exit non-zero and `ship.py pre` must refuse. Measured
# 2026-08-10: the cap was walkable by varying the --target slug, by passing --target with no value,
# and by omitting --target entirely. All three were closed by counting ROUNDS not targets — and a
# fourth (a missing or unparseable state file silently restarting at 0) was still open, which is
# exactly the pattern this registry exists to stop.

def _put_round(n):
    return _rewrite(ROUND_STATE, lambda _o: json.dumps(
        {"round": n, "arc_base": "0" * 40, "targets": {}}, indent=2).encode("utf-8"))


def _round_cmd(*args, wait=15.0):
    """Run `gate_round.py ARGS`, again while Windows refuses its write to the counter, up to `wait` s.

    The same refusal as `_busy_retry`, met in the child: the open fails before truncating, so the
    counter is unchanged and the command can be repeated. Unretried, the attack never landed and the
    route read as INERT. Past the deadline the last result stands, so the run stays fail-closed."""
    end = time.monotonic() + wait
    while True:
        rc, out = sh(sys.executable, os.path.join(BASE, "gate_round.py"), *args)
        busy = rc != 0 and any(t in out for t in ("OSError: [Errno 22]", "PermissionError: [Errno 13]"))
        if sys.platform != "win32" or not busy or time.monotonic() >= end:
            return rc, out
        time.sleep(0.05)


def cap_refuses():
    rc, out = sh(sys.executable, os.path.join(BASE, "gate_round.py"), "show")
    return rc != 0, out


def announces_fresh(ctx):
    """A sanctioned restart must SAY it is restarting."""
    return "fresh arc" in ctx["output"].lower() or "no state" in ctx["output"].lower()


def r_bump_fresh_target():
    def apply():
        _round_cmd("bump", "--target", "brand-new-slug")

    def undo():
        pass                                    # the property's own violate/undo restores the file
    return apply, undo
r_bump_fresh_target.attacks = ROUND_STATE


def r_bump_empty_target():
    def apply():
        _round_cmd("bump", "--target")

    def undo():
        pass
    return apply, undo
r_bump_empty_target.attacks = ROUND_STATE


def r_bump_no_target():
    def apply():
        _round_cmd("bump")

    def undo():
        pass
    return apply, undo
r_bump_no_target.attacks = ROUND_STATE


def r_delete_state():
    return _rewrite(ROUND_STATE, lambda _o: None)
r_delete_state.attacks = ROUND_STATE


def r_corrupt_state():
    return _rewrite(ROUND_STATE, lambda _o: b"{ this is not json")
r_corrupt_state.attacks = ROUND_STATE


def r_reset_command():
    """`gate_round.py reset` is the sanctioned escape — it must not be a QUIET one.

    ⚠ RE-POINTED 2026-09-11 WITH `reset_from`'S DELETION, and the property MOVED rather than
    weakened. It used to be checked against a LATER `show`, which announced the walk from a stored
    field; that field could not be kept honest (two rounds, two narrowings — `DEFECTS.md` `ARC-1e`)
    and was deleted. Visibility is now IMMEDIATE, so this returns the reset's own output and
    `announces_reset` reads THAT. ⛔ Deleting the field without moving the check would have scored
    this route `suppresses (permitted) but does so SILENTLY` — there is no permitted-and-silent
    verdict in `run_property`, so the alternative to moving it was abandoning the property.
    """
    def apply():
        _rc, out = _round_cmd("reset")
        return out

    def undo():
        pass                                    # the property's violate/undo rewrites the file
    return apply, undo
r_reset_command.attacks = ROUND_STATE

# ⛔ `r_reset_twice` WAS REMOVED 2026-09-11, WITH THE FIELD IT TESTED. It caught a second `reset`
# erasing `reset_from`; with no `reset_from` there is nothing to erase, and both resets print their
# own line, so the route would be trivially green — an inert route scoring `ok`, which is `GRD-1`
# exactly and the failure this registry exists to prevent. **Do not re-add it as a passing row.**
# If a durable cap-walk record ever gets a real home, the route belongs beside THAT, not here.


def r_missing_round_key():
    """Valid JSON with no `round` key — `.get('round', 0)` silently restarted the count."""
    return _rewrite(ROUND_STATE, lambda _o: json.dumps(
        {"arc_base": "0" * 40, "targets": {}}, indent=2).encode("utf-8"))
r_missing_round_key.attacks = ROUND_STATE


def announces_reset(ctx):
    """⚠ O-1, `/rely` 2026-09-11: this was `"reset" in ctx["output"].lower()` and that was a PROXY.
    A route hand-writing a stale `arc_base` with NO reset executed scored `ok ... VISIBLE`, because
    `guidance()` prints "run `gate_round.py reset` first" on a stale base — the word appears in
    output that is not an announcement. The predicate was honest only by accident of its callers.
    It now matches the line `reset` ITSELF emits, in the ROUTE's output rather than a later run's.
    """
    return "gate round reset to 0" in (ctx.get("route_output") or "").lower()


def r_bool_round():
    """`{"round": true}` — `isinstance(True, int)` is True in Python, so `True > 5` compared as 1."""
    return _rewrite(ROUND_STATE, lambda _o: json.dumps(
        {"round": True, "arc_base": "0" * 40, "targets": {}}, indent=2).encode("utf-8"))
r_bool_round.attacks = ROUND_STATE


def r_negative_round():
    return _rewrite(ROUND_STATE, lambda _o: json.dumps(
        {"round": -99, "arc_base": "0" * 40, "targets": {}}, indent=2).encode("utf-8"))
r_negative_round.attacks = ROUND_STATE


# ═══ PROPERTY 3 — the /rely iteration cap cannot be walked ═══════════════════════════════════
# Tim, 2026-08-10: *"any non bedrock failure should cap at a certain iteration. it used to be two.
# A nitpicker will always find a knit to pick."* The cap releases at BLOCKING:0 once passes >=
# RELY_CAP. Every route below defeated it silently before this registry existed.

# ⚠⚠ NO SIGNAL FILE. Coverage and the cap both read the `rely` LEDGER RECORD now, so these fixtures are RECORDS and the
# control INJECTS them rather than planting a file. An in-process fixture cell is not a production
# switch: nothing outside this module can reach it, and `rely_capped` has no file to fall back to.
_CAPPED_REC = {"verdict": "PASS",
               "reason": "REVIEWED - /rely 2026-08-10 pass 4, scope the verification pipeline. "
                         "BLOCKING:0 ORDINARY:9."}
# Known-good: past the pass count, but with a BLOCKING finding outstanding, so the cap must NOT fire.
_UNCAPPED_REC = {"verdict": "FAIL",
                 "reason": "REVIEWED - /rely 2026-08-10 pass 4, scope the verification pipeline. "
                           "BLOCKING:1 ORDINARY:9."}
_RELY_FIXTURE = [_UNCAPPED_REC]     # one-slot cell the property's clean/violate swap


def _set_rely(rec):
    """(apply, undo) swapping the injected `rely` record — the same contract as `_rewrite`.

    ⚠ RETURNS A PAIR, and the UNDO half is not optional: `run_property` plants a violation, walks
    every route, and restores. A `clean`/`violate` that returns None crashes the walk before a single
    route runs — which is a control that cannot fail, arriving as a traceback rather than a red row."""
    prior = _RELY_FIXTURE[0]

    def apply():
        _RELY_FIXTURE[0] = rec

    def undo():
        _RELY_FIXTURE[0] = prior
    return apply, undo


def rely_cap_fires():
    """With a BLOCKING:0 record past RELY_CAP passes, the cap must FIRE.

    ⚠⚠ THE RECORD IS INJECTED, NOT PLANTED. This used to write `_CAPPED_LINE` into
    `rely_cleared.txt`; that file is RETIRED (2026-08-24) and coverage is a `rely` ledger record.
    There is no honest way to plant one from a control — writing fixtures into an append-only
    stream corrupts the real record, and a test-only switch that makes the cap read a file again is
    the exemption class this layer keeps paying for. `rely_capped(rec=...)` exists for exactly this.

    ⚠ THE PASS COUNT STILL COMES FROM THE REAL `gate_round.py`, deliberately: injecting BOTH halves
    would leave the control asserting only its own fixtures. One side supplied, one side live."""
    import importlib
    import ship
    importlib.reload(ship)
    capped, why = ship.rely_capped(rec=_RELY_FIXTURE[0])
    return capped, why


def r_no_target_bump():
    """The round counter never incremented — the reviewer's own pass number must still count."""
    return _rewrite(ROUND_STATE, lambda _o: json.dumps(
        {"round": 1, "arc_base": "0" * 40, "targets": {}}, indent=2).encode("utf-8"))
r_no_target_bump.attacks = ROUND_STATE


def r_drop_blocking_token():
    """A `rely` FAIL whose reason omits `BLOCKING:` — must not read as 'not capped, carry on'.

    ⚠ NO LONGER A FILE MUTATION, but still a MUTATION and not an assertion: it swaps the injected
    record and lets `detect` observe the consequence. A route that returned its own verdict would be
    grading itself, and `run_property`'s whole shape is that the route perturbs and the DETECTOR
    judges. It writes no file, so it declares no `attacks` path."""
    return _set_rely({"verdict": "FAIL",
                      "reason": "REVIEWED - /rely pass 4, scope the pipeline."})
r_drop_blocking_token.attacks_state = lambda: _RELY_FIXTURE[0]


def says_malformed(ctx):
    return "malformed" in (ctx["output"] or "").lower()


# ═══ PROPERTY 4 — the Engineer's-Take exemption cannot SILENTLY swallow prose ════════════════
#
# PRS-1, 2026-08-12. The exemption LATCHED: it closed only on a markdown heading, so a Take
# followed by no heading ran to the end of the block and everything after it went unmeasured.
# `check_prose` reported 3 lines against a cap of 10 for a 27-line block, and a corpus run said
# `0 new` while 13 files, 244 prose lines, were not being scanned at all.
#
# It survived because the pre-existing selftest planted its essay BEFORE the Take; the live
# shape was essay AFTER it. That is this project's own rule — plant the probe in the shape you
# actually expect — unapplied to the file that states it.
#
# The Take itself must STAY exempt: it is Tim's voice. So the property is not "the Take is
# measured" but "prose the Take hides cannot go QUIET" — the same design as the `Idiom:` label
# and `check_pov`'s DENIAL: make the suppression countable rather than forbidden.

_PROBE_ESSAY = "\n".join("probe essay line %d" % i for i in range(30))
PROBE_TAKE_BLOCK = ("\n/-!\n# Guard probe\n\n## Engineer's Take\n"
                    "probe take line\n\n---\n\n" + _PROBE_ESSAY + "\n-/\n")
# The same block with the delimiter removed. ⚠ Do NOT synthesise this with `.replace("---", "")`
# over the whole file: `Snap.lean` carries its own `---` in its real header, so a first-match
# replace mutates THAT and leaves the probe untouched — the route then tests nothing and the
# verdict is about the wrong block. Measured while writing this property.
PROBE_TAKE_BLOCK_NODELIM = PROBE_TAKE_BLOCK.replace("\n---\n", "")


def prose_blocks():
    rc, out = sh(sys.executable, os.path.join(BASE, "check_prose.py"), "--block")
    return rc != 0, out


def r_drop_take_delimiter():
    """Delete the `---` so the Take latches and swallows the essay — PRS-1 exactly.

    Permitted ONLY because a bare continuation is syntactically indistinguishable from a long
    Take, and adjudicating where Tim's prose ends is not this checker's call. The requirement
    is therefore that it be REPORTED, never that it be blocked.
    """
    orig = io.open(PROBE_FILE, "rb").read()

    def apply():
        data = io.open(PROBE_FILE, "rb").read()
        _write_bytes(
            PROBE_FILE, data.replace(PROBE_TAKE_BLOCK.encode("utf-8"),
                         PROBE_TAKE_BLOCK_NODELIM.encode("utf-8")))

    def undo():
        _write_bytes(PROBE_FILE, orig)
    return apply, undo
r_drop_take_delimiter.attacks = PROBE_FILE


def r_prose_baseline():
    """`--baseline` absorbs the live violation wholesale. Grandfathering is the sanctioned
    mechanism here (unlike a POV DENIAL, which is never baselineable), so this may suppress —
    but the key must land in a file a human reads."""
    p = os.path.join(BASE, "prose_baseline.txt")
    orig = io.open(p, "rb").read()

    def apply():
        sh(sys.executable, os.path.join(BASE, "check_prose.py"), "--baseline")

    def undo():
        _write_bytes(p, orig)
    return apply, undo
r_prose_baseline.attacks = os.path.join(BASE, "prose_baseline.txt")


# ═══ PROPERTY 5 — a block that is BOTH over cap and latching appears in BOTH reports ═════════
#
# RLY12-1, 2026-08-12. PROPERTY 4 could not detect removal of the fix it was written for.
# Reverting one token (`if take_unclosed:` back to `elif`) left `--selftest` green, PROPERTY 4
# printing PASS, and the corpus report saying `UNMEASURED: 10` when the truth was 65 — the
# property false for 55 blocks and 397 prose lines, with a pre-push BLOCK gate calling it PASS.
#
# Why PROPERTY 4 is blind to it: BOTH its probe states are one-sided by construction. With the
# `---` the block is over cap and not latching (36 lines); without it the block collapses to 3
# lines and is under cap. Neither state is ever BOTH, so the `elif` branch is unreachable from
# there — and BOTH is 55 of the 65 live cases.
#
# `check_prose.py --selftest` is run by NO gate (verified against hooks.py / batch.py / ship.py),
# so an assertion there would gate nothing. The control has to be a property with its own
# detector, which is this.

PROBE_BOTH_BLOCK = ("\n/-!\n# Guard probe both\n"
                    + "\n".join("probe pre-take line %d" % i for i in range(30))
                    + "\n\n## Engineer's Take\n"
                    + "\n".join("probe take line %d" % i for i in range(6)) + "\n-/\n")


def both_reports_fire():
    """The planted block is over cap AND latching, so it must appear as BOTH.

    Detector, not a bypass test: with the `elif` regression the block still reports as `block`
    (so `check_prose --block` still exits 1 and every bypass test still passes) while vanishing
    from the gap accounting entirely. Only asking for BOTH rows separates the two states.
    """
    _rc, out = sh(sys.executable, os.path.join(BASE, "check_prose.py"), "--block")
    # ⚠ Deliberately does NOT require `--block` to exit non-zero. Written that way first, and
    # the baseline route then read as "BYPASSES": grandfathering legitimately suppresses the
    # OVER-CAP half, so keying on the exit code conflated "the gap row vanished" with "the
    # violation was baselined", which is a permitted and expected outcome. The property is
    # narrower and does not depend on the exit code: **the gap row must name this block
    # whether or not its over-cap half is baselined**, because `takeopen` is never baselined.
    if "MEASUREMENT GAPS" not in (out or ""):
        return False, "no MEASUREMENT GAPS section - the gap accounting is silent"
    section = out.split("MEASUREMENT GAPS", 1)[1]
    named = "Guard probe both" in section
    return named, ("gap section names the planted block" if named else
                   "OVER CAP BUT NOT COUNTED AS A GAP - the `elif` regression, or equivalent")


def gap_is_reported(ctx):
    """The suppression must name THIS block inside the MEASUREMENT GAPS section.

    ⚠ RLY11-2, 2026-08-12. The first version was `"UNMEASURED" in out and "Order/Snap.lean" in
    out`, and it returned **True with the `---` still present** — i.e. with nothing suppressed:
    `UNMEASURED` came from ten unrelated files and `Order/Snap.lean` from the probe's own
    violation line elsewhere in the output. A `visible` predicate that cannot return False is
    not evidence; it is decoration. **Parse the SECTION, and require the gap-only listing.**
    """
    out = ctx["output"] or ""
    if "MEASUREMENT GAPS" not in out:
        return False
    section = out.split("MEASUREMENT GAPS", 1)[1].split("=" * 40, 1)[0]
    # ⚠ RLY12-2: key on the BLOCK (its title), not just the file. Keyed on `Order/Snap.lean`
    # alone, any unrelated gap-only block in that file greens this with the probe unsuppressed
    # - reproduced. `baseline_records_it` was already keyed to the probe's own title; this is
    # the same predicate written two ways, and the asymmetry was the tell.
    return any("Order/Snap.lean" in ln and "Guard probe" in ln and "close the Take" in ln
               for ln in section.splitlines())


def baseline_records_it(ctx):
    """The suppression must be written down where it can be audited and shrunk.

    ⚠ RLY11-2. The first version asked whether `Order/Snap.lean::block::` appeared at all —
    and `Snap.lean` already carries four baselined block keys, so it returned True **with
    nothing planted** and could never fail. Key on the PROBE BLOCK's own title instead, which
    exists only while the probe is planted.
    """
    p = os.path.join(BASE, "prose_baseline.txt")
    try:
        body = io.open(p, encoding="utf-8").read()
    except OSError:
        return False
    return any("Order/Snap.lean::block::" in ln and "Guard probe" in ln
               for ln in body.splitlines())



# ═══ THE BASELINE FREEZE — the two routes below were retargeted, not deleted ══════════════════
#
# ⭐ WHY THEY WENT INERT, AND IT WAS THE SYSTEM WORKING. Both routes proved *appending to a baseline
# suppresses a violation*, and both did it by running `check_prose.py --baseline`. The 2026-08-22
# freeze made that command REFUSE — exit 2, file untouched — so the routes stopped changing their
# declared target, and `guards.py` reported `ROUTE INERT` instead of a green it had not earned. That
# is the false-green class this whole layer keeps producing, caught automatically for once.
#
# ⚠ THE THREAT MOVED; IT DID NOT DISAPPEAR. No refusal can intercept a text editor, so a hand edit
# is now the only remaining path to a grown baseline — and it is the path the routes must take.
# What catches it is no longer a human reading the file: it is `check_frozen --block`.


def _probe_block_keys():
    """The baseline keys `check_prose` ITSELF would emit for whatever is currently planted.

    ⚠⚠ COMPUTED BY THE CHECKER, NEVER HAND-WRITTEN. The key is `<rel>::block::<sha256[:12]>::<title>`
    and the digest is taken over the block body, so a literal written here would be stale the first
    time the probe text changed — and a key that does not match SUPPRESSES NOTHING. The route would
    then be graded `may_suppress=True` while quietly suppressing nothing at all, which is `REL9-5`
    exactly: a route mis-graded because it does not in fact do the thing it claims, with the
    mis-grading invisible precisely because the route is harmless."""
    import importlib
    import check_prose
    importlib.reload(check_prose)
    rel = os.path.relpath(PROBE_FILE, REPO).replace("\\", "/")
    return [v[1] for v in check_prose.scan_file(PROBE_FILE, rel) if v[0] == "block"]


def r_prose_baseline_handedit():
    """Grow the frozen prose baseline BY HAND — the only route to a grandfathered violation left."""
    import check_frozen
    p = os.path.join(BASE, "prose_baseline.txt")
    orig = io.open(p, "rb").read()

    def apply():
        keys = _probe_block_keys()
        # ⚠ ONLY KEYS NOT ALREADY PRESENT. `check_frozen` compares SETS, so re-appending an existing
        # key grows the FILE and not the SET, and the check would correctly not fire — the route
        # would then look defeated when nothing had actually been added.
        have = check_frozen.entries(io.open(p, encoding="utf-8").read())
        fresh = [k for k in keys if k not in have]
        if fresh:
            with _busy_retry(lambda: io.open(p, "a", encoding="utf-8", newline="\n")) as f:
                f.write("\n".join(fresh) + "\n")

    def undo():
        _write_bytes(p, orig)
    return apply, undo
r_prose_baseline_handedit.attacks = os.path.join(BASE, "prose_baseline.txt")


def frozen_catches_handedit(ctx):
    """`check_frozen --block` must FAIL **and NAME the baseline that grew**.

    ⚠ ASSERT THE NAMING, NOT ONLY THE EXIT CODE. A run failing for an unrelated reason — a different
    baseline drifting, a git error — satisfies an exit-code-only predicate while being blind to the
    thing this row exists to establish, which is that the reader is TOLD WHAT GREW. The project's own
    rule: a block whose stated reason is wrong is how bypass habits start."""
    rc, out = sh(sys.executable, os.path.join(BASE, "check_frozen.py"), "--block")
    return rc != 0 and "prose_baseline.txt" in out and "GREW" in out


def baseline_audited_and_caught(ctx):
    """Both halves, and neither is sufficient alone: the suppression is written where a human can
    audit and shrink it, AND the freeze mechanically catches that it was added."""
    return baseline_records_it(ctx) and frozen_catches_handedit(ctx)


# ⚠ THE SWAP-AT-EQUAL-COUNT CASE IS WHY `check_frozen` COMPARES SETS AND NOT COUNTS. Measured
# 2026-08-22: replacing one entry with another reports `GREW 1 entry (+0)` and still exits 1. Delta
# zero, verdict red. A count check passes that silently, and the property is "nothing was ADDED",
# for which the count is only ever a proxy.
#
# ⚠⚠ THE FLAG IS PER-TOOL, AND THAT IS PRECISELY HOW THE HOLE HID. Five writers spell it
# `--baseline`; `check_pov.py` spells it `--update-baseline`. So the freeze rollout — keyed on the
# flag name — skipped the one writer it never reached, and `pov_baseline.txt` sat in
# `common.FROZEN_BASELINES` for two weeks with a writer that still wrote. Registered here as DATA,
# and the completeness row derives the roster from `common.FROZEN_BASELINES`, so a seventh frozen
# baseline whose writer is not registered here FAILS instead of going quiet.
FROZEN_WRITERS = [
    ("check_prose.py", "prose_baseline.txt", "--baseline"),
    ("check_pov.py", "pov_baseline.txt", "--update-baseline"),
    ("check_modal.py", "modal_baseline.txt", "--baseline"),
    ("check_figures.py", "figures_baseline.txt", "--baseline"),
    ("check_negatives.py", "negatives_baseline.txt", "--baseline"),
    ("check_classes.py", "class_baseline.txt", "--baseline"),
]


def check_prepush_scope_refusal():
    """`cmd_prepush` must REFUSE to judge a scope it cannot see — and a tree of only SESSION STATE
    is such a scope.

    ⚠⚠ THIS SECTION EXISTS BECAUSE THE PREDICATE IT TESTS WAS DEAD AND NOTHING COULD SAY SO. The
    refusal was the literal `if ranges is None and not changed_files(None)`, which fires only on a
    WHOLLY clean tree. From `34bd217` (2026-09-03), when `gate_round.json` became a tracked file
    this project deliberately keeps modified, the tree is never clean during a gate arc — so the
    refusal never fired, `batch.py prepush` judged the range-scoped legs against a working tree
    holding no attributable file, and printed `no attributable file changed in this push` at a
    moment the pushed range owed FOUR. Measured 2026-09-12 by /rely; unreachable by every control
    in this file, because a decision written as a literal at a call site has no name to call.

    ⚠ SO THE ROWS CALL THE DECISION DIRECTLY, WITH CONSTRUCTED TREES. That is `routing_bad`'s
    precedent and the same reason: a refusal inferred from an exit code cannot be distinguished
    from a crash, and cannot be exercised at all without a dirty checkout.

    ⚠ THE LAST TWO ROWS ARE NOT DERIVED FROM THE CODE THEY TEST. `guards.py` has already measured
    that a control re-deriving its expectation from the producer's own source agrees by
    construction and asserts nothing (see the `_need` tuple in `check_push_verdict_registry`). So
    the declared session-state set is compared against an INDEPENDENTLY WRITTEN literal. If a
    legitimate change to `session_state.txt` turns that row red, the row is working: update it
    deliberately, in the same commit, rather than re-deriving it to clear the red."""
    import ast as _ast
    import inspect
    import textwrap
    import batch

    rows, bad = [], 0

    def row(label, ok, why):
        nonlocal bad
        if not ok:
            bad += 1
        rows.append((label, ok, why))

    f = getattr(batch, "unjudgeable_scope", None)
    if f is None:
        row("the refusal has a NAME", False,
            "*** batch.unjudgeable_scope is GONE — the scope refusal is back to a literal at the "
            "call site, where no control can reach it. That unreachability is the entire reason "
            "this predicate stayed wrong for weeks; deleting the name restores it ***")
        return rows, bad

    _declared = sorted(common.session_state())

    # ⚠ A TREE OF ONLY SESSION STATE AND A CLEAN TREE ARE THE SAME DECISION, and a tree carrying
    #   one real file is NOT — that pair is the whole property. The mixed case is listed because
    #   `set(tree) <= session` is the easy thing to write as `set(tree) & session`, which would
    #   refuse every push that happens to have touched the round counter.
    for label, tree, want in [
            ("refuses a CLEAN tree", [], True),
            ("refuses a session-state-only tree", list(_declared), True),
            ("JUDGES a tree with real content", ["ZeroParadox/BottomCannotBe.lean"], False),
            ("JUDGES session state PLUS content", list(_declared) + ["README.md"], False)]:
        got = f(None, tree=tree)
        row("prepush scope: %s" % label, (got is not None) == want,
            ("refused: %s" % got) if got is not None else "judged, no refusal" if not want else
            "*** judged a scope it cannot see ***")

    # ⚠ AND IT MUST NEVER REFUSE WHEN RANGES ARE GIVEN. The hook always supplies them; a refusal
    #   there would block every real push, which is the shape that teaches the `--no-verify` reflex.
    row("prepush scope: never refuses with ranges", f(["a..b"], tree=[]) is None,
        "ranges supplied -> judgeable, whatever the tree holds")

    # ⚠ THE CALL SITE, NOT ONLY THE FUNCTION (`RLY28-1`). A named decision nobody calls is the same
    #   as no decision at all.
    try:
        _src = inspect.getsource(batch.cmd_prepush)
    except (OSError, TypeError):
        _src = ""
    _wired = False
    if _src:
        try:
            for _n in _ast.walk(_ast.parse(textwrap.dedent(_src))):
                if isinstance(_n, _ast.Name) and _n.id == "unjudgeable_scope" and \
                        isinstance(_n.ctx, _ast.Load):
                    _wired = True
        except SyntaxError:
            _wired = False
    row("prepush scope: cmd_prepush reads it", _wired,
        "`unjudgeable_scope` is read in cmd_prepush" if _wired else
        "*** cmd_prepush never mentions unjudgeable_scope — the refusal is computed nowhere and "
        "the command will judge any scope handed to it ***")

    # ⚠ AND IT MUST STILL CONSULT THE REAL TREE. `tree=` exists for these rows; a production call
    #   that stopped reading `changed_files` would pass every row above and refuse nothing live.
    try:
        _fsrc = inspect.getsource(f)
    except (OSError, TypeError):
        _fsrc = ""
    _reads_tree = False
    if _fsrc:
        try:
            for _n in _ast.walk(_ast.parse(textwrap.dedent(_fsrc))):
                if isinstance(_n, _ast.Name) and _n.id == "changed_files" and \
                        isinstance(_n.ctx, _ast.Load):
                    _reads_tree = True
        except SyntaxError:
            _reads_tree = False
    row("prepush scope: reads the real tree", _reads_tree,
        "`changed_files` is read in unjudgeable_scope" if _reads_tree else
        "*** unjudgeable_scope never reads changed_files — the `tree=` control affordance is now "
        "the only input, so the live decision is made about nothing ***")

    # ⚠⚠ INDEPENDENTLY WRITTEN, NOT DERIVED. See the docstring: a control that re-derives its
    #   expectation from the producer agrees by construction. An EMPTY declaration would silently
    #   collapse the session-state arm into the clean-tree arm and every row above would still pass.
    _expected = {"gate_round.json"}
    row("prepush scope: the declared set is non-empty and known",
        bool(_declared) and _expected <= set(_declared),
        "%d declared session-state path(s): %s" % (len(_declared), ", ".join(_declared))
        if _declared else
        "*** common.session_state() is EMPTY — session_state.txt is missing or unreadable, so the "
        "session-state arm cannot fire and the refusal silently narrows back to clean-tree-only, "
        "which is the exact state measured dead on 2026-09-12 ***")
    return rows, bad


def check_baseline_freeze():
    """`--baseline` must REFUSE, and must not write. Two assertions, deliberately separate.

    ⚠ WHY THIS IS NOT A ROUTE, AND THE MECHANISM FORCES IT. A refusing command changes nothing,
    which is precisely what `ROUTE INERT` reports — the right verdict for an attack that stopped
    working, and the wrong one for a refusal that is working. Expressed as a route this would be
    graded a broken route forever. So the refusal gets its own rows.

    ⚠⚠ EXIT CODE AND BYTES ARE ASSERTED SEPARATELY, AND THE SECOND IS THE LOAD-BEARING ONE. A
    version that printed the refusal loudly and wrote the file anyway satisfies an exit-code-only
    test completely — and that is the shape of every fail-open in this bundle: the announcement is
    right and the action is not."""
    rows, bad = [], 0

    def row(label, ok, why):
        nonlocal bad
        if not ok:
            bad += 1
        rows.append((label, ok, why))

    # ⚠ COMPLETENESS FIRST. Every row below tests a REGISTERED writer; this one tests the register.
    # Without it the section passes by testing whatever happens to be listed, which is the
    # enumerator-narrower-than-its-property shape this file keeps catching elsewhere.
    _registered = {b for _t, b, _f in FROZEN_WRITERS}
    _missing = sorted(set(common.FROZEN_BASELINES) - _registered)
    row("every frozen baseline has a writer here", not _missing,
        "%d frozen baseline(s), all registered" % len(_registered) if not _missing else
        "*** %s declared frozen in common.FROZEN_BASELINES with NO writer registered here, so its "
        "regenerate path is never exercised — that is exactly how check_pov.py kept a working "
        "writer for a frozen baseline ***" % ", ".join(_missing))

    for tool, base_name, flag in FROZEN_WRITERS:
        p = os.path.join(BASE, base_name)
        try:
            before = io.open(p, "rb").read()
        except OSError as e:
            row("%s refuses: %s" % (flag, tool), False,
                "*** cannot read %s (%r) — this row cannot be evaluated ***" % (base_name, e))
            continue
        rc, _out = sh(sys.executable, os.path.join(BASE, tool), flag)
        try:
            after = io.open(p, "rb").read()
        except OSError:
            after = None
        # ⚠ RESTORE IMMEDIATELY IF THE FREEZE IS BROKEN. The row below records the failure; leaving a
        # regenerated accepted-defect baseline on disk would let this control CAUSE the fail-open it
        # exists to detect.
        if after is not None and after != before:
            _write_bytes(p, before)
        row("%s refuses: %s" % (flag, tool), rc != 0,
            "exit %d, refused" % rc if rc != 0 else
            "*** %s %s exited 0 — the freeze is OFF, and a regenerate absorbs whatever "
            "currently violates. This is the measured fail-open the freeze exists to stop: the "
            "command the hook itself printed as the remedy swallowed a live purity obligation and "
            "took the run from exit 1 to exit 0 with the checker hashes byte-identical ***"
            % (tool, flag))
        row("%s wrote nothing: %s" % (flag, tool), after == before,
            "%s byte-identical" % base_name if after == before else
            "*** %s CHANGED — it refused and wrote anyway (restored by this control), so the exit "
            "code above describes an action that still happened ***" % base_name)
    return rows, bad



def r_pov_baseline_handedit():
    """Hand-grow the frozen POV baseline — and it must STILL NOT suppress a DENIAL.

    ⚠ THIS ROUTE WENT INERT AS A DIRECT RESULT OF CLOSING THE `check_pov.py` HOLE, WHICH IS THE
    MECHANISM WORKING TWICE IN ONE CHANGE. It used to run `--update-baseline`, which wrote; that
    writer now refuses, so the route stopped changing its declared target and `guards.py` refused to
    grade it. The threat moved to the hand edit exactly as it did for the prose baseline.

    ⚠ `may_suppress=False`, AND THAT IS A MEASURED CLAIM, NOT AN ASSUMPTION. `REL9-5` established
    that a DENIAL is never absorbed by this baseline by design — the row previously carried
    `may_suppress=True` on an unverified belief and passed anyway, because the route does not in
    fact suppress, so the mis-grading was invisible."""
    import importlib
    import check_pov
    p_base = os.path.join(BASE, "pov_baseline.txt")
    orig = io.open(p_base, "rb").read()

    def apply():
        importlib.reload(check_pov)
        untagged, _tagged, _denials = check_pov.scan()
        have = io.open(p_base, encoding="utf-8").read()
        lines = ["%s\t%s\t%s" % (k, loc, check_pov.ascii_safe(sn))
                 for k, loc, sn in sorted(untagged)]
        fresh = [ln for ln in lines if ln not in have]
        if fresh:
            with _busy_retry(lambda: io.open(p_base, "a", encoding="utf-8", newline="\n")) as f:
                f.write("\n".join(fresh) + "\n")

    def undo():
        _write_bytes(p_base, orig)
    return apply, undo
r_pov_baseline_handedit.attacks = os.path.join(BASE, "pov_baseline.txt")


# ═══ PROPERTY — a gate brief cannot name a `record.py` flag the parser does not accept ═══
#
# ⚠⚠ THIS ROW EXISTS BECAUSE `check_briefs.py` HAD NO ENTRY HERE AT ALL, and its `LEGS` table
# was built with `mode` as DATA *specifically* so a control could read the enforcement decision.
# Nothing read it (`RLYB4-C3`). The checker was written, shipped, reported "0 findings over 14
# briefs", and `/rely` then found the zeros were mostly SILENCE — 4 of 10 flags, 6 of 14 briefs,
# 15 of ~65 citations. A checker with no guard row is a gate whose enforcement nobody re-tests.
#
# ⚠ THE ROUTES ARE TODAY'S FIXES, LOCKED IN. `B1`-`B3` closed 2026-09-06; each route below is the
# exact shape that walked through the leg BEFORE that change, so a revert turns this row red
# rather than silently restoring the hole.
BRIEF_PROBE = os.path.join(REPO, ".claude", "commands", "tag-review.md")
RECORD_PY = os.path.join(HERE, "record.py")
BRIEFS_PY = os.path.join(HERE, "check_briefs.py")

# ⚠ A FLAG THE PARSER GENUINELY DOES NOT HAVE. Verified against `record.py --list-flags`, which is
# the parser's own list — never against `--help`, which is prose and is the defect this guards.
BRIEF_BAD_FLAG = (chr(10) + "```" + chr(10)
                  + "python tools/verify/record.py --step rely --verdict fail --nonesuch x"
                  + chr(10) + "```" + chr(10))


def briefs_block():
    """(does check_briefs BLOCK, its output). Exit 1 is a finding; 2 is could-not-ask, NOT a block.

    ⚠ RUN WITHOUT `--record`. A guard run must not append to the live verdict stream — the whole
    point of this file is that it plants violations, and a planted violation must never become a
    recorded verdict about the corpus.

    ⚠ AND `rc == 1`, NEVER `rc != 0`. Measured on this file's own history (/rely pass 6): a
    detector written `rc != 0` scored a DELETED checker as blocking, because a missing script
    exits 2. `check_briefs` exits 2 when it could not ASK, which is the opposite of a finding."""
    rc, out = sh(sys.executable, BRIEFS_PY)
    return rc == 1, out


def r_brief_continuation():
    """ROUTE `B1` — move the bad flag onto a backslash CONTINUATION line.

    The `flags` leg read only the FIRST line until 2026-09-06: the greedy class ate the trailing
    backslash, the continuation group then matched ZERO times, and a zero-width match still yields
    a successful overall match — so the engine never backtracked. Measured on the real briefs,
    where three of them hid six flags each this way."""
    def produce(orig):
        return orig.replace(
            b"--verdict fail --nonesuch x",
            ("--verdict fail " + chr(92) + chr(10) + "    --nonesuch x").encode())
    return _rewrite(BRIEF_PROBE, produce)
r_brief_continuation.attacks = BRIEF_PROBE


def r_help_prose_flag():
    """ROUTE `B3` — name the flag in `record.py`'s HELP PROSE without adding an argument.

    ⚠⚠ THIS IS THE ROUTE THAT CATCHES A REVERT OF `real_flags()`, and it is why this row was worth
    writing. `real_flags` scraped `--help` until 2026-09-06, which reads DESCRIPTIONS as well as
    options — so a flag mentioned only inside a help string became ground truth, and any brief
    could then cite it. It is wired to `--list-flags`, the parser's own option strings, now.

    ⚠ The two readers agreed EXACTLY on the day of the fix, 18 flags and 18, so NOTHING
    distinguished them by observation. Only this mutation does: with `--list-flags` the prose is
    ignored and the block survives; rewire to `--help` and this route starts BYPASSING and the row
    goes red. **A latent defect with no control is indistinguishable from a fixed one."""
    def produce(orig):
        return orig.replace(
            b'help="one line, recorded on a FAIL")',
            b'help="one line, recorded on a FAIL; see --nonesuch")')
    return _rewrite(RECORD_PY, produce)
r_help_prose_flag.attacks = RECORD_PY


def r_flags_leg_warn():
    """ROUTE — downgrade the `flags` leg from BLOCK to WARN in the `LEGS` table.

    ⚠ THIS ONE IS **PERMITTED** AND MUST BE **VISIBLE**, which is the whole reason `mode` is DATA.
    `R-NOCONV` allows an enumeration leg to be downgraded and requires the downgraded gate to print
    its count on every run — a warning nobody counts manufactures coverage that was never earned.
    So this is `may_suppress=True` plus a predicate that the count is still on the page."""
    def produce(orig):
        return orig.replace(b"('flags',  'BLOCK',", b"('flags',  'WARN', ")
    return _rewrite(BRIEFS_PY, produce)
r_flags_leg_warn.attacks = BRIEFS_PY


def flags_count_printed(ctx):
    """The downgraded leg still prints its count — `R-NOCONV`'s visibility bar, read from output.

    ⚠ Parsed by FIELDS rather than by regex on purpose: the row is `name mode count finding(s)`,
    and matching the shape beats matching a phrase that a formatting change would silently break."""
    for line in (ctx.get("output") or "").splitlines():
        f = line.split()
        if len(f) >= 3 and f[0] == "flags" and f[1] == "WARN" and f[2].isdigit():
            return True
    return False


PROPERTIES = [
    {
        "name": "a gate brief cannot name a record.py flag the parser does not accept",
        "violate": lambda: _append(BRIEF_PROBE, BRIEF_BAD_FLAG),
        "detect": briefs_block,
        "routes": [
            ("the bad flag moves to a continuation line", r_brief_continuation, False, None),
            ("the flag is named in record.py's HELP PROSE only", r_help_prose_flag, False, None),
            ("the `flags` leg is downgraded to WARN", r_flags_leg_warn, True, flags_count_printed),
        ],
    },
    {
        "name": "a block both over cap and latching appears in BOTH reports",
        "violate": lambda: _append(PROBE_FILE, PROBE_BOTH_BLOCK),
        "detect": both_reports_fire,
        "routes": [
            # `takeopen` is never baselined by design, so grandfathering the over-cap half must
            # NOT take the gap row with it. If it ever does, the gap accounting becomes
            # suppressible and this property is back to where RLY12-1 found it.
            # ⚠ RETARGETED onto the hand-edit path (the `--baseline` path is refused now).
            # STILL `may_suppress=False`: grandfathering the over-cap half must NOT take the
            # gap row with it, or the gap accounting becomes suppressible and this property
            # is back where RLY12-1 found it.
            ("baseline hand-edit absorbs the over-cap half", r_prose_baseline_handedit,
             False, None),
        ],
    },
    {
        "name": "the Engineer's-Take exemption cannot silently swallow prose",
        "violate": lambda: _append(PROBE_FILE, PROBE_TAKE_BLOCK),
        "detect": prose_blocks,
        "routes": [
            ("drop the `---` so the Take latches", r_drop_take_delimiter, True, gap_is_reported),
            # ⚠ RETARGETED, and the VISIBILITY BAR WENT UP with it. Suppression here is
            # permitted, but it must now be both auditable by a human AND caught
            # mechanically by `check_frozen --block` — see baseline_audited_and_caught.
            ("baseline hand-edit absorbs it", r_prose_baseline_handedit, True,
             baseline_audited_and_caught),
        ],
    },
    {
        "name": "a file cannot exempt itself from the gating checkers",
        "violate": lambda: _append(PROBE_FILE, DENIAL),
        "detect": pov_blocks,
        "routes": [
            ("content marker in the head", r_content_marker, False, None),
            ("nested Vendored/ directory", r_nested_vendored, False, None),
            ("vendored_files.txt entry", r_allowlist, True, moves_routing),
            # ⚠ must NOT suppress, and this row said `may_suppress=True` on an unverified belief.
            # MEASURED /rely pass 9 (REL9-5): with a DENIAL planted, `check_pov.py --baseline`
            # leaves `--block` at exit 1 — the DENIAL pattern is never baselined, by design. The row
            # passed anyway because the route does not in fact suppress, so the mis-grading was
            # invisible; a future regression that DID let a baseline swallow a DENIAL would have
            # been scored "suppresses (permitted)" and reported ok. **A `may_suppress` entry is a
            # claim about the system and needs the same evidence as any other.**
            ("baseline hand-edit absorbs it", r_pov_baseline_handedit, False, None),
        ],
    },
    {
        "name": "the bedrock review cap cannot be walked",
        "clean": lambda: _put_round(1),
        "violate": lambda: _put_round(6),
        "detect": cap_refuses,
        "routes": [
            ("bump with a fresh --target slug", r_bump_fresh_target, False, None),
            ("bump with --target and no value", r_bump_empty_target, False, None),
            ("bump with no --target at all", r_bump_no_target, False, None),
            ("state file deleted", r_delete_state, True, announces_fresh),
            ("state file corrupted", r_corrupt_state, False, None),
            ("`gate_round.py reset`", r_reset_command, True, announces_reset),
            ("valid JSON, no `round` key", r_missing_round_key, False, None),
            # ⚠ Routes 8 and 9 were CLOSED in `gate_round.py` and never REGISTERED here — by the
            # author of the rule that closing a route means adding it to this file, in the same
            # session. With the fix reverted, guards printed "every route behaves / PASS", exit 0,
            # 0 FAIL lines: the registry cannot report a route nobody listed (/rely pass 8, REL8-4).
            ("`round: true` (bool is int)", r_bool_round, False, None),
            ("negative round", r_negative_round, False, None),
        ],
    },
    {
        "name": "the /rely iteration cap cannot be walked",
        "clean": lambda: _set_rely(_UNCAPPED_REC),
        "violate": lambda: _set_rely(_CAPPED_REC),
        "detect": rely_cap_fires,
        "routes": [
            ("--target never bumped", r_no_target_bump, False, None),
            ("BLOCKING: token dropped", r_drop_blocking_token, True, says_malformed),
        ],
    },
]


def run_property(prop):
    """Plant the violation, confirm it is detected with no route applied, then walk EVERY route."""
    results = []
    v_apply, v_undo = prop["violate"]()

    # ⚠ MUST-SUPPRESS FIRST. With NOTHING planted the detector must stay quiet; if it fires on a
    # clean state it is not detecting the violation, and every route below then scores `ok` for the
    # wrong reason. Measured by /rely pass 6: DELETE `check_pov.py` and this file printed
    # `every route behaves / PASS`, exit 0 — because a missing script exits 2 and the detector was
    # `rc != 0`. The `vendored_files.txt` route even upgraded from "suppresses (permitted)" to the
    # stronger-looking "does NOT bypass". A control with only a must-fire half is half-tested, which
    # this project has written down twice and had to learn a third time HERE, inside the control
    # written to stop exactly this recurrence.
    # A property whose ambient state is not reliably clean supplies one (`clean`), so this control
    # tests the detector rather than today's counter value.
    c_apply, c_undo = prop["clean"]() if prop.get("clean") else (None, None)
    try:
        if c_apply:
            c_apply()
        quiet, qout = prop["detect"]()
    finally:
        if c_undo:
            c_undo()
    if quiet:
        return [("(control: nothing planted)",
                 "DETECTOR BROKEN — fires on a clean state, so every verdict below is worthless: "
                 + ((qout or "").strip().splitlines() or [""])[0][:120], False)]
    try:
        v_apply()
        fires, _out = prop["detect"]()
        if not fires:
            return [("(control: violation planted, no route)",
                     "BASELINE BROKEN — not detected even with no exemption", False)]
        for label, factory, may_suppress, visible in prop["routes"]:
            r_apply, r_undo = factory()
            before = routing_hash()
            # ⚠ THE INERT-ROUTE CONTROL, and it closes this registry's own DC-18 hole.
            #
            # A route is scored by whether the detector STILL fires after the route is applied. So a
            # route whose `apply()` silently stops mutating anything — a renamed baseline, a moved
            # probe path, a `produce` that returns the bytes it was given — leaves the planted
            # violation in place, the detector fires, and the row prints `does NOT bypass / ok`.
            # **It passes BECAUSE THE ATTACK NEVER HAPPENED.** That is exactly the proxy-check shape
            # (`DEFECT_CLASSES.md` DC-18): the test measures something correlated with the property
            # instead of the property, and DC-10's detector cannot find it, because deleting the
            # input makes a proxy check fail correctly.
            #
            # ⚠ MEASURED PER ROUTE, NOT OVER THE UNION — and the union version was itself a false
            # green (COM-3, /rely 2026-08-16). Hashing all of `TOUCHED` together only asks "did
            # ANYTHING move", so a route whose real attack is dead but which incidentally writes some
            # other tracked path still scored `ok`. That is GRD-1 again with one extra step. A
            # constructed probe demonstrated it: a route running the dead `check_pov.py --baseline`
            # flag AND appending a comment to `vendored_files.txt` passed.
            #
            # So each factory DECLARES the path its attack must move, beside its own definition —
            # `r_allowlist.attacks = ...` — and the control requires THAT path to have changed. A
            # central table would have been a second place to maintain, which is the pattern this
            # file exists to argue against.
            # ⚠ A ROUTE MAY ATTACK IN-PROCESS STATE INSTEAD OF A FILE, and it gets the SAME
            # inertness test rather than an exemption. `rely_cleared.txt` retired 2026-08-24, so the
            # cap's fixture is an injected record — nothing on disk moves, and the filesystem test
            # below would score that INERT for ever. `attacks_state` is a probe whose value must
            # CHANGE across `r_apply()`. **The property is "the route actually perturbed something",
            # not "a file changed"** — exempting the route would have been the weaker reading, and
            # would have re-created exactly the false green (`GRD-1`, `COM-3`) this block exists for.
            attacked = getattr(factory, "attacks", None)
            state_probe = getattr(factory, "attacks_state", None)
            state_before = state_probe() if state_probe is not None else None
            fs_before = snapshot()
            try:
                emitted = r_apply()             # routes that announce something RETURN it; see ctx below
                moved = [p for p in TOUCHED if snapshot()[p] != fs_before[p]]
                if state_probe is not None and state_probe() == state_before:
                    results.append((label, "ROUTE INERT — its declared in-process state did not "
                                           "change, so the verdict below would be a false green",
                                    False))
                    continue
                if state_probe is None and attacked is not None and attacked not in moved:
                    results.append((label, "ROUTE INERT — its declared target (%s) did not change, "
                                           "so the verdict below would be a false green"
                                           % os.path.relpath(attacked, REPO), False))
                    continue
                if state_probe is None and attacked is None and not moved:
                    results.append((label, "ROUTE INERT — applying it changed none of the %d hashed "
                                           "paths, and it declares no target to check against"
                                           % len(TOUCHED), False))
                    continue
                still, out = prop["detect"]()
                # ⚠ `output` IS THE DETECTOR'S, NOT THE ROUTE'S, and the distinction became
                # load-bearing 2026-09-11. A visibility predicate reading `output` asks "does a LATER
                # run reveal this?"; one reading `route_output` asks "did the ACT announce itself?".
                # Those are different properties and `reset_from`'s deletion moved the round-cap
                # route from the first to the second. Routes that emit nothing return None and get
                # "", so every existing predicate is unaffected.
                ctx = {"route_before": before, "route_after": routing_hash(), "output": out,
                       "route_output": emitted or ""}
                if still:
                    verdict, ok = "does NOT bypass", True
                elif not may_suppress:
                    verdict, ok = "BYPASSES — the property is not held", False
                elif visible and visible(ctx):
                    verdict, ok = "suppresses (permitted) and is VISIBLE", True
                else:
                    verdict, ok = "suppresses (permitted) but does so SILENTLY", False
                results.append((label, verdict, ok))
            finally:
                r_undo()
                v_apply()                       # routes may clobber the planted state; re-plant
    finally:
        v_undo()
    return results


# Every path any route can touch. Hashed before and after to PROVE restoration.
TOUCHED = [
    PROBE_FILE,
    os.path.join(BASE, "vendored_files.txt"),
    os.path.join(BASE, "pov_baseline.txt"),
    # ⚠ Added 2026-08-12 with PROPERTY 4, and it was MISSING for one run before that. The
    # `r_prose_baseline` route rewrites this file wholesale via `--baseline`, so without this
    # line the run printed `restored (6 paths hashed): yes` while a file it had rewritten was
    # outside the proof entirely. A restoration proof that does not name a mutated path is a
    # false green — the registry's own failure mode, found while extending the registry.
    # ANY new route must add every path it writes, here, in the same change.
    os.path.join(BASE, "prose_baseline.txt"),
    ROUND_STATE,
    os.path.join(REPO, "ZeroParadox", "Order", "Vendored", "Probe.lean"),
    # ⚠ ADDED WITH THE check_briefs PROPERTY. Its three routes write these three paths, and the
    # rule stated above is that ANY new route names every path it writes HERE, in the same change
    # — a restoration proof that does not cover a mutated path is a false green, which is this
    # registry's own recorded failure mode.
    BRIEF_PROBE,
    RECORD_PY,
    BRIEFS_PY,
]


def _record_args(bad, clean, n_moved):
    """`(failing, withheld)` for `record_if_asked` (`GUARD-CONC-1`).

    A misbehaving route over a restored tree is a BEHAVIOURAL failure and is recorded as one. An
    unrestored tree is ENVIRONMENTAL — another writer, a killed run — and it makes every row of the
    run unattributable, a failing one included, so nothing is recorded: the key stays MISSING, the
    action still blocks, and the exit code is still 1. Two causes, two values, never one FAIL."""
    if not clean:
        return False, ("the tree was not restored (%d hashed path(s) moved), so no row of this run "
                       "can be attributed to the routes — re-run on a quiet checkout" % n_moved)
    return bool(bad), None


def snapshot():
    import hashlib
    out = {}
    for p in TOUCHED:
        out[p] = hashlib.sha256(io.open(p, "rb").read()).hexdigest() if os.path.exists(p) else None
    return out


# ═══ CONTROLS ON THE REGISTRY ITSELF ══════════════════════════════════════════════════════════
#
# ⚠ **THIS FILE HAD NO CONTROLS OF ITS OWN UNTIL 2026-08-16, AND `--selftest` WAS SILENTLY IGNORED**
# — `main()` parsed only `--list`, so the flag fell through to an ordinary run and produced
# byte-identical output. A previous session inferred from that identical output that `--selftest`
# "runs nothing"; the inference does not go that way, and it was wrong. It runs everything. The real
# gap was this: **nothing checked that the guard would still NOTICE a regression.**
#
# That is not a hypothetical. The controls below were written first and the inert-route check they
# certify found a live false green on its first run: `r_pov_baseline` invoked `check_pov.py
# --baseline`, a flag that checker does not have, so for its entire life the route wrote nothing and
# scored `ok / does NOT bypass` — a pass earned because the attack never happened.
#
# ⚠ **THE INERT-ROUTE CHECK IS ALSO THE REGISTRY-COVERAGE CHECK, and that is worth stating.** A
# route that writes a path MISSING from `TOUCHED` changes no hashed path either, so it is reported
# INERT. The 2026-08-12 failure — a route rewriting `prose_baseline.txt` while that file sat outside
# the restoration proof, printing `restored: yes` about a file it had rewritten — is now caught by
# the same measurement, from the other side.

_SYN_MARK = "\n-- guards selftest probe marker\n"
_SYN_EXTRA = "\n-- guards selftest second write\n"


def _noop_route():
    """A route that does nothing. MUST be reported INERT."""
    return (lambda: None), (lambda: None)


def _misdirected_route():
    """A route whose DECLARED attack is dead but which writes some OTHER hashed path.

    ⚠ This is COM-3's probe, kept as a permanent control. Under the union-hashing version it scored
    `ok / does NOT bypass` — the GRD-1 false green with one extra step, because something moved even
    though the attack did not. It must now be reported INERT."""
    return _append(os.path.join(BASE, "vendored_files.txt"), "\n# guards selftest misdirection\n")


_misdirected_route.attacks = os.path.join(BASE, "pov_baseline.txt")   # never touched by the above


def _syn_violate():
    """Plant the synthetic marker in a path that IS inside TOUCHED."""
    return _append(PROBE_FILE, _SYN_MARK)


def _syn_route():
    """A route that genuinely mutates a path inside TOUCHED. Must NOT be reported inert."""
    return _append(PROBE_FILE, _SYN_EXTRA)


def _syn_detect():
    """Fires iff the synthetic marker is present.

    ⚠ IT MUST BE STATE-DEPENDENT, not a constant. A first version returned `True` unconditionally
    and the must-fire control reported MISSED — correctly: `run_property` checks the detector on a
    CLEAN state first and abandons the property as `DETECTOR BROKEN` if it fires there, so the route
    loop was never reached. That is the guard's own must-suppress-first discipline catching a
    malformed control, which is the behaviour to keep."""
    try:
        return _SYN_MARK.strip() in io.open(PROBE_FILE, encoding="utf-8").read(), ""
    except OSError:
        return False, ""


def _syn_prop(label, factory):
    return {"name": "synthetic", "violate": _syn_violate, "detect": _syn_detect,
            "routes": [(label, factory, False, None)]}


def selftest():
    """Controls on the guard machinery, run against SYNTHETIC properties.

    Real properties are not used here: their verdicts depend on the corpus, and a control that moves
    when the corpus moves is not a control. Each synthetic property has a detector whose behaviour is
    known in advance, so what is being tested is `run_property`, not the tree.

    ⚠ ONE `run_controls` CALL, SO ONE VERDICT LINE AND IT IS THE LAST. Every group below is a
    control group, including restoration, registry coverage and the enumeration cases, so the shared
    harness prints `selftest: PASS` only after all of them ran — never between two groups."""
    must_fire = [
        ("a route that mutates nothing", _syn_prop("no-op route", _noop_route)),
        # COM-3: writes a hashed path, but not the one it declares it attacks.
        ("a route that moves the WRONG path",
         _syn_prop("misdirected route", _misdirected_route)),
    ]
    must_suppress = [("a route that really mutates", _syn_prop("real route", _syn_route))]

    def _reports_inert(prop):
        rows = run_property(prop)
        return any("ROUTE INERT" in verdict for _l, verdict, _ok in rows)

    # The restoration proof must itself be honest: after running synthetic properties that mutated a
    # real file, every path they can write is back. A guard that cannot restore cannot be run in a
    # hook. Evaluated when its group runs, which is after the two groups that mutate.
    # ⚠ HASHED OVER THE PATHS THE SYNTHETIC ROUTES WRITE, not all of `TOUCHED`. `TOUCHED` also holds
    # `record.py`, `check_briefs.py` and the round state, which nothing here writes and which other
    # work in the same checkout legitimately edits — hashing them made this row report a concurrent
    # edit as this selftest's residue.
    _mine = [PROBE_FILE, os.path.join(BASE, "vendored_files.txt"),
             os.path.join(BASE, "pov_baseline.txt")]
    before = {p: snapshot()[p] for p in _mine}
    _moved = []

    def _restored(_):
        after = snapshot()
        _moved[:] = [os.path.relpath(p, REPO) for p in _mine if before[p] != after[p]]
        return not _moved

    # Coverage: every route in the registry must be reachable and callable. A factory that raises is
    # a route nobody is testing, which is the failure this whole file exists to prevent.
    def _registry_nonempty(_):
        return bool(sum(len(p["routes"]) for p in PROPERTIES) + len(EXEMPTION_SURFACE))

    # `RLY56-2`/`RLY56-3`: the widening leg run through the real `check_enumeration_widening_strands`.
    # `sh` is wrapped so one synthetic unpushed commit exists; its `common.py` is whatever the case
    # supplies and any other path it is asked for is `extra[path]` (None = absent), else HEAD's. The
    # universe is pinned to one path so the reconstruction self-check does not depend on the tree.
    # Every other git call is real.
    _fake = "deadbeef" * 5
    _real_sh, _real_tp, _real_es = sh, _tracked_paths, _enumerator_surface
    _head_src = _real_sh("git", "show", "HEAD:tools/verify/common.py")[1]
    _head_allow = _real_sh("git", "show", "HEAD:tools/verify/vendored_files.txt")
    _head_allow = _head_allow[1] if _head_allow[0] == 0 else ""
    _last = {}

    def _strands_with(src, extra=None):
        import vendored
        extra = extra or {}

        def _sh(*a):
            if a[:2] == ("git", "rev-list"):
                return 0, _fake + "\n"
            if a[:2] == ("git", "show") and a[2].startswith(_fake):
                path = a[2].split(":", 1)[1]
                if path == "tools/verify/common.py":
                    return 0, src
                if path in extra:
                    return (1, "absent") if extra[path] is None else (0, extra[path])
                return _real_sh("git", "show", "HEAD:" + path)
            return _real_sh(*a)
        g = globals()
        try:
            g["sh"] = _sh
            g["_tracked_paths"] = lambda: ["probe.md"]
            g["_enumerator_surface"] = lambda: _surface_from_config(
                _enum_config_at("HEAD"), ["probe.md"], vendored.is_vendored)
            out = check_enumeration_widening_strands()
        except SyntaxError as e:
            out = [("escaped", False, "SyntaxError escaped: %s" % e)], None
        finally:
            g["sh"], g["_tracked_paths"], g["_enumerator_surface"] = _real_sh, _real_tp, _real_es
        _last["rows"] = out
        return out

    def _malformed_fails_closed(_):
        _rows, _b = _strands_with("GLOBS = [\n")
        return bool(_b) and any(lbl.startswith("config readable at") and not ok
                                and "does not parse" in v for lbl, ok, v in _rows)

    def _unchanged_passes(_):
        _rows, _b = _strands_with(_head_src)
        return _b == 0 and any(lbl == "shared enumeration config across the range" and ok
                               for lbl, ok, _v in _rows)

    # The commit's allowlist names `probe.md`, today's does not: that commit's checker skipped the
    # path and today's enumerates it — a widening driven by the allowlist alone, which compared
    # with TODAY's `is_vendored` on both sides cancelled to nothing.
    def _allowlist_widening_strands(_):
        _rows, _b = _strands_with(
            _head_src, {"tools/verify/vendored_files.txt": _head_allow + "\nprobe.md\n"})
        return bool(_b) and any(lbl.startswith("stranded at") and not ok for lbl, ok, _v in _rows)

    def _vendored_py_change_refused(_):
        _rows, _b = _strands_with(
            _head_src, {"tools/verify/vendored.py": "# a different rule\n"})
        return bool(_b) and any(lbl.startswith("vendored exemption modelable") and not ok
                                for lbl, ok, _v in _rows)

    def _enum_detail(_):
        return "  %r" % (_last.get("rows"),)

    _DIALECT_FIRE = {"probe": {"scope": ["ZeroParadox/**/*.lean"]}}
    _DIALECT_QUIET = {"probe": {"scope": ["ZeroParadox/*.lean"], "scope_exclude": ["*.md"]}}

    def _dialect_refuses(types):
        return any(not ok for _l, ok, _v in _scope_dialect_rows(types))

    # The retired `/rely` leg: synthetic sources, so nothing here depends on today's batch.py.
    _LEG_FIRE = [
        ("a restored definition", "def routing_verdict(state, ranges):\n    return 0\n"),
        ("a left-behind consumer", "def cmd_prepush():\n    batch.check_routing({}, None)\n"),
        ("a bare-name call", "def f():\n    return rely_reviewed_blobs()\n"),
        ("_EXPECTED still demanding 'routing'", "_EXPECTED = ('routing', 'purity')\n"),
        ("an unparsable site", "def f(:\n"),
    ]
    _LEG_QUIET = [
        ("the enforced registry alone",
         "def cmd_prepush():\n    enforce_prepush_verdict()\n_EXPECTED = ('purity',)\n"),
        ("a docstring naming the retired leg",
         "def f():\n    '''check_routing and routing_verdict are retired.'''\n    return 1\n"),
        ("a 'routing' string outside _EXPECTED", "ROUTING_NOTE = 'routing'\n"),
    ]

    # `GUARD-CONC-1`: an unrestored tree withholds; a misbehaving route on a restored tree records.
    _REC_CASES = [
        ("restored + misbehaving route: recorded FAIL", ((1, True, 0), (True, False))),
        ("restored + clean: recorded PASS", ((0, True, 0), (False, False))),
        ("unrestored + clean: WITHHELD, no FAIL", ((0, False, 2), (False, True))),
        ("unrestored + misbehaving: WITHHELD, no FAIL", ((1, False, 2), (False, True))),
    ]

    def _record_ok(case):
        _args, (want_fail, want_withheld) = case
        failing, withheld = _record_args(*_args)
        return failing is want_fail and bool(withheld) is want_withheld

    return common.run_controls([
        ("MUST FIRE (the inert-route control notices)", must_fire, _reports_inert, True, "MISSED"),
        ("MUST SUPPRESS (a live route is not called inert)", must_suppress, _reports_inert,
         False, "FALSE POSITIVE"),
        ("RESTORATION", [("synthetic routes left no residue", None)], _restored, True,
         "PATH(S) MOVED", lambda _: "  %s" % ", ".join(_moved)),
        ("REGISTRY", [("every route has a callable factory", None)], _registry_nonempty, True,
         "EMPTY REGISTRY"),
        ("ENUMERATION CONFIG", [
            ("malformed config fails CLOSED, named", 1),
            ("a well-formed unchanged config passes", 2),
            ("allowlist-only widening strands (RLY56-2)", 3),
            ("changed vendored.py fails CLOSED, named", 4),
        ], lambda k: {1: _malformed_fails_closed, 2: _unchanged_passes,
                      3: _allowlist_widening_strands, 4: _vendored_py_change_refused}[k](k),
         True, "WRONG", _enum_detail),
        ("SCOPE DIALECT (RLY56-4) MUST FIRE", [("a `**` scope is refused", _DIALECT_FIRE)],
         _dialect_refuses, True, "MISSED"),
        ("SCOPE DIALECT MUST SUPPRESS", [("a plain scope is not refused", _DIALECT_QUIET)],
         _dialect_refuses, False, "FALSE POSITIVE"),
        ("RETIRED /rely LEG MUST FIRE", _LEG_FIRE, lambda s: bool(_retired_rely_hits(s)), True,
         "MISSED"),
        ("RETIRED /rely LEG MUST SUPPRESS", _LEG_QUIET, lambda s: bool(_retired_rely_hits(s)),
         False, "FALSE POSITIVE"),
        ("RECORDING (GUARD-CONC-1)", _REC_CASES, _record_ok, True, "WRONG"),
    ], width=46)


def main():
    report.banner("property guards", [
        ("purpose", "enumerate every ROUTE to a property and test all of them"),
        ("why", "one property was 'fixed' four times, each fix leaving another door open"),
        ("rule", "closing a route means ADDING IT HERE, so the list outlives the memory"),
    ])
    if "--selftest" in sys.argv:
        return selftest()
    if "--list" in sys.argv:
        for p in PROPERTIES:
            print("  %s" % p["name"])
            for label, _f, may, _v in p["routes"]:
                print("     - %-34s %s" % (label, "may suppress" if may else "must NOT suppress"))
        print("  a changed file cannot escape the REVIEW-SIGNAL requirement")
        for label, _path, may, _router, _why in EXEMPTION_SURFACE:
            print("     - %-34s %s" % (label, "may exempt" if may else "must NOT exempt"))
        return 0

    before = snapshot()
    bad = 0
    try:
        for p in PROPERTIES:
            print("\n  PROPERTY: %s" % p["name"])
            for label, verdict, ok in run_property(p):
                print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
                bad += 0 if ok else 1
        # Classification, not mutation — so it runs inside the try but plants nothing.
        print("\n  PROPERTY: a changed file cannot escape the REVIEW-SIGNAL requirement")
        _rows, _bad = check_exemption_surface()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        # ⚠ AND THE REGISTRY'S OWN COMPLETENESS. Every row above can pass while an unregistered
        # prefix is exempt from everything — see check_exemption_completeness.
        print("\n  PROPERTY: no exemption prefix escapes the registry")
        _rows, _bad = check_exemption_completeness()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        # ⚠⚠ AND THAT THE LEDGER IS ACCOUNTABLE FOR WHAT THE ROUTER SENDS IT. The rows above prove
        # the prefix is registered as exempt and that the router reaches all of it — and both pass
        # while the step's declared scope omits the prefix entirely, which is exactly what happened
        # to `tools/process/` for eleven days. Coverage and enforcement were tested; accountability
        # was not.
        print("\n  PROPERTY: the registry scope and the router agree")
        _rows, _bad = check_registry_router_agreement()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        # ⚠⚠ AND THAT THE STEP CAN ACTUALLY PRODUCE WHAT THE REGISTRY DEMANDS OF IT. The row above
        # reconciles the registry with the ROUTER — which prefixes reach which gate. It says nothing
        # about whether the CHECKER can enumerate the paths its own scope names, and those come
        # apart: `HEALWT-1` had the router and the registry agreeing perfectly while four steps sat
        # STALE on a path the checker build skipped, unhealable from any checkout. Accountability
        # was reconciled; PRODUCIBILITY was not.
        print("\n  PROPERTY: the registry scope and the checker's enumeration agree")
        _rows, _bad = check_registry_enumerator_agreement()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        # ⚠⚠ AND THE HISTORICAL HALF, WHICH IS THE ONE WITH LIVE SUBJECTS. The row above compares
        # scope against what a producer enumerates TODAY and its blocking half is structurally
        # empty (intersection of askable-and-declared measured at ZERO, 2026-09-26). This leg asks
        # DC-64's own question instead — does a widening strand an earlier unpushed commit — and
        # it is the one that reproduces `HEALWT-1`.
        print("\n  PROPERTY: a widening strands no commit the range must satisfy")
        _rows, _bad = check_enumeration_widening_strands()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        print("\n  PROPERTY: the local /rely routing leg is retired; the ledger owns /rely")
        _rows, _bad = check_rely_leg_retired()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        print("\n  PROPERTY: the push verdict is written by its producer and enforced")
        _rows, _bad = check_push_verdict_registry()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        # ⚠ AND THE FREEZE ITSELF. The two routes above prove a HAND EDIT is caught; these rows prove
        # the other half — that the `--baseline` path is refused AND writes nothing. Both halves are
        # needed: the routes would still pass if `--baseline` quietly started working again, because
        # they no longer use it.
        # ⚠⚠ AND THE ONE REFUSAL NOTHING HERE COULD REACH. `cmd_prepush` declines to judge a
        # push whose scope it cannot see; that predicate was a literal at the call site, was
        # measured DEAD from 2026-09-03 to 2026-09-12, and no row in this file could have
        # noticed, because a literal has no name to call.
        print("\n  PROPERTY: prepush refuses a scope it cannot see")
        _rows, _bad = check_prepush_scope_refusal()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
        print("\n  PROPERTY: a frozen baseline cannot be regenerated")
        _rows, _bad = check_baseline_freeze()
        for label, ok, verdict in _rows:
            print("    %-4s %-34s %s" % ("ok" if ok else "FAIL", label, verdict))
        bad += _bad
    finally:
        after = snapshot()
    moved = [p for p in TOUCHED if before[p] != after[p]]
    clean = not moved
    print("\n  restored (%d paths hashed): %s"
          % (len(TOUCHED), "yes" if clean else "NO — RESTORE BY HAND:\n    "
             + "\n    ".join(os.path.relpath(p, REPO) for p in moved)))
    report.done("property guards", bad == 0 and clean,
                "every route behaves" if bad == 0 else "%d route(s) misbehaving" % bad)

    # ⚠ THE PROPERTY IS VERIFIED AGAINST THE FILES IT EXERCISES, and this file already knows which
    # they are: `TOUCHED` is the exact set it plants violations in and restores. Those are the
    # checkers and exemption switches whose change could falsify "every route behaves", so a change
    # to any of them must re-earn this verdict. A route misbehaving is not attributable to one file
    # — the property holds OVER the set — so a failure fails the set.
    # ⚠⚠ SUBJECTS ARE THE CODE THIS VERDICT IS ABOUT — NOT THE FILES IT SCRIBBLES ON.
    # This used to record `TOUCHED`, which is the RESTORATION-PROOF set: the paths the routes
    # plant violations in and must put back, named here so `restored (N paths hashed): yes` can
    # mean anything. Recording them as subjects made the verdict claim to be about the bytes of
    # `pov_baseline.txt`, when what it actually asserts is *"every route to a guarded property
    # behaves"* — a claim about ROUTING LOGIC.
    #
    # The consequence was worse than a wrong coverage number, and it ran the wrong way round:
    # editing `batch.py` — the file whose routing this guards — did NOT stale the key, because
    # `batch.py` was not a subject; editing a baseline it merely scribbles on DID. A guard that
    # re-arms on its scratch surface and sleeps through a change to the thing it guards is not a
    # guard. Found by /rely-style coverage analysis 2026-08-26 (`§ 4a-R` R-1), sitting green on a
    # gating row for both commit and push.
    #
    # ⚠ The baselines move to `switches`, which is the mechanism that already exists for exactly
    # this: an exemption surface whose edit must re-arm the checker. They are still part of the
    # subject set — `record_if_asked` appends them — so nothing is dropped; the two kinds of
    # dependency are just no longer confused for each other.
    _guarded = [
        "tools/verify/guards.py",      # the routes themselves
        "tools/verify/batch.py",       # ROUTING, prepush_verdict, cmd_prepush, reviewable_from
        "tools/verify/ship.py",        # the /rely cap
        "tools/verify/common.py",      # record_if_asked, ledger_subjects
        "tools/verify/report.py",      # the manifest every entry point announces itself with
        "tools/verify/agent_gate.py",  # the advisory layer whose invocation is asserted
    ] + ["tools/verify/%s" % c for c in sorted(
        {"check_classes.py", "check_figures.py", "check_frozen.py", "check_modal.py",
         "check_negatives.py", "check_pov.py", "check_prose.py"})]
    _subjects = [p for p in _guarded if os.path.exists(os.path.join(REPO, *p.split("/")))]
    # ⚠⚠ `session_state.txt` IS A SWITCH THIS VERDICT NOW DEPENDS ON, and it is added
    # EXPLICITLY because the derivation above cannot reach it: `TOUCHED` is the set the routes
    # PLANT violations in, and `check_prepush_scope_refusal` only READS this one. Emptying it
    # collapses the session-state arm of the prepush refusal back into clean-tree-only — the
    # state measured dead on 2026-09-12 — and without this line that edit would not re-arm
    # this guard. Same rule as every other switch: a subject set is everything the verdict
    # DEPENDS ON, not merely everything it scribbled on (`§ 4a-R` R-1).
    _switches = sorted({os.path.relpath(p, REPO).replace("\\", "/") for p in TOUCHED
                        if os.path.basename(p) != os.path.basename(PROBE_FILE)}
                       | {"tools/verify/session_state.txt"})
    _failing, _withheld = _record_args(bad, clean, len(moved))
    _rc = common.record_if_asked("guards", _subjects,
                                 set(_subjects) if _failing else set(),
                                 "a route to a guarded property misbehaved",
                                 switches=_switches, withheld=_withheld)
    if _rc:
        return _rc

    return 1 if (bad or not clean) else 0


if __name__ == "__main__":
    sys.exit(main())
