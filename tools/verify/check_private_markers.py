#!/usr/bin/env python3
"""Block any tracked file whose INDEXED content carries a private-material marker.

Private working material that lives outside this repository marks itself with one line of the form
`<!-- PRIVATE-<KIND>: never publish -->` (KIND is upper-case letters, digits and hyphens). Any such
line reaching the index of this public repository is a leak, whatever the file is called and
wherever it sits, so the check keys on CONTENT, never on a path list: a copied file keeps its
marker when it is renamed or moved.

Scope: every path in the index, read as the STAGED blob (`ls-files -s` then `cat-file --batch`),
so what is checked is exactly what a commit would record, not the working copy. Binary blobs
(a NUL byte in the first 8 KB) are skipped and counted.

Exit codes:  0 clean  ·  1 a marker is staged (BLOCK)  ·  2 the index could not be read or was
empty, so nothing was checked (fails CLOSED; R-ZERONULL: an unread index is not a clean one).

    check_private_markers.py              # scan the index
    check_private_markers.py --selftest   # controls: both directions plus the unreadable case
"""
import re
import subprocess
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import common  # noqa: E402

# Built from parts so that this file never carries a line the pattern matches.
_TAG = "PRIVATE" + "-"
MARKER = re.compile(re.escape(_TAG) + r"[A-Z][A-Z0-9-]*:\s*never publish")
EXIT_UNREAD = 2


def staged_blobs():
    """`[(path, blob)]` from the index, or None when it cannot be read or is empty."""
    try:
        out = subprocess.run(["git", "ls-files", "-s"], cwd=str(common.REPO),
                             capture_output=True, text=True, encoding="utf-8",
                             errors="replace", check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    rows = []
    for line in out.splitlines():
        meta, _, path = line.partition("\t")
        bits = meta.split()
        if path and len(bits) >= 2 and len(bits[1]) == 40 and bits[0] != "160000":
            rows.append((path.strip(), bits[1]))
    return rows or None


def read_blobs(blobs):
    """`{blob: bytes}` via one `cat-file --batch` call, or None on failure."""
    if not blobs:
        return {}
    try:
        p = subprocess.run(["git", "cat-file", "--batch"], cwd=str(common.REPO),
                           input="\n".join(blobs).encode() + b"\n",
                           capture_output=True, check=True)
    except (OSError, subprocess.CalledProcessError):
        return None
    data, out, i = p.stdout, {}, 0
    while i < len(data):
        nl = data.index(b"\n", i)
        head = data[i:nl].split()
        if len(head) < 3 or head[1] != b"blob":
            return None
        size = int(head[2])
        out[head[0].decode()] = data[nl + 1:nl + 1 + size]
        i = nl + 1 + size + 1
    return out


def findings(named_texts):
    """`(hits, binary)`: hits is `[(path, line_no, line)]` over `[(path, bytes)]`."""
    hits, binary = [], 0
    for path, raw in named_texts:
        if b"\0" in raw[:8192]:
            binary += 1
            continue
        for n, line in enumerate(raw.decode("utf-8", errors="replace").splitlines(), 1):
            if MARKER.search(line):
                hits.append((path, n, line.strip()[:120]))
    return hits, binary


def scan():
    rows = staged_blobs()
    if rows is None:
        print("check_private_markers: the index could not be read or is empty; "
              "NOTHING WAS CHECKED (failing closed)")
        return EXIT_UNREAD
    contents = read_blobs(sorted({b for _p, b in rows}))
    if contents is None or any(b not in contents for _p, b in rows):
        print("check_private_markers: staged blobs could not be read; NOTHING WAS CHECKED "
              "(failing closed)")
        return EXIT_UNREAD
    hits, binary = findings([(p, contents[b]) for p, b in rows])
    print("check_private_markers: scanned %d indexed file(s), %d binary skipped"
          % (len(rows) - binary, binary))
    for path, n, line in hits:
        print("  BLOCK %s:%d  private-material marker staged: %s" % (path, n, line))
    if hits:
        print("check_private_markers: %d marker line(s) staged. Private material must not enter "
              "this repository: unstage it and keep it in the private repo." % len(hits))
        return 1
    print("check_private_markers: no private-material marker in the index")
    return 0


def selftest():
    mark = "<!-- " + _TAG + "PERSONA: never publish -->"
    cases = [
        ("MUST FIRE: marker on its own line", [("a.md", (mark + "\nbody\n").encode())], 1),
        ("MUST FIRE: marker mid-file in a renamed copy",
         [("docs/notes.txt", ("x\ny\n" + mark + "\n").encode())], 1),
        ("MUST FIRE: another KIND", [("b.md", mark.replace("PERSONA", "RUN-2").encode())], 1),
        ("MUST SUPPRESS: clean text", [("c.md", b"nothing private here\n")], 0),
        ("MUST SUPPRESS: lower-case near miss",
         [("d.md", ("<!-- " + _TAG.lower() + "persona: never publish -->").encode())], 0),
        ("MUST SUPPRESS: tag without the never-publish clause",
         [("e.md", (_TAG + "PERSONA: draft").encode())], 0),
        ("MUST SUPPRESS: binary blob carrying the bytes", [("f.bin", b"\0" + mark.encode())], 0),
    ]
    bad = 0
    for label, texts, want in cases:
        got = len(findings(texts)[0])
        ok = (got > 0) == (want > 0)
        bad += not ok
        print("  %s %s (hits=%d)" % ("ok  " if ok else "*** FAIL", label, got))
    # The unreadable case: an empty index must fail closed with its own code, never 0.
    real = staged_blobs
    globals()["staged_blobs"] = lambda: None
    try:
        rc = scan()
    finally:
        globals()["staged_blobs"] = real
    ok = rc == EXIT_UNREAD
    bad += not ok
    print("  %s MUST FIRE: unreadable index fails closed with exit %d (got %d)"
          % ("ok  " if ok else "*** FAIL", EXIT_UNREAD, rc))
    # The source of this file must not itself trip the scan.
    src = open(__file__, encoding="utf-8").read().encode()
    ok = not findings([("self", src)])[0]
    bad += not ok
    print("  %s MUST SUPPRESS: this checker's own source" % ("ok  " if ok else "*** FAIL"))
    print("selftest: %s" % ("PASS" if not bad else "FAIL (%d)" % bad))
    return 1 if bad else 0


if __name__ == "__main__":
    if "--selftest" in sys.argv[1:]:
        sys.exit(selftest())
    sys.exit(scan())
