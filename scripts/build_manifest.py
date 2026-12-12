#!/usr/bin/env python3
"""Generator for ZeroParadox/MANIFEST.md — the Lean-sources manifest.

Ground truth is the tree itself: every `ZeroParadox/**/*.lean` file is classified
**core** vs **experimental** by whether it carries the in-file `-- EXPERIMENTAL`
header (the same header the manifest documents), grouped by its domain folder, and
titled from its `# ...` module-docstring header. The editorial preamble (the
central-claim framing) is a fixed string, carried verbatim from the hand-written
original with only the reorg-dead filenames corrected.

So the manifest can no longer drift on a file move/rename/add — rerun it.

Run:  python scripts/build_manifest.py   (this folder is its only home; the mirror rule was retired 2026-08-15)
Out:  ZeroParadox/MANIFEST.md
"""
import os, re, sys
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(REPO, "ZeroParadox")
OUT = os.path.join(SRC, "MANIFEST.md")

PREAMBLE = """# ZeroParadox Lean sources - manifest

This folder holds the Lean 4 formalization for the Zero Paradox framework. It contains two kinds of file,
and this manifest says which is which so a reader knows what to read. Files in the **experimental** class
also carry a one-line `-- EXPERIMENTAL (branch scaffolding)` header at the top.

This material grew out of a broader exploratory arc that is kept privately; only the rigorous, review-cleared
Lean is surfaced here. The speculative interpretation behind it is deliberately not part of this repository.

The single best entry point is **`ZeroParadox/BottomCannotBe.lean`**: a machine-checked index that
gathers the established results about the bottom role (in its § ROLE: "⊥ is a position in a structure (a
carrier with its order, or a category); a partial order has at most one occupant, possibly none; a preorder
may have several; a category's are unique up to isomorphism", since "in a category any two initial objects
are isomorphic") across every layer and organizes them
by a classification schema. Within this repository the shorthand for it is "Bottom-Meta". It declares
no named theorem or definition of its own: it `#check`s already-proved results, so building it recompiles
every result it cites, and it adds anonymous `example`s that state supporting facts or test the strength or
scope of a reading; it is a curated map of what is established, not a source of new named results.

**On the central claim (read this first).** The organizing thesis is that one structural role, the diagonal
fixed point (after Lawvere 1969 and Yanofsky 2003), recurs across several domains, and which point fills it is settled domain
by domain (read as a point the framework's step sends to itself and to nothing else, the Quine-atom role,
it is filled in well-founded set theory by nothing: `zfset_quine_role_unoccupied`, indexed in
`ZeroParadox/DieCannotBe.lean`); the faces proved are indexed
in `ZeroParadox/BottomCannotBe.lean`, `ZeroParadox/DiagonalFixedPoint.lean` and the
`ZeroParadox/**/*CannotBe.lean` indexes. What is **proved** is the *membership* and the *recurrence of
the slot structure*. The reading that the occupants of that role, read in one chart as each carrier's least
element and in the other as the pole (a "CHART claim, not a point identity", `ZeroParadox/BottomCannotBe.lean`
§ INVERSION: "`Statement:` COINCIDENCE — in any `InfinitudeFloor`, the complexity at the floor is
`⊤ : ℕ∞`", `infinitude_forces_infinite_complexity` in `ZeroParadox/Valuation/InfinitudeFloor.lean`
(experimental); § The infinitude in two charts, "`Reading:` COINCIDENCE, Tim's reading": ℤ_[2]'s 0, "the same point read in ℚ_[2] is the floor of
`q2InfinitudeFloor`, `cx = ⊤` there", and "either face for ⊥ of a `ZPSemilattice`" is Tim's commitment),
are *one object* is retired as ill-typed (object
equality across categories does not typecheck and is not invariant under equivalence; for the equivalence
principle see Ahrens and North, "Univalent foundations and the equivalence principle", arXiv:2202.01892,
§ 2, as `CLAIMS.md` cites it); what separates the members
is proved property by property (`seam_unique_among_named`, `ZeroParadox/Category/SeamUniqueness.lean`
(experimental): for a `ZPSemilattice` `L` with `HasNoTop L`, the `ModuleCat ℂ` object `fD_functor.obj 0` is a zero object; the Kleisli object `fC_functor.obj 0`, the
point set `{0}` of `Q₂` in `TopCat`, and `forkZPCategory.zpInitial` are not; and ⊥ of `L` is least and
not greatest).
The index above is where the precise line between proved and conjectural is kept.
"""

TITLE_RE = re.compile(r"^#\s+(.+?)\s*$")

def scan():
    """Return {folder: [(relpath, title, experimental_bool)]}."""
    out = {}
    for dp, _, files in os.walk(SRC):
        for fn in sorted(files):
            if not fn.endswith(".lean"):
                continue
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, REPO).replace(os.sep, "/")
            parts = rel.split("/")
            folder = parts[1] if len(parts) >= 3 else "(root)"
            with open(full, encoding="utf-8") as f:
                lines = [ln.rstrip("\n") for ln in f]   # whole file: Meta files put the docstring after a ~140-line import block
            exp = any(ln.startswith("-- EXPERIMENTAL") for ln in lines[:3])
            title = None
            for i, ln in enumerate(lines):         # 1st choice: a markdown `# Title` (the common `/-! # ...` style)
                m = TITLE_RE.match(ln)
                if m:
                    title = m.group(1)
                    # A header that WRAPS to a second line would otherwise yield a fragment row.
                    # Join continuation lines: non-blank, not a new heading, not the end of the
                    # docstring, and not the start of the body (a `##` section or a `-`/`*` bullet).
                    # Measured 2026-08-02: two MANIFEST rows read as sentence fragments because this
                    # loop took only the first physical line of a wrapped title.
                    for nxt in lines[i + 1:]:
                        s = nxt.strip()
                        if not s or s.startswith(("#", "-", "*", ">", "|")) or s.endswith("-/"):
                            break
                        title = title.rstrip() + " " + s
                    break
            if title is None:                      # fallback: first prose line inside the leading /- or /-! block
                started = False
                for ln in lines:
                    s = ln.strip()
                    if not started:
                        if s.startswith("/-"):
                            started = True
                            after = s[3:].strip() if s.startswith("/-!") else s[2:].strip()
                            if after:
                                title = after.lstrip("# ").strip(); break
                        continue
                    if s and not s.startswith(("-", "#")):
                        title = s.lstrip("# ").strip(); break
            # RIDE-ALONG: `Foo.md` beside `Foo.lean` holds the argument this file used to carry
            # in its module docstring. It is nested under its `.lean` below, because the PAIRING
            # is the structure. Without this the manifest silently omits every converted essay.
            ride = None
            md = full[:-5] + ".md"
            if os.path.exists(md):
                mrel = os.path.relpath(md, REPO).replace(os.sep, "/")
                mtitle = None
                with open(md, encoding="utf-8") as g:
                    for ln in g:
                        m = TITLE_RE.match(ln.rstrip())
                        if m:
                            mtitle = m.group(1)
                            break
                ride = (mrel, mtitle or os.path.basename(md))
            out.setdefault(folder, []).append((rel, title or fn, exp, ride))
    return out

# folder -> human domain label
DOMAIN = {
    "Order": "Order / lattice (ZP-A, ZP-E)", "Valuation": "Valuation / number theory (ZP-B, ZP-F)",
    "Information": "Information (ZP-C)", "State": "State / Hilbert (ZP-D)",
    "Reals": "Reals (counterexamples)", "Category": "Category theory (ZP-G, ZP-H)",
    "Multihomed": "Multi-homed bridges (ZP-H)", "Settheory": "Set theory / AFA (ZP-J)",
    "Computability": "Computability (ZP-K, ZP-J)", "Ordinal": "Ordinals / proof theory (ZP-L, ZP-M, ZP-N)",
    "Algebra": "Algebra / wheel (ZP-J)", "Meta": "Meta / tooling (not framework content)",
    "Vendored": "Vendored external code (Mathlib / CGT / GuardianEngineAI corpus auditor)", "(root)": "Root",
}
ORDER = ["Order","Valuation","Information","State","Reals","Category","Multihomed","Settheory",
         "Computability","Ordinal","Algebra","(root)","Meta","Vendored"]

def section(data, want_exp):
    lines = []
    for folder in ORDER + [f for f in sorted(data) if f not in ORDER]:
        items = [t for t in data.get(folder, []) if t[2] == want_exp]
        if not items:
            continue
        lines.append(f"\n### {DOMAIN.get(folder, folder)}\n")
        for rel, title, _, ride in sorted(items):
            lines.append(f"- `{rel}` - {title}")
            if ride:
                lines.append(f"  - ride-along docs: `{ride[0]}` - {ride[1]}")
    return "\n".join(lines)

def main():
    data = scan()
    core = section(data, False)
    exp = section(data, True)
    ncore = sum(1 for v in data.values() for t in v if not t[2])
    nexp = sum(1 for v in data.values() for t in v if t[2])
    page = (PREAMBLE
            + f"\n## Core (finalized results - read these)\n"
            + "\nThe framework's reviewed, load-bearing Lean, organized by domain folder. "
            + "The formal layers live here; `ZeroParadox/BottomCannotBe.lean` (Bottom-Meta) is the curated index over them.\n"
            + core
            + f"\n\n## Experimental (branch scaffolding - the lab notebook)\n"
            + "\nThese carry the `-- EXPERIMENTAL` header: the exploratory work the core results were distilled from, "
            + "kept for transparency. The load-bearing results among them are cited by `ZeroParadox/BottomCannotBe.lean`; "
            + "the rest are probes, dead ends, and honest negatives.\n"
            + exp
            + f"\n\n---\n\n*Generated by `build_manifest.py` from the Lean tree + each file's `-- EXPERIMENTAL` header. "
            + "Rerun after adding, moving, or renaming a file.*\n")
    # No file counts on the page: a public page carries no exact count unless dated, and a
    # date would make every regeneration differ. The counts stay on stdout below.
    # newline="" keeps LF: without it Python translates \n to \r\n on Windows, and every
    # regeneration then trips git's CRLF warning against the repo's `* text=auto eol=lf`.
    with open(OUT, "w", encoding="utf-8", newline="") as f:
        f.write(page)
    print(f"wrote {OUT}  ({ncore} core, {nexp} experimental, {ncore+nexp} files)")

if __name__ == "__main__":
    main()
