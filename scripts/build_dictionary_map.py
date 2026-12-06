#!/usr/bin/env python3
"""Generator for "The Bottom Element (⊥) - Dictionary and Map".

SSOT: MAP data from `build_bottom_matrix.py` (CELLS/SLOTS); apophatic entries + glosses below. Witness
theorem names are RESOLVED against the actual Lean source (`ZeroParadox/**/*.lean`) at generation time:
each resolvable name becomes a relative link `ZeroParadox/File.lean`; names that do not resolve are printed
as a warning. So the page cannot link a witness the Lean does not contain.

Assumes the output .md lives at the REPO ROOT (relative links point into `ZeroParadox/`).

MAP data (CELLS/SLOTS) is imported from build_bottom_matrix.py, the data module beside this one in
`scripts/`; this file is the one that emits the public page. Both are tracked, so a clone can
regenerate BOTTOMELEMENT.md -- which was NOT true before 2026-08-29, when the data module was
gitignored and this generator could only fail with an explanation.

Run:  python scripts/build_dictionary_map.py   (this folder is its only home since 2026-08-15)
Out:  BOTTOMELEMENT.md at the repo root   (Mermaid + relative links render on GitHub)
"""
import sys, os, re
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, os.path.dirname(__file__))
# The CELLS data module sits beside this one in `scripts/`, so a clone can regenerate the page.
# ⚠ IT DID NOT USED TO. Until 2026-08-29 `build_bottom_matrix.py` lived in gitignored
# `.claude-local/`, which meant a PUBLISHED artifact had a source nobody outside this machine could
# run, and this import existed only to fail with a polite explanation. That is the shape R-SCRIPTS
# retired the script mirror over: published output, private source, outside the integrity check,
# drifting unnoticed. It also slipped R-SCRIPTS' own test for a private-only script -- "emits no
# tracked artifact" -- because it does not EMIT `BOTTOMELEMENT.md`, it SUPPLIES its content, and
# those are different verbs.
from build_bottom_matrix import CELLS, SLOTS, classify, GLYPH, dyn_glyph

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(REPO_ROOT, "BOTTOMELEMENT.md")  # front-door reference at repo root (relative links resolve from here)

# --- Resolver: name -> (path, KIND), both scanned from the actual Lean source ---
# The KIND is DERIVED, never asserted.  A witness is not always a theorem: a property a structure
# is DEFINED BY is carried by a class field, which the class ASSUMES and each instance discharges.
# The scanner reports the KEYWORD it found and the page prints exactly that.
# ⚠ The keyword is a SYNTACTIC proxy. Do not infer the type's universe from it anywhere in this
# file: `def` and `instance` inhabit `Prop` as freely as `Type`. See `witness_note`.
# ⚠ ONE name pattern, consumed by the three DECLARATION scanners: `_DECL`, `_scan_external` and
# `_BLOCK_OPEN`. A single constant, so they cannot drift apart.
#
# It states NO alphabet - a declaration name runs until a character that cannot be inside one.
# A pattern narrower than the language TRUNCATES, and a truncated key names a declaration that does
# not exist, which then resolves on a SINGLE hit where the multi-hit guard cannot fire. Measured
# over the 7933 pinned Mathlib files: an enumerated character class leaves 431 such truncations
# (it must cover at least `.` and the letterlike symbols of `splits_ℚ_ℂ`, `ε_up_ℤ`); this leaves 0.
#
# ⚠ Do NOT extend this constant to the patterns that scan PROSE. A declaration name is delimited
# by Lean syntax; a token in an English sentence is not, so a pattern that stops only at structural
# characters is right for the first and wrong for the second.
_LEAN_ID = r"[^\s(){}\[\]:,]+"
_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+|scoped\s+|local\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(" + _LEAN_ID + ")")
# ⚠ The PROPERTY is "no index key names a declaration that does not exist". Do not read any
# comment here as an inventory of its routes, and do not let one assert the property is closed:
# a comment cannot be audited, and four routes to this property were each closed in a separate
# change whose comment implied the property was shut.
# A field inside a `class`/`structure ... where` body: indented `name :` (never `:=`, which is a
# value, and never a tactic line, which is excluded by requiring the block context).
_FIELD = re.compile(r"^[ \t]{1,6}([A-Za-z][A-Za-z0-9_']*)\s*:(?!=)")
_BLOCK_OPEN = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+|scoped\s+|local\s+)*"
    r"(?:class|structure)\s+(" + _LEAN_ID + ")")

def type_head(rest):
    """The head symbol of a declaration's TYPE, from the text following its name.

    Finds the first `:` at bracket depth 0 (so binders `{X : C}` / `(h : P)` / `[Inst]` are
    skipped) and returns the first identifier after it. Returns None when the declaration gives
    no explicit type (e.g. `abbrev IsInitial (X : C) := …`), which is itself informative: a
    declaration with no stated type is not a stated proposition."""
    depth = 0
    for i, ch in enumerate(rest):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            if rest[i + 1:i + 2] == "=":        # `:=`, the value, not a type ascription
                return None
            m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_'.]*)", rest[i + 1:])
            return m.group(1) if m else None
    return None

_COMMENT_OPEN = re.compile(r"/-")
_COMMENT_CLOSE = re.compile(r"-/")
_NS_OPEN = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
_NS_END = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")

def _ns_track(line, stack):
    """Maintain the enclosing `namespace` stack so a declaration can be FULLY QUALIFIED.

    Without this the index keys on the bare declared name, and two unrelated declarations sharing
    one name are indistinguishable - which is exactly the `IsInitial` collision (category theory
    vs set theory) and the `IsZero` mis-resolution. `section Foo` is deliberately NOT tracked:
    a named section scopes but does not prefix, so only `namespace` contributes to the name."""
    m = _NS_OPEN.match(line)
    if m:
        stack.extend(m.group(1).split("."))
        return stack
    m = _NS_END.match(line)
    if m:
        parts = m.group(1).split(".")
        if stack[-len(parts):] == parts:      # matches a namespace; a section `end` will not
            del stack[-len(parts):]
    return stack

_OPEN = re.compile(r"^\s*open\s+(.*)$")

def _open_track(line, opened):
    """Collect the namespaces a file `open`s, so a type head written short resolves as Lean
    resolves it. Measured 2026-11-30: `IsLimit` has two declaration sites in the pin
    (`CategoryTheory.Limits.IsLimit` and `CategoryTheory.Limits.WeightedCone.IsLimit`), the two
    corpus witnesses typed `IsLimit` both `open CategoryTheory CategoryTheory.Limits`, and the bare
    name was refused as ambiguous. Over-approximate on purpose: opens accumulate for the rest of
    the file and `section`/`end` scoping is ignored, so an extra open can only ADD candidates,
    which the caller refuses as ambiguous. That is the fail-closed direction."""
    m = _OPEN.match(line)
    if not m:
        return opened
    for tok in m.group(1).split():
        if tok in ("scoped",):
            continue
        if tok in ("in", "hiding", "renaming") or tok.startswith("("):
            break
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", tok):
            opened.append(tok)
    return opened

def scan_declarations():
    """name -> LIST of (repo-relative path, kind, type head). A list, not a single entry, so a
    name declared in two places can be reported AMBIGUOUS instead of resolved by walk order.

    ⚠ Block comments are skipped. Without that, a Mathlib docstring line reading e.g.
    "… def the thing …" registers a declaration named `the`, and this pollutes the index with
    `the`, `a`, `of`, `this`, `that`, `it`, `and`, `we`. That is a fail-WRONG route, not a
    fail-open one, so the unresolved-witness guard structurally cannot see it."""
    index = {}
    for dp, _, files in os.walk(os.path.join(REPO_ROOT, "ZeroParadox")):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, REPO_ROOT).replace(os.sep, "/")
            owner = None                      # the class/structure whose body we are inside
            depth = 0                         # block-comment nesting
            ns = []                           # enclosing namespace stack
            opened = []                       # namespaces `open`ed so far in this file
            try:
                with open(full, encoding="utf-8") as f:
                    for line in f:
                        opens, closes = len(_COMMENT_OPEN.findall(line)), len(_COMMENT_CLOSE.findall(line))
                        was_in = depth > 0
                        depth = max(0, depth + opens - closes)
                        if was_in or opens:
                            continue          # any line inside or opening a block comment
                        _ns_track(line, ns)
                        _open_track(line, opened)
                        FILE_OPENS[rel] = list(opened)
                        m = _DECL.match(line)
                        if m:
                            fq = ".".join(ns + [m.group(2)])
                            index.setdefault(fq, []).append(
                                (rel, m.group(1), type_head(line[m.end():]), fq))
                            b = _BLOCK_OPEN.match(line)
                            owner = b.group(1) if (b and line.rstrip().endswith("where")) else None
                            continue
                        if owner:
                            if line.strip() and not line[:1].isspace():
                                owner = None          # dedent ends the body
                            else:
                                fm = _FIELD.match(line)
                                if fm:
                                    ffq = ".".join(ns + [fm.group(1)])
                                    index.setdefault(ffq, []).append(
                                        (rel, f"class field of {owner}",
                                         type_head(line[fm.end() - 1:]), ffq))
            except Exception:
                pass
    return index

FILE_OPENS = {}         # repo-relative path -> namespaces that file `open`s
INDEX = scan_declarations()
UNRESOLVED = []
_WITNESSES = set()      # names cited AS A WITNESS: a dictionary row, or a claim-bearing cell

# Kinds that are ordinary proved results; anything else is called out on the page.
_PROVED = {"theorem", "lemma"}

_MATHLIB = os.path.join(REPO_ROOT, ".lake", "packages", "mathlib", "Mathlib")
_EXT_CACHE = None

# --- Names GENERATED by a translation attribute (`@[to_dual]`) ---
# A declaration Mathlib generates from another has no source line of its own: measured 2026-11-30,
# `CategoryTheory.Limits.IsInitial` is produced by `@[to_dual]` on `abbrev IsTerminal`
# (`Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean`), so a scanner reading declaration lines
# never sees it and the build refused. The fix is to DERIVE the generated name the way Mathlib does
# (`Mathlib/Tactic/Translate/Core.lean`, `targetName`; `GuessName.lean`, `guessName`) and index it
# beside its generator, never to hand-copy a cache entry.
# ⚠ The dictionaries are READ from the pinned Mathlib source, not copied here, so a bump cannot
# leave a stale table behind. A dictionary that fails to parse REFUSES (SystemExit) rather than
# generating nothing, and a guessed name equal to its source is dropped, as Lean itself rejects it.
# ⚠ A generated name can only ADD index entries. If it collides with a real declaration the name
# becomes a multi-hit and `_entry` refuses it, which is the fail-closed direction. `to_additive`
# uses the same machinery but is NOT wired in: no witness here needs it, and a name it would
# generate stays unresolved, so the build refuses on it rather than guessing.
_TRANSLATE_ATTRS = {"to_dual": os.path.join(_MATHLIB, "Tactic", "Translate", "ToDual.lean")}
_GUESS = {}             # attribute name -> (nameDict, abbreviationDict), parsed lazily
GENERATED = []          # (attribute, source fq, generated fq), reported at build time

def _strip_lean_comments(text):
    """Remove `--` line comments and nested `/- -/` block comments (docstrings included)."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
            continue
        out.append(text[i]); i += 1
    return "".join(out)

def _guess_data(attr):
    """Parse `nameDict` and `abbreviationDict` out of the attribute's own Mathlib source."""
    if attr in _GUESS:
        return _GUESS[attr]
    path = _TRANSLATE_ATTRS[attr]
    try:
        with open(path, encoding="utf-8") as f:
            src = _strip_lean_comments(f.read())
    except OSError as exc:
        raise SystemExit(f"{attr}: cannot read its name dictionaries at {path}: {exc} - REFUSING")
    nd = re.search(r"def nameDict\b.*?\.ofList \[(.*?)\n\]", src, re.S)
    ad = re.search(r"def abbreviationDict\b.*?\.ofList \[(.*?)\n\]", src, re.S)
    name_dict = {k: re.findall(r'"([^"]*)"', v)
                 for k, v in re.findall(r'\(\s*"([^"]*)"\s*,\s*\[([^\]]*)\]\s*\)', nd.group(1))} if nd else {}
    abbr_dict = dict(re.findall(r'\(\s*"([^"]*)"\s*,\s*"([^"]*)"\s*\)', ad.group(1))) if ad else {}
    if not name_dict or not abbr_dict:
        raise SystemExit(f"{attr}: name dictionaries did not parse from {path} - REFUSING")
    _GUESS[attr] = (name_dict, abbr_dict)
    return _GUESS[attr]

# Lean's `Char.isUpper` / `Char.toLower` are ASCII-only; Python's are Unicode, so do not use them.
def _up(c):
    return "A" <= c <= "Z"
def _lower_ascii(s):
    return "".join(chr(ord(c) + 32) if _up(c) else c for c in s)
def _decap_seq(s):
    i = 0
    while i < len(s) and _up(s[i]):
        i += 1
    return _lower_ascii(s[:i]) + s[i:]
def _decap_like(r, s):
    # `String.Pos.Raw.get` past the end returns `default : Char`, which is 'A', so "" counts as upper.
    return s if (not r or _up(r[0])) else _decap_seq(s)

_END_CAPITAL = {"LE": [""], "LT": [""], "GE": [""], "GT": [""], "WF": [""], "Coe": ["TC", "T", "HTCT"]}

def _split_case(s):
    """Port of `GuessName.String.splitCase` (pinned Mathlib)."""
    r, i0 = [], 0
    while True:
        i1 = i0 + 1
        if i1 >= len(s):
            r.append(s)
            return r
        if s[i0] == "_" or s[i1] == "_":
            r.append(s[:i1]); s, i0 = s[i1:], 0
            continue
        if _up(s[i1]):
            ext = next((x for x in _END_CAPITAL.get(s[:i1], []) if s[i1:].startswith(x)), None)
            if ext is not None:
                r.append(s[:i1] + ext); s, i0 = s[i1 + len(ext):], 0
                continue
            if not _up(s[i0]):
                r.append(s[:i1]); s, i0 = s[i1:], 0
                continue
        i0 = i1

def _guess_name(attr, s):
    """Port of `GuessName.guessName`: split, translate word by word, then fix abbreviations."""
    name_dict, abbr = _guess_data(attr)

    def apply_dict(parts):
        out = []
        for x in parts:
            y = name_dict.get(_lower_ascii(x))
            if y is None:
                out.append(x)
            else:
                out.extend(([_decap_like(x, y[0])] + y[1:]) if y else [])
        return out

    def fix(l, acc):
        if not l and not acc:
            return ""
        if not l:
            return acc[0] + fix(acc[1:], [])
        pre, rest = l[0], l[1:]
        s2 = acc + [pre]
        t = "".join(s2)
        if pre == "_" and (not t or _up(t[0])):
            return s2[0] + fix(s2[1:] + rest, [])
        post = abbr.get(_decap_seq(t))
        if post is not None:
            return _decap_like(t, post) + fix(rest, [])
        return fix(rest, s2)

    return "'".join(fix(apply_dict(_split_case(tok)), []) for tok in s.split("'"))

def _attr_end(text):
    """Index of the `]` closing the `@[` that `text` opens with, or -1 if not closed in `text`.
    Skips nested `/- -/` comments (an attribute may carry the dual's docstring) and strings."""
    i, depth, cdepth = text.index("@[") + 2, 1, 0
    while i < len(text):
        if text.startswith("/-", i):
            cdepth += 1; i += 2; continue
        if cdepth:
            if text.startswith("-/", i):
                cdepth -= 1; i += 2
            else:
                i += 1
            continue
        c = text[i]
        if c == '"':
            j = i + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1; continue
        if c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1

def _translation_specs(attr_text):
    """From one `@[...]` block, every translation attribute as (attr, mode, explicit target).
    mode is None (generate), or 'self' / 'existing' / 'none' (Mathlib's keywords)."""
    body = _strip_lean_comments(attr_text.strip()[2:-1])
    body = re.sub(r'"(?:\\.|[^"\\])*"', "", body)          # strings
    while True:                                            # parenthesised options, innermost first
        nb = re.sub(r"\([^()]*\)", " ", body)
        if nb == body:
            break
        body = nb
    specs = []
    for item in body.split(","):
        toks = item.split()
        if not toks:
            continue
        name = toks[0].rstrip("?")
        if name not in _TRANSLATE_ATTRS:
            continue
        rest = [t for t in toks[1:] if t != "?"]
        mode = rest.pop(0) if rest and rest[0] in ("self", "existing", "none") else None
        target = rest[0] if rest and re.fullmatch(_LEAN_ID, rest[0]) else None
        specs.append((name, mode, target))
    return specs

def _translated_target(attr, src_fq, mode, target, translations):
    """Port of `Translate.targetName` for the GENERATE case; None when nothing is generated."""
    if mode in ("self", "none"):
        return None
    parts = src_fq.split(".")
    pre, last = parts[:-1], parts[-1]
    # `Name.mapPrefix`: the LONGEST prefix with a known translation is replaced.
    tns = pre
    for k in range(len(pre), 0, -1):
        hit = translations.get((attr, ".".join(pre[:k])))
        if hit:
            tns = hit.split(".") + pre[k:]
            break
    if target is None:
        tgt = ".".join(tns + [_guess_name(attr, last)])
    elif target.startswith("_root_."):
        tgt = target[len("_root_."):]
    else:
        keep = len(tns) - (len(target.split(".")) - 1)
        tgt = ".".join(tns[:max(keep, 0)] + [target])
    return None if tgt == src_fq else tgt

def _scan_external(name):
    """Resolve a witness declared OUTSIDE ZeroParadox (i.e. in the pinned Mathlib).

    Needed because the kind claim must hold for EVERY cited witness. Without this an external
    name resolved to nothing and fell through to the strongest mark - a gate that fails OPEN,
    which is worse than no gate. Scanned lazily and cached: only names the local index missed."""
    # ⚠ Match the FULL name as written, never the tail after the last dot. Matching the tail
    # resolved `IsInitial.op` off `MulOpposite.op` in `Algebra/Opposites.lean` — 39 declarations
    # in the pin share the base name `op`, so the correct answer arrived by filesystem walk order
    # rather than by derivation, and `Nonsense.op` resolved to `def`. Requiring the full name
    # fails CLOSED on anything declared inside a `namespace` block instead of guessing.
    global _EXT_CACHE
    if _EXT_CACHE is None:                 # built once, lazily, on the first external lookup
        _EXT_CACHE = {}
        rx = re.compile(
            r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+|scoped\s+|local\s+)*"
            r"(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(" + _LEAN_ID + ")", re.M)
        tagged = []                        # (attr, mode, target, source entry) for translation attrs
        for dp, _, files in os.walk(_MATHLIB):
            for fn in files:
                if not fn.endswith(".lean"):
                    continue
                try:
                    depth = 0; ns = []
                    attr_buf = None        # an `@[...]` block still open across lines
                    pending = []           # closed attribute blocks awaiting their declaration
                    with open(os.path.join(dp, fn), encoding="utf-8") as f:
                        for line in f:
                            # An attribute block is read BEFORE comment tracking: it may carry the
                            # generated declaration's docstring (`@[to_dual /-- … -/]`) over several
                            # lines, and the comment skip below would otherwise discard it.
                            if attr_buf is not None:
                                attr_buf += line
                                end = _attr_end(attr_buf)
                                if end < 0:
                                    continue
                                pending.append(attr_buf[:end + 1])
                                line, attr_buf = attr_buf[end + 1:], None
                                if not line.strip():
                                    continue
                            while depth == 0 and line.lstrip().startswith("@["):
                                end = _attr_end(line)
                                if end < 0:
                                    attr_buf = line
                                    break
                                pending.append(line[:end + 1])
                                line = line[end + 1:]
                            if attr_buf is not None or not line.strip():
                                continue
                            opens = len(_COMMENT_OPEN.findall(line))
                            closes = len(_COMMENT_CLOSE.findall(line))
                            was_in = depth > 0
                            depth = max(0, depth + opens - closes)
                            if was_in or opens:
                                continue
                            _ns_track(line, ns)
                            m = rx.match(line)
                            if m:
                                efq = ".".join(ns + [m.group(2)])
                                entry = ("Mathlib", m.group(1), type_head(line[m.end():]), efq)
                                _EXT_CACHE.setdefault(efq, []).append(entry)
                                for blk in pending:
                                    for attr, mode, target in _translation_specs(blk):
                                        tagged.append((attr, mode, target, entry))
                            pending = []   # attributes bind to the NEXT command only
                except Exception:
                    pass
        _add_generated(tagged)
    return _EXT_CACHE.get(name)

def _add_generated(tagged):
    """Index every declaration a translation attribute generates, keyed by its derived name.

    Shorter source names first, so a namespace (`IsTerminal`) is translated before the names
    declared inside it (`IsTerminal.ofUnique` -> `IsInitial.ofUnique`), as `Name.mapPrefix` needs."""
    translations = {}
    for attr, mode, target, (_, _, _, src) in tagged:
        if mode == "self":
            translations[(attr, src)] = src
    for attr, mode, target, entry in sorted(tagged, key=lambda t: t[3][3].count(".")):
        _, kind, thead, src = entry
        if mode == "existing":
            if target:
                tgt = _translated_target(attr, src, None, target, translations)
                if tgt:
                    translations[(attr, src)] = tgt
                    translations[(attr, tgt)] = src
            continue
        if kind in ("structure", "class", "inductive"):
            continue                       # `to_dual` does not translate these
        tgt = _translated_target(attr, src, mode, target, translations)
        if not tgt:
            continue
        translations[(attr, src)] = tgt
        translations[(attr, tgt)] = src
        # The generated type's head is the translated head; only whether it is `Prop` is ever read.
        ghead = thead if thead in (None, "Prop") else ".".join(
            _guess_name(attr, p) for p in thead.split("."))
        _EXT_CACHE.setdefault(tgt, []).append(("Mathlib", kind, ghead, tgt))
        GENERATED.append((attr, src, tgt))

AMBIGUOUS = []

def _entry(name):
    """The unique declaration for `name`, or None when there is not exactly one.

    ⚠ FAIL CLOSED ON A MULTI-HIT. The witness-name half of this resolver was hardened after
    `IsInitial.op` matched `MulOpposite.op`, whose own comment records that the right answer had
    arrived "by filesystem walk order rather than by derivation" - and the same reasoning was not
    carried here. Measured: `IsInitial` has TWO declaration sites in the pin and the second
    (`SetTheory/Cardinal/Aleph.lean`) is `Prop`-valued, so a different walk order would have
    rendered a `≝` cell as `✓` with a provably false sentence beside it; and `IsZero` already
    resolved to a Lie-theory `def` rather than the category-theory `structure … : Prop`, harmless
    only because the witness citing it short-circuits first. **A wrong resolution is worse than no
    resolution**: unresolved refuses to write, wrong ships a confident false sentence."""
    hits = INDEX.get(name) or _scan_external(name)
    if not hits:
        # Cited names are written short (`fC_zero_isInitial`, `Limits.IsInitial`) while the index
        # is keyed fully-qualified. Accept a SUFFIX match only when exactly one declaration in
        # either tree ends that way; two candidates means the short name does not identify a
        # declaration, and guessing is what produced the `IsZero` mis-resolution.
        suf = "." + name
        # ⚠ BOTH trees, always. Consulting Mathlib only when the corpus had no candidate let a
        # single local hit win over any number of external ones, which is a guess, not a match.
        _scan_external(name)
        cands = [(k, v) for k, v in INDEX.items() if k == name or k.endswith(suf)]
        cands += [(k, v) for k, v in (_EXT_CACHE or {}).items()
                  if (k == name or k.endswith(suf)) and k not in INDEX]
        flat = [(k, e) for k, vs in cands for e in vs]
        if not flat:
            return None
        if len({k for k, _ in flat}) > 1:
            AMBIGUOUS.append((name, sorted({k for k, _ in flat})[:4]))
            return None
        hits = [e for _, e in flat]
    if len(hits) > 1:
        AMBIGUOUS.append((name, [h[0] for h in hits]))
        return None
    return hits[0]

UNRESOLVED_HEADS = []
HEAD_BY_SUFFIX = []
HEAD_BY_OPEN = []

def _resolve_head(thead, ctx=None, rel=None):
    """Resolve a TYPE HEAD, allowing a leading namespace to be stripped.

    ⚠ This is NOT the bare tail-match forbidden for witness names. There, `IsInitial.op` matching
    any declaration called `op` is wrong - 39 in the pin share that base. Here the dotted form is
    a namespace-qualified USE of a type (`Limits.IsInitial`) whose declaration site writes the
    short name, so stripping leading components is the correct lookup. Suffix resolutions are
    reported at build time so the weaker step is never silent."""
    # Resolve IN CONTEXT first: a type head is written relative to the enclosing namespace, so
    # `IsTerminal` inside `CategoryTheory.Limits` means `CategoryTheory.Limits.IsTerminal`, not the
    # unrelated `…Diagram.IsTerminal`. Without this the bare name is genuinely ambiguous and the
    # build correctly refuses - which is right, and unhelpful. This is what Lean itself does.
    if ctx:
        ns = ctx.split(".")[:-1]
        for i in range(len(ns), -1, -1):
            hits = INDEX.get(".".join(ns[:i] + [thead])) or (_EXT_CACHE or {}).get(".".join(ns[:i] + [thead]))
            if hits and len(hits) == 1:
                return hits[0]
    n_amb = len(AMBIGUOUS)
    e = _entry(thead)
    if e:
        return e
    # Then through the declaring file's `open`s, as Lean does. Accepted only when exactly one
    # opened namespace supplies the name and it has exactly one declaration site; otherwise this
    # falls through and the name stays refused.
    if rel and FILE_OPENS.get(rel):
        _scan_external(thead)
        found = {}
        for o in FILE_OPENS[rel]:
            q = o + "." + thead
            hits = INDEX.get(q) or (_EXT_CACHE or {}).get(q)
            if hits:
                found[q] = hits
        if len(found) == 1:
            q, hits = next(iter(found.items()))
            if len(hits) == 1:
                del AMBIGUOUS[n_amb:]          # resolved: the bare-name refusal no longer applies
                HEAD_BY_OPEN.append((thead, q))
                return hits[0]
    parts = thead.split(".")
    for i in range(1, len(parts)):
        e = _entry(".".join(parts[i:]))
        # The stripped name must still be the declaration the USE named: `Limits.IsInitial` may
        # resolve to `CategoryTheory.Limits.IsInitial`, never to `Ordinal.IsInitial`. Measured
        # 2026-11-30: the pinned Mathlib generates `CategoryTheory.Limits.IsInitial` with
        # `@[to_dual]` from `IsTerminal`, so it has no source line this scanner can read, and the
        # bare strip resolved to the set-theory `Ordinal.IsInitial : Prop`, which would have
        # marked the data-carrying `fC_zero_isInitial` as a proof. Refuse instead.
        if e and len(e) > 3 and not (e[3] == thead or e[3].endswith("." + thead)):
            continue
        if e:
            HEAD_BY_SUFFIX.append((thead, ".".join(parts[i:])))
            return e
    return None

def witness_kind(name):
    e = _entry(name)
    return e[1] if e else None

def is_proof(name):
    """Did the KERNEL CHECK A PROOF OF A PROPOSITION for this witness?

    This is the semantic question the glyph is about, and the declaration keyword is only a proxy
    for it, so the type is measured rather than inferred:
      * `theorem`/`lemma` — always a proof; Lean enforces it.
      * `def`/`abbrev`/`instance` — a proof **iff its type is Prop-valued**. `hasZeroObject_op` is
        an `instance` of `class HasZeroObject : Prop`, so it IS a proof (verified: a `theorem`
        form of it elaborates). `fC_zero_isInitial` is a `def` of `IsInitial`, which unfolds to
        `IsColimit` — a structure whose first field is the mediating morphism `desc`, so it
        CARRIES the route and is data; Lean refuses `theorem` for it.
      * a class field — NOT a proof here whatever its type: the class ASSUMES it and each
        instance discharges it separately.
    Decided by one level of indirection: take the witness's type head, then ask whether THAT is
    itself declared `: Prop`."""
    e = _entry(name)
    if e is None:
        return False
    _, kind, thead = e[0], e[1], e[2]
    ctx = e[3] if len(e) > 3 else None
    if kind in _PROVED:
        return True
    if kind.startswith("class field") or kind in ("class", "structure"):
        return False
    if thead is None:
        return False
    # ⚠ INVERTED IN AN EARLIER ROUND. A witness whose own stated type IS `Prop` is a PREDICATE
    # DEFINITION (`def IsQuineAtom … : Prop := …`) - nothing was asserted, let alone proved. A
    # witness that ASSERTS something has type `P` where `P : Prop`, which is the indirection
    # below. Measured with this function: the old branch scored `IsQuineAtom`, `q2SelfMem`,
    # `selfMemDerived` and Mathlib's `Monotone` as assertions and would have given them the
    # strongest mark. Latent only because no live cell leads with a predicate definition.
    if thead == "Prop":
        return False
    t = _resolve_head(thead, ctx, e[0])
    if t is None:
        # Cannot determine what the type is, so cannot claim either mark. Recorded, and the build
        # refuses to write rather than defaulting - defaulting would silently mark an ASSERTED
        # result as constructed, which is the direction that misleads.
        UNRESOLVED_HEADS.append(thead)
        return False
    return t[2] == "Prop"

def link_witness(name):
    # ⚠ Through `_entry`, never `INDEX.get(name)`: the index is keyed FULLY QUALIFIED, so a bare
    # cited name misses it. `_entry` does the suffix resolution and the ambiguity check.
    e = _entry(name)
    if e and e[0].endswith(".lean"):
        return f"[`{name}`]({e[0]})"
    if e:
        return f"`{name}`"          # external (Mathlib): resolved for its KIND, but not linkable
    UNRESOLVED.append(name)
    return f"`{name}`"  # unresolved anywhere: shown, not linked, and recorded in UNRESOLVED

def witness_note(name):
    """Rendered kind marker, DERIVED from the source. Empty for a plain theorem/lemma.

    ⚠⚠ THE NOTE STATES ONLY THE DECLARATION KEYWORD. It must NOT infer the type's universe.
    The keyword is a PROXY: `def` and `instance` inhabit `Prop` as freely as `Type`, so
    "constructed data / Lean does not admit `theorem` for it" is FALSE of them in general.
    Measured 2026-08-13: `class HasZeroObject : Prop` (Mathlib `ZeroObjects.lean:174`), so
    `hasZeroObject_op` is an `instance` that IS a proof of a proposition - and Mathlib declares
    `theorem hasZeroObject_unop` eight lines below it.
    The same holds of a class field: `unique_fp` is `Prop`-valued and `q2_unique_fp`
    (`Computability/SelfApp.lean:143`) proves exactly it.
    **Never infer a semantic fact from a syntactic one.** Say what was read.
    The class-field note is the one interpretive line kept, because it holds structurally whatever
    the universe: a field is a precondition, and the kernel checks each instance supplies it."""
    k = witness_kind(name)
    if k is None:
        return " *(kind not derived - see the build warning)*"
    # Each branch states the DERIVED FACT first and any reading second, so the sentence is about
    # THIS witness and asserts no rule over the others. Six gate rounds put every prose-layer
    # bedrock finding in a universal; a per-cell sentence has no universal to be wrong about.
    if k in _PROVED or is_proof(name):
        return "" if k in _PROVED else f" *(an `{k}`, and its type is a proposition - so a proof)*"
    if k.startswith("class field"):
        return f" *({k} - assumed by the class, discharged by each instance)*"
    if k in ("class", "structure"):
        return f" *(a `{k}` - the requirements bundle itself)*"
    # ⚠ NEVER "not a proof", and no reading appended either. "it hands over the object itself" was
    # false of `IsLimit`, whose value is `{ lift, fac := _proof_3, uniq := _proof_4 }` - it carries
    # proofs alongside the map. State the derived fact and stop.
    return f" *(a `{k}`, and its type is not a proposition)*"

def annotate_witness(txt):
    """Append the derived kind to a cell whose text OPENS with its witness name.

    Scoped deliberately: a name appearing mid-sentence is a mention, and a `∅` cell's text is a
    reason rather than a witness. Only the leading token of a claim-bearing cell is a citation."""
    m = re.match(r"([A-Za-z][A-Za-z0-9_.']*)", txt or "")
    if not m:
        return txt
    name = m.group(1)
    if witness_kind(name) is None:      # not `name in INDEX` - external witnesses resolve too
        return txt
    _WITNESSES.add(name)
    note = witness_note(name)
    # Backtick a name the prose tokenizer will not reach (it forbids dots), so an external witness
    # renders in code font here exactly as `link_witness` renders one elsewhere.
    head = f"`{name}`" if ("." in name and not _entry(name)[0].endswith(".lean")) else name
    return txt[:m.start()] + head + note + txt[m.end():]

def render_witnesses(names):
    _WITNESSES.update(names)
    # A plain theorem/lemma renders bare; anything else is marked, and the mark is DERIVED.
    return ", ".join(link_witness(n) + witness_note(n) for n in names) if names else "*meta (no Lean witness)*"

# --- Reading key 1: slot codes ---
SLOT_GLOSS = {
    "CANT":  "**cannot-have** - what ⊥ provably is NOT (its exclusions)",
    "NARR":  "**narrow** - ⊥ is a single, unique point",
    "MEAS":  "**measure** - some quantity becomes infinite at ⊥, and in ℚ₂ exactly there",
    "INV":   "**inversion** - the map z↦1/z swaps ⊥ (which is 0) with infinity (the two poles of a Riemann sphere)",
    "CONC":  "**concurrency** - applying ⊥'s own operation returns ⊥ unchanged (a fixed point: operation and result coincide)",
    "SELF":  "**self-reference** - ⊥ is defined by referring to itself (a self-containing object, x = {x}; in computability, a code fixed by its own self-application up to evaluation)",
    "GEN":   "**generation** - ⊥ generates the structure built above it (for example, the ordinal ε₀ generated from 0)",
    "DYN":   "**dynamics** - how ⊥ is approached and departed, one directional axis with two sub-senses: **↓ inbound** (orbits converge *to* ⊥ - a sink) and **↑ outbound** (structure departs *from* ⊥ irreversibly - a source). ↕ = both, which happens only at a seam (μ=ν). Single-directional, set by whether ⊥ is a sink or a source",
}

# --- Reading key 2: constructions (map rows) ---
CONSTRUCTION_GLOSS = {
    "Lat ⊥ (ZPA/ZPE)": "the abstract order bottom: ⊥ as the least element of the framework's lattice",
    "p-adic (ℚ₂/ℤ₂)": "the number 0 in the 2-adic numbers (the floor of the 2-adic distance)",
    "Info (ZPC)": "the information-theoretic bottom, where surprisal / information grows without bound",
    "#4 Kleisli (Fin 0)": "the empty type, as the initial object of a probability (Kleisli) category",
    "#5 Hilbert (zero obj/seam)": "the zero vector space, as the zero object of a linear category (the 'seam')",
    "#3 TopCat ({0} limit)": "the one-point space {0}, obtained as a topological limit of shrinking balls",
    "#2 Markov (attractor)": "the stationary distribution a random walk settles into",
    "Kleene (quine, ZPK)": "a program equal to its own transform up to evaluation (Kleene fixed point) of computability",
    "ε₀ (ordinal, ZPL/M)": "the ordinal ε₀, generated from 0 by iterating omega-to-the-power",
    "selfApp (abstract ⊥)": "the abstract self-application ⊥: the unique fixed point of a self-map",
}

# --- Reading key 3: recurring terms ---
TERMS = [
    ("apophatic", "characterizing something by what it is NOT (definition by exclusion)"),
    ("μ / ν", "least fixed point (μ, built up from the floor) vs greatest fixed point (ν, closed down)"),
    ("Quine atom / Kleene quine", "a self-containing set (x = {x}) / a code whose behaviour equals its own self-application up to evaluation (IsComputationalQuine, a Kleene fixed point); a code that outputs its own Gödel number is a further fixed point, of another transformation (SelfPrints, selfref_universal_exists)"),
    ("the snap", "the framework's discrete jump off ⊥ into the first structured state"),
    ("ε₀", "the fixed point of omega-to-the-power reached from 0 - both min and max at once (`Statement:` COINCIDENCE, epsilon0_min_eq_max): the least such fixed point (the minimum closure, a floor in the fixed-point order) and the supremum of the ascending tower (a ceiling) - never only a ceiling"),
    ("v₂ → ∞", "the 2-adic valuation going to infinity at 0 (0 is infinitely divisible by 2)"),
]

# --- Dictionary: negative entries.  (id, description, [witness theorem names]) ---
APOPHATIC = [
    ("A1", "a Lean term or otherwise finitely written down - this is the *apophatic* ⊥, the descriptionless limit-notion, distinct from the algebraic bottom element the Lean manipulates as a finite, decidable term. The two share the symbol ⊥, not an identity: any written form is a description, so it captures an interpretation of ⊥, never the descriptionless limit itself", []),
    ("A2", "anything that keeps time, space, description, measure or structure (that would be an *interpretation* of ⊥, not ⊥)", []),
    ("A3", "finite: ⊥ is by definition the point where every finite measure diverges to infinity", []),
    ("B1", "the same object as both the proof-theory floor and the attractor floor (the ordinals are well-founded and ℝ is not; taking ℝ as the attractor's carrier is a modelling choice, since under the coordinate order the simplex itself is an antichain, so well-founded - the `example` after `faithful_iff_descending` in `ZeroParadox/Multihomed/WallSpanRobust.lean`)",
     ["no_strictMono_real_to_ordinal", "simplex_antichain"]),
    ("B2", "the same object as a categorical initial bottom, if it is a topological limit bottom (their universal properties point opposite ways)",
     ["padic_bottom_not_initial", "split_kleisli_vs_hilbert"]),
    ("B4", "reached by a strictly order-preserving map into the ordinals from a carrier whose order is not well-founded, such as ℝ under `<` - such a map exists exactly when the carrier's order is well-founded, the ordinals taken in the carrier's universe",
     ["apex_wf_of_strictMono_to_ordinal", "faithful_iff_descending"]),
    ("B5", "unified with its self-referential face in a structure-preserving way - the two coincide only as a bare point",
     ["faces_iso_unique"]),
    ("C1", "forced to a single point as a Markov bottom (#2): a reducible chain settles into a whole family of distributions, not one",
     ["markov_node_no_universal_property"]),
    ("C3", "an *initial* object of the category of spaces (the p-adic floor behaves like a limit / terminal object, the opposite)",
     ["padic_bottom_not_initial"]),
    ("D1", "a *zero object* (both initial and terminal) of the Kleisli or p-adic categories",
     ["kleisli_bottom_not_zero", "padic_bottom_not_zero"]),
    ("D2", "a *greatest* element (it is the floor, not the top)", ["zpa_bot_not_greatest"]),
    ("D4", "an inhabited least-fixed-point for the identity functor: that least fixed point is provably empty",
     ["strict_fix_isEmpty", "fix_isEmpty_constructive"]),
    ("D5", "recovered by mapping the least fixed point onto the greatest: the comparison map is not onto",
     ["fixToCofix_not_surjective"]),
    ("D6", "reached by a non-contracting orbit: see ZeroParadox/BottomCannotBe.lean § orbits (unit_orbit_not_tendsto_zero, swap_orbit_not_convergent)",
     ["unit_orbit_not_tendsto_zero", "swap_orbit_not_convergent"]),
]

# --- Dictionary: positive handles.  (slot, aspect, characterization, [witness names]) ---
POSITIVE = [
    ("narrow", "noun", "the single, unique pinned point", ["q2_unique_fp", "fB_bottom_is_limit"]),
    ("measure", "noun", "a quantity that becomes infinite at ⊥ - in ℚ₂ exactly there and nowhere else", ["t2_diverges", "padic_addVal_eq_top_iff"]),
    # ⚠ `inversion_reverses_filtration` was cited here beside the pole naming until 2026-08-29. It is
    # ℤ-valued and EXCLUDES zero from both sides, and `BottomCannotBe.lean` says so in terms: it
    # "carries NO literal 0=∞ content". The authoritative index was right and this derivative was
    # stale, which is the half-fix class running in its nastiest direction. `rInv_swaps` stays,
    # cited for the EXCHANGE, which is exactly what it proves; the disequality is in
    # `point_and_field_at_the_poles`, per that same index.
    ("inversion", "verb", "`Statement:` INVERSION - the two poles, named the 0 = ∞ pole: the map "
     "z↦1/z EXCHANGES 0 and infinity, which leaves them distinct",
     ["rInv_swaps", "point_and_field_at_the_poles"]),
    # `Statement:` COINCIDENCE - `selfApp_bot_is_both_extremal` proves ⊥ is simultaneously the
    # LEAST and the GREATEST fixed point of `selfApp`, i.e. both readings of one object at once
    # (the μ=ν seam). Tag emitted from here because the page is generated: hand-patching the
    # rendered line would be overwritten on the next build.
    ("concurrency", "hinge",
     "the fixed point where least and greatest coincide (operation = result) - `Statement:` COINCIDENCE",
     ["unique_fp", "selfApp_bot_is_both_extremal"]),
    ("self-reference", "hinge", "the self-containing fixed point: the Quine atom (x = {x}), and in computability a code fixed by self-application up to evaluation",
     ["kleene_quine_is_bot", "quine_period_is_goedel"]),
    ("generation", "verb", "the floor generates the tower above it (ε₀ is the least fixed point of α ↦ ω^α seeded at the base, and equally that tower's supremum)",
     ["epsilon0_min_eq_max", "epsilonZero_eq_nfp"]),
    ("dynamics", "verb", "⊥'s one-way approach and departure - two sub-senses: **inbound** (↓, orbits converge *to* ⊥ - a sink) and **outbound** (↑, structure departs *from* ⊥ irreversibly - a source); ↕ = both, only at a seam (μ=ν)",
     ["contraction_orbit_tendsto_zero", "t_snap_derived", "t_snap_irreversible", "fC_no_return"]),
]

def leading_witness(txt):
    """The name a cell OPENS with, if its kind resolves - the cell's actual citation.

    ⚠ Gate on `witness_kind`, NOT on `name in INDEX`. Gating on the local index made every
    EXTERNAL (Mathlib) witness invisible here, so it fell through to the strongest mark: two live
    cells rendered `✓` while citing a Mathlib `def` and `instance`. Fail-open, found by the gates."""
    m = re.match(r"([A-Za-z][A-Za-z0-9_.']*)", txt or "")
    if not m:
        return None
    name = m.group(1)
    if witness_kind(name) is not None:
        return name
    # FAIL CLOSED on the MAP path. A claim-bearing cell's leading token IS its witness whatever
    # it looks like, so register it unconditionally - do NOT gate on name shape, which leaves the
    # hole open for lowercase names. (`∅` cells never reach here: they carry a reason.)
    UNRESOLVED.append(name)
    return None

def cell_mark(w, key=None):
    # DYN is the directional dynamics column: ↓ inbound · ↑ outbound · ↕ seam (both); trailing * = conditional/inherited.
    # Every other column: ✓ proved · ≝ definitional · ✗ refuted · ∅ n/a-structural · ? open; trailing * = conditional.
    #
    # ⭐ ✓ vs ≝ is DERIVED, never hand-set, and it is a distinction of ENCODING - NOT of status.
    # ⚠⚠ BOTH MARKS ARE ESTABLISHED RESULTS. `≝` must never be read, or worded, as "unproved" or
    # "not a proof". `IsInitial X` lives in `Type` because an initiality witness must physically
    # CARRY the mediating morphism, so `def` is FORCED BY THE SIGNATURE - it is not a gap. Restate
    # the same content so the type lands in `Prop` and `theorem` returns immediately; measured, it
    # elaborates: `theorem _ [HasInitial C] : Nonempty (IsInitial (⊥_ C)) := ⟨theInitial⟩`.
    # The honest distinction is Tim's: does the witness HAND YOU THE CONSTRUCTION, or ASSERT a
    # proposition? A `def` producing an `IsInitial` gives you the route itself; an `instance` of
    # `class HasZeroObject : Prop` asserts one exists.
    # ⚠ build_bottom_matrix.cell() does NOT make this split - it cannot, it never scans the Lean
    # source. Its printer is dev-side only; BOTTOMELEMENT.md is the rendered artifact.
    if key == "DYN":
        return dyn_glyph(w)
    st = classify(w)[0]
    if st in ("go", "cond"):
        txt = classify(w)[1]
        name = leading_witness(txt)
        # only when there is genuinely NO identifier to read - `leading_witness` has already
        # recorded the case where one was read and did not resolve, and reporting both makes the
        # failure list name the same cell twice under two different causes.
        if name is None and txt.strip() and not re.match(r"[A-Za-z][A-Za-z0-9_.']*", txt):
            # ⚠ THE PROPERTY, not one route to it. `leading_witness` registers an unresolved NAME,
            # but a claim-bearing cell whose text does not begin with an identifier at all yielded
            # no name, so nothing was registered and `✓` — the strongest mark — was emitted with
            # nothing read.
            UNRESOLVED.append(f"<no leading identifier: {txt[:40]!r}>")
        if name and not is_proof(name):
            return "≝" + ("*" if st == "cond" else "")
    return GLYPH[st]

def render_table(rows, headers):
    out = ["| " + " | ".join(headers) + " |", "|" + "---|" * len(headers)]
    for r in rows:
        out.append("| " + " | ".join(r) + " |")
    return "\n".join(out)

def render_slot_gloss():
    return render_table([[k, SLOT_GLOSS[k]] for k, _ in SLOTS], ["code", "what it means"])

def render_construction_gloss():
    return render_table([[c, g] for c, g in CONSTRUCTION_GLOSS.items()], ["construction (map row)", "what it means"])

def render_terms():
    return link_in_text(render_table([[t, g] for t, g in TERMS], ["term", "plain meaning"]))

def render_map():
    keys = [k for k, _ in SLOTS]
    rows = ["| construction | " + " | ".join(keys) + " |", "|---|" + ":--:|" * len(keys)]
    for c, d in CELLS.items():
        rows.append("| " + c + " | " + " | ".join(cell_mark(d.get(k), k) for k in keys) + " |")
    return "\n".join(rows)

_TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
def _decl_shaped(name):
    # only auto-link tokens that LOOK like ZP witness names - snake_case or camelCase - so common
    # English words that happen to collide with a short decl (e.g. `is`) are never linked.
    return "_" in name or re.search(r"[A-Z]", name[1:]) is not None
def link_in_text(text):
    """Auto-link any decl-shaped token that resolves against the Lean source; leave prose untouched."""
    def repl(m):
        name = m.group(0)
        # A claim code (`CC-2`, `DA-1`, `AX-1`) is a label, never a declaration: its letter prefix
        # resolved externally and rendered as "`CC`-2".
        if re.match(r"-\d", m.string[m.end():m.end() + 2]):
            return name
        # A token right after `.` is either the last part of a QUALIFIED name (`Motion.SelfOnlyAt`)
        # or a FIELD of the term before it (`hilbert_bottom_isZero.isInitial` is `IsZero.isInitial`
        # by dot notation). Looked up alone, the field suffix-matched `IsInitialAlgebra.isInitial`
        # in `Settheory/ForkSchema.lean`, an unrelated declaration, and linked there (measured
        # 2026-11-30). So look up the WHOLE dotted chain: it links only if the chain itself names
        # a declaration, and a field access, which names none, stays unlinked.
        if m.start() > 0 and m.string[m.start() - 1] == "." and _decl_shaped(name):
            q = re.search(r"[A-Za-z_][A-Za-z0-9_'.]*$", m.string[:m.start()])
            chain = (q.group(0) if q else "") + name
            e = _entry(chain)
            if e is None:
                return name
            return f"[`{name}`]({e[0]})" if e[0].endswith(".lean") else f"`{name}`"
        if _decl_shaped(name) and _entry(name) is not None:
            return link_witness(name)      # a MENTION in prose - no kind note; see annotate_witness
        return name
    return _TOKEN.sub(repl, text or "")

def render_state_legend():
    """The cell-state vocabulary, COMPUTED from the live marks.

    ⚠ THIS IS GENERATED BECAUSE THE HAND-WRITTEN VERSION WENT WRONG AND STAYED WRONG. The retired
    companion page listed `? open probe` among the states and concluded that the matrix's value lay
    in "the questions and the news" -- while the live data holds ZERO `?` cells, and omitted `≝`,
    which four cells use. A legend that enumerates by hand is a count in prose, which R-ADJACENT
    already bans; computing it means a state with no cells cannot be advertised and a state in use
    cannot be dropped."""
    # ⚠ `classify` returns a TUPLE `(status, text)`, not a status string. Keying on the tuple made
    # every lookup miss and rendered the legend EMPTY on the first attempt, which is the failure a
    # computed legend is supposed to make impossible -- so it is worth the comment.
    # ⚠ DYN IS EXCLUDED. Its column uses DIRECTION glyphs (↓ ↑ ↕), a different vocabulary from the
    # five states, and counting it here would report a direction as though it were a status.
    # ⚠⚠ COUNT WHAT THE TABLE RENDERS, NOT WHAT THE DATA SAYS. The first version counted
    # `classify()`, the DATA vocabulary, while the map renders `cell_mark()`, the GLYPH vocabulary --
    # and `cell_mark` splits `go` into `✓` (a proved theorem) and `≝` (a definitional witness, which
    # is an established result and NOT a weaker one). So the legend printed "✓ established (34)"
    # directly above a table showing 30, and dropped `≝` entirely -- the exact omission this
    # function's docstring cites as its reason for existing. Both round-3 gates caught it
    # independently. Counting the rendered mark is the only unit that cannot drift from the table.
    live = {}
    for d in CELLS.values():
        for k, _ in SLOTS:
            if k == "DYN":
                continue
            v = d.get(k)
            if v is None:
                continue
            mark = cell_mark(v, k).strip()
            live[mark] = live.get(mark, 0) + 1
    # Keyed by the RENDERED glyph, so a mark the table can draw always has a row here.
    meaning = {
        "✓":  ("established", "a sorry-free Lean witness"),
        "≝":  ("definitional", "the witness is a `def` whose type is not a proposition, because an "
               "initiality witness must CARRY the mediating morphism. ⚠ An established result, never "
               "a weaker one"),
        "✓*": ("conditional", "holds under a modelling commitment or bridge, or is cited from a library"),
        "✗":  ("refuted", "a *proved obstruction* - the aspect provably fails here"),
        "∅":  ("n/a, structural", "not a gap: either a category error (a ν-object asked for a "
               "μ-property; a bare order asked for a metric), or the property holds only "
               "DEGENERATELY and carries no content about this bottom"),
        "?":  ("open probe", "genuinely unknown, worth pursuing"),
    }
    rows, unknown = [], []
    for key, n in sorted(live.items(), key=lambda kv: -kv[1]):
        if key not in meaning:
            unknown.append(key)
            continue
        label, gloss = meaning[key]
        rows.append("- **%s %s** (%d) - %s." % (key, label, n, gloss))
    if unknown:
        # Fail LOUD rather than silently dropping a state, which is the defect this replaces.
        raise SystemExit("render_state_legend: table renders mark(s) with no legend row: %r" % unknown)
    return "\n".join(rows)


def render_cell_details():
    """Collapsible per-cell reasoning: glyph + the reason/witness behind every mark (witnesses auto-linked)."""
    out = ["<details>",
           "<summary><b>Why each cell</b> - the reason or witness behind every mark (click to expand)</summary>",
           ""]
    for c, d in CELLS.items():
        out.append(f"**{c}**")
        for k, _ in SLOTS:
            v = d.get(k)
            if k == "DYN":
                g = dyn_glyph(v)
                parts = str(v).strip().split(" ", 1) if v else []
                txt = parts[1] if len(parts) > 1 else ""
            else:
                st, txt = classify(v)
                # ONE source of truth for the glyph: `cell_mark`. Recomputing it here makes the
                # map and this block disagree on the same cell.
                g = cell_mark(v, k)
                # A `∅` cell carries a REASON, not a witness - never annotate a kind there.
                if st != "na":
                    txt = annotate_witness(txt)
            body = f" - {link_in_text(txt)}" if txt else ""
            out.append(f"- `{k}` {g}{body}")
        if d.get("NOTE"):
            out.append(f"- {link_in_text(d['NOTE'])}")
        out.append("")
    out.append("</details>")
    return "\n".join(out)

# --- Front-door on-ramp: the same fixed point across disparate fields, tiered by confidence ---
# The witnesses named in the prose auto-link via link_in_text(); this list forces a fail-loud
# UNRESOLVED warning if any of them is renamed/moved (so the on-ramp cannot silently rot).
ROSETTA_WITNESSES = [
    "t_comp", "t_exec", "kleene_quine_is_bot", "addVal_bot", "t2_diverges",
    "mc1_correspondence", "completions_exhaustive", "real_not_equiv_padic",
    "fork_collapse_iff", "zpm_triangle",
]
def render_rosetta():
    for w in ROSETTA_WITNESSES:
        if witness_kind(w) is None:
            UNRESOLVED.append(w)
    body = """## The short version: concepts that should not coincide, but do

One self-referential structure - a thing that is its own fixed point - keeps turning up in fields that do not expect to meet. Here is each coincidence, ordered by how sure we are of it. Everything provable is checkable: clone the repo and run `#print axioms <name>`.

**Proved - the same element (three names); and the fourth compared through a role.** In any ZP lattice carrying an AFA structure, the *Quine atom* (a set that is its own only member, set theory / AFA), the *order-bottom* ⊥ of that lattice, and the *algebraic join-identity* are proved to be the **same element** - the three-name core, **axiom-free** (t_exec_triple_iff). The fourth, the *Kleene fixed point* (a program equal to its own transform up to evaluation, computability), names no element of the lattice, and no code is equated with ⊥. The KleeneStructure typeclass was motivated by reading its field botCode as the computational witness of the lattice's bottom role; that reading's identity half is retired. The fourth is compared with the three through the die's Quine-atom **role** (Motion.SelfOnlyAt): under the eval step no single code occupies it (evalStepMotion_not_selfOnlyAt), and for a computable map respecting equal output a class of codes up to equal output does (codes_vs_classes). For the running half, whether ⊥ of the lattice actually executes, see the DA-1 row of CLAIMS.md. No equation between the code and the set is well-formed: botCode is a Code and ⊥ is an element of the lattice, so neither side can be stated equal or unequal to the other. The code side rests on Mathlib's recursion theorem, which carries `Classical.choice`; the three-name core needs none.

**Proved - each field's own floor.** 0 in the 2-adics, where v₂(0) = ∞ (padic_addVal_bot); unbounded surprisal, the state with no finite description (t2_diverges); a categorical characterization in each real Mathlib category, differing by category, the three full positions stated together in floor_positions_full (a zero object; initial and not terminal; terminal and not initial), with every half cited per category: a zero object, initial and terminal, in ModuleCat ℂ (fD_zero_isInitial, hilbert_bottom_isZero); initial and not terminal in KleisliCat PMF (fC_zero_isInitial, kleisli_bottom_not_terminal); in TopCat terminal, since it has one point (padic_bottom_isTerminal), not initial (padic_bottom_not_initial), and separately the limit of the ball tower (floorConeIsLimit); mc1_correspondence collects the two initial-object witnesses with the no-return fact fC_no_return and the set equation fB_bottom_is_limit; and the case where the coincidence *fails*, ℝ vs ℚ₂ by Ostrowski (completions_exhaustive, real_not_equiv_padic). They share a SHAPE (`Statement:` COINCIDENCE, per field's own witness above) - one object carrying both extremal characterisations at once - and a shared shape across distinct structures is a type boundary, never a common theorem. (The order-theoretic form of that shape is fork_collapse_iff, choice-free, but none of these satisfies its hypotheses of a complete lattice and a monotone map, so none is an instance of it.) ε₀ is co-witnessed with the limit of the ordinal tower's 2-adic images and the machine snap (zpm_triangle).

**Mostly proved - a narrow residue argued.** The framework's set-theoretic *commitment* (CC-2) is adopting AFA; what the Lean abstracts of it is a fragment it assumes of its host theory: a unique Quine atom, a bottom b = {b} whose only member is itself, and no other set its own only member. That is AFA's profile: AFA allows at most one solution of x = {x} (Aczel 1988, p. 19). The fragment is a checkable object, the QuineAtomHost typeclass. Foundation-freeness is *forced* by the host bottom's self-membership, b ∈ b (quineAtomHost_not_wellFounded, axiom-free - a self-loop cannot live in a well-founded world); ordinary set theory (Foundation) is excluded in-kernel about the real theory (zfSet_no_singleton_bottom - no set is its own sole member under Foundation); Boffa's BA₁ is set aside because its reflexive sets form a proper class rather than one (Aczel 1988, Prop. 5.1, p. 57), a gap a toy model makes concrete (boffa_fails_reflexive_unique) rather than an in-kernel fact about Boffa's axiom; and AFA's pattern meets both requirements in a finite toy with real membership, a model of the pattern and not of AFA. The older QuineHost typeclass asks for a self-membered bottom with no other self-membered element, which AFA's membership fails (0* = {∅, 0*} is self-membered, Aczel 1988, Example 1.5, p. 7); the two classes are incomparable. That a Quine atom and its uniqueness are the right two requirements is argued - a Forced Metatheoretic Commitment with a named falsifier ([CLAIMS.md](CLAIMS.md) Tier 4, the row "Host-theory requirements (R-AFA, ZP-E)"), stronger than a free choice and weaker than a theorem. In the die the Quine atom is a role, a point that steps to itself and to nothing else (Motion.SelfOnlyAt), whose occupancy is settled chart by chart: in a QuineAtomHost with membership as the step, the host's own bottom is its only occupant (quineAtomHost_quine_role_iff), so ⊥ of a ZPSemilattice occupies it exactly when the host's bottom is ⊥ (the examples after quineAtomHost_quine_role_iff in ZeroParadox/Settheory/QuineDichotomy.lean); in a ZPSemilattice with the AbstractSelfApp map as the step, ⊥ is its only occupant (selfApp_quine_role_iff); and no ZFSet occupies it (zfset_quine_role_unoccupied). Every inhabited type carries a QuineAtomHost (trivialQuineAtomHost) and every ZPSemilattice an AbstractSelfApp (trivialSelfApp), so an occupancy says something only with the step named. No equation across charts is stated: ⊥ of a ZPSemilattice is not asserted to be a set. The structural fixed point is machine-checked and axiom-free (t_exec).

**The family - MC-1.** MC-1 names not one object but one **family**. Each of these floors is a member: it satisfies the shared criteria mapped in the slots below, with per-domain membership machine-verified where marked (the categorical criterion differs by category: a zero object, initial and terminal, in ModuleCat ℂ; initial and not terminal in KleisliCat PMF; in TopCat terminal, since it has one point, and not initial, and separately the limit of the ball tower; the three full positions are stated together in floor_positions_full (a zero object; initial and not terminal; terminal and not initial), and the TopCat limit is floorConeIsLimit; mc1_correspondence collects the initial-object witnesses fD_zero_isInitial and fC_zero_isInitial with the no-return fact fC_no_return and the set equation fB_bottom_is_limit). The *choice* of criteria is a design principle; that they characterize the family is an argument. The cross-category numerical identity - that the bottoms are *one and the same object* - is **retired** as ill-typed (object equality across categories does not typecheck and is not invariant under equivalence); what separates the members is proved property by property (seam_unique_among_named, for the named bottoms, in a lattice with no top). What survives is the proved leaves and the proved walls; the only oneness is the shared self-referential *shape* - the diagonal fixed point - which lives in the apophatic register, never as a formal identity. Within-frame identities stand: the three-name core above (t_exec_triple_iff, axiom-free), and in ℚ₂ the equality v₂(0) = ∞ (padic_addVal_bot) - an equality of *values* in the value monoid, not of points of ℚ₂. The 2-adic **pole** is a claim of a different kind: 0 and ∞ are provably distinct points of the sphere which inversion *exchanges* (`Statement:` INVERSION, point_and_field_at_the_poles), so calling the two one pole is a chart claim rather than an identity of points."""
    return link_in_text(body)

# --- The diagonal family: the self-reference arguments as one fixed point (ZP-R) ---
# (face, side, what it says, witness-name, axiom footprint).  The witness column links via
# link_witness (fail-loud: an unresolved name lands in the UNRESOLVED warning, so a rename cannot
# silently rot). Axiom footprints are the #print axioms result of each witness, verified against source.
DIAGONAL_FAMILY = [
    ("Cantor",       "μ wall",  "no surjection onto its own power set - the reflexive object is refuted", "cantor_via_engine", "(none)"),
    ("Russell",      "μ wall",  "membership is not surjective - no set of all non-self-membered sets", "russell_via_engine", "(none)"),
    ("Turing",       "μ wall",  "no machine decides its own halting - no self-decider", "no_self_decider", "(none)"),
    ("Tarski",       "μ wall",  "no internal truth predicate - the liar sentence has no witness", "tarski_no_internal_truth", "(none)"),
    ("Curry",        "μ wall",  "no naming surjection - Curry's paradox forces any conclusion", "curry_no_bottom", "(none)"),
    ("the wall",     "μ",       "no well-founded relation admits a self-loop (a host verdict, not an engine face)", "wf_no_selfloop", "(none)"),
    ("Quine atom",   "ν floor", "the Quine atom (CC-2): every Quine atom (IsQuineAtom) of a ZPSemilattice with an AFAStructure is ⊥, from the class fields; no set is equated with ⊥", "t_exec", "(none)"),
    ("Löb",          "ν floor", "given a Löb diagonal ψ (hypotheses hfix1, hfix2), ⊢ □A → A yields ⊢ A", "loeb", "(none)"),
    ("Gödel 2nd",    "ν floor", "given a Löb diagonal for falsum, a consistent system does not prove □falsum → falsum (Gödel's second theorem when the class is instantiated at a theory of arithmetic and falsum is its falsum; in the class, falsum may be any sentence)", "godel_two", "(none)"),
    ("Kleene quine", "ν floor", "every computable self-map on codes has a fixed point up to eval (Rogers' form of the recursion theorem)", "computability_face_fixedPoint", "`[propext, Classical.choice, Quot.sound]`"),
    ("Rice",         "ν floor", "a fixed point up to eval exists; every non-trivial semantic property is undecidable over all codes", "rice_face_has_bottom, quine_exists_yet_rice","`[propext, Classical.choice, Quot.sound]`"),
]

def render_diagonal_family():
    intro = """## The diagonal family - the self-reference arguments as one fixed point

The classical self-reference arguments are not separate theorems that happen to rhyme; they are one diagonal fixed point seen under different conditions (Lawvere 1969; Yanofsky 2003). The framework maps the faces formalized here, organized by the μ/ν fork. On the **wall** side (μ) self-reference cannot close: each argument is the contrapositive of Lawvere's engine (negation_no_fixedpoint / lawvere_fixedpoint, both axiom-free), a proof that no reflexive object exists. On the **floor** side (ν) it does close, and the fixed point fills the self-application role with an occupant supplied per face, not by the engine: ⊥ of the ZPSemilattice by the class fields in the fork / AFA face (selfApp_pinnable), a hypothesized Löb diagonal in the Löb face, a Kleene code fixed up to eval in the computability face (computable_fixedpoint_up_to_eval), whose reading as a Lawvere instance, in Rogers' general form over every computable self-map on codes, is cited, not checked in Lean; the narrower case of computable eval-respecting maps is checked in Lean (hasWitnessRel_evalClass with fixedPoint_of_witnessRel). Gödel's first incompleteness sits between the columns and is not formalized here, so it has no row. Cantor, Russell, Turing, Tarski, Curry, Löb, and Gödel's second incompleteness are all **axiom-free**; only the two computability floor faces (the Kleene quine and Rice) carry `Classical.choice`, inherited from Mathlib's recursion theory. These faces are ZP-R (the Cross-Category Fixed Point layer and its Diagonal Family Addendum) - a *placement* of ⊥ among recognized results, not a new theorem; the cross-face identity stays a type boundary, the same walls the map above records."""
    # A witness cell may name several declarations, separated by ", "; each is linked separately.
    _WITNESSES.update(n for _f, _s, _g, w, _a in DIAGONAL_FAMILY for n in w.split(", "))
    rows = [[face, side, gloss, ", ".join(link_witness(n) for n in w.split(", ")), ax]
            for (face, side, gloss, w, ax) in DIAGONAL_FAMILY]
    table = render_table(rows, ["face", "side", "what it says", "witness", "axioms"])
    return link_in_text(intro) + "\n\n" + table

PAGE = """# The Bottom Element (⊥) - Dictionary and Map

*A dictionary and map of the framework's bottom element ⊥ - what it is, what it is not, and where each characterization is established, most with a machine-checked Lean witness linked to the source.*

[![Lean Action CI](https://github.com/timbrigham/ZeroParadox/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/timbrigham/ZeroParadox/actions/workflows/lean_action_ci.yml) [![Sponsor](https://img.shields.io/badge/Sponsor-%E2%9D%A4-ff69b4?logo=githubsponsors&logoColor=white)](https://github.com/sponsors/timbrigham) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20060860.svg)](https://doi.org/10.5281/zenodo.20060860)

For the formal framework index and Lean verification, see [README](README.md). For plain-language introductions, companions, and reading paths, see [GUIDE](GUIDE.md). For the claim-by-claim status of every result, see the [Claims Ledger](CLAIMS.md).

---

## What this is

This is a **reference** for the framework's bottom element ⊥: a **dictionary** (what ⊥ is and is not) and a
**map** (where each characterization is established). It is a **beginning, not a resolution.** What is
*proved* is that each construction's bottom belongs to the family and that the slot structure recurs; the
reading that the various bottoms are *one object* is retired as ill-typed (object equality across categories does not typecheck and is not invariant under equivalence); what separates the members is proved property by property (`seam_unique_among_named`, for the named bottoms, in a lattice with no top). It closes a standing gap: a framework built on ⊥ that had not yet characterized ⊥ itself.

---

{rosetta}

---

## Reading key (for a reader with no prior context)

**Slot codes** (the map columns, and the positive dictionary entries):

{slot_gloss}

**Constructions** (the map rows). A `#N` prefix (#2 Markov, #3 TopCat/p-adic limit, #4 Kleisli, #5 Hilbert
seam) cross-references the **bottom-diagram-tree nodes** used throughout the Lean source (`node #4`,
`seam node #5`, …). Only those four appear as numbered rows; the tree's order-floor node #1 is the abstract
`Lat ⊥` row (shown here without the number), and the other rows (Info, Kleene, ε₀, selfApp, the p-adic
valuation) come from other layers. The partial numbering is scoped, not missing data:

{construction_gloss}

**A few recurring terms:**

{terms}

---

## Dictionary

### ⊥ cannot be (characterization by exclusion)

{apophatic}

### ⊥ is (positive handles - the slots)

The handles sort by **aspect**: what ⊥ *is* (**noun**), what ⊥ *does* (**verb**), or **both at once**
(**hinge**). The hinge is ⊥'s signature: at the floor the two collapse - the fixed point that *is* a thing
and *acts on itself* in one step (operation = result). *This noun-and-verb reading, and the claim that they
collapse at ⊥, is the framework's interpretation; the slot witnesses below are proved, the lens over them is
not.*

{positive}

---

## Map - slot × construction

Where each characterization stands. Most columns are a **claim with a status**, not a checkbox: `✓` the witness states a proposition and the kernel checked it · `≝` **the cell's own sentence in *Why each cell* below says what the witness is** ·
`✗` refuted (a proved obstruction) · `∅` not-applicable by structure (a category
error - e.g. asking a ν-limit for a μ-generation property - not a gap). A trailing `*` (`✓*`, `≝*`, `↑*`, `↓*`) means conditional - established via a bridge or inherited from a sibling layer, a separate axis from `✓`/`≝`. The last column,
**dynamics**, is DIRECTIONAL instead: `↓` inbound (converges *to* ⊥ - a sink), `↑` outbound (departs *from* ⊥
irreversibly - a source), `↕` both (a seam). (The dictionary above links the witnesses it cites; each
map cell's own witness, or the reason it has none, is in *Why each cell* below.)

{map}

The informative content is in the non-`✓` cells, and splitting them is the point: a `∅`
is a settled structural fact (a category error, not a gap), a `✗` is news (a proved obstruction), a `✓*` holds only via a bridge, and a `≝` sends you to that cell's sentence. Two things worth reading off the table:
(1) **generation** (GEN) is the μ / build-up-from-the-floor side, so the ν-bottoms (p-adic, Markov, the TopCat
point-limit) read `∅` there - a ν-object has no μ-property - and the self-coincident fixed points (Kleene,
selfApp) carry SELF rather than GEN; the live GEN cells are the ones marked in the column above, and ε₀ is the one this section turns on, where the floor generates the tower above it - and ε₀ is both that tower's supremum and its least fixed point, never only the top.
(2) The **dynamics** column is single-directional - `↓` for a sink (ν), `↑` for a source (μ) - and `↕` (both)
appears *only* at a seam (μ=ν): the zero-object seam **#5 Hilbert**, and **ε₀**, whose row is itself the snap-arc
0→ε₀. So ⊥'s dynamics has one direction, fixed by whether ⊥ is a source or a sink.

**The structural reading is in the non-`✓` cells** - the proved obstructions (`✗`), the structural non-applicabilities (`∅`), the `✓*` cells that are conditional, and the `≝` cells, whose witness is named in its own sentence - not the filled count. The reason or witness behind *every* mark is below.

### Why the cell vocabulary has states rather than a checkbox

A relationship between a construction and an aspect is a **claim with a status**, not a yes/no box. A blank
would conflate three different situations - an open question, a settled structural non-applicability, and a
proved impossibility - so the matrix distinguishes them. These are the states actually in use, with their live
counts:

{state_legend}

### The one axis behind two columns: μ and ν

Every fixed point of a construction sits on a fork. **μ** is the *least* fixed point, built **up from** ⊥ -
the initial-object / colimit / generation side. **ν** is the *greatest*, closed **down to** ⊥ - the
terminal-object / limit / attractor side. A construction's bottom is a **source** (μ), a **sink** (ν), or,
where the two coincide, a **seam** (μ = ν). `GEN` and `dynamics` are not independent slots: they are two
readings of that single polarity.

**GEN is the μ face.** Its precise content is the least-fixed-point-by-iteration schema `lfp F = ⊔ₙ Fⁿ(⊥)` -
iterate the operator from the floor and take the supremum - which is **Kleene's fixed-point theorem**, the
founding construction of domain theory. It appears at three levels: order-theoretic, as Mathlib's
`fixedPoints.lfp_eq_sSup_iterate`, cited rather than rebuilt (⚠ the ω-Scott-continuity hypothesis is the whole
content and must not be softened to monotonicity - a bundled `F : α →o α` is monotone already, and monotone
alone gives only Knaster-Tarski's *existence* somewhere, where continuity is what buys the ω-indexed formula,
that ω steps suffice); ordinal, as `ε₀ = nfp(ω^·)(0) = ⊔ₙ (ω^·)ⁿ(0)`; and categorical, as Adámek's initial
algebra as the colimit of `0 → F0 → F²0 → …`. The categorical form was not located in Mathlib as of
2026-08-08, searched along three axes (the proper name; the nouns *initial algebra* / *terminal coalgebra*, both
polarities; and the verb *transfinite*), so the matrix builds a concrete instance instead: `node4_generates_nat`
makes ℕ the colimit of the successor chain rooted at the empty type, the initial algebra of `X ↦ X + 1`,
choice-free.

**So `GEN` is a μ-only column, and its emptiness elsewhere is the fork showing through rather than missing
work.** The ν-bottoms - the p-adic inverse limit, the Markov attractor, the topological `{{0}}`-limit - are the
opposite pole: they are *reached*, they do not *generate*. And the self-coincident fixed points are their own
fixed point, so there is no distinct level above to generate; they carry `SELF` and `CONC`, the still point.

**Dynamics is single-directional, set by the same polarity.** `↓` inbound means orbits converge *to* ⊥, a
sink (ν); `↑` outbound means structure departs *from* ⊥ irreversibly, a source (μ); `↕` means both, which
happens only at a seam. ⚠ **The implication runs one way: a seam gives `↕`, and `↕` does not by itself give a
seam** - ε₀ shows `↕` for a different reason, because its row *is* the transition arc, spanning a floor and a
level above rather than sitting at one point.

**The correction that reading forced.** Two constructions, p-adic and Markov, *looked* two-directional because
two irreversibility theorems sat in the outbound column and do not belong there. `c3_irreversible` says there is
no continuous path from a nonzero point of ℚ₂ *to* 0, and the two-distinct-endpoints `example` after it in
ZeroParadox/Valuation/Padic.lean says the same of any two distinct points, so no path leaves 0 either: it is
direction-free and sets neither direction. The p-adic row's inbound direction comes from
`contraction_orbit_tendsto_zero`, a limit statement: the orbits of multiplication by a c with ‖c‖ < 1 in ℚ₂ converge to 0 of ℚ₂.
`fullMix_not_injective` says the relaxation of one chain, `fullMix`, loses information, an inbound fact. Re-sorted,
both rows are pure sinks: the p-adic row's direction is carried by `contraction_orbit_tendsto_zero`, the Markov
row's by `doubly_stochastic_mean_ergodic` (time averages converge, von Neumann's mean ergodic theorem) with `fullMix_not_injective`, and `↕` becomes a seam diagnostic. Each one-way direction has its own witness on its own
carrier, one direction per bottom: inbound, the orbits of multiplication by a c with ‖c‖ < 1 in ℚ₂ converge toward 0 of ℚ₂
(`contraction_orbit_tendsto_zero`); outbound, once a join in a `ZPSemilattice` has left ⊥ of that semilattice,
no further join returns to it (`t_snap_irreversible`). Neither bottom is given both directions; one that had
both would read `↕`. (Physics calls one-wayness an
arrow of time; the framework is inspired by the analogy and claims nothing about physics - the irreversibility
lemmas are the statements, the analogy is not one.)

{cell_details}

---

{diagonal_family}

---

*Generated from `bottom_cannot_be.md` and the matrix data by `build_dictionary_map.py`. Witness names are
resolved against the Lean source at generation time and link to the file that declares them; the `meta`
entries (marked as such) have no Lean witness. To update: edit a source and rerun. The links render
natively on GitHub.*
"""

def main():
    page = PAGE.format(
        rosetta=render_rosetta(),
        slot_gloss=render_slot_gloss(),
        construction_gloss=render_construction_gloss(),
        terms=render_terms(),
        apophatic=render_table([[c, render_witnesses(ws)] for (_i, c, ws) in APOPHATIC],
                               ["⊥ cannot be...", "witness (links to Lean source)"]),
        positive=render_table([[s, a, c, render_witnesses(ws)] for (s, a, c, ws) in POSITIVE],
                              ["slot", "aspect", "characterization of ⊥", "witness (links to Lean source)"]),
        map=render_map(),
        cell_details=render_cell_details(),
        state_legend=render_state_legend(),
        diagonal_family=render_diagonal_family(),
    )
    # ⚠ CHECK BEFORE WRITING. A guard after `f.write(page)` fails closed on the exit code and
    # OPEN on the artifact, which is the worse half.
    if UNRESOLVED or UNRESOLVED_HEADS:
        if UNRESOLVED:
            print("UNRESOLVED witnesses - kind not derivable: " + ", ".join(sorted(set(UNRESOLVED))))
        if UNRESOLVED_HEADS:
            print("UNRESOLVED type heads - cannot tell asserted from constructed: "
                  + ", ".join(sorted(set(UNRESOLVED_HEADS))))
        if AMBIGUOUS:
            # BEFORE the refusal, not after: a name refused for ambiguity resolves to None and so
            # lands in UNRESOLVED, which means the exit fires in exactly the case this explains.
            print("  ambiguous (>1 declaration site, so refused): "
                  + ", ".join(sorted({a for a, _ in AMBIGUOUS})))
        print("REFUSING TO WRITE " + OUT)
        sys.exit(1)
    if AMBIGUOUS:
        print("AMBIGUOUS names refused (more than one declaration site, so not resolved): "
              + ", ".join(f"{n}" for n, _ in sorted(set((a, tuple(b)) for a, b in AMBIGUOUS))))
    if HEAD_BY_SUFFIX:
        print("type heads resolved by stripping a namespace (weaker step, reported not silent): "
              + ", ".join(f"{a}->{b}" for a, b in sorted(set(HEAD_BY_SUFFIX))))
    if HEAD_BY_OPEN:
        print("type heads resolved through the declaring file's `open`s (reported not silent): "
              + ", ".join(f"{a}->{b}" for a, b in sorted(set(HEAD_BY_OPEN))))
    if GENERATED:
        print(f"{len(GENERATED)} Mathlib declarations with no source line of their own indexed by "
              f"deriving their names from a translation attribute ({', '.join(sorted(_TRANSLATE_ATTRS))})")
    # newline="\n": Python's Windows default translates to CRLF, but `.gitattributes` declares
    # `* text=auto eol=lf`, so the committed and freshly-checked-out file is LF. The review-signal
    # scheme hashes the file ON DISK, so a CRLF working copy hashes differently from the same
    # content after a clean checkout and every signal would go stale. Measured: 291 CRLF / 0 LF
    # generated against 0 CRLF / 291 LF committed.
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write(page)
    print(f"wrote {OUT}")
    print(f"{sum(len(v) for v in INDEX.values())} declarations indexed · {len(APOPHATIC)} apophatic · {len(POSITIVE)} positive · "
          f"{len(CONSTRUCTION_GLOSS)} constructions · {len(CELLS)}x{len(SLOTS)} map")
    nonthm = sorted(n for n in _WITNESSES if not is_proof(n))
    if nonthm:
        # ⚠ Do NOT claim these all render a kind note on the page. `link_in_text` deliberately
        # suppresses the note where a name is MENTIONED rather than cited as a witness, so most
        # of this list renders bare. Report what was found, not what the page does with it.
        print("Non-theorem witnesses in the dictionary, map cells and diagonal-family table "
              "(free prose is NOT scanned): "
              + ", ".join(f"{n} [{witness_kind(n)}]" for n in nonthm))
    else:
        print("all cited witnesses are theorems/lemmas")
    # ⚠ Says only that every cited witness RESOLVED. It must NOT claim how each mark was reached:
    # the stated type is consulted for a minority of witnesses (a `theorem` short-circuits on the
    # keyword, a class field short-circuits before the type is read).
    print("all cited witnesses resolved against the Lean source")

def _selftest():
    """`--selftest`: controls for the resolver, run against the live pin. Writes nothing in the repo.

    Each refusal control runs `main()` with `OUT` pointed at a temp path and passes only if the run
    EXITS 1 and that path was never created, so a refusal that still wrote the page fails here."""
    import tempfile
    saved_out = OUT
    results = []

    def check(label, ok):
        results.append(ok)
        print(("PASS  " if ok else "FAIL  ") + label)

    def reset():
        for lst in (UNRESOLVED, UNRESOLVED_HEADS, AMBIGUOUS, HEAD_BY_SUFFIX, HEAD_BY_OPEN):
            del lst[:]
        _WITNESSES.clear()

    def refuses(cell):
        global OUT
        reset()
        tmp = os.path.join(tempfile.mkdtemp(prefix="bdm_selftest_"), "BOTTOMELEMENT.md")
        OUT = tmp
        CELLS["zz selftest row"] = {"NARR": cell}
        try:
            main()
            code = 0
        except SystemExit as exc:
            code = exc.code
        finally:
            del CELLS["zz selftest row"]
            OUT = saved_out
        return code == 1 and not os.path.exists(tmp)

    # Positive: the to_dual-generated declaration is indexed and the witness typed by it resolves.
    _scan_external("CategoryTheory.Limits.IsInitial")
    check("guessName(to_dual, IsTerminal) == IsInitial", _guess_name("to_dual", "IsTerminal") == "IsInitial")
    check("to_dual generated CategoryTheory.Limits.IsInitial from IsTerminal",
          ("to_dual", "CategoryTheory.Limits.IsTerminal", "CategoryTheory.Limits.IsInitial") in GENERATED)
    reset()
    check("fC_zero_isInitial: type head resolves, and is not a proof",
          is_proof("fC_zero_isInitial") is False and not UNRESOLVED_HEADS)
    # Field access is not a declaration reference.
    check("`hilbert_bottom_isZero.isInitial` does not link the field to ForkSchema.lean",
          "ForkSchema" not in link_in_text("hilbert_bottom_isZero.isInitial"))
    # Negative: a name that does not exist still REFUSES.
    ghost = "zpSelftestNoSuchDeclaration"
    check(f"_entry({ghost}) is None", _entry(ghost) is None)
    check(f"a cell citing {ghost} refuses to write", refuses(ghost))
    # Negative: a witness whose TYPE HEAD does not exist still refuses (UNRESOLVED_HEADS).
    fake = "zp_selftest_fake_witness"
    INDEX[fake] = [("ZeroParadox/Selftest.lean", "def", "Limits.IsNoSuchSelftestType", fake)]
    try:
        check("a witness typed by a nonexistent head refuses to write", refuses(fake))
    finally:
        del INDEX[fake]
    print(f"selftest: {sum(results)}/{len(results)} controls passed")
    sys.exit(0 if all(results) else 1)

if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        _selftest()
    main()
