"""Prose claims about axiom footprints, compared with the measured table (`AXSENT-1`).

"`X.lean` is choice-free" is true when written and goes false when a declaration is added later.
`footprints.py --build` measures every constant; this reads the sentences and compares.

TWO FAMILIES, and nothing else is judged:
  FILE  a named `.lean` file, or "this file" / "that file", said to be choice-free, axiom-free, or to
        have every proof at a stated list. Compared with every human-written constant of the module.
  NAME  a backticked declaration directly joined to a footprint ("`foo` is `[propext]`",
        "`foo` depends on no axioms", "`foo` (`[propext]`)"). Compared with that constant.

A footprint expression the grammar cannot attach is NOT JUDGED: counted by reason on every run and
listed in full with `--not-judged`. It is never counted as true.

ADVISORY. It exits 0 on a contradiction unless `--block` is passed. A missing, unreadable or stale
table is exit 3 in either mode: nothing was compared, which is not a pass.

CANNOT SEE: private declarations and anonymous `example`s (not in the table); Mathlib's names; a
footprint in words outside the FOOT patterns; `#check` glosses whose subject is the next line.

Usage:
  check_axiom_sentences.py               # report, exit 0 (3 if there is no usable table)
  check_axiom_sentences.py --block       # exit 1 on a contradiction
  check_axiom_sentences.py --not-judged [TEXT]  # also print unjudged sites, all or by reason
  check_axiom_sentences.py --selftest    # controls; needs no table
"""
import io
import json
import os
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common                              # noqa: E402
import footprints                          # noqa: E402
from vendored import is_vendored           # noqa: E402

SELF = common.self_rel(__file__)
EXIT_NOT_MEASURED = 3
CHOICE = 'Classical.choice'
TRIPLE = frozenset({'propext', CHOICE, 'Quot.sound'})


# ------------------------------------------------------------------ the grammar
def rx(p):
    """Compile with every literal space matching any whitespace run (claims wrap across lines)."""
    return re.compile(p.replace(' ', r'\s+'), re.I)


_CH = r'`?Classical\.choice`?'
_LIST = r'`?\[\s*(?:propext|Classical\.choice|Quot\.sound)(?:\s*,\s*(?:propext|Classical\.choice|Quot\.sound))*\s*\]`?'
_NONE = (r'(?:(?:no|zero) axioms?(?: dependenc(?:y|ies))?(?: at all)?'
         r'(?!\s+(?:beyond|other|except|but|outside))|not depend on any axioms?|axiom-free)')
_FREE = r'(?:(?:`?Classical\.choice`?|choice)-free|(?:no|without) ' + _CH + ')'
_FOOT = (r'(?:(?P<list>' + _LIST + r')|(?P<none>' + _NONE + r')|(?P<free>' + _FREE + r')'
         r'|(?P<triple>the (?:full |standard |classical )?triple)|(?P<choice>' + _CH + r'(?!-free)))')
_VERB = (r'(?:(?:is|are|measures?|reports?|depends? on|carr(?:y|ies)|uses?|has|have|prints?|shows?'
         r'|do|does|stays?|sits?)(?: (?:also|each|all|both|fully|only|itself|themselves|still|exactly'
         r'|entirely|wholly|completely|at|on))*)')
_BOUND = r'(?P<bound>at most )?'
_TICK = r'(?:\[`@?[^\W\d][\w.\'!?]*`\]\([^()]*\)|`@?[^\W\d][\w.\'!?]*`)'
_PAREN = r'(?: ?\([^()]{0,200}\))?'
_JOIN = r'(?:\s*,\s*and\s+|\s*,\s*|\s+and\s+|\s*/\s*)'
_NAMES = r'(?P<names>' + _TICK + _PAREN + r'(?:' + _JOIN + _TICK + _PAREN + r')*)'
_FILE = r'(?:\[`?[\w./]+\.lean`?\]\([^()]*\)|`?[\w/]*\w\.lean`?)'
_STEM = r'(?-i:`?[A-Z][a-z0-9]+(?:[A-Z][A-Za-z0-9]*)+`?)'
_FILES = (r'(?P<files>(?:\bfile \(' + _FILE + r'\)|' + _FILE + r')' + _PAREN
          + r'(?:' + _JOIN + r'(?:' + _FILE + r'|' + _STEM + r')' + _PAREN + r')*)')
_NOUN = r'(?:proof|theorem|declaration|result|lemma|definition|statement|constant|instance)s?'
_THIS = r'(?P<this>(?:this|that|the)(?: (?:whole|entire))?(?: Lean)? file)'

NAME_VERB = rx(_NAMES + r'\s*' + _VERB + ' ' + _BOUND + _FOOT)
_PATH = r'`?[\w/]*\w\.lean`?'
NAME_APPOSED = rx(r'(?P<names>' + _TICK + r')\s*(?:\(' + _PATH + r',\s*|(?:\(' + _PATH + r'\)\s*)?(?:,\s*'
                  r'|\((?:measured |measures )?|:\s*|\|\s*))' + _BOUND + _FOOT
                  + r'(?=\s*[,;).|]|\s*$)')
FILE_VERB = rx(r'(?:' + _FILES + r'|\b' + _THIS + r')\s*' + _VERB + ' ' + _BOUND + _FOOT)
FILE_EVERY = rx(r'\b(?P<quant>every(?:thing)?|each|all(?: of)?(?: the)?|nothing|no)(?: ' + _NOUN + r')?'
                r' (?:in|of) (?:' + _FILES + r'|' + _THIS + r')\s*' + _VERB + ' ' + _BOUND + _FOOT)
# "<list> throughout this file". And "every declaration shows <list>" with no file named, which heads or
# points at a `PurityCheck` list, so it is compared with the constants that list prints.
FILE_THROUGHOUT = rx(_FOOT + r' throughout (?:' + _FILES + r'|' + _THIS + r')')
OWN_EVERY = rx(r'\b(?P<quant>every|each) (?P<this>(?:theorem|declaration|result))\s*' + _VERB + ' ' + _BOUND + _FOOT)
# A table row, bullet or module title LED by one file, whose first sentence states a footprint in apposition.
FILE_LEAD = rx(r'(?:,\s*|:\s*|\()' + _BOUND + r'(?P<foot>(?P<list>' + _LIST + r')|(?P<none>' + _NONE
               + r')|(?P<free>' + _FREE + r'))(?=\s*[,;.()|]|\s*$)')
ANY_FOOT = rx(r'(?P<list>' + _LIST + r')|(?P<none>' + _NONE + r')|(?P<free>' + _FREE
              + r')|(?:carr(?:y|ies|ied|ying)|uses?|using|depends? on) (?P<choice>' + _CH + r'(?!-free))')
TAIL_LIST = rx(r'\s*[(,:]?\s*(?P<list>' + _LIST + ')')

# A sentence that is about another time, another possibility, or an exception is not judged.
HISTORICAL = rx(r'\b(?:was|were|had|used to|earlier|previously|formerly|no longer|until|an old|prior version'
                r'|said|claimed|went false|retract\w*|corrected)\b')
CONDITIONAL = rx(r'\b(?:if|whether|unless|would|could|should|must|may|might|suppose|neither|nor|not)\b')
EXCEPTION = rx(r'\b(?:except|apart from|other than|aside from|besides|modulo|mostly|partly|nearly|almost)\b')
PREPOSITION = rx(r'\b(?:of|by|from|via|through|with|in|on|to|at|for|than|like|unlike|into|under|between|after'
                 r'|over|without|its|using|calls?|and|or)\s*(?:the |its |a )?$')
CLEANER = rx(r'^\s*(?:or (?:cleaner|less|better|fewer)|at most)')
SENTENCE_END = re.compile(r'[.?!][)*_"”]*\s+(?=[^\sa-z])')


# ------------------------------------------------------------------ text to blocks
def blocks(text, is_lean):
    """[(offset, prose)] with every offset preserved: Lean comments or Markdown outside fences.
    A block ends at a blank line, a code line, a new bullet, heading or table row."""
    if is_lean:
        text = footprints.split_lean(text)[1]
        text = re.sub(r'/-[-!]?|-/|--+', lambda m: ' ' * len(m.group(0)), text)
    text = text.replace('**', '  ')
    out, cur, start, pos, fence = [], '', 0, 0, False
    for line in text.splitlines(keepends=True):
        s = line.strip()
        if s.startswith('```'):
            fence, s = not fence, ''
        breaks = not s or fence or s[0] in '|#⚠⛔' or re.match(r'(?:[-*+]|\d+\.)\s', s) \
            or re.match(r'(?:Statement|Reading|Idiom|Home):', s)
        if breaks and cur:
            out.append((start, cur))
            cur = ''
        if s and not fence:
            if not cur:
                start = pos
            cur += line
        pos += len(line)
    if cur:
        out.append((start, cur))
    return out


def sentence(block, a, b):
    """(start, text) of the sentence of `block` containing [a, b)."""
    lo = 0
    for m in SENTENCE_END.finditer(block):
        if m.end() <= a:
            lo = m.end()
        elif m.start() >= b - 1:
            return lo, block[lo:m.start() + 1]
    return lo, block[lo:]


def quoted(s, a):
    """Inside a quotation that opens before `a` and closes after it: a mention, not a claim."""
    return (s.count('"', 0, a) % 2 == 1 and '"' in s[a:]) or \
        (s.rfind('“', 0, a) > s.rfind('”', 0, a) and '”' in s[a:])


# ------------------------------------------------------------------ the table
class Table:
    def __init__(self, declarations):
        self.rows, self.by_last, self.by_stem = declarations, {}, {}
        self.by_module = {}
        for n, r in declarations.items():
            self.by_last.setdefault(n.rsplit('.', 1)[-1], []).append(n)
            self.by_module.setdefault(r['module'], []).append(n)

    def printed(self, mod):
        """The last segments named by `#print axioms` in the module: what "every result" there is about."""
        p = common.REPO / (mod.replace('.', '/') + '.lean')
        code = footprints.split_lean(p.read_text(encoding='utf-8'))[0] if p.exists() else ''
        return {n.rsplit('.', 1)[-1] for n in re.findall(r'#print axioms\s+(\S+)', code)}

    def add_modules(self, mods):
        for m in mods:
            self.by_module.setdefault(m, [])
        for m in self.by_module:
            self.by_stem.setdefault(m.rsplit('.', 1)[-1], []).append(m)
        return self

    def name(self, n, own):
        """(constants, reason). A name is read as written, or as a suffix within the file it is in.
        A suffix match in some OTHER file is a guess (`eval` in prose is Mathlib's), so it is refused."""
        for full in ('ZeroParadox.' + n, n):
            if full in self.rows:
                return [full], None
        hits = [c for c in self.by_last.get(n.rsplit('.', 1)[-1], ()) if c.endswith('.' + n)]
        local = [c for c in hits if self.rows[c]['module'] == own]
        return local, None if local else ('name needs its namespace' if hits else 'name not in the table')

    def file(self, ref):
        """The module a path or stem names, or None when it names none or several."""
        ref = re.sub(r'\.lean$', '', ref).replace('/', '.')
        hits = [m for m in self.by_stem.get(ref.rsplit('.', 1)[-1], ()) if ('.' + m).endswith('.' + ref)]
        return hits[0] if len(hits) == 1 else None


def claim_of(m, tail):
    """(kind, axioms, exact) for a footprint match, reading a list that directly follows it."""
    g = m.groupdict()
    bound = bool(g.get('bound')) or bool(CLEANER.match(tail))
    if g.get('triple'):
        return 'list', TRIPLE, not bound
    lst = g.get('list')
    if lst is None and g.get('free'):
        t = TAIL_LIST.match(tail)
        lst = t.group('list') if t else None
    if lst:
        return 'list', frozenset(re.findall(r'propext|Classical\.choice|Quot\.sound', lst)), not bound
    if g.get('none'):
        return 'none', frozenset(), True
    return ('free' if g.get('free') else 'choice'), frozenset(), True


def contradicts(ax, claim, whole_file=False):
    """Does a measured footprint contradict the claim? For a file, a list is an upper bound, except
    that a list with `Classical.choice` in it also says each constant carries choice."""
    kind, want, exact = claim
    ax = set(ax)
    if kind == 'list':
        if whole_file or not exact:
            return bool(ax - want) or (exact and CHOICE in want and CHOICE not in ax)
        return ax != want
    return bool(ax) if kind == 'none' else (CHOICE in ax) == (kind == 'free')


def show(claim):
    return {'none': 'no axioms', 'free': 'choice-free', 'choice': 'carries Classical.choice'}.get(
        claim[0]) or ('' if claim[2] else 'at most ') + '[%s]' % ', '.join(sorted(claim[1]))


# ------------------------------------------------------------------ judging
def guard(sent, a, b):
    """Why a match at sent[a:b) is not judged, or None."""
    if quoted(sent, a):
        return 'quoted'
    if HISTORICAL.search(sent):
        return 'historical'
    if EXCEPTION.search(sent):
        return 'exception'
    clause = max(sent.rfind(c, 0, a) for c in ';:') + 1
    if CONDITIONAL.search(sent[clause:a]):
        return 'negated or conditional'
    if PREPOSITION.search(sent[clause:a]):
        return 'subject is part of a longer phrase'
    return None


def antecedent(before):
    """The last `.lean` file named in `before` (what "that file" refers to), or None."""
    refs = re.findall(r'[\w/]*\w\.lean', before)
    return refs[-1] if refs else None


def files_in(s):
    s = re.sub(r'\[(`?[\w./]+\.lean`?)\]\([^()]*\)', r'\1', s)
    s = re.sub(r'\((`?[\w/]+\.lean`?)\)', r'\1', s)
    return re.findall(r'[\w/]*\w\.lean|[A-Z][a-z0-9]+(?:[A-Z][A-Za-z0-9]*)+', re.sub(r'\([^()]*\)', ' ', s))


def scan_text(text, rel, table):
    """(judged, unjudged). judged: (line, family, subject, claim, evidence-or-None, sentence);
    unjudged: (line, reason, sentence). Evidence is None when the claim agrees with the table."""
    is_lean = rel.endswith('.lean')
    own = table.file(re.sub(r'\.(?:md|lean)$', '', rel))
    judged, unjudged, previous = [], [], ''

    for off, block in blocks(text, is_lean):
        used = []

        def where(a):
            return text.count('\n', 0, off + a) + 1

        def flat(s):
            return ' '.join(s.split())

        def take(m, family, start=None):
            """Judge one grammar match; the first family to reach a span owns it."""
            a = m.start() if start is None else start
            if any(a < y and m.end() > x for x, y in used):
                return
            used.append((a, m.end()))
            lo, sent = sentence(block, a, m.end())
            line = where(m.end() - 1)
            why = guard(sent, a - lo, m.end() - lo)
            tail = block[m.end():lo + len(sent)]
            claim = claim_of(m, tail)
            t = TAIL_LIST.match(tail)
            if t:
                used.append((m.end(), m.end() + t.end()))
            if why:
                unjudged.append((line, why, flat(sent)))
                return
            for subject, evidence in subjects(m, family, claim, block[:a]):
                if evidence is NotImplemented:
                    unjudged.append((line, subject, flat(sent)))
                else:
                    judged.append((line, 'NAME' if family == 'NAME' else 'FILE', subject, claim, evidence, flat(sent)))

        def subjects(m, family, claim, before):
            g = m.groupdict()
            if family == 'NAME':
                names = [n.strip('`@') for n in re.findall(r'`@?[^\W\d][\w.\'!?]*`',
                                                           re.sub(r'\([^()]*\)', ' ', g['names']))]
                found = [table.name(n, own) for n in names]
                foreign = any(why == 'name not in the table' for _h, why in found)
                for n, (hits, why_not) in zip(names, found):
                    bad = [h for h in hits if contradicts(table.rows[h]['axioms'], claim)]
                    if len(n) < 3:
                        yield 'a symbol, not a name', NotImplemented
                    elif not hits:
                        yield why_not, NotImplemented
                    elif foreign:                   # "`WithTop.instPreorder`, `instOrderTop`": one namespace
                        yield 'listed beside a name not in the table', NotImplemented
                    elif bad and len(bad) != len(hits):
                        yield 'name is ambiguous', NotImplemented
                    else:
                        yield n, ['%s: [%s]' % (h, ', '.join(sorted(table.rows[h]['axioms'])))
                                  for h in bad] or None
                return
            quant = (g.get('quant') or '').lower()
            if quant in ('no', 'nothing'):
                if claim[0] != 'choice':
                    yield 'negated or conditional', NotImplemented
                    return
                claim = ('free', frozenset(), True)
            if g.get('files'):
                refs = files_in(g['files'])
            else:
                if family == 'OWN':
                    g['this'] = 'this file'
                words, near = g['this'].lower().split(), antecedent(before) or antecedent(previous)
                if words[0] == 'that':
                    refs = [near]
                elif words[0] == 'this' or 'lean' in words or near is None or table.file(near) == own:
                    refs = [own]
                else:                               # "the file", with another file named just before
                    refs = [None]
            for ref in refs:
                mod = table.file(ref) if ref else None
                if mod is None:
                    yield 'file not resolved', NotImplemented
                    continue
                names = [n for n in table.by_module[mod] if not table.rows[n]['auto']]
                if family == 'OWN':
                    listed = table.printed(mod)
                    names = [n for n in names if n.rsplit('.', 1)[-1] in listed]
                if not names:
                    yield 'file has no measured constant', NotImplemented
                elif claim[0] == 'choice' and not quant:       # "X.lean carries choice": some constant does
                    yield mod, None if any(CHOICE in table.rows[n]['axioms'] for n in names) \
                        else ['no constant of %s carries it' % mod]
                else:
                    bad = sorted(n for n in names
                                 if contradicts(table.rows[n]['axioms'], claim, whole_file=True))
                    yield mod, ['%s: [%s]' % (n, ', '.join(sorted(table.rows[n]['axioms'])))
                                for n in bad] or None

        for m in FILE_EVERY.finditer(block):
            take(m, 'FILE')
        for m in FILE_VERB.finditer(block):
            take(m, 'FILE')
        for m in FILE_THROUGHOUT.finditer(block):
            take(m, 'FILE')
        for m in OWN_EVERY.finditer(block):
            take(m, 'OWN')
        for m in NAME_VERB.finditer(block):
            take(m, 'NAME')
        for m in NAME_APPOSED.finditer(block):
            take(m, 'NAME')
        lead = lead_file(block) or ((own, block.index('#') + 1) if own and is_lean
                                    and re.match(r'\s*# ', block) else None)
        if lead:
            ref, at = lead
            lo, sent = sentence(block, at, at + 1)
            sent = sent[max(0, at - lo):]
            m = FILE_LEAD.search(sent)
            if m and not re.search(_TICK, sent[:m.start()]):
                a, b = at + m.start(), at + m.end()
                if not any(a < y and b > x for x, y in used):
                    used.append((a, b))
                    why = guard(sent, m.start(), m.end())
                    if re.search(r'\b(?:theorems?|lemmas?|proofs?)\b', sent[:m.start()]):
                        why = 'a theorem is described, not the file'
                    mod, claim = table.file(ref), claim_of(m, sent[m.end():])
                    names = [n for n in table.by_module.get(mod, ()) if not table.rows[n]['auto']]
                    if why or not names:
                        unjudged.append((where(b - 1), why or 'file not resolved', flat(sent)))
                    else:
                        bad = sorted(n for n in names
                                     if contradicts(table.rows[n]['axioms'], claim, whole_file=True))
                        judged.append((where(b - 1), 'FILE', mod, claim,
                                       ['%s: [%s]' % (n, ', '.join(sorted(table.rows[n]['axioms'])))
                                        for n in bad] or None, flat(sent)))
        for m in ANY_FOOT.finditer(block):
            if not any(m.start() < y and m.end() > x for x, y in used):
                _lo, sent = sentence(block, m.start(), m.end())
                near_file = re.search(r'\.lean\b|\bfiles?\b', sent)
                unjudged.append((where(m.start()), 'unattached, in a sentence that mentions a file'
                                 if near_file else 'no subject attached', flat(sent)))
        if re.search(r'\.lean', block):
            previous = block
    return judged, unjudged


def lead_file(block):
    """(file, offset of the description) for a table row or bullet led by exactly one `.lean` file."""
    s = block.lstrip()
    if s.startswith('|'):
        cells, pos = [], 0
        for c in block.split('|'):
            cells.append((pos, c))
            pos += len(c) + 1
        for i, (_p, c) in enumerate(cells[:-1]):
            refs = {os.path.basename(r) for r in re.findall(r'[\w/]*\w\.lean', c)}
            if refs:
                return (re.search(r'[\w/]*\w\.lean', c).group(0), cells[i + 1][0]) \
                    if len(refs) == 1 else None
        return None
    m = re.match(r'\s*[-*+]\s+' + _FILE + r'\s*(?:-|—|–|:)\s', block)
    return (re.search(r'[\w/]*\w\.lean', m.group(0)).group(0), m.end()) if m else None


def targets():
    """Tracked `.md` and corpus `.lean`. The `.py` half of the shared scope carries no such prose."""
    return [(p, rel) for p, rel in common.targets(is_vendored=is_vendored) if rel.endswith(('.md', '.lean'))]


# ------------------------------------------------------------------ controls
def _fixture():
    """The measured rows the historical sentences are about, so the controls need no built table."""
    P, PQ, T = ['propext'], ['propext', 'Quot.sound'], ['propext', CHOICE, 'Quot.sound']
    spec = {
        'Algebra.WheelFrac': {'instWheel': PQ, 'inf_ne_bot': PQ, 'cmAdd': T, 'cmMul': T},
        'Settheory.SetTheoryAFA': {'t_exec': [], 'cc1_derived': []},
        'Settheory.AczelConn': {'aczel_probe': P}, 'Multihomed.OntBridge': {'ont_probe': []},
        'Ordinal.SnapNucleusConstructive': {'no_snap_closure': P, 'no_snap_nucleus': P, 'idNucleus': P,
                                            'mathlib_ONote_order_not_antisymm': T},
        'Ordinal.ConstructiveOrdinals': {'exp_lt_term': P, 'omegaPow_no_fixedpoint': P, 'tower_NF': T},
        'Computability.Kleene': {'encodeCode_self': [], 'encode_self': T},
        'Order.Clean': {'clean_a': [], 'clean_b': P},
        'Order.Twin': {'A.twin': [], 'B.twin': T}, 'Order.Other': {'OpTerm.eval': PQ, 'S': T},
    }
    rows = {}
    for mod, decls in spec.items():
        for n, ax in decls.items():
            rows['ZeroParadox.' + n] = {'module': 'ZeroParadox.' + mod, 'axioms': ax, 'auto': False}
    rows['ZeroParadox.clean_a.eq_1'] = {'module': 'ZeroParadox.Order.Clean', 'axioms': T, 'auto': True}
    t = Table(rows).add_modules(())
    t.printed = lambda mod: {'instWheel', 'cmAdd', 'encodeCode_self'}
    return t


# ⚠ The first three are the shipped sentences VERBATIM (`AXSENT-1`): CLAIMS.md and README.md before
# 3046942f, ChoiceCannotBe.lean before 8f6fba86.
MUST_FIRE = [
    ('HISTORICAL: CLAIMS.md on WheelFrac', 'x.md',
     'In the other files the classical axioms come with analysis machinery, not through the fields. '
     'The ZP-J core file (SetTheoryAFA.lean) and AczelConn, OntBridge, and WheelFrac are '
     '`Classical.choice`-free. **SelfApp.lean is SPLIT**: its abstract results are choice-free.'),
    ('HISTORICAL: ChoiceCannotBe on SnapNucleus..', 'x.lean',
     '-- Home: `ZeroParadox/Ordinal/SnapNucleusConstructive.lean`.\n'
     '-- `no_snap_closure`: no idempotent endomap has the ε-numbers as its closed points.\n'
     '-- **READ THE OBSTRUCTION CORRECTLY — it is NOT about choice.** Every proof in that file is `[propext]`.\n'
     '-- What blocks the counterpart is EXPRESSIVE REACH.\n'),
    ('HISTORICAL: README L100 on Constructive..', 'README.md',
     '| ZP-N The Constructive Snap | [ConstructiveOrdinals.lean](ZeroParadox/Ordinal/ConstructiveOrdinals'
     '.lean), [ConstructiveOrdinals notes](ZeroParadox/Ordinal/ConstructiveOrdinals.md) | The constructive '
     'companion to ZP-L: the ε₀ snap from below on ordinal notations, choice-free (propext only). Locates '
     "ZP-L's classical dependency in Mathlib's order instance. |"),
    ('FILE: "this file" is its own module', 'ZeroParadox/Algebra/WheelFrac.lean',
     '/-! This file is choice-free. -/'),
    ('FILE: "no theorem in this file carries"', 'ZeroParadox/Algebra/WheelFrac.lean',
     '/-! No theorem in this file carries `Classical.choice`. -/'),
    ('FILE: said to carry choice, and none does', 'x.md', '`Clean.lean` carries `Classical.choice`.'),
    ('NAME: no axioms claimed, triple measured', 'x.md', '`encode_self` depends on no axioms.'),
    ('NAME: carries choice claimed, none measured', 'x.md',
     '`encodeCode_self` carries `Classical.choice`.'),
    ('NAME: second of a list, wrapped in Lean', 'x.lean', '-- `exp_lt_term` and `tower_NF` are\n-- `[propext]`.'),
    ('FILE: the title of a Lean file', 'ZeroParadox/Ordinal/ConstructiveOrdinals.lean',
     '/-!\n# ZP-N: the snap on ordinal notations (choice-free)\n-/'),
    ('FILE: triple throughout, and one is clean', 'x.md',
     'Footprint: `[propext, Classical.choice, Quot.sound]` throughout `Kleene.lean`.'),
    ('FILE: every declaration of the sibling', 'ZeroParadox/Algebra/WheelFrac.md',
     'Every declaration reports `[propext, Quot.sound]`.'),
    ('NAME: linked, then a comma', 'x.md', 'Proved ([`encode_self`](ZeroParadox/A.lean), axiom-free).'),
    ('NAME: its path, then a list', 'x.md', 'See `tower_NF` (`ZeroParadox/A.lean`, `[propext]`).'),
    ('NAME: list in parentheses', 'x.md', 'The ascent is `tower_NF` (`[propext]`).'),
]
MUST_SUPPRESS = [
    ('TRUE: the corrected CLAIMS.md sentence', 'x.md',
     'WheelFrac.lean is mixed: `instWheel` and `inf_ne_bot`, on the wheel of fractions, are '
     '`[propext, Quot.sound]`, while `cmAdd` and `cmMul`, on `Option ℚ`, carry `Classical.choice`.'),
    ('TRUE: the corrected README sentence', 'x.md',
     '`exp_lt_term` and `omegaPow_no_fixedpoint` are `[propext]` and `tower_NF` carries `Classical.choice`.'),
    ('TRUE: a clean file; the choice is generated', 'x.md', '`Clean.lean` is choice-free.'),
    ('TRUE: a list bounds a file from above', 'x.md', 'Every proof in `Clean.lean` is `[propext]`.'),
    ('TRUE: at most', 'x.md', '`clean_a` is at most `[propext]`.'),
    ('NEGATED: not choice-free', 'x.md', '`WheelFrac.lean` is not choice-free.'),
    ('NEGATED: neither nor', 'x.md', 'Neither `cmAdd` nor `cmMul` is choice-free.'),
    ('NEGATED: not every proof', 'x.md', 'Not every proof in `WheelFrac.lean` is `[propext]`.'),
    ('HISTORICAL: an earlier version said', 'x.md',
     'An earlier version said that `WheelFrac.lean` is choice-free.'),
    ('HISTORICAL: was', 'x.md', 'Until November `WheelFrac.lean` was choice-free.'),
    ('QUOTED', 'x.md', 'The sentence "`WheelFrac.lean` is choice-free" is the example here.'),
    ('CONDITIONAL', 'x.md', 'If `cmAdd` is choice-free, the operations can move.'),
    ('EXCEPTION', 'x.md', '`WheelFrac.lean` is choice-free except for the two operations.'),
    ('PART of a file', 'x.md', 'The rest of `WheelFrac.lean` is choice-free.'),
    ('a file beside a name is not the subject', 'x.md',
     '`instWheel` (WheelFrac.lean) and `clean_b` (Clean.lean) are choice-free.'),
    ('AMBIGUOUS: two constants, two footprints', 'ZeroParadox/Order/Twin.md', '`twin` depends on no axioms.'),
    ("Mathlib's `eval` beside another file's", 'x.md', '`eval` is axiom-free.'),
    ('a bare name listed after a foreign one', 'x.md', '`WithTop.instX` and `encodeCode_self` carry `Classical.choice`.'),
    ('a symbol that is also a constant', 'x.md', 'For a submonoid `S` (`[propext]`), it holds.'),
    ('"the Lean file" is the sibling, not Wheel', 'ZeroParadox/Order/Clean.md',
     'Compare `WheelFrac.lean`. Every theorem in the Lean file reports `[propext]` or cleaner.'),
    ('a described theorem is not the file', 'x.md', '- `WheelFrac.lean` - The recursion theorem, choice-free'),
    ('"every result" is what the file prints', 'ZeroParadox/Computability/Kleene.lean',
     '-- Every result depends on no axioms.'),
    ('code in a Lean file is not prose', 'x.lean', 'def s := "`encode_self` depends on no axioms."'),
]
# (label, rel, text, reason): silence is not enough, the site must arrive on the not-judged list.
MUST_LIST = [
    ('unattached footprint is listed', 'x.md', 'The ascent is choice-free.', 'no subject attached'),
    ('unknown name is listed', 'x.md', '`Nat.foo_bar` depends on no axioms.', 'name not in the table'),
    ('ambiguous name is listed', 'ZeroParadox/Order/Twin.md', '`twin` depends on no axioms.', 'name is ambiguous'),
    ('a name without its namespace is listed', 'x.md', '`eval` is axiom-free.', 'name needs its namespace'),
    ('historical claim is listed', 'x.md', 'Earlier, `cmAdd` is choice-free.', 'historical'),
]


def selftest():
    t = _fixture()

    def fired(case):
        return any(j[4] for j in scan_text(case[1], case[0], t)[0])

    bad = common.run_controls([
        ('MUST FIRE', [(l, (r, s)) for l, r, s in MUST_FIRE], fired, True, 'MISSED'),
        ('MUST SUPPRESS', [(l, (r, s)) for l, r, s in MUST_SUPPRESS], fired, False, 'FALSE POSITIVE'),
        ('MUST BE LISTED AS NOT JUDGED', [(l, (r, s, why)) for l, r, s, why in MUST_LIST],
         lambda c: c[2] in {u[1] for u in scan_text(c[1], c[0], t)[1]}, True, 'SILENT'),
    ], width=46)

    rows = []
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / 'footprints.json'
        rows.append(('no table is TABLE MISSING', footprints.read_table(f)[::2] == (footprints.TABLE_MISSING, None)))
        good = {'declarations': {}, 'row_count': 0, 'modules': footprints.modules(), 'built': 'x',
                'sources': footprints.source_digests()}

        def status(**over):
            f.write_text(json.dumps(dict(good, **over)), encoding='utf-8')
            return footprints.read_table(f)[0]
        rows.append(('a current table is TABLE OK', status() == footprints.TABLE_OK))
        moved = dict(good['sources'], **{good['modules'][0]: 'moved'})
        rows.append(('one changed source is TABLE STALE', status(sources=moved) == footprints.TABLE_STALE))
        rows.append(('a cut table is TABLE UNREADABLE', status(row_count=9) == footprints.TABLE_UNREADABLE))
        rows.append(('missing or stale exits 3, --block or not',
                     {main_with(f, a) for a in ([], ['--block'])} == {EXIT_NOT_MEASURED}))
        same = [footprints.split_lean(s)[0].split() for s in
                ('def a := 1 -- x\n', '/- /- n -/ y -/ def a := 1\n')]
        rows.append(('a comment edit does not move the digest', same[0] == same[1]))
    print('TABLE STATES')
    for label, ok in rows:
        print('  %-46s %s' % (label, 'ok' if ok else '*** WRONG ***'))
        bad += 0 if ok else 1
    print('\nselftest: %s (%d controls)' % ('PASS' if not bad else 'FAIL', len(MUST_FIRE)
                                            + len(MUST_SUPPRESS) + len(MUST_LIST) + len(rows)))
    return 1 if bad else 0


# ------------------------------------------------------------------ the run
def main_with(cache, argv):
    """`main`, on a given table and without its output. For the controls."""
    real, sys.stdout = sys.stdout, io.StringIO()
    try:
        return main(argv, cache)
    finally:
        sys.stdout = real


def main(argv, cache=None):
    if '--selftest' in argv:
        return selftest()
    status, detail, raw = footprints.read_table(cache)
    print('axiom sentences: %s -- %s' % (status, detail))
    if status != footprints.TABLE_OK:
        print('axiom sentences: NOT MEASURED -- no sentence was compared. This is not a pass.')
        return EXIT_NOT_MEASURED
    table = Table(raw['declarations']).add_modules(raw['modules'])
    judged, unjudged, files = [], [], 0
    for p, rel in targets():
        files += 1
        j, u = scan_text(io.open(p, encoding='utf-8').read(), rel, table)
        judged += [(rel,) + x for x in j]
        unjudged += [(rel,) + x for x in u]
    false = [j for j in judged if j[5]]
    fam = Counter(j[2] for j in judged)
    print('  %d file(s) scanned; %d claim(s) compared (%d FILE, %d NAME); %d contradicted; %d NOT JUDGED'
          % (files, len(judged), fam['FILE'], fam['NAME'], len(false), len(unjudged)))
    for rel, line, family, subject, claim, evidence, sent in false:
        print('  CONTRADICTED  %s:%d  [%s] %s: claimed %s' % (rel, line, family, subject, show(claim)))
        for e in evidence[:4]:
            print('      measured  %s' % e)
        if len(evidence) > 4:
            print('      measured  ... and %d more' % (len(evidence) - 4))
        print('      sentence  %s' % sent[:300])
    print('  not judged (these are NOT passes; the full list is `%s --not-judged`):' % SELF)
    for why, n in Counter(u[2] for u in unjudged).most_common():
        print('    %5d  %s' % (n, why))
    if '--not-judged' in argv:
        want = argv[argv.index('--not-judged') + 1:][:1]
        for rel, line, why, sent in (u for u in unjudged if not want or want[0] in u[2]):
            print('  NOT JUDGED  %s:%d  [%s]  %s' % (rel, line, why, sent[:200]))
    return 1 if false and '--block' in argv else 0


if __name__ == '__main__':
    common.utf8_stdout()
    sys.exit(main(sys.argv[1:]))
