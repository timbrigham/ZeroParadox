"""The build-side prior-art search: which outside repositories to query, and is the search finished?

  repos            every outside repository the corpus cites, joined with the known-adjacent table in
                   `tools/process/prior-art.md` section 2-CS. DERIVED on each run: citing a repository
                   puts it on the list.
  queries TERM...  the same list packed into GitHub code-search queries, several `repo:` qualifiers each.
  check NOTE.md    reads the note's `| claim | rung | status | evidence |` table. Exit 1 when a required
                   rung is missing, NOT RUN, or has no evidence for some claim. Exit 3 when there is no table.
  page             the same list as a Markdown page: each project, what it overlaps on, where we cite it.
  selftest         controls.

A backticked `owner/name` with no link and no commit is POSSIBLE: printed apart and queried too, since
GitHub ignores a `repo:` that does not exist (measured 2026-12-22).

CANNOT SEE: a repository named only in prose, with no backticks, link or commit; whether a search was a good one. Exit 0 from `check` says every rung was answered. It never
says nothing exists. Code search reads each default branch now, not the commit we cited, and it skips
large files: `metamath/set.mm` returns nothing for a theorem it contains, so that rung is a download.
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common                              # noqa: E402

DOC = common.REPO / 'tools' / 'process' / 'prior-art.md'
MANIFEST = common.REPO / 'lake-manifest.json'
MATHLIB = common.REPO / '.lake' / 'packages' / 'mathlib' / 'Mathlib'
EXIT_NOT_MEASURED = 3
QUERY_MAX = 250

_O = r'[A-Za-z0-9][A-Za-z0-9-]*'
_R = r'[A-Za-z0-9_.-]*[A-Za-z0-9_-]'
LINK = re.compile(r'github\.com/(' + _O + '/' + _R + ')')
AT = re.compile(r'(?<![\w./-])(' + _O + '/' + _R + r')@[0-9a-f]{7,40}\b')
NEAR = re.compile(r'`(' + _O + '/' + _R + r')`[^|`]{0,30}?\b(?:at|commit)\b[^|`]{0,12}`?[0-9a-f]{7,40}\b')
BARE = re.compile(r'(?<![\w./`-])(' + _O + '/' + _R + r'),?\s+(?:--\s+)?(?:at|commit)\s+(?:--\s+)?(?:commit\s+)?`?[0-9a-f]{7,40}\b')
TICKED = re.compile(r'`(' + _O + '/' + _R + r')`')
OVERLAP = re.compile(r'^\s*\|\s*`(' + _O + '/' + _R + r')`\s*\|([^|]*)\|(.*)\|[^|]*\|\s*$', re.M)
ROW = re.compile(r'^\s*\|\s*`(' + _O + '/' + _R + r')`\s*\|', re.M)
NOT_REPO_OWNERS = {'timbrigham', 'sponsors', 'copilot'}
FILE_SUFFIX = re.compile(r'\.(?:lean|md|py|v|lagda|agda|thy|json|yml|pdf|txt|tex|yaml|c)$', re.I)

RUNGS = ('corpus', 'mathlib', 'field', 'papers', 'code-search', 'known-repos', 'metamath',
         'theoremsearch', 'theoremsearch-formal', 'reservoir', 'web')
DONE = {'FOUND', 'NULL', 'N/A', 'WAIVED'}


def is_path(name):
    """A file, a fraction, or a folder of ours or Mathlib's (`Logic/Diagonal`)."""
    owner = name.split('/')[0]
    return (bool(FILE_SUFFIX.search(name)) or len(owner) < 2 or owner.isdigit() or owner == 'Mathlib'
            or any((d / owner).exists() for d in (common.REPO, common.SRC, MATHLIB)))


def cited(texts):
    """{lower: (name, {files})} for repositories, and the same for POSSIBLE ones."""
    sure, maybe = {}, {}
    for rel, text in texts:
        for rx in (LINK, AT, NEAR, BARE):
            for m in rx.finditer(text):
                name = re.sub(r'\.git$', '', m.group(1))
                if name.split('/')[0].lower() in NOT_REPO_OWNERS or (rx is not LINK and is_path(name)):
                    continue
                sure.setdefault(name.lower(), (name, set()))[1].add(rel)
        for m in TICKED.finditer(text):
            name = m.group(1)
            if name.split('/')[0].lower() not in NOT_REPO_OWNERS and not is_path(name):
                maybe.setdefault(name.lower(), (name, set()))[1].add(rel)
    return sure, {k: v for k, v in maybe.items() if k not in sure}


def table(doc_text):
    return {m.group(1).lower(): (m.group(1), {'prior-art.md'}) for m in ROW.finditer(doc_text)}


def page(both, doc_text):
    about = {m.group(1).lower(): (m.group(2).strip(), re.sub(r',? ?\d{4}-\d\d-\d\d', '', m.group(3)).strip())
             for m in OVERLAP.finditer(doc_text)}
    out = ['# Related projects', '',
           'Other public repositories that this project cites or has compared its results with. A listing',
           'credits the project and points to where we discuss it; it is not a claim that the two agree, or that',
           'its proofs were checked here. The list is incomplete, and corrections are welcome.', '',
           '| project | overlaps on | cited in |', '|---|---|---|']
    for k in sorted(both):
        name, where = both[k]
        lang, topic = about.get(k, ('', ''))
        cites = ', '.join('[%s](%s)' % (w.rsplit('/', 1)[-1], w) for w in sorted(where) if w != 'prior-art.md')
        out.append('| [%s](https://github.com/%s) | %s | %s |' % (
            name, name, (lang + ': ' + topic) if topic else '', cites))
    return '\n'.join(out) + '\n'


def dependencies(manifest_text):
    pk = json.loads(manifest_text)['packages']
    return {re.sub(r'\.git$', '', m.group(1)).lower() for p in pk
            for m in [LINK.search(p.get('url') or '')] if m}


def join(listed, sure, deps, texts):
    """Table rows and cited repositories, each with every file that names it in any form."""
    out = {}
    for k, (name, where) in {**listed, **sure}.items():
        if k not in deps:
            rx = re.compile(r'(?<![\w-])' + re.escape(name) + r'(?![\w-])', re.I)
            out[k] = (name, where | {rel for rel, text in texts if rx.search(text)})
    return out


def load():
    files = sorted(common.REPO.glob('*.md')) + sorted(p for e in ('md', 'lean') for p in common.SRC.rglob('*.' + e))
    texts = [(p.relative_to(common.REPO).as_posix(), p.read_text(encoding='utf-8')) for p in files]
    listed = table(DOC.read_text(encoding='utf-8'))
    deps = dependencies(MANIFEST.read_text(encoding='utf-8'))
    sure, maybe = cited(texts)
    if not texts or not sure or not listed or not deps:
        print('NOT MEASURED: %d files, %d cited, %d table rows, %d dependencies; none of these may be 0'
              % (len(texts), len(sure), len(listed), len(deps)))
        sys.exit(EXIT_NOT_MEASURED)
    both = join(listed, sure, deps, texts)
    maybe = {k: v for k, v in maybe.items() if k not in both and k not in deps}
    return len(texts), both, maybe, listed, deps


def pack(names, term):
    out, cur = [], term
    for n in names:
        q = ' repo:' + n
        if len(cur) + len(q) > QUERY_MAX and cur != term:
            out.append(cur)
            cur = term
        cur += q
    return out + [cur] if cur != term else out


def judge(text):
    """(claims, problems, notes). claims is None when there is no table."""
    rows, inside = [], False
    for line in text.splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')] if line.strip().startswith('|') else []
        if [c.lower() for c in cells[:4]] == ['claim', 'rung', 'status', 'evidence']:
            inside = True
        elif inside and not cells:
            inside = False
        elif inside and not set(''.join(cells)) <= set('-: '):
            rows.append(cells)
    if not rows:
        return None, [], []
    problems, notes, seen = [], [], {}
    for c in rows:
        if len(c) != 4:
            problems.append('row has %d cells, not 4: %s' % (len(c), ' | '.join(c)[:80]))
            continue
        claim, rung, status, evidence = c[0], c[1].lower().strip('`'), c[2].upper(), c[3]
        got = seen.setdefault(claim, set())
        if rung not in RUNGS:
            problems.append('%s: unknown rung %r' % (claim, rung))
        elif status not in DONE:
            problems.append('%s: %s is %s' % (claim, rung, status or 'blank'))
        elif not evidence:
            problems.append('%s: %s says %s with no evidence' % (claim, rung, status))
        elif status in ('WAIVED', 'N/A'):
            notes.append('%s: %s %s: %s' % (claim, rung, status, evidence))
        got.add(rung)
    for claim, got in seen.items():
        problems += ['%s: %s has no row' % (claim, r) for r in RUNGS if r not in got]
    return len(seen), problems, notes


def selftest():
    full = '| claim | rung | status | evidence |\n|---|---|---|---|\n' + ''.join(
        '| 1 | %s | NULL | q |\n' % r for r in RUNGS)
    s, m = cited([('a.md', 'see github.com/foo/bar.git, baz/qux@0123abc, `rob/ords` at commit f2bc5edd, '
                           '`some/thing`, `1/2` and `Logic/Diagonal.lean`, github.com/timbrigham/ZeroParadox.')])
    packed = pack(['o%d/%s' % (i, 'r' * 40) for i in range(12)], 'term')
    tests = [
        ('link, @commit and near-commit forms are found', set(s) == {'foo/bar', 'baz/qux', 'rob/ords'}),
        ('a bare name is POSSIBLE; a fraction and a file are neither', set(m) == {'some/thing'}),
        ('a table row is read', set(table('   | `x/y` | Lean | z | d |')) == {'x/y'}),
        ('the page has the project, its topic and its citation, and no date', page(
            {'x/y': ('x/y', {'A/b.md', 'prior-art.md'})}, '| `x/y` | Lean | trees (`T`, 2026-12-22) | 2026-12-22 |\n'
        ).endswith('| [x/y](https://github.com/x/y) | Lean: trees (`T`) | [b.md](A/b.md) |\n')),
        ('a plain name with a commit is found, across a line break and a comment marker', set(cited([
            ('a.md', 'digi/Con at\n  `ac9f5938def`, foo/bar at commit 95a47fa9'),
            ('b.lean', '-- baz/qux at\n-- 0123abcd')])[0]) == {'digi/con', 'foo/bar', 'baz/qux'}),
        ('a listed project gets every file naming it, and not a longer name', join(
            {'x/y': ('x/y', {'t'})}, {}, set(), [('a', 'see x/y.'), ('b', 'see x/y-2')])['x/y'][1] == {'t', 'a'}),
        ('packing loses no repository', sum(q.count(' repo:') for q in packed) == 12),
        ('packing respects the length', max(map(len, packed)) <= QUERY_MAX),
        ('a full table passes', judge(full)[:2] == (1, [])),
        ('NOT RUN fails', len(judge(full.replace('| web | NULL', '| web | NOT RUN'))[1]) == 1),
        ('a missing rung fails', len(judge(full.replace('| 1 | web | NULL | q |\n', ''))[1]) == 1),
        ('empty evidence fails', len(judge(full.replace('| web | NULL | q |', '| web | NULL |  |'))[1]) == 1),
        ('a second claim with one row fails', len(judge(full + '| 2 | web | NULL | q |\n')[1]) == len(RUNGS) - 1),
        ('a waiver passes and is printed', len(judge(full.replace('| web | NULL', '| web | WAIVED'))[2]) == 1),
        ('no table is None, not a pass', judge('prose only')[0] is None),
    ]
    for name, ok in tests:
        print('  %s  %s' % ('ok  ' if ok else 'FAIL', name))
    bad = sum(not ok for _, ok in tests)
    print('%d controls, %d failed' % (len(tests), bad))
    return 1 if bad else 0


def main(argv):
    common.utf8_stdout()
    cmd = argv[0] if argv else ''
    if cmd == 'selftest':
        return selftest()
    if cmd == 'check' and len(argv) == 2:
        path = Path(argv[1])
        if not path.is_file():
            print('NOT MEASURED: no such file: %s' % path)
            return EXIT_NOT_MEASURED
        claims, problems, notes = judge(path.read_text(encoding='utf-8'))
        if claims is None:
            print('NOT MEASURED: no `| claim | rung | status | evidence |` table in %s' % path)
            return EXIT_NOT_MEASURED
        for n in notes:
            print('  note  ' + n)
        for p in problems:
            print('  OPEN  ' + p)
        print('%d claims, %d rungs each, %d open. %s' % (claims, len(RUNGS), len(problems),
              'Do not build yet.' if problems else 'Every rung answered; a null is still uninformative.'))
        return 1 if problems else 0
    if cmd == 'page':
        print(page(load()[1], DOC.read_text(encoding='utf-8')), end='')
        return 0
    if cmd == 'repos' or (cmd == 'queries' and len(argv) > 1):
        n, both, maybe, listed, deps = load()
        names = [v[0] for _, v in sorted({**both, **maybe}.items())]
        if cmd == 'queries':
            for q in pack(names, ' '.join(argv[1:])):
                print(q)
            print('# %d repositories. Read incomplete_results on each; a null is uninformative.' % len(names))
            return 0
        for k in sorted(both):
            name, where = both[k]
            print('  %-52s %s' % (name, ', '.join(sorted(where))))
        for k in sorted(maybe):
            print('  POSSIBLE %-43s %s' % (maybe[k][0], ', '.join(sorted(maybe[k][1]))))
        print('%d files read. %d repositories to search: %d in the table, %d only from citations. '
              '%d possible, queried too. %d pinned dependencies left out.'
              % (n, len(both), len(set(listed) & set(both)), len(set(both) - set(listed)), len(maybe), len(deps)))
        return 0
    print(__doc__)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
