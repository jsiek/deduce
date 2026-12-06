"""One web page per Reference entry, the A-Z index, and llms.txt (#1400).

``Reference.md`` stays the single file people edit. Each ``##`` heading
carries a stable id, as in ``## Suffices (Proof Statement) {#suffices}``;
the id names the entry's page, ``pages/ref/suffices.html``, so renaming
a heading's title keeps its page and every link to it. Error messages
link to entries by these ids (``doc_entry`` on AST classes, rendered by
``error.doc_url``).

The A-Z index (``pages/ref/index.html``) lists every Reference entry
and every public name in the standard library, so a student can look up
any name without knowing whether it is part of the language or the
library. It is generated, so a new stdlib name appears without anyone
editing it.
"""

from __future__ import annotations

from dataclasses import dataclass
from html import escape, unescape
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from error import DOCS_BASE  # noqa: E402

REFERENCE_MD = REPO_ROOT / 'gh_pages' / 'doc' / 'Reference.md'
REF_DIR = REPO_ROOT / 'gh_pages' / 'pages' / 'ref'
LIB_DIR = REPO_ROOT / 'lib'

HEADING_RE = re.compile(r'^## (.*?) \{#([a-z0-9-]+)\}\s*$')
H2_RE = re.compile(r'<h2 id="([^"]+)">(.*?)</h2>')
TAG_RE = re.compile(r'<[^>]+>')

# Ids of entries that were renamed, merged, or deleted, mapped to the
# entry that now covers them. Each gets a page that redirects there, so
# links in old error output and in old AI answers keep working.
ALIASES: dict[str, str] = {}

# The kind of an entry, read from its title's parenthetical.
KINDS = {
    'Proof': 'proof', 'Proof Statement': 'proof', 'Statement': 'statement',
    'Term': 'term', 'Type': 'type', 'Formula': 'formula',
    'Visibility': 'visibility',
}

# Words for operator symbols, because search handles bare Unicode
# symbols poorly. ASCII spellings come from the precedence table.
SYMBOL_WORDS = {
    '+': 'plus, add', '-': 'minus, subtract', '*': 'times, multiply',
    '/': 'divide, division', '%': 'modulo, remainder', '^': 'power, exponent',
    '∸': 'monus, truncated subtraction', '⊝': 'monus on integers',
    '++': 'append, concatenate', '∪': 'union', '∩': 'intersection',
    '⨄': 'multiset sum', '∘': 'compose, composition',
    '<': 'less than', '>': 'greater than', '≤': 'less than or equal',
    '≥': 'greater than or equal', '⊆': 'subset or equal', '∈': 'in, member',
    '≲': 'big-O, asymptotically at most', '≈': 'big-Theta, asymptotically equal',
    '≅': 'congruent', '∼': 'similar', '∥': 'parallel', '⊥': 'perpendicular',
    '=': 'equal', '≠': 'not equal', '∣': 'divides',
}


@dataclass(frozen=True)
class Entry:
    id: str
    title: str  # the heading's Markdown text

    @property
    def plain_title(self) -> str:
        return self.title.replace('`', '')

    @property
    def kind(self) -> str:
        m = re.search(r'\(([^)]*)\)\s*$', self.title)
        return KINDS.get(m.group(1), '') if m else ''


def reference_entries(text: str | None = None) -> list[Entry]:
    """The ``##`` entries of Reference.md, in file order."""
    if text is None:
        text = REFERENCE_MD.read_text(encoding='utf-8')
    entries = []
    in_fence = False
    for line in text.splitlines():
        if line.startswith('```'):
            in_fence = not in_fence
        elif not in_fence and (m := HEADING_RE.match(line)):
            entries.append(Entry(m.group(2), m.group(1)))
    return entries


def entry_syntax(text: str) -> dict[str, list[str]]:
    """Map each entry id to the quoted tokens of its deduce-grammar
    blocks, such as ``∸`` and ``.-.`` for monus."""
    tokens: dict[str, list[str]] = {}
    current = None
    in_grammar = False
    for line in text.splitlines():
        if (m := HEADING_RE.match(line)):
            current = m.group(2)
        elif line.startswith('```'):
            in_grammar = not in_grammar and 'deduce-grammar' in line
        elif in_grammar and current is not None:
            for tok in re.findall(r'"([^"]+)"', line):
                if tok not in tokens.setdefault(current, []):
                    tokens[current].append(tok)
    return tokens


def ascii_aliases(text: str) -> dict[str, list[str]]:
    """Map a symbol to its ASCII spellings, from the precedence table's
    ```X` (also `Y`)`` cells."""
    aliases: dict[str, list[str]] = {}
    for m in re.finditer(r'`([^`]+)` \(also ((?:`[^`]+`(?:, )?)+)\)', text):
        aliases[m.group(1)] = re.findall(r'`([^`]+)`', m.group(2))
    return aliases


# --- the page for each entry --------------------------------------------

def plain_text(html: str) -> str:
    text = unescape(TAG_RE.sub('', html))
    return re.sub(r'\s+', ' ', text).strip()


def summary(section_html: str, limit: int = 160) -> str:
    """The entry's first sentence-like paragraph, cut to a
    meta-description length. A lead-in such as "A proof of the form" is
    joined with the form's first line and the paragraph after it."""
    text = ''
    for p, li, code in re.findall(
            r'<p>(.*?)</p>|<li>(.*?)</li>|<div class="code-wrapper[^"]*"><code[^>]*>(.*?)</code></div>',
            section_html, re.S):
        if li and text:
            p = li
        if code and text:
            text += ' ' + plain_text(code.split('<br>')[0]) + (' …' if '<br>' in code else '')
            continue
        starts_sentence = p[:1].isupper() or p.startswith('<code')
        p = plain_text(p)
        if p == 'Example:' or not p or (not text and not starts_sentence):
            continue
        text = f'{text} {p}'.strip()
        if not text.endswith((':', 'form', 'formula', 'so long as', ',', ' and')) and len(text.split()) >= 6:
            break
    if len(text) > limit:
        text = text[:limit].rsplit(' ', 1)[0] + '…'
    return text


def relink(section_html: str, ids: set[str]) -> str:
    """Make the links of a section of reference.html work from
    pages/ref/<id>.html."""
    own = set(re.findall(r' id="([^"]+)"', section_html))

    def fix(m: re.Match[str]) -> str:
        attr, url = m.group(1), m.group(2)
        if url.startswith('#') and url[1:] not in own:
            anchor = url[1:]
            url = f'{anchor}.html' if anchor in ids else f'../reference.html{url}'
        elif url.startswith('./'):
            url = '../' + url[2:]
        elif url.startswith('../'):
            url = '../' + url
        return f'{attr}="{url}"'
    return re.sub(r'(href|src)="([^"]*)"', fix, section_html)


def split_sections(html: str) -> dict[str, str]:
    """Split reference.html's body at its ``<h2>`` headings."""
    starts = [m.start() for m in H2_RE.finditer(html)] + [len(html)]
    return {H2_RE.match(html, a).group(1): html[a:b]  # type: ignore[union-attr]
            for a, b in zip(starts, starts[1:])}


def keep_old_anchors(html: str) -> str:
    """Keep each entry's old title-derived anchor on reference.html (such
    as ``#suffices-proof-statement``), so links made before the entries
    had ids still land on them."""
    from markdown.extensions.toc import slugify

    def anchor(m: re.Match[str]) -> str:
        old = slugify(plain_text(m.group(2)), '-')
        return (f'<span id="{old}"></span>' if old != m.group(1) else '') + m.group(0)
    return H2_RE.sub(anchor, html)


def write_entry_pages(html: str, prelude, conclusion) -> list[tuple[Entry, str]]:
    """Write pages/ref/<id>.html for each entry of the converted
    Reference. Returns each entry with its one-line summary."""
    REF_DIR.mkdir(parents=True, exist_ok=True)
    for old in REF_DIR.glob('*.html'):
        old.unlink()
    entries = reference_entries()
    ids = {e.id for e in entries}
    sections = split_sections(html)
    summaries = []
    for e in entries:
        section = sections[e.id]
        desc = summary(section)
        summaries.append((e, desc))
        facts = [f'Kind: {e.kind}'] if e.kind else []
        if (m := re.search(r'defined in <code[^>]*>(\w+)\.pf</code>', section, re.I)):
            facts.append(f'Defined in: <a href="../stdlib/{m.group(1)}.pf.html">'
                         f'<code>{m.group(1)}.pf</code></a>')
        heading, rest = relink(section, ids).split('</h2>', 1)
        body = (
            '<p class="entry-nav"><a href="index.html">A–Z index</a> · '
            f'<a href="../reference.html#{e.id}">Full reference manual</a></p>\n'
            + heading + '</h2>\n'
            + (f'<p class="entry-facts">{" · ".join(facts)}</p>' if facts else '')
            + rest
        )
        page = prelude(f'{e.plain_title} — Deduce', desc or e.plain_title,
                       f'{DOCS_BASE}ref/{e.id}.html', '../..', 'md reference')
        (REF_DIR / f'{e.id}.html').write_text(page + body + conclusion('../..'),
                                              encoding='utf-8')
    for old, new in ALIASES.items():
        (REF_DIR / f'{old}.html').write_text(
            f'<!DOCTYPE html><meta charset="utf-8"><title>Moved</title>'
            f'<meta http-equiv="refresh" content="0; url={new}.html">'
            f'<link rel="canonical" href="{new}.html">'
            f'<a href="{new}.html">Moved here</a>\n', encoding='utf-8')
    return summaries


# --- the standard library's public names ---------------------------------

@dataclass(frozen=True)
class LibName:
    name: str      # as written in source: `length`, `++`
    anchor: str    # the anchor lib_generate.py gives it
    kind: str
    file: str      # `List`, for lib/List.pf
    doc: str       # the comment above the definition


def doc_comment(lines: list[str], line: int) -> str:
    """The ``//`` comment lines directly above line ``line`` (1-based)."""
    doc: list[str] = []
    i = line - 2
    while i >= 0 and lines[i].lstrip().startswith('//'):
        doc.insert(0, lines[i].lstrip()[2:].strip())
        i -= 1
    return ' '.join(doc)


def stdlib_names() -> list[LibName]:
    import rec_desc_parser
    from abstract_syntax import (ConceptDecl, Define, GenRecFun, Postulate,
                                 PostulateFun, PostulateType, RecFun, Theorem,
                                 TypeAlias, Union)
    from abstract_syntax.core import is_operator_name
    kinds = [(Theorem, 'theorem'), (Union, 'type'), (TypeAlias, 'type'),
             (PostulateType, 'type'), (ConceptDecl, 'concept'),
             (Postulate, 'axiom'), (RecFun, 'function'), (GenRecFun, 'function'),
             (PostulateFun, 'function'), (Define, 'definition')]
    rec_desc_parser.set_deduce_directory(str(REPO_ROOT))
    rec_desc_parser.init_parser()
    names = []
    for path in sorted(LIB_DIR.glob('*.pf')):
        text = path.read_text(encoding='utf-8')
        lines = text.splitlines()
        for stmt in rec_desc_parser.parse(text):
            kind = next((k for cls, k in kinds if isinstance(stmt, cls)), None)
            if kind is None or getattr(stmt, 'visibility', '') == 'private' \
               or getattr(stmt, 'isLemma', False):
                continue
            name = stmt.name
            anchor = 'operator' + name if is_operator_name(name) else name
            names.append(LibName(name, anchor, kind, path.stem,
                                 doc_comment(lines, stmt.location.line)))
            if isinstance(stmt, Union):
                names.extend(LibName(c.name, stmt.name, f'constructor of {stmt.name}',
                                     path.stem, '')
                             for c in stmt.alternatives)
    return names


# --- the A-Z index -----------------------------------------------------------

def code_spans(text: str) -> str:
    return re.sub(r'`([^`]+)`', r'<code>\1</code>', escape(text))


def sort_key(label: str) -> tuple[int, str]:
    return (0 if label[:1].isalpha() else 1, label.lower())


def write_index(summaries: list[tuple[Entry, str]], prelude, conclusion) -> None:
    text = REFERENCE_MD.read_text(encoding='utf-8')
    syntax = entry_syntax(text)
    aliases = ascii_aliases(text)
    rows: list[tuple[str, str]] = []  # (sort label, <li> html)
    for e, desc in summaries:
        toks = syntax.get(e.id, [])
        extra = ' '.join(f'<code>{escape(t)}</code>' for t in toks
                         if not t.isalpha() or t.lower() not in e.plain_title.lower())
        kind = e.kind or 'language'
        rows.append((e.plain_title, (
            f'<li><a href="{e.id}.html">{escape(e.plain_title)}</a>'
            f' <span class="az-kind">{kind}</span>'
            + (f' <span class="az-syntax">{extra}</span>' if extra else '')
            + (f' — {escape(desc)}' if desc else '') + '</li>')))
    grouped: dict[str, list[LibName]] = {}
    for n in stdlib_names():
        grouped.setdefault(n.name, []).append(n)
    for name, defs in grouped.items():
        words = ', '.join([*aliases.get(name, []), *SYMBOL_WORDS.get(name, '').split(', ')])
        words = words.strip(', ')
        # One line per file that defines the name, with that file's doc
        # comment, since `+` on UInt and `+` on cost functions differ.
        files: dict[str, LibName] = {}
        for d in defs:
            if d.file not in files or (d.doc and not files[d.file].doc):
                files[d.file] = d
        places = [f'<a href="../stdlib/{d.file}.pf.html#{escape(d.anchor)}">{d.file}</a>'
                  + (f' — {code_spans(d.doc)}' if d.doc else '') for d in files.values()]
        kinds = ', '.join(dict.fromkeys(d.kind for d in defs))
        rows.append((name, (
            f'<li><code>{escape(name)}</code>'
            + (f' ({escape(words)})' if words else '')
            + f' <span class="az-kind">{escape(kinds)} in</span> '
            + (places[0] if len(places) == 1 else
               '<ul>' + ''.join(f'<li>{p}</li>' for p in places) + '</ul>')
            + '</li>')))
    rows.sort(key=lambda r: sort_key(r[0]))
    sections: dict[str, list[str]] = {}
    for label, li in rows:
        letter = label[0].upper() if label[:1].isalpha() else 'Symbols'
        sections.setdefault(letter, []).append(li)
    jump = ' '.join(f'<a href="#az-{k}">{k}</a>' for k in sections)
    body = [
        '<h1>Deduce A–Z</h1>',
        '<p>Every feature of the Deduce language and every public name in '
        'its standard library, in alphabetical order. Language entries link to '
        'their page in the <a href="../reference.html">Reference Manual</a>; '
        'library names link to their definition in the '
        '<a href="../stdlib.html">standard library</a>.</p>',
        f'<p class="az-jump">{jump}</p>',
    ]
    for letter, items in sections.items():
        body.append(f'<h2 id="az-{letter}">{letter}</h2>\n<ul class="az">')
        body.extend(items)
        body.append('</ul>')
    page = prelude('Deduce A–Z: language and standard library index',
                   'Every Deduce language feature and standard-library name, '
                   'from A to Z.', f'{DOCS_BASE}ref/index.html', '../..', 'md reference')
    (REF_DIR / 'index.html').write_text(page + '\n'.join(body) + conclusion('../..'),
                                        encoding='utf-8')


def write_llms_txt(summaries: list[tuple[Entry, str]], guides: list[tuple[str, str, str]]) -> None:
    """Write /llms.txt: the site for AI agents, one line per page."""
    lines = [
        '# Deduce', '',
        '> Deduce is a proof checker and small functional language for '
        'teaching logic. Each Reference entry below is its own page.', '',
        '## Guides', '',
        *(f'- [{t}]({DOCS_BASE}{page}.html): {d}' for page, t, d in guides),
        '', '## Reference', '',
        f'- [Deduce A–Z]({DOCS_BASE}ref/index.html): every language feature '
        'and standard-library name, in alphabetical order',
        *(f'- [{e.plain_title}]({DOCS_BASE}ref/{e.id}.html)' + (f': {d}' if d else '')
          for e, d in summaries),
    ]
    (REPO_ROOT / 'gh_pages' / 'llms.txt').write_text('\n'.join(lines) + '\n',
                                                     encoding='utf-8')
