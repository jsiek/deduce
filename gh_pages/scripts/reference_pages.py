"""The Deduce Reference on the web (#1400): one page per entry, the
front page, and llms.txt.

``Reference.md`` is the file people edit, but it is not a web page of
its own. Each ``##`` heading carries a stable id, as in
``## Suffices (Proof Statement) {#suffices}``; the id names the entry's
page, ``pages/ref/suffices.html``, so renaming a heading's title keeps
its page and every link to it. Error messages link to entries by these
ids (``doc_entry`` on AST classes, rendered by ``error.doc_url``).

The Reference's front page, ``pages/reference.html``, lists every entry
and every public name in the standard library, grouped by kind
(language forms, types, functions, concepts, axioms, theorems) and A to
Z within each group, so the many theorems do not bury the types and
functions. Each entry's row carries the anchors the entry had when
the whole manual was this one page, so old links such as
``reference.html#suffices-proof-statement`` still land on it.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from html import escape, unescape
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from error import DOCS_BASE  # noqa: E402

REFERENCE_MD = REPO_ROOT / 'gh_pages' / 'doc' / 'Reference.md'
PAGES_DIR = REPO_ROOT / 'gh_pages' / 'pages'
REF_DIR = PAGES_DIR / 'ref'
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
        if self.title.endswith(' Type'):  # Function Type
            return 'type'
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


def anchor_pages(text: str | None = None) -> dict[str, str]:
    """Map each anchor of Reference.md to the page under pages/ref/ that
    holds it: an entry's id, its old title-derived anchor (such as
    ``suffices-proof-statement``, from when the manual was one page),
    and each ``###`` subheading."""
    from markdown.extensions.toc import slugify
    if text is None:
        text = REFERENCE_MD.read_text(encoding='utf-8')
    pages: dict[str, str] = {}
    current = None
    in_fence = False
    for line in text.splitlines():
        if line.startswith('```'):
            in_fence = not in_fence
        elif in_fence:
            continue
        elif (m := HEADING_RE.match(line)):
            current = m.group(2)
            pages[current] = f'{current}.html'
            pages.setdefault(slugify(m.group(1).replace('`', ''), '-'), pages[current])
        elif current and line.startswith('### '):
            sub = slugify(line[4:].strip(), '-')
            pages.setdefault(sub, f'{current}.html#{sub}')
    return pages


def entry_syntax(text: str) -> dict[str, list[str]]:
    """Map each entry id to the tokens a student would see in an example
    of it, from its deduce-grammar blocks: a terminal that begins a rule
    of the entry's first block, which defines the form itself (``assume``,
    but not ``...`` of an equations step); and a terminal whose rule is
    another rule for the same nonterminal with just that terminal swapped
    (``suppose``, ``λ``, ``<=>``). Operator Precedence is a table of every
    operator, so it gets none."""
    rules: dict[str, list[tuple[bool, list[str]]]] = {}  # (in first block, rule)
    blocks: dict[str, int] = {}
    current = ''
    in_grammar = False
    for line in text.splitlines():
        if (m := HEADING_RE.match(line)):
            current = m.group(2)
        elif line.startswith('```'):
            in_grammar = not in_grammar and 'deduce-grammar' in line
            blocks[current] = blocks.get(current, 0) + in_grammar
        elif in_grammar and current != 'operator-precedence' and '::=' in line:
            # A rule alternates between text and "terminals", starting with
            # its left side and ::=.
            rules.setdefault(current, []).append(
                (blocks[current] == 1, re.split(r'("[^"]+")', line.strip())))
    tokens: dict[str, list[str]] = {}
    for entry, frs in rules.items():
        found = tokens.setdefault(entry, [])
        rs = [r for _, r in frs]
        for first, r in frs:
            for i in range(1, len(r), 2):
                leads = first and i == 1 and r[0].rstrip().endswith('::=')
                swapped = any(q != r and len(q) == len(r) and q[:i] + q[i + 1:] == r[:i] + r[i + 1:]
                              for q in rs)
                if (leads or swapped) and r[i].strip('"') not in found:
                    found.append(r[i].strip('"'))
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


def relink(section_html: str, pages: dict[str, str]) -> str:
    """Make the links of a section of the converted Reference.md work
    from pages/ref/<id>.html."""
    own = set(re.findall(r' id="([^"]+)"', section_html))

    def fix(m: re.Match[str]) -> str:
        attr, url = m.group(1), m.group(2)
        if url.startswith('#') and url[1:] not in own:
            url = pages.get(url[1:], '../reference.html')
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


def write_entry_pages(html: str, prelude, conclusion) -> list[tuple[Entry, str]]:
    """Write pages/ref/<id>.html for each entry of the converted
    Reference.md. Returns each entry with its one-line summary."""
    REF_DIR.mkdir(parents=True, exist_ok=True)
    for old in REF_DIR.glob('*.html'):
        old.unlink()
    entries = reference_entries()
    pages = anchor_pages()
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
        heading, rest = relink(section, pages).split('</h2>', 1)
        body = (
            f'<p class="entry-nav"><a href="../reference.html#{e.id}">Deduce Reference</a></p>\n'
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
    file: str      # `UIntDefs`, for lib/UIntDefs.pf
    module: str    # what a student imports: `UInt`, from `module UInt`
    doc: str       # the comment above the definition


def doc_comment(lines: list[str], line: int) -> str:
    """The ``//`` comment lines directly above line ``line`` (1-based)."""
    doc: list[str] = []
    i = line - 2
    while i >= 0 and lines[i].lstrip().startswith('//'):
        doc.insert(0, lines[i].lstrip()[2:].strip())
        i -= 1
    return ' '.join(doc)


def private_modules() -> frozenset[str]:
    """The modules a student can't import, such as `private module Nat in UInt`."""
    return frozenset(m.group(1) for p in LIB_DIR.glob('*.pf')
            for m in re.finditer(r'^private\s+module\s+(\w+)\s+in\b',
                                 p.read_text(encoding='utf-8'), re.M))


def public_lib_files() -> Iterator[tuple[Path, str, list]]:
    """(path, module, statements) for each lib file of a module that a
    student can import. `UIntDefs.pf` declares `module UInt`, so its module
    is `UInt`."""
    import rec_desc_parser
    from abstract_syntax import Module
    rec_desc_parser.set_deduce_directory(str(REPO_ROOT))
    rec_desc_parser.init_parser()
    private = private_modules()
    for path in sorted(LIB_DIR.glob('*.pf')):
        stmts = rec_desc_parser.parse(path.read_text(encoding='utf-8'))
        module = next((s.name for s in stmts if isinstance(s, Module)), path.stem)
        if module not in private:
            yield path, module, stmts


def hidden(stmt, private: frozenset[str] = frozenset()) -> bool:
    """Can a student file not use ``stmt``? ``private`` is private_modules()."""
    from abstract_syntax import Import
    return getattr(stmt, 'visibility', '') == 'private' \
        or getattr(stmt, 'isLemma', False) \
        or (isinstance(stmt, Import) and stmt.name in private)


def stdlib_names() -> list[LibName]:
    from abstract_syntax import (ConceptDecl, Define, GenRecFun, Postulate,
                                 PostulateFun, PostulateType, RecFun, Theorem,
                                 TypeAlias, Union, ViewDecl)
    from abstract_syntax.core import is_operator_name
    kinds = [(Theorem, 'theorem'), (Union, 'type'), (TypeAlias, 'type'),
             (PostulateType, 'type'), (ViewDecl, 'type'), (ConceptDecl, 'concept'),
             (Postulate, 'axiom'), (RecFun, 'function'), (GenRecFun, 'function'),
             (PostulateFun, 'function'), (Define, 'definition')]
    names = []
    for path, module, stmts in public_lib_files():
        lines = path.read_text(encoding='utf-8').splitlines()
        for stmt in stmts:
            kind = next((k for cls, k in kinds if isinstance(stmt, cls)), None)
            if kind is None or hidden(stmt):
                continue
            name = stmt.name
            anchor = 'operator' + name if is_operator_name(name) else name
            names.append(LibName(name, anchor, kind, path.stem, module,
                                 doc_comment(lines, stmt.location.line)))
            # An opaque union's constructors are private to its module.
            if isinstance(stmt, Union) and stmt.visibility != 'opaque':
                names.extend(LibName(c.name, stmt.name, f'constructor of {stmt.name}',
                                     path.stem, module, '')
                             for c in stmt.alternatives)
    return names


# --- the front page ----------------------------------------------------------

def code_spans(text: str) -> str:
    return re.sub(r'`([^`]+)`', r'<code>\1</code>', escape(text))


def sort_key(label: str) -> tuple[int, str]:
    return (0 if label[:1].isalpha() else 1, label.lower())


# The front page's sections, in page order: id -> heading. Theorems come
# last because there are many more of them than of everything else.
SECTIONS = {
    'kind-language': 'Language forms', 'kind-types': 'Types',
    'kind-functions': 'Functions and operators', 'kind-concepts': 'Concepts',
    'kind-axioms': 'Axioms', 'kind-theorems': 'Theorems',
}
LIB_SECTION = {
    'type': 'kind-types', 'function': 'kind-functions',
    'definition': 'kind-functions', 'concept': 'kind-concepts', 'axiom': 'kind-axioms',
    'theorem': 'kind-theorems',
}
# The library type that a Reference type entry describes, when its title
# does not name it (`List (Type)` names `List`).
ENTRY_LIB_TYPE = {
    'integer': 'Int', 'rational-number': 'Rat',
    'real-number': 'Real', 'unsigned-integer': 'UInt',
}
# A section with more rows than this gets a heading per letter.
LETTER_HEADINGS_OVER = 60


def write_index(summaries: list[tuple[Entry, str]], prelude, conclusion) -> None:
    """Write pages/reference.html, the Reference's front page."""
    text = REFERENCE_MD.read_text(encoding='utf-8')
    syntax = entry_syntax(text)
    aliases = ascii_aliases(text)
    pages = anchor_pages(text)
    old_anchors: dict[str, list[str]] = {}
    for anchor, page in pages.items():
        entry = page.split('.html')[0]
        if anchor != entry:
            old_anchors.setdefault(entry, []).append(anchor)
    # An entry whose whole body is "See the entry for [X](#x)." links X in
    # its row, since the row's plain-text summary would drop the link.
    redirects = {m.group(1): f'see <a href="ref/{pages[m.group(3)]}">{escape(m.group(2))}</a>'
                 for m in re.finditer(r'^## .*\{#([a-z0-9-]+)\}\s*\n\s*\nSee the entry for '
                                      r'\[([^\]]+)\]\(#([^)]+)\)\.\s*\n+(?=## |\Z)', text, re.M)}
    grouped: dict[tuple[str, str], list[LibName]] = {}
    # A type's constructors are listed in the type's row, not as rows.
    constructors: dict[tuple[str, str], list[str]] = {}  # (file, type) -> names
    for n in stdlib_names():
        if n.kind.startswith('constructor of '):
            constructors.setdefault((n.file, n.anchor), []).append(n.name)
            continue
        grouped.setdefault((LIB_SECTION[n.kind], n.name), []).append(n)
    # One line per file that defines a name, with that file's doc comment,
    # since `+` on UInt and `+` on cost functions differ.
    # Each place is (link to the definition, the rest of its line).
    places: dict[tuple[str, str], list[tuple[str, str]]] = {}
    for key, defs in grouped.items():
        files: dict[str, LibName] = {}
        for d in defs:
            if d.file not in files or (d.doc and not files[d.file].doc):
                files[d.file] = d
        places[key] = [(f'stdlib/{d.file}.pf.html#{escape(d.anchor)}',
                        f'<code>import {d.module}</code>'
                        + (' constructors ' + ', '.join(f'<code>{escape(c)}</code>' for c in cs)
                           if (cs := constructors.get((d.file, d.name))) else '')
                        + (f' — {code_spans(d.doc)}' if d.doc else '')) for d in files.values()]

    def name_link(name: str, href: str) -> str:
        return f'<a href="{href}"><code>{escape(name)}</code></a>'

    def place_list(name: str, ps: list[tuple[str, str]]) -> str:
        return '<ul>' + ''.join(f'<li>{name_link(name, h)} {t}</li>' for h, t in ps) + '</ul>'

    rows: dict[str, list[tuple[str, str]]] = {s: [] for s in SECTIONS}  # (label, <li>)
    for e, desc in summaries:
        # The tokens in code, except those the heading already shows in code.
        extra = ' '.join(f'<code>{escape(t)}</code>' for t in syntax.get(e.id, [])
                         if t not in re.findall(r'`([^`]+)`', e.title))
        section = 'kind-types' if e.kind == 'type' else 'kind-language'
        # A Reference type entry such as `List (Type)` takes in the
        # library's row for that type.
        lib_name = ENTRY_LIB_TYPE.get(e.id, e.plain_title.removesuffix(' (Type)'))
        lib = places.pop((section, lib_name), None)
        rows[section].append((e.plain_title, (
            f'<li id="{e.id}">'
            + ''.join(f'<span id="{a}"></span>' for a in old_anchors.get(e.id, []))
            + f'<a href="ref/{e.id}.html">{code_spans(e.title)}</a>'
            + (f' <span class="az-kind">{e.kind}</span>' if e.kind else '')
            + (f' <span class="az-syntax">{extra}</span>' if extra else '')
            + (f' — {redirects.get(e.id) or escape(desc)}' if desc else '')
            + (place_list(lib_name, lib) if lib else '') + '</li>')))
    for (section, name), ps in places.items():
        words = ', '.join([*aliases.get(name, []), *SYMBOL_WORDS.get(name, '').split(', ')])
        words = words.strip(', ')
        kinds = ', '.join(dict.fromkeys(d.kind for d in grouped[(section, name)]))
        # The name links to its definition, or to each of them in a sublist.
        rows[section].append((name, (
            '<li>' + (name_link(name, ps[0][0]) if len(ps) == 1 else f'<code>{escape(name)}</code>')
            + (f' ({escape(words)})' if words else '')
            + f' <span class="az-kind">{escape(kinds)}</span> '
            + (ps[0][1] if len(ps) == 1 else place_list(name, ps)) + '</li>')))
    jump = ' · '.join(f'<a href="#{s}">{h}</a> ({len(rows[s])})' for s, h in SECTIONS.items())
    body = [
        '<h1>Deduce Reference</h1>',
        '<p>Every feature of the Deduce language and every public name in its '
        '<a href="stdlib.html">standard library</a>, grouped by kind and listed '
        'from A to Z within each group. Each language feature has a page of its '
        'own. Each library name says which module to import, links to its '
        'definition, and quotes the comment above the definition.</p>',
        '<p>In the grammar rules, an unquoted asterisk means zero or more '
        'repetitions of the item it follows, and ε means the empty string. The '
        'experimental imperative features (<code>proc</code>, <code>observer</code>, '
        '<code>object</code>, mutable arrays) are in the '
        '<a href="imperative-reference.html">Experimental Imperative Reference</a>.</p>',
        f'<p class="az-jump">{jump}</p>',
    ]
    for section, heading in SECTIONS.items():
        items = sorted(rows[section], key=lambda r: sort_key(r[0]))
        body.append(f'<h2 id="{section}">{heading}</h2>')
        if len(items) <= LETTER_HEADINGS_OVER:
            body += ['<ul class="az">', *(li for _, li in items), '</ul>']
            continue
        letters: dict[str, list[str]] = {}
        for label, li in items:
            letter = label[0].upper() if label[:1].isalpha() else 'Symbols'
            letters.setdefault(letter, []).append(li)
        body.append('<p class="az-jump">' + ' '.join(
            f'<a href="#{section}-{k}">{k}</a>' for k in letters) + '</p>')
        for letter, lis in letters.items():
            body += [f'<h3 id="{section}-{letter}">{letter}</h3>', '<ul class="az">', *lis, '</ul>']
    page = prelude('Deduce Reference',
                   'Every Deduce language feature and standard-library name, '
                   'grouped by kind: language forms, types, functions, concepts, '
                   'axioms and theorems.',
                   f'{DOCS_BASE}reference.html', '..', 'md reference')
    (PAGES_DIR / 'reference.html').write_text(page + '\n'.join(body) + conclusion('..'),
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
        f'- [Deduce Reference]({DOCS_BASE}reference.html): every language '
        'feature and standard-library name, grouped by kind (language forms, '
        'types, functions, concepts, axioms, theorems)',
        *(f'- [{e.plain_title}]({DOCS_BASE}ref/{e.id}.html)' + (f': {d}' if d else '')
          for e, d in summaries),
    ]
    (REPO_ROOT / 'gh_pages' / 'llms.txt').write_text('\n'.join(lines) + '\n',
                                                     encoding='utf-8')


def write_reference(html: str, prelude, conclusion, guides: list[tuple[str, str, str]]) -> None:
    """Write the Reference's pages from the converted Reference.md, and
    llms.txt, which lists them with the guides."""
    summaries = write_entry_pages(html, prelude, conclusion)
    write_index(summaries, prelude, conclusion)
    write_llms_txt(summaries, guides)
