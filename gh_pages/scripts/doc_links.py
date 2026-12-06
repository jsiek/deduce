#!/usr/bin/env python3
"""Check the links into the Reference manual (#1400).

* Every ``##`` entry of Reference.md has a unique ``{#id}``.
* Every link to a Reference entry, from Reference.md itself
  (``](#id)``) or another page (``Reference.md#id``), names an entry.
* Every ``doc_entry`` id in the Python code names an entry or an alias,
  so deleting or renaming an entry cannot silently break the links that
  error messages print.

It also warns about proof forms whose AST class has no ``doc_entry``,
so new syntax gets a link.
"""

from __future__ import annotations

import re
import sys

from reference_pages import ALIASES, REFERENCE_MD, REPO_ROOT, reference_entries


def main() -> int:
    text = REFERENCE_MD.read_text(encoding='utf-8')
    failures: list[str] = []

    in_fence = False
    for n, line in enumerate(text.splitlines(), start=1):
        if line.startswith('```'):
            in_fence = not in_fence
        elif not in_fence and line.startswith('## ') and line.strip() != '## Contents' \
                and not re.search(r' \{#[a-z0-9-]+\}\s*$', line):
            failures.append(f'{REFERENCE_MD.name}:{n}: entry has no {{#id}}: {line}')
    ids = [e.id for e in reference_entries(text)]
    for i in sorted({i for i in ids if ids.count(i) > 1} | ({'index'} & set(ids))
                    | (set(ALIASES) & set(ids))):
        failures.append(f'{REFERENCE_MD.name}: id {i!r} is repeated or reserved')
    known = set(ids)
    for old, new in ALIASES.items():
        if new not in known:
            failures.append(f'alias {old!r} points to {new!r}, which is not an entry')

    # A link may also target a ### subheading within an entry.
    from markdown.extensions.toc import slugify
    targets = known | {slugify(h, '-') for h in re.findall(r'^### (.*)$', text, re.M)}
    docs = REPO_ROOT / 'gh_pages' / 'doc'
    for md in sorted(docs.glob('*.md')):
        link_re = r'\]\(#([^)\s]+)\)' if md == REFERENCE_MD else r'Reference\.md#([^)\s"]+)'
        for n, line in enumerate(md.read_text(encoding='utf-8').splitlines(), start=1):
            for target in re.findall(link_re, line):
                if target not in targets:
                    failures.append(f'{md.name}:{n}: no Reference entry {target!r}')

    used: dict[str, str] = {}
    for py in sorted(REPO_ROOT.glob('*.py')) + sorted(REPO_ROOT.glob('abstract_syntax/*.py')):
        for n, line in enumerate(py.read_text(encoding='utf-8').splitlines(), start=1):
            for entry in re.findall(r"doc_entry\s*=\s*'([^']+)'", line):
                used.setdefault(entry, f'{py.relative_to(REPO_ROOT)}:{n}')
    for entry, where in sorted(used.items()):
        if entry not in known and entry not in ALIASES:
            failures.append(f'{where}: doc_entry {entry!r} is not a Reference entry')

    sys.path.insert(0, str(REPO_ROOT))
    from abstract_syntax import Proof
    pending = list(Proof.__subclasses__())
    unlinked = set()
    while pending:
        cls = pending.pop()
        pending.extend(cls.__subclasses__())
        if cls.doc_entry is None:
            unlinked.add(cls.__name__)
    if unlinked:
        print('warning: proof forms with no doc_entry (their errors have no docs link): '
              + ', '.join(sorted(unlinked)))

    if failures:
        print('\n'.join(failures), file=sys.stderr)
        return 1
    print(f'Checked {len(ids)} Reference entries and the links to them; '
          f'{len(used)} doc_entry ids name entries.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
