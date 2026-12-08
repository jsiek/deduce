import markdown
from markdown.preprocessors import Preprocessor
from markdown.postprocessors import Postprocessor
from markdown.blockprocessors import BlockProcessor
from markdown.inlinepatterns import InlineProcessor
from markdown.treeprocessors import Treeprocessor
from markdown.extensions import Extension

import xml.etree.ElementTree as etree
from html import escape
import re
import os
import sys

# test-deduce.py imports this file as gh_pages.scripts.convert.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import reference_pages  # noqa: E402
from reference_pages import DOCS_BASE  # noqa: E402

# A link to `Reference.md#x` goes to the page under pages/ref/ holding `x`.
REFERENCE_ANCHORS = reference_pages.anchor_pages()


html_dir = './gh_pages/pages'

mdToHtmlName = {
    'CheatSheet' : 'cheat-sheet',
    'TacticsCheatSheet' : 'tactics-cheat-sheet',
    'WorkedExamples' : 'worked-examples',
    'FunctionalProgramming' : 'deduce-programming',
    'ProofIntro' : 'deduce-proofs',
    'Reference' : 'reference',
    'ImperativeReference' : 'imperative-reference',
    'SyntaxGrammar' : 'syntax',
    'GettingStarted' : 'getting-started',
    'StandardLib' : 'stdlib',
    'StdlibGeometry' : 'stdlib-geometry',
    'Compiler' : 'compiler',
    'Debugger' : 'debugger',
    'Emacs' : 'emacs',
    'Index' : 'index',
}

mdToTitle = {
    'CheatSheet' : 'Cheat Sheet',
    'TacticsCheatSheet' : 'Tactics Cheat Sheet',
    'WorkedExamples' : 'Worked Examples',
    'FunctionalProgramming' : 'Programming',
    'ProofIntro' : 'Proofs',
    'Reference' : 'Reference',
    'ImperativeReference' : 'Imperative Reference (experimental)',
    'SyntaxGrammar' : 'Syntax Overview',
    'GettingStarted' : 'Getting Started',
    'StandardLib' : 'Standard Library',
    'StdlibGeometry' : 'Geometry Library',
    'Compiler' : 'Compiler',
    'Debugger' : 'Debugger',
    'Emacs' : 'Emacs Mode',
    'Index' : 'Home',
}

mdToDescription = {
    'CheatSheet' : 'Cheat sheet for advice on deduce proofs.',
    'TacticsCheatSheet' : 'Concise reference for every Deduce tactic, with common pitfalls.',
    'WorkedExamples' : 'Concrete short proofs demonstrating each Deduce construct, organized by goal shape.',
    'FunctionalProgramming' : 'A guide on deduce programming with exercises.',
    'ProofIntro' : 'A guide on writing proofs in deduce with exercises.',
    'Reference' : 'Every Deduce language feature and standard-library name, grouped by kind.',
    'ImperativeReference' : 'Reference for Deduce\'s experimental imperative surface (proc, observer, object, mutable arrays, frame expressions).',
    'SyntaxGrammar' : 'Syntax and grammar overview for the deduce language.',
    'GettingStarted' : 'Getting started with deduce.',
    'StandardLib' : 'Documentation for the deduce standard library.',
    'StdlibGeometry' : 'The plane geometry modules of the Deduce standard library: points, lines, angles, triangles, quadrilaterals, and circles.',
    'Compiler' : 'Compile Deduce programs to a self-contained C binary.',
    'Debugger' : 'Step through Deduce programs with the gdb-style debugger.',
    'Emacs' : 'Setup and AI-assisted proof completion for Deduce\'s Emacs mode.',
    'Index' : 'Deduce is an automated proof checker meant for use in education to help students',
}

mdToDeduceCode = {
    'CheatSheet' : 'cheat-sheet',
    'TacticsCheatSheet' : 'tactics-cheat-sheet',
    'WorkedExamples' : 'worked-examples',
    'FunctionalProgramming' : 'programming',
    'ProofIntro' : 'proof',
    'Reference' : 'reference',
    'ImperativeReference' : 'imperative-reference',
    'SyntaxGrammar' : 'syntax-grammar',
    'GettingStarted' : 'getting-started',
    'StandardLib' : 'stdlib',
    'StdlibGeometry' : 'stdlib-geometry',
    'Compiler' : 'compiler',
    'Debugger' : 'debugger',
    'Emacs' : 'emacs',
    'Index' : 'index',
}

def safeHTMLify(s):
    return s.replace("<", "&lt;")\
            .replace(">", "&gt;")\
            .replace("\t", "    ")\
            .replace("\n", "<br>\n")\
            .replace(" ", "&nbsp;")\
            .replace("λ", "&#x03BB;")\
            .replace("≠", "&#x2260;")\
            .replace("≤", "&#x2264;")\
            .replace("≥", "&#x2265;")\
            .replace("⊆", "&#x2286;")\
            .replace("∈", "&#x2208;")\
            .replace("∪", "&#x222A;")\
            .replace("∩", "&#x2229;")\
            .replace("⨄", "&#x2A04;")\
            .replace("∘", "&#x2218;")\
            .replace("∅", "&#x2205;")

def unsafeHTMLify(s):
    return s.replace("&lt;", "<")\
            .replace("&gt;", ">")\
            .replace("&ast;", "*")\
            .replace("&amp;", "&")\
            .replace("&nbsp;", " ")\
            .replace("&#x03BB;", "λ")\
            .replace("&#x2260;", "≠")\
            .replace("&#x2264;", "≤")\
            .replace("&#x2265;", "≥")\
            .replace("&#x2286;", "⊆")\
            .replace("&#x2208;", "∈")\
            .replace("&#x222A;", "∪")\
            .replace("&#x2229;", "∩")\
            .replace("&#x2A04;", "⨄")\
            .replace("&#x2218;", "∘")\
            .replace("&#x2205;", "∅")\
            .replace("<br>\n", "\n")

class BlockPreprocessor(Preprocessor):  # type: ignore[misc]

    def is_list(self, line):
        # Markdown list markers require whitespace after the marker; without it,
        # `**bold**` would be matched as a `*`-bullet and the next line would
        # be split off as a separate paragraph by the transition logic below.
        list_start = [r'\*\s', r'-\s', r'\+\s', r'[0-9]+\.\s']
        for start in list_start:
            if re.search('^'+start, line): return True
        return False

    def is_indented(self, line):
        return bool(re.match(r'^\s+\S', line))

    def run(self, lines):
        in_cb = False
        prev_line = ""

        new_lines = []

        for line in lines:
            cur_is_list = self.is_list(line)
            prev_is_list = self.is_list(prev_line)

            if '```' in line and not in_cb:
                new_lines.append("")
                in_cb = True
            elif '```' in line and '```' not in prev_line and in_cb:
                in_cb = False
            elif '```' in prev_line and not in_cb:
                new_lines.append("")

            # Insert a blank line at list boundaries so the markdown parser
            # sees the list as its own block. Exception: when leaving a list,
            # don't add a blank line if the next line is an indented
            # continuation of the previous list item — otherwise markdown
            # closes the item early and renders the continuation as a
            # standalone paragraph.
            if cur_is_list and not prev_is_list:
                new_lines.append("")
            elif prev_is_list and not cur_is_list and not self.is_indented(line):
                new_lines.append("")

            if in_cb and (len(line) == 0 or line.isspace()):
                # empty lines in code blocks should not indicate a new block
                line = " "

            prev_line = line
            new_lines.append(line)

        return new_lines

class EntangledPreprocessor(Preprocessor):  # type: ignore[misc]

    def __init__(self, fname):
        self.fname = fname

    def run(self, lines):
        entangled_code = []

        for i in range(len(lines)):
            if re.search(r'```{\.deduce\^file=[^\.]*\.pf}', lines[i]):
                j = i + 1
                while not re.search(r'```', lines[j]):
                    entangled_code.append(lines[j])
                    j += 1

        with open(f'./test/should-validate/doc_{mdToDeduceCode[self.fname]}.pf', 'w') as f:
            f.write('// Generated by ./gh_pages/scripts/convert.py\n\n')
            for line in entangled_code:
                line = line.replace("&nbsp;", "")
                f.write(line)
                f.write("\n")

        return lines

class CodeBlockPreprocessor(Preprocessor):  # type: ignore[misc]
    def run(self, lines):
        # otherwise it gets interpreted as a code block instead of our special code block
        # then make inequality signs safe for html then add back comments
        return [line.replace("```", "!!!")\
                    .replace("<", "&lt;")\
                    .replace(">", "&gt;")\
                    .replace("&lt;!--", "<!--")\
                    .replace("--&gt;", "-->") 
                for line in lines]

class CodeInlineProcessor(InlineProcessor):  # type: ignore[misc]
    def handleMatch(self, m, data):
        el = etree.Element('code', {'class': 'inline'})
        el.text = m.group(1)
        return el, m.start(0), m.end(0)

class BetterAnchorPostprocessor(Postprocessor):  # type: ignore[misc]

    def replace_anchors(self, m):
        file = m.group(1)
        link = file
        is_local_md = (file.startswith('./') and file.endswith('.md')) or len(file) == 0
        is_local_html = ((file.startswith('./') or file.startswith('../')) and file.endswith('.html')) or len(file) == 0
        is_local_lib = (file.startswith('../lib/') and (file.endswith('.pf') or file.endswith('.thm'))) or len(file) == 0
        if is_local_md and len(file) > 0:
            file = file[len('./'):-3]
            link = './' + mdToHtmlName[file] + '.html'
            if file == 'Reference' and m.group(3):
                # Straight to the entry's own page.
                return f'<a href="./ref/{REFERENCE_ANCHORS[m.group(3)]}" target="_self">'
        if is_local_lib and len(file) > 0:
            file = file[len('../lib/'):]
            link = './stdlib/' + file + '.html'
        link_id = '' if m.group(3) is None else m.group(3)
        link_target = '_self' if is_local_md or is_local_lib or is_local_html else '_blank'
        return f'<a href="{link}#{link_id}" target="{link_target}">'

    def run(self, text):
        PATTERN = r'<a +href="([^"#]*)(#([^"]*))?">'
        return re.sub(PATTERN, self.replace_anchors, text)

class CodeBlockProcessor(BlockProcessor):  # type: ignore[misc]
    # Accept any fence-start line: bare `!!!`, deduce-annotated `!!!{.deduce^#id}`,
    # or a language hint like `!!!sh` / `!!!elisp` / `!!!deduce` (markdown's
    # standard `` ```lang `` fences are converted to `!!!lang` by CodeBlockPreprocessor).
    RE_FENCE_START = r'^ *!!![^\n]*\n'
    RE_FENCE_END = r'\n *!!!\s*$'  # last non-blank line, e.g, '!!!\n  \n\n'

    def __init__(self, parser, fname, windowed):
        self.fname = fname
        self.windowed=windowed

    def test(self, parent, block):
        return re.match(self.RE_FENCE_START, block)

    def run(self, parent, blocks):
        original_block = blocks[0]

        m = re.search(r'^ *!!!{\.deduce\^#(.*)} *\n', blocks[0])
        blocks[0] = re.sub(self.RE_FENCE_START, '', blocks[0])

        for block_num, block in enumerate(blocks):
            if re.search(self.RE_FENCE_END, block):
                # remove fence
                blocks[block_num] = re.sub(self.RE_FENCE_END, '', block)
                # render fenced area inside a new div
                classes = 'code-wrapper'
                if not m: classes += ' non-deduce'
                if self.windowed: classes += ' windowed' 
                wrapper = etree.SubElement(parent, 'div', {'class' : classes})
                code = etree.SubElement(wrapper, 'code', {'id' : f'{mdToDeduceCode[self.fname]}_{m.group(1)}'} if m else {})

                code_text = []

                for i in range(0, block_num + 1):
                    code_text.append(blocks[0])
                    # Markdown split the original code fence into separate
                    # blocks wherever a whitespace-only line lived inside it.
                    # Carry one blank line per split point in the separator
                    # element so the subsequent `''.join` reproduces exactly
                    # the original spacing both in the rendered HTML (via
                    # `safeHTMLify` below) and in the entangled `.pf` output
                    # (via `''.join(code_text)` further down).
                    code_text.append("\n\n")
                    blocks.pop(0)

                code_text = code_text[:-1]
                # Escape literal backticks and backslashes inside non-deduce
                # code blocks so the inline pass (which scans element text
                # after block processing) doesn't rewrite them:
                #   * backticks — the inline `code` pattern would pair an
                #     unmatched opening backtick across lines (e.g. elisp's
                #     `\`C-c C-a'\`` quoting style);
                #   * backslashes — the inline ESCAPE pattern converts
                #     `\X` into an STX/ETX-wrapped codepoint placeholder
                #     that the unescape tree processor refuses to restore
                #     inside `<code>` text, leaving the raw codepoint
                #     digits visible (e.g. `\\` → `92`).
                code.text = '<!-- Generated by codeUtils.js -->' if m else safeHTMLify(''.join(code_text)).replace("`", "&#96;").replace("\\", "&#92;")
                if m: 
                    joined_code_text = ''.join(code_text)
                    joined_code_text = unsafeHTMLify(joined_code_text)
                    joined_code_text = joined_code_text.replace('(html_gt)', '>').replace('(html_lt)', '<')


                    with open(f'./test/should-validate/doc_{mdToDeduceCode[self.fname]}.pf', "r+") as f:
                        data = f.read()
                        f.seek(0)

                        # Every example must be listed in the page's
                        # deduce^file block, or it would never be checked.
                        # An example that is unchecked on purpose (an
                        # exercise, or code that shows an error) is listed
                        # inside a /* ... */ comment there.
                        if f'<<{m.group(1)}>>' not in data:
                            raise ValueError(
                                f'{self.fname}.md: example {m.group(1)} is not listed as '
                                f'<<{m.group(1)}>> in the deduce^file block')
                        data = data.replace(f'<<{m.group(1)}>>', joined_code_text)

                        f.write(data)
                        f.truncate()

                    with open(f"./gh_pages/deduce-code/{mdToDeduceCode[self.fname]}_{m.group(1)}.pf", "w") as f:
                        f.write('\n\n')
                        f.write(joined_code_text)

                return True  # or could have had no return statement
        # No closing marker!  Restore and do nothing
        blocks[0] = original_block
        return False  # equivalent to our test() routine returning False

class CodeBlockTreeProcessor(Treeprocessor):  # type: ignore[misc]
    def run(self, root):
        self.fix_codeblocks(root)

    def fix_codeblocks(self, element):
        for child in element:
            # Any code blocks that weren't caught by block processor
            if child.tag == 'pre':
                child.tag = 'div'
                child.set("class", "code-wrapper non-deduce")
                code = child.find('code')
                code.text = safeHTMLify(code.text)
            # asterisks in code blocks
            if child.tag == 'div' \
                    and 'code-wrapper' in child.get('class', default='') \
                    and child.find('code') is not None:
                # otherwise it gets interpreted as an italics tag
                child.find('code').text = child.find('code').text.replace("*", "&ast;")
            else: self.fix_codeblocks(child)

class CodeExtension(Extension):  # type: ignore[misc]
    def __init__(self, fname, windowed=False):
        self.fname = fname
        self.windowed = windowed

    def extendMarkdown(self, md):
        md.preprocessors.register(BlockPreprocessor(), 'block-pre', 10002)
        md.preprocessors.register(EntangledPreprocessor(self.fname), 'entangled', 10001)
        md.preprocessors.register(CodeBlockPreprocessor(), 'code-block-pre', 10000)
        md.inlinePatterns.register(CodeInlineProcessor(r'(?<!`)`([^`]*?)`(?!`)', md), 'code', 10000)
        md.parser.blockprocessors.register(CodeBlockProcessor(md.parser, self.fname, self.windowed), 'code-block', 10000)
        md.treeprocessors.register(CodeBlockTreeProcessor(), 'code-block-tree', 10000)
        md.postprocessors.register(BetterAnchorPostprocessor(), 'anchor', 10000)

def prelude(title, description, url, relative_path, classes=''):
    return f'''
<!DOCTYPE html>
<html lang="en">

<head>
    <meta charset="UTF-8">
    <meta name="description" content="{escape(description)}">
    <meta name="keywords" content="Deduce, Proof, Programming">
    <meta name="author" content="Jeremy Siek">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{escape(title)}</title>

    <!-- Social cards -->
    <meta property="og:url" content="{url}" />
    <meta property="og:type" content="website"/>
    <meta property="og:title" content="{escape(title)}" />
    <meta property="og:description" content="{escape(description)}" />
    <meta property="og:site_name" content="Deduce">
    <meta property="og:image" content="https://jsiek.github.io/deduce/images/logo.svg" />
    <meta name="twitter:card" content="summary_large_image">
    <meta name="twitter:title" content="{escape(title)}">
    <meta name="twitter:description" content="{escape(description)}">
    <meta name="twitter:image" content="https://jsiek.github.io/deduce/images/logo.svg">

    <!-- Favicon -->
    <link rel="icon" type="image/x-icon" href="{relative_path}/images/logo.svg">

    <!-- Google Fonts -->
    <link rel="preconnect" href="https://fonts.googleapis.com">
    <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
    <link
        href="https://fonts.googleapis.com/css2?family=Inter:ital,opsz,wght@0,14..32,100..900;1,14..32,100..900&family=JetBrains+Mono:ital,wght@0,100..800;1,100..800&family=Josefin+Slab:ital,wght@0,100..700;1,100..700&display=swap"
        rel="stylesheet">

    <!-- Font awesome -->
    <script src="https://kit.fontawesome.com/7005573326.js" crossorigin="anonymous"></script>

    <!-- My stylesheets -->
    <link rel="stylesheet" href="{relative_path}/css/normalize.css">
    <link id="stylesheet" rel="stylesheet" href="{relative_path}/css/style.css">
</head>

<body>

    <div class="container {classes}">
        <deduce-nav>
            <!-- custom component defined in script.js -->
        </deduce-nav>
    '''

def conclusion(relative_path):
    return f'''
        <deduce-footer>
            <!-- custom component defined in script.js -->
        </deduce-footer>
    </div>


    <script src="{relative_path}/js/cache.js"></script>
    <script src="{relative_path}/js/script.js"></script>
    <script src="{relative_path}/js/code.js"></script>
    <script src="{relative_path}/js/codeKeywords.js" type="module"></script>
    <script src="{relative_path}/js/codeUtils.js" type="module"></script>
</body>

</html>
    '''


def convert_file(fname, generate_html):
    with open(f'./gh_pages/doc/{fname}.md', 'r') as f:
        text = f.read()
    html = markdown.markdown(text, extensions=['tables', 'fenced_code', 'toc', 'attr_list', CodeExtension(fname)])
    html = html.replace("&amp;", "&") # Post postprocessing
    if not generate_html or fname == 'Index':  # index_generate.py writes the home page
        return
    if fname == 'Reference':
        print("Writing the Reference to reference.html and ref/")
        reference_pages.write_reference(html, prelude, conclusion, [
            (mdToHtmlName[k], mdToTitle[k], mdToDescription[k])
            for k in mdToHtmlName if k not in ('Index', 'Reference')])
        return
    print("Writing html to " + f'{mdToHtmlName[fname]}.html')
    with open(os.path.join(html_dir, mdToHtmlName[fname] + '.html'), 'w') as f:
        f.write(prelude(f'Deduce | {mdToTitle[fname]}', mdToDescription[fname],
                        f'{DOCS_BASE}{mdToHtmlName[fname]}.html', '..',
                        f'md {mdToHtmlName[fname]}'))
        f.write(html)
        f.write(conclusion('..'))

def convert_dir(dir, generate_html=True):
    if not os.path.exists(html_dir):
        os.makedirs(html_dir)

    if not os.path.exists('gh_pages/deduce-code'):
        print("Creating deduce-code folder")
        os.makedirs('gh_pages/deduce-code')

    for f in [f for f in os.listdir(dir) if os.path.isfile(os.path.join(dir, f))]:
        if f.endswith('.md'): 
            print(f'Converting {f}')
            convert_file(f[:-3], generate_html)

def update_code_js():
    with open ('./gh_pages/js/code.js', 'w') as f:
        f.write('const codeBlocks = [\n')
        for c in sorted(os.listdir('./gh_pages/deduce-code/')):
            f.write(f'\t"{c[:-3]}",\n') # remove ".pf"
        f.write(']')

if __name__ == "__main__":
    # convert all md files in the doc directory
    convert_dir("./gh_pages/doc/")
    # update code.js to reflect any new/removed code blocks
    update_code_js()
