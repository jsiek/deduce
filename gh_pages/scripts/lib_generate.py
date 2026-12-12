from lark import Lark
import os
import re
import subprocess
import sys

from keywords import get_known_tokens
from reference_pages import hidden, private_modules, public_lib_files
from abstract_syntax import Assert, Auto, Print, Theorem, ViewDecl

lib_html_dir = './gh_pages/pages/stdlib'

prelude = lambda pf_files, thm_files, cur_file : f'''
<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="description" content="Documentation for the deduce standard library: {cur_file}.">
    <meta name="keywords" content="Deduce, Proof, Programming">
    <meta name="author" content="Jeremy Siek">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Standard Library | {cur_file}</title>

    <!-- Social cards -->
    <meta property="og:url" content="https://jsiek.github.io/deduce/pages/stdlib.html" />
    <meta property="og:type" content="website"/>
    <meta property="og:title" content="Standard Library | {cur_file}" />
    <meta property="og:description" content="Documentation for the deduce standard library." />
    <meta property="og:site_name" content="Deduce">
    <meta property="og:image" content="https://jsiek.github.io/deduce/images/logo.svg" />
    <meta name="twitter:card" content="summary_large_image">
    <meta name="twitter:title" content="Standard Library | {cur_file}">
    <meta name="twitter:description" content="Documentation for the deduce standard library: {cur_file}.">
    <meta name="twitter:image" content="https://jsiek.github.io/deduce/images/logo.svg">

    <!-- Favicon -->
    <link rel="icon" type="image/x-icon" href="../../images/logo.svg">

    <!-- Google Fonts -->
    <link rel="preconnect" href="https://fonts.googleapis.com">
    <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
    <link
        href="https://fonts.googleapis.com/css2?family=Inter:ital,opsz,wght@0,14..32,100..900;1,14..32,100..900&family=JetBrains+Mono:ital,wght@0,100..800;1,100..800&family=Josefin+Slab:ital,wght@0,100..700;1,100..700&display=swap"
        rel="stylesheet">

    <!-- Font awesome -->
    <script src="https://kit.fontawesome.com/7005573326.js" crossorigin="anonymous"></script>

    <link rel="stylesheet" href="../../css/normalize.css">
    <link rel="stylesheet" href="../../css/stdlib.css">
</head>
<body>
    <div class="sidebar-bg" aria-hidden="true"></div>
    <div class="sidebar">
        <button class="mobile" id="nav-toggle"><i class="fa-solid fa-bars"></i></button>

        <div class="sidebar-content hidden">

            <section class="titles">
                <a class="nav-logo" href="../../index.html">
                    <svg xmlns="http://www.w3.org/2000/svg" width="1668" height="402" fill="none" viewBox="0 0 1668 402">
                        <ellipse class="blue" cx="52.954" cy="86.34" fill="#5DAAF1" rx="42.5" ry="46"
                            transform="rotate(14.995 52.954 86.34)" />
                        <path class="blue" fill="#5DAAF1" d="m64.373 41.777 35.74 9.573-23.804 88.867-35.74-9.573z" />
                        <rect class="blue" width="89" height="109" x="79.397" y="28.202" fill="#5DAAF1" rx="26"
                            transform="rotate(14.995 79.397 28.202)" />
                        <rect class="blue" width="88" height="109" x="104.511" y="34.929" fill="#5DAAF1" rx="41"
                            transform="rotate(14.995 104.511 34.929)" />
                        <circle cx="102.759" cy="57.343" r="7.5" fill="#fff" transform="rotate(14.995 102.759 57.343)" />
                        <path class="blue" fill="#5DAAF1"
                            d="M138.713 51.92c-.708-2.633-.535-9.472 5.812-15.768 7.934-7.87 13.773-2.974 9.545 5.889-3.382 7.09-7.816 15.009-9.61 18.082l-5.747-8.203Z" />
                        <rect class="blue" width="277" height="144.529" x="159.042" y="50.663" fill="#5DAAF1" rx="58"
                            transform="rotate(13 159.042 50.663)" />
                        <path class="blue" fill="#5DAAF1" d="m164.305 126 248.242 57.311-16.646 72.104-248.242-57.312z" />
                        <path class="blue" fill="#5DAAF1"
                            d="M377 159h40v92h-40zM70 102.825 141.012 45l77.642 95.347-71.012 57.826z" />
                        <path class="blue" fill="#5DAAF1" d="m151.638 49.079 112.866 26.057-15.971 69.18-112.866-26.057z" />
                        <path class="blue" fill="#5DAAF1"
                            d="m147.622 46.516 28.984 9.675-22.482 67.347-28.984-9.675zm236.164 192.862h33.319v67.92h-33.319zm0 67.92v-75.609L362 224l21.786 83.298Zm-245.189-29.614 35.092-92.309-23.029-19.498-12.063 111.807ZM174 283.5l12.562-106.137 29.393-6.821L174 283.5Z" />
                        <path class="blue" fill="#5DAAF1" d="M200.701 113.82 174 283.5l-35.229-6.32 61.93-163.36Z" />
                        <path class="purple" fill="#A770EA"
                            d="m103.459 155.41-48.84 70.804 15.787 23.485 63.822-54.251-30.769-40.038Zm199.156 108.147h28.844v36.191h-28.844z" />
                        <path class="purple" fill="#A770EA" d="m302.615 299.748 28.407-52.007L293 239l9.615 60.748Z" />
                        <path class="purple" fill="#A770EA" d="m331.459 299.748 20.541-47.2-40.207-9.178 19.666 56.378Z" />
                        <path class="blue" fill="#5DAAF1"
                            d="M590.18 307H523.3v-30.4h17.86V71.02H523.3V41h79.8c18.24 0 35.467 3.167 51.68 9.5 16.213 6.08 30.4 14.947 42.56 26.6 12.16 11.653 21.787 25.713 28.88 42.18 7.093 16.213 10.64 34.58 10.64 
                            55.1 0 14.947-2.66 30.273-7.98 45.98-5.067 15.707-13.427 29.893-25.08 42.56-11.653 12.92-26.853 23.56-45.6 31.92-18.493 8.107-41.167 12.16-68.02 12.16ZM572.7 71.02V276.6h26.6c14.947 0 28.88-2.407 
                            41.8-7.22 12.92-4.813 24.193-11.78 33.82-20.9 9.373-8.867 16.72-19.507 22.04-31.92 5.573-12.667 8.36-26.853 8.36-42.56s-2.787-29.893-8.36-42.56c-5.32-12.667-12.667-23.56-22.04-32.68-9.627-8.867-20.9-15.707-33.82-20.52-12.92-4.813-26.853-7.22-41.8-7.22h-26.6Zm266.698 
                            120.84c-7.094 0-13.554 1.267-19.38 3.8-5.574 2.28-10.387 5.573-14.44 9.88-3.04 3.547-5.574 7.6-7.6 12.16-1.774 4.56-2.787 9.5-3.04 14.82a5454.18 5454.18 0 0 0 35.34-12.92 2039.524 2039.524 0 0 1 35.72-13.3c-3.547-4.307-7.6-7.727-12.16-10.26-4.307-2.787-9.12-4.18-14.44-4.18Zm48.26 
                            98.42c-6.334 6.333-13.554 11.273-21.66 14.82-8.107 3.547-16.974 5.32-26.6 5.32-10.64 0-20.647-1.9-30.02-5.7-9.12-4.053-17.1-9.5-23.94-16.34s-12.287-14.693-16.34-23.56c-3.8-9.12-5.7-18.873-5.7-29.26 
                            0-10.133 1.9-19.76 5.7-28.88 4.053-9.12 9.5-17.1 16.34-23.94 6.84-6.587 14.82-11.78 23.94-15.58 9.373-4.053 19.38-6.08 30.02-6.08 7.853 0 15.326 1.647 22.42 4.94 7.346 3.04 13.933 7.347 19.76 12.92 5.573 5.573 10.513 12.287 14.82 20.14 4.306 7.6 7.6 15.96 9.88 
                            25.08l-51.68 19a11397.596 11397.596 0 0 1-51.3 19c3.8 5.32 8.74 9.627 14.82 12.92 6.333 3.04 13.426 4.56 21.28 4.56 5.826 0 11.146-1.013 15.96-3.04 4.813-2.027 9.12-5.067 12.92-9.12l19.38 22.8ZM1115.73 307h-56.62v-15.2c-.25.76-1.52 2.153-3.8 4.18-2.28 2.027-5.44 4.053-9.5 
                            6.08-4.3 2.28-9.37 4.18-15.2 5.7-5.82 1.773-12.41 2.66-19.76 2.66-10.64 0-20.645-1.9-30.018-5.7-9.373-4.053-17.48-9.5-24.32-16.34s-12.287-14.82-16.34-23.94c-3.8-9.12-5.7-18.747-5.7-28.88s1.9-19.633 
                            5.7-28.5c4.053-9.12 9.5-17.1 16.34-23.94s14.947-12.16 24.32-15.96c9.373-4.053 19.378-6.08 30.018-6.08 6.34 0 12.29.887 17.86 2.66 5.83 1.773 10.9 3.8 15.2 6.08 4.31 2.28 7.35 4.18 9.12 5.7 1.78 1.267 2.92 2.28 3.42 3.04-.5-2.027-.88-4.56-1.14-7.6V52.02h-25.08V22h56.62v254.98h28.88V307Zm-104.88-115.14c-6.58 0-12.665 1.14-18.238 
                            3.42-5.573 2.28-10.387 5.32-14.44 9.12-3.547 4.053-6.46 8.74-8.74 14.06-2.027 5.067-3.04 10.767-3.04 17.1 0 6.587 1.267 12.793 3.8 18.62 2.533 5.827 5.953 10.64 10.26 
                            14.44 3.8 3.547 8.233 6.333 13.3 8.36 5.32 1.773 11.018 2.66 17.098 2.66 6.08 0 11.66-.887 16.72-2.66 5.07-2.027 9.63-4.813 13.68-8.36 4.31-3.8 7.73-8.613 10.26-14.44 2.54-5.827
                            3.8-12.033 3.8-18.62 0-7.093-1.39-13.553-4.18-19.38-2.53-5.827-6.08-10.64-10.64-14.44-3.8-3.04-8.23-5.447-13.3-7.22-5.06-1.773-10.51-2.66-16.34-2.66Zm267.47 78.66c-5.06 12.16-13.3 21.913-24.7 29.26-11.14 7.093-23.56 10.64-37.24 
                            10.64-14.94 0-26.72-3.927-35.34-11.78-8.61-7.853-13.17-18.113-13.68-30.78v-73.34h-25.08V164.5h56.62v88.92c.51 6.84 2.92 12.793 7.22 17.86 4.56 4.813 11.66 7.473 21.28 7.98 6.59 0 12.8-1.14 18.62-3.42 6.08-2.28 11.4-5.447 15.96-9.5 4.56-4.053 8.24-8.867 
                            11.02-14.44 2.79-5.573 4.18-11.653 4.18-18.24v-39.14h-25.08V164.5h56.62v115.9h23.56V307h-55.1v-19.38l1.14-17.1Zm204.18 23.56c-6.58 5.067-13.93 9.12-22.04 12.16-7.85 2.787-16.34 4.18-25.46 4.18-10.64 0-20.64-1.9-30.02-5.7-9.12-4.053-17.1-9.5-23.94-16.34s-12.28-14.693-16.34-23.56c-3.8-8.867-5.7-18.62-5.7-29.26 0-10.133
                            1.9-19.76 5.7-28.88 4.06-9.12 9.5-16.973 16.34-23.56 6.84-6.84 14.82-12.16 23.94-15.96 9.38-4.053 19.38-6.08 30.02-6.08 9.38 0 18.12 1.52 26.22 4.56 8.11 2.787 15.46 6.713 22.04 11.78v44.08h-28.12v-25.46c-3.04-1.52-6.33-2.533-9.88-3.04-3.29-.76-6.71-1.14-10.26-1.14-6.08 0-11.78 1.013-17.1 3.04-5.06 1.773-9.5
                            4.307-13.3 7.6-4.56 4.053-8.1 8.867-10.64 14.44-2.28 5.573-3.42 11.78-3.42 18.62 0 6.333 1.14 12.287 3.42 17.86 2.28 5.573 5.45 10.387 9.5 14.44 4.06 3.547 8.74 6.46 14.06 8.74 
                            5.32 2.027 11.15 3.04 17.48 3.04 5.58 0 10.64-.76 15.2-2.28 4.82-1.52 9.25-3.927 13.3-7.22l19 23.94Zm103.54-102.22c-7.1 0-13.56 1.267-19.38 3.8-5.58 2.28-10.39 5.573-14.44 9.88-3.04 3.547-5.58 7.6-7.6 
                            12.16-1.78 4.56-2.79 9.5-3.04 14.82a5726.9 5726.9 0 0 0 35.34-12.92c11.9-4.56 23.81-8.993 35.72-13.3-3.55-4.307-7.6-7.727-12.16-10.26-4.31-2.787-9.12-4.18-14.44-4.18Zm48.26 98.42c-6.34 6.333-13.56 11.273-21.66 14.82-8.11 3.547-16.98 5.32-26.6
                            5.32-10.64 0-20.65-1.9-30.02-5.7-9.12-4.053-17.1-9.5-23.94-16.34s-12.29-14.693-16.34-23.56c-3.8-9.12-5.7-18.873-5.7-29.26 0-10.133 1.9-19.76 5.7-28.88 4.05-9.12 9.5-17.1 16.34-23.94 6.84-6.587 14.82-11.78 23.94-15.58 9.37-4.053 19.38-6.08 30.02-6.08 7.85
                            0 15.32 1.647 22.42 4.94 7.34 3.04 13.93 7.347 19.76 12.92 5.57 5.573 10.51 12.287 14.82 20.14 4.3 7.6 7.6 15.96 9.88 25.08-17.23 6.333-34.46 12.667-51.68 19-16.98 6.333-34.08 12.667-51.3 19 3.8 5.32 8.74 9.627 14.82 12.92 6.33 3.04 13.42 4.56 21.28 4.56 5.82 0 11.14-1.013 15.96-3.04 4.81-2.027 9.12-5.067 12.92-9.12l19.38 22.8Z" />
                    </svg>
                </a>
            </section>

            <section class="links">
                <a href="../stdlib.html"><h2>Standard library</h2></a>
                <details id="thm-details" open>
                    <summary class="{'open' if cur_file.endswith('.thm') else ''}">Theorem files</summary>
                    <ul>
    {'\n'.join([f'<li><a class="{'current' if file + '.thm' == cur_file else ''}" href="./{file}.thm.html">{file}</a></li>' for file in thm_files])}
                    </ul>
                </details>

                <details id="pf-details" open>
                    <summary class="{'open' if cur_file.endswith('.pf') else ''}">Proof files</summary>
                    <ul>
    {'\n'.join([f'<li><a class="{'current' if file + '.pf' == cur_file else ''}" href="./{file}.pf.html">{file}</a></li>' for file in pf_files])}
                    </ul>
                </details>
            </section>
            
            <section class="controls">
                <!--<div class="font-div">
                    <label for="font-size">Font size:</label>
                    <input type="number" id="font-size" name="font-size" theme="Font Size" min="6" max="30" value="14">
                </div>-->
                
                <div class="theme-div">
                    <label for="theme">Theme:</label>
                    <select name="theme" title="Theme" id="theme" value="deduce-light">
                        <option value="deduce-dark">Deduce Dark</option>
                        <option value="deduce" selected>Deduce Light</option>
                        <option value="vs-dark">VS Code Dark</option>
                        <option value="vs">VS Code Light</option>
                        <option value="hc-black">High Contrast</option>
                    </select>
                </div>
            </section>
        </div>
    </div>
    <pre><code>'''

conclusion = '''
    </code></pre>

    <script src="../../js/stdlib.js"></script>
</body>
</html>'''

# A definition's anchor is its name (`operator∸` for an operator), so
# links into these pages, such as the Reference front page's, stay stable.
def generate_name(name):
    return str(name)

def safeHTMLify(s):
    return s.replace("<", "&lt;")\
            .replace(">", "&gt;")\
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
            .replace("≲", "&#x2272;")\
            .replace("≈", "&#x2248;")\
            .replace("∅", "&#x2205;")

def get_operator_name(i, cur_tok, program_text, tokens ):
    rest = []
    j = i + len(str(tokens[cur_tok]))
    while program_text[j].isspace():
        rest.append(program_text[j])
        j+=1
    rest.append(tokens[cur_tok+1])
    return 'operator' + ''.join(rest)

def page_texts():
    """The text of each stdlib page, such as `UIntDefs.pf`, showing only
    what a student file can use (#1433). A file named after its module
    (`UInt.pf`) shows its source without the hidden statements. An internal
    file of a module (`UIntDefs.pf` of module UInt) lists only its public
    statements, with their doc comments and without proofs. Either way an
    opaque declaration or a view shows only its header. A private module
    (Nat) gets no pages, and only a module's own file gets a `.thm` page."""
    files = list(public_lib_files())
    private = private_modules()
    hidden_names = {s.name for _, _, stmts in files for s in stmts if hidden(s, private)}
    # The type that a view stands for, such as `Binary` for `UInt`.
    aliases = {str(s.source): s.name for _, _, stmts in files
               for s in stmts if isinstance(s, ViewDecl)}
    def shown(s, lines, internal):
        text = '\n'.join(lines)
        if hidden(s, private) or (isinstance(s, Auto) and str(s.name) in hidden_names) \
           or (internal and isinstance(s, (Assert, Print))):
            return None
        if getattr(s, 'visibility', '') == 'opaque' or isinstance(s, ViewDecl):
            text = re.split(r'\{|\bmeasure\b', text, maxsplit=1)[0].rstrip()
        elif internal and isinstance(s, Theorem):
            text = text[:re.search(r'^\s*proof\b', text, re.M).start()].rstrip()
        return re.sub(r'\b\w+\b', lambda m: aliases.get(m.group(), m.group()), text)
    texts = {}
    for path, module, stmts in files:
        lines = path.read_text(encoding='utf-8').splitlines()
        internal = path.stem != module
        out, pos = [], 0  # lines[pos:] are not yet copied to out
        for s in stmts:
            first, last = s.location.line - 1, s.location.end_line
            doc = first
            while doc > pos and lines[doc - 1].lstrip().startswith('//'):
                doc -= 1
            text = shown(s, lines[first:last], internal)
            if internal:
                out += [] if text is None else lines[doc:first] + [text, '']
            else:
                out += lines[pos:doc] if text is None else lines[pos:first] + [text]
            pos = last
        if not internal:
            out += lines[pos:]
            with open(path.with_suffix('.thm'), encoding='utf-8') as f:
                texts[path.stem + '.thm'] = ''.join(f.readlines()[4:])
        texts[path.stem + '.pf'] = '\n'.join(out) + '\n'
    return texts

# Is tokens[i] the keyword that introduces a type (other than a
# union), a theorem, or a function? The name after it gets an anchor.
def is_toks_type(tokens, i):
    return tokens[i] == 'concept' or (tokens[i] == 'type' and tokens[i-1] == 'postulate') \
        or (tokens[i] == 'view' and tokens[i].column == 1)

def is_toks_theorem(tokens, i):
    return tokens[i] in ('theorem', 'lemma') or \
           (tokens[i] == 'postulate' and tokens[i+1] not in ('type', 'fun'))

def is_toks_function(tokens, i):
    # A `fun` defines a function when the name is followed by its
    # parameters or type parameters, `fun f(...)` or `fun f<T>(...)`, by
    # `=` in a model, `fun zero = 0`, or is an operator. A lambda
    # `fun x { ... }` names a parameter (#1438).
    return tokens[i] in ('recursive', 'recfun') or \
           (tokens[i] == 'fun' and tokens[i-1] == 'postulate') or \
           (tokens[i] == 'define' and (tokens[i].column == 1 or tokens[i-1] in ('private', 'opaque'))) or \
           tokens[i] == 'function' or \
           (i+2 < len(tokens) and tokens[i] == 'fun'
            and (tokens[i+1] == 'operator' or tokens[i+2] in ('(', '<', '='))) or \
           (i-3 < len(tokens) and tokens[i] == 'define' and tokens[i+2] == ':' and tokens[i+3] == 'fn') or \
           (i-4 < len(tokens) and tokens[i] == 'define' and tokens[i+1] == 'operator' and tokens[i+3] == ':' and tokens[i+4] == 'fn') or \
           (i-3 < len(tokens) and tokens[i] == 'define' and tokens[i+3] == 'generic') or \
           (i-4 < len(tokens) and tokens[i] == 'define' and tokens[i+1] == 'operator' and tokens[i+4] == 'generic')

def get_names_and_imports(tokens, filename):
    unions, functions, theorems, constructors = {}, {}, {}, {}
    imports = []
    i = 0
    while i < len(tokens):
        if tokens[i] == 'union': 
            union_id = generate_name(tokens[i+1])
            unions[tokens[i+1]] = {'id': union_id, 'file': filename}
            if tokens[i+1] == 'Set':
                constructors['∅'] = {'id' : union_id, 'file': filename}
            # A page shows only the header of an opaque union.
            if tokens[i-1] != 'opaque':
                for constr_tok in get_constructors(i, tokens):
                    constructors[constr_tok] = {'id': union_id, 'file': filename}
        elif is_toks_type(tokens, i):
            unions[tokens[i+1]] = {'id': generate_name(tokens[i+1]), 'file': filename}
            # A number such as `5` links to UInt.
            if tokens[i+1] == 'UInt':
                constructors['INT'] = constructors['0'] = unions['UInt']
        elif is_toks_function(tokens, i) and not tokens[i+1] == 'operator': 
            functions[tokens[i+1]] = {'id': generate_name(tokens[i+1]), 'file': filename}
        elif is_toks_function(tokens, i): # operators
            functions[tokens[i+1] + tokens[i+2]] = {'id': generate_name(tokens[i+1] + tokens[i+2]), 'file': filename}
        elif is_toks_theorem(tokens, i):
            theorems[tokens[i+1]] = {'id': generate_name(tokens[i+1]), 'file': filename}
        elif tokens[i] == 'import':
            imports.append(tokens[i+1])    
        i+=1
    return unions, functions, theorems, constructors, imports

def get_constructors(cur_tok, tokens):
    # cur_tok points to 'union', so go until lbrace
    while tokens[cur_tok].type != 'LBRACE': 
        cur_tok+=1
    cur_tok+=1
    constr_list = []
    while tokens[cur_tok].type != 'RBRACE':
        constr_list.append(tokens[cur_tok])
        cur_tok+=1
        if tokens[cur_tok].type == 'LPAR':
            par_depth = 1
            cur_tok += 1
            while par_depth != 0: 
                if tokens[cur_tok].type == 'LPAR': par_depth += 1
                if tokens[cur_tok].type == 'RPAR': par_depth -= 1
                cur_tok += 1
    return constr_list

def generate_html(page, known_tokens, pf_files, thm_files, program_text, tokens, unions, functions, theorems, constructors):
    operators = {fun[len('operator'):] : functions[fun] for fun in functions if fun.startswith('operator')}

    # add syntax highlighting and anchors
    with open(os.path.join(lib_html_dir, page + '.html'), 'w') as htmlf:
        cur_tok = 0
        i = 0
        highlighted = []
        while i != len(program_text):
            c = program_text[i]
            # whitespace
            if c.isspace(): 
                highlighted.append(c)
                i += 1
            # block comment
            elif c == '/' and program_text[i+1] == '*':
                highlighted.append('<span class="stdlib-comment">')
                j = i
                while not (program_text[j] == '*' and program_text[j+1] == '/'):
                    highlighted.append(program_text[j])
                    j+=1
                highlighted.append('*/</span>')
                i = j + 2
            # line comment
            elif c == '/' and program_text[i+1] == '/':
                highlighted.append('<span class="stdlib-comment">')
                j = i
                while not (program_text[j] == '\n'):
                    highlighted.append(program_text[j])
                    j+=1
                highlighted.append('</span>')
                i = j
            # normal token
            else:
                tok = tokens[cur_tok]
                if tokens[cur_tok - 1] == 'import':
                    pre = f'<a href="{str(tok)}.pf.html"><span class="stdlib-import"">'
                    post = '</span></a>'
                # unions
                elif tokens[cur_tok - 1] == 'union' or is_toks_type(tokens, cur_tok - 1):
                    pre = f'<a href="{unions[tok]['file']}.pf.html#{unions[tok]['id']}"><span id="{unions[tok]['id']}" class="stdlib-union">'
                    post = '</span></a>'
                elif tok in unions: 
                    pre = f'<a href="{unions[tok]['file']}.pf.html#{unions[tok]['id']}"><span class="stdlib-union">'
                    post = '</span></a>'
                # functions
                elif is_toks_function(tokens, cur_tok-1) and not tok == 'operator' and tok in functions:
                    pre = f'<a href="{functions[tok]['file']}.pf.html#{functions[tok]['id']}"><span id="{functions[tok]['id']}" class="stdlib-function">'
                    post = '</span></a>'
                elif is_toks_function(tokens, cur_tok-1) and tok == 'operator': # operator
                    op_name = get_operator_name(i, cur_tok, program_text, tokens)
                    op_id = functions[tok+tokens[cur_tok+1]]
                    pre = f'<a href="{op_id['file']}.pf.html#{op_id['id']}"><span id="{op_id['id']}" class="stdlib-function">'
                    post = f'{op_name[len("operator"):]}</span></a>'
                    cur_tok += 1
                    i += len(op_name) - len(str(tok))
                elif tok in functions: 
                    pre = f'<a href="{functions[tok]['file']}.pf.html#{functions[tok]['id']}"><span class="stdlib-function">'
                    post = '</span></a>'
                elif tok == 'operator' and cur_tok+1 != len(tokens) and tok+tokens[cur_tok+1] in functions:
                    op_name = get_operator_name(i, cur_tok, program_text, tokens)
                    op_id = functions[tok+tokens[cur_tok+1]]
                    pre = f'<a href="{op_id['file']}.pf.html#{op_id['id']}"><span class="stdlib-function">'
                    post = f'{op_name[len("operator"):]}</span></a>'
                    cur_tok += 1
                    i += len(op_name) - len(str(tok))
                elif tok in operators and tokens[cur_tok-1] != 'operator' and tok != '<' and tok != '>':
                    pre = f'<a href="{operators[tok]['file']}.pf.html#{operators[tok]['id']}"><span class="stdlib-operator">'
                    post = '</span></a>'
                # theorems
                elif is_toks_theorem(tokens, cur_tok - 1):
                    pre = f'<a href="{theorems[tok]['file']}.pf.html#{theorems[tok]['id']}"><span id="{theorems[tok]['id']}" class="stdlib-theorem">'
                    post = '</span></a>'
                elif tok in theorems: 
                    pre = f'<a href="{theorems[tok]['file']}.pf.html#{theorems[tok]['id']}"><span class="stdlib-theorem">'
                    post = '</span></a>'
                # constructors
                elif tok.type in constructors and tok.type == 'INT':
                    pre = f'<a href="{constructors[tok.type]['file']}.pf.html#{constructors[tok.type]['id']}"><span class="stdlib-prim">'
                    post = '</span></a>'
                elif tok in constructors and tok == '0':
                    pre = f'<a href="{constructors[tok]['file']}.pf.html#{constructors[tok]['id']}"><span class="stdlib-prim">'
                    post = '</span></a>'
                elif tok in constructors:
                    pre = f'<a href="{constructors[tok]['file']}.pf.html#{constructors[tok]['id']}"><span class="stdlib-constructor">'
                    post = '</span></a>'
                # other tokens
                else:
                    pre = f'<span class="stdlib-{known_tokens[tok.type]}">'
                    post = '</span>'

                highlighted.append(pre)
                highlighted.append(safeHTMLify(tok))
                highlighted.append(post)

                i += len(str(tok))
                cur_tok += 1


        htmlf.write(prelude(pf_files, thm_files, page))
        htmlf.write(''.join(highlighted))
        htmlf.write(conclusion)

def select_definees(definees, imports, name):
    final = {}
    for d in definees:
        if d in imports: final.update(definees[d])
    final.update(definees[name])
    return final

if __name__ == '__main__':
    # Initialize lexer
    print('Initializing lexer')
    lark_parser = Lark(open("./Deduce.lark", encoding="utf-8").read(),
                    start='program',
                    debug=True, propagate_positions=True)

    # call deduce on lib to generate thm files
    print("Generating lib thm files")
    subprocess.run([sys.executable, './deduce.py', './lib'], capture_output=True)

    print("Lexing files")
    texts = page_texts()
    tokens = {page: list(lark_parser.lex(text)) for page, text in texts.items()}
    pf_files = [page[:-len('.pf')] for page in texts if page.endswith('.pf')]
    thm_files = [page[:-len('.thm')] for page in texts if page.endswith('.thm')]

    # first pass to collect imports and union, function and theorem names
    print("Collecting defined names")
    unions, functions, theorems, constructors, imports = {}, {}, {}, {}, {}
    for name in pf_files:
        us, fs, ts, cs, imps = get_names_and_imports(tokens[name + '.pf'], name)
        unions[name] = us
        functions[name] = fs
        theorems[name] = ts
        constructors[name] = cs
        imports[name] = imps

    print("Creating stdlib folder")
    if not os.path.exists(lib_html_dir):
        os.makedirs(lib_html_dir)

    # clear old html files
    print("Clearing old html files")
    for f in os.listdir(lib_html_dir):
        file_path = os.path.join(lib_html_dir, f)
        if os.path.isfile(file_path) and file_path.endswith('.html'): os.remove(file_path)

    # add syntax highlighting and anchors
    print("Generating pf and thm html")
    for page, text in texts.items():
        name = page.rsplit('.', 1)[0]
        generate_html(page=page,
                      known_tokens=get_known_tokens(),
                      pf_files=pf_files,
                      thm_files=thm_files,
                      program_text=text,
                      tokens=tokens[page],
                      unions=select_definees(unions, imports, name),
                      functions=select_definees(functions, imports, name),
                      theorems=select_definees(theorems, imports, name),
                      constructors=select_definees(constructors, imports, name),)
