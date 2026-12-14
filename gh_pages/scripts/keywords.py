from lark import Lark

## Token types:
##      keyword (recursive, definition, ...)
##      operator (+, -, /, ...)
##      type (fn, bool, type)
##      prim (false, INT, true, ∅, .0., 0)
## Other types:
##      comment
##      whitespace
##      identifier
known_tokens = {
    'ALL' : 'keyword', 
    'AMPERSAND': 'operator', 
    'AND': 'keyword',
    'APPLY': 'keyword',
    '_APPROXEQ': 'operator', # ~~ (ASCII synonym for ≈)
    '_APPROXLE': 'operator', # <~ (ASCII synonym for ≲)
    'ANGLE_FIGURE': 'prim',     # ∠ABC (#1193)
    'ANGLE_MEASURE': 'prim',    # m∠ABC
    '_CONGRUENT': 'operator',   # ≅
    '_CONGRUENT_ASCII': 'operator', # ~= (ASCII synonym for ≅)
    'DEGREES': 'prim',          # 90°
    'ROW_NUMBER': 'prim',       # 4. numbers a row of a two-column proof (#1194)
    'DECIMAL': 'prim',          # 0.2 is frac(+1, 5); in a proof, 2.1 cites row 2.1
    '_PARALLEL': 'operator',    # ∥
    '_PARALLEL_ASCII': 'operator', # || (ASCII synonym for ∥)
    '_PERPENDICULAR': 'operator', # ⊥
    '_PERPENDICULAR_ASCII': 'operator', # _|_ (ASCII synonym for ⊥)
    '_PROPER_SUBSET': 'operator', # ⊊
    '_NOT_MEMBER': 'operator',    # ∉ (ASCII notin)
    '_SIMILAR': 'operator',     # ∼
    '_SIMILAR_ASCII': 'operator', # ~ (ASCII synonym for ∼)
    'TRIANGLE_FIGURE': 'prim',  # △ABC
    'ARBITRARY': 'keyword',
    'ARRAY': 'operator',
    'ARROW': 'operator',
    'AS': 'keyword',
    'ASSERT': 'keyword',
    'ASSIGN': 'operator',
    'ASSOCIATIVE': 'keyword',
    'ASSUME': 'keyword',
    'AT': 'operator',
    'AUTO': 'keyword',
    'BANG': 'operator',
    'BOOL': 'type',
    'BY': 'keyword',
    'CALL': 'keyword',
    'CASE': 'keyword',
    'CASES': 'keyword',
    'CHAR': 'prim',             # 'a'
    'CHOOSE': 'keyword',
    'CIRCUMFLEX': 'operator',
    'COLON': 'operator',
    'COMMA': 'operator',
    'COMMENT': 'comment',
    'CONCLUDE': 'keyword',
    'CONCEPT': 'keyword',
    'CONJUNCT': 'keyword',
    'CONTRADICT': 'keyword',
    'DEFINE': 'keyword',
    'DECREASES': 'keyword',
    'DOLLAR': 'operator',
    'DOT': 'operator',
    'ELSE': 'keyword',
    'EMP': 'prim',
    'END': 'keyword',
    'ESTABLISHED': 'keyword',
    'EQUAL': 'operator',
    'EQUATIONS': 'keyword',
    'ENSURES': 'keyword',
    'EVALUATE': 'keyword',
    'ALGEBRA': 'keyword',
    'SIMPLIFY': 'keyword',
    'EXPAND': 'keyword',
    'EXPORT': 'keyword',
    'EXTENSIONALITY': 'keyword',
    'FALSE': 'prim',
    'FIELDACCESS': 'operator',
    'MEMBER_OPERATOR': 'keyword',
    'FN': 'type',
    'FOR': 'keyword',
    'FOOTPRINT': 'keyword',
    'FROM': 'keyword',
    'FUN': 'keyword',
    'HIDING': 'keyword',
    'GENERIC': 'keyword',
    'GIVEN': 'keyword',         # Given: in a two-column proof (#1194)
    'GHOST': 'keyword',
    'HASH': 'operator',
    'HAVE': 'keyword',
    'HELP': 'keyword',
    'IDENT': 'identifier',
    'IF': 'keyword',
    'IFF': 'operator',
    'IMPORT': 'keyword',
    'IN': 'keyword',
    'INDUCTION': 'keyword',
    'INDUCTIVE': 'keyword',
    'DECREASING': 'keyword',
    'INJECTIVE': 'keyword',
    'INT': 'prim',
    'INVARIANT': 'keyword',
    'LBRACE': 'operator',
    'LEMMA': 'keyword',
    'LESSTHAN': 'operator',
    'LINECOMMENT': 'comment',
    'LPAR': 'operator',
    'LSQB': 'operator',
    'MEASURE': 'keyword',
    'MINUS': 'operator',
    'MODEL': 'keyword',
    'MODULE': 'keyword',
    'MODIFIES': 'keyword',
    'MORETHAN': 'operator',
    'NAMED_HOLE': 'operator',
    'NEW': 'keyword',
    'NOT': 'keyword',
    'NOTIN': 'keyword',     # x notin A is x ∉ A
    'NAT': 'keyword',
    'OBJECT': 'keyword',
    'OBSERVER': 'keyword',
    'OBTAIN': 'keyword',
    'OF': 'keyword',
    '_OMINUS': 'operator', # ~- (ASCII synonym for ⊝)
    '_INTDIV': 'operator',       # ÷ (whole-number division)
    '_INTDIV_ASCII': 'operator', # ./. (ASCII synonym for ÷)
    'OPAQUE': 'keyword',
    'OPERATOR': 'keyword',
    'OR': 'keyword',
    'PERCENT': 'operator',
    'PLUS': 'operator',
    'POINTSTO': 'operator',
    'PREDICATE': 'keyword',
    'PRESERVED': 'keyword',
    'PRINT': 'keyword',
    'PRIVATE': 'keyword',
    'PROC': 'keyword',
    'PROOF': 'keyword',
    'PROVE': 'keyword',         # Prove: in a two-column proof (#1194)
    'PUBLIC': 'keyword',
    'QMARK': 'operator',
    'RBRACE': 'operator',
    'RECALL': 'keyword',
    'READS': 'keyword',
    'RECURSIVE': 'keyword',
    'REFINES': 'keyword',
    'RECFUN': 'keyword',
    'VIEW': 'keyword',
    'SOURCE': 'keyword',
    'TARGET': 'keyword',
    'INTO': 'keyword',
    'OUT': 'keyword',
    'ROUNDTRIP': 'keyword',
    'INVERSE': 'keyword',
    'INVERSION': 'keyword',
    'REFLEXIVE': 'keyword',
    'RELATION': 'keyword',
    'RULE': 'keyword',
    'REPLACE': 'keyword',
    'REQUIRE': 'keyword',
    'REQUIRES': 'keyword',
    'RESOURCE': 'keyword',
    'RETURN': 'keyword',
    'RPAR': 'operator',
    'RSQB': 'operator',
    'SEMICOLON': 'operator',
    'SEPCONJ': 'operator',
    'SHOW': 'keyword',
    'SLASH': 'operator',
    'SOME': 'keyword',
    'SORRY': 'keyword',
    'STAR': 'operator',
    'STRING': 'prim',           # "abc"
    'SUFFICES': 'keyword',
    'SUPPOSE': 'keyword',
    'SWITCH': 'keyword',
    'SYMMETRIC': 'keyword',
    'TERMINATES': 'keyword',
    'THEN': 'keyword',
    'THEOREM': 'keyword',
    'POSTULATE': 'keyword',
    'TO': 'keyword',
    'TRACE' : 'keyword',
    'TRANSITIVE': 'keyword',
    'TRUE': 'prim',
    'TYPE': 'type',
    'UNION': 'keyword',
    'USING': 'keyword',
    'VAR': 'keyword',
    'VBAR': 'operator',
    'WHERE': 'keyword',
    'WHILE': 'keyword',
    'WITH': 'keyword',
    'WS': 'whitespace',
    '__': 'operator',
    '__ANON_0': 'operator',  # <=>
    '__ANON_1': 'operator',  # ⇔
    '__ANON_10': 'operator', # ∈
    '__ANON_11': 'operator', # ≲
    '__ANON_12': 'operator', # ≈
    '__ANON_13': 'operator', # ∪
    '__ANON_14': 'operator', # ∩
    '__ANON_15': 'operator', # ⨄
    '__ANON_16': 'operator', # \\.\\+\\.
    '__ANON_17': 'operator', # \\+\\+
    '__ANON_18': 'operator', # ∸
    '__ANON_19': 'operator', # \\.\\-\\.
    '__ANON_2': 'operator',  # ≠
    '__ANON_20': 'operator', # ⊝
    '__ANON_21': 'operator', # ∘
    '__ANON_22': 'operator', # \\.o\\.
    '__ANON_23': 'operator', # the literal keyword `operator`; categorised here, not in 'keyword', because the CSS class name `operator` in codeUtils.js collides with `\boperator\b` when applied after the operator-span pass and corrupts the rendered HTML
    '__ANON_24': 'prim',     # ∅
    '__ANON_25': 'prim',     # \\.0\\.
    '__ANON_26': 'operator', # ─
    '__ANON_27': 'operator', # \\.\\.\\.
    '__ANON_28': 'prim',     # 0
    '__ANON_3': 'operator',  # /=
    '__ANON_4': 'operator',  # ≤
    '__ANON_5': 'operator',  # <=
    '__ANON_6': 'operator',  # ≥
    '__ANON_7': 'operator',  # >=
    '__ANON_8': 'operator',  # ⊆
    '__ANON_9': 'operator',  # \\(=
    'Λ': 'operator'
}

def get_terminals():
    lark_parser = Lark(open("./Deduce.lark", encoding="utf-8").read(),
                       start='program',
                       debug=True, propagate_positions=True)
    lexer_conf = lark_parser.lexer_conf
    terminals = lexer_conf.terminals
    return terminals


def check_known_tokens():
    terminals = get_terminals()
    token_types = set()
    for terminal in terminals:
        token_types.add(terminal.name)
    for tok in token_types:
        if tok not in known_tokens.keys():
            print("ERROR: " + tok + " from the Lark file is missing from the known_tokens in the the keywords.py script.")
            exit(255)
    for tok in known_tokens.keys():
        if tok not in token_types:
            print("ERROR: " + tok + " from the known_tokens in the the keywords.py script is not a keyword in the Lark file .")
            exit(255)

def get_known_tokens():
    global known_tokens
    return known_tokens

def get_pattern_types():
    terminals = get_terminals()
    token_values = set(known_tokens.values())
    return { token_value : [terminal.pattern for terminal in terminals if known_tokens[terminal.name] == token_value]
             for token_value in token_values }

if __name__ == '__main__':
    check_known_tokens()
