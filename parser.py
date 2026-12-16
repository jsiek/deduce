from abstract_syntax import (
    All, AllElim, AssocType, ConceptDecl, ConceptMember, ConceptMemberProof, ConceptRef, ModelDecl, PModel, WhereClause, AllElimTypes, AllIntro, And, ApplyDefsFact,
    ApplyDefsGoal, ArrayGet, ArrayType, Assert, Associative, Auto,
    Bool, BoolType, Call, Cases, Conditional, Constructor,
    AlgebraGoal, Define, Emp, EvaluateFact, EvaluateGoal, Export, FieldAccess, FunCase,
    FunctionType,
    FrameEmpty, FrameFootprint, FrameTerm, GenRecFun, Generic,
    Hole, IfThen, ImpIntro, Import,
    ImpAlloc, ImpAssert, ImpAssign, ImpAssume, ImpCall, ImpCallExpr, ImpIf, ImpReturn,
    ImpVar, ImpWhile, LValueField, LValueIndex, LValueVar,
    Decreasing, IndCase, Induction, Inductive, IntType, Lambda, MakeArray,
    Mark, Module, ModusPonens, MutableArrayType, ObjectDecl, ObjectField,
    ObserverDecl, Omitted, Or, PAndElim, PAnnot, PExtensionality, PHelpUse, PHole,
    PInjective, PLet, PRecall, PReflexive, PSorry, PSymmetric, PTLetNew,
    PTransitive, PTrue, PTuple, PVar, PatternBool, PatternCons, PatternTerm,
    PointsTo, PostconditionRef, Postulate, PostulateFun, PostulateType, Predicate, Print, ProcDecl,
    ProcParam, ProcProofEntry, ProcSpec, RecFun, ResourceDecl,
    RewriteFact, RewriteGoal,
    Rule, RuleInduction, RuleInductionCase, RuleInversion, SepConj, SimplifyFact,
    SimplifyGoal, Some, SomeElim, SomeIntro, Statement, Suffices, Switch,
    SwitchCase, SwitchProof, SwitchProofCase, TAnnote, TLet, TermInst,
    Theorem, Trace, TypeAlias, TypeInst, TypeType, Union, Var,
    ViewDecl, build_equations_proof,
    extract_tuple, listToNodeList, mkSetLiteral, mkSetBuilder, SECOND_BAR_MESSAGE, mkCharLiteral, mkStringLiteral, mkDecimal, mkDegrees, mkGeometryFigure, mkIntLit,
    mkLitNat, mkTwoColumn, mkNumeral, remove_mark,
)
import copy
import re
from lark import Token, Tree, exceptions
from lark.tree import Meta
from typing import Any, TypeAlias as TypingTypeAlias, cast
from flags import VerboseLevel, get_experimental_imperative
from error import NEWLINE_CALL_HINT, ParseError, lark_unexpected_chars_to_parse_error
from parser_common import (
    experimental_imperative_keywords, get_experimental_imperative_enabled,
    in_row, keyword_hint, make_lark_parser, row_label, set_experimental_imperative,
    term_name_alias,
)
from parser_common import require_experimental_imperative as _require_experimental_imperative
# Re-exported so ``parser.<name>`` stays a valid module attribute for the
# callers (LSP, declarations, tests) that reach through the active parser.
from parser_common import get_deduce_directory as get_deduce_directory
from parser_common import get_filename as get_filename
from parser_common import set_deduce_directory as set_deduce_directory
from parser_common import set_filename as set_filename

##################################################
# Concrete Syntax Parser
##################################################

lark_parser = None

# Reserved keyword words that must never be used as identifiers. The LALR
# parser's contextual lexer relabels a keyword as IDENT whenever the keyword
# terminal is not expected in the current state, which let keywords slip into
# name/binding positions (issue #1032). The recursive-descent parser lexes
# non-contextually (via `Lark.lex`) and so rejects every keyword there; we
# reproduce that by rejecting any IDENT token whose text is one of these words.
# Populated from the grammar in `init_parser` so it stays in sync automatically.
reserved_ident_keywords: frozenset[str] = frozenset()
# The subset of `reserved_ident_keywords` that belongs to the experimental
# imperative layer. These are only reserved when `--experimental-imperative`
# is on; with the flag off they are ordinary identifiers (issue #473, matching
# the recursive-descent parser's `experimental_imperative_keywords` demotion).
experimental_ident_keywords: frozenset[str] = frozenset()

def init_parser() -> None:
  global lark_parser, reserved_ident_keywords, experimental_ident_keywords
  lark_parser = make_lark_parser(lalr=True)
  # A string terminal whose text is itself a valid IDENT is a reserved keyword:
  # lark's basic lexer gives it priority over the IDENT regex, so RD always
  # tokenizes it as that keyword. Collect exactly that set here.
  ident_regexp = re.compile(
      next(t for t in lark_parser.terminals
           if t.name == 'IDENT').pattern.to_regexp())
  # `__` (the omitted-term placeholder) and `operator` are the two words RD's
  # `parse_identifier` accepts as identifiers despite being keyword terminals,
  # so they are not reserved in name position under either parser.
  reserved_ident_keywords = frozenset(
      t.pattern.value for t in lark_parser.terminals
      if t.pattern.type == 'str' and ident_regexp.fullmatch(t.pattern.value)
      and t.pattern.value not in ('__', 'operator'))
  # The concrete words for the experimental-imperative keyword terminals,
  # recovered from the grammar so they track it automatically.
  experimental_ident_keywords = frozenset(
      t.pattern.value for t in lark_parser.terminals
      if t.name in experimental_imperative_keywords and t.pattern.type == 'str')

##################################################
# Parsing Concrete to Abstract Syntax
##################################################

ParseNode: TypingTypeAlias = Tree[Token] | Token
ParseParent: TypingTypeAlias = Tree[Token] | None

def _expect_tree(node: ParseNode) -> Tree[Token]:
    if isinstance(node, Token):
        raise Exception('expected parse tree, got token ' + repr(node))
    return node

def _token_child(tree: Tree[Token], index: int) -> Token:
    child = tree.children[index]
    if not isinstance(child, Token):
        raise Exception('expected token child, got parse tree ' + repr(child))
    return child

def _token_text(tree: Tree[Token], index: int) -> str:
    return str(_token_child(tree, index).value)

def _span(start: Meta, end: Meta) -> Meta:
    """The location from the start of ``start`` to the end of ``end``."""
    meta = copy.copy(start)
    meta.end_line, meta.end_column, meta.end_pos = \
        end.end_line, end.end_column, end.end_pos
    return meta

def _row_trees(e: Tree[Token]) -> list[ParseNode]:
    """The rows of a two-column proof's ``row_list``."""
    if e.data == 'single':
        return [e.children[0]]
    return [e.children[0]] + _row_trees(_expect_tree(e.children[1]))

def _field_name(tree: Tree[Token], index: int) -> str:
    # A FIELDACCESS token carries its leading `.`; the field name drops it.
    return str(_token_child(tree, index).value)[1:]

def _recursive_fun(meta: Meta, e: Tree[Token], visibility: str) -> RecFun:
    """A `recursive_fun` tree: one function of a `recursive` statement."""
    w = 1 if e.data == 'recursive_fun_where' else 0
    statement = RecFun(meta, parse_tree_to_ast(e.children[0], e),
                       parse_tree_to_list(e.children[1], e),
                       parse_tree_to_list(e.children[2 + w], e),
                       parse_tree_to_ast(e.children[3 + w], e),
                       parse_tree_to_list(e.children[4 + w], e),
                       where=_where_clause(meta, e.children[2], e)
                       if w else None)
    set_visibility(statement, visibility)
    return statement

def _union_member(meta: Meta, e: Tree[Token], visibility: str) -> Union:
    """A `union_member` tree: one union of a `union` statement."""
    statement = Union(meta, _token_text(e, 0),
                      parse_tree_to_list(e.children[1], e),
                      parse_tree_to_list(e.children[2], e))
    set_visibility(statement, visibility)
    return statement

def parse_tree_to_str_list(e: ParseNode) -> list[str]:
    e = _expect_tree(e)
    if e.data == 'empty':
        return []
    elif e.data == 'single':
        return [_token_text(e, 0)]
    elif e.data == 'push':
        return [_token_text(e, 0)] \
            + parse_tree_to_str_list(e.children[1])
    else:
        raise Exception('parse_tree_to_str_list, unexpected ' + str(e))

def parse_tree_to_list(e: ParseNode, parent: ParseParent) -> list[Any]:
    e = _expect_tree(e)
    # Returns a list to match the recursive-descent parser's convention.
    # The inner 2-tuples like (identifier, typ) are paired data, not collections,
    # and stay as tuples.
    if e.data == 'empty':
        return []
    elif e.data == 'proc_proof':
        return parse_tree_to_list(e.children[0], parent)
    elif e.data == 'single':
        return [parse_tree_to_ast(e.children[0], parent)]
    elif e.data == 'repeat':
        num = int(_token_text(e, 0))
        item = parse_tree_to_ast(e.children[1], parent)
        return num * [item]
    elif e.data == 'push':
        return [parse_tree_to_ast(e.children[0], parent)] \
            + parse_tree_to_list(e.children[1], parent)
    elif e.data == 'push_repeat':
        num = int(_token_text(e, 0))
        item = parse_tree_to_ast(e.children[1], parent)
        rest = parse_tree_to_list(e.children[2], parent)
        return num * [item] + rest
    elif e.data == 'empty_binding':
        return []
    elif e.data == 'single_binding':
        identifier = parse_tree_to_ast(e.children[0], parent)
        typ = parse_tree_to_ast(e.children[1], parent)
        return [(identifier,typ)]
    elif e.data == 'single_anon_binding':
        typ = parse_tree_to_ast(e.children[0], parent)
        return [('_',typ)]
    elif e.data == 'single_var':
        identifier = parse_tree_to_ast(e.children[0], parent)
        return [(identifier,None)]
    elif e.data == 'push_binding':
        identifier = parse_tree_to_ast(e.children[0], parent)
        typ = parse_tree_to_ast(e.children[1], parent)
        return [(identifier,typ)] + parse_tree_to_list(e.children[2], parent)
    elif e.data == 'push_anon_binding':
        typ = parse_tree_to_ast(e.children[0], parent)
        return [('_',typ)] + parse_tree_to_list(e.children[1], parent)
    elif e.data == 'push_var':
        identifier = parse_tree_to_ast(e.children[0], parent)
        return [(identifier,None)] + parse_tree_to_list(e.children[1], parent)
    else:
        raise Exception('parse_tree_to_str_list, unexpected ' + str(e))

def parse_tree_to_case(e: ParseNode) -> tuple[str, Any]:
    e = _expect_tree(e)
    tag = _token_text(e, 0)
    body = parse_tree_to_ast(e.children[1], e)
    return (tag, body)

def parse_tree_to_case_list(e: ParseNode) -> list[tuple[str, Any]]:
    e = _expect_tree(e)
    if e.data == 'single':
        return [parse_tree_to_case(e.children[0])]
    elif e.data == 'push':
        return [parse_tree_to_case(e.children[0])] \
            + parse_tree_to_case_list(e.children[1])
    else:
        raise Exception('unrecognized as a type list ' + repr(e))

def parse_tree_to_optional_identifier(e: ParseNode) -> str | None:
    e = _expect_tree(e)
    if e.data == 'no_view_inverse':
        return None
    if e.data == 'view_inverse':
        return cast(str, parse_tree_to_ast(e.children[0], e))
    raise Exception('parse_tree_to_optional_identifier, unexpected ' + str(e))
    
infix_ops = {'add', 'sub', 'nat_sub', 'o_sub', 'mul', 'div', 'int_div', 'mod', 'circ', 'cross', 'pow',
             'and', 'or','equal', 'not_equal',
             'less', 'greater', 'less_equal', 'greater_equal',
             'subset_equal', 'proper_subset', 'union_op', 'bar_union', 'intersect', 'membership',
             'approx_equal', 'approx_less_equal',
             'congruent', 'similar', 'parallel', 'perpendicular',
             'multiset_sum',
             'append'}

prefix_ops = {'neg', 'not'}

# The binary operators of terms: a `|` of set-builder notation is one that
# sits only under these, outside any brackets (#1462).
_binary_trees = infix_ops | {'iff_formula', 'and_formula', 'or_formula', 'annote_type',
                             'sep_conj', 'points_to', 'not_membership'}

def _split_bar(t: ParseNode) -> tuple[ParseNode, ParseNode] | None:
  """The trees of the terms left and right of the first `|` of `t` that is
  outside brackets, as if that `|` ended a term: `x ∈ A | x = 0` splits
  into `x ∈ A` and `x = 0` (#1462)."""
  if not (isinstance(t, Tree) and t.data in _binary_trees and len(t.children) == 2):
    return None
  (left, right) = t.children
  split = _split_bar(left)
  if split:
    return (split[0], Tree(t.data, [split[1], right], t.meta))
  if t.data == 'bar_union':
    return (left, right)
  split = _split_bar(right)
  if split:
    return (Tree(t.data, [left, split[0]], t.meta), split[1])
  return None

def _term_trees(e: ParseNode) -> list[ParseNode]:
  e = _expect_tree(e)
  if e.data == 'empty':
    return []
  if e.data == 'single':
    return [e.children[0]]
  return [e.children[0]] + _term_trees(e.children[1])

def _set_literal(e: Tree[Token]) -> Any:
  trees = _term_trees(e.children[0])
  split = _split_bar(trees[0]) if trees else None
  if split:
    trees = [split[1]] + trees[1:]
  for t in trees:
    if _split_bar(t):
      raise ParseError(e.meta, SECOND_BAR_MESSAGE)
  elements = [parse_tree_to_ast(t, e) for t in trees]
  if split:
    return mkSetBuilder(e.meta, parse_tree_to_ast(split[0], e), elements)
  return mkSetLiteral(e.meta, elements)

operator_symbol = {'add': '+', 'sub': '-', 'mul': '*', 'div': '/', 'int_div': '÷', 'circ': '∘',
                   'cross': '×',
                   'nat_sub': '∸',
                   'o_sub': '⊝',
                   'mod': '%', 'neg':'-', 
                   'pow': '^',
                   'and': 'and', 'or':'or', 'not': 'not',
                   'equal': '=', 'not_equal': '≠',
                   'less': '<', 'greater': '>',
                   'less_equal': '≤', 'greater_equal': '≥',
                   'approx_less_equal': '≲', 'approx_equal': '≈',
                   'congruent': '≅', 'similar': '∼',
                   'parallel': '∥', 'perpendicular': '⊥',
                   'subset_equal': '⊆', 'proper_subset': '⊊', 'union_op': '∪', 'bar_union': '∪',
                   'intersect': '∩',
                   'membership': '∈', 'multiset_sum': '⨄', 'append': '++'}

impl_num = 0
def next_impl_num() -> int:
    global impl_num
    ret = impl_num
    impl_num += 1
    return ret

# Any: statement is any declaration node carrying a `visibility` attribute;
# this is a duck-typed setter over the heterogeneous declaration kinds.
def set_visibility(statement: Any, visibility: str) -> None:
    if visibility == 'private':
        statement.visibility = 'private'
    elif visibility == 'opaque':
        statement.visibility = 'opaque'
        statement.file_defined = get_filename()
    elif visibility == 'public':
        statement.visibility = 'public'
    else:
        statement.visibility = 'public'

def _imp_rhs_to_ast(e: ParseNode, parent: ParseParent) -> Any:
    # A `var`/assignment right-hand side. `new Obj<T..>(args)` parses via the
    # shared atomic-term `rejected_new_object` shape (which raises for pure
    # terms); in this imperative position it is instead a first-class
    # allocation expression. Everything else -- ordinary terms and the `call`
    # forms -- goes through the general transformer.
    if not isinstance(e, Token) and e.data == 'rejected_new_object':
        setattr(e.meta, 'filename', get_filename())
        _require_experimental_imperative(e.meta)
        return ImpAlloc(e.meta, _token_text(e, 0),
                        parse_tree_to_list(e.children[1], e),
                        parse_tree_to_list(e.children[2], e))
    return parse_tree_to_ast(e, parent)

def _where_clause(meta: Any, tree: Any, parent: Any) -> WhereClause:
    items = parse_tree_to_list(tree, parent)
    return WhereClause(meta, [c for c in items if isinstance(c, ConceptRef)],
                       equations=[c for c in items if isinstance(c, tuple)])

def _model_decl(e: Any, children: list[Any]) -> ModelDecl:
    head = children[0]
    parts = head.children
    type_params = parse_tree_to_list(parts[0], head) if len(parts) > 1 else []
    where = _where_clause(head.meta, parts[1], head) \
        if head.data == 'model_head_where' else None
    members = parse_tree_to_list(children[1], e)
    return ModelDecl(
        e.meta, 'model', parse_tree_to_ast(parts[-1], head),
        [(m[1], '', m[2]) for m in members if m[0] == 'model_fun'],
        [(str(m[1]), m[2]) for m in members if m[0] == 'model_theorem'],
        type_params=type_params, where=where,
        types=[(str(m[1]), m[2]) for m in members if m[0] == 'model_type'])

# Any: the lark-tree -> AST dispatch boundary. This is dispatched on the
# grammar rule name and so is polymorphic over every node kind the grammar
# can produce (Term/Formula/Proof/Type/Pattern/Statement, plus bare str
# identifiers and tuples), with no single static return type. The
# parse_tree_to_{list,case,case_list} helpers and set_visibility below
# inherit that same dynamic boundary.
def parse_tree_to_ast(e: ParseNode, parent: ParseParent) -> Any:
    if isinstance(e, Token):
        return e

    setattr(e.meta, 'filename', get_filename())

    if e.data == 'nothing':
        return None
    # formulas
    elif e.data == 'term_formula':
        return parse_tree_to_ast(e.children[0], e)
    elif e.data == 'if_then_formula':
       return IfThen(e.meta, None,
                     parse_tree_to_ast(e.children[0], e),
                     parse_tree_to_ast(e.children[1], e))
    elif e.data == 'iff_formula':
        left = parse_tree_to_ast(e.children[0], e)
        right = parse_tree_to_ast(e.children[1], e)
        return And(e.meta, None, [IfThen(e.meta, None, left.copy(), right.copy()),
                                  IfThen(e.meta, None, right.copy(), left.copy())])
    elif e.data in ('and_formula', 'or_formula'):
       # A chain `P or Q or R` is one node with three parts. Parentheses
       # the student wrote stay: `P or (Q or R)` and `(P or Q) or R` are
       # nested (a parenthesized operand is a `paren` node).
       left = parse_tree_to_ast(e.children[0], e)
       right = parse_tree_to_ast(e.children[1], e)
       chained = getattr(e.children[0], 'data', None) == e.data
       cls = And if e.data == 'and_formula' else Or
       return cls(e.meta, None, (left.args if chained else [left]) + [right])
    elif e.data == 'logical_not':
       subject = parse_tree_to_ast(e.children[0], e)
       return IfThen(e.meta, None, subject, Bool(e.meta, None, False))
    elif e.data == 'emp_resource':
        if not get_experimental_imperative_enabled():
            # With the imperative layer off, `emp` is an ordinary identifier
            # (issue #473), matching the recursive-descent parser, which
            # demotes the keyword to IDENT in that mode.
            return Var(e.meta, None, 'emp')
        return Emp(e.meta, None)
    elif e.data == 'sep_conj':
        _require_experimental_imperative(e.meta)
        return SepConj(e.meta, None,
                       parse_tree_to_ast(e.children[0], e),
                       parse_tree_to_ast(e.children[1], e))
    elif e.data == 'points_to':
        _require_experimental_imperative(e.meta)
        return PointsTo(e.meta, None,
                        parse_tree_to_ast(e.children[0], e),
                        parse_tree_to_ast(e.children[1], e))
    elif e.data == 'field_access':
        subject = parse_tree_to_ast(e.children[0], e)
        if isinstance(subject, TermInst) and isinstance(subject.subject, Var):
            # `@C<τ>.m` or `@C<τ>.operator+`: a member of a concept
            # instance (#1264, #1317).
            member = (parse_tree_to_ast(e.children[2], e) if len(e.children) == 3
                      else _field_name(e, 1))
            return ConceptMember(e.meta, None,
                                 ConceptRef(subject.location, subject.subject.name,
                                            subject.type_args),
                                 member)
        if len(e.children) == 3:
            raise ParseError(e.meta, 'only a concept instance `@C<τ>` has '
                             'operator members, as in `@Monoid<T>.operator+`')
        _require_experimental_imperative(e.meta)
        return FieldAccess(e.meta, None, subject, _field_name(e, 1))
    elif e.data == 'rejected_new_term' \
            and not get_experimental_imperative_enabled():
        # A bare `new` in a pure term is an ordinary (here, undefined)
        # identifier when the imperative layer is off (issue #473), matching
        # the recursive-descent parser's keyword demotion.
        return Var(e.meta, None, 'new')
    elif e.data == 'rejected_new_object' or e.data == 'rejected_new_term':
        raise ParseError(
            e.meta,
            "`new` allocation syntax is only available in imperative "
            "statement right-hand sides",
        )
    elif e.data == 'all_formula':
        vars = parse_tree_to_list(e.children[0], e)
        body = parse_tree_to_ast(e.children[1], e)
        result = body
        for i, var in enumerate(reversed(vars)):
            result = All(e.meta, None, var, (i, len(vars)), result)
        return result
    elif e.data == 'all_where_formula':
        vars = parse_tree_to_list(e.children[0], e)
        where = _where_clause(e.meta, e.children[1], e)
        result = parse_tree_to_ast(e.children[2], e)
        for i, var in enumerate(reversed(vars)):
            result = All(e.meta, None, var, (i, len(vars)), result,
                         where=where if i == 0 else None)
        return result
    elif e.data == 'alltype_formula':
        vars = parse_tree_to_list(e.children[0], e)
        body = parse_tree_to_ast(e.children[1], e)
        result = body
        for i, ty in enumerate(reversed(vars)):
            result = All(e.meta, None, (ty, TypeType(e.meta)), (i, len(vars)), result)
        return result
    elif e.data == 'some_formula':
        return Some(e.meta, None,
                    parse_tree_to_list(e.children[0], e),
                    parse_tree_to_ast(e.children[1], e))
    
    # types
    elif e.data == 'type_name':
      return Var(e.meta, None, _token_text(e, 0))
    elif e.data == 'int_type':
      return IntType(e.meta)
    elif e.data == 'bool_type':
      return BoolType(e.meta)
    elif e.data == 'array_type':
      elt_type = parse_tree_to_ast(e.children[0], e)
      return ArrayType(e.meta, elt_type)
    elif e.data == 'mutable_array_type':
      _require_experimental_imperative(e.meta)
      elt_type = parse_tree_to_ast(e.children[0], e)
      return MutableArrayType(e.meta, elt_type)
    elif e.data == 'type_type':
      return TypeType(e.meta)
    elif e.data in ('function_type', 'function_type_where'):
      # `function_type_where` has a where clause after the type
      # parameters (#1282).
      w = 1 if e.data == 'function_type_where' else 0
      return FunctionType(e.meta,
                          parse_tree_to_list(e.children[0], e),
                          parse_tree_to_list(e.children[1 + w], e),
                          parse_tree_to_ast(e.children[2 + w], e),
                          where=_where_clause(e.meta, e.children[1], e)
                          if w else None)
    elif e.data in ('function_type_paren', 'function_type_where_paren'):
      w = 1 if e.data == 'function_type_where_paren' else 0
      first_param = parse_tree_to_ast(e.children[1 + w], e)
      rest_params = parse_tree_to_list(e.children[2 + w], e)
      return FunctionType(e.meta,
                          parse_tree_to_list(e.children[0], e),
                          [first_param] + rest_params,
                          parse_tree_to_ast(e.children[3 + w], e),
                          where=_where_clause(e.meta, e.children[1], e)
                          if w else None)
    elif e.data == 'type_inst':
      return TypeInst(e.meta, Var(e.meta, None, _token_text(e, 0)),
                      parse_tree_to_list(e.children[1], e))
    # imperative parser-only shapes
    elif e.data == 'frame_term':
        _require_experimental_imperative(e.meta)
        return FrameTerm(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'frame_footprint':
        _require_experimental_imperative(e.meta)
        return FrameFootprint(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'frame_empty':
        _require_experimental_imperative(e.meta)
        return FrameEmpty(e.meta)
    elif e.data == 'proc_param':
        _require_experimental_imperative(e.meta)
        return ProcParam(e.meta,
                         parse_tree_to_ast(e.children[0], e),
                         parse_tree_to_ast(e.children[1], e),
                         False)
    elif e.data == 'ghost_proc_param':
        _require_experimental_imperative(e.meta)
        return ProcParam(e.meta,
                         parse_tree_to_ast(e.children[0], e),
                         parse_tree_to_ast(e.children[1], e),
                         True)
    elif e.data == 'proc_return':
        _require_experimental_imperative(e.meta)
        return parse_tree_to_ast(e.children[0], e)
    elif e.data == 'proc_requires':
        _require_experimental_imperative(e.meta)
        return ProcSpec(e.meta, 'requires',
                        parse_tree_to_ast(e.children[0], e))
    elif e.data == 'proc_ensures':
        _require_experimental_imperative(e.meta)
        return ProcSpec(e.meta, 'ensures',
                        parse_tree_to_ast(e.children[0], e))
    elif e.data == 'proc_ensures_labeled':
        _require_experimental_imperative(e.meta)
        return ProcSpec(e.meta, 'ensures',
                        parse_tree_to_ast(e.children[1], e),
                        parse_tree_to_ast(e.children[0], e))
    elif e.data == 'proc_reads':
        _require_experimental_imperative(e.meta)
        return ProcSpec(e.meta, 'reads',
                        parse_tree_to_list(e.children[0], e))
    elif e.data == 'proc_modifies':
        _require_experimental_imperative(e.meta)
        return ProcSpec(e.meta, 'modifies',
                        parse_tree_to_list(e.children[0], e))
    elif e.data == 'proc_decreases':
        _require_experimental_imperative(e.meta)
        return ProcSpec(e.meta, 'decreases',
                        parse_tree_to_ast(e.children[0], e))
    elif e.data == 'proc_decl':
        _require_experimental_imperative(e.meta)
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = ProcDecl(e.meta,
                             parse_tree_to_ast(e.children[1], e),
                             parse_tree_to_list(e.children[2], e),
                             parse_tree_to_list(e.children[3], e),
                             parse_tree_to_ast(e.children[4], e),
                             parse_tree_to_list(e.children[5], e),
                             parse_tree_to_ast(e.children[6], e),
                             parse_tree_to_list(e.children[7], e))
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'proc_proof_entry':
        _require_experimental_imperative(e.meta)
        return ProcProofEntry(e.meta,
                              parse_tree_to_ast(e.children[0], e),
                              parse_tree_to_ast(e.children[1], e))
    # imperative procedure bodies (parser/AST only)
    elif e.data == 'imp_block':
        _require_experimental_imperative(e.meta)
        return parse_tree_to_list(e.children[0], e)
    elif e.data == 'lvalue_var':
        return LValueVar(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'lvalue_index':
        return LValueIndex(e.meta,
                           parse_tree_to_ast(e.children[0], e),
                           parse_tree_to_ast(e.children[1], e))
    elif e.data == 'lvalue_field':
        return LValueField(e.meta,
                           parse_tree_to_ast(e.children[0], e),
                           _field_name(e, 1))
    elif e.data == 'loop_invariant':
        return ('invariant', parse_tree_to_ast(e.children[0], e))
    elif e.data == 'loop_modifies':
        return ('modifies', parse_tree_to_list(e.children[0], e))
    elif e.data == 'loop_decreases':
        return ('decreases', parse_tree_to_ast(e.children[0], e))
    elif e.data == 'loop_decreases_by':
        return ('decreases_by', (parse_tree_to_ast(e.children[0], e),
                                 parse_tree_to_ast(e.children[1], e)))
    elif e.data == 'loop_established':
        return ('established', parse_tree_to_ast(e.children[0], e))
    elif e.data == 'loop_preserved':
        return ('preserved', parse_tree_to_ast(e.children[0], e))
    elif e.data == 'post_ref':
        _require_experimental_imperative(e.meta)
        return PostconditionRef(e.meta,
                                _token_text(e, 0),
                                _field_name(e, 1))
    elif e.data == 'call_rhs':
        _require_experimental_imperative(e.meta)
        return ImpCallExpr(e.meta, parse_tree_to_ast(e.children[0], e), None)
    elif e.data == 'call_rhs_as':
        _require_experimental_imperative(e.meta)
        return ImpCallExpr(e.meta,
                           parse_tree_to_ast(e.children[0], e),
                           parse_tree_to_ast(e.children[1], e))
    elif e.data == 'imp_var':
        _require_experimental_imperative(e.meta)
        return ImpVar(e.meta, parse_tree_to_ast(e.children[0], e), None,
                      _imp_rhs_to_ast(e.children[1], e), False)
    elif e.data == 'imp_var_annot':
        _require_experimental_imperative(e.meta)
        return ImpVar(e.meta, parse_tree_to_ast(e.children[0], e),
                      parse_tree_to_ast(e.children[1], e),
                      _imp_rhs_to_ast(e.children[2], e), False)
    elif e.data == 'imp_ghost_var':
        _require_experimental_imperative(e.meta)
        return ImpVar(e.meta, parse_tree_to_ast(e.children[0], e), None,
                      _imp_rhs_to_ast(e.children[1], e), True)
    elif e.data == 'imp_ghost_var_annot':
        _require_experimental_imperative(e.meta)
        return ImpVar(e.meta, parse_tree_to_ast(e.children[0], e),
                      parse_tree_to_ast(e.children[1], e),
                      _imp_rhs_to_ast(e.children[2], e), True)
    elif e.data == 'imp_assign':
        _require_experimental_imperative(e.meta)
        return ImpAssign(e.meta,
                         parse_tree_to_ast(e.children[0], e),
                         _imp_rhs_to_ast(e.children[1], e))
    elif e.data == 'imp_if':
        _require_experimental_imperative(e.meta)
        return ImpIf(e.meta,
                     parse_tree_to_ast(e.children[0], e),
                     parse_tree_to_ast(e.children[1], e),
                     None)
    elif e.data == 'imp_if_else':
        _require_experimental_imperative(e.meta)
        return ImpIf(e.meta,
                     parse_tree_to_ast(e.children[0], e),
                     parse_tree_to_ast(e.children[1], e),
                     parse_tree_to_ast(e.children[2], e))
    elif e.data == 'imp_while':
        _require_experimental_imperative(e.meta)
        cond = parse_tree_to_ast(e.children[0], e)
        invariants: list[Any] = []
        modifies: list[Any] = []
        decreases = None
        decreases_proof = None
        established = None
        preserved = None
        for kind, value in parse_tree_to_list(e.children[1], e):
            if kind == 'invariant':
                invariants.append(value)
            elif kind == 'modifies':
                modifies.extend(value)
            elif kind == 'established':
                established = value
            elif kind == 'preserved':
                preserved = value
            elif kind == 'decreases_by':
                decreases, decreases_proof = value
            else:
                decreases = value
        body = parse_tree_to_ast(e.children[2], e)
        return ImpWhile(e.meta, cond, invariants, modifies, decreases, body,
                        established, preserved, decreases_proof)
    elif e.data == 'imp_assert':
        _require_experimental_imperative(e.meta)
        return ImpAssert(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'imp_assert_by':
        _require_experimental_imperative(e.meta)
        return ImpAssert(e.meta,
                         parse_tree_to_ast(e.children[0], e),
                         parse_tree_to_ast(e.children[1], e))
    elif e.data == 'imp_assume':
        _require_experimental_imperative(e.meta)
        return ImpAssume(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'imp_call':
        _require_experimental_imperative(e.meta)
        return ImpCall(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'imp_call_as':
        _require_experimental_imperative(e.meta)
        return ImpCall(e.meta,
                       parse_tree_to_ast(e.children[0], e),
                       parse_tree_to_ast(e.children[1], e))
    elif e.data == 'imp_call_by':
        _require_experimental_imperative(e.meta)
        return ImpCall(e.meta,
                       parse_tree_to_ast(e.children[0], e),
                       None,
                       parse_tree_to_ast(e.children[1], e))
    elif e.data == 'imp_call_as_by':
        _require_experimental_imperative(e.meta)
        return ImpCall(e.meta,
                       parse_tree_to_ast(e.children[0], e),
                       parse_tree_to_ast(e.children[1], e),
                       parse_tree_to_ast(e.children[2], e))
    elif e.data == 'imp_return':
        _require_experimental_imperative(e.meta)
        return ImpReturn(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'observer_reads':
        _require_experimental_imperative(e.meta)
        return parse_tree_to_list(e.children[0], e)
    elif e.data == 'observer_body':
        _require_experimental_imperative(e.meta)
        return parse_tree_to_ast(e.children[0], e)
    elif e.data == 'no_observer_body':
        return None
    elif e.data == 'observer_decl':
        _require_experimental_imperative(e.meta)
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = ObserverDecl(e.meta,
                                 parse_tree_to_ast(e.children[1], e),
                                 parse_tree_to_list(e.children[2], e),
                                 parse_tree_to_list(e.children[3], e),
                                 parse_tree_to_ast(e.children[4], e),
                                 parse_tree_to_list(e.children[5], e),
                                 parse_tree_to_ast(e.children[6], e))
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'resource_body':
        _require_experimental_imperative(e.meta)
        return parse_tree_to_ast(e.children[0], e)
    elif e.data == 'no_resource_body':
        return None
    elif e.data == 'resource_decl':
        _require_experimental_imperative(e.meta)
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = ResourceDecl(e.meta,
                                 parse_tree_to_ast(e.children[1], e),
                                 parse_tree_to_list(e.children[2], e),
                                 parse_tree_to_list(e.children[3], e),
                                 parse_tree_to_ast(e.children[4], e))
        set_visibility(statement, visibility)
        return statement
    # terms
    elif e.data == 'define_term':
        return TLet(e.meta, None, _token_text(e, 0),
                    parse_tree_to_ast(e.children[1], e),
                    parse_tree_to_ast(e.children[2], e))
    elif e.data == 'annote_type':
        return TAnnote(e.meta, None, parse_tree_to_ast(e.children[0], e),
                       parse_tree_to_ast(e.children[1], e))
    elif e.data == 'term_inst':
        return TermInst(e.meta, None,
                        parse_tree_to_ast(e.children[0], e),
                        parse_tree_to_list(e.children[1], e),
                        False)
    elif e.data == 'array_get':
        return ArrayGet(e.meta, None,
                        parse_tree_to_ast(e.children[0], e),
                        parse_tree_to_ast(e.children[1], e))
    elif e.data == 'make_array':
        return MakeArray(e.meta, None,
                         parse_tree_to_ast(e.children[0], e))
    elif e.data == 'mark':
        return Mark(e.meta, None, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'list_literal':
        return listToNodeList(e.meta, parse_tree_to_list(e.children[0], e))
    elif e.data == 'set_literal':
        return _set_literal(e)
    elif e.data == 'term_var':
        name = parse_tree_to_ast(e.children[0], e)
        return Var(e.meta, None, term_name_alias.get(name, name))
    elif e.data == 'conditional':
        return Conditional(e.meta, None,
                           parse_tree_to_ast(e.children[0], e),
                           parse_tree_to_ast(e.children[1], e),
                           parse_tree_to_ast(e.children[2], e))
    elif e.data == 'int':
        num = int(_token_text(e, 0))
        return mkNumeral(e.meta, num)
    elif e.data == 'nat':
        return mkLitNat(e.meta, int(_token_text(e, 0)[1:]))
    elif e.data == 'pos_int':
        return mkIntLit(e.meta, int(_token_text(e, 0)), 'PLUS')
    elif e.data == 'neg_int':
        arg = parse_tree_to_ast(e.children[0], e)
        return Call(e.meta, None, Var(e.meta, None, '-'), [arg])
    elif e.data == 'hole_term':
        return Hole(e.meta, None)
    elif e.data == 'named_hole_term':
        return Hole(e.meta, None)
    elif e.data == 'omitted_term':
        return Omitted(e.meta, None)
    elif e.data == 'identifier':
        return _token_text(e, 0)
    elif e.data == 'identifier_div':
        return '/'
    elif e.data == 'identifier_int_div':
        return '÷'
    elif e.data == 'identifier_cross':
        return '×'
    elif e.data == 'identifier_append':
        return '++'
    elif e.data == 'identifier_union':
        return '∪'
    elif e.data == 'identifier_backslash':
        return '-'
    elif e.data == 'identifier_intersect':
        return '∩'
    elif e.data == 'identifier_member':
        return '∈'
    elif e.data == 'identifier_multiset_sum':
        return '⨄'
    elif e.data == 'identifier_nat_sub':
        return '∸'
    elif e.data == 'identifier_subset_equal':
        return '⊆'
    elif e.data == 'identifier_less_equal':
        return '≤'
    elif e.data == 'identifier_greater_equal':
        return '≥'
    elif e.data == 'identifier_not_equal':
        return '≠'
    elif e.data == 'identifier_circ':
        return '∘'
    elif e.data == 'identifier_approx_equal':
        return '≈'
    elif e.data == 'identifier_approx_less_equal':
        return '≲'
    elif e.data == 'identifier_o_sub':
        return '⊝'
    elif e.data in ('identifier_congruent', 'identifier_similar',
                    'identifier_parallel', 'identifier_perpendicular'):
        return operator_symbol[e.data.removeprefix('identifier_')]
    elif e.data == 'degrees':
        return mkDegrees(e.meta, _token_text(e, 0))
    elif e.data == 'decimal':
        return mkDecimal(e.meta, _token_text(e, 0))
    elif e.data == 'char_literal':
        return mkCharLiteral(e.meta, _token_text(e, 0))
    elif e.data == 'string_literal':
        return mkStringLiteral(e.meta, _token_text(e, 0))
    elif e.data == 'geometry_figure':
        return mkGeometryFigure(e.meta, _token_text(e, 0))
    elif e.data == 'true_literal':
        return Bool(e.meta, None, True)
    elif e.data == 'false_literal':
        return Bool(e.meta, None, False)
    elif e.data == 'emptyset_literal':
        return Call(e.meta, None, Var(e.meta, None, 'empty_set'), [])
    # elif e.data == 'field_access':
        # subject = parse_tree_to_ast(e.children[0], e)
        # field_name = str(e.children[1].value)
        # return FieldAccess(e.meta, None, subject, field_name)
    elif e.data == 'call':
        rator = parse_tree_to_ast(e.children[0], e)
        rands = parse_tree_to_list(e.children[1], e)
        return Call(e.meta, None, rator, rands)
    elif e.data == 'lambda':
        typarams = parse_tree_to_list(e.children[0], e)
        params = parse_tree_to_list(e.children[1], e)
        body = parse_tree_to_ast(e.children[2], e)
        if len(typarams) > 0:
            return Generic(e.meta, None, typarams, Lambda(e.meta, None, params, body))
        else:
            return Lambda(e.meta, None, params, body)
    elif e.data == 'generic':
        return Generic(e.meta, None,
                       parse_tree_to_list(e.children[0], e),
                       parse_tree_to_ast(e.children[1], e))
    elif e.data == 'generic_where':
        return Generic(e.meta, None,
                       parse_tree_to_list(e.children[0], e),
                       parse_tree_to_ast(e.children[2], e),
                       where=_where_clause(e.meta, e.children[1], e))
    elif e.data in ('not_equal', 'not_membership'):
        kids = [parse_tree_to_ast(c, e) for c in e.children]
        op = '=' if e.data == 'not_equal' else '∈'
        return IfThen(e.meta, None,
                      Call(e.meta, None, Var(e.meta, None, op), kids),
                      Bool(e.meta, None, False))
    elif e.data in infix_ops:
        return Call(e.meta, None, Var(e.meta, None, operator_symbol[e.data]),
                    [parse_tree_to_ast(c, e) for c in e.children])
    elif e.data in prefix_ops:
        return Call(e.meta, None, Var(e.meta, None, operator_symbol[e.data]),
                    [parse_tree_to_ast(c, e) for c in e.children])
    elif e.data == 'switch_case':
        e1 , e2 = e.children
        return SwitchCase(e.meta, parse_tree_to_ast(e1, e),
                          parse_tree_to_ast(e2, e))
    elif e.data == 'switch':
        e1 , e2 = e.children
        return Switch(e.meta, None, parse_tree_to_ast(e1, e),
                      parse_tree_to_list(e2, e))
    # proofs
    if e.data == 'proof_var':
        return PVar(e.meta, _token_text(e, 0))
    elif e.data == 'single_proof':
        return parse_tree_to_ast(e.children[0], e)
    elif e.data == 'push_proof':
        proof_stmt = parse_tree_to_ast(e.children[0], e)
        if len(e.children) == 1:
            meta: Any = Meta()  # type: ignore[no-untyped-call,unused-ignore]
            meta.empty = False
            meta.filename = getattr(e.meta, 'filename', get_filename())
            meta.line = e.meta.end_line+1
            meta.column = 0
            meta.end_line = e.meta.end_line+1
            meta.end_column = 0
            body = PHole(meta)
            #body = PTrue(meta)
        else:
            body = parse_tree_to_ast(e.children[1], e)
        if isinstance(proof_stmt, AllIntro):
            proof_stmt.set_body(body)
        else:
            proof_stmt.body = body
        return proof_stmt
    elif e.data == 'row_ref':
        return PVar(e.meta, row_label(_token_text(e, 0)))
    elif e.data in ('two_column_given', 'two_column_prove', 'two_column_rows'):
        given = prove = None
        if e.data == 'two_column_given':
            facts = parse_tree_to_list(e.children[0], e)
            given = (_span(e.meta, _expect_tree(e.children[0]).meta), facts)
            e = _expect_tree(e.children[1])
        if e.data == 'two_column_prove':
            prove = (_span(e.meta, _expect_tree(e.children[0]).meta),
                     parse_tree_to_ast(e.children[0], e))
        rows = []
        for r in map(_expect_tree, _row_trees(_expect_tree(e.children[-1]))):
            setattr(r.meta, 'filename', get_filename())
            number = _token_text(r, 0)[:-1]
            stmt = parse_tree_to_ast(r.children[1], r)
            with in_row(meta_from_token(cast(Token, r.children[0])), number):
                reason = parse_tree_to_ast(r.children[2], r)
            rows.append((r.meta, row_label(number), stmt, reason))
        return mkTwoColumn(given, prove, rows)
    elif e.data == 'modus_ponens':
        e1, e2 = e.children
        return ModusPonens(e.meta, parse_tree_to_ast(e1, e),
                           parse_tree_to_ast(e2, e))
    elif e.data == 'contradict':
        child1 = parse_tree_to_ast(e.children[0], e)
        child2 = parse_tree_to_ast(e.children[0], e)
        return ModusPonens(e.meta, child1, child2)
    elif e.data == 'true_proof':
        return PTrue(e.meta)
    elif e.data == 'hole_proof':
        return PHole(e.meta)
    elif e.data == 'named_hole_proof':
        return PHole(e.meta)
    elif e.data == 'implicit_hole_proof':
        return PHole(e.meta)
    elif e.data == 'sorry_proof':
        return PSorry(e.meta)
    elif e.data == 'help_use_proof':
        return PHelpUse(e.meta, parse_tree_to_ast(e.children[0], e))
    elif e.data == 'refl_proof':
        return PReflexive(e.meta)
    elif e.data == 'sym_proof':
        e1 = e.children[0]
        eq1 = parse_tree_to_ast(e1, e)
        return PSymmetric(e.meta, eq1)
    elif e.data == 'trans_proof':
        e1, e2 = e.children
        eq1 = parse_tree_to_ast(e1, e)
        eq2 = parse_tree_to_ast(e2, e)
        return PTransitive(e.meta, eq1, eq2)
    elif e.data == 'injective_proof':
        constr = Var(e.meta, None, parse_tree_to_ast(e.children[0], e))
        return PInjective(e.meta, constr, None)
    elif e.data == 'extensionality_proof':
        return PExtensionality(e.meta, None)
    elif e.data == 'paren':
        return parse_tree_to_ast(e.children[0], e)
    elif e.data == 'let':
        return PLet(e.meta,
                    _token_text(e, 0),
                    parse_tree_to_ast(e.children[1], e),
                    parse_tree_to_ast(e.children[2], e),
                    None)
    elif e.data == 'let_anon':
        return PLet(e.meta,
                    '_',
                    parse_tree_to_ast(e.children[0], e),
                    parse_tree_to_ast(e.children[1], e),
                    None)
    elif e.data == 'define_term_proof':
        return PTLetNew(e.meta,
                        _token_text(e, 0),
                        parse_tree_to_ast(e.children[1], e),
                        None)
    elif e.data == 'annot':
        return PAnnot(e.meta,
                      parse_tree_to_ast(e.children[0], e),
                      parse_tree_to_ast(e.children[1], e))
    elif e.data == 'annot_stmt':
        return PAnnot(e.meta,
                      parse_tree_to_ast(e.children[0], e),
                      None)
    elif e.data == 'conclude_from':
        return PAnnot(e.meta,
                      parse_tree_to_ast(e.children[0], e),
                      PRecall(e.meta, parse_tree_to_list(e.children[1], e)))
    elif e.data == 'suffices':
        return Suffices(e.meta,
                        parse_tree_to_ast(e.children[0], e),
                        parse_tree_to_ast(e.children[1], e),
                        None)
    elif e.data == 'tuple':
       left = parse_tree_to_ast(e.children[0], e)
       right = parse_tree_to_ast(e.children[1], e)
       return PTuple(e.meta, extract_tuple(left) + extract_tuple(right))
    elif e.data == 'conjunct':
       subject = parse_tree_to_ast(e.children[1], e)
       return PAndElim(e.meta, int(_token_text(e, 0)), subject)
    elif e.data == 'imp_intro':
        label = _token_text(e, 0)
        return ImpIntro(e.meta, label, None, None)
    elif e.data == 'imp_intro_explicit':
        label = _token_text(e, 0)
        premise = parse_tree_to_ast(e.children[1], e)
        return ImpIntro(e.meta, label, premise, None)
    elif e.data == 'imp_intro_anon':
        premise = parse_tree_to_ast(e.children[0], e)
        return ImpIntro(e.meta, '_', premise, None)
    elif e.data == 'all_intro':
        vars = parse_tree_to_list(e.children[0], e)
        result = None
        for i, var in enumerate(reversed(vars)):
            result = AllIntro(e.meta, var, (i, len(vars)), result)
        return result
    elif e.data == 'all_intro_where':
        vars = parse_tree_to_list(e.children[0], e)
        where = _where_clause(e.meta, e.children[1], e)
        result = None
        for i, var in enumerate(reversed(vars)):
            result = AllIntro(e.meta, var, (i, len(vars)), result,
                              where=where if i == 0 else None)
        return result
    elif e.data == 'all_elim':
        univ = parse_tree_to_ast(e.children[0], e)
        args = parse_tree_to_list(e.children[1], e)
        result = univ
        for i,var in enumerate(args):
            result = AllElim(e.meta, result, var, (i, len(args)))
        return result
    elif e.data == 'all_elim_types':
        univ = parse_tree_to_ast(e.children[0], e)
        type_args = parse_tree_to_list(e.children[1], e)
        result = univ
        for i, ty in enumerate(type_args):
            result = AllElimTypes(e.meta, result, ty, (i, len(type_args)))
        return result
    elif e.data == 'some_intro':
        witnesses = parse_tree_to_list(e.children[0], e)
        return SomeIntro(e.meta, witnesses, None)
    elif e.data == 'some_elim':
        witnesses = parse_tree_to_list(e.children[0], e)
        label = parse_tree_to_ast(e.children[1], e)
        some = parse_tree_to_ast(e.children[2], e)
        return SomeElim(e.meta, witnesses, label, None, some, None)
    elif e.data == 'some_elim_explicit':
        witnesses = parse_tree_to_list(e.children[0], e)
        label = parse_tree_to_ast(e.children[1], e)
        prop = parse_tree_to_ast(e.children[2], e)
        some = parse_tree_to_ast(e.children[3], e)
        return SomeElim(e.meta, witnesses, label, prop, some, None)
    elif e.data == 'case':
        tag = _token_text(e, 0)
        body = parse_tree_to_ast(e.children[1], e)
        return (tag, None, body)
    elif e.data == 'case_annot':
        tag = _token_text(e, 0)
        frm = parse_tree_to_ast(e.children[1], e)
        body = parse_tree_to_ast(e.children[2], e)
        return (tag, frm, body)
    elif e.data == 'case_annot_nolabel':
        frm = parse_tree_to_ast(e.children[0], e)
        body = parse_tree_to_ast(e.children[1], e)
        return ('_', frm, body)
    elif e.data == 'cases':
        return Cases(e.meta,
                     parse_tree_to_ast(e.children[0], e),
                     parse_tree_to_list(e.children[1], e))
    elif e.data == 'induction':
        typ = parse_tree_to_ast(e.children[0], e)
        cases = parse_tree_to_list(e.children[1], e)
        return Induction(e.meta, typ, cases)
    elif e.data == 'induction_joint':
        typ = parse_tree_to_ast(e.children[0], e)
        joint = parse_tree_to_list(e.children[1], e)
        cases = parse_tree_to_list(e.children[2], e)
        return Induction(e.meta, typ, cases, joint=joint)
    elif e.data == 'induction_by':
        typ = parse_tree_to_ast(e.children[0], e)
        thm = parse_tree_to_ast(e.children[1], e)
        cases = parse_tree_to_list(e.children[2], e)
        return Induction(e.meta, typ, cases, thm)
    elif e.data == 'rule_induction':
        hyp = _token_text(e, 0)
        cases = parse_tree_to_list(e.children[1], e)
        return RuleInduction(e.meta, hyp, cases)
    elif e.data == 'rule_inversion':
        hyp = _token_text(e, 0)
        cases = parse_tree_to_list(e.children[1], e)
        return RuleInversion(e.meta, hyp, cases)
    elif e.data == 'rule_induction_case':
        rule_name = _token_text(e, 0)
        body = parse_tree_to_ast(e.children[1], e)
        return RuleInductionCase(e.meta, rule_name, body)
    elif e.data == 'switch_proof_case':
        pat = parse_tree_to_ast(e.children[0], e)
        body = parse_tree_to_ast(e.children[1], e)
        return SwitchProofCase(e.meta, pat, [], body)
    elif e.data == 'switch_proof_case_assume':
        pat = parse_tree_to_ast(e.children[0], e)
        assms = parse_tree_to_list(e.children[1], e)
        body = parse_tree_to_ast(e.children[2], e)
        return SwitchProofCase(e.meta, pat, assms, body)
    elif e.data == 'switch_proof':
        subject = parse_tree_to_ast(e.children[0], e)
        cases = parse_tree_to_list(e.children[1], e)
        return SwitchProof(e.meta, subject, cases)
    elif e.data == 'switch_proof_for':
        subject = parse_tree_to_ast(e.children[0], e)
        definitions = parse_tree_to_list(e.children[1], e)
        cases = parse_tree_to_list(e.children[2], e)
        return ApplyDefsGoal(e.meta, [Var(e.meta, None, t) \
                                      for t in definitions],
                             SwitchProof(e.meta, subject, cases))
    elif e.data == 'induction_case':
        pat = parse_tree_to_ast(e.children[0], e)
        body = parse_tree_to_ast(e.children[1], e)
        return IndCase(e.meta, pat, [], body)
    elif e.data == 'induction_case_assume':
        pat = parse_tree_to_ast(e.children[0], e)
        ind_hyps = parse_tree_to_list(e.children[1], e)
        body = parse_tree_to_ast(e.children[2], e)
        return IndCase(e.meta, pat, ind_hyps, body)
    elif e.data == 'expand':
        definitions = parse_tree_to_list(e.children[0], e)
        return ApplyDefsGoal(e.meta, [Var(e.meta, None, t) for t in definitions],
                             None)
    elif e.data == 'eval_goal':
        return EvaluateGoal(e.meta)
    elif e.data == 'eval_fact':
        subject = parse_tree_to_ast(e.children[0], e)
        return EvaluateFact(e.meta, subject)
    elif e.data == 'apply_defs_fact':
        definitions = parse_tree_to_list(e.children[0], e)
        subject = parse_tree_to_ast(e.children[1], e)
        return ApplyDefsFact(e.meta,
                             [Var(e.meta, None, t) for t in definitions],
                             subject)
    elif e.data == 'rewrite_goal':
        eqns = parse_tree_to_list(e.children[0], e)
        return RewriteGoal(e.meta, eqns, None)
    elif e.data == 'rewrite_fact':
        eqns = parse_tree_to_list(e.children[0], e)
        subject = parse_tree_to_ast(e.children[1], e)
        return RewriteFact(e.meta, subject, eqns)
    elif e.data == 'algebra_proof':
        return AlgebraGoal(e.meta, parse_tree_to_list(e.children[0], e))
    elif e.data == 'simplify_goal':
        givens = parse_tree_to_list(e.children[0], e)
        return SimplifyGoal(e.meta, None, givens)
    elif e.data == 'simplify_fact':
        givens = parse_tree_to_list(e.children[0], e)
        subject = parse_tree_to_ast(e.children[1], e)
        return SimplifyFact(e.meta, subject, givens)
    elif e.data == 'equation':
        lhs = parse_tree_to_ast(e.children[0], e)
        rhs = parse_tree_to_ast(e.children[1], e)
        reason = parse_tree_to_ast(e.children[2], e)
        return (lhs, rhs, reason)
    elif e.data == 'half_equation':
        rhs = parse_tree_to_ast(e.children[0], e)
        reason = parse_tree_to_ast(e.children[1], e)
        return (None, rhs, reason)
    elif e.data == 'equation_proof':
        first = parse_tree_to_ast(e.children[0], e)
        eqs = [first]
        return build_equations_proof(e.meta, eqs)
        
    elif e.data == 'equations_proof':
        first = parse_tree_to_ast(e.children[0], e)
        rest = parse_tree_to_list(e.children[1], e)
        eqs = [first]
        for (lhs,rhs, reason) in rest:
            if lhs == None:
                # `... = rhs` chains: inherit the previous step's RHS,
                # stripping any mark via `remove_mark` so each step gets
                # its own. Previously this used `.copy()` and relied on
                # a `Mark.copy` bug that dropped the mark.
                lhs = remove_mark(eqs[-1][1])
            eqs.append((lhs, rhs, reason))
        return build_equations_proof(e.meta, eqs)
    elif e.data == 'recall_proof':
        args = parse_tree_to_list(e.children[0], e)
        return PRecall(e.meta, args)
    elif e.data == 'ident_proof_error':
        raise ParseError(e.meta, "parsing error: " + repr(e))
    elif e.data == 'reason':
        return parse_tree_to_ast(e.children[0], e)
        
    # constructor declaration
    elif e.data == 'constructor_id':
        return Constructor(e.meta, _token_text(e, 0), [])
    elif e.data == 'constructor_apply':
        param_types = parse_tree_to_list(e.children[1], e)
        return Constructor(e.meta, _token_text(e, 0), param_types)
    
    # union definitions
    # A group `union A ... and B ...` is one statement per union.
    elif e.data == 'union':
        visibility = parse_tree_to_ast(e.children[0], e)
        first = _expect_tree(e.children[1])
        unions = [_union_member(_span(e.meta, first.meta), first, visibility)]
        mates = _expect_tree(e.children[2])
        while mates.data == 'push':
            mate = _expect_tree(mates.children[0])
            unions.append(_union_member(mate.meta, _expect_tree(mate.children[0]),
                                        visibility))
            mates = _expect_tree(mates.children[1])
        if len(unions) == 1:
            return unions[0]
        for u in unions:
            u.mutual = [v.name for v in unions]
        return unions

    elif e.data == 'type_alias':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = TypeAlias(e.meta, _token_text(e, 1),
                              parse_tree_to_list(e.children[2], e),
                              parse_tree_to_ast(e.children[3], e))
        set_visibility(statement, visibility)
        return statement

    elif e.data == 'object_declaration':
        visibility = parse_tree_to_ast(e.children[0], e)
        body = parse_tree_to_ast(e.children[3], e)
        statement = ObjectDecl(e.meta, _token_text(e, 1),
                               parse_tree_to_list(e.children[2], e),
                               body)
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'object_field':
        return ObjectField(e.meta, parse_tree_to_ast(e.children[0], e),
                           parse_tree_to_ast(e.children[1], e))
    elif e.data == 'ghost_object_field':
        return ObjectField(e.meta, parse_tree_to_ast(e.children[0], e),
                           parse_tree_to_ast(e.children[1], e), True)
    elif e.data == 'no_object_body':
        return None
    elif e.data == 'object_body':
        return parse_tree_to_list(e.children[0], e)

    # predicate / relation definitions
    elif e.data == 'predicate_declaration' or e.data == 'relation_declaration':
        keyword = 'predicate' if e.data == 'predicate_declaration' else 'relation'
        visibility = parse_tree_to_ast(e.children[0], e)
        name = parse_tree_to_ast(e.children[1], e)
        typarams = parse_tree_to_list(e.children[2], e)
        signature = parse_tree_to_ast(e.children[3], e)
        rules = parse_tree_to_list(e.children[4], e)
        statement = Predicate(e.meta, name, typarams, signature, rules, keyword)
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'predicate_rule':
        return Rule(e.meta, _token_text(e, 0),
                    parse_tree_to_ast(e.children[1], e))
    
    # theorem definitions
    elif e.data == 'theorem':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = Theorem(e.meta,
                            _token_text(e, 1),
                            parse_tree_to_ast(e.children[2], e),
                            parse_tree_to_ast(e.children[3], e),
                            False)
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'lemma':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = Theorem(e.meta,
                            _token_text(e, 1),
                            parse_tree_to_ast(e.children[2], e),
                            parse_tree_to_ast(e.children[3], e),
                            True)
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'postulate':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = Postulate(e.meta,
                              _token_text(e, 1),
                              parse_tree_to_ast(e.children[2], e))
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'postulate_type':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = PostulateType(e.meta, _token_text(e, 1))
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'postulate_fun':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = PostulateFun(e.meta,
                                 parse_tree_to_ast(e.children[1], e),
                                 parse_tree_to_ast(e.children[2], e))
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'associative_declaration':
        op_var = parse_tree_to_ast(e.children[0], e)
        typarams = parse_tree_to_list(e.children[1], e)
        typ = parse_tree_to_ast(e.children[2], e)
        return Associative(e.meta, typarams, Var(e.meta, None, op_var), typ)

    elif e.data == 'auto_declaration':
        pvar = parse_tree_to_ast(e.children[0], e)
        words = [str(w) for w in e.children[1:]]
        if words and words != ['on', 'literals']:
            raise ParseError(e.meta, 'expected `on literals` after `auto '
                             + str(pvar) + '`, not `' + ' '.join(words) + '`')
        return Auto(e.meta, pvar, bool(words))
    
    elif e.data == 'inductive_decl':
        ty = parse_tree_to_ast(e.children[0], e)
        thm = parse_tree_to_ast(e.children[1], e)
        return Inductive(e.meta, ty, thm)

    elif e.data == 'decreasing_decl':
        view = parse_tree_to_ast(e.children[0], e)
        thm = parse_tree_to_ast(e.children[1], e)
        return Decreasing(e.meta, view, thm)
    
    
    elif e.data == 'module_declaration':
        return Module(e.meta, parse_tree_to_ast(e.children[0], e))

    elif e.data == 'private_module_declaration':
        return Module(e.meta, parse_tree_to_ast(e.children[0], e),
                      parse_tree_to_ast(e.children[1], e))

    # patterns in function definitions
    elif e.data == 'pattern_id':
        id = parse_tree_to_ast(e.children[0], e)
        return PatternCons(e.meta, Var(e.meta, None, id), [])
        #return PatternCons(e.meta, Var(e.meta, str(e.children[0].value)), [])
    elif e.data == 'pattern_zero':
        return PatternCons(e.meta, Var(e.meta, None, 'zero'), [])
    elif e.data == 'pattern_int':
        return PatternTerm(e.meta, mkNumeral(e.meta, int(_token_text(e, 0))), [])
    elif e.data == 'pattern_true':
        return PatternBool(e.meta, True)
    elif e.data == 'pattern_false':
        return PatternBool(e.meta, False)
    elif e.data == 'pattern_empty_list':
        return PatternCons(e.meta, Var(e.meta, None, 'empty'), [])
    elif e.data == 'pattern_apply':
        params = parse_tree_to_list(e.children[1], e)
        return PatternCons(e.meta,
                           Var(e.meta, None, _token_text(e, 0)),
                           params)
    elif e.data == 'pattern_term':
        params = parse_tree_to_list(e.children[0], e)
        term = parse_tree_to_ast(e.children[1], e)
        return PatternTerm(e.meta, term, list(params))
    
    # case of a recursive function
    elif e.data == 'fun_case':
        rator = parse_tree_to_ast(e.children[0], e)
        pp = parse_tree_to_list(e.children[1], e)
        return FunCase(e.meta, Var(e.meta, None, rator), pp[0], pp[1:],
                       parse_tree_to_ast(e.children[2], e))
    # functions
    elif e.data in ('fun', 'fun_where'):
        # `fun_where` has a where clause after the type parameters.
        w = 1 if e.data == 'fun_where' else 0
        visibility = parse_tree_to_ast(e.children[0], e)
        name = parse_tree_to_ast(e.children[1], e)
        typarams = parse_tree_to_list(e.children[2], e)
        params = parse_tree_to_list(e.children[3 + w], e)
        body = parse_tree_to_ast(e.children[4 + w], e)
        lam = Lambda(e.meta, None, params, body)
        if len(typarams) > 0:
            fun = Generic(e.meta, None, typarams, lam,
                          where=_where_clause(e.meta, e.children[3], e)
                          if w else None)
        else:
            fun = lam
        statement = Define(e.meta, name, None, fun)
        set_visibility(statement, visibility)
        return statement
    
    # structurally recursive functions
    # A group `recursive f ... and g ...` is one statement per function.
    elif e.data == 'recursive_function':
        visibility = parse_tree_to_ast(e.children[0], e)
        first = _expect_tree(e.children[1])
        funs = [_recursive_fun(_span(e.meta, first.meta), first, visibility)]
        mates = _expect_tree(e.children[2])
        while mates.data == 'push':
            mate = _expect_tree(mates.children[0])
            funs.append(_recursive_fun(mate.meta, _expect_tree(mate.children[0]),
                                       visibility))
            mates = _expect_tree(mates.children[1])
        if len(funs) == 1:
            return funs[0]
        for f in funs:
            f.mutual = [g.name for g in funs]
        return funs

    # general recursion
    elif e.data in ('general_recursive_function', 'general_recursive_function_where'):
        w = 1 if e.data == 'general_recursive_function_where' else 0
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = GenRecFun(e.meta,
                              parse_tree_to_ast(e.children[1], e),
                              parse_tree_to_list(e.children[2], e),
                              parse_tree_to_list(e.children[3 + w], e),
                              parse_tree_to_ast(e.children[4 + w], e),
                              parse_tree_to_ast(e.children[5 + w], e),
                              parse_tree_to_ast(e.children[6 + w], e),
                              parse_tree_to_ast(e.children[7 + w], e),
                              parse_tree_to_ast(e.children[8 + w], e),
                              where=_where_clause(e.meta, e.children[3], e)
                              if w else None)
        set_visibility(statement, visibility)
        return statement

    elif e.data == 'view_declaration':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = ViewDecl(e.meta,
                             str(e.children[1]),
                             parse_tree_to_list(e.children[2], e),
                             parse_tree_to_ast(e.children[3], e),
                             parse_tree_to_ast(e.children[4], e),
                             parse_tree_to_ast(e.children[5], e),
                             parse_tree_to_ast(e.children[6], e),
                             parse_tree_to_ast(e.children[7], e),
                             parse_tree_to_optional_identifier(e.children[8]))
        set_visibility(statement, visibility)
        return statement

    elif e.data == 'concept_member_proof':
        return ConceptMemberProof(
            e.meta, ConceptRef(e.meta, _token_text(e, 0),
                               parse_tree_to_list(e.children[1], e)),
            _field_name(e, 2))
    elif e.data == 'concept_ref':
        return ConceptRef(e.meta, _token_text(e, 0),
                          parse_tree_to_list(e.children[1], e))
    elif e.data == 'assoc_type':
        return AssocType(e.meta, ConceptRef(e.meta, _token_text(e, 0),
                                            parse_tree_to_list(e.children[1], e)),
                         _field_name(e, 2))
    elif e.data == 'same_type':
        return (parse_tree_to_ast(e.children[0], e),
                parse_tree_to_ast(e.children[1], e))
    elif e.data in ('concept_refines', 'concept_require', 'concept_type',
                    'concept_fun', 'concept_theorem', 'concept_same_type',
                    'model_type', 'model_fun', 'model_theorem'):
        return (e.data,) + tuple(parse_tree_to_ast(c, e) for c in e.children)
    elif e.data == 'concept_declaration':
        visibility = parse_tree_to_ast(e.children[0], e)
        members = parse_tree_to_list(e.children[3], e)
        requires = [m[1] for m in members if m[0] == 'concept_require']
        statement = ConceptDecl(
            e.meta, _token_text(e, 1), parse_tree_to_list(e.children[2], e),
            WhereClause(e.meta, [m[1] for m in members
                                 if m[0] in ('concept_refines', 'concept_require')],
                        equations=[(m[1], m[2]) for m in members
                                   if m[0] == 'concept_same_type']),
            [(m[1], m[2]) for m in members if m[0] == 'concept_fun'],
            [(str(m[1]), m[2]) for m in members if m[0] == 'concept_theorem'],
            types=[str(m[1]) for m in members if m[0] == 'concept_type'],
            requires=requires)
        set_visibility(statement, visibility)
        return statement
    elif e.data == 'model_declaration':
        statement = _model_decl(e, e.children[1:])
        set_visibility(statement, parse_tree_to_ast(e.children[0], e))
        return statement
    elif e.data == 'model_proof':
        return PModel(e.meta, _model_decl(e, e.children), None)

    # term definition
    elif e.data == 'define':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = Define(e.meta, parse_tree_to_ast(e.children[1], e), 
                           None,
                           parse_tree_to_ast(e.children[2], e))
        set_visibility(statement, visibility)
        return statement
        
    elif e.data == 'define_annot':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = Define(e.meta, parse_tree_to_ast(e.children[1], e), 
                           parse_tree_to_ast(e.children[2], e),
                           parse_tree_to_ast(e.children[3], e))
        set_visibility(statement, visibility)
        return statement
        
    # import module/file
    elif e.data == 'import':
        visibility = parse_tree_to_ast(e.children[0], e)
        statement = Import(e.meta, _token_text(e, 1))
        vis = 'public' if visibility == 'public' else 'private'
        set_visibility(statement, vis)
        return statement

    elif e.data == 'import_using' or e.data == 'import_hiding':
        visibility = parse_tree_to_ast(e.children[0], e)
        names = parse_tree_to_ast(e.children[2], e)
        if e.data == 'import_using':
            statement = Import(e.meta, _token_text(e, 1), using=names)
        else:
            statement = Import(e.meta, _token_text(e, 1), hiding=names)
        vis = 'public' if visibility == 'public' else 'private'
        set_visibility(statement, vis)
        return statement

    elif e.data == 'import_filter_list':
        return [parse_tree_to_ast(c, e) for c in e.children]

    elif e.data == 'export':
        return Export(e.meta, _token_text(e, 0))
        
    # assert formula
    elif e.data == 'assert':
        return Assert(e.meta, parse_tree_to_ast(e.children[0], e))

    # print term
    elif e.data == 'print':
        return Print(e.meta, parse_tree_to_ast(e.children[0], e))

    # visibility
    elif (e.data == 'public'):
        return 'public'
    elif (e.data == 'private'):
        return 'private'
    elif (e.data == 'opaque'):
        return 'opaque'
    elif (e.data == 'default'):
        return 'default'
    
    # trace
    elif e.data == 'trace':
        return Trace(e.meta, Var(e.meta, None, parse_tree_to_ast(e.children[0], e)))
    
    # whole program
    elif e.data == 'program':
        if e.children == []: # Allowing for empty programs
            return []
        else:
            return [s for stmt in parse_tree_to_list(e.children[0], None)
                    for s in (stmt if isinstance(stmt, list) else [stmt])]
    
    else:
        raise Exception('unhandled parse tree', e)

def token_str(token: Token, program_text: str) -> str:
    return program_text[token.start_pos:token.end_pos]

def meta_from_token(token: Token) -> Meta:
    meta = Meta()  # type: ignore[no-untyped-call,unused-ignore]
    meta.empty = False
    setattr(meta, 'filename', get_filename())
    assert (token.line is not None and token.column is not None
            and token.start_pos is not None and token.end_line is not None
            and token.end_column is not None and token.end_pos is not None)
    meta.line = token.line
    meta.column = token.column
    meta.start_pos = token.start_pos
    meta.end_line = token.end_line
    meta.end_column = token.end_column
    meta.end_pos = token.end_pos
    return meta

def parse_program_tree(parse_tree: Tree[Token]) -> list[Statement]:
    return cast(list[Statement], parse_tree_to_ast(parse_tree, None))

def reject_reserved_identifiers(parse_tree: Tree[Token],
                                program_text: str) -> None:
    """Reject a reserved keyword used as an identifier (issue #1032).

    The contextual LALR lexer relabels a keyword as IDENT in name/binding
    slots where the keyword terminal is not expected; the recursive-descent
    parser never does. Rejecting these IDENT tokens keeps the two parsers in
    sync -- a reserved word can never be an identifier under either.

    The experimental-imperative keyword vocabulary is reserved only when
    `--experimental-imperative` is on; with the flag off those words are
    ordinary identifiers (issue #473), so they are dropped from the reject
    set to match the recursive-descent parser.
    """
    reserved = reserved_ident_keywords
    if not get_experimental_imperative_enabled():
        reserved = reserved - experimental_ident_keywords
    for token in parse_tree.scan_values(
            lambda v: isinstance(v, Token)
            and v.type == 'IDENT'
            and v.value in reserved):
        raise ParseError(
            meta_from_token(token),
            'expected an identifier, not the reserved keyword\n\t'
            + token_str(token, program_text) + keyword_hint(token.value))

def parse(program_text: str,
          trace: "bool | VerboseLevel" = False,
          error_expected: bool = False,
          experimental_imperative: bool | None = None) -> "list[Statement]":
  previous_experimental_imperative = get_experimental_imperative_enabled()
  if experimental_imperative is None:
      experimental_imperative = get_experimental_imperative()
  set_experimental_imperative(experimental_imperative)
  try:
    # if trace:
    #     print('lexing!')
    # lexed = lark_parser.lex(program_text)
    # if trace:
    #     print('tokens: ')
    #     for word in lexed:
    #         print(repr(word))
    #     print('')
    if trace:
        print('parsing!')
    assert lark_parser is not None, "init_parser() must be called before parse()"
    parse_tree = lark_parser.parse(program_text)
    if trace:
        print('parse tree: ')
        print(parse_tree)
        print('')
    reject_reserved_identifiers(parse_tree, program_text)
    ast = parse_program_tree(parse_tree)
    if trace:
        print('abstract syntax tree: ')
        print(ast)
        print('')
    return ast

  except exceptions.UnexpectedCharacters as e:
      if error_expected:
          raise Exception()
      # The default lark lexer message is parser-internal noise (and
      # actively misleading for backslash: "Expected one of: DOT, ..."
      # reads as "you forgot a period"). Route through the shared
      # helper so `\` gets a Deduce-flavored hint and other stray
      # characters at least get a clean header. Raise the ParseError
      # directly (matching rec_desc_parser) so library/LSP callers can
      # read `.location` / `.message_body` instead of dropping into
      # the unstructured-exception traceback path.
      raise lark_unexpected_chars_to_parse_error(e, get_filename())
  except exceptions.UnexpectedToken as t:
      if error_expected:
          raise Exception()
      else:
          # Route through ParseError so library/LSP callers see a
          # structured diagnostic with `.location` / `.message_body`,
          # matching the recursive-descent parser. Without this, the
          # LSP/MCP `check_file` path falls into
          # `_format_unstructured_exception` and prints a Python
          # traceback for an ordinary syntax error (issue #933).
          hint = ''
          if t.token.type == '_NL_LPAR':
              hint = NEWLINE_CALL_HINT
          elif t.token.type == 'LESSTHAN':
              preceding = program_text[:t.token.start_pos]
              m = re.search(r'\bdefine\s+([^\W\d]\w*)\s*\Z', preceding)
              if m:
                  name = m.group(1)
                  hint = ('\n`define` does not take type parameters.'
                          ' For a generic value, put the type parameters'
                          ' on the right:\n'
                          '\tdefine ' + name + ' : fn <T> ... -> ... = generic T { ... }\n'
                          'or use `fun`/`recursive`:\n'
                          '\tfun ' + name + '<T>(...) { ... }\n'
                          '\trecursive ' + name + '<T>(...) -> ... { ... }')
          meta = meta_from_token(t.token)
          msg = ("error in parsing, unexpected token: "
                 + token_str(t.token, program_text) + '\n'
                 + "(The error may be immediately before this token.)"
                 + hint + keyword_hint(t.token.value))
          raise ParseError(meta, msg)
  finally:
      set_experimental_imperative(previous_experimental_imperative)
        
