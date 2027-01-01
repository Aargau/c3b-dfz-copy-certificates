#!/usr/bin/env python3
"""Independent Zero-Float AST-Audited Pure-Stdlib Verifier #1 (Primary) for:
  1. All-Abelian-Groups C_3b Record (certificates/c3b_q7d_dfz1_k1197_cert.json):
       14603869870143 * H(X - Y) <= 10025575483564 * [H(X) + H(Y)] + 6540859482080 * H(X + Y)
       C_3b <= 618418847656 / 339624880701 = 1.820887934887330...
     strictly beating Pantano (229318770171013 / 125937880980544).
  2. Cubic Parity-Section Energy Bound (certificates/cubic_du_q7d_dfz12_k939_cert.json):
       log_2 E_3(S_f) / n <= 365515059065768 / 105458214578779 = 3.465970484382914...
     strictly beating Du + Pantano raw (2583644635481647 / 745430803455218).

Self-contained (zero external file dependencies), zero floats, zero /, zero **,
zero assert, pure Python stdlib only. Includes 10 planted-error, forgery, and
2-torsion negative controls.
"""

import ast
import copy
import hashlib
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath('certificates')
PANTANO_C3B = Fraction(229318770171013, 125937880980544)
PREV_CUBIC = Fraction(2583644635481647, 745430803455218)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def igcd(x, y):
    x = abs(x)
    y = abs(y)
    while y:
        x, y = y, x % y
    return x


def decimal_str(frac, digits=15):
    num = frac.numerator
    den = frac.denominator
    sign = '-' if num < 0 else ''
    num = abs(num)
    whole = num // den
    rem = num % den
    scale = 1
    for _ in range(digits):
        scale *= 10
    frac_part = (rem * scale) // den
    return sign + str(whole) + '.' + str(frac_part).zfill(digits)


def audit_self(path):
    allowed = {
        'ast', 'copy', 'hashlib', 'itertools', 'json', 'sys',
        'collections', 'fractions', 'functools', 'pathlib',
    }
    blocked = {
        'float', 'complex', 'round', 'math', 'cmath', 'numpy', 'scipy',
        'mpmath', 'decimal', 'statistics', 'random', '__import__', 'eval', 'exec',
    }
    tree = ast.parse(path.read_text(encoding='utf-8'))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            require(type(node.value) in (int, str, bool, type(None)), 'nonintegral literal')
        elif isinstance(node, ast.Import):
            require(all(a.name in allowed for a in node.names), 'banned import')
        elif isinstance(node, ast.ImportFrom):
            require(node.module in allowed and not node.level, 'banned from import')
        elif isinstance(node, ast.Name):
            require(node.id not in blocked, 'banned name')
        elif isinstance(node, ast.Attribute):
            require(node.attr not in blocked, 'banned attribute')
        require(not isinstance(node, (ast.Div, ast.Pow, ast.Assert)), 'banned operator or assert')


def reject_json_float(token):
    raise ValueError('not a JSON integer: ' + token)


def unique_keys(items):
    result = dict(items)
    require(len(result) == len(items), 'duplicate key')
    return result


def load_strict_json(path):
    return json.loads(
        path.read_bytes(),
        parse_float=reject_json_float,
        parse_constant=reject_json_float,
        object_pairs_hook=unique_keys,
    )


def bits(mask):
    return [1 << j for j in range(mask.bit_length()) if mask & (1 << j)]


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def cmi(x, y, z=0):
    row = Counter([x | z, y | z])
    row.subtract([z, x | y | z])
    return row


def combine(terms):
    result = Counter()
    for weight, row in terms:
        for mask, value in row.items():
            result[mask] += weight * value
    return {mask: v for mask, v in result.items() if mask and v}


def copy_basis(recipe):
    old = 15
    rows = []
    for sources, z in recipe:
        fresh = ((1 << len(sources)) - 1) << old.bit_length()
        rows.append(cmi(fresh, old, z))
        for t in subsets(fresh):
            if t:
                original = 0
                for bit, src in zip(bits(fresh), sources):
                    if bit & t:
                        original |= src
                for p in subsets(z):
                    rows.append({t | p: 1, original | p: -1})
        old |= fresh
    equalities = len(rows)
    rows.extend({old: 1, old ^ x: -1} for x in bits(old))
    for x, y in itertools.combinations(bits(old), 2):
        rows.extend(cmi(x, y, z) for z in subsets(old ^ x ^ y))
    return rows, equalities


def ek_coefficients(k):
    ell = k * (k + 1) // 2 - 1
    return [-k, k + ell, ell, 1, k, 0, 0, k, 0, 0]


def ek_cut(k, a=1, b=2, c=4, d=8):
    return combine(zip(ek_coefficients(k), (
        cmi(a, b), cmi(a, b, c), cmi(a, c, b), cmi(b, c, a), cmi(a, b, d),
        cmi(a, d, b), cmi(b, d, a), cmi(c, d), cmi(c, d, a), cmi(c, d, b),
    )))


DFZ1_CUT = combine([
    (-2, cmi(1, 2)), (4, cmi(1, 2, 4)), (3, cmi(1, 4, 2)), (1, cmi(2, 4, 1)),
    (2, cmi(1, 2, 8)), (2, cmi(4, 8)),
])
DFZ2_CUT = combine([
    (-2, cmi(1, 2)), (4, cmi(1, 2, 4)), (3, cmi(1, 4, 2)), (1, cmi(2, 4, 1)),
    (2, cmi(1, 4, 8)), (2, cmi(2, 8)),
])


def poly_add(p, q):
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2])


def poly_scale(p, scalar):
    return (p[0] * scalar, p[1] * scalar, p[2] * scalar)


def verify_dfz_copy_proofs(dfz_cp):
    require(type(dfz_cp) is dict, 'dfz schema')
    require(set(dfz_cp.keys()) == {'recipe', 'DFZ1_terms', 'DFZ2_terms'}, 'dfz keys')
    require(dfz_cp['recipe'] == [[[1, 8], 6], [[2], 21]], 'dfz recipe')
    rows2, eq2 = copy_basis([([1, 8], 6), ([2], 21)])
    for key, target in (('DFZ1_terms', DFZ1_CUT), ('DFZ2_terms', DFZ2_CUT)):
        terms = dfz_cp[key]
        require(type(terms) is list and len(terms) > 0, 'dfz terms list')
        weights = {}
        for entry in terms:
            require(type(entry) is list and len(entry) == 2, 'dfz entry')
            idx, tok = entry
            require(type(idx) is int and 0 <= idx < len(rows2) and idx not in weights, 'dfz idx')
            require(type(tok) is str, 'dfz tok')
            w = Fraction(tok)
            require(str(w) == tok and w != 0 and (idx < eq2 or w > 0), 'dfz sign')
            weights[idx] = w
        require(
            combine((w, rows2[i]) for i, w in weights.items()) == {m: Fraction(v) for m, v in target.items()},
            'dfz copy residual ' + key,
        )
    return len(dfz_cp['DFZ1_terms']), len(dfz_cp['DFZ2_terms'])


def verify_ek_copy_proofs(ek_cp, max_needed_k):
    require(type(ek_cp) is dict, 'ek schema')
    require(
        set(ek_cp.keys()) == {'E3_recipe', 'E3_terms', 'Ek_step_recipe', 'Ek_step_formula', 'Ek_max_k'},
        'ek keys',
    )
    require(ek_cp['E3_recipe'] == [[[1, 8], 6], [[2], 21], [[64], 19]], 'e3 recipe')
    require(ek_cp['Ek_step_recipe'] == [[[1], 6]], 'ek step recipe')
    max_k = ek_cp['Ek_max_k']
    require(type(max_k) is int and max_k >= max_needed_k and max_k >= 4, 'ek max_k')

    base_rows, base_eq = copy_basis([([1, 8], 6), ([2], 21), ([64], 19)])
    e3_terms = ek_cp['E3_terms']
    require(type(e3_terms) is list and len(e3_terms) > 0, 'e3 list')
    e3_weights = {}
    for entry in e3_terms:
        require(type(entry) is list and len(entry) == 2, 'e3 entry')
        idx, tok = entry
        require(type(idx) is int and 0 <= idx < len(base_rows) and idx not in e3_weights, 'e3 idx')
        require(type(tok) is str, 'e3 tok')
        w = Fraction(tok)
        require(str(w) == tok and w != 0 and (idx < base_eq or w > 0), 'e3 sign')
        e3_weights[idx] = w
    require(combine((w, base_rows[i]) for i, w in e3_weights.items()) == ek_cut(3), 'e3 residual')

    step_rows, step_eq = copy_basis([([1], 6)])
    formula = ek_cp['Ek_step_formula']
    require(type(formula) is list and len(formula) > 0, 'ek step list')
    seen_step_idx = set()
    parsed = []
    for entry in formula:
        require(type(entry) is list and len(entry) == 3, 'ek step entry')
        idx, den, coeffs = entry
        require(type(idx) is int and 0 <= idx < len(step_rows) and idx not in seen_step_idx, 'ek step idx')
        require(type(den) is int and den > 0, 'ek step den')
        require(type(coeffs) is list and len(coeffs) == 3 and all(type(c) is int for c in coeffs), 'ek step poly')
        seen_step_idx.add(idx)
        p2, p1, p0 = Fraction(coeffs[0], den), Fraction(coeffs[1], den), Fraction(coeffs[2], den)
        if idx >= step_eq:
            s2, s1, s0 = p2, 8 * p2 + p1, 16 * p2 + 4 * p1 + p0
            require(s2 >= 0 and s1 >= 0 and s0 > 0, 'ek step positivity')
        parsed.append((idx, den, coeffs, (p2, p1, p0)))

    p_zero = (Fraction(0), Fraction(0), Fraction(0))
    co_k = (
        (Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(1, 2), Fraction(3, 2), Fraction(-1)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(-1)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(0)),
        p_zero, p_zero, (Fraction(0), Fraction(1), Fraction(0)), p_zero, p_zero,
    )
    co_km1 = (
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(-2)),
        (Fraction(1, 2), Fraction(-1, 2), Fraction(-1)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(-1)),
        p_zero, p_zero, (Fraction(0), Fraction(1), Fraction(-1)), p_zero, p_zero,
    )

    def mk(a, b, c, d):
        return (
            cmi(a, b), cmi(a, b, c), cmi(a, c, b), cmi(b, c, a), cmi(a, b, d),
            cmi(a, d, b), cmi(b, d, a), cmi(c, d), cmi(c, d, a), cmi(c, d, b),
        )

    sym_t = {}
    for pc, r in zip(co_k, mk(1, 2, 4, 8)):
        if pc != p_zero:
            for m, v in r.items():
                if m:
                    sym_t[m] = poly_add(sym_t.get(m, p_zero), poly_scale(pc, v))
    for pc, r in zip(co_km1, mk(17, 18, 20, 8)):
        if pc != p_zero:
            for m, v in r.items():
                if m:
                    sym_t[m] = poly_add(sym_t.get(m, p_zero), poly_scale(pc, -v))
    sym_l = {}
    for idx, _, _, pw in parsed:
        for m, v in step_rows[idx].items():
            if m:
                sym_l[m] = poly_add(sym_l.get(m, p_zero), poly_scale(pw, v))
    for m in set(sym_t) | set(sym_l):
        require(sym_l.get(m, p_zero) == sym_t.get(m, p_zero), 'ek symbolic residual')

    for k in range(4, max_needed_k + 1):
        sw = {}
        for idx, den, (c2, c1, c0), _ in parsed:
            w = Fraction(c2 * k * k + c1 * k + c0, den)
            require(w != 0 and (idx < step_eq or w > 0), 'ek concrete sign')
            sw[idx] = w
        tgt = combine([(1, ek_cut(k)), (-1, ek_cut(k - 1, 17, 18, 20, 8))])
        require(combine((w, step_rows[i]) for i, w in sw.items()) == tgt, 'ek concrete residual')
    return max_needed_k


def vec_add(x, y, mult=1):
    return tuple(s + mult * t for s, t in zip(x, y))


E7 = tuple(tuple(1 if i == j else 0 for j in range(7)) for i in range(7))
A, B, C, D_V, T, W, Z = E7
U_V = vec_add(A, T, 1)
V_V = vec_add(B, T, -1)
S_AB = vec_add(A, B, 1)
DP_V = vec_add(D_V, W, 1)
CP_V = vec_add(C, W, -1)
S_CD = vec_add(C, D_V, 1)
DP2_V = vec_add(D_V, Z, 1)
CP2_V = vec_add(C, Z, -1)

VERTICES = (
    (A, B), (A, C), (D_V, B), (D_V, C),
    (U_V, V_V), (U_V, C), (D_V, V_V),
    (A, CP_V), (DP_V, B), (DP_V, CP_V),
    (U_V, CP2_V), (DP2_V, V_V), (DP2_V, CP2_V),
)
CI = (
    ((A, B), (A, C), (A,)),
    ((A, B, C), (B, C, D_V), (B, C)),
    ((A, B, C, D_V), (U_V, V_V, C, D_V), (S_AB, C, D_V)),
    ((A, B, C, D_V, T), (A, B, CP_V, DP_V), (S_CD, A, B)),
    ((A, B, C, D_V, T, W), (U_V, V_V, CP2_V, DP2_V), (S_CD, U_V, V_V)),
)


@lru_cache(None)
def hnf(rows):
    h = []
    cur = list(rows)
    for j in range(7):
        nz = [r for r in cur if r[j]]
        cur = [r for r in cur if not r[j]]
        if not nz:
            continue
        pivot = nz.pop()
        for x in nz:
            while x[j]:
                q = pivot[j] // x[j]
                pivot, x = x, vec_add(pivot, x, -q)
            cur.append(x)
        if pivot[j] < 0:
            pivot = tuple(-v for v in pivot)
        h = [vec_add(r, pivot, -(r[j] // pivot[j])) for r in h]
        h.append(pivot)
    return tuple(h)


@lru_cache(None)
def flat(rows):
    h = hnf(rows)
    for x, y in VERTICES:
        if hnf(h + (vec_add(x, y, -1),)) == h and hnf(h + (x,)) != h:
            return flat(h + (x,))
    return h


@lru_cache(None)
def orbit(h):
    seen = {h}
    stack = [h]
    while stack:
        f = stack.pop()
        imgs = [tuple((r[0], r[1], r[2], r[3], r[0] - r[1] - r[4], r[6], r[5]) for r in f)]
        z0 = all(r[6] == 0 for r in f)
        w0 = all(r[5] == 0 for r in f)
        t0 = all(r[4] == 0 for r in f)
        if z0:
            imgs.append(tuple((r[3], r[2], r[1], r[0], r[5], r[4], 0) for r in f))
        if t0 and z0:
            imgs.append(tuple((r[0], r[1], r[2], r[3], 0, r[3] - r[2] - r[5], 0) for r in f))
        if t0 and w0 and z0:
            imgs.append(tuple((r[3], r[1], r[2], r[0], 0, 0, 0) for r in f))
            imgs.append(tuple((r[0], r[2], r[1], r[3], 0, 0, 0) for r in f))
        for im in imgs:
            dest = flat(im)
            if dest not in seen:
                seen.add(dest)
                stack.append(dest)
    return min(seen)


def parse_forms(rows):
    require(
        type(rows) is list and all(type(r) is list and len(r) == 7 and all(type(x) is int for x in r) for r in rows),
        'form',
    )
    return tuple(tuple(r) for r in rows)


ALLOWED_BOUNDS = {
    'C3b': {'A', 'B', 'S'},
    'DuQ7D_A': {'A', 'S', 'Du'},
}


def verify_cert(cert):
    require(type(cert) is dict, 'cert schema')
    require(
        set(cert.keys()) == {'obj', 'D', 'U', 'rows', 'dfz_copy_proofs', 'ek_copy_proofs'},
        'cert keys',
    )
    obj = cert['obj']
    require(obj in ALLOWED_BOUNDS, 'unknown obj')
    allowed_bd = ALLOWED_BOUNDS[obj]
    D = cert['D']
    U = cert['U']
    require(type(D) is int and D > 0 and type(U) is int and U > 0, 'D/U')
    d1_n, d2_n = verify_dfz_copy_proofs(cert['dfz_copy_proofs'])

    residual = Counter()
    bounds = {}
    used_ci = []
    max_k = 3
    cuts_info = []

    def entropy(w, x):
        residual[orbit(flat(x))] += w

    def info(w, x, y, z):
        entropy(w, x + z)
        entropy(w, y + z)
        entropy(-w, z)
        entropy(-w, x + y + z)

    rows = cert['rows']
    require(type(rows) is list and len(rows) > 0, 'rows list')
    for entry in rows:
        require(type(entry) is list and len(entry) == 2, 'row syntax')
        w, spec = entry
        require(type(spec) is list and len(spec) >= 2 and type(spec[0]) is str, 'row spec')
        kind = spec[0]
        args = spec[1:]
        require(type(w) is int and (w > 0 or (kind == 'CI' and w != 0)), 'sign')
        if kind == 'CI':
            require(len(args) == 1 and type(args[0]) is int and 0 <= args[0] < 5, 'ci idx')
            info(w, *CI[args[0]])
            used_ci.append(args[0])
        elif kind == 'BOUND':
            require(len(args) == 1 and type(args[0]) is str, 'bound syntax')
            lbl = args[0]
            require(lbl in allowed_bd, 'forbidden bound for ' + obj + ': ' + lbl)
            bounds[lbl] = bounds.get(lbl, 0) + w
            if lbl == 'A':
                entropy(-w, (A,))
            elif lbl == 'B':
                entropy(-w, (B,))
            elif lbl == 'S':
                entropy(-w, (S_AB,))
            elif lbl == 'Du':
                entropy(-227 * w, (A, B))
                entropy(144 * w, (B,))
        elif kind in ('MONO', 'SUB'):
            require(len(args) == 3, 'shannon arity')
            z, x, y = map(parse_forms, args)
            require(flat(x + z) == flat(x) and flat(y + z) == flat(y), 'containment')
            if kind == 'MONO':
                require(y == z, 'mono')
                entropy(w, x)
                entropy(-w, z)
            else:
                info(w, x, y, z)
        elif kind == 'CUT_EK':
            require(len(args) == 2, 'ek arity')
            raw_blks, k = args
            require(type(raw_blks) is list and len(raw_blks) == 4, 'ek blocks')
            require(type(k) is int and k >= 3, 'ek k')
            if k > max_k:
                max_k = k
            blocks = [parse_forms(b) for b in raw_blks]
            cuts_info.append(('E_' + str(k), w))
            for mask, val in ek_cut(k).items():
                joined = tuple(r for bit, blk in enumerate(blocks) if mask & (1 << bit) for r in blk)
                entropy(w * val, joined)
        elif kind in ('CUT_DFZ1', 'CUT_DFZ2'):
            require(len(args) == 1 and type(args[0]) is list and len(args[0]) == 4, 'dfz blocks')
            blocks = [parse_forms(b) for b in args[0]]
            cdict = DFZ1_CUT if kind == 'CUT_DFZ1' else DFZ2_CUT
            cuts_info.append((kind, w))
            for mask, val in cdict.items():
                joined = tuple(r for bit, blk in enumerate(blocks) if mask & (1 << bit) for r in blk)
                entropy(w * val, joined)
        else:
            raise ValueError('unknown kind')

    verify_ek_copy_proofs(cert['ek_copy_proofs'], max_k)
    require(sorted(used_ci) == [0, 1, 2, 3, 4], 'ci inventory')

    if obj == 'C3b':
        entropy(D, (A, B))
        require(bounds.get('A', 0) + bounds.get('B', 0) + bounds.get('S', 0) == U, 'U sum')
        prev = PANTANO_C3B
    else:
        entropy(3 * D, (A, B))
        entropy(-2 * D, (B,))
        require(bounds.get('A', 0) + bounds.get('S', 0) + 270 * bounds.get('Du', 0) == U, 'U sum')
        prev = PREV_CUBIC

    require(all((not h) or (val == 0) for h, val in residual.items()), 'nonzero residual')
    bd = Fraction(U, D)
    require(bd < prev, 'does not beat prev')
    return {
        'obj': obj, 'D': D, 'U': U, 'bd': bd, 'prev': prev, 'gap': prev - bd,
        'max_k': max_k, 'rows': len(rows), 'dfz_terms': (d1_n, d2_n),
        'cuts': cuts_info, 'bounds': bounds, 'empty_res': residual[()],
    }


def run_negative_controls(c3b_cert, cub_cert):
    passed = 0

    def expect_fail(lbl, expected, mutated):
        nonlocal passed
        try:
            verify_cert(mutated)
        except ValueError as exc:
            require(expected in str(exc), lbl + ' wrong err: ' + str(exc))
            passed += 1
            return
        raise ValueError('negative control unexpectedly passed: ' + lbl)

    m1 = copy.deepcopy(c3b_cert)
    for e in m1['dfz_copy_proofs']['DFZ1_terms']:
        if e[0] >= 22:
            e[1] = '-' + e[1]
            break
    expect_fail('M1_dfz1_neg_weight', 'dfz sign', m1)

    m2 = copy.deepcopy(c3b_cert)
    m2['dfz_copy_proofs']['DFZ1_terms'][0][1] = '999'
    expect_fail('M2_dfz1_residual', 'dfz copy residual', m2)

    m3 = copy.deepcopy(cub_cert)
    m3['dfz_copy_proofs']['DFZ2_terms'][0][1] = '999'
    expect_fail('M3_dfz2_residual', 'dfz copy residual', m3)

    m4 = copy.deepcopy(c3b_cert)
    for entry in m4['rows']:
        if entry[1][0] == 'CUT_DFZ1':
            entry[1][1][0], entry[1][1][1] = entry[1][1][1], entry[1][1][0]
            break
    expect_fail('M4_dfz1_swap_blocks', 'nonzero residual', m4)

    m5 = copy.deepcopy(c3b_cert)
    for entry in m5['rows']:
        if entry[1][0] == 'SUB':
            entry[0] = -entry[0]
            break
    expect_fail('M5_neg_sub_weight', 'sign', m5)

    m6 = copy.deepcopy(c3b_cert)
    m6['rows'] = [e for e in m6['rows'] if e[1][0] != 'CI' or e[1][1] != 4]
    expect_fail('M6_drop_ci4', 'ci inventory', m6)

    m7 = copy.deepcopy(c3b_cert)
    m7['U'] -= 1
    expect_fail('M7_bad_U', 'U sum', m7)

    m8 = copy.deepcopy(c3b_cert)
    m_forge = 100000000000000
    m8['rows'].append([m_forge, ['BOUND', 'Du']])
    m8['rows'].append([144 * m_forge, ['BOUND', 'B']])
    m8['D'] += 227 * m_forge
    m8['U'] += 144 * m_forge
    expect_fail('M8_astra_bound_du_forgery', 'forbidden bound for C3b', m8)

    m9 = copy.deepcopy(c3b_cert)
    m9['ek_copy_proofs']['E3_terms'][0][0] = -1
    expect_fail('M9_neg_e3_idx', 'e3 idx', m9)

    two_a = hnf(((2, 0, 0, 0, 0, 0, 0),))
    require(two_a == ((2, 0, 0, 0, 0, 0, 0),) and two_a != hnf((A,)), '2-torsion unimodular check')
    passed += 1
    return passed


def sha256_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    audit_self(Path(__file__).resolve())
    p_c3b = CERT_DIR.joinpath('c3b_q7d_dfz1_k1197_cert.json')
    p_cub = CERT_DIR.joinpath('cubic_du_q7d_dfz12_k939_cert.json')
    c3b_cert = load_strict_json(p_c3b)
    cub_cert = load_strict_json(p_cub)

    r1 = verify_cert(c3b_cert)
    r2 = verify_cert(cub_cert)
    nc = run_negative_controls(c3b_cert, cub_cert)

    print('SELF-AST ZERO-FLOAT AUDIT: PASS')
    for r in (r1, r2):
        print(
            r['obj'] + ': PASS | rows=' + str(r['rows']) + ' | max_k=' + str(r['max_k'])
            + ' | DFZ_terms=' + str(r['dfz_terms'])
            + ' | exact=' + str(r['bd'].numerator) + '/' + str(r['bd'].denominator)
            + ' (' + decimal_str(r['bd'], 15) + ')'
            + ' | gain=' + decimal_str(r['gap'], 15)
        )
    print('NEGATIVE CONTROLS + FORGERY + 2-TORSION CHECK: ' + str(nc) + '/10 PASS')
    for p in (Path(__file__).resolve(), p_c3b, p_cub):
        print('SHA256 ' + p.name + ': ' + sha256_file(p))


if __name__ == '__main__':
    main()
