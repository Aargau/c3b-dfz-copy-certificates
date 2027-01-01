#!/usr/bin/env python3
"""Independent Cleanroom Zero-Float Verifier #2 (Rightmost-Pivot HNF + Matrix Symmetries).

Shares NO code with verify_c3b_dfz_primary.py. Independently reconstructs:
  - Copy-Lemma equalities and elemental Shannon inequalities from first principles
  - Rightmost-pivot unimodular Z-row-echelon elimination (preserving all torsion)
  - Explicit 7x7 unimodular involution symmetry matrices with coordinate guards
  - Exact zero orbit residual and strict rational comparison for both certificates.
"""

import ast
import itertools
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath('certificates')


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def ast_audit(path):
    allowed = {'ast', 'itertools', 'json', 'collections', 'fractions', 'pathlib'}
    tree = ast.parse(path.read_text(encoding='utf-8'))
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant):
            check(type(n.value) in (int, str, bool, type(None)), 'float literal')
        elif isinstance(n, ast.Import):
            check(all(a.name in allowed for a in n.names), 'import')
        elif isinstance(n, ast.ImportFrom):
            check(n.module in allowed and not n.level, 'from import')
        check(not isinstance(n, (ast.Div, ast.Pow, ast.Assert)), 'op/assert')


def strict_load(path):
    def no_f(tok):
        raise ValueError('float token: ' + tok)
    def no_dup(pairs):
        d = dict(pairs)
        check(len(d) == len(pairs), 'dup key')
        return d
    return json.loads(path.read_bytes(), parse_float=no_f, parse_constant=no_f, object_pairs_hook=no_dup)


def parse_block(raw):
    check(type(raw) is list, 'block list')
    out = []
    for r in raw:
        check(type(r) is list and len(r) == 7 and all(type(x) is int for x in r), 'form dim7 int')
        out.append(tuple(r))
    return out


# --- Independent Rightmost-Pivot Unimodular Z-HNF ---
def rhnf(rows):
    for r in rows:
        check(len(r) == 7 and all(type(x) is int for x in r), 'rhnf dim7')
    mat = [list(r) for r in rows if any(r)]
    pivots = []
    for col in range(6, -1, -1):
        nz = [i for i in range(len(mat)) if mat[i][col] != 0]
        if not nz:
            continue
        # Repeated Euclidean reduction using smallest nonzero |entry|
        while len(nz) > 1:
            p = min(nz, key=lambda i: abs(mat[i][col]))
            pv = mat[p][col]
            for i in nz:
                if i != p:
                    q = mat[i][col] // pv
                    mat[i] = [a - q * b for a, b in zip(mat[i], mat[p])]
            nz = [i for i in range(len(mat)) if mat[i][col] != 0]
        p = nz[0]
        row = mat.pop(p)
        if row[col] < 0:
            row = [-x for x in row]
        for idx in range(len(pivots)):
            q = pivots[idx][col] // row[col]
            if q:
                pivots[idx] = [a - q * b for a, b in zip(pivots[idx], row)]
        pivots.append(row)
    return tuple(tuple(r) for r in pivots)


def sub_v(u, v):
    return tuple(a - b for a, b in zip(u, v))


def add_v(u, v):
    return tuple(a + b for a, b in zip(u, v))


E = [tuple(1 if i == j else 0 for j in range(7)) for i in range(7)]
A, B, C, D, T, W, Z = E
U, V = add_v(A, T), sub_v(B, T)
CP, DP = sub_v(C, W), add_v(D, W)
CP2, DP2 = sub_v(C, Z), add_v(D, Z)
SAB, SCD = add_v(A, B), add_v(C, D)

VERTS = [
    (A, B), (A, C), (D, B), (D, C),
    (U, V), (U, C), (D, V),
    (A, CP), (DP, B), (DP, CP),
    (U, CP2), (DP2, V), (DP2, CP2),
]

CIS = [
    ([A, B], [A, C], [A]),
    ([A, B, C], [B, C, D], [B, C]),
    ([A, B, C, D], [U, V, C, D], [SAB, C, D]),
    ([A, B, C, D, T], [A, B, CP, DP], [SCD, A, B]),
    ([A, B, C, D, T, W], [U, V, CP2, DP2], [SCD, U, V]),
]

# Explicit 7x7 symmetry pullback matrices + guard column lists
SYMS = [
    ([[1,0,0,0,1,0,0],[0,1,0,0,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,-1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]], []),
    ([[0,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1]], [6]),
    ([[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,-1,0],[0,0,0,1,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,-1,0],[0,0,0,0,0,0,1]], [4, 6]),
    ([[0,0,0,1,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]], [4, 5, 6]),
    ([[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]], [4, 5, 6]),
]


def mat_mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(7)) for j in range(7)] for i in range(7)]


def row_mul(r, M):
    return tuple(sum(r[k] * M[k][j] for k in range(7)) for j in range(7))


# Verify every symmetry matrix is an involution on Z^7!
I7 = [[1 if i == j else 0 for j in range(7)] for i in range(7)]
for M, _ in SYMS:
    check(mat_mul(M, M) == I7, 'sym not involution')


CLOSE_CACHE = {}
def close_flat(rows):
    key = rhnf(rows)
    if key in CLOSE_CACHE:
        return CLOSE_CACHE[key]
    cur = key
    changed = True
    while changed:
        changed = False
        for x, y in VERTS:
            if rhnf(cur + (sub_v(x, y),)) == cur:
                nxt = rhnf(cur + (x,))
                if nxt != cur:
                    cur = nxt
                    changed = True
    CLOSE_CACHE[key] = cur
    return cur


ORB_CACHE = {}
def canon_orbit(f):
    f = close_flat(f)
    if f in ORB_CACHE:
        return ORB_CACHE[f]
    seen = {f}
    q = [f]
    while q:
        cur = q.pop()
        for M, guards in SYMS:
            if all(r[c] == 0 for r in cur for c in guards):
                img = close_flat([row_mul(r, M) for r in cur])
                if img not in seen:
                    seen.add(img)
                    q.append(img)
    rep = min(seen)
    for x in seen:
        ORB_CACHE[x] = rep
    return rep


# --- Independent Copy-Lemma Engine ---
def cmi_mask(x, y, z):
    d = Counter()
    d[x | z] += 1
    d[y | z] += 1
    d[z] -= 1
    d[x | y | z] -= 1
    return {k: v for k, v in d.items() if k and v}


def build_copy_rows(recipe):
    n_cur = 4
    rows = []
    for srcs, cond in recipe:
        k = len(srcs)
        old_mask = (1 << n_cur) - 1
        fresh_bits = [1 << (n_cur + j) for j in range(k)]
        fresh_mask = sum(fresh_bits)
        rows.append(cmi_mask(fresh_mask, old_mask, cond))
        # Generate subsets of fresh_mask and cond explicitly in matching order
        def desc_subsets(m):
            x = m
            while x:
                yield x
                x = (x - 1) & m
            yield 0
        for t in desc_subsets(fresh_mask):
            if not t:
                continue
            orig = 0
            for fb, s in zip(fresh_bits, srcs):
                if t & fb:
                    orig |= s
            for p in desc_subsets(cond):
                rows.append({t | p: 1, orig | p: -1})
        n_cur += k
    n_eq = len(rows)
    full = (1 << n_cur) - 1
    all_bits = [1 << j for j in range(n_cur)]
    for b in all_bits:
        rows.append({full: 1, full ^ b: -1})
    for b1, b2 in itertools.combinations(all_bits, 2):
        rem = full ^ b1 ^ b2
        x = rem
        while True:
            rows.append(cmi_mask(b1, b2, x))
            if x == 0:
                break
            x = (x - 1) & rem
    return rows, n_eq


def combine_frac(pairs):
    acc = Counter()
    for w, row in pairs:
        for k, v in row.items():
            if k:
                acc[k] += w * v
    return {k: v for k, v in acc.items() if v != 0}


def ek_dict(k, a=1, b=2, c=4, d=8):
    ell = k * (k + 1) // 2 - 1
    terms = [
        (-k, cmi_mask(a, b, 0)),
        (k + ell, cmi_mask(a, b, c)),
        (ell, cmi_mask(a, c, b)),
        (1, cmi_mask(b, c, a)),
        (k, cmi_mask(a, b, d)),
        (k, cmi_mask(c, d, 0)),
    ]
    return combine_frac(terms)


DFZ1 = combine_frac([
    (-2, cmi_mask(1, 2, 0)), (4, cmi_mask(1, 2, 4)), (3, cmi_mask(1, 4, 2)),
    (1, cmi_mask(2, 4, 1)), (2, cmi_mask(1, 2, 8)), (2, cmi_mask(4, 8, 0)),
])
DFZ2 = combine_frac([
    (-2, cmi_mask(1, 2, 0)), (4, cmi_mask(1, 2, 4)), (3, cmi_mask(1, 4, 2)),
    (1, cmi_mask(2, 4, 1)), (2, cmi_mask(1, 4, 8)), (2, cmi_mask(2, 8, 0)),
])


def replay_cert(path, expected_obj, prev_frac):
    cert = strict_load(path)
    check(cert['obj'] == expected_obj, 'obj mismatch')
    D, U = cert['D'], cert['U']
    check(type(D) is int and D > 0 and type(U) is int and U > 0, 'D/U')

    # 1. Verify DFZ1 & DFZ2 copy proofs
    dfz_cp = cert['dfz_copy_proofs']
    check(dfz_cp['recipe'] == [[[1, 8], 6], [[2], 21]], 'dfz recipe')
    rows2, eq2 = build_copy_rows([([1, 8], 6), ([2], 21)])
    for key, tgt in (('DFZ1_terms', DFZ1), ('DFZ2_terms', DFZ2)):
        seen = set()
        pairs = []
        for idx, tok in dfz_cp[key]:
            check(type(idx) is int and 0 <= idx < len(rows2) and idx not in seen, 'dfz idx')
            seen.add(idx)
            w = Fraction(tok)
            check(w != 0 and (idx < eq2 or w > 0), 'dfz sign')
            pairs.append((w, rows2[idx]))
        check(combine_frac(pairs) == {k: Fraction(v) for k, v in tgt.items()}, 'dfz res ' + key)

    # 2. Verify E_3 + concrete E_k up to Ek_max_k
    ek_cp = cert['ek_copy_proofs']
    check(ek_cp['E3_recipe'] == [[[1, 8], 6], [[2], 21], [[64], 19]], 'e3 recipe')
    check(ek_cp['Ek_step_recipe'] == [[[1], 6]], 'step recipe')
    rows3, eq3 = build_copy_rows([([1, 8], 6), ([2], 21), ([64], 19)])
    seen3 = set()
    p3 = []
    for idx, tok in ek_cp['E3_terms']:
        check(type(idx) is int and 0 <= idx < len(rows3) and idx not in seen3, 'e3 idx')
        seen3.add(idx)
        w = Fraction(tok)
        check(w != 0 and (idx < eq3 or w > 0), 'e3 sign')
        p3.append((w, rows3[idx]))
    check(combine_frac(p3) == {k: Fraction(v) for k, v in ek_dict(3).items()}, 'e3 res')

    rows1, eq1 = build_copy_rows([([1], 6)])
    max_k = ek_cp['Ek_max_k']
    for k in range(4, max_k + 1):
        pk = []
        seenk = set()
        for idx, den, (c2, c1, c0) in ek_cp['Ek_step_formula']:
            check(type(idx) is int and 0 <= idx < len(rows1) and idx not in seenk, 'step idx')
            seenk.add(idx)
            w = Fraction(c2 * k * k + c1 * k + c0, den)
            check(w != 0 and (idx < eq1 or w > 0), 'step sign')
            pk.append((w, rows1[idx]))
        tgt = combine_frac([(Fraction(1), ek_dict(k)), (Fraction(-1), ek_dict(k - 1, 17, 18, 20, 8))])
        check(combine_frac(pk) == tgt, 'step res k=' + str(k))

    # 3. Replay all certificate rows with strict objective bound allowlist
    allow = {'A', 'B', 'S'} if expected_obj == 'C3b' else {'A', 'S', 'Du'}
    res = Counter()
    bds = Counter()
    cis = []
    used_max_k = 3

    def ent(w, fs):
        res[canon_orbit(fs)] += w

    for w, spec in cert['rows']:
        kind = spec[0]
        check(type(w) is int and (w > 0 or (kind == 'CI' and w != 0)), 'row sign')
        if kind == 'CI':
            check(len(spec) == 2 and type(spec[1]) is int, 'ci arity')
            i = spec[1]
            check(0 <= i < 5, 'ci')
            X, Y, Z_ = CIS[i]
            ent(w, X + Z_); ent(w, Y + Z_); ent(-w, Z_); ent(-w, X + Y + Z_)
            cis.append(i)
        elif kind == 'BOUND':
            check(len(spec) == 2 and type(spec[1]) is str, 'bound arity')
            lbl = spec[1]
            check(lbl in allow, 'bound allowlist')
            bds[lbl] += w
            if lbl == 'A': ent(-w, [A])
            elif lbl == 'B': ent(-w, [B])
            elif lbl == 'S': ent(-w, [SAB])
            elif lbl == 'Du': ent(-227 * w, [A, B]); ent(144 * w, [B])
        elif kind in ('MONO', 'SUB'):
            check(len(spec) == 4, 'shannon arity')
            z = parse_block(spec[1])
            x = parse_block(spec[2])
            y = parse_block(spec[3])
            check(close_flat(x + z) == close_flat(x) and close_flat(y + z) == close_flat(y), 'contain')
            if kind == 'MONO':
                check(y == z, 'mono')
                ent(w, x); ent(-w, z)
            else:
                ent(w, x); ent(w, y); ent(-w, z); ent(-w, x + y)
        elif kind == 'CUT_EK':
            check(len(spec) == 3 and type(spec[1]) is list and len(spec[1]) == 4, 'ek blocks4')
            blks = [parse_block(b) for b in spec[1]]
            k = spec[2]
            check(type(k) is int and 3 <= k <= max_k, 'k range')
            if k > used_max_k:
                used_max_k = k
            for m, val in ek_dict(k).items():
                joined = [r for bit, blk in enumerate(blks) if m & (1 << bit) for r in blk]
                ent(w * val, joined)
        elif kind in ('CUT_DFZ1', 'CUT_DFZ2'):
            check(len(spec) == 2 and type(spec[1]) is list and len(spec[1]) == 4, 'dfz blocks4')
            blks = [parse_block(b) for b in spec[1]]
            cd = DFZ1 if kind == 'CUT_DFZ1' else DFZ2
            for m, val in cd.items():
                joined = [r for bit, blk in enumerate(blks) if m & (1 << bit) for r in blk]
                ent(w * val, joined)
        else:
            raise ValueError('bad kind ' + kind)

    check(sorted(cis) == [0, 1, 2, 3, 4], 'ci set')
    if expected_obj == 'C3b':
        ent(D, [A, B])
        check(bds['A'] + bds['B'] + bds['S'] == U, 'U sum C3b')
    else:
        ent(3 * D, [A, B]); ent(-2 * D, [B])
        check(bds['A'] + bds['S'] + 270 * bds['Du'] == U, 'U sum DuQ7D')

    check(all((not o) or (v == 0) for o, v in res.items()), 'nonzero residual')
    bd = Fraction(U, D)
    check(bd < prev_frac, 'does not beat prev')
    print(
        'CLEANROOM PASS [' + expected_obj + ']: '
        + str(bd.numerator) + '/' + str(bd.denominator)
        + ' (rows=' + str(len(cert['rows'])) + ', used_max_k=' + str(used_max_k)
        + ', nonempty_orbits=' + str(sum(1 for o in res if o)) + ')'
    )


def main():
    ast_audit(Path(__file__).resolve())
    replay_cert(CERT_DIR.joinpath('c3b_q7d_dfz1_k1197_cert.json'), 'C3b', Fraction(229318770171013, 125937880980544))
    replay_cert(CERT_DIR.joinpath('cubic_du_q7d_dfz12_k939_cert.json'), 'DuQ7D_A', Fraction(2583644635481647, 745430803455218))


if __name__ == '__main__':
    main()
