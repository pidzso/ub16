"""Supplementary check for the paper "Leaves and branch points in the shadows
of a cycle".

1. Reconstructs the six lattice cycles of the paper (N1, N2, E333, Simms'
   cycle, P234, P244) from their start points and direction strings and
   verifies, in exact integer arithmetic, the properties of them stated in the
   paper:

  * the walk closes, has unit steps and visits distinct points;
  * the closed polygon is simple (any two of its segments meet only in a
    shared endpoint of consecutive segments);
  * each shadow, as a point set, is the drawing of its shadow graph, the plane
    graph formed by the projected points and the projected non-degenerate
    steps (two projected segments meet only in a common endpoint);
  * each shadow is a path or a tree as stated, with the stated numbers of
    points and segments, branch points, degrees and leaves;
  * the path shadows of N1 and N2 visit the points in the printed order;
  * the coordinate ranges are as stated, Simms' cycle passes through (1, 1, 1)
    and the xy-shadow of N2 consists of all 16 points of {0, 1, 2, 3}^2;
  * the direction strings agree with those printed in the paper (with the
    spaces that only group the letters).
  It also checks the arms at each branch point against a stored list, except
  for P244.

2. Checks Table 1: the step numbers and the points A, B, C of each row, and the
   two facts (i) and (ii) stated after it, for all steps of the slab.

3. Carries out the construction of Lemma 5.1 for 98 choices of the numbers of
   new branch points of degrees three and four in the three shadows, and checks
   that the result is a lattice cycle whose three shadows are trees with exactly
   the required branch points and leaves. These are examples, not a proof of the
   lemma. As a control, the construction without the detour on the step over B
   must fail.

Letters: X, Y, Z add 1 to x, y, z; x, y, z subtract 1.
Shadow 0 is the yz-shadow, the set of points (y, z), shadow 1 the xz-shadow,
the set of points (x, z), and shadow 2 the xy-shadow, the set of points (x, y).

Run: python ub16_check.py   (exit status 0 if every check passes, 1 otherwise)
Option --tikz prints the shadow edges as TikZ commands.
"""

import random
import sys
from fractions import Fraction
from itertools import combinations

STEP = {'X': (1, 0, 0), 'x': (-1, 0, 0), 'Y': (0, 1, 0), 'y': (0, -1, 0),
        'Z': (0, 0, 1), 'z': (0, 0, -1)}

# name: (start point, direction string)
CYCLES = {
    'Simms': ((0, 0, 2), 'YXXyzzYxYXZZxzyxYzyyZXZx'),
    'N1': ((0, 0, 1), 'YzXXYxxZYzYZZyZyXYXzXZXzYzzyxZxxyXXzyXZyZZYxzYxyZxxyzz'),
    'N2': ((0, 0, 0), 'XZXZxxZYXZYXyzXyzzzYxYXZYZyZxYZxzxyzYXXzyxzyxy'),
    'E333': ((0, 1, 0), 'XYxZZXzXzyZyxZZXzYZYxyzxyzYz'),
    'P234': ((0, 1, 0), 'XYxYZZZyXzyXYZYzxzXzyyZxyZZYxyzzYz'),
    'P244': ((0, 2, 0), 'YZZyZZXyxyzzzzYXZYXXyxzyZZxZXZYXYxzxzYXzxzyx'),
}

# The direction strings of all cycles as printed in the paper (spaces only
# group the letters).
PRINTED = {
    'Simms': 'YXXyzz YxYXZZ xzyxYz yyZXZx',
    'N1': 'YzXXYx xZYzYZ ZyZyXY XzXZXz YzzyxZ xxyXXz yXZyZZ YxzYxy Zxxyzz',
    'N2': 'XZXZxx ZYXZYX yzXyzz zYxYXZ YZyZxY Zxzxyz YXXzyx zyxy',
    'E333': 'XYxZZX zXzyZy xZZXzY ZYxyzx yzYz',
    'P234': 'XYxYZZ ZyXzyX YZYzxz XzyyZx yZZYxy zzYz',
    'P244': 'YZZyZZ Xyxyzz zzYXZY XXyxzy ZZxZXZ YXYxzx zYXzxz yx',
}

# Independent point lists for N2 and N1 (as found by the computer search).
POINTS = {
    'N2': "0,0,0 1,0,0 1,0,1 2,0,1 2,0,2 1,0,2 0,0,2 0,0,3 0,1,3 1,1,3 1,1,4 "
          "1,2,4 2,2,4 2,1,4 2,1,3 3,1,3 3,0,3 3,0,2 3,0,1 3,0,0 3,1,0 2,1,0 "
          "2,2,0 3,2,0 3,2,1 3,3,1 3,3,2 3,2,2 3,2,3 2,2,3 2,3,3 2,3,4 1,3,4 "
          "1,3,3 0,3,3 0,2,3 0,2,2 0,3,2 1,3,2 2,3,2 2,3,1 2,2,1 1,2,1 1,2,0 "
          "1,1,0 0,1,0",
    'N1': "0,0,1 0,1,1 0,1,0 1,1,0 2,1,0 2,2,0 1,2,0 0,2,0 0,2,1 0,3,1 0,3,0 "
          "0,4,0 0,4,1 0,4,2 0,3,2 0,3,3 0,2,3 1,2,3 1,3,3 2,3,3 2,3,2 3,3,2 "
          "3,3,3 4,3,3 4,3,2 4,4,2 4,4,1 4,4,0 4,3,0 3,3,0 3,3,1 2,3,1 1,3,1 "
          "1,2,1 2,2,1 3,2,1 3,2,0 3,1,0 4,1,0 4,1,1 4,0,1 4,0,2 4,0,3 4,1,3 "
          "3,1,3 3,1,2 3,2,2 2,2,2 2,1,2 2,1,3 1,1,3 0,1,3 0,0,3 0,0,2",
}

# Stated properties. For each shadow: kind, branch points with degrees, leaves.
# Shadow index i drops coordinate i (0 = yz-shadow, 1 = xz-shadow, 2 = xy-shadow).
# 'arms' lists, for each tree shadow and each branch point, all arms, including
# an arm that ends at another branch point.
EXPECTED = {
    'Simms': {'steps': 24, 'box': ((0, 2), (0, 2), (0, 2)),
              'shadows': [('tree', 9, 1), ('tree', 9, 1), ('tree', 9, 2)],
              'all_branch_degree': 3,
              'contains': (1, 1, 1),
              'branch': {0: {(2, 1): 3}, 1: {(1, 2): 3},
                         2: {(0, 1): 3, (1, 1): 3}},
              'arms': {0: {(2, 1): [[(1, 1)], [(2, 2)],
                                    [(2, 0), (1, 0), (0, 0), (0, 1), (0, 2), (1, 2)]]},
                       1: {(1, 2): [[(0, 2)], [(1, 1), (0, 1), (0, 0)],
                                    [(2, 2), (2, 1), (2, 0), (1, 0)]]},
                       2: {(0, 1): [[(1, 1)], [(0, 0), (1, 0)], [(0, 2)]],
                           (1, 1): [[(0, 1)], [(1, 2), (2, 2)], [(2, 1), (2, 0)]]}}},
    'N1': {'steps': 54, 'box': ((0, 4), (0, 4), (0, 3)),
           'shadows': [('path', 18, 0), ('path', 19, 0), ('tree', 18, 2)],
           'z_branch': {(1, 2): 3, (2, 2): 3},
           'z_leaves': {(0, 0), (0, 4), (4, 0), (4, 4)},
           'x_path': [(2, 2), (1, 2), (1, 3), (0, 3), (0, 2), (0, 1), (1, 1),
                      (1, 0), (2, 0), (2, 1), (3, 1), (3, 0), (4, 0), (4, 1),
                      (4, 2), (3, 2), (3, 3), (2, 3)],
           'y_path': [(1, 1), (2, 1), (3, 1), (3, 0), (4, 0), (4, 1), (4, 2),
                      (4, 3), (3, 3), (3, 2), (2, 2), (2, 3), (1, 3), (0, 3),
                      (0, 2), (0, 1), (0, 0), (1, 0), (2, 0)],
           'arms': {2: {(1, 2): [[(2, 2)], [(0, 2), (0, 3), (0, 4)],
                                 [(1, 3), (2, 3), (3, 3), (4, 3), (4, 4)]],
                        (2, 2): [[(1, 2)], [(2, 1), (1, 1), (0, 1), (0, 0)],
                                 [(3, 2), (3, 1), (4, 1), (4, 0)]]}}},
    'N2': {'steps': 46, 'box': ((0, 3), (0, 3), (0, 4)),
           'shadows': [('path', 16, 0), ('path', 17, 0), ('tree', 16, 1)],
           'z_branch': {(2, 2): 4},
           'z_leaves': {(0, 2), (2, 0), (3, 0), (3, 3)},
           'x_path': [(2, 4), (1, 4), (1, 3), (0, 3), (0, 2), (0, 1), (0, 0),
                      (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (2, 2), (2, 3),
                      (3, 3), (3, 4)],
           'y_path': [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (1, 2), (0, 2),
                      (0, 3), (1, 3), (1, 4), (2, 4), (2, 3), (3, 3), (3, 2),
                      (3, 1), (3, 0), (2, 0)],
           'z_all_grid': 4,
           'arms': {2: {(2, 2): [[(1, 2), (1, 1), (0, 1), (0, 0), (1, 0), (2, 0)],
                                 [(2, 3), (1, 3), (0, 3), (0, 2)],
                                 [(2, 1), (3, 1), (3, 0)],
                                 [(3, 2), (3, 3)]]}}},
    # Generic keys used below: 'paths' (shadow index -> point order),
    # 'branch' (shadow index -> branch points with degrees), 'leaves'
    # (shadow index -> set of leaves), 'arms', 'z_all_grid'.
    'E333': {'steps': 28, 'box': ((0, 2), (0, 2), (0, 3)),
             'shadows': [('tree', 11, 1), ('tree', 11, 1), ('tree', 9, 1)],
             'branch': {0: {(0, 2): 3}, 1: {(1, 2): 3}, 2: {(1, 2): 3}},
             'leaves': {0: {(0, 3), (2, 2), (2, 3)}, 1: {(1, 0), (2, 0), (2, 2)},
                        2: {(0, 0), (0, 2), (1, 0)}},
             'z_all_grid': 3,
             'arms': {0: {(0, 2): [[(0, 3)], [(1, 2), (1, 3), (2, 3)],
                                   [(0, 1), (1, 1), (1, 0), (2, 0), (2, 1), (2, 2)]]},
                      1: {(1, 2): [[(0, 2), (0, 1), (0, 0), (1, 0)],
                                   [(1, 1), (2, 1), (2, 0)],
                                   [(1, 3), (2, 3), (2, 2)]]},
                      2: {(1, 2): [[(0, 2)], [(1, 1), (0, 1), (0, 0)],
                                   [(2, 2), (2, 1), (2, 0), (1, 0)]]}}},
    'P234': {'steps': 34, 'box': ((0, 2), (0, 3), (0, 3)),
             'shadows': [('path', 14, 0), ('tree', 12, 1), ('tree', 11, 1)],
             'paths': {0: [(1, 2), (2, 2), (2, 3), (3, 3), (3, 2), (3, 1), (3, 0),
                           (2, 0), (1, 0), (1, 1), (0, 1), (0, 2), (0, 3), (1, 3)]},
             'branch': {1: {(1, 2): 3}, 2: {(1, 1): 4}},
             'leaves': {1: {(1, 0), (2, 0), (2, 3)},
                        2: {(0, 0), (0, 3), (1, 0), (1, 3)}},
             'arms': {1: {(1, 2): [[(2, 2), (2, 3)], [(1, 1), (2, 1), (2, 0)],
                                   [(1, 3), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0)]]},
                      2: {(1, 1): [[(1, 0)], [(0, 1), (0, 0)],
                                   [(1, 2), (0, 2), (0, 3)],
                                   [(2, 1), (2, 2), (2, 3), (1, 3)]]}}},
    'P244': {'steps': 44, 'box': ((0, 3), (0, 3), (0, 4)),
             'shadows': [('path', 16, 0), ('tree', 17, 1), ('tree', 14, 1)],
             'branch': {1: {(2, 1): 4}, 2: {(1, 2): 4}},
             'leaves': {0: {(2, 0), (2, 1)},
                        1: {(1, 4), (2, 0), (3, 1), (3, 4)},
                        2: {(0, 0), (0, 3), (1, 0), (2, 3)}}},
}

FAILURES = []


def check(cond, msg):
    if cond:
        print('  ok   ' + msg)
    else:
        print('  FAIL ' + msg)
        FAILURES.append(msg)
    return cond


# ---------------------------------------------------------------- geometry

def sub(a, b):
    return tuple(p - q for p, q in zip(a, b))


def cross3(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2],
            u[0] * v[1] - u[1] * v[0])


def dot(u, v):
    return sum(p * q for p, q in zip(u, v))


def lift(p):
    return p if len(p) == 3 else (p[0], p[1], 0)


def seg_meet(P0, P1, Q0, Q1):
    """Exact intersection of closed segments P0P1, Q0Q1 with integer
    coordinates (2D or 3D, non-degenerate). Returns None (disjoint), a
    ('point', t_num, t_den) parameter on P, or ('overlap', length2>0) or
    ('touch', ...) for collinear segments meeting in one point."""
    P0, P1, Q0, Q1 = map(lift, (P0, P1, Q0, Q1))
    u, v, w = sub(P1, P0), sub(Q1, Q0), sub(Q0, P0)
    n = cross3(u, v)
    if n != (0, 0, 0):
        if dot(w, n) != 0:
            return None  # skew
        nn = dot(n, n)
        t = dot(cross3(w, v), n)
        s = dot(cross3(w, u), n)
        if 0 <= t <= nn and 0 <= s <= nn:
            return ('point', t, nn)
        return None
    if cross3(w, u) != (0, 0, 0):
        return None  # parallel, not collinear
    uu = dot(u, u)
    a, b = dot(sub(Q0, P0), u), dot(sub(Q1, P0), u)
    lo, hi = max(0, min(a, b)), min(uu, max(a, b))
    if lo > hi:
        return None
    if lo == hi:
        return ('point', lo, uu)
    return ('overlap', hi - lo)


def meet_point(P0, P1, m):
    """The intersection point of a 'point' meeting, as exact fractions."""
    _, t, d = m
    return tuple((p * (d - t) + q * t, d) for p, q in zip(lift(P0), lift(P1)))


def same_point(num, c):
    """Does the exact point num (pairs numerator, denominator; lifted to 3D)
    equal the integer point c?"""
    c = lift(c)
    return all(a == d * x for (a, d), x in zip(num, c))


# ---------------------------------------------------------------- cycles

def walk(start, dirs):
    pts = [start]
    for c in dirs:
        d = STEP[c]
        pts.append(tuple(p + q for p, q in zip(pts[-1], d)))
    return pts


def simple_closed(pts):
    """pts[0] == pts[-1]. Exact pairwise segment test."""
    n = len(pts) - 1
    segs = [(pts[i], pts[i + 1]) for i in range(n)]
    for i, j in combinations(range(n), 2):
        m = seg_meet(*segs[i], *segs[j])
        adjacent = (j == i + 1) or (i == 0 and j == n - 1)
        if not adjacent:
            if m is not None:
                return False, 'segments %d and %d meet' % (i, j)
        else:
            shared = segs[i][1] if j == i + 1 else segs[i][0]
            if m is None or m[0] != 'point':
                return False, 'consecutive segments %d, %d overlap' % (i, j)
            num = meet_point(*segs[i], m)
            if not same_point(num, shared):
                return False, 'consecutive segments %d, %d meet off the vertex' % (i, j)
    return True, ''


def shadow(pts, i):
    """Projected points and the set of projected non-degenerate segments."""
    pr = [tuple(c for k, c in enumerate(p) if k != i) for p in pts]
    V = set(pr)
    E = set()
    for a, b in zip(pr, pr[1:]):
        if a != b:
            E.add(frozenset((a, b)))
    return V, E


def shadow_is_graph_drawing(V, E):
    """Two different projected segments meet only in a common endpoint, and no
    projected point lies inside a projected segment. Then the shadow (a point
    set) is exactly the drawing of the plane graph (V, E)."""
    El = [tuple(sorted(e)) for e in E]
    for e, f in combinations(El, 2):
        m = seg_meet(*e, *f)
        if m is None:
            continue
        common = set(e) & set(f)
        if m[0] != 'point' or len(common) != 1:
            return False
        num = meet_point(*e, m)
        (c,) = common
        if not same_point(num, c):
            return False
    for p in V:
        for e in El:
            if p in e:
                continue
            a, b = e
            if cross3(lift(sub(b, a)), lift(sub(p, a))) == (0, 0, 0) and \
                    0 < dot(sub(p, a), sub(b, a)) < dot(sub(b, a), sub(b, a)):
                return False
    return True


def graph_info(V, E):
    adj = {v: set() for v in V}
    for e in E:
        a, b = tuple(e)
        adj[a].add(b)
        adj[b].add(a)
    seen, stack = set(), [next(iter(V))]
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(adj[v] - seen)
    connected = len(seen) == len(V)
    tree = connected and len(E) == len(V) - 1
    deg = {v: len(adj[v]) for v in V}
    path = tree and max(deg.values()) <= 2
    return adj, connected, tree, path, deg


def path_order(adj):
    ends = sorted(v for v in adj if len(adj[v]) == 1)
    order, prev = [ends[0]], None
    while len(order) < len(adj):
        nxt = [w for w in adj[order[-1]] if w != prev]
        prev = order[-1]
        order.append(nxt[0])
    return order


def arms(adj, b):
    """Arms of a tree from branch point b: maximal paths leaving b that end at
    a leaf or at another branch point."""
    out = []
    for w in sorted(adj[b]):
        arm, prev = [w], b
        while len(adj[arm[-1]]) == 2:
            nxt = [u for u in adj[arm[-1]] if u != prev][0]
            prev = arm[-1]
            arm.append(nxt)
        out.append(arm)
    return out


def classify(V, E):
    adj, connected, tree, path, deg = graph_info(V, E)
    if path:
        kind = 'path'
    elif tree:
        kind = 'tree'
    else:
        kind = 'not a tree'
    branch = {v: d for v, d in deg.items() if d >= 3}
    leaves = {v for v, d in deg.items() if d == 1}
    return kind, branch, leaves, adj


NAMES = ['yz-shadow', 'xz-shadow', 'xy-shadow']


def analyse(pts, verbose=True):
    """Return list of (kind, branch, leaves, adj, V, E, drawing_ok)."""
    res = []
    for i in range(3):
        V, E = shadow(pts, i)
        kind, branch, leaves, adj = classify(V, E)
        res.append((kind, branch, leaves, adj, V, E, shadow_is_graph_drawing(V, E)))
    return res


def verify_cycle(name):
    start, dirs = CYCLES[name]
    exp = EXPECTED[name]
    print('%s: start %s, %d letters' % (name, start, len(dirs)))
    pts = walk(start, dirs)
    check(len(dirs) == exp['steps'], '%d unit steps' % exp['steps'])
    check(pts[-1] == pts[0], 'walk closes')
    check(len(set(pts[:-1])) == len(dirs), 'points distinct')
    ok, why = simple_closed(pts)
    check(ok, 'polygon simple (exact segment test) ' + why)
    box = tuple((min(p[k] for p in pts), max(p[k] for p in pts)) for k in range(3))
    check(box == exp['box'], 'coordinate ranges %s' % (box,))
    if name in POINTS:
        listed = [tuple(int(c) for c in s.split(',')) for s in POINTS[name].split()]
        check(listed == pts[:-1], 'agrees with the independent point list')
    res = analyse(pts)
    for i, (kind, branch, leaves, adj, V, E, draw) in enumerate(res):
        ek, en, eb = exp['shadows'][i]
        check(draw, '%s: point set is the drawing of its shadow graph' % NAMES[i])
        check(kind == ek and len(V) == en and len(E) == en - 1 and len(branch) == eb,
              '%s is a %s with %d points, %d segments, %d branch points'
              % (NAMES[i], ek, en, en - 1, eb))
        print('       %s: %d points, %d segments, branch points %s, leaves %s'
              % (NAMES[i], len(V), len(E), dict(sorted(branch.items())), sorted(leaves)))
    if 'all_branch_degree' in exp:
        degs = [d for r in res for d in r[1].values()]
        check(all(d == exp['all_branch_degree'] for d in degs),
              'every branch point has degree %d' % exp['all_branch_degree'])
        check(len(res[2][1]) >= 2 and len(res[0][1]) == 1,
              'Conjecture 1 of Bose et al. fails: the yz-shadow has fewer than two branch points')
    if 'contains' in exp:
        check(exp['contains'] in pts, 'passes through %s' % (exp['contains'],))
    for i, want in sorted(exp.get('branch', {}).items()):
        check(res[i][1] == want, '%s branch points and degrees %s' % (NAMES[i], want))
    check(PRINTED.get(name, '').replace(' ', '') == dirs,
          'direction string agrees with the printed one')
    for i, want in sorted(exp.get('leaves', {}).items()):
        check(res[i][2] == want, '%s leaves %s' % (NAMES[i], sorted(want)))
    for i, want in sorted(exp.get('paths', {}).items()):
        if res[i][0] != 'path':
            check(False, '%s is not a path; order not checked' % NAMES[i])
            continue
        order = path_order(res[i][3])
        check(order == want or order[::-1] == want,
              '%s in the stated order' % NAMES[i])
    for i, (kind, branch, leaves) in enumerate(r[:3] for r in res):
        if kind in ('tree', 'path'):
            check(len(leaves) == 2 + sum(d - 2 for d in branch.values()),
                  '%s: leaves = 2 + sum of (degree - 2) over branch points'
                  % NAMES[i])
    if 'z_branch' in exp:
        kind, branch, leaves, adj = res[2][:4]
        check(branch == exp['z_branch'], 'xy-shadow branch points %s' % exp['z_branch'])
        check(leaves == exp['z_leaves'], 'xy-shadow leaves %s' % sorted(exp['z_leaves']))
        check(len(leaves) == 4, 'xy-shadow has exactly 4 leaves')
        excess = sum(d - 2 for d in branch.values())
        check(excess == 2 and len(leaves) == 2 + excess,
              'sum of (degree - 2) over branch points is 2')
        for i, key in ((0, 'x_path'), (1, 'y_path')):
            if res[i][0] != 'path':
                check(False, '%s is not a path; order not checked' % NAMES[i])
                continue
            order = path_order(res[i][3])
            check(order == exp[key] or order[::-1] == exp[key],
                  '%s in the stated order' % NAMES[i])
    if 'z_all_grid' in exp:
        k = exp['z_all_grid']
        grid = {(p, q) for p in range(k) for q in range(k)}
        check(res[2][4] == grid, 'xy-shadow consists of all %d points of {0..%d}^2'
              % (k * k, k - 1))
    for i, want in sorted(exp.get('arms', {}).items()):
        kind, branch, leaves, adj, V = res[i][:5]
        if kind != 'tree':
            check(False, '%s is not a tree; arms not checked' % NAMES[i])
            continue
        got = {b: sorted(map(tuple, arms(adj, b))) for b in branch}
        wanted = {b: sorted(map(tuple, a)) for b, a in want.items()}
        check(got == wanted, '%s arms as stated' % NAMES[i])
        allv = set(want) | {v for a in want.values() for arm in a for v in arm}
        check(allv == V, 'arms cover every point of the %s' % NAMES[i])
    return pts, res


# ---------------------------------------------------------------- self-tests

def self_tests():
    print('Self-tests (the checks must also reject bad input):')
    # 1. a damaged copy of N1 (one letter changed) must fail to close.
    s, d = CYCLES['N1']
    bad = d[:5] + ('x' if d[5] != 'x' else 'X') + d[6:]
    check(walk(s, bad)[-1] != s, 'damaged N1 string does not close')
    # 2. a walk revisiting a point must be rejected as non-simple.
    pts = walk((0, 0, 0), 'XYxyXYxy')
    ok, _ = simple_closed(pts)
    check(not ok, 'figure traversed twice is not simple')
    # 3. a non-lattice self-crossing polygon (diagonals of a square).
    ok, _ = simple_closed([(0, 0, 0), (2, 2, 0), (2, 0, 0), (0, 2, 0), (0, 0, 0)])
    check(not ok, 'bow-tie is not simple')
    # 4. a backtracking (fold-back) polygon.
    ok, _ = simple_closed([(0, 0, 0), (2, 0, 0), (1, 0, 0), (1, 1, 0), (0, 0, 0)])
    check(not ok, 'fold-back polygon is not simple')
    # 5. the unit square in the plane z = 0: its xy-shadow is a cycle and its
    #    yz- and xz-shadows are paths with two points.
    pts = walk((0, 0, 0), 'XYxy')
    res = analyse(pts)
    check(res[2][0] == 'not a tree', 'square: xy-shadow is not a tree')
    check(res[0][0] == 'path' and res[1][0] == 'path', 'square: yz-, xz-shadows are paths')
    # 6. Rickard's cycle (Tatham's page): three trees with two branch points
    #    each, all of degree 3 (the count stated in the source paper).
    pts = walk((0, 0, 0), 'YxxyzYYZXzzxyXXYZyyzxZZX')
    ok, _ = simple_closed(pts)
    res = analyse(pts)
    check(ok and pts[-1] == pts[0], "Rickard's cycle is a simple closed lattice cycle")
    check([r[0] for r in res] == ['tree'] * 3 and
          [len(r[1]) for r in res] == [2, 2, 2] and
          all(d == 3 for r in res for d in r[1].values()),
          "Rickard's cycle: three trees, 2 branch points each, degree 3")
    # 7. projected segments crossing at a non-lattice point must be caught.
    V = {(0, 0), (1, 1), (1, 0), (0, 1)}
    E = {frozenset(((0, 0), (1, 1))), frozenset(((1, 0), (0, 1)))}
    check(not shadow_is_graph_drawing(V, E), 'crossing at (1/2,1/2) is detected')
    # 8. a projected point inside another projected segment must be caught.
    V = {(0, 0), (2, 0), (1, 0), (1, 1)}
    E = {frozenset(((0, 0), (2, 0))), frozenset(((1, 0), (1, 1)))}
    check(not shadow_is_graph_drawing(V, E), 'vertex inside a segment is detected')
    # 9. a cycle in a shadow must be detected (tree test).
    V = {(0, 0), (1, 0), (1, 1), (0, 1)}
    E = {frozenset(((0, 0), (1, 0))), frozenset(((1, 0), (1, 1))),
         frozenset(((1, 1), (0, 1))), frozenset(((0, 1), (0, 0)))}
    check(classify(V, E)[0] == 'not a tree', '4-cycle is not a tree')
    # 10. a tripod is a tree, not a path, with one branch point of degree 3.
    V = {(0, 0), (1, 0), (2, 0), (1, 1)}
    E = {frozenset(((0, 0), (1, 0))), frozenset(((1, 0), (2, 0))),
         frozenset(((1, 0), (1, 1)))}
    k, b, l, _ = classify(V, E)
    check(k == 'tree' and b == {(1, 0): 3} and len(l) == 3, 'tripod classified')


def tikz(name, pts):
    for i in range(3):
        V, E = shadow(pts, i)
        print('%% %s %s' % (name, NAMES[i]))
        print(' '.join('\\draw (%d,%d)--(%d,%d);' % (*sorted(e)[0], *sorted(e)[1])
                       for e in sorted(tuple(sorted(e)) for e in E)))


# --------------------------------------------- Table 1 and Lemma 5.1

AXIS = {'x': 0, 'y': 1, 'z': 2}

# cycle, shadow index, (t, u, v), j, points A, B, C as (u, v), step numbers from 1
TABLE1 = [
    ('N1', 0, 'xzy', 0, (0, 1), (0, 2), (3, 1), (3, 7, 51)),
    ('N1', 1, 'yxz', 2, (1, 3), (1, 1), (0, 3), (18, 33, 16)),
    ('N1', 2, 'zyx', 2, (1, 3), (1, 2), (3, 3), (45, 49, 22)),
    ('N2', 0, 'xzy', 0, (3, 1), (3, 3), (0, 1), (9, 34, 45)),
    ('N2', 1, 'yxz', 2, (0, 2), (0, 3), (3, 2), (37, 35, 27)),
    ('N2', 2, 'zyx', 3, (1, 1), (1, 2), (3, 1), (10, 14, 33)),
]


def check_table1():
    print('Table 1 (steps used to add a leaf):')
    for name, i, tuv, j, A, B, C, (sa, sb, sc) in TABLE1:
        t, u, v = (AXIS[c] for c in tuv)
        pts = walk(*CYCLES[name])
        row = '%s, %s: ' % (name, NAMES[i])
        slab = {k: (p[u], p[v]) for k, (p, q) in enumerate(zip(pts, pts[1:]), 1)
                if p[t] != q[t] and min(p[t], q[t]) == j}
        check([slab.get(k) for k in (sa, sb, sc)] == [A, B, C],
              row + 'steps %d, %d, %d lie over A, B, C' % (sa, sb, sc))
        check({k for k in slab if slab[k][0] == A[0]} == {sa, sb} and
              {k for k in slab if slab[k][1] == A[1]} == {sa, sc}, row + 'fact (i)')
        E = {frozenset(((p[u], p[v]), (q[u], q[v]))) for p, q in zip(pts, pts[1:])}

        def edge(P, du, dv):
            return frozenset((P, (P[0] + du, P[1] + dv))) in E
        check(edge(A, 1, 0) and edge(B, 1, 0) and edge(C, 0, -1) and
              (name == 'N1' or edge(C, 0, 1)), row + 'fact (ii)')


def add_leaves(name, want, rng, detour_b=True):
    """The construction of Lemma 5.1. want[i] = (p, q): the numbers of new branch
    points of degrees three and four in shadow i. The order of the additions and
    the distances d < 1/10 are chosen by rng. Exact rational coordinates."""
    pts = walk(*CYCLES[name])
    moves = {}
    for nm, i, tuv, j, _, _, _, nums in TABLE1:
        p, q = want[i]
        if nm != name or p + q == 0:
            continue
        ds = [Fraction(1, 11 + k) for k in range(p + q)]
        rng.shuffle(ds)
        parts = [(d, s) for d in ds[:p] for s in (-1,)] + [(d, s) for d in ds[p:] for s in (-1, 1)]
        rng.shuffle(parts)
        level = [j + Fraction(1, 3) + Fraction(k + 1, 3 * (4 * len(parts) + 1))
                 for k in range(4 * len(parts))]
        on_a, on_b, on_c = [], [], []
        for k, (d, s) in enumerate(parts):
            t1, t2, t3, t4 = level[4 * k:4 * k + 4]
            on_a += [(t1, d, 0), (t2, 0, s * d), (t3, 0, -s * d), (t4, -d, 0)]
            on_b += [(t1, d, 0), (t4, -d, 0)] if detour_b else []
            on_c += [(t2, 0, s * d), (t3, 0, -s * d)]
        for num, mv in zip(nums, (on_a, on_b, on_c)):
            moves[num] = ([AXIS[c] for c in tuv], mv)
    out = [pts[0]]
    for num, (p, q) in enumerate(zip(pts, pts[1:]), 1):
        if num in moves:
            (t, u, v), mv = moves[num]
            low, high = (p, q) if q[t] > p[t] else (q, p)
            cur, new = list(low), [low]
            for lev, du, dv in mv:
                cur[t] = lev
                new.append(tuple(cur))
                cur[u] += du
                cur[v] += dv
                new.append(tuple(cur))
            new.append(high)
            out += (new if low == p else new[::-1])[1:]
        else:
            out.append(q)
    return out


def to_lattice(pts):
    """Replace the values of each coordinate by their ranks 0, 1, 2, ... and cut
    every segment into unit steps. An increasing piecewise linear change of each
    coordinate changes neither the curve nor its shadows up to homeomorphism."""
    rank = [{c: r for r, c in enumerate(sorted({p[k] for p in pts}))} for k in range(3)]
    pts = [tuple(rank[k][p[k]] for k in range(3)) for p in pts]
    out = [pts[0]]
    for p, q in zip(pts, pts[1:]):
        (k,) = [k for k in range(3) if p[k] != q[k]]
        s = 1 if q[k] > p[k] else -1
        for c in range(p[k] + s, q[k] + s, s):
            out.append(p[:k] + (c,) + p[k + 1:])
    return out


def leaves_added(name, want, rng, detour_b=True):
    """Is the result a lattice cycle with tree shadows and exactly the old and the
    required new branch points and leaves?"""
    pts = to_lattice(add_leaves(name, want, rng, detour_b))
    if pts[-1] != pts[0] or len(set(pts[:-1])) != len(pts) - 1:
        return False
    old = walk(*CYCLES[name])
    for i in range(3):
        kind, branch, leaves, _ = classify(*shadow(pts, i))
        before = sorted(classify(*shadow(old, i))[1].values())
        p, q = want[i]
        if kind == 'not a tree' or sorted(branch.values()) != sorted(before + [3] * p + [4] * q):
            return False
        if len(leaves) != 2 + sum(d - 2 for d in before) + p + 2 * q:
            return False
    return True


def check_construction():
    print('Lemma 5.1 (adding branch points), examples:')
    rng = random.Random(5)
    for name in ('N1', 'N2'):
        wants = []
        for i in range(3):
            for pq in ((1, 0), (2, 0)) + (((0, 1), (1, 1)) if name == 'N2' else ()):
                wants.append([pq if k == i else (0, 0) for k in range(3)])
        for _ in range(40):
            wants.append([(rng.randint(0, 4), rng.randint(0, 3) if name == 'N2' else 0)
                          for _ in range(3)])
        good = sum(leaves_added(name, w, rng) for w in wants)
        check(good == len(wants), '%s: %d of %d choices give the required shadows'
              % (name, good, len(wants)))
    check(not any(leaves_added(n, [(1, 0) if k == i else (0, 0) for k in range(3)], rng, False)
                  for n in ('N1', 'N2') for i in range(3)),
          'control: without the detour over B the construction fails in all six rows')


def main():
    self_tests()
    out = {}
    for name in ('N1', 'N2', 'E333', 'Simms', 'P234', 'P244'):
        print()
        out[name] = verify_cycle(name)
    if '--tikz' in sys.argv:
        for name in ('N1', 'N2', 'E333', 'P234', 'P244'):
            tikz(name, out[name][0])
    print()
    check_table1()
    print()
    check_construction()
    print()
    if FAILURES:
        print('RESULT: FAIL (%d checks failed)' % len(FAILURES))
        return 1
    print('RESULT: PASS (all checks passed)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
