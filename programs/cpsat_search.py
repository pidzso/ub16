"""CP-SAT model: a lattice cycle in a box whose x1- and x2-shadows are paths and whose
x3-shadow is a tree, optionally with a bound on the branch points of the x3-shadow.

x1, x2, x3 denote the yz-, xz- and xy-shadow of the paper.

A lattice cycle is a closed walk of unit steps through distinct points of Z^3; its x1-, x2-
and x3-shadows are its projections along the coordinate axes, with coordinates (y,z), (x,z)
and (x,y). A projected unit step is a lattice point or a unit segment, and two unit segments
of the plane lattice meet at most in a common end point, so a shadow is the drawing of the
plane graph whose vertices are the projected points and whose edges are the projected steps
of positive length. Leaves are vertices of degree 1, branch points vertices of degree >= 3,
and br* = (number of leaves) - 2 = sum over branch points of (degree - 2) for a tree.

Model. One Boolean per lattice point of the box (on the cycle or not) and one per directed
unit step; AddCircuit forces the chosen steps to form a single cycle through the chosen
points (a point off the cycle takes its self-loop). Two opposite steps cannot both be chosen,
so the cycle has at least 4 points; the tree condition below excludes the empty cycle. For
each shadow, a projected point is used iff some point of its column is on the cycle, and a
projected unit segment is used iff some chosen step projects onto it. The shadow of a cycle
is connected, so it is a tree iff (used segments) = (used points) - 1, and a path iff it is
a tree with all degrees <= 2. Redundant constraints, each implied by "the shadow is a tree"
and added only to help the solver: every used segment is covered by an even number of steps
(removing the midpoint of the segment cuts the tree in two, and the closed walk changes
sides an even number of times); every used point has a used segment; for every cycle of the
plane lattice graph of the shadow's rectangle (among them the boundaries of the unit
squares), not all of its segments are used, since the shadow graph, a path or a tree in
every mode, contains no cycle. One more redundant constraint: the cycle does not have
exactly two steps between the planes x = i and x = i+1 (nor between y = j and y = j+1, nor
between z = k and z = k+1). Indeed, suppose the only such steps join (i, u) to (i+1, u) and
(i, v) to (i+1, v), where u = (y_u, z_u) != v = (y_v, z_v). Removing them leaves two arcs of the
cycle, one in x <= i joining (i, u) to (i, v) and one in x >= i+1 joining (i+1, u) to (i+1, v).
Their x3-shadows contain paths from (i, y_u) to (i, y_v) in x <= i and from (i+1, y_u) to
(i+1, y_v) in x >= i+1, which together with the shadows of the two steps form a cycle in the
x3-shadow unless y_u = y_v; in the same way the x2-shadow contains a cycle unless z_u = z_v. As
both shadows are trees, u = v, a contradiction. The same argument applies to y with the x1- and
x3-shadows, and to z with the x1- and x2-shadows.

Bounds on the x3-shadow (--bound): none; brstar2: br* <= 2, i.e. at most four leaves;
onebranch: at most one branch point (of any degree).

Output. Without --enumerate: the solver status and, if a cycle is found, the cycle (start
point and direction string; X, Y, Z add 1 to x, y, z, lower case subtracts 1) with the types
of its shadows. INFEASIBLE means the solver has proved that no such cycle exists in the box;
UNKNOWN means the time limit was reached and nothing is proved. With --enumerate: all such
cycles, grouped into classes under the reflections of the box in each coordinate and, if the
box has equal x- and y-ranges, the exchange of x and y (these maps keep the conditions).
After each solution, clauses that exclude its set of steps and those of all its images are
added, until the solver proves that no further cycle exists. The last line states the box,
the limits and the result.
"""
import argparse
import itertools
import sys
import time

from ortools.sat.python import cp_model

LETTER = {(1, 0, 0): 'X', (-1, 0, 0): 'x', (0, 1, 0): 'Y', (0, -1, 0): 'y',
          (0, 0, 1): 'Z', (0, 0, -1): 'z'}


def proj(p, axis):
    return tuple(p[k] for k in range(3) if k != axis)


def grid_cycles(seg):
    """All simple cycles of the plane grid graph whose edges are the keys (a, b), a < b, of seg,
    each as a list of edge keys; every cycle is listed once (least vertex first, and the second
    vertex less than the last)."""
    adj = {}
    for a, b in seg:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    out = []
    for s0 in sorted(adj):
        stack = [(s0, [s0])]
        while stack:
            cur, path = stack.pop()
            for nb in adj[cur]:
                if nb == s0 and len(path) >= 4 and path[1] < path[-1]:
                    cyc = path + [s0]
                    out.append([tuple(sorted((cyc[i], cyc[i + 1]))) for i in range(len(path))])
                elif nb > s0 and nb not in path:
                    stack.append((nb, path + [nb]))
    return out


def build(dims, bound, maxlen):
    nx, ny, nz = dims
    pts = list(itertools.product(range(nx), range(ny), range(nz)))
    pid = {p: i for i, p in enumerate(pts)}
    m = cp_model.CpModel()
    on = [m.NewBoolVar('on%d' % i) for i in range(len(pts))]
    arcs = [(i, i, on[i].Not()) for i in range(len(pts))]
    edge = {}  # undirected unit step (p, q), p < q -> Boolean
    for p in pts:
        for a in range(3):
            q = list(p)
            q[a] += 1
            q = tuple(q)
            if q not in pid:
                continue
            i, j = pid[p], pid[q]
            f, g, e = m.NewBoolVar(''), m.NewBoolVar(''), m.NewBoolVar('')
            arcs += [(i, j, f), (j, i, g)]
            m.Add(f + g == e)
            edge[(p, q)] = e
    m.AddCircuit(arcs)

    # Redundant: the steps between the planes x_a = i and x_a = i+1 are not exactly two (see the
    # module docstring).
    for a in range(3):
        for i in range(dims[a] - 1):
            m.Add(sum(e for (p, q), e in edge.items() if q[a] == p[a] + 1 and p[a] == i) != 2)

    for axis in range(3):
        col = {}
        for p in pts:
            col.setdefault(proj(p, axis), []).append(on[pid[p]])
        used = {}
        for v, lits in col.items():
            t = m.NewBoolVar('')
            m.AddBoolOr(lits).OnlyEnforceIf(t)
            for lit in lits:
                m.AddImplication(lit, t)
            used[v] = t
        lifts = {}
        for (p, q), e in edge.items():
            a, b = proj(p, axis), proj(q, axis)
            if a != b:
                lifts.setdefault((a, b), []).append(e)
        seg = {}
        for k, lits in lifts.items():
            s = m.NewBoolVar('')
            m.AddBoolOr(lits).OnlyEnforceIf(s)
            for lit in lits:
                m.AddImplication(lit, s)
            seg[k] = s
            h = m.NewIntVar(0, len(lits) // 2, '')
            m.Add(sum(lits) == 2 * h)  # even coverage (redundant)
        m.Add(sum(seg.values()) == sum(used.values()) - 1)  # tree
        inc = {v: [] for v in used}
        for (a, b), s in seg.items():
            inc[a].append(s)
            inc[b].append(s)
        for v in used:
            m.Add(sum(inc[v]) >= 1).OnlyEnforceIf(used[v])  # redundant
        for cyc in grid_cycles(seg):
            m.AddBoolOr([seg[k].Not() for k in cyc])  # no cycle of the grid is used (redundant)
        if axis in (0, 1):
            for v in used:
                m.Add(sum(inc[v]) <= 2)  # path
        elif bound == 'brstar2':
            excess = []
            for v in used:
                if len(inc[v]) >= 3:
                    b = m.NewIntVar(0, 2, '')
                    m.Add(sum(inc[v]) <= 2 + b)
                    excess.append(b)
            m.Add(sum(excess) <= 2)
        elif bound == 'onebranch':
            branch = []
            for v in used:
                if len(inc[v]) >= 3:
                    b = m.NewBoolVar('')
                    m.Add(sum(inc[v]) <= 2 + 2 * b)  # a shadow vertex has degree <= 4
                    branch.append(b)
            m.Add(sum(branch) <= 1)
    if maxlen:
        m.Add(sum(on) <= maxlen)
    return m, edge


def cycle_of(edges):
    """Start point (least point) and direction string of the cycle with these edges,
    walked first towards the lesser neighbour of the start."""
    adj = {}
    for p, q in edges:
        adj.setdefault(p, []).append(q)
        adj.setdefault(q, []).append(p)
    start = min(adj)
    prev, cur = start, min(adj[start])
    dirs = [LETTER[tuple(b - a for a, b in zip(start, cur))]]
    while cur != start:
        nxt = [r for r in adj[cur] if r != prev][0]
        dirs.append(LETTER[tuple(b - a for a, b in zip(cur, nxt))])
        prev, cur = cur, nxt
    return start, ''.join(dirs)


def shadow_type(edges, axis):
    """'path' or the branch-point degrees of the shadow graph (assumed a tree), and its leaves."""
    adj = {}
    for p, q in edges:
        a, b = proj(p, axis), proj(q, axis)
        adj.setdefault(a, set())
        adj.setdefault(b, set())
        if a != b:
            adj[a].add(b)
            adj[b].add(a)
    degs = sorted((len(n) for n in adj.values() if len(n) >= 3), reverse=True)
    leaves = sum(1 for n in adj.values() if len(n) == 1)
    return ('path' if not degs else '[' + ','.join(map(str, degs)) + ']'), leaves


def describe(edges):
    start, dirs = cycle_of(edges)
    types = [shadow_type(edges, k) for k in range(3)]
    return ('x1=%s x2=%s x3=%s leaves=%d,%d,%d steps=%d example=(%d,%d,%d) %s'
            % (types[0][0], types[1][0], types[2][0], types[0][1], types[1][1], types[2][1],
               len(dirs), start[0], start[1], start[2], dirs))


def orbit(edges, dims):
    """The images of a cycle (list of edges (p, q), p < q) under the symmetries of the box that
    keep the conditions: the reflections in x, y and z, and the exchange of x and y if the box
    has equal x- and y-ranges. Returned as a sorted list of distinct sorted edge tuples."""
    ext = [d - 1 for d in dims]
    perms = [(0, 1, 2)] + ([(1, 0, 2)] if dims[0] == dims[1] else [])
    forms = set()
    for perm in perms:
        for flip in itertools.product((0, 1), repeat=3):
            def f(p):
                r = [p[perm[k]] for k in range(3)]
                return tuple(ext[k] - r[k] if flip[k] else r[k] for k in range(3))
            forms.add(tuple(sorted(tuple(sorted((f(p), f(q)))) for p, q in edges)))
    return sorted(forms)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--box', required=True, help='box [0,a]x[0,b]x[0,c], given as a,b,c')
    ap.add_argument('--bound', choices=['none', 'brstar2', 'onebranch'], default='none',
                    help='bound on the x3-shadow (default none)')
    ap.add_argument('--maxlen', type=int, default=0, help='largest number of steps; 0 = no limit')
    ap.add_argument('--enumerate', action='store_true', help='list all such cycles')
    ap.add_argument('--threads', type=int, default=2, help='CP-SAT workers (default 2)')
    ap.add_argument('--time-limit', type=float, default=0, help='seconds in total; 0 = no limit')
    args = ap.parse_args()
    try:
        ub = [int(t) for t in args.box.split(',')]
        assert len(ub) == 3 and all(1 <= u <= 9 for u in ub)
    except (ValueError, AssertionError):
        ap.error('--box needs three integers a,b,c from 1 to 9')
    if args.threads < 1 or args.maxlen < 0 or args.time_limit < 0:
        ap.error('bad --threads, --maxlen or --time-limit')
    dims = tuple(u + 1 for u in ub)
    head = 'cpsat box=[0,%d]x[0,%d]x[0,%d] bound=%s maxlen=%s' % (
        ub[0], ub[1], ub[2], args.bound, args.maxlen or 'none')

    model, edge = build(dims, args.bound, args.maxlen)
    t0 = time.time()

    def solve():
        s = cp_model.CpSolver()
        s.parameters.num_workers = args.threads
        s.parameters.random_seed = 0
        if args.time_limit:
            s.parameters.max_time_in_seconds = max(0.1, args.time_limit - (time.time() - t0))
        return s, s.Solve(model)

    if not args.enumerate:
        s, st = solve()
        name = s.StatusName(st)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print(describe([k for k, e in edge.items() if s.BooleanValue(e)]))
            verdict = 'FEASIBLE (a cycle was found)'
        elif st == cp_model.INFEASIBLE:
            verdict = 'INFEASIBLE (proved: no such cycle in the box)'
        else:
            verdict = '%s (time limit reached; nothing proved)' % name
        print('RESULT %s: solver status %s after %.1f s' % (head, verdict, time.time() - t0))
        return

    # Each solution is excluded together with all its images under the symmetries, which are
    # solutions too; when the solver proves that no solution is left, the orbits found contain
    # every cycle of the kind in the box.
    classes = []
    while True:
        s, st = solve()
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            break
        orb = orbit([k for k, e in edge.items() if s.BooleanValue(e)], dims)
        classes.append(orb)
        for es in orb:
            model.AddBoolOr([edge[k].Not() for k in es])
    for line in sorted(describe(es) for orb in classes for es in orb):
        print('CYCLE ' + line)
    classes.sort()
    for i, orb in enumerate(classes):
        print('CLASS %d size=%d %s' % (i + 1, len(orb), describe(orb[0])))
    if st == cp_model.INFEASIBLE:
        verdict = 'enumeration complete (last solve INFEASIBLE)'
    else:
        verdict = 'enumeration INCOMPLETE (last solve %s)' % s.StatusName(st)
    print('RESULT %s enumerate: %s; %d cycles in %d symmetry classes; %.1f s'
          % (head, verdict, sum(len(o) for o in classes), len(classes), time.time() - t0))


if __name__ == '__main__':
    sys.stdout.reconfigure(line_buffering=True)
    main()
