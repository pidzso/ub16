"""Re-check every cycle printed by a search program with the exact tests of ub16_check.py.

Reads the output of cpsat_search.py (a file, or standard input with '-') and, for every line that contains a cycle as a start point and a direction string,
e.g. 'example=(0,1,0) XYxYZZZy...', checks with the functions of ../ub16_check.py: the walk
closes, its points are distinct, the polygon is simple (exact pairwise segment test), each
shadow is the drawing of its shadow graph (two projected segments meet only in a common end
point, and no projected point lies inside a projected segment), and the type of each shadow
(path, tree with its branch-point degrees, or not a tree) with its number of leaves. If the
line states shadow types (x1=..., x2=..., x3=...), leaves (leaves=a,b,c), or a length
(minlen=n or steps=n), they are compared with the computed ones. With --box a,b,c the cycle
must lie in [0,a]x[0,b]x[0,c]. With --cycle "LINE" the single given line is checked instead
of a file. Exit status 0 if every check passes, 1 otherwise.

x1, x2, x3 denote the yz-, xz- and xy-shadow of the paper.
"""
import argparse
import os
import re
import sys

sys.dont_write_bytecode = True  # leave no cache files next to ub16_check.py
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir))
import ub16_check as uc  # noqa: E402  (the checker of the paper, one folder up)

CYCLE = re.compile(r'\((-?\d+),(-?\d+),(-?\d+)\) ([XxYyZz]+)')
TYPES = re.compile(r'x([123])=(path|\[[0-9,]*\])')
LEAVES = re.compile(r'leaves=(\d+),(\d+),(\d+)')
LENGTH = re.compile(r'(?:minlen|steps)=(\d+)')


def shadow_types(pts):
    """For each shadow: (type, leaves, drawing_ok); type is 'path', '[d1,d2,...]' or 'not a tree'."""
    out = []
    for kind, branch, leaves, adj, V, E, drawing in uc.analyse(pts):
        if kind == 'path':
            t = 'path'
        elif kind == 'tree':
            t = '[' + ','.join(str(d) for d in sorted(branch.values(), reverse=True)) + ']'
        else:
            t = 'not a tree'
        out.append((t, len(leaves), drawing))
    return out


def check_line(line, box):
    m = CYCLE.search(line)
    start, dirs = tuple(int(c) for c in m.groups()[:3]), m.group(4)
    pts = uc.walk(start, dirs)
    problems = []
    if pts[-1] != pts[0]:
        problems.append('walk does not close')
    if len(set(pts[:-1])) != len(dirs):
        problems.append('points not distinct')
    ok, why = uc.simple_closed(pts)
    if not ok:
        problems.append('not simple: ' + why)
    if box and not all(0 <= p[k] <= box[k] for p in pts for k in range(3)):
        problems.append('leaves the box')
    types = shadow_types(pts)
    for k, (t, nl, drawing) in enumerate(types):
        if not drawing:
            problems.append('x%d-shadow is not the drawing of its graph' % (k + 1))
    for k, t in TYPES.findall(line):
        if types[int(k) - 1][0] != t:
            problems.append('x%s-shadow is %s, line says %s' % (k, types[int(k) - 1][0], t))
    lv = LEAVES.search(line)
    if lv and tuple(int(c) for c in lv.groups()) != tuple(nl for _, nl, _ in types):
        problems.append('leaves %s, line says %s' % (tuple(nl for _, nl, _ in types), lv.groups()))
    ln = LENGTH.search(line)
    if ln and int(ln.group(1)) != len(dirs):
        problems.append('length %d, line says %s' % (len(dirs), ln.group(1)))
    summary = '%d steps from %s; x1 %s, x2 %s, x3 %s; leaves %d,%d,%d' % (
        len(dirs), start, types[0][0], types[1][0], types[2][0], types[0][1], types[1][1], types[2][1])
    return summary, problems


def read_lines(path):
    """Lines of a text file in UTF-8 or UTF-16 (as written by some shells' redirection)."""
    if path == '-':
        return sys.stdin.read().splitlines()
    raw = open(path, 'rb').read()
    enc = 'utf-16' if raw[:2] in (b'\xff\xfe', b'\xfe\xff') else 'utf-8-sig'
    return raw.decode(enc).splitlines()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('file', nargs='*', help="output of a search program, or '-' for standard input")
    ap.add_argument('--box', help='require every cycle to lie in [0,a]x[0,b]x[0,c], given as a,b,c')
    ap.add_argument('--cycle', help='check this one line instead of a file, e.g. '
                    '"x1=path x2=path x3=[4] leaves=2,2,4 example=(0,0,0) XZXZ..."')
    args = ap.parse_args()
    if (len(args.file) != 1) == (args.cycle is None):
        ap.error('give one file or --cycle')
    box = tuple(int(t) for t in args.box.split(',')) if args.box else None
    n = bad = 0
    for line in ([args.cycle] if args.cycle else read_lines(args.file[0])):
        if not CYCLE.search(line):
            continue
        n += 1
        summary, problems = check_line(line, box)
        print(('ok   ' if not problems else 'FAIL ') + summary + ''.join('; ' + p for p in problems))
        bad += bool(problems)
    print('VERIFY %d cycles checked: %s' % (n, 'all checks passed' if not bad else '%d FAILED' % bad))
    sys.exit(1 if bad or n == 0 else 0)


if __name__ == '__main__':
    main()
