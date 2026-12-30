#!/usr/bin/env python3
"""Check the finite list of facts used in the proof of Theorem 1 (PROOF.md, part 1).

The inventory comes first: pieces.json must hold exactly the 15 pieces of PROOF.md with the right sizes and cuts.
1. The single boards are magic knight's tours.
2. Every strip is balanced (its two halves cover it, and agree in number of cells and in sum in every row and column).
3. Lengthened pieces follow the rule of Lemma 2: the marked moves are exactly those that cross the cut, and the lists
   of new cells cover the block of four columns once. They are magic / balanced for j = 0, 1, 2 blocks. By Lemma 2 this
   is enough for every j. (j = 3..12 are checked too, as a test of the argument.)
4. All links between pieces are knight's moves. The cells that take part lie left of the cut, so they do not move
   when a piece gets longer.
5. Every move of the climbing strips joins an outer row (1 or 4) and an inner row (2 or 3).
"""
from build import PIECES, back, is_magic, knight, strip, tour

facts = 0


def fact(ok, text):
    global facts
    if not ok:
        raise SystemExit('FALSE: ' + text)
    facts += 1
    print('ok  ' + text)


def balanced(halves, m, n):
    a, b = halves
    if len(a) != len(b) or len(set(a) | set(b)) != m * n or len(a) + len(b) != m * n:
        return False
    if not all(1 <= r <= m and 1 <= c <= n for r, c in a + b):
        return False
    if not all(knight(x, y) for w in halves for x, y in zip(w, w[1:])):
        return False
    count, total = {}, {}
    for sign, w in ((1, a), (-1, b)):
        for t, (r, c) in enumerate(w, 1):
            for line in (('row', r), ('column', c)):
                count[line] = count.get(line, 0) + sign
                total[line] = total.get(line, 0) + sign * t
    return not any(count.values()) and not any(total.values())


def ends(halves):
    return [halves[0][0], halves[1][0]]


def links(halves):
    return [halves[0][-1], halves[1][-1]]


def fits(halves, old, dr, dc):
    """Do the last cells of the halves reach the two ends `old` of the inner board, moved by (dr, dc)?"""
    a, b = links(halves)
    x, y = [(r + dr, c + dc) for r, c in old]
    return (knight(a, x) and knight(b, y)) or (knight(a, y) and knight(b, x))


EXPECTED = {   # kind, rows, columns without the red frame, cut
    'B8a': ('tour', 8, 8, None), 'B8b': ('tour', 8, 8, None), 'B10': ('tour', 10, 8, None), 'B810': ('tour', 8, 10, None),
    'X1212': ('tour', 12, 12, None), 'X1214': ('tour', 12, 14, None),
    'A18': ('tour', 4, 18, 13), 'A20': ('tour', 4, 20, 13), 'E12': ('tour', 6, 12, 4),
    'S8': ('strip', 4, 8, None), 'S10': ('strip', 4, 10, None), 'T8': ('strip', 8, 8, None),
    'D16': ('strip', 4, 16, 12), 'D18': ('strip', 4, 18, 12), 'F12': ('strip', 6, 12, 4)}
fact({k: (v['kind'], v['rows'], v['cols'], v.get('cut')) for k, v in PIECES.items()} == EXPECTED,
     'pieces.json holds exactly the 15 pieces of PROOF.md, with the right sizes and cuts')
turned = lambda cells: [(c, r) for r, c in cells]
fixed_tours = {k: v for k, v in PIECES.items() if v['kind'] == 'tour' and 'cut' not in v}
for k, v in fixed_tours.items():
    fact(is_magic(tour(k), v['rows'], v['cols']), 'board %-6s %2d x %-2d is a magic knight\'s tour' % (k, v['rows'], v['cols']))
for k, v in PIECES.items():
    if 'cut' in v:
        paths = [(v['path'], v['block'])] if v['kind'] == 'tour' else [(v['W1'], v['block1']), (v['W2'], v['block2'])]
        crossing = [[i for i, (a, b) in enumerate(zip(p, p[1:]), 1) if (a[1] <= v['cut']) != (b[1] <= v['cut'])] for p, _ in paths]
        cells = sorted(tuple(c) for _, block in paths for _, new in block for c in new)
        fact(crossing == [sorted(i for i, _ in block) for _, block in paths]
             and cells == [(r, c) for r in range(1, v['rows'] + 1) for c in range(1, 5)],
             '%-6s the marked moves are those across the cut, the lists cover the new block once' % k)
        good = all((is_magic(tour(k, j), v['rows'], v['cols'] + 4 * j) if v['kind'] == 'tour' else
                    balanced(strip(k, j), v['rows'], v['cols'] + 4 * j)) for j in range(13))
        fact(good, '%-6s %2d x (%d + 4j) is %s for j = 0, 1, 2 (and 3..12)' % (
            k, v['rows'], v['cols'], 'a magic knight\'s tour' if v['kind'] == 'tour' else 'a balanced strip'))
    elif v['kind'] == 'strip':
        fact(balanced(strip(k), v['rows'], v['cols']), 'strip %-6s %2d x %-2d is balanced' % (k, v['rows'], v['cols']))

e = lambda p: [p[0], p[-1]]
s8, s10, t8 = strip('S8'), strip('S10'), strip('T8')
fact(fits(s8, e(tour('B8a')), 4, 0), 'S8 fits on B8a')
fact(fits(s8, e(tour('B10')), 4, 0), 'S8 fits on B10')
fact(fits(s8, ends(s8), 4, 0), 'S8 fits on S8')
fact(fits(s10, e(tour('B810')), 4, 0), 'S10 fits on B810')
fact(fits(s10, ends(s10), 4, 0), 'S10 fits on S10')
fact(fits(t8, turned(e(tour('B8b'))), 0, 8), 'T8 fits beside B8b turned')
fact(fits(t8, turned(e(tour('B10'))), 0, 8), 'T8 fits beside B10 turned')
fact(fits(t8, turned(ends(s8)), 0, 8), 'T8 fits beside a tower that ends in S8, turned')
for name in ('D16', 'D18', 'F12'):
    fact(all(p[i][1] <= PIECES[name]['cut'] for p in strip(name) for i in (0, -1)), '%s: all four ends lie left of the cut' % name)
for name in ('D16', 'D18'):
    fact(all((a[0] in (1, 4)) != (b[0] in (1, 4)) for j in range(3) for w in strip(name, j) for a, b in zip(w, w[1:])),
         '%s: every move joins an outer and an inner row, j = 0, 1, 2' % name)
for name, n0 in (('D16', 16), ('D18', 18)):
    for j in range(3):
        d = strip(name, j)
        r = back(d)
        fact(balanced(r, 4, n0 + 4 * j), '%s backwards is balanced, j = %d' % (name, j))
        fact(fits(d, ends(t8), 4, 0), '%s fits on T8, j = %d' % (name, j))
        fact(fits(r, ends(d), 4, 0) and fits(d, ends(r), 4, 0), '%s and its backwards form fit on each other, j = %d' % (name, j))
for j in range(3):
    fact(fits(strip('F12', j), ends(t8), 6, 0), 'F12 fits on T8, j = %d' % j)
if facts != 56:
    raise SystemExit('FALSE: %d facts checked instead of 56' % facts)
print(facts, 'facts checked, all true')
