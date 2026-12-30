#!/usr/bin/env python3
"""Build a magic knight's tour on any rectangle that has one.

    python build.py 14 20              print a tour on 14 x 20
    python build.py --all 60           build and check every board with both sides up to 60
    python build.py --closed 28        print a closed tour on 6 x 28
    python build.py --closed --all 200 build and check one closed tour for each possible 6 x n up to 6 x 200

Magic = all rows have the same sum and all columns have the same sum. Diagonals do not count.
Theorem 1 uses the pieces in pieces.json, Theorem 2 the boards in tours/. Both are explained in PROOF.md.
Cells are (row, column), counted from 1, row 1 on top.
"""
import json, os, sys

PIECES = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pieces.json')))


def lengthen(path, cut, crossings, j, b=4):
    """Insert j copies of a block of b columns after column `cut`.
    crossings: [index, cells], the path crosses the cut after its cell number `index`; `cells` are the
    cells visited in one block, listed from left to right."""
    cross = {i: cells for i, cells in crossings}
    out = []
    for i, (r, c) in enumerate(path, 1):
        out.append((r, c if c <= cut else c + b * j))
        if i in cross:
            going_right = c <= cut
            blocks = range(j) if going_right else range(j - 1, -1, -1)
            for k in blocks:
                cells = cross[i] if going_right else cross[i][::-1]
                out += [(x, cut + b * k + y) for x, y in cells]
    return out


def tour(name, j=0):
    p = PIECES[name]
    path = [tuple(c) for c in p['path']]
    return lengthen(path, p['cut'], p['block'], j) if 'cut' in p else path


def strip(name, j=0):
    p = PIECES[name]
    a, b = ([tuple(c) for c in p[w]] for w in ('W1', 'W2'))
    if 'cut' in p:
        a, b = lengthen(a, p['cut'], p['block1'], j), lengthen(b, p['cut'], p['block2'], j)
    return a, b


def knight(a, b):
    return {abs(a[0] - b[0]), abs(a[1] - b[1])} == {1, 2}


def wrap(halves, dr, dc, inner):
    """Strip lemma: first half of the strip, then the old tour moved by (dr, dc), then the second half backwards."""
    old = [(r + dr, c + dc) for r, c in inner]
    a, b = halves
    if not (knight(a[-1], old[0]) and knight(b[-1], old[-1])):
        a, b = b, a
    assert knight(a[-1], old[0]) and knight(b[-1], old[-1]), 'pieces do not link'
    return a + old + b[::-1]


def back(halves):
    """The same climbing strip walked backwards, with its rows 1, 2, 3, 4 moved to 3, 4, 1, 2."""
    return tuple([((r + 1) % 4 + 1, c) for r, c in w[::-1]] for w in halves)


def tower8(m):
    """m x 8 board, m even, m >= 8, both ends in row 1 at columns 3 and 6 (for m = 8: row 2, columns 2 and 7)."""
    h = 8 if m % 4 == 0 else 10
    p = tour('B8a' if h == 8 else 'B10')
    while h < m:
        p, h = wrap(strip('S8'), 4, 0, p), h + 4
    return p


def wide8(n):
    """8 x n board, n even, n >= 16, both ends in row 1 at columns 3 and 4."""
    inner = tour('B8b') if n == 16 else tower8(n - 8)
    return wrap(strip('T8'), 0, 8, [(c, r) for r, c in inner])


def build(m, n):
    """A magic tour on m x n as a list of cells, or None if there is none."""
    if m % 2 or n % 2 or (m % 4 and n % 4) or min(m, n) == 2:
        return None
    if m % 4:                                   # make the number of rows a multiple of 4
        p = build(n, m)
        return p and [(c, r) for r, c in p]
    if m == 4 and n % 4 == 0 and n < m:
        m, n = n, m
    if m == 4 or n == 4:
        k = n if m == 4 else m
        if k < 18:
            return None
        p = tour('A18', (k - 18) // 4) if k % 4 == 2 else tour('A20', (k - 20) // 4)
        return p if m == 4 else [(c, r) for r, c in p]
    if n == 6:
        return None if m == 8 else [(c, r) for r, c in tour('E12', (m - 12) // 4)]
    if n == 8:
        return tower8(m)
    if m == 8 and n < 16:
        return [(c, r) for r, c in tower8(n)]
    if n == 10:
        p, h = tour('B810'), 8
        while h < m:
            p, h = wrap(strip('S10'), 4, 0, p), h + 4
        return p
    if n < 16 and m >= 16:
        if n == 12:                             # 12 rows, m columns, then turned
            return [(c, r) for r, c in build(12, m)]
        q = wrap(strip('F12', (m - 12) // 4), 6, 0, wide8(m))      # n = 14
        return [(c, r) for r, c in q]
    if n < 16:                                  # m = 12, n = 12 or 14
        return tour('X12%d' % n)
    p, h, up = wide8(n), 8, True
    while h < m:                                # climbing strips, forwards and backwards in turn
        d = strip('D16', (n - 16) // 4) if n % 4 == 0 else strip('D18', (n - 18) // 4)
        p, h, up = wrap(d if up else back(d), 4, 0, p), h + 4, not up
    return p


def is_magic(path, m, n):
    """Check everything from scratch."""
    N = m * n
    if len(path) != N or set(path) != {(r, c) for r in range(1, m + 1) for c in range(1, n + 1)}:
        return False
    if not all(knight(a, b) for a, b in zip(path, path[1:])):
        return False
    rows, cols = [0] * (m + 1), [0] * (n + 1)
    for t, (r, c) in enumerate(path, 1):
        rows[r] += t
        cols[c] += t
    return all(2 * s == n * (N + 1) for s in rows[1:]) and all(2 * s == m * (N + 1) for s in cols[1:])


def show(path, m, n):
    g = [[0] * n for _ in range(m)]
    for t, (r, c) in enumerate(path, 1):
        g[r - 1][c - 1] = t
    w = len(str(m * n))
    return '\n'.join(' '.join('%*d' % (w, x) for x in row) for row in g)


# ---- Theorem 2: closed tours with six rows ----

STRIP = [[(1, 11), (0, 1), (2, 17), (3, 21)],     # (i, s) stands for the number cuts(n)[i] + s
         [(2, 18), (3, 20), (1, 10), (0, 2)],
         [(0, 6), (1, 12), (3, 22), (2, 16)],
         [(3, 19), (2, 13), (0, 3), (1, 9)],
         [(1, 7), (0, 5), (2, 15), (3, 23)],
         [(2, 14), (3, 24), (1, 8), (0, 4)]]


def cuts(n):
    """The four moves that are opened on 6 x n, n = 28, 32, ...: from each of these numbers to the next one."""
    j = (n - 28) // 4
    return [28 + 2 * j, 51 + 8 * j, 117 + 16 * j, 140 + 22 * j]


def longer(board):
    """From a closed magic tour 6 x n, n = 28 + 4j, with the properties 1 and 2 of PROOF.md, section 7, to one on 6 x (n + 4)."""
    cut = cuts(len(board[0]))
    return [[k + 6 * sum(k > x for x in cut) for k in row] + [cut[i] + s for i, s in new]
            for row, new in zip(board, STRIP)]


def read_board(name):
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'tours', name)) as f:
        return [[int(x) for x in line.split()] for line in f if line.strip()]


def closed(n):
    """A closed magic tour on 6 x n as a table of numbers, or None if there is none."""
    if n % 4 or n < 16:
        return None
    start = min(n, 28)
    board = read_board('closed-6x%d.txt' % start)
    if not is_closed_magic(board, start):
        sys.exit('tours/closed-6x%d.txt is damaged: not a closed magic tour 6 x %d' % (start, start))
    for _ in range(start, n, 4):
        board = longer(board)
    return board


def is_closed_magic(board, n):
    """Is the table a closed magic tour with exactly 6 rows and n columns?"""
    m = 6
    if len(board) != m or any(len(row) != n for row in board):
        return False
    where = {board[r][c]: (r + 1, c + 1) for r in range(m) for c in range(n)}
    if set(where) != set(range(1, m * n + 1)):
        return False
    path = [where[k] for k in range(1, m * n + 1)]
    return is_magic(path, m, n) and knight(path[-1], path[0])


def exists(m, n):
    """The condition of Theorem 1, written without the construction."""
    m, n = min(m, n), max(m, n)
    return (m % 2 == 0 and n % 2 == 0 and (m % 4 == 0 or n % 4 == 0)
            and m != 2 and not (m == 4 and n <= 16) and (m, n) != (6, 8))


def size(text, least=1):
    """A whole number from the command line."""
    if not text.isdecimal() or int(text) < least:
        sys.exit('%s: a whole number, at least %d, is needed\n%s' % (text, least, __doc__))
    return int(text)


def main(args):
    if args[:2] == ['--closed', '--all'] and len(args) == 3:
        good, bad = 0, []
        for n in range(1, size(args[2], 16) + 1):
            board = closed(n)
            if (board is not None) != (n % 4 == 0 and n >= 16) or (board and not is_closed_magic(board, n)):
                bad.append(n)
            elif board:
                good += 1
        print('closed tours 6 x n built and checked:', good, ' failures:', bad or 'none')
        return 1 if bad else 0
    if args[:1] == ['--closed'] and len(args) == 2:
        n = size(args[1])
        board = closed(n)
        if board is None:
            print('no closed magic knight\'s tour exists on 6 x %d' % n)
        else:
            if not is_closed_magic(board, n):
                sys.exit('internal error: not a closed magic tour')
            w = len(str(6 * len(board[0])))
            print('\n'.join(' '.join('%*d' % (w, x) for x in row) for row in board))
        return 0
    if args[:1] == ['--all'] and len(args) == 2:
        top = size(args[1], 8)
        good, none, bad = 0, [], []
        for m in range(2, top + 1):
            for n in range(m, top + 1):
                p = build(m, n)
                q = build(n, m)
                if (p is None) == exists(m, n) or (q is None) == exists(m, n):
                    bad.append((m, n))
                elif p is None:
                    if m % 2 == 0 and n % 2 == 0 and not (m % 4 and n % 4):
                        none.append((m, n))
                elif is_magic(p, m, n) and is_magic(q, n, m):
                    good += 1
                else:
                    bad.append((m, n))
        print('boards built and checked (both orientations):', good)
        print('boards with right parity but no tour:', ' '.join('%dx%d' % b for b in none if b[0] > 2), '(and all 2 x n)')
        print('failures:', bad or 'none')
        return 1 if bad else 0
    elif len(args) == 2:
        m, n = size(args[0], 2), size(args[1], 2)
        p = build(m, n)
        if p is None:
            print('no magic knight\'s tour exists on %d x %d' % (m, n))
        else:
            if not is_magic(p, m, n):
                sys.exit('internal error: not a magic tour')
            print(show(p, m, n))
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
