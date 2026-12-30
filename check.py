#!/usr/bin/env python3
"""Check boards from a file. This program shares no code with build.py.

    python check.py tours/closed-6x28.txt
    python build.py 14 20 > my-tour.txt        then: python check.py my-tour.txt

A file may hold several boards with an empty line between them.
"""
import sys


def check(board):
    m, n = len(board), len(board[0])
    if any(len(row) != n for row in board):
        return 'WRONG: rows of different length'
    size = m * n
    where = {k: (r, c) for r, row in enumerate(board) for c, k in enumerate(row)}
    if len(where) != size or min(where) != 1 or max(where) != size:
        return 'WRONG: the numbers are not 1 to %d' % size

    def jump(a, b):
        (r, c), (s, d) = where[a], where[b]
        return (r - s) ** 2 + (c - d) ** 2 == 5

    for k in range(1, size):
        if not jump(k, k + 1):
            return "WRONG: %d to %d is not a knight's move" % (k, k + 1)
    rows, columns = {sum(row) for row in board}, {sum(col) for col in zip(*board)}
    if len(rows) > 1 or len(columns) > 1:
        return 'NOT MAGIC: row sums %s, column sums %s' % (sorted(rows), sorted(columns))
    kind = 'closed' if jump(size, 1) else 'open'
    return "CORRECT: %s magic knight's tour %d x %d, rows %d, columns %d" % (kind, m, n, rows.pop(), columns.pop())


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    raw = open(sys.argv[1], 'rb').read()
    text = raw.decode('utf-16' if raw[:2] in (b'\xff\xfe', b'\xfe\xff') else 'utf-8-sig')   # PowerShell may write UTF-16
    if not all(x.isdecimal() for x in text.split()):
        print('WRONG: the file must contain whole numbers only, separated by spaces')
        return 1
    blocks = [b for b in text.replace('\r', '').split('\n\n') if b.strip()]
    answers = [check([[int(x) for x in line.split()] for line in b.splitlines() if line.strip()]) for b in blocks]
    for a in answers:
        print(a)
    return 0 if answers and all(a.startswith('CORRECT') for a in answers) else 1


sys.exit(main())
