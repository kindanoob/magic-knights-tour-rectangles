#!/usr/bin/env python3
"""Check the facts behind Theorem 2 (PROOF.md, part 2). Every number is kept as a pair (p, q) that means p + q*j,
where the board is 6 x n with n = 28 + 4j. It checks the starting boards, the places of the opened moves and of the new
cells, the weights, and the sums as formulas in j. That old cells keep their weight, and the step from j to j + 1, are
proved in words in PROOF.md. At the end it checks the two closed 10 x 12 tours."""
from build import STRIP, cuts, is_closed_magic, read_board

facts = 0


def fact(ok, text):
    global facts
    if not ok:
        raise SystemExit('FALSE: ' + text)
    facts += 1
    print('ok  ' + text)


def knight(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 == 5


# columns are counted from the border: 0 is the last old column, 1 to 4 are the new ones
CUT = [(28, 2), (51, 8), (117, 16), (140, 22)]
OPENED = [((2, 0), (4, -1)), ((6, -1), (4, 0)), ((3, 0), (1, -1)), ((3, -1), (5, 0))]
AFTER = [2, 2, 4, 4]           # the next cut comes after the 2nd, 2nd, 4th, 4th cell of the new runs

for n in (16, 20, 24, 28):
    fact(is_closed_magic(read_board('closed-6x%d.txt' % n), n), '6 x %d is a closed magic tour' % n)
fact(all(cuts(28 + 4 * j) == [p + q * j for p, q in CUT] for j in (0, 1)), 'build.py opens the same four moves')

seed = read_board('closed-6x28.txt')
place = {seed[r][c]: (r + 1, c + 1 - 28) for r in range(6) for c in range(28)}
fact(all((place[p], place[p + 1]) == o for (p, q), o in zip(CUT, OPENED)), 'the four moves on 6 x 28 are at the places given')

run = [{}, {}, {}, {}]
for r in range(6):
    for c in range(4):
        i, s = STRIP[r][c]
        run[i][s - 6 * i] = (r + 1, c + 1)
fact(all(sorted(x) == [1, 2, 3, 4, 5, 6] for x in run), 'the 24 new cells form four runs of six numbers')
for i in range(4):
    cells = [OPENED[i][0]] + [run[i][k] for k in range(1, 7)] + [OPENED[i][1]]
    fact(all(knight(a, b) for a, b in zip(cells, cells[1:])), "run %d fits into its opening: seven knight's moves" % (i + 1))
    moved = [(r, c + 4) for r, c in OPENED[i]]
    fact([run[i][AFTER[i]], run[i][AFTER[i] + 1]] == moved, 'the move opened next lies inside run %d, four columns further' % (i + 1))
    fact(CUT[i][1] == 6 * i + AFTER[i], 'its number is the number of cut %d on the longer board' % (i + 1))


def weight(k):
    return sum(k > p for p, q in CUT)


fact(all(sum(weight(seed[r][c]) for r in range(6)) == 12 for c in range(28)), 'weights add up to 12 in every column of 6 x 28')
row = [sum(map(weight, seed[r])) for r in range(6)]
fact(row == [56, 56, 55, 57, 56, 56], 'weights of the rows of 6 x 28: 56, 56, 55, 57, 56, 56')
new = [[i + (s - 6 * i > AFTER[i]) for i, s in STRIP[r]] for r in range(6)]
fact(all(sum(new[r][c] for r in range(6)) == 12 for c in range(4)), 'weights add up to 12 in every new column')
fact(all(sum(x) == 8 for x in new), 'and to 8 in every row of the new columns')


def total(cells):
    return (sum(CUT[i][0] + s for i, s in cells), sum(CUT[i][1] for i, s in cells))


fact(all(total([STRIP[r][c] for r in range(6)]) == (579, 72) for c in range(4)), 'every new column adds up to 579 + 72j = 3(6(n+4) + 1)')
fact(3 * (6 * 32 + 1) == 579 and 3 * 6 * 4 == 72, 'that is the column sum of the longer board, and old columns need 72 more')
strip = [total(STRIP[r]) for r in range(6)]
fact(strip == [(a, 48) for a in (386, 386, 392, 380, 386, 386)], 'new part of the rows: 386, 386, 392, 380, 386, 386, plus 48j')
fact(all(6 * w + a == 722 for w, (a, b) in zip(row, strip)), 'every row grows by 6 * weight + new part = 722 + 96j')
fact(all((n + 4) * (6 * n + 25) - n * (6 * n + 1) == 2 * (722 + 96 * j) for j in (0, 1, 2) for n in [28 + 4 * j]),
     'that is what the longer board needs (polynomials of degree 2 in j that agree at j = 0, 1, 2)')


def lines(board, up, left):
    """The moves of the closed tour as pairs of cells, on the board reflected top to bottom (up) and left to right (left)."""
    m, n = len(board), len(board[0])
    where = {board[r][c]: (m - 1 - r if up else r, n - 1 - c if left else c) for r in range(m) for c in range(n)}
    return {frozenset((where[k], where[k % (m * n) + 1])) for k in where}


a, b = read_board('closed-10x12-a.txt'), read_board('closed-10x12-b.txt')
fact(is_closed_magic(a, 12, 10), 'side result: closed-10x12-a.txt is a closed magic tour on 10 x 12')
fact(is_closed_magic(b, 12, 10), 'side result: closed-10x12-b.txt is a closed magic tour on 10 x 12')
fact(all(lines(a, 0, 0) != lines(b, u, v) for u in (0, 1) for v in (0, 1)),
     'side result: they stay different under reflections, rotation by 180 degrees, reversal and another start')
if facts != 31:
    raise SystemExit('FALSE: %d facts checked instead of 31' % facts)
print(facts, 'facts checked, all true')
