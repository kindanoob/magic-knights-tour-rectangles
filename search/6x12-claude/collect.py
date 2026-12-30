"""Check that every job of the join is there exactly once and belongs to the complete list of ends, write results.txt
and print the totals.   Usage: python3 collect.py jobs"""
import os, sys

INPUT = '4096 parts, 16937582 ends, fingerprint 9185790988255861889'     # written by join.cpp
PAIRS = 1641684                                                          # counted separately by count_pairs.cpp

if len(sys.argv) != 2:
    sys.exit(__doc__)
folder = sys.argv[1]
if open(os.path.join(folder, 'input.txt')).read().strip() != INPUT:
    sys.exit('these jobs do not belong to the complete list of ends in 4096 parts')
names = sorted(x[:-5] for x in os.listdir(folder) if x.endswith('.done'))
if names != sorted(map(str, range(4096))):
    sys.exit('incomplete: %d of 4096 jobs' % len(names))
total, table = [0] * 5, []
for p in range(4096):
    lines = open(os.path.join(folder, '%d.done' % p)).read().split('\n')
    row = [int(x) for x in lines[0].split()]
    if len(row) != 5 or min(row) < 0 or (row[4] == 0) != (''.join(lines[1:]).strip() == ''):
        sys.exit('job %d is damaged' % p)
    total = [a + b for a, b in zip(total, row)]
    table.append(' '.join(map(str, [p] + row)))
if total[0] != PAIRS:
    sys.exit('wrong number of pairs: %d instead of %d' % (total[0], PAIRS))
with open('results.txt', 'w') as out:
    out.write('job pairs_of_number_sets pairs_of_ends pass_row_test search_steps tours\n' + '\n'.join(table) + '\n')
print('4096 jobs, totals', *total)
