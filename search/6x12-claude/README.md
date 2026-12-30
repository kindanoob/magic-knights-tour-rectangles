# Second full search on 6 × 12, by Claude

Question: is there a **closed** magic knight's tour on 6 × 12? Answer: no.

1. `list_ends.cpp` lists every way in which a closed tour with equal columns can look on its first three columns: the moves, and the numbers on them. Numbers are taken around the loop, so the move from 72 to 1 is a move like any other. The list has 16,937,582 entries.
2. `join.cpp` puts two such ends together, one of them turned by 180°. They must use different numbers. It then fills the middle, so that every row adds up to 438 and every column to 219.

Two symmetries save time: the board turned by 180°, and the tour walked backwards on the reflected board. If the move from 72 to 1 touches the outer three columns on one side, it cannot do so on the other side, so that side is always called the left one.

**Result of 29 December 2026:** all 4,096 jobs finished, 1,641,684 pairs of number sets, 90,848,340,627 search steps, no tour. `results.txt` has one line per job: number of the job, pairs of number sets, pairs of ends, pairs that pass the row test, search steps, tours.

## Controls

- `count_pairs.cpp` counts the pairs in a different way and gets the same 1,641,684.
- `random_tours.cpp` makes closed tours in which the three outer columns on each side add up to 219. Nothing is asked of the other lines. `control-tours.txt` holds 112 of them. `check_list.py`: all ends that belong in the list are there (193 of 220; in the other 27, column 4 or column 5 can no longer add up to 219, so they are left out on purpose). `join.cpp` in control mode takes the ends and the line sums of a given tour and fills the middle. It finds all 86 tours again whose two ends are both in the list.

## Run it

Linux, or MinGW on Windows, with 1 GB of disk space. About 25 to 60 minutes on 4 cores.

```
g++ -O3 -march=native -std=c++17 list_ends.cpp -o list_ends
g++ -O3 -march=native -std=c++17 -fopenmp join.cpp -o join
./list_ends ends.bin
./join ends.bin control control-tours.txt
mkdir jobs
./join ends.bin 4096 0 4096 jobs
python3 collect.py jobs
```

Start with an empty folder `jobs`. If the search is stopped, the same command goes on with the missing jobs. `join.cpp` stops if `ends.bin` is missing, too short or changed. `collect.py` checks that all 4,096 jobs are there, that they belong to the complete list, and that the number of pairs is the 1,641,684 of `count_pairs.cpp`. Then it writes `results.txt` and prints the totals.

SHA-256 of `ends.bin` (508,127,460 bytes), the same on Linux and on Windows:

```
7441569fc9e4df23e061eaf2b3b0d858f622b1dd9668b3d3ca7df01f5679a975
```
