# First full search on 6 × 12, by OpenAI Codex

These programs look for **all** magic knight's tours on 6 × 12, open and closed. They found 32 numbered boards. These are 8 tours if rotated and reflected boards count as one, the same number that Awani Kumar gave in 2018, and 4 if reversed tours also count as the same. All are open. They are in `../../tours/open-6x12-all.txt`.

- `prefix.cpp` lists the possible first three columns, separately for 0, 1 and 2 ends of the tour among them: 9,579,604, 1,667,912 and 7,521,040 entries.
- `join.cpp` joins two ends and fills the middle: 512 jobs, 155,399,899,486 pairs of ends, 397,812,352,299 search steps, 93 minutes on 4 cores.
- `collect.py` checks that all jobs are there, adds them up, and writes `results.txt` and the list of tours. `check2.py` checks the tours.
- `results.txt` has one line per job of Codex's full run: number of the job, pairs of number sets, pairs of ends, pairs that pass the row test, search steps, tours (each stands for four numbered boards).

Codex ran the full search twice with the same totals. Claude read the programs, checked the 32 tours, and repeated 42 of the 512 jobs with the same numbers. For closed tours, the second search in `../6x12-claude` is a check by a different program.

## Run it

Linux, with 1 GB of disk space. On Windows (g++ from MinGW-w64) use Git Bash, because the output redirection of older PowerShell versions changes binary data. `join` stops if a list is damaged.

```
g++ -O3 -march=native prefix.cpp -o prefix
g++ -O3 -march=native -fopenmp join.cpp -o join
mkdir -p cache progress/jobs      # progress/jobs must be empty at the start
for i in 0 1 2; do ./prefix $i 0 1 1 > cache/p$i || echo "p$i FAILED"; done
./join cache
python3 collect.py
```

`join.cpp` stops if one of the three lists is missing, too short or changed. SHA-256 of the lists:

```
1fcbfcb7786f56070ec83f7fb80472ed02aada324564f3faec0ff637e4beb39c  p0
f5c18c50cd8bbc9fe86426dec861efac5e4b276a8d418c828e0d841d31528a07  p1
12d5bf1416c3be4ca7f258adb9865723b690f2076699b6a6f540b5e424b88a48  p2
```
