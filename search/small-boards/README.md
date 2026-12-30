# Full searches on 4 × n and 6 × 8

| Board | Programs | Positions | Magic tours |
|---|---|---|---|
| 6 × 8 | `two_ended`, `one_ended`, `codex_plain` | 2,454,336,136; 3,292,189,313; 3,665,049,100 | 0 |
| 4 × 16 | `four_rows`, `codex_halves`, `two_ended` | 8,812,448,483 (`two_ended`) | 0 |
| 4 × 14 | `four_rows`, `codex_halves`, `two_ended` | 527,376,499 (`two_ended`) | 0 |
| 4 × 6 to 4 × 12 | `four_rows`, `codex_halves`, `two_ended` | small | 0 |

- `two_ended.cpp` builds the tour from both ends at once.
- `one_ended.cpp` was written separately and builds it from one end.
- `four_rows.cpp` works only on 4 × *n* and combines two walks through all columns.
- `codex_halves.cpp` uses the same splitting of 4 × *n* into two halves, but with the actual cells and complete line sums.
- `codex_plain.cpp` builds the tour from one end with other limits than `one_ended`. It is for six rows.
- `plain.cpp` cuts only dead ends and uses no sums. It was used to test the others on boards up to 6 × 6.

Claude wrote the programs without `codex` in the name, OpenAI Codex the other two. Why they cannot miss a tour is explained in [`SEARCHES.md`](../../SEARCHES.md).

**Control.** On 4 × 18, `four_rows` and `codex_halves` both find 32 pairs of halves. Each can be walked in two directions, which gives 64 numbered boards, or 16 if reflected and rotated boards count as one. This is the number that Awani Kumar gave in 2018.

## Run it

Linux:

```
for p in two_ended one_ended four_rows codex_halves codex_plain plain; do g++ -O3 -march=native -std=c++17 $p.cpp -o $p; done
for n in 6 8 10 12 14 16 18; do ./four_rows $n; ./codex_halves $n; done
for n in 6 8 10 12 14 16; do ./two_ended 4 $n; done
./two_ended 6 8
./one_ended 6 8
for s in $(seq 0 47); do ./codex_plain 8 $s; done
```

Windows PowerShell, with g++ from MinGW-w64:

```
foreach ($p in 'two_ended','one_ended','four_rows','codex_halves','codex_plain','plain') { g++ -O3 -march=native -std=c++17 "$p.cpp" -o "$p.exe" }
foreach ($n in 6,8,10,12,14,16,18) { .\four_rows.exe $n; .\codex_halves.exe $n }
foreach ($n in 6,8,10,12,14,16) { .\two_ended.exe 4 $n }
.\two_ended.exe 6 8
.\one_ended.exe 6 8
foreach ($s in 0..47) { .\codex_plain.exe 8 $s }
```

`two_ended` takes about 12 minutes on 4 × 16 and a few minutes on 6 × 8. `./two_ended 6 8 0 40` runs only part 0 of 40, and the same works for `one_ended`. `codex_plain` takes the number of columns (even, 4 to 12) and the starting cell. All programs refuse arguments they cannot handle. `two_ended` also takes a time limit in seconds after the two part numbers; a run that stops early says INCOMPLETE and does not count as a result.
