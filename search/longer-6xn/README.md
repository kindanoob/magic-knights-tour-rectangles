# How the closed 6 × 24 and 6 × 28 tours were found

`extend.cpp` takes closed magic tours and tries to make them four columns longer: it opens a few moves near the right side, puts one path through the new columns into each opening, and keeps every line at the right sum. The idea of extending tours by such "braids" is George Jelliss's. Claude wrote the program, OpenAI Codex ran it from 6 × 24 to 6 × 28 and read the repeating rule of Theorem 2 off the results.

From this folder, on Linux or with MinGW:

```
g++ -O3 -std=c++17 extend.cpp -o extend
./extend 6 20 closed-6x24.txt 5 200 < ../../tours/closed-6x20.txt
./extend 6 24 closed-6x28.txt 5 200 < closed-6x24.txt
```

This takes a few seconds and gives 22 numbered tours on 6 × 24 and 198 on 6 × 28, if reflected and reversed tours count as one. Some of them are the same closed line with another starting cell: there are 11 and 99 different lines. The output files must not exist at the start, because the program adds to them. It looks at selected openings only and stops each attempt after 20 million steps, so these are not the total numbers. The proof does not depend on it: `python ../../prove_closed.py` starts from the finished 6 × 28 tour.
