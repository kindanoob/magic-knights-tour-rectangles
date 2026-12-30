# Why the full searches cannot miss a tour

Eight boards in `PROOF.md` are excluded by computer: 4 × 6, 4 × 8, …, 4 × 16 and 6 × 8 (no magic tour), and 6 × 12 (no closed magic tour). A search is only a proof if every shortcut in it is safe. This page explains the shortcuts of each program. OpenAI Codex pointed out that these arguments were missing and drafted most of them.

*N* is the number of cells. Rows and columns together are called **lines**.

## 1. Two facts used everywhere

**Symmetries.** Reflecting the board, rotating it by 180°, and walking the tour backwards (*t* becomes *N* + 1 − *t*) turn magic tours into magic tours. So a program may leave out a case if it looks at one of its images.

**Dead ends.** Suppose that part of the tour is fixed and the rest has to be one path through all free cells. Then every free cell needs two neighbours among the free cells and the cells where the path has to go on. Only the last cell of the whole tour can do with one. If a cell has none, or too many cells have only one, the case can be dropped.

All searches that use sums also use this: the numbers that are still missing in a line are different, and they must come from the numbers not yet used. So their sum lies between a smallest and a largest value. A case outside these limits can be dropped.

## 2. Four rows

`four_rows.cpp` (by Claude) and `codex_halves.cpp` (by OpenAI Codex) use a special property of boards with four rows. Let *n* be even, *N* = 4*n*. Call the rows 1 and 4 **outer** and the rows 2 and 3 **inner**. That a tour on four rows consists of two half-tours, joined by one move between the inner rows, was found by C. Flye Sainte-Marie in 1877, as [Jelliss writes](https://www.mayhematics.com/t/mg.htm). Jelliss used the half-tours in 2003 to exclude 4 × 6.

**The tour falls into two halves.** A knight never moves from an outer cell to an outer cell. The 2*n* outer cells have together 4*n* − *e* moves of the tour, where *e* is the number of tour ends (0, 1 or 2) that are outer. All of these go to inner cells. The tour has 4*n* − 1 moves, so *e* − 1 moves join two inner cells.

A move between an outer and an inner cell changes the colour of the cell and also changes outer to inner or back. So the cells fall into two classes, black outer with white inner cells and white outer with black inner cells, and such a move stays in its class. The tour visits both classes, so it needs a move between two inner cells. Hence *e* = 2, and there is exactly one such move. It cuts the tour into two halves. Each half visits one class completely, begins at an outer cell (seen from the end of the tour), and alternates between outer and inner cells.

**Halves are walks on columns.** In each class every column contains exactly one outer and one inner cell. So a half is known if we know the columns it visits. A step of one column goes together with two rows and a step of two columns with one row, and inside a class each such step is possible. So the halves are exactly the walks on the columns 1, …, *n* with steps ±1 and ±2 that visit every column once at an odd and once at an even time. `four_rows.cpp` lists all of them. Two halves fit together exactly when their last columns differ by 2.

**The sums.** Number both halves 1, 2, …, 2*n* from their outer ends. In column *k* let the first half have the times 2*x*ₖ − 1 and 2*y*ₖ, and the second half 2*x*′ₖ − 1 and 2*y*′ₖ. In the whole tour the times *t* of the second half are 4*n* + 1 − *t*.

- A column has the right sum exactly when *x*ₖ + *y*ₖ = *x*′ₖ + *y*′ₖ.
- In one row, the first half visits the columns of one parity and the second half those of the other parity, *n*/2 cells each. So the row has the right sum exactly when both halves have the same sum of local times there.
- The numbers *x*ₖ are 1, …, *n* in some order, and so are the others. Let *T* = *n*(*n* + 1)/2. Then the rows have the right sums exactly when the sum of all *x*ₖ + *x*′ₖ over the even columns *k* is *T*, and the same for *y*.
- If the columns are right, the sum of *x*ₖ + *y*ₖ over the even columns is the same for both halves. The two together must give 2*T*, so each must be *T*.

The program keeps the walks with this last property, sorts them by a code of all their values *x*ₖ + *y*ₖ, and tries all pairs with the same code. Equal values always have the same code. So a random coincidence of codes could produce a wrong hit, but it cannot hide a tour.

`codex_halves.cpp` works with the actual cells and compares the complete row and column sums, without codes. The second half is a half of the same class, reflected top to bottom.

**Control.** On 4 × 18 both programs find 32 pairs. Each pair can be walked in two directions, which gives 64 numbered boards. These are 16 tours if reflected and rotated boards count as one, as in Kumar's list of 2018.

## 3. Any small board

**`two_ended.cpp`** (by Claude) places 1 and *N*, then 2 and *N* − 1, and so on.

- *Starts.* On a board with an even number of cells the two ends have different colours. For each pair of ends the program computes its images under the reflections and the reversal, and tries only the smallest one. (Two different tours with the same ends can still be images of each other. So the program would not count tours up to symmetry, but it cannot miss one.)
- *Sums.* Write every number as its distance from the average (*N* + 1)/2. A line is right if its distances add up to 0. If *M* pairs are still to be placed, the numbers left have the doubled distances ±1, ±3, …, ±(2*M* − 1). So *k* free cells in a line can change its doubled sum by at most (2*M* − 1) + (2*M* − 3) + … (*k* terms, where negative terms count as 0). If the line is further away from 0, the case is dropped.
- *Dead ends.* Every free cell must have at least two neighbours among the free cells and the two cells where the path goes on.

**`one_ended.cpp`** (by Claude, written separately) places 1, 2, 3, … in this order.

- *Starts.* Reflections bring the number 1 into the upper left quarter. The first two moves are tried in all ways.
- *Sums.* Odd and even numbers stand on different colours. For each line the program knows how many free cells of each colour it has, and compares the missing sum with the smallest and the largest unused numbers of the right parity.
- *Dead ends.* A free cell without any neighbour, or two free cells with only one, stop the search.

**`codex_plain.cpp`** (by OpenAI Codex) also places 1, 2, 3, …, from every start.

- *Sums.* A knight never stays in its row or column, so two numbers in a line differ by at least 2. If a line has *t* free cells after the number *k* was placed in it, the missing sum is at least (*k* + 2) + (*k* + 4) + … + (*k* + 2*t*) = *t*(*k* + *t* + 1), and at most *t*(*N* − *t* + 1).
- *Deadlines.* If *t* cells are missing with the sum *s*, the next number in the line is at most *s*/*t* − *t* + 1. If that time passes and nobody has visited the line, the case is dropped.
- *Dead ends.* Look at the free cells alone. The rest of the tour is a path through them. A cell with only one free neighbour must be an end of this path. So if there are two such cells, the next move goes to one of them, and with more than two the case is dropped.

`plain.cpp` uses no sums at all, only dead ends. It was used to test the others up to 6 × 6.

**Controls.** Given the first moves of a known magic tour, the programs complete it. This was done during the work for 320 magic 8 × 8 tours, and again by OpenAI Codex with other boards. These were tests during development. Their inputs and helper programs are not in this repository.

## 4. The board 6 × 12

There are two programs for each search: one lists what the three outer columns of a tour can look like (`prefix.cpp` by OpenAI Codex, `list_ends.cpp` by Claude), the other joins two such ends and fills the middle (`join.cpp` in both folders). The shortcuts are nearly the same in both, so I explain them together. They differ in how they treat closed tours. The search for all tours (Codex) cuts every tour between 72 and 1, treats it as an open path, and looks at the end whether it is closed. The search for closed tours (Claude) treats the tour as a loop, so the move between 72 and 1 is needed and counts like any other. "Next to each other" means *k* and *k* + 1, and in the closed search also 72 and 1.

**Step 1: colours.** After a reflection top to bottom, if needed, all odd numbers stand on the colour of the upper left corner. A rotation by 180° keeps this property and exchanges the left and the right end.

**Step 2: the moves at one end.** Every move changes the column by 1 or 2. So all moves that touch the columns 1 to 3 lie in the columns 1 to 5. The program goes through the 18 cells of the columns 1 to 3 and chooses their moves in all possible ways, so that each has two. In the search for all tours a cell can also have only one, if it holds 1 or 72; there are at most two such cells. The chosen moves form paths that begin and end in the columns 4 and 5, or at an end of the tour. A closed ring cannot be a part of a larger tour and is dropped, and so is a path that contains both 1 and 72 as its ends.

**Step 3: the numbers at one end.** The numbers along each path go up or down by 1. In the closed search, at most one path contains the move between 72 and 1, and every place for it is tried. Apart from that, a path is fixed by its direction and its first number. The sums of the columns 1, 2 and 3 are three linear equations for the first numbers, with whole coefficients. The program tries all values for the free unknowns and computes the others exactly. Values that are not whole, out of range, of the wrong parity, or used twice are dropped. An end is also dropped if

- the free cells of column 4 or 5 cannot bring this column to 219, or
- two numbers next to each other are known and their cells are not a knight's move apart, or
- a number whose neighbour is known has no free cell a knight's move away. (Codex's program tests this here, Claude's program in step 5.)

All of these are necessary for a tour.

**Step 4: joining.** The right end, rotated by 180°, is an entry of the same list. The left end lies in the columns 1 to 5 and the right end in the columns 8 to 12, at least three columns apart. So they share no cell and no number, and no number of one end is next to a number of the other. The programs try all pairs of number sets with this property. Each pair is tried in one order only, because the rotation exchanges the two ends.

The closed search saves more:

- An end is called **wrapped** if the move between 72 and 1 touches one of its three outer columns. If 72 and 1 both stand in the columns 4 and 5, the end is not wrapped. At most one end is wrapped, and it is always taken as the left one.
- Reflecting the board and walking backwards keeps the property of step 1, and maps pairs of number sets to pairs of number sets. Of two such pairs only one is tried. A pair that is its own image is kept.

**Step 5: filling the middle.** Each program drops a case if some of these necessary conditions fail (not every program uses all of them):

- The missing cells of a line can be filled with unused numbers of the right parity and with the right sum. The program computes all sums that are possible.
- If a line has one free cell, its number is known. If a column has two free cells, their numbers are not next to each other.
- A number next to a known number has a free cell a knight's move away from it. Codex's program also follows this over two steps, and uses that a free cell in the columns 4 and 5 is too far from the other end to be next to its numbers. It keeps for each missing number a list of the cells where it can stand. In a real tour the true cell is never removed from this list. So a number with one possible cell must stand there, and every free cell must remain possible for some number.

Then the program takes a line with one free cell, or else an unused number next to a number already placed, and tries all cells for it. As long as cells are free, such a number exists. So every tour is reached.

**Size of the tables.** The numbers occurring in the programs stay far below the limits of their types: at most 7 paths with at most 30 cells each at one end, at most 6 free cells in a middle column or row, and sums up to 438 in tables for 512 or 1024 values.

**Complete input.** An empty or damaged list of ends would also give "no tour". So both joining programs first check the number of entries and a fingerprint of their lists, and stop if these are wrong. `collect.py` checks that all jobs are there and that the number of pairs is right.

**Controls.** The first search finds the 8 tours that Kumar printed in 2018. The second was tested with 112 closed tours that are not magic; see [`search/6x12-claude`](search/6x12-claude).

## 5. The runs

All runs below were made on 29 December 2026. "Steps" counts the positions that the program looked at.

| Board | Program | Steps | Magic tours |
|---|---|---|---|
| 4 × 6 to 4 × 16, each | `four_rows`, `codex_halves` | up to 30,250,724 and 13,491,434 | 0 |
| 4 × 6, 4 × 8, 4 × 10, 4 × 12 | `two_ended` | 6,305; 106,480; 1,870,127; 32,482,824 | 0 |
| 4 × 14 | `two_ended` | 527,376,499 | 0 |
| 4 × 16 | `two_ended` | 8,812,448,483 | 0 |
| 6 × 8 | `two_ended` | 2,454,336,136 | 0 |
| 6 × 8 | `one_ended` | 3,292,189,313 | 0 |
| 6 × 8 | `codex_plain`, all 48 starts | 3,665,049,100 | 0 |
| 6 × 12, closed | `6x12-claude`, all 4,096 jobs | 90,848,340,627 | 0 |
| 6 × 12, open and closed | `6x12-codex`, all 512 jobs | 397,812,352,299 | 32 boards, all open |

The runs in this table are Claude's, except the last one, which OpenAI Codex made. Codex ran it completely two times with the same totals, both times with lists of ends that are identical to those of the present program. The numbers of each job are in [`search/6x12-codex/results.txt`](search/6x12-codex/results.txt). Claude repeated 42 of the 512 jobs, among them the two that contain tours, and got the same numbers in each.

Before these runs, two errors in the programs were corrected. In `two_ended.cpp` a table was one entry too short for the 16 columns of 4 × 16. In `prefix.cpp` and `list_ends.cpp` a row of a matrix could be exchanged with itself in a way that the C++ standard does not allow. Neither error had changed a result: the numbers above, all 4,096 lines of `search/6x12-claude/results.txt`, and the lists of ends are the same as before.

On 30 December 2026, after a second review by OpenAI Codex, checks of the input and of the command line were added to the programs. The search steps themselves were not changed. With these versions Claude repeated all runs on 4 × *n* and 6 × 8, made all lists of ends again, and repeated 128 of the 4,096 closed jobs and 4 of the 512 jobs for all tours. All numbers are the same. In its review, Codex repeated all small boards, 21 of the closed jobs and 4 of the others with the same numbers, and excluded 4 × 6 to 4 × 16 and 6 × 8 again with a new program of its own.
