# Which rectangles have a magic knight's tour?

A knight visits every cell of an *m* × *n* board exactly once (*m* rows, *n* columns, both at least 2). Write 1, 2, 3, … into the cells in the order of the visits. The tour is **magic** if all rows have the same sum and all columns have the same sum. Diagonals do not count. The tour is **closed** if one more knight's move leads from the last cell back to the first, and **open** otherwise.

**Theorem 1.** Let *m* ≤ *n*. A magic knight's tour on *m* × *n* exists exactly when both sides are even, at least one side is divisible by 4, and the board is not one of these:

- 2 × *n*,
- 4 × *n* with *n* ≤ 16,
- 6 × 8.

**Theorem 2.** A closed magic knight's tour on 6 × *n* exists exactly when *n* is divisible by 4 and *n* ≥ 16.

**What rests on a computer.** Eight boards are excluded by full computer searches: 4 × 6, 4 × 8, 4 × 10, 4 × 12, 4 × 14, 4 × 16 and 6 × 8 for magic tours (section 2), and 6 × 12 for closed ones (section 8). [`SEARCHES.md`](SEARCHES.md) proves that these searches cannot miss a tour. The programs `prove.py` and `prove_closed.py` check finite lists of facts about the pieces that are used in sections 4 to 7. Everything else is proved here in words.

**In Lean.** Both theorems are also proved in Lean 4, in the folder [`lean`](lean/README.md), with searches of its own for the eight boards and for 4 × 4. Lean's kernel checks the proof that these searches cannot miss a tour. Their outcome comes from compiled programs.

**Turning a board** always means exchanging rows and columns: the cell (*r*, *c*) goes to (*c*, *r*). This keeps knight's moves and magic tours.

Throughout, *N* = *mn* is the number of cells. In a magic tour the average number in every row and every column is (*N* + 1)/2.

---

# Part 1: all rectangles

## 1. Boards excluded by odd and even numbers

A knight changes the colour of its cell with every move. So all odd numbers stand on one colour of the chessboard and all even numbers on the other.

**One side odd, the other even.** Then *N* + 1 is odd. A row has the sum *n*(*N* + 1)/2 and a column the sum *m*(*N* + 1)/2. Both are whole numbers only if *n* and *m* are both even, which is not the case.

**Both sides odd.** Every row has an odd number of cells, so neighbouring rows contain (*n* + 1)/2 and (*n* − 1)/2 odd numbers. One of these is even and the other odd, so neighbouring rows have sums of different parity. (Jelliss credits this argument to Maurice Kraitchik, 1926.)

**Both sides even, neither divisible by 4** (George Jelliss, 2003). The proof here compares four sums, as Günter Stertenbrink did in a forum post of 2023. *N* is even, so walking the tour backwards replaces *t* by *N* + 1 − *t*. This swaps odd and even numbers and keeps the tour magic. So we may assume that the cells with odd row and odd column hold odd numbers. Let

- *A* be the sum over cells in an odd row and an odd column (all odd numbers),
- *B* the sum over cells in an odd row and an even column (all even numbers),
- *C* the sum over cells in an even row and an odd column (all even numbers).

The *m*/2 odd rows hold half of the total, so *A* + *B* = *N*(*N* + 1)/4. The odd columns give *A* + *C* = *N*(*N* + 1)/4. The cells of *B* and *C* together hold all even numbers up to *N*, so *B* + *C* = *N*(*N* + 2)/4. Hence

    A = ( (A + B) + (A + C) − (B + C) ) / 2 = N²/8 = 2 · (N/4)²

Here *N*/4 = (*m*/2)(*n*/2) is a whole number, so *A* is even. But *A* is also a sum of (*m*/2)(*n*/2) odd numbers, and that is an odd number of odd numbers. So *A* is odd, a contradiction.

## 2. Small boards

**Two rows.** On 2 × *n* every knight's move goes exactly two columns to the side. The knight never reaches a neighbouring column, so there is no tour at all.

**4 × 4.** There is no knight's tour on this board, magic or not. Take away the four central cells. A knight's move from a corner always leads to a central cell, so the four corners are now isolated. The other eight cells form two separate rings: (1,2), (2,4), (4,3), (3,1) and its mirror image (1,3), (2,1), (4,2), (3,4). So the board has fallen into six parts that no knight's move connects. But if four cells are taken out of a path through all cells, the path falls into at most five parts. This is a contradiction.

**4 × 6, 4 × 8, …, 4 × 16 and 6 × 8.** Full computer searches found no magic tour. Each of these boards was searched completely by at least two programs that work in different ways. Why the searches cannot miss a tour is proved in [`SEARCHES.md`](SEARCHES.md), sections 1 to 3, and the programs are in [`search/small-boards`](search/small-boards). The results agree with the counts that Awani Kumar published in 2018 (0 magic tours on each of these boards; see also [OEIS A309271](https://oeis.org/A309271)).

It remains to build a tour on every other board of Theorem 1.

## 3. Two tools

### Lemma 1: adding a strip

Put a strip of *h* new rows on top of an old board with *n* columns. Suppose the strip is covered by two knight's paths of equal length *L* = *hn*/2, the **first half** and the **second half**. In each path, number the cells 1, 2, …, *L*, starting at the free end and going towards the old board. Call the strip **balanced** if in every row and in every column of the strip

- both halves have the same number of cells, and
- the numbers of both halves have the same sum.

> **Lemma 1.** Suppose the old board has a magic tour, the strip is balanced, and the two halves can be joined to the two ends of the old tour by knight's moves. Then this walk is a magic tour on the larger board: the first half, then the old tour, then the second half backwards.

*Proof.* Let *N* be the number of cells of the larger board. In the first half a cell with the number *t* is visited at time *t*, in the second half at time *N* + 1 − *t*. Take a row or a column of the strip and let each half have *s* cells there. Their numbers have the same sum, so these sums cancel, and the 2*s* times add up to *s*(*N* + 1). So the average time is (*N* + 1)/2. The old board had *mn* cells, and all its times grow by *L*. In each old row and column the average was (*mn* + 1)/2 and becomes (*mn* + 1)/2 + *L* = (*N* + 1)/2, because *mn* + 2*L* = *N*. So every row and every column of the larger board has the average (*N* + 1)/2, and that means that it is magic. ∎

The old tour may be walked in either direction, so it does not matter which half meets which end. The same lemma holds for a block of new columns beside the board.

### Lemma 2: repeating a block of four columns

Some pieces below can be made longer by four columns, as often as we like. In the pictures the new columns are in a red frame. This is the exact rule.

**The rule.** Start with a path or a strip on a board with *h* rows, and choose a **cut** between two columns. Mark every move of the path (or of the two paths of the strip) that crosses the cut. Give every marked move a fixed list of cells in a block of *h* rows and 4 columns, written down in the order from left to right through the block. Now insert *j* copies of the block at the cut and move everything to the right of the cut by 4*j* columns. A marked move that goes to the right is replaced by a walk through the copies 1, 2, …, *j*, and in each copy through its list. A marked move that goes to the left is replaced by a walk through the copies *j*, …, 2, 1, and in each copy through its list backwards. Nothing else changes.

> **Lemma 2.** If a piece made by this rule is a magic tour (or a balanced strip) for *j* = 0, 1 and 2, then it is one for every *j*.

*Proof.*

*Every cell is visited once.* For *j* = 0 the paths visit every old cell once. For *j* = 1 every cell of the block is visited once as well, so all lists together contain every cell of the block exactly once. For any *j*, the old cells are only moved apart, and every copy is covered once by the same lists.

*All moves are knight's moves.* Every move lies inside the old part on one side of the cut, or inside a copy, or between neighbouring copies, or between a copy and the old part. For *j* ≥ 1 all of these already occur for *j* = 1 or 2, at the same distance. The case *j* = 0 is one of the assumptions.

*The numbers.* Follow one path. Look at a marked move after the *k*-th old cell. Let *q* be the length of its list, and let *U* be the total length of the lists of all marked moves before it on this path. The walk has then already passed *k* old cells and *Uj* new ones. The *t*-th cell that it visits in copy *i* therefore gets the number

    k + Uj + q(i − 1) + t    if the walk goes to the right,
    k + Uj + q(j − i) + t    if the walk goes to the left.

An old cell with the number *k* gets the number *k* + *Uj*, where *U* is the sum of the lengths of the lists of all marked moves that come earlier on this path. So for every place in the pattern the number has the form *a* + *bj* + *ci* with fixed *a*, *b*, *c*, and *c* = 0 for old cells.

- *Columns.* The sum of a column in copy *i* is linear in *i* and *j*. The sum it should have is linear in *j* (for a strip: the difference between the two halves should be 0). So the error has the form *A* + *Bj* + *Ci*. It is 0 for (*i*, *j*) = (1, 1), (1, 2) and (2, 2). The first two give *B* = 0, the last two give *C* = 0, and then *A* = 0. For an old column there is no *i*, and two values of *j* are enough.
- *Rows.* The sum of a row is a sum over old cells and over the copies *i* = 1, …, *j*, so it is a polynomial in *j* of degree at most 2. The same holds for the sum it should have. The two agree for *j* = 0, 1, 2, so they always agree.
- *Number of cells.* In a strip, the numbers of cells of the two halves in a row are linear in *j*, and in a column they do not depend on *j*. They agree for *j* = 0, 1, 2, so they always agree, and the two halves have equal length. ∎

## 4. The pieces

In the pictures of the pieces, **blue** is the first half of a strip, **orange** the second half, and **green** cells are the ends of a tour. The red frame is the repeating block. Pieces with a red frame are drawn with one copy (*j* = 1).

There are 15 pieces: nine without a frame (B8a, B8b, B10, B810, X1212, X1214, S8, S10, T8) and six with one (A18, A20, E12, D16, D18, F12). `prove.py` checks 56 facts about them:

- the file `pieces.json` holds exactly these 15 pieces, with the right sizes and cuts,
- every tour is magic and every strip is balanced (for *j* = 0, 1, 2 where there is a frame),
- the pieces with a frame follow the rule of Lemma 2: the marked moves are exactly the moves across the cut, and the lists contain every cell of the block once,
- all joining moves are knight's moves,
- the ends of D16, D18 and F12 lie to the left of the cut, so they stay in the same place when the strip gets longer, and the joining moves are the same for every *j*,
- every move of D16 and D18 joins an outer row (1 or 4) and an inner row (2 or 3), for *j* = 0, 1, 2. By the proof of Lemma 2 no other kinds of moves occur for larger *j*.

The cuts are after column 13 in A18 and A20, after column 4 in E12 and F12, and after column 12 in D16 and D18.

### Four and six rows

![Boards with four and six rows](pictures/four-and-six-rows.png)

By Lemma 2, A18 and A20 give 4 × *n* for all even *n* ≥ 18, and E12 gives 6 × *n* for *n* = 12, 16, 20, … Without the red frame, A18 and E12 are tours by Awani Kumar (2018, Figures 27 and 54), and A20 is, after a rotation by 180°, number 44 of Kumar's magic 4 × 20 tours that [Jelliss shows](https://www.mayhematics.com/t/mot4x20k.jpg).

### Eight and ten columns

![Strips on boards with eight and ten columns](pictures/eight-and-ten-columns.png)

The free ends of the strip S8 lie in the top row, columns 3 and 6. The ends of B10 lie in the same place. So S8 fits on B10, and also on another S8. It also fits on B8a. Adding strips again and again gives by Lemma 1

- *m* × 8 for *m* = 8, 12, 16, … (S8 on B8a),
- *m* × 8 for *m* = 10, 14, 18, … (S8 on B10),
- *m* × 10 for *m* = 8, 12, 16, … (S10 on B810, in the same way).

I call these boards **towers**. None of the four starting boards is mine. In Günter Stertenbrink's lists, B8a is credited to Ligondes (1883) and B8b, which is used below, to Jaenisch (1862). B10 is line 34 of the list of 8 × 10 tours, and B810 is line 12, a tour by Awani Kumar.

### The turning block

![The turning block T8 beside a turned board](pictures/turning-block.png)

Turn a tower with 8 columns, that is, exchange its rows and columns, so that it has 8 rows. (Always exchange, do not rotate: a quarter-turn can put the ends in the wrong place, as it does for B8b.) The block T8 is put to the left of it. By Lemma 1 for columns this gives a magic tour on 8 × *n* for every even *n* ≥ 16:

- *n* = 16: beside B8b (not B8a, whose ends T8 does not reach),
- *n* = 18: beside B10,
- *n* ≥ 20: beside a tower that ends with S8.

The point of T8 is where its free ends are: in the **top row, columns 3 and 4**, always in the same place. So new strips can now be put on top of the long side.

### Climbing strips

![The climbing strips D16 and D18](pictures/climbing-strips.png)

By Lemma 2, D16 and D18 are balanced strips 4 × *n* for all even *n* ≥ 16. The orange and the blue path end in the bottom row, columns 5 and 6, and from there they reach the ends in the top row, columns 3 and 4. So the strip fits on the 8 × *n* board above. Its own free ends are in row 2, columns 11 and 12.

The next strip is the same one **backwards**: walk both halves in the opposite direction, and move the rows 1, 2, 3, 4 to the places 3, 4, 1, 2.

- It is still balanced, because every number *t* becomes *L* + 1 − *t*.
- Its moves are still knight's moves. Every move of D16 and D18 joins an outer row (1 or 4) with an inner row (2 or 3), and for these pairs the distance between the rows stays the same: 1 and 2 go to 3 and 4, 1 and 3 to 3 and 1, 4 and 2 to 2 and 4, 4 and 3 to 2 and 1.
- It now ends in row 4, columns 11 and 12, one knight's move from the free ends below (two rows down, one column to the side). Its free ends are in row 2, columns 5 and 6.

On top of that the original strip fits again, also with moves two rows down and one column to the side. So the two forms can alternate for ever. This gives *m* × *n* for all *m* = 8, 12, 16, … and all even *n* ≥ 16.

### Fourteen rows

![The six-row strip F12](pictures/six-row-strip.png)

By Lemma 2, F12 is a balanced strip 6 × *n* for *n* = 12, 16, 20, … It fits on the 8 × *n* board with the turning block and gives 14 × *n* for *n* = 16, 20, 24, …

### Two single boards

![Single boards 12 x 12 and 12 x 14](pictures/single-boards.png)

The 12 × 12 tour is by Awani Kumar (2004, number 660 in Stertenbrink's list of 12 × 12 tours), the 12 × 14 tour by George Jelliss (2011).

## 5. Every board is covered

Turn the board so that the number of rows *m* is divisible by 4. The number of columns *n* is even. Boards excluded in sections 1 and 2 are left out.

| Columns *n* | Rows *m* | Tour |
|---|---|---|
| 4 | 20, 24, 28, … | A20, turned |
| 6 | 12, 16, 20, … | E12, turned |
| 8 | 8, 12, 16, … | S8 on B8a |
| 10 | 8, 12, 16, … | S10 on B810 |
| 12 | 8 | S8 on B8a, turned |
| 12 | 12 | single board |
| 12 | 16, 20, 24, … | turn the board: last line of this table |
| 14 | 8 | S8 on B10, turned |
| 14 | 12 | single board |
| 14 | 16, 20, 24, … | F12 on the 8 × *m* board made with T8 (as in the last line), then turned |
| 18, 20, 22, … | 4 | A18 or A20 |
| 16, 18, 20, … | 8, 12, 16, … | T8 beside a turned board (B8b for *n* = 16, B10 for *n* = 18, a tower ending with S8 for *n* ≥ 20), then D16 or D18 in both forms alternately |

Among the boards with an even number of columns and a number of rows divisible by 4, the ones missing from this table are, up to turning, exactly those with a side 2, the boards 4 × *n* with *n* ≤ 16, and 6 × 8. These are the exceptions of the theorem. This proves Theorem 1. ∎

**Example.** A magic tour on 20 × 24: the turning block, a turned 16 × 8 tower, and three climbing strips. Every row adds up to 5772 and every column to 4810.

![A magic knight's tour on 20 x 24](pictures/tour-20x24.png)

---

# Part 2: closed tours on six rows

## 6. Which lengths are left

By Theorem 1 a magic tour on 6 × *n*, open or closed, exists only for *n* = 12, 16, 20, … So we need two things: a closed tour for every *n* = 16, 20, 24, …, and the proof that there is none on 6 × 12.

Closed magic tours on 6 × 16 and 6 × 20 were found by Awani Kumar in 2019. They are in [`tours`](tours), together with a closed one on 6 × 24. Here is a closed one on 6 × 28. Rows add up to 2366 and columns to 507, and 168 is one knight's move from 1:

```
160  79  10  89 158  87  12  83 156 101  14  67  20  65 124 127  62  23 122 131  58  25 120 135  54  27 118 139
  9  90 159  80  11  84 157  86  13  68 155 102 125 128  21  64 123 130  61  24 121 134  57  26 119 138  53  28
 78 161  92   5  88   1  82 167  72  15 100 151  66  19 126 129  22  63 132 109  36  59 136 113  32  55 140 117
 91   8  77 164  81 166  85   2  97 154  69  18 103 150  45  42 107 146  37  60 133 110  33  56 137 114  29  52
162  93   6  75   4  95 168  73  16  71 152  99  44  41 148 105  46  39 108 145  48  35 112 143  50  31 116 141
  7  76 163  94 165  74   3  96 153  98  17  70 149 104  43  40 147 106  47  38 111 144  49  34 115 142  51  30
```

![The closed tour on 6 x 28 drawn as a line](pictures/closed-6x28.png)

## 7. Four more columns, for ever

Write *n* = 28 + 4*j* and

    a = 28 + 2j,   b = 51 + 8j,   c = 117 + 16j,   d = 140 + 22j.

From the closed tour on 6 × *n* we make one on 6 × (*n* + 4). Open the four moves from *a* to *a* + 1, from *b* to *b* + 1, from *c* to *c* + 1 and from *d* to *d* + 1. Into each opening put six new cells.

The old cells keep their places. The number *k* of an old cell becomes *k* + 6*w*(*k*), where *w*(*k*) is the number of opened moves before *k*, so how many of *a*, *b*, *c*, *d* are smaller than *k*. The four new columns on the right are

| | | | |
|---|---|---|---|
| b + 11 | a + 1 | c + 17 | d + 21 |
| c + 18 | d + 20 | b + 10 | a + 2 |
| a + 6 | b + 12 | d + 22 | c + 16 |
| d + 19 | c + 13 | a + 3 | b + 9 |
| b + 7 | a + 5 | c + 15 | d + 23 |
| c + 14 | d + 24 | b + 8 | a + 4 |

![The last columns of 6 x 28 and 6 x 32](pictures/closed-strip.png)

This does not work for every closed magic tour. The tour has to have two more properties.

**Property 1** says where the opened moves are. Count columns from the right border: column 0 is the last column of the 6 × *n* board, column −1 the one before it, and columns 1 to 4 are the new ones.

| Opened move | from (row, column) | to (row, column) |
|---|---|---|
| *a*, *a* + 1 | (2, 0) | (4, −1) |
| *b*, *b* + 1 | (6, −1) | (4, 0) |
| *c*, *c* + 1 | (3, 0) | (1, −1) |
| *d*, *d* + 1 | (3, −1) | (5, 0) |

**Property 2** says that the weights *w* add up to 12 in every column of 6 × *n*, and to

    56 + 8j,  56 + 8j,  55 + 8j,  57 + 8j,  56 + 8j,  56 + 8j

in the rows 1 to 6.

> **Lemma 3.** Let *j* ≥ 0, and take a closed magic tour on 6 × (28 + 4*j*) with the properties 1 and 2. Then the new board is a closed magic tour on 6 × (32 + 4*j*), and it has the properties 1 and 2 for *j* + 1.

For *j* = 0 the 6 × 28 tour above has both properties; they can be read off the board. So by induction the lemma gives a closed magic tour on 6 × *n* for every *n* = 28, 32, 36, …

*Proof.*

*Every number occurs once.* The old numbers move up by 0, 6, 12, 18 or 24. This leaves the gaps *a* + 1 to *a* + 6, *b* + 7 to *b* + 12, *c* + 13 to *c* + 18 and *d* + 19 to *d* + 24. The new columns contain exactly these 24 numbers. I call them the four runs.

*All moves are knight's moves.* The old moves that were not opened stay as they are, and so does the closing move from the last number to 1. For each run, look at the walk from the old cell before it, through its six cells, to the old cell after it:

| Run | Walk (row, column) |
|---|---|
| *a* | (2,0) (1,2) (2,4) (4,3) (6,4) (5,2) (3,1) (4,−1) |
| *b* | (6,−1) (5,1) (6,3) (4,4) (2,3) (1,1) (3,2) (4,0) |
| *c* | (3,0) (4,2) (6,1) (5,3) (3,4) (1,3) (2,1) (1,−1) |
| *d* | (3,−1) (4,1) (2,2) (1,4) (3,3) (5,4) (6,2) (5,0) |

Each of these 28 steps is a knight's move.

*The next opened moves are in the right places.* On the longer board *a*, *b*, *c*, *d* are replaced by *a* + 2, *b* + 8, *c* + 16, *d* + 22. These are the 2nd number of the first run, the 2nd of the second, the 4th of the third and the 4th of the fourth. In the walks above, the moves that start there go from (2,4) to (4,3), from (6,3) to (4,4), from (3,4) to (1,3) and from (3,3) to (5,4). These are the places of the first table, four columns further to the right.

*The weights stay right.* Each new opening lies inside the run that was put into the old one. So an old number that was larger than *a* is now larger than *a* + 2, one that was not larger is still not larger, and the same holds for the other three. Old cells keep their weight. In the new columns the weights are

| | | | | Sum |
|---|---|---|---|---|
| 2 | 0 | 3 | 3 | 8 |
| 3 | 3 | 2 | 0 | 8 |
| 1 | 2 | 3 | 2 | 8 |
| 3 | 2 | 1 | 2 | 8 |
| 1 | 1 | 2 | 4 | 8 |
| 2 | 4 | 1 | 1 | 8 |

Each of the four weight columns adds up to 12, and the four weights in each row add up to 8, as needed.

*Columns.* A column of the longer board should add up to 3(6(*n* + 4) + 1) = 579 + 72*j*. In an old column the sum grows by 6 · 12 = 72, from 507 + 72*j* to 579 + 72*j*. Each new column contains some numbers of the four runs, and adding them up gives 579 + 72*j* in all four cases. For the first column:

    (b + 11) + (c + 18) + (a + 6) + (d + 19) + (b + 7) + (c + 14)
      = a + 2b + 2c + d + 75 = 28 + 102 + 234 + 140 + 75 + (2 + 16 + 32 + 22)j = 579 + 72j

*Rows.* The sum of a row should grow by 722 + 96*j*, from *n*(6*n* + 1)/2 to (*n* + 4)(6*n* + 25)/2. It grows by 6 times its weight, plus the four new numbers:

| Row | 6 × weight | New numbers | Together |
|---|---|---|---|
| 1 | 336 + 48*j* | 386 + 48*j* | 722 + 96*j* |
| 2 | 336 + 48*j* | 386 + 48*j* | 722 + 96*j* |
| 3 | 330 + 48*j* | 392 + 48*j* | 722 + 96*j* |
| 4 | 342 + 48*j* | 380 + 48*j* | 722 + 96*j* |
| 5 | 336 + 48*j* | 386 + 48*j* | 722 + 96*j* |
| 6 | 336 + 48*j* | 386 + 48*j* | 722 + 96*j* |

So the longer tour is closed and magic, and it has both properties for *j* + 1. ∎

`prove_closed.py` checks the four starting boards, the walks, the places of the openings, the weights of the new cells, and the sums as formulas in *j*. That old cells keep their weight, and the induction, are proved only here in words. `python build.py --closed --all 200` also builds the tours and checks them one by one.

Together with the four starting boards this gives a closed magic tour on 6 × *n* for every *n* = 16, 20, 24, …

## 8. No closed magic tour on 6 × 12

Awani Kumar counted the magic tours on 6 × 12 in 2018. The result was 8, all printed in the paper, and all open. If this count is complete, it already answers the question. Two full computer searches confirm it. They are separate programs, and both cut the board in the same way into three outer columns on each side and a middle part. [`SEARCHES.md`](SEARCHES.md), section 4, proves that they cannot miss a tour.

1. **All magic tours** ([`search/6x12-codex`](search/6x12-codex)). This search looks for open and closed tours. It found 32 numbered boards. If reflected and rotated boards count as one, these are 8 tours, the same number as Kumar's. If a tour and its reversal also count as one, there are 4. All are open.
2. **Closed tours only** ([`search/6x12-claude`](search/6x12-claude)). This search treats the tour as a loop. It found nothing, after 90,848,340,627 steps in filling the middle. As a test, the same program was given 112 closed tours that are not magic. For 86 of them both ends pass the first filter, and it found all 86 again.

This proves Theorem 2. ∎

---

## Side result: closed magic tours on 10 × 12

`tours/closed-10x12-a.txt` and `tours/closed-10x12-b.txt` are two different closed magic tours on 10 × 12. They were found by making closed 8 × 10 tours longer. The two starting tours are in the list of 8 × 10 tours by Günter Stertenbrink and Awani Kumar (lines 33 and 30). `prove_closed.py` checks that both are closed and magic, and that they stay different under reflections, rotation by 180°, walking backwards and another starting cell.

Making a closed 8 × 10 tour longer was done before: Stertenbrink's list has 13 closed magic tours on 8 × 10 (lines 21 to 33), and in February 2020 George Jelliss made a closed magic 8 × 14 tour from one of them in a similar way. In February 2023 Stertenbrink posted a pattern for magic tours on 10 × (12 + 4*n*). Its first board, 10 × 12, is open.

## A question that stays open here

Which *m* × *n* boards have a **closed** magic knight's tour? Theorem 2 answers this only for six rows.

## Sources

- George Jelliss, [Games and Puzzles Journal 25](https://www.mayhematics.com/j/gpj25.htm) (2003), Theorem 4: no magic tour if both sides are even and neither is divisible by 4. The proof in section 1 is a different one, close to Stertenbrink's.
- George Jelliss, [Magic Knight Tours: general theory](https://www.mayhematics.com/t/mg.htm): the argument for boards with an odd side, credited to Maurice Kraitchik (L'Echiquier, 1926).
- Günter Stertenbrink ("gsgs"), [forum post of 8 February 2023](https://www.chessproblem.net/viewtopic.php?t=1152): a short proof of Jelliss's Theorem 4 with the sums over four classes of cells.
- George Jelliss, [Oblong Magic Knight Tours](https://www.mayhematics.com/t/mo.htm): the 12 × 14 tour (2011), extension of tours by "braids", Kumar's 44 magic tours on 4 × 20, the closed 8 × 14 tour (2020), and Kumar's closed 6 × 16 and 6 × 20 tours (2019).
- Awani Kumar, [Studies in Tours of Knight on Rectangular Boards](https://arxiv.org/abs/1802.09340) (2018): the numbers of magic tours on 4 × *n* and 6 × *n* boards (Tables 1 and 2), the 16 tours on 4 × 18 (Figure 27) and the 8 tours on 6 × 12 (Figure 54).
- Awani Kumar, articles in Echiquier Belge 781 (May–June 2026) and Best Problems 120 (October 2026, pages 960 and 962), attached in the forum topics [1200](https://www.chessproblem.net/viewtopic.php?t=1200) and [1229](https://www.chessproblem.net/viewtopic.php?t=1229): the questions about closed tours on 6 × 28 and 10 × 12.
- Günter Stertenbrink, lists of 8 × 8, 8 × 10 and 12 × 12 tours at magictour.free.fr (files mkts, 8x10.txt and mkt12x12), and the forum topics [8x10 magic knight tours](https://www.chessproblem.net/viewtopic.php?t=1150) and [1158](https://www.chessproblem.net/viewtopic.php?t=1158) (post of 24 February 2023: pattern for 10 × (12 + 4*n*)).
- Allen Schwenk, *Which Rectangular Chessboards Have a Knight's Tour?*, Mathematics Magazine 64 (1991), 325–332: the same question for closed tours without the sums.
