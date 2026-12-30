# Both theorems in Lean 4

This folder has proofs of Theorem 1 and Theorem 2, checked by [Lean](https://lean-lang.org). It needs only Lean itself, no Mathlib.

## What is proved

Theorem 1 is in `MagicTours/Theorem1.lean`, Theorem 2 in `MagicTours/Main.lean`:

```lean
theorem magic_tour_iff (m n : Nat) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∃ p, IsMagic m n p) ↔
      m % 2 = 0 ∧ n % 2 = 0 ∧ (m % 4 = 0 ∨ n % 4 = 0) ∧ m ≠ 2 ∧ ¬ (m = 4 ∧ n ≤ 16) ∧ ¬ (m = 6 ∧ n = 8)

theorem closed_magic_tour_iff (n : Nat) : (∃ p, IsMagic 6 n p ∧ IsClosed p) ↔ n % 4 = 0 ∧ 16 ≤ n
```

To know what these lines mean, you only need the short file `MagicKnight/Defs.lean`:

| Lean | In plain words |
|---|---|
| `Cell` | a pair (row, column), counted from 0 |
| `Knight a b` | the cells `a` and `b` are a knight's move apart |
| `IsTour m n p` | `p` is a list that contains every cell of the *m* × *n* board exactly once and no other cell, and each step is a knight's move |
| `rowSum p r`, `colSum p c` | the sum of row `r` and of column `c`, if the cells are numbered 1, 2, 3, … in the order of the list |
| `IsMagic m n p` | `p` is a tour, all rows have the same sum, and all columns have the same sum |
| `IsClosed p` | a knight's move leads from the last cell back to the first |

## How to check it

Install Lean ([elan](https://github.com/leanprover/elan)) and run in this folder:

```
lake build
```

**This takes about two hours on a computer with 4 cores**, nearly all of it for the search on 6 × 12, and needs up to 7 GB of memory. To check only Theorem 1 without this search takes about half an hour:

```
lake build MagicTours.Theorem1
```

At the end Lean prints the axioms that each theorem uses:

```
'MagicKnight.magic_tour_iff' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
'MagicKnight.closed_magic_tour_iff' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]
```

## What you have to trust

`propext`, `Classical.choice` and `Quot.sound` are the usual ones. `Lean.ofReduceBool` and `Lean.trustCompiler` say that a finite search was run as a compiled program, with `native_decide`. This happens in exactly three places:

| Theorem | Search |
|---|---|
| `run4` in `MagicTours/Board4.lean` | no magic tour on 4 × *n* for *n* = 4, 6, …, 16 |
| `run68` in `MagicTours/Board68.lean` | no magic tour on 6 × 8 (156 pairs of a first and a last cell) |
| `run612` in `MagicTours/Board612.lean` | no closed magic tour on 6 × 12 |

Theorem 1 uses the first two, Theorem 2 all three.

So for the outcome of these three searches you trust Lean's compiler, the C compiler it uses, and Lean's runtime library, not only its small kernel. The searches are too long for the kernel. Everything else is checked by the kernel: the tours on all other boards, the argument with odd and even numbers, and also **the proof that the three searches cannot miss a tour**.

The searches are written again in Lean. They are not the C++ programs in `../search`, and they do not read any file. The C++ programs, their logs and the tours in `../tours` are not checked by Lean. The same holds for the two closed 10 × 12 tours, which `prove_closed.py` checks.

## The proof, file by file

| File | What it does | In the written proof |
|---|---|---|
| `MagicKnight/Defs.lean` | the definitions | |
| `MagicKnight/Sums.lean` | sums and lengths, turning a board | |
| `MagicKnight/Parity.lean` | boards excluded by odd and even numbers, and 2 × *n* | `PROOF.md`, section 1 and start of section 2 |
| `MagicKnight/Build.lean` | adding a strip | Lemma 1 |
| `MagicKnight/Lengthen.lean` | repeating a block of four columns | Lemma 2 and section 7 |
| `MagicKnight/Pieces.lean` | the pieces of `pieces.json`, and the closed starting tours on six rows | sections 4 and 6 |
| `MagicKnight/Exist.lean` | every other board has a tour | sections 5 to 7 |
| `MagicKnight/Engine.lean` | a search program for numbered boards | |
| `MagicKnight/EngineSound.lean`, `Bridge.lean` | this program cannot miss a tour | |
| `MagicKnight/SmallRun.lean`, `Four.lean`, `Eight.lean`, `Runs.lean` | its use on 4 × *n* and 6 × 8 | section 2 |
| `MagicKnight/Ends.lean`, `EndsSound.lean` | the list of the possible ends of a closed tour on 6 × 12 is complete | `SEARCHES.md`, section 4, steps 1 to 3 |
| `MagicKnight/Join.lean`, `JoinSound.lean`, `JoinEnd.lean` | joining two ends cannot miss a closed tour | `SEARCHES.md`, section 4, steps 4 and 5 |
| `MagicTours/Board4.lean`, `Board68.lean`, `Board612.lean` | the three searches are run | |
| `MagicTours/Theorem1.lean`, `Main.lean` | the two theorems | |

## Differences from the written proof

- **One search program for all boards.** It keeps, for every number, the set of cells where it can still stand, and for every line the numbers that can still complete it. The rules by which it chooses the next step are not proved, because they cannot do harm: whatever they choose, the part that carries out the step tries all cells for one number or all numbers for one cell.
- **Four rows.** Lean uses that the tour falls into two halves, but not the pairing of halves that `four_rows.cpp` uses. 4 × 4 is searched like the others.
- **6 × 12.** The plan is the same as in both C++ programs: list the possible ends, then join two of them. The list of ends in Lean is longer (9,348,196 ends), because some of the tests come later. The middle is filled differently: all left halves and all right halves are listed, and then compared by their numbers and row sums.
