# Magic knight's tours on rectangles

[![DOI](https://zenodo.org/badge/github/1517940500.svg)](https://doi.org/10.5281/zenodo.25788996)

A knight visits every cell of a rectangular board once, and the cells are numbered in the order of the visits. The tour is **magic** if all rows have the same sum and all columns have the same sum. Diagonals do not count. It is **closed** if the knight can jump from the last cell back to the first.

This repository answers two questions, with proofs, and gives a program that prints a tour for every board that has one.

**Theorem 1.** For 2 ≤ *m* ≤ *n*, an *m* × *n* board has a magic knight's tour exactly when both sides are even, at least one side is divisible by 4, and the board is not 2 × *n*, not 4 × *n* with *n* ≤ 16, and not 6 × 8.

**Theorem 2.** A 6 × *n* board has a closed magic knight's tour exactly when *n* is divisible by 4 and *n* ≥ 16.

Here is a closed magic tour on 6 × 28. Every row adds up to 2366 and every column to 507.

![A closed magic knight's tour on 6 x 28](pictures/closed-6x28.png)

**[Read the proofs: PROOF.md](PROOF.md)** · **[Both theorems in Lean 4](lean/README.md)**

## Where the questions come from

- **Closed tours on 6 × 28 and 10 × 12.** Awani Kumar printed open magic tours on both boards in 2026 and invited readers to look for closed ones: 6 × 28 in Echiquier Belge 781 (May–June 2026), 10 × 12 in Best Problems 120 (October 2026). Already in 2018 Kumar asked readers to look for closed magic tours "on 6 x 16 and larger boards". This repository has a closed magic tour on 6 × 28 (`tours/closed-6x28.txt`) and two on 10 × 12 (`tours/closed-10x12-a.txt` and `tours/closed-10x12-b.txt`).
- **All rectangles.** In 1991 Allen Schwenk determined which rectangles have a closed knight's tour (*Mathematics Magazine* 64, 325–332). Theorem 1 answers the same kind of question for magic tours.

## What was known before

Much of this rests on the work of others:

- **George Jelliss** [proved in 2003](https://www.mayhematics.com/j/gpj25.htm) that a magic tour is impossible if both sides are even and neither is divisible by 4. The argument for an odd side is older: Jelliss [credits it](https://www.mayhematics.com/t/mg.htm) to Maurice Kraitchik (1926). Jelliss extends magic tours by "braids", the idea behind the constructions here, and [writes](https://www.mayhematics.com/t/mo.htm) that magic tours on 4*h* × 4*k* boards from 8 × 8 up have long been known. Jelliss also shows how to make Kumar's 6 × 12 tours longer in this way. The 12 × 14 tour used here is by Jelliss.
- **Awani Kumar** published in 2018 the first magic tours that I know of on boards with four and six rows, and [the numbers of magic tours](https://arxiv.org/abs/1802.09340) on many of them: none on 4 × 4 to 4 × 16 and on 6 × 8, 16 on 4 × 18, 8 on 6 × 12. The impossible sizes with four and six rows in Theorem 1 were therefore already in Kumar's tables. Kumar also states, without a general proof, that magic tours exist on 4 × 2*k* for *k* > 8 and on 6 × 4*k* for *k* > 2. The 8 tours on 6 × 12 are printed there and all are open. So if that count is complete, it already follows that 6 × 12 has no closed one. In 2019 Kumar found closed magic tours on 6 × 16 and 6 × 20. Several boards used here are Kumar's, among them the starting boards on 4 × 18, 4 × 20 and 6 × 12.
- **Günter Stertenbrink** collected magic tours on 8 × 8, 8 × 10 and 12 × 12 and has a pattern for closed magic tours on 4*a* × 4*b* boards, tested by computer up to 32 × 32. The list of 8 × 10 tours has 13 closed ones. The closed 10 × 12 tours here are two of them, made longer by four lines. In 2020 Jelliss made one of the 8 × 10 tours longer in a similar way, to a closed magic tour on 8 × 14. In 2023 Stertenbrink posted a [pattern](https://www.chessproblem.net/viewtopic.php?t=1158) for magic tours on 10 × (12 + 4*n*); its first board, 10 × 12, is open. Five boards used for Theorem 1 are in these lists: two on 8 × 8, which go back to Ligondes (1883) and Jaenisch (1862), two on 8 × 10 (one of them Kumar's), and the one on 12 × 12 (Kumar's). In a [forum post of 2023](https://www.chessproblem.net/viewtopic.php?t=1152) Stertenbrink gave a short proof of Jelliss's theorem with sums over four classes of cells. The proof in `PROOF.md`, section 1, is a variant of it.

What I did not find anywhere else: a complete proof of Theorem 1, a closed magic tour on 6 × 28 and a construction for all longer boards 6 × 32, 6 × 36, …, and closed magic tours on 10 × 12. For the impossible sizes, this repository adds searches that anyone can repeat, with a proof that they cannot miss a tour. My searches in December 2026 covered the web, GitHub, arXiv, Zenodo, and the knight's tour forums at chessproblem.net and knighttours.createaforum.com. If you know an earlier source, please open an issue and I will correct this page.

## What has been checked, and what has not

- `prove.py` checks the 56 facts about the pieces used for Theorem 1, and `prove_closed.py` the facts behind the repeating rule of Theorem 2 and the two closed 10 × 12 tours. The step from these facts to all boards is the written proof in `PROOF.md`.
- `build.py --all` and `build.py --closed --all` build the tours, check each one, and compare the list of possible boards with the theorems. This was run for all 917 boards of Theorem 1 with both sides up to 100, and for closed tours up to 6 × 400. `check.py` is a separate checker.
- The boards 4 × 6 to 4 × 16, 6 × 8, and 6 × 12 (closed) are excluded by full computer searches, each by at least two different programs (for 6 × 12 the two programs cut the board in the same way, so they are not independent in their plan). The programs are in `search/`, and `SEARCHES.md` explains why they cannot miss a tour and lists the runs. The programs stop if a list of ends is missing or damaged.
- **Both theorems are proved in Lean 4**, in the folder [`lean`](lean/README.md). The outcome of three finite searches (4 × 4 to 4 × 16, 6 × 8, and closed tours on 6 × 12) comes from compiled programs run by Lean (`native_decide`). Lean's kernel checks everything else, also that these searches cannot miss a tour. The Python and C++ programs, the closed 10 × 12 tours and the texts are not checked by Lean.
- **No mathematician has reviewed this work yet.**

## How AI was used

This work was developed under my direction with extensive assistance from Claude (Anthropic) and OpenAI Codex.

- **Claude:** the pieces and the proof of Theorem 1, the searches on 4 × *n* and 6 × 8, the program that makes closed tours longer and the closed 6 × 24 tour, the second full search on 6 × 12, checking what Codex found, the Python programs, the pictures, the Lean proof of both theorems (version 1.1), and drafting the texts. After version 1.0.0 was published, Claude reviewed the repository in a separate session. It found no mistake in the mathematics, and its remarks on credit, wording and small program matters led to version 1.0.1. Claude is one of the two systems that made this work, so this was not an outside review.
- **OpenAI Codex:** the closed 6 × 28 tour, found with Claude's program, the rule that repeats for ever and its proof (Theorem 2), the first full search on 6 × 12, further searches on 6 × 8 and 4 × *n*, and the two closed 10 × 12 tours. Codex also went through a draft of this repository: it found gaps in the written proof of Theorem 1, two programming errors that did not change any result, and missing credits, and it drafted most of the arguments in `SEARCHES.md`. In a second review of the corrected version it found a wrong sentence in Lemma 2, programs that did not notice wrong or incomplete input, and three more missing credits, and it repeated many of the searches. Claude checked the findings of both Codex reviews, made the corrections, and ran the searches again, those for 6 × 12 after the second review only in part (see `SEARCHES.md`, section 5).
- **Me:** I set the goal, chose the question about all rectangles, gave the question about closed tours to Codex, had each of the two systems check the work of the other, and searched the forum knighttours.createaforum.com, which neither of them could open.

I read the statements of the two theorems and the proofs, ran `check.py` and looked through the code. I did not verify every step of the proofs myself. I take full responsibility for this repository. The programs `prove.py`, `prove_closed.py`, `build.py` and `check.py` check the facts and the tours described above. The Lean proof (`lake build` in `lean/`) checks the two theorems as they are stated in `lean/MagicTours/Theorem1.lean` and `lean/MagicTours/Main.lean`, with the three searches run as compiled programs. Nothing here checks the texts themselves (the arguments in `PROOF.md` and `SEARCHES.md` are in words, and the Lean proof is separate from them) or whether the results are new.

## Check it yourself

With Python 3.8 or newer, no other packages needed:

```
python prove.py
python prove_closed.py
python build.py --all 60
python build.py --closed --all 200
python check.py tours/closed-6x28.txt
```

The first two end with `facts checked, all true`. Each command takes a few seconds on a normal computer.

Print a tour of your own choice:

```
python build.py 14 20
python build.py --closed 40
```

The Lean proof is checked with `lake build` in the folder `lean`. This takes about two hours on 4 cores; see [`lean/README.md`](lean/README.md).

The full searches are C++ programs. How to run them, and how long they take, is written in the README files in `search/`.

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The proofs of both theorems, with pictures |
| `SEARCHES.md` | Why the full searches cannot miss a tour, and the list of runs |
| `build.py`, `pieces.json` | `build.py m n` prints a magic tour on any board that has one, `build.py --closed n` a closed one on 6 × *n* |
| `check.py` | Checks tours in a text file and prints the size and whether the tour is closed. It does not compare this with the file name |
| `prove.py`, `prove_closed.py` | Check the facts used in the proofs |
| `tours/` | Closed tours on 6 × 16 to 6 × 28 and 10 × 12, and all magic tours on 6 × 12 |
| `search/small-boards/` | Full searches on 4 × *n* and 6 × 8 |
| `search/6x12-codex/`, `search/6x12-claude/` | The two full searches on 6 × 12 |
| `search/longer-6xn/` | The program that found the 6 × 24 and 6 × 28 tours |
| `lean/` | The proof of both theorems in Lean 4 |
| `LICENSE` | Apache 2.0 |

Author: Evgenii Pavlov
