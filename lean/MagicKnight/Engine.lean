/-!
# The search program

One program searches for numbered boards. It is used for `4 × n`, for `6 × 8` and for the halves of
closed tours on `6 × 12`. Nothing is proved in this file; the proofs are in `EngineSound.lean`.

Cells are numbered column by column: the cell in row `r` and column `c` (counted from 0) of a board
with `m` rows is `v = m * c + r`. The numbers of the tour are `j = 0, 1, …, N - 1` (one less than on
the board). Even numbers stand on cells of colour 0 and odd numbers on cells of colour 1. Two cells
`2i` and `2i + 1` have different colours, so a set of cells of one colour is a set of numbers `i`,
and it is kept as the binary digits of one natural number. Sets of numbers `j` of one parity are kept
in the same way, with `i = j / 2`.
-/

namespace MagicKnight

/-- Fixed tables for one board. -/
structure Cfg where
  /-- number of cells -/
  N : Nat
  /-- number of lines (columns and rows) -/
  L : Nat
  /-- does the last number also have to be a knight's move away from the first one? -/
  cyc : Bool
  /-- colour of a cell -/
  colr : Array Nat
  /-- the cell of colour 0 (colour 1) with index `i` -/
  cell0 : Array Nat
  cell1 : Array Nat
  /-- the knight's moves from a cell, as a set of cells of the other colour -/
  att : Array Nat
  /-- the two lines (column and row) of a cell -/
  lnA : Array Nat
  lnB : Array Nat

/-- the cell with colour `q` and index `i` -/
@[inline] def Cfg.cellOf (g : Cfg) (q i : Nat) : Nat := (if q = 0 then g.cell0 else g.cell1).getD i 0

/-- What is known at one moment of the search. -/
structure St where
  /-- empty cells of colour 0 and 1 -/
  e0 : Nat
  e1 : Nat
  /-- missing numbers, even and odd -/
  s0 : Nat
  s1 : Nat
  /-- filled cells whose number still has a missing neighbour -/
  d0 : Nat
  d1 : Nat
  /-- for each number the cells where it can stand -/
  c : Array Nat
  /-- for each line `32 *` (what the empty cells must add up to) `+` (number of empty cells) -/
  l : Array Nat
  /-- the filled cells with their numbers, `128 * cell + number` -/
  h : List Nat

/-- `2 ^ i`, fast for small `i` -/
@[inline] def pw (i : Nat) : Nat := if i < 63 then ((1 : UInt64) <<< i.toUInt64).toNat else 2 ^ i

/-- The places of the binary digits 1. -/
def bitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else x.log2 :: bitsAux f (x ^^^ pw x.log2)

@[inline] def bits (x : Nat) : List Nat := if x = 0 then [] else bitsAux (x.log2 + 1) x

@[inline] def sel (q a b : Nat) : Nat := if q = 0 then a else b

@[inline] def has (x i : Nat) : Bool := (x >>> i) % 2 == 1

/-- Can the number `k` (as on the board) go into a line with the entry `x`? -/
@[inline] def lineOK (N x k : Nat) : Bool :=
  let r := x / 32
  let h := x % 32
  decide (k + h ≤ r + 1) && decide (r + N ≤ k + h * N)

@[inline] def missing (s : St) (j : Nat) : Bool := has (sel (j % 2) s.s0 s.s1) (j / 2)

/-- number before `j`, or `N` if there is none -/
@[inline] def prv (g : Cfg) (j : Nat) : Nat := if j = 0 then (if g.cyc then g.N - 1 else g.N) else j - 1

/-- number after `j`, or `N` if there is none -/
@[inline] def nxt (g : Cfg) (j : Nat) : Nat := if j + 1 = g.N then (if g.cyc then 0 else g.N) else j + 1

@[inline] def miss' (g : Cfg) (s : St) (j : Nat) : Bool := decide (j < g.N) && missing s j

/-- If the line has two empty cells and one gets the number `j`, is the number for the other one missing? -/
@[inline] def pairOK (g : Cfg) (s : St) (y j : Nat) : Bool :=
  y % 32 != 2 || (let j' := y / 32 - j - 2; j' != j && miss' g s j')

@[inline] def placeOK (g : Cfg) (s : St) (j v : Nat) : Bool :=
  let y := s.l.getD (g.lnA.getD v 0) 0
  let z := s.l.getD (g.lnB.getD v 0) 0
  lineOK g.N y (j + 1) && lineOK g.N z (j + 1) && pairOK g s y j && pairOK g s z j

@[inline] def narrow (c : Array Nat) (b : Bool) (j a : Nat) : Array Nat :=
  if b then c.setIfInBounds j (c.getD j 0 &&& a) else c

/-- cells to take out of `d` because the number `j` has no missing neighbour any more -/
@[inline] def done (g : Cfg) (s : St) (j0 j j' : Nat) : Nat :=
  if j < g.N && !missing s j && !(decide (j' ≠ j0) && miss' g s j') then s.c.getD j 0 else 0

/-- Put the number `j` into the cell `v`. -/
def place (g : Cfg) (s : St) (j v : Nat) : St :=
  let q := j % 2
  let b := pw (v / 2)
  let nb := pw (j / 2)
  let a := g.att.getD v 0
  let p := prv g j
  let n := nxt g j
  let mp := miss' g s p
  let mn := miss' g s n
  let x1 := g.lnA.getD v 0
  let x2 := g.lnB.getD v 0
  let w := 32 * (j + 1) + 1
  let rm := done g s j p (prv g p) ||| done g s j n (nxt g n)
  let own := if mp || mn then b else 0
  let d0 := sel q (s.d0 ||| own) (s.d0 ^^^ (s.d0 &&& rm))
  let d1 := sel q (s.d1 ^^^ (s.d1 &&& rm)) (s.d1 ||| own)
  let e0 := sel q (s.e0 ^^^ b) s.e0
  let e1 := sel q s.e1 (s.e1 ^^^ b)
  let s0 := sel q (s.s0 ^^^ nb) s.s0
  let s1 := sel q s.s1 (s.s1 ^^^ nb)
  match s with
  | ⟨_, _, _, _, _, _, c, l, h⟩ =>
    let c := narrow (narrow (c.setIfInBounds j b) mp p a) mn n a
    let l := l.setIfInBounds x1 (l.getD x1 0 - w)
    let l := l.setIfInBounds x2 (l.getD x2 0 - w)
    ⟨e0, e1, s0, s1, d0, d1, c, l, (128 * v + j) :: h⟩

/-- What to do next. -/
inductive Move
  /-- stop here and report -/
  | leaf
  /-- try all cells for this number -/
  | num (j : Nat)
  /-- try all numbers for this cell -/
  | cell (v : Nat)
  /-- this cell has too few open neighbours, so it must hold the first or the last number -/
  | tip (v : Nat)
  /-- all missing numbers are from `lo` to `hi`, and so the sum of this line cannot come out right -/
  | line (x lo hi : Nat)
  deriving Inhabited

variable {α : Type}

/-- numbers that can stand in the empty cell `v` of colour `q` -/
@[inline] def numsFor (g : Cfg) (s : St) (q v : Nat) : List Nat :=
  let x := s.l.getD (g.lnA.getD v 0) 0
  if x % 32 = 1 then
    let j := x / 32 - 1
    if j % 2 = q && miss' g s j && has (s.c.getD j 0) (v / 2) then [j] else []
  else (bits (sel q s.s0 s.s1)).map fun i => 2 * i + q

/-- The search. `hr` chooses the next step, `out` makes the report, `bad` marks a wrong choice. -/
@[specialize] def go (g : Cfg) (hr : St → Move) (out : St → α) (bad : α) : Nat → St → List α → List α
  | 0, _, acc => bad :: acc
  | f + 1, s, acc =>
    match hr s with
    | .leaf => out s :: acc
    | .num j =>
      if miss' g s j then
        (bits (s.c.getD j 0 &&& sel (j % 2) s.e0 s.e1)).foldl (fun acc i =>
          let v := g.cellOf (j % 2) i
          if placeOK g s j v then go g hr out bad f (place g s j v) acc else acc) acc
      else bad :: acc
    | .cell v =>
      let q := g.colr.getD v 0
      if v < g.N && has (sel q s.e0 s.e1) (v / 2) then
        (numsFor g s q v).foldl (fun acc j =>
          if has (s.c.getD j 0) (v / 2) && placeOK g s j v then go g hr out bad f (place g s j v) acc else acc) acc
      else bad :: acc
    | .tip v =>
      let q := g.colr.getD v 0
      let x := g.att.getD v 0 &&& sel q (s.e1 ||| s.d1) (s.e0 ||| s.d0)
      if v < g.N && has (sel q s.e0 s.e1) (v / 2) && (x == 0 || x == pw x.log2) then
        if g.cyc then acc else
        [0, g.N - 1].foldl (fun acc j =>
          if missing s j && has (s.c.getD j 0) (v / 2) && placeOK g s j v
            then go g hr out bad f (place g s j v) acc else acc) acc
      else bad :: acc
    | .line x lo hi =>
      let y := s.l.getD x 0
      if s.s0 % pw ((lo + 1) / 2) = 0 && s.s1 % pw (lo / 2) = 0 && s.s0 < pw (hi / 2 + 1) && s.s1 < pw ((hi + 1) / 2)
          && x < g.L && (y / 32 < y % 32 * (lo + 1) || y % 32 * (hi + 1) < y / 32) then acc
      else bad :: acc

/-! ## Choosing the next step (no proof needed) -/

/-- What the choice looks at. Cells of `i0`, `i1` are to be filled. A number that can still stand in
a cell of `o0`, `o1` is not chosen. -/
structure Aim where
  i0 : Nat
  i1 : Nat
  o0 : Nat
  o1 : Nat
  /-- look for cells with too few open neighbours -/
  deg : Bool

/-- one parity: counts for every cell whether 0, 1, 2 or more numbers fit; looks for the number with fewest cells -/
@[specialize] partial def scan (a : UInt64) (q : Nat) (e o : UInt64) (c : Array Nat) (one two three : UInt64) (bc : UInt8) (bj : Nat)
    (k : UInt64 → UInt64 → UInt64 → UInt8 → Nat → Move) : Move :=
  if a = 0 then k one two three bc bj else
  let i := a.log2
  let a := a ^^^ (1 <<< i)
  let j := 2 * i.toNat + q
  let x := (c.getD j 0).toUInt64
  let y := x &&& e
  let three := three ||| (two &&& y)
  let two := two ||| (one &&& y)
  let one := one ||| y
  if y &&& o != 0 then scan a q e o c one two three bc bj k else
  if y = 0 then .num j else
  if bc ≤ 1 then scan a q e o c one two three bc bj k else
  let y1 := y &&& (y - 1)
  if y1 = 0 then scan a q e o c one two three 1 j k else
  if bc ≤ 2 then scan a q e o c one two three bc bj k else
  if y1 &&& (y1 - 1) = 0 then scan a q e o c one two three 2 j k else
  scan a q e o c one two three 3 (if bc = 3 then bj else j) k

partial def findTip (g : Cfg) (a : UInt64) (q : Nat) (op : UInt64) : Option Nat :=
  if a = 0 then none else
  let i := a.log2
  let v := (if q = 0 then g.cell0 else g.cell1).getD i.toNat 0
  let x := (g.att.getD v 0).toUInt64 &&& op
  if x &&& (x - 1) = 0 then some v else findTip g (a ^^^ (1 <<< i)) q op

/-- a line whose sum cannot come out right -/
partial def findLine (l : Array Nat) (x lo hi : Nat) : Option Nat :=
  if x < l.size then
    let y := l.getD x 0
    let r := y / 32
    let h := y % 32
    if r < h * (lo + 1) || h * (hi + 1) < r then some x else findLine l (x + 1) lo hi
  else none

def low (x : UInt64) : Nat := (x ^^^ (x &&& (x - 1))).log2.toNat

def choose (g : Cfg) (t : Aim) (s : St) : Move :=
  let e0 := s.e0.toUInt64
  let e1 := s.e1.toUInt64
  let u0 := e0 &&& t.i0.toUInt64
  let u1 := e1 &&& t.i1.toUInt64
  if u0 = 0 && u1 = 0 then .leaf else
  scan s.s0.toUInt64 0 e0 t.o0.toUInt64 s.c 0 0 0 9 0 fun one two three bc bj =>
  let z := u0 ^^^ (u0 &&& one)
  if z != 0 then .cell (g.cell0.getD z.log2.toNat 0) else
  let p1 := u0 ^^^ (u0 &&& two)
  let p2 := u0 ^^^ (u0 &&& three)
  scan s.s1.toUInt64 1 e1 t.o1.toUInt64 s.c 0 0 0 bc bj fun one two three bc bj =>
  let z := u1 ^^^ (u1 &&& one)
  if z != 0 then .cell (g.cell1.getD z.log2.toNat 0) else
  let q1 := u1 ^^^ (u1 &&& two)
  let q2 := u1 ^^^ (u1 &&& three)
  let rest := fun (_ : Unit) =>
    if bc = 1 then Move.num bj else
    if p1 != 0 then .cell (g.cell0.getD p1.log2.toNat 0) else
    if q1 != 0 then .cell (g.cell1.getD q1.log2.toNat 0) else
    if bc = 2 then .num bj else
    if p2 != 0 then .cell (g.cell0.getD p2.log2.toNat 0) else
    if q2 != 0 then .cell (g.cell1.getD q2.log2.toNat 0) else
    if bc = 3 then .num bj else
    if u0 != 0 then .cell (g.cell0.getD u0.log2.toNat 0) else .cell (g.cell1.getD u1.log2.toNat 0)
  if t.deg && bc != 1 then
    let lo := if s.s0 = 0 then 2 * low s.s1.toUInt64 + 1 else if s.s1 = 0 then 2 * low s.s0.toUInt64 else
      min (2 * low s.s0.toUInt64) (2 * low s.s1.toUInt64 + 1)
    let hi := max (2 * s.s0.log2) (2 * s.s1.log2 + 1)
    match findLine s.l 0 lo hi with
    | some x => .line x lo hi
    | none =>
    match findTip g e0 0 (e1 ||| s.d1.toUInt64) with
    | some v => .tip v
    | none => match findTip g e1 1 (e0 ||| s.d0.toUInt64) with
      | some v => .tip v
      | none => rest ()
  else rest ()

/-! ## Tables -/

def mkCfg (m n : Nat) (cyc : Bool) : Cfg :=
  let N := m * n
  let col := fun v => (v / m + v % m) % 2
  let cells := fun q => ((List.range (N / 2)).map fun i => if col (2 * i) = q then 2 * i else 2 * i + 1).toArray
  let adj := fun a b : Nat =>
    let dc := (a / m - b / m) + (b / m - a / m)
    let dr := (a % m - b % m) + (b % m - a % m)
    (dc == 1 && dr == 2) || (dc == 2 && dr == 1)
  { N, L := n + m, cyc, colr := ((List.range N).map col).toArray, cell0 := cells 0, cell1 := cells 1
    att := ((List.range N).map fun v => (List.range N).foldl (fun x w => if adj v w then x ||| 2 ^ (w / 2) else x) 0).toArray
    lnA := ((List.range N).map fun v => v / m).toArray
    lnB := ((List.range N).map fun v => n + v % m).toArray }

/-- The empty board. `colT` and `rowT` are the sums of the columns and rows. -/
def start (m n colT rowT : Nat) (cand : Nat → Nat) : St :=
  let N := m * n
  let f := 2 ^ (N / 2) - 1
  { e0 := f, e1 := f, s0 := f, s1 := f, d0 := 0, d1 := 0, c := ((List.range N).map cand).toArray
    l := ((List.range (n + m)).map fun x => if x < n then 32 * colT + m else 32 * rowT + n).toArray, h := [] }

end MagicKnight
