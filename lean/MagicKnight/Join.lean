import MagicKnight.Ends
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Closed tours on `6 × 12`, second program: joining two ends

A closed magic tour is cut in the middle. Its left half contains one end from the list, and its right half, turned
by 180 degrees, contains another one. For every pair of ends with different numbers all left halves and all right
halves are listed, and then compared: together they must use every number once, and the rows must add up.
Nothing is proved in this file.
-/

namespace MagicKnight
namespace Join
open Ends

def g12 : Cfg := mkCfg 6 12 true

/-- cells of colour 0 or 1 in the columns `a, …, b - 1` -/
def cols (q a b : Nat) : Nat := (List.range 72).foldl (fun x v =>
  if a ≤ v / 6 && v / 6 < b && (v / 6 + v % 6) % 2 = q then x + 2 ^ (v / 2) else x) 0

def full : Nat := 2 ^ 36 - 1

def start12 : St := start 6 12 219 438 fun _ => full

/-- An end: for each of the 30 cells of the first five columns its number plus 1, or 0. Eight cells of 7 bits
are kept in one natural number. -/
structure End where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  deriving Inhabited

@[inline] def End.dig (e : End) (v : Nat) : Nat :=
  ((if v < 8 then e.w0 else if v < 16 then e.w1 else if v < 24 then e.w2 else e.w3) >>> (7 * (v % 8))) % 128

def word (h : List Nat) (k : Nat) : Nat := h.foldl (fun x y =>
  let v := y / 128
  if v / 8 = k then x + (y % 128 + 1) * pw (7 * (v % 8)) else x) 0

/-- An end with the numbers that are still missing. `w`: one of the numbers 0 and 71 is in the three outer columns.
`ok`: the end is really what the position `s` says, and the other cells are empty. -/
structure Rec where
  s0 : Nat
  s1 : Nat
  w : Bool
  e : End
  ok : Bool
  deriving Inhabited

def End.wrap (e : End) : Bool := (List.range 18).any fun v => e.dig v == 1 || e.dig v == 72

def mkRec (s : St) : Rec :=
  let e : End := ⟨word s.h 0, word s.h 1, word s.h 2, word s.h 3⟩
  ⟨s.s0, s.s1, e.wrap, e, (List.range 30).all (fun v => let d := e.dig v; d == 0 || s.h.elem (128 * v + (d - 1))) &&
    s.e0 / 2 ^ 15 == 2 ^ 21 - 1 && s.e1 / 2 ^ 15 == 2 ^ 21 - 1 && decide (s.s0 ≤ full) && decide (s.s1 ≤ full)⟩

def badRec : Rec := ⟨0, 0, false, ⟨0, 0, 0, 0⟩, false⟩

/-- only look whether a cell or a number has no place any more -/
def dead (s : St) : Move :=
  scan s.s0.toUInt64 0 s.e0.toUInt64 0 s.c 0 0 0 9 0 fun one _ _ bc bj =>
  let z := s.e0.toUInt64 &&& ~~~one
  if z != 0 then .cell (g12.cell0.getD z.log2.toNat 0) else
  scan s.s1.toUInt64 1 s.e1.toUInt64 0 s.c 0 0 0 bc bj fun one _ _ _ _ =>
  let z := s.e1.toUInt64 &&& ~~~one
  if z != 0 then .cell (g12.cell1.getD z.log2.toNat 0) else .leaf

/-- an empty cell of the column `c` -/
@[inline] def cellIn (g : Cfg) (s : St) (c : Nat) : Nat :=
  let y := (s.e0.toUInt64 >>> (3 * c).toUInt64) &&& 7
  if y != 0 then g.cell0.getD (3 * c + y.log2.toNat) 0 else
  let y := (s.e1.toUInt64 >>> (3 * c).toUInt64) &&& 7
  g.cell1.getD (3 * c + y.log2.toNat) 0

/-- does no missing number fit into the cell `v`? -/
def noNum (g : Cfg) (s : St) (v : Nat) : Bool :=
  (numsFor g s (g.colr.getD v 0) v).all fun j => !(has (s.c.getD j 0) (v / 2) && placeOK g s j v)

/-- fill a column if it has one empty cell; look whether a column has two empty cells that cannot be filled -/
def fin (g : Cfg) (s : St) : Move :=
  let h3 := s.l.getD 3 0 % 32
  let h4 := s.l.getD 4 0 % 32
  if h3 = 1 then .cell (cellIn g s 3) else
  if h4 = 1 then .cell (cellIn g s 4) else
  if h3 = 2 && noNum g s (cellIn g s 3) then .cell (cellIn g s 3) else
  if h4 = 2 && noNum g s (cellIn g s 4) then .cell (cellIn g s 4) else dead s

/-- put a path on the board -/
def putPath (g : Cfg) : List Nat → Nat → Option St → Option St
  | _, _, none => none
  | [], _, some s => some s
  | v :: l, x, some s =>
    let j := if x < 72 then x else x - 72
    if has (s.c.getD j 0) (v / 2) && placeOK g s j v then putPath g l (x + 1) (some (place g s j v)) else none

def putAll (g : Cfg) (s : St) : List (List Nat × Nat) → Option St
  | [] => some s
  | (l, x) :: t => putPath g l x (putAll g s t)

@[noinline] def emit (g : Cfg) (s : St) (got : List (List Nat × Nat)) (acc : List Rec) : List Rec :=
  match putAll g s got with
  | none => acc
  | some s => go g (fin g) mkRec badRec 73 s acc

def noCells : Array Nat := Array.replicate 30 U

/-- the choice of the first moves, to share the work -/
def firsts : List (Array Nat × Array Nat) := shapes (fun sc pd l => (sc, pd) :: l) (tasks.take 8) noCells noCells []

/-- all ends that begin with one choice of the first moves -/
@[noinline] def endsFrom (g : Cfg) (s : St) (x : Array Nat × Array Nat) : List Rec :=
  shapes (leaf (emit g s) (badRec :: ·)) (tasks.drop 8) x.1 x.2 []

/-- ends with the same numbers -/
structure Group where
  s0 : Nat
  s1 : Nat
  w : Bool
  v : List End
  deriving Inhabited

/-! ## Halves -/

/-- what is compared: the missing numbers and the sums of the missing half of each row -/
structure Key where
  s0 : Nat
  s1 : Nat
  r : Nat
  deriving Hashable, DecidableEq, Inhabited

def pack (a b c d e f : Nat) : Nat := a + 512 * (b + 512 * (c + 512 * (d + 512 * (e + 512 * f))))

@[inline] def rem (s : St) (r : Nat) : Nat := s.l.getD (12 + r) 0 / 32

/-- Is exactly the left half full? -/
@[inline] def halfOK (m0 m1 : Nat) (s : St) : Bool := s.e0 == m0 && s.e1 == m1 && decide (s.s0 ≤ full) && decide (s.s1 ≤ full)

/-- the left half: numbers and row sums that are missing, and the position -/
def outL (m0 m1 : Nat) (s : St) : Option (Key × St) :=
  if halfOK m0 m1 s then some (⟨s.s0, s.s1, pack (rem s 0) (rem s 1) (rem s 2) (rem s 3) (rem s 4) (rem s 5)⟩, s) else none

/-- the right half, turned by 180 degrees: numbers it has and what its rows have -/
def outR (m0 m1 : Nat) (s : St) : Option Key :=
  if halfOK m0 m1 s then some ⟨full ^^^ s.s0, full ^^^ s.s1,
    pack (438 - rem s 5) (438 - rem s 4) (438 - rem s 3) (438 - rem s 2) (438 - rem s 1) (438 - rem s 0)⟩ else none

/-- the board with one end on it -/
def putEnd (g : Cfg) (s : St) (e : End) : St :=
  (List.range 30).foldl (fun s v => let d := e.dig v; if d = 0 then s else place g s (d - 1) v) s

/-- keep only the cells in `a0`, `a1` for the numbers in `x0`, `x1` -/
def keep (x0 x1 a0 a1 : Nat) (s : St) : St :=
  match s with
  | ⟨e0, e1, s0, s1, d0, d1, c, l, h⟩ =>
    let c := (bits x0).foldl (fun c i => narrow c true (2 * i) a0) c
    let c := (bits x1).foldl (fun c i => narrow c true (2 * i + 1) a1) c
    ⟨e0, e1, s0, s1, d0, d1, c, l, h⟩

/-- even numbers next to a number of the odd set `x` -/
@[inline] def near0 (x : Nat) : Nat := (x ||| (2 * x)) % (full + 1) ||| (x / 2 ^ 35)
/-- odd numbers next to a number of the even set `x` -/
@[inline] def near1 (x : Nat) : Nat := x ||| (x / 2) ||| (x % 2) * 2 ^ 35

/-- fixed sets of cells -/
structure Sets where
  i0 : Nat
  i1 : Nat
  o0 : Nat
  o1 : Nat
  p0 : Nat
  p1 : Nat
  q0 : Nat
  q1 : Nat

def sets : Sets := ⟨cols 0 0 6, cols 1 0 6, cols 0 6 12, cols 1 6 12, cols 0 5 12, cols 1 5 12, cols 0 7 12, cols 1 7 12⟩

/-! ### Choosing the next step (no proof needed) -/

/-- a cell of the columns `c`, `c + 1`, `c + 2` that is the only empty one of its column -/
@[inline] def single (g : Cfg) (s : St) (c : Nat) : Option Nat :=
  if s.l.getD (c + 2) 0 % 32 = 1 then some (cellIn g s (c + 2)) else
  if s.l.getD (c + 1) 0 % 32 = 1 then some (cellIn g s (c + 1)) else
  if s.l.getD c 0 % 32 = 1 then some (cellIn g s c) else none

/-- the number of binary digits 1, but stop at `m` -/
partial def few (y : UInt64) (n m : UInt8) : UInt8 := if y = 0 || n = m then n else few (y &&& (y - 1)) (n + 1) m

/-- counters for all cells at once, four binary digits, at most 15 -/
structure Cnt where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

/-- the binary digits in the opposite order -/
@[inline] def rev64 (x : UInt64) : UInt64 :=
  let x : UInt64 := ((x >>> (1 : UInt64)) &&& 0x5555555555555555) ||| ((x &&& 0x5555555555555555) <<< (1 : UInt64))
  let x : UInt64 := ((x >>> (2 : UInt64)) &&& 0x3333333333333333) ||| ((x &&& 0x3333333333333333) <<< (2 : UInt64))
  let x : UInt64 := ((x >>> (4 : UInt64)) &&& 0x0F0F0F0F0F0F0F0F) ||| ((x &&& 0x0F0F0F0F0F0F0F0F) <<< (4 : UInt64))
  let x : UInt64 := ((x >>> (8 : UInt64)) &&& 0x00FF00FF00FF00FF) ||| ((x &&& 0x00FF00FF00FF00FF) <<< (8 : UInt64))
  let x : UInt64 := ((x >>> (16 : UInt64)) &&& 0x0000FFFF0000FFFF) ||| ((x &&& 0x0000FFFF0000FFFF) <<< (16 : UInt64))
  (x >>> (32 : UInt64)) ||| (x <<< (32 : UInt64))

/-- the numbers of parity `q` that can stand in a line with the entry `y`; `r0`, `r1` are the missing numbers in the opposite order -/
@[inline] def fits (q : UInt64) (y : Nat) (r0 r1 : UInt64) : UInt64 :=
  let y := y.toUInt64
  let h := y &&& 31
  let r := y >>> 5
  if h = 0 then 0 else
  if h = 2 then
    if r < 2 + q then 0 else
    let q' : UInt64 := (r + q) &&& 1
    let k : UInt64 := (r - 2 - q - q') >>> 1
    let m := if q' = 0 then r0 else r1
    let m := if k ≤ 63 then m >>> (63 - k) else m <<< (k - 63)
    if q' = q && k &&& 1 = 0 then m &&& ~~~((1 : UInt64) <<< (k >>> (1 : UInt64))) else m
  else
    let hi : UInt64 := if r + 1 < h then 0 else min 72 (r + 1 - h)
    let lo : UInt64 := if r + 72 ≤ h * 72 then 0 else r + 72 - h * 72
    -- 2 i + q + 1 is from lo to hi
    if hi < lo then 0 else
    let a : UInt64 := (hi + 1 - q) >>> 1
    let b : UInt64 := if lo ≤ q + 1 then 0 else (lo - q) >>> 1
    (((1 : UInt64) <<< a) - 1) &&& ~~~(((1 : UInt64) <<< b) - 1)

/-- One parity: narrow the cells of each missing number by the pairs in the columns, and count for every cell how many numbers fit.
`bc`, `bj`: the number with the fewest cells. -/
@[specialize] partial def scanJ (g : Cfg) (s : St) (m3 m4 m5 : UInt64) (l3 l4 l5 : UInt64) (x : UInt64) (q : Nat) (e o : UInt64) (a b c d : UInt64) (bc : UInt8) (bj : Nat)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt8 → Nat → Move) : Move :=
  if x = 0 then k a b c d bc bj else
  let i := x.log2
  let x := x ^^^ (1 <<< i)
  let j := 2 * i.toNat + q
  let y := (s.c.getD j 0).toUInt64 &&& e
  let y := if (l3 >>> i) &&& 1 = 0 then y &&& ~~~m3 else y
  let y := if (l4 >>> i) &&& 1 = 0 then y &&& ~~~m4 else y
  let y := if (l5 >>> i) &&& 1 = 0 then y &&& ~~~m5 else y
  if y = 0 then .num j else
  let t := a &&& y
  let a := a ^^^ y
  let u := b &&& t
  let b := b ^^^ t
  let t := c &&& u
  let c := c ^^^ u
  let f := d &&& t
  let d := d ||| t
  let a := a ||| f
  let b := b ||| f
  let c := c ||| f
  if y &&& o != 0 then scanJ g s m3 m4 m5 l3 l4 l5 x q e o a b c d bc bj k else
  let n := few y 0 bc
  scanJ g s m3 m4 m5 l3 l4 l5 x q e o a b c d n (if n < bc then j else bj) k

/-- the cells of `u` with the smallest count, and this count -/
@[inline] def least (u a b c d : UInt64) (k : UInt64 → UInt8 → Move) : Move :=
  let w := u &&& ~~~d
  let (u, n) := if w != 0 then (w, 0) else (u, (8 : UInt8))
  let w := u &&& ~~~c
  let (u, n) := if w != 0 then (w, n) else (u, n + 4)
  let w := u &&& ~~~b
  let (u, n) := if w != 0 then (w, n) else (u, n + 2)
  let w := u &&& ~~~a
  let (u, n) := if w != 0 then (w, n) else (u, n + 1)
  k u n

/-- a cell or a number with the fewest possibilities; the sums of the columns `c`, `c + 1`, `c + 2` are looked at -/
def chooseC (g : Cfg) (t : Aim) (c : Nat) (s : St) : Move :=
  match single g s c with
  | some v => .cell v
  | none =>
  let m3 := (7 : UInt64) <<< (3 * c).toUInt64
  let m4 := m3 <<< 3
  let m5 := m4 <<< 3
  let e0 := s.e0.toUInt64
  let e1 := s.e1.toUInt64
  let u0 := e0 &&& t.i0.toUInt64
  let u1 := e1 &&& t.i1.toUInt64
  let r0 := rev64 s.s0.toUInt64
  let r1 := rev64 s.s1.toUInt64
  let y3 := s.l.getD c 0
  let y4 := s.l.getD (c + 1) 0
  let y5 := s.l.getD (c + 2) 0
  scanJ g s m3 m4 m5 (fits 0 y3 r0 r1) (fits 0 y4 r0 r1) (fits 0 y5 r0 r1) s.s0.toUInt64 0 e0 t.o0.toUInt64 0 0 0 0 40 0 fun a b c' d bc bj =>
  scanJ g s m3 m4 m5 (fits 1 y3 r0 r1) (fits 1 y4 r0 r1) (fits 1 y5 r0 r1) s.s1.toUInt64 1 e1 t.o1.toUInt64 0 0 0 0 bc bj fun a' b' c'' d' bc bj =>
  if u0 = 0 && u1 = 0 then .leaf else
  if bc = 1 then .num bj else
  if u0 = 0 then least u1 a' b' c'' d' fun w' n' => if bc ≤ n' then .num bj else .cell (g.cell1.getD w'.log2.toNat 0) else
  if u1 = 0 then least u0 a b c' d fun w n => if bc ≤ n then .num bj else .cell (g.cell0.getD w.log2.toNat 0) else
  least u0 a b c' d fun w n =>
  least u1 a' b' c'' d' fun w' n' =>
  if bc ≤ n && bc ≤ n' then .num bj else
  if n ≤ n' then .cell (g.cell0.getD w.log2.toNat 0) else .cell (g.cell1.getD w'.log2.toNat 0)

def chooseJ (g : Cfg) (t : Aim) (s : St) : Move := chooseC g t 3 s

/-- for the right half, if the left half is full -/
def chooseF (g : Cfg) (s : St) : Move :=
  match single g s 9 with
  | some v => .cell v
  | none => chooseC g ⟨full, full, 0, 0, false⟩ 6 s

/-! ### Comparing -/

/-- All halves with an end from the list, if the other half contains the numbers `b0`, `b1` in its first five columns.
The numbers `i0`, `i1` are known to be in this half and the numbers `o0`, `o1` are known not to be in it. -/
@[specialize] def halves {α : Type} (g : Cfg) (s0 : St) (t : Sets) (out : Nat → Nat → St → α) (bad : α) (b0 b1 i0 i1 o0 o1 : Nat) :
    List End → List α → List α
  | [], acc => acc
  | e :: v, acc =>
    let s := putEnd g s0 e
    let s := keep b0 b1 t.q0 t.q1 (keep (near0 b1) (near1 b0) t.p0 t.p1 s)
    let s := keep i0 i1 t.i0 t.i1 (keep o0 o1 t.o0 t.o1 s)
    halves g s0 t out bad b0 b1 i0 i1 o0 o1 v (go g (chooseJ g ⟨t.i0, t.i1, t.o0, t.o1, false⟩) (out t.o0 t.o1) bad 73 s acc)

/-- `true` if a left half cannot be completed on the whole board -/
def dropped (g : Cfg) (hs : Std.HashSet (Option Key)) : Option (Key × St) → Bool
  | none => false
  | some (k, s) => !hs.contains (some k) || (go g (chooseF g) (fun _ => ()) () 73 s []).isEmpty

/-- numbers that are missing in all left halves, and numbers that are missing in one of them -/
def common (l : List (Option (Key × St))) : Nat × Nat × Nat × Nat :=
  l.foldl (fun (x : Nat × Nat × Nat × Nat) y => match y with
    | none => x
    | some (k, _) => (x.1 &&& k.s0, x.2.1 &&& k.s1, x.2.2.1 ||| k.s0, x.2.2.2 ||| k.s1)) (full, full, 0, 0)

/-- `true` if there is no tour with a left end from `a` and a right end from `b` -/
@[noinline] def fitOK (g : Cfg) (s : St) (t : Sets) (a b : Group) : Bool :=
  let l := halves g s t outL none (full ^^^ b.s0) (full ^^^ b.s1) 0 0 0 0 a.v []
  l.isEmpty || (l.all Option.isSome && (
    let (i0, i1, u0, u1) := common l
    let r := halves g s t outR none (full ^^^ a.s0) (full ^^^ a.s1) i0 i1 (full ^^^ u0) (full ^^^ u1) b.v []
    r.isEmpty || (
      let hs := Std.HashSet.ofList r
      !hs.contains none && l.all (dropped g hs))))

/-! ## All pairs -/

abbrev Table := Std.HashMap (Nat × Nat × Bool) (List End)

def addRec (m : Table) (x : Rec) : Table := m.alter (x.s0, x.s1, x.w) fun
  | none => some [x.e]
  | some l => some (x.e :: l)

/-- put all records into the table, and look whether they are in order -/
def addAll (mb : Table × Bool) (l : List Rec) : Table × Bool := l.foldl (fun (m, b) x => (addRec m x, b && x.ok)) mb

/-- all groups, and whether all records were in order; `f` makes the lists of records -/
def groupsOf {α : Type} (f : α → List Rec) (fs : List α) (u : Nat) : Array Group × Bool :=
  let ls := fs.map fun x => Task.spawn fun _ => f x
  let (m, ok) := ls.foldl (fun mb t => addAll mb t.get) (({} : Table), u == 0)
  ((m.toList.map fun (k, v) => (⟨k.1, k.2.1, k.2.2, v⟩ : Group)).toArray, ok)

def groups (u : Nat) : Array Group × Bool := groupsOf (endsFrom g12 start12) firsts u

/-- the pairs of the group `a` with the groups `0, …, j - 1`; it is enough to look at one of the two orders -/
@[specialize] def row (test : Group → Group → Bool) (gs : Array Group) (a : Group) (c0 c1 : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let b := gs.getD j default
    if c0 &&& b.s0 = c0 && c1 &&& b.s1 = c1 && !(a.w && b.w) then test a b && row test gs a c0 c1 j else row test gs a c0 c1 j

def testOK (g : Cfg) (s : St) (t : Sets) (a b : Group) : Bool :=
  if a.v.length ≤ b.v.length then fitOK g s t a b else fitOK g s t b a

@[noinline] def rowOK (g : Cfg) (s : St) (t : Sets) (gs : Array Group) (i : Nat) : Bool :=
  let a := gs.getD i default
  let a0 := full ^^^ a.s0
  let a1 := full ^^^ a.s1
  row (testOK g s t) gs a (a0 ||| near0 a1) (a1 ||| near1 a0) (i + 1)

/-- the rows `i` with `i % n = k` -/
def part (g : Cfg) (s : St) (t : Sets) (gs : Array Group) (n k : Nat) : Bool :=
  (List.range gs.size).all fun i => i % n != k || rowOK g s t gs i

/-- compare all pairs of groups -/
def allPairs (x : Array Group × Bool) : Bool :=
  let gs := x.1
  let ok := x.2
  let g := g12
  let s := start12
  let t := sets
  let ts := (List.range 512).map fun k => Task.spawn fun _ => part g s t gs 512 k
  ok && ts.all Task.get

/-- **the whole search on `6 × 12`**; `true` if there is no closed magic tour -/
def none612 (u : Nat) : Bool := allPairs (groups u)

end Join
end MagicKnight
