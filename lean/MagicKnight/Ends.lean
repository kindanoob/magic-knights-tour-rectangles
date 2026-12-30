import MagicKnight.Engine

/-!
# Closed tours on `6 × 12`, first program: the possible ends

It lists what the three outer columns of a closed tour with equal columns can look like, together with the
cells of the next two columns that are joined to them by a move. The numbers are counted around the loop, so
the step from 71 to 0 is a step like any other. Cells are `v = 6 * c + r`, `v < 30`.
Nothing is proved in this file.
-/

namespace MagicKnight
namespace Ends

/-- no cell -/
def U : Nat := 99

/-- knight's moves inside the first five columns -/
def adjs (v : Nat) : List Nat := (List.range 30).filter fun w =>
  let dc := (v / 6 - w / 6) + (w / 6 - v / 6)
  let dr := (v % 6 - w % 6) + (w % 6 - v % 6)
  (dc == 1 && dr == 2) || (dc == 2 && dr == 1)

def adjTab : Array (List Nat) := ((List.range 18).map adjs).toArray

/-- the cells visited after `v`, as far as they are known -/
def follow (sc : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, v => v :: (let w := sc.getD v U; if w = U then [] else follow sc f w)

/-- does the way from `v` come back to `v0` after `k + 1, …` steps? -/
def returns (sc : Array Nat) (v0 : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, v => let w := sc.getD v U; if w = U then false else w == v0 || returns sc v0 f w

/-- a path: its cells in the order of the numbers, how many of them are in each of the three outer columns,
and the sums of their places in the path -/
structure Path where
  cells : List Nat
  len : Nat
  n0 : Int
  n1 : Int
  n2 : Int
  o0 : Int
  o1 : Int
  o2 : Int
  deriving DecidableEq

/-- number of cells of column `c` -/
def cnt (c : Nat) : List Nat → Int
  | [] => 0
  | v :: l => (if v / 6 = c then 1 else 0) + cnt c l

/-- sum of the places of the cells of column `c`; the first cell has place `i` -/
def off (c : Nat) : Int → List Nat → Int
  | _, [] => 0
  | i, v :: l => (if v / 6 = c then i else 0) + off c (i + 1) l

def mkPath (l : List Nat) : Path :=
  { cells := l, len := l.length, n0 := cnt 0 l, n1 := cnt 1 l, n2 := cnt 2 l, o0 := off 0 0 l, o1 := off 1 0 l, o2 := off 2 0 l }

/-- how to find the first number of a path: from a combination of the three sums, or by trying -/
structure Step where
  p : Path
  use : Bool
  a0 : Int
  a1 : Int
  a2 : Int

@[inline] def Step.dot (s : Step) (p : Path) : Int := s.a0 * p.n0 + s.a1 * p.n1 + s.a2 * p.n2

/-- In each step with `use`, the combination contains this path and none of the later ones. -/
def planOK : List Step → Bool
  | [] => true
  | s :: l => (!s.use || (s.dot s.p != 0 && l.all fun t => s.dot t.p == 0)) && planOK l

/-- numbers in use: pairs (first number, how many) -/
abbrev Runs := List (Nat × Nat)

@[inline] def free (r : Runs) (x len : Nat) : Bool := r.all fun (y, k) => decide (x + len ≤ y) || decide (y + k ≤ x)

def cellColr (v : Nat) : Nat := (v / 6 + v % 6) % 2

/-- Go through the steps. `r0 r1 r2` is what the first numbers of the remaining paths must add up to in the three
columns, each counted as often as the path meets the column. -/
@[specialize] def solve {β : Type} (emit : List (List Nat × Nat) → β → β) : List Step → Int → Int → Int → Runs →
    List (List Nat × Nat) → β → β
  | [], r0, r1, r2, _, got, acc => if r0 = 0 && r1 = 0 && r2 = 0 then emit got acc else acc
  | s :: l, r0, r1, r2, runs, got, acc =>
    let p := s.p
    let q := cellColr (p.cells.headD 0)
    if s.use then
      let d := s.dot s.p
      let t := s.a0 * r0 + s.a1 * r1 + s.a2 * r2
      let xi := t / d
      let x := xi.toNat
      if xi * d = t && 0 ≤ xi && x + p.len ≤ 72 && x % 2 = q && free runs x p.len then
        solve emit l (r0 - p.n0 * xi) (r1 - p.n1 * xi) (r2 - p.n2 * xi) ((x, p.len) :: runs) ((p.cells, x) :: got) acc
      else acc
    else
      (List.range 36).foldl (fun acc i =>
        let x := 2 * i + q
        if x + p.len ≤ 72 && free runs x p.len then
          let xi : Int := x
          solve emit l (r0 - p.n0 * xi) (r1 - p.n1 * xi) (r2 - p.n2 * xi) ((x, p.len) :: runs) ((p.cells, x) :: got) acc
        else acc) acc

/-! The plan (no proof needed, `planOK` checks it) -/

def cross (a0 a1 a2 b0 b1 b2 : Int) : Int × Int × Int := (a1 * b2 - a2 * b1, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0)

def det3 (p q r : Path) : Int :=
  let (x, y, z) := cross q.n0 q.n1 q.n2 r.n0 r.n1 r.n2
  p.n0 * x + p.n1 * y + p.n2 * z

def units : List (Int × Int × Int) := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- combinations for the last paths `ps` (at most three) -/
def pivots : List Path → List Step
  | [] => []
  | p :: rest =>
    let cand : List (Int × Int × Int) := match rest with
      | [] => units
      | [q] => units.map fun (x, y, z) => cross q.n0 q.n1 q.n2 x y z
      | q :: r :: _ => [cross q.n0 q.n1 q.n2 r.n0 r.n1 r.n2]
    match cand.find? fun (x, y, z) => x * p.n0 + y * p.n1 + z * p.n2 != 0 with
    | some (x, y, z) => ⟨p, true, x, y, z⟩ :: pivots rest
    | none => ⟨p, false, 0, 0, 0⟩ :: pivots rest

def pairsOf {β : Type} : List β → List (β × β × List β)
  | [] => []
  | x :: l => (go x [] l) ++ (pairsOf l).map fun (a, b, r) => (a, b, x :: r)
where go (x : β) (pre : List β) : List β → List (β × β × List β)
  | [] => []
  | y :: l => (x, y, pre ++ l) :: go x (pre ++ [y]) l

def triplesOf {β : Type} : List β → List (β × β × β × List β)
  | [] => []
  | x :: l => ((pairsOf l).map fun (a, b, r) => (x, a, b, r)) ++ (triplesOf l).map fun (a, b, c, r) => (a, b, c, x :: r)

def plan (ps : List Path) : List Step :=
  match (triplesOf ps).find? fun (a, b, c, _) => det3 a b c != 0 with
  | some (a, b, c, r) => (r.map fun p => ⟨p, false, 0, 0, 0⟩) ++ pivots [a, b, c]
  | none =>
    match (pairsOf ps).find? fun (a, b, _) => cross a.n0 a.n1 a.n2 b.n0 b.n1 b.n2 != (0, 0, 0) with
    | some (a, b, r) => (r.map fun p => ⟨p, false, 0, 0, 0⟩) ++ pivots [a, b]
    | none => match ps with
      | [] => []
      | p :: r => (r.map fun p => ⟨p, false, 0, 0, 0⟩) ++ pivots [p]

/-! ## All shapes -/

def nodupB : List Nat → Bool
  | [] => true
  | x :: l => !l.elem x && nodupB l

/-- all ways to choose one path and the others -/
def picks {β : Type} : List β → List (β × List β)
  | [] => []
  | x :: l => (x, l) :: (picks l).map fun (y, r) => (y, x :: r)

/-- the parts of a sum that are fixed by the places -/
def base (c : Nat) : List Path → Int
  | [] => 0
  | p :: l => (if c = 0 then p.o0 else if c = 1 then p.o1 else p.o2) + base c l

/-- all numberings of a list of paths -/
@[specialize] def number {β : Type} (emit : List (List Nat × Nat) → β → β) (bad : β → β) (ps : List Path) (acc : β) : β :=
  let pl := plan ps
  let r0 := 213 - base 0 ps
  let r1 := 213 - base 1 ps
  let r2 := 213 - base 2 ps
  -- the step from 71 to 0 is on none of the paths
  let acc := if planOK pl && (pl.map fun s => s.p).isPerm ps then solve emit pl r0 r1 r2 [] [] acc else bad acc
  -- it is on the path `p`, and the cell with place `t` has the number 0
  (picks ps).foldl (fun acc (p, rest) =>
    let pl := plan rest
    if planOK pl && (pl.map fun s => s.p).isPerm rest then
      (List.range (p.len - 1)).foldl (fun acc i =>
        let t := i + 1
        let x := 72 - t
        if x % 2 = cellColr (p.cells.headD 0) then
          let xi : Int := x
          let tl := p.cells.drop t
          solve emit pl (r0 - p.n0 * xi + 72 * cnt 0 tl) (r1 - p.n1 * xi + 72 * cnt 1 tl) (r2 - p.n2 * xi + 72 * cnt 2 tl)
            [(x, t), (0, p.len - t)] [(p.cells, x)] acc
        else acc) acc
    else bad acc) acc

/-- the end of the choice of moves -/
@[specialize] def leaf {β : Type} (emit : List (List Nat × Nat) → β → β) (bad : β → β) (sc pd : Array Nat) (acc : β) : β :=
  let starts := (List.range 30).filter fun v => pd.getD v U == U && sc.getD v U != U
  let ls := starts.map (follow sc 31)
  let all := ls.flatten
  if (List.range 18).all all.elem then
    if nodupB all then number emit bad (ls.map mkPath) acc else bad acc
  else if (List.range 18).any fun v => returns sc v 40 v then acc else bad acc

/-- choose the next cell (`true`) and the cell before (`false`) for the cells of the list, then call `fin` -/
@[specialize] def shapes {β : Type} (fin : Array Nat → Array Nat → β → β) :
    List (Nat × Bool) → Array Nat → Array Nat → β → β
  | [], sc, pd, acc => fin sc pd acc
  | (v, true) :: ts, sc, pd, acc =>
    if sc.getD v U = U then
      (adjTab.getD v []).foldl (fun acc w =>
        if pd.getD w U = U then shapes fin ts (sc.setIfInBounds v w) (pd.setIfInBounds w v) acc else acc) acc
    else shapes fin ts sc pd acc
  | (v, false) :: ts, sc, pd, acc =>
    if pd.getD v U = U then
      (adjTab.getD v []).foldl (fun acc w =>
        if sc.getD w U = U then shapes fin ts (sc.setIfInBounds w v) (pd.setIfInBounds v w) acc else acc) acc
    else shapes fin ts sc pd acc

def tasks : List (Nat × Bool) := (List.range 18).flatMap fun v => [(v, true), (v, false)]

end Ends
end MagicKnight
