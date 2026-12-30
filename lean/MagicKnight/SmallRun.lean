import MagicKnight.Engine

/-!
# The searches on `4 × n` and `6 × 8` as programs

They are in a file of their own, so that Lean compiles them before it runs them.
-/

namespace MagicKnight

/-- on four rows: the cells where the number `j` can stand -/
def alt (n j : Nat) : Nat :=
  (List.range (4 * n)).foldl (fun x v => if (v / 4 + v % 4) % 2 = j % 2 ∧ ((v % 4 = 0 ∨ v % 4 = 3) ↔ (j % 2 = 0 ↔ j < 2 * n))
    then x ||| 2 ^ (v / 2) else x) 0

@[noinline] def noneFrom (g : Cfg) (t : Aim) (f : Nat) (s : St) : Bool := (go g (choose g t) (fun _ => ()) () f s []).isEmpty

/-- all cells are to be filled -/
def aimAll (N : Nat) : Aim := ⟨2 ^ (N / 2) - 1, 2 ^ (N / 2) - 1, 0, 0, true⟩

/-- `true` if there is no magic tour on `4 × n` -/
def none4 (n : Nat) : Bool := noneFrom (mkCfg 4 n false) (aimAll (4 * n)) (4 * n + 1) (start 4 n (2 * (4 * n + 1)) (n * (4 * n + 1) / 2) (alt n))

def g68 : Cfg := mkCfg 6 8 false
def start68 : St := start 6 8 147 196 fun _ => 2 ^ 24 - 1

/-- `true` if there is no magic tour on `6 × 8` with the first number on the cell `x` and the last number on `y` -/
def none68 (x y : Nat) : Bool := noneFrom g68 (aimAll 48) 49 (place g68 (place g68 start68 0 x) 47 y)

end MagicKnight
