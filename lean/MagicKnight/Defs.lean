/-!
# Magic knight's tours: definitions

Everything that is needed to read the two theorems is in this file.
Rows and columns are counted from 0. A tour is the list of the cells in the order of the visits.
-/

namespace MagicKnight

/-- a cell: (row, column) -/
abbrev Cell := Nat × Nat

/-- `a` and `b` are a knight's move apart. -/
def Knight (a b : Cell) : Prop :=
  ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ (a.2 + 2 = b.2 ∨ b.2 + 2 = a.2)) ∨
  ((a.1 + 2 = b.1 ∨ b.1 + 2 = a.1) ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2))

/-- Every step from one cell of the list to the next is a knight's move. -/
def Moves : List Cell → Prop
  | a :: b :: p => Knight a b ∧ Moves (b :: p)
  | _ => True

/-- `p` is a knight's tour on the board with `m` rows and `n` columns: every cell of the board occurs exactly once,
no other cell occurs, and each step is a knight's move. -/
structure IsTour (m n : Nat) (p : List Cell) : Prop where
  once : ∀ r c, p.count (r, c) = if r < m ∧ c < n then 1 else 0
  moves : Moves p

/-- The cells of the list get the numbers `s, s + 1, s + 2, …`. This is the sum of the numbers on the cells with `f`. -/
def sumAt (f : Cell → Bool) : Nat → List Cell → Nat
  | _, [] => 0
  | s, x :: p => (if f x then s else 0) + sumAt f (s + 1) p

/-- the sum of row `r`, when the cells of the tour are numbered `1, 2, 3, …` -/
def rowSum (p : List Cell) (r : Nat) : Nat := sumAt (fun x => x.1 == r) 1 p

/-- the sum of column `c` -/
def colSum (p : List Cell) (c : Nat) : Nat := sumAt (fun x => x.2 == c) 1 p

/-- a knight's tour in which all rows have the same sum and all columns have the same sum -/
structure IsMagic (m n : Nat) (p : List Cell) : Prop where
  tour : IsTour m n p
  rows : ∀ r r', r < m → r' < m → rowSum p r = rowSum p r'
  cols : ∀ c c', c < n → c' < n → colSum p c = colSum p c'

/-- One more knight's move leads from the last cell to the first. -/
def IsClosed (p : List Cell) : Prop := ∃ a b, p.head? = some a ∧ p.getLast? = some b ∧ Knight b a

instance (a b : Cell) : Decidable (Knight a b) := inferInstanceAs (Decidable (_ ∨ _))

end MagicKnight
