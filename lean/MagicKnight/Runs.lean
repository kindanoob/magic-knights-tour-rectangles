import MagicKnight.Eight

/-!
# Running a search on many cases at the same time
-/

namespace MagicKnight

/-- `f` holds for every member of the list; every member is a task of its own -/
def pool {α : Type} (l : List α) (f : α → Bool) : Bool :=
  (l.map fun x => Task.spawn fun _ => f x).all Task.get

theorem pool_spec {α : Type} {l : List α} {f : α → Bool} (h : pool l f = true) : ∀ x ∈ l, f x = true := by
  intro x hx
  exact List.all_eq_true.1 h (Task.spawn fun _ => f x) (List.mem_map.2 ⟨x, hx, rfl⟩)

/-- the lengths of the boards `4 × n` that have to be searched -/
def lengths : List Nat := [4, 6, 8, 10, 12, 14, 16]

end MagicKnight
