import MagicTours.Theorem1
import MagicTours.Board612

/-!
# Theorem 2, and the axioms of both theorems

Theorem 1 is in `Theorem1.lean`.
-/

namespace MagicKnight

/-- there is no tour on a single column of six cells -/
theorem no_tour_61 {p : List Cell} (t : IsTour 6 1 p) : False := by
  have L : p.length = 6 := t.length
  match p, L, t with
  | a :: b :: p, _, t =>
    have h1 := (t.mem (x := a) (by simp)).2
    have h2 := (t.mem (x := b) (by simp)).2
    have k := t.moves.1
    unfold Knight at k; omega

/-- **Theorem 2.** There is a closed magic knight's tour on the board with 6 rows and `n` columns exactly when `n` is
divisible by 4 and `n ≥ 16`. -/
theorem closed_magic_tour_iff (n : Nat) : (∃ p, IsMagic 6 n p ∧ IsClosed p) ↔ n % 4 = 0 ∧ 16 ≤ n := by
  constructor
  · rintro ⟨p, t, hc⟩
    have hn : 2 ≤ n := by
      apply Classical.byContradiction; intro h
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · obtain ⟨a, _, ha, _⟩ := hc
        have := (t.tour.mem (List.mem_of_head? ha)).2; omega
      · exact no_tour_61 t.tour
    obtain ⟨_, h2, h3, _, h5⟩ := sides (by omega) hn t
    refine ⟨by omega, ?_⟩
    apply Classical.byContradiction; intro h
    have : n = 4 ∨ n = 8 ∨ n = 12 := by omega
    rcases this with rfl | rfl | rfl
    · exact no_4 (n := 6) (by decide) ⟨_, t.turn⟩
    · exact no_magic_68 ⟨p, t⟩
    · exact no_closed_magic_612 ⟨p, t, hc⟩
  · rintro ⟨h, hn⟩
    exact closed_six n h hn

end MagicKnight

#print axioms MagicKnight.magic_tour_iff
#print axioms MagicKnight.closed_magic_tour_iff
