import MagicTours.Board4
import MagicTours.Board68
import MagicKnight.Exist
import MagicKnight.Parity

/-!
# Theorem 1
-/

namespace MagicKnight

/-- **Theorem 1.** For `2 ≤ m ≤ n` there is a magic knight's tour on the board with `m` rows and `n` columns exactly when
both sides are even, one of them is divisible by 4, and the board is not `2 × n`, not `4 × n` with `n ≤ 16`, and not `6 × 8`. -/
theorem magic_tour_iff (m n : Nat) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∃ p, IsMagic m n p) ↔
      m % 2 = 0 ∧ n % 2 = 0 ∧ (m % 4 = 0 ∨ n % 4 = 0) ∧ m ≠ 2 ∧ ¬ (m = 4 ∧ n ≤ 16) ∧ ¬ (m = 6 ∧ n = 8) := by
  constructor
  · rintro ⟨p, t⟩
    obtain ⟨h1, h2, h3, h4, _⟩ := sides hm (by omega) t
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · rintro ⟨rfl, hn⟩
      refine no_4 ?_ ⟨p, t⟩
      have : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 := by omega
      simp only [lengths, List.mem_cons, List.not_mem_nil, or_false]; exact this
    · rintro ⟨rfl, rfl⟩
      exact no_magic_68 ⟨p, t⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have H : Has m n := by
      by_cases h : m % 4 = 0
      · exact has_all m n h h2 (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact (has_all n m (by omega) h1 (by omega) (by omega) (by omega) (by omega) (by omega)).turn
    obtain ⟨p, g⟩ := H
    exact ⟨p, g.magic⟩

end MagicKnight

#print axioms MagicKnight.magic_tour_iff
