import MagicKnight.Runs

/-!
# No magic tour on `4 × n` for `n ≤ 16`

The search is run by `native_decide`.
-/

namespace MagicKnight

theorem run4 : pool lengths none4 = true := by native_decide

theorem no_4 {n : Nat} (h : n ∈ lengths) : ¬ ∃ p, IsMagic 4 n p := by
  have r := pool_spec run4 n h
  have c : ∀ n ∈ lengths, 0 < n ∧ cfgOK 4 n false = true ∧ startOK 4 n (2 * (4 * n + 1)) (n * (4 * n + 1) / 2) = true := by
    decide +kernel
  obtain ⟨h0, h1, h2⟩ := c n h
  exact no_four h0 h1 h2 r

end MagicKnight
