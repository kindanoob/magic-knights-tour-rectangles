import MagicKnight.Runs

/-!
# No magic tour on `6 × 8`

The search is run by `native_decide`.
-/

namespace MagicKnight

theorem run68 : pool jobs68 (fun q => none68 q.1 q.2) = true := by native_decide

theorem no_magic_68 : ¬ ∃ p, IsMagic 6 8 p := no_68 (by decide +kernel) (pool_spec run68)

end MagicKnight
