import MagicKnight.JoinEnd

/-!
# No closed magic tour on `6 × 12`

The search is run by `native_decide`. This takes about an hour and a half on four processor cores.
-/

namespace MagicKnight

theorem run612 : Join.none612 0 = true := by native_decide

theorem no_closed_magic_612 : ¬ ∃ p, IsMagic 6 12 p ∧ IsClosed p := Join.no_closed_612 run612

end MagicKnight
