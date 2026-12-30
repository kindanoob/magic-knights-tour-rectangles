import MagicKnight.Pieces

/-!
# Magic tours exist on all other boards

This follows the table in section 5 of PROOF.md. All facts about the pieces are checked by the kernel (`decide +kernel`).
-/

namespace MagicKnight
open Piece

/-! ## Boards and strips of fixed size -/

def goodB (m n : Nat) (p : List Cell) : Bool :=
  p.all (fun x => decide (x.1 < m) && decide (x.2 < n)) && allB m (fun r => allB n fun c => p.count (r, c) == 1) && movesB p &&
  p.length == m * n &&
  allB m (fun r => p.countP (fun x => x.1 == r) == n && 2 * rowSum p r == n * (m * n + 1)) &&
  allB n (fun c => p.countP (fun x => x.2 == c) == m && 2 * colSum p c == m * (m * n + 1))

theorem count_out {m n : Nat} {p : List Cell} (h : p.all (fun x => decide (x.1 < m) && decide (x.2 < n)) = true) {r c : Nat}
    (hr : ¬ (r < m ∧ c < n)) : p.count (r, c) = 0 := by
  apply count_none; intro y hy e
  have := List.all_eq_true.1 h y hy
  rw [e] at this; simp at this; omega

theorem goodB_sound {m n : Nat} {p : List Cell} (h : goodB m n p = true) : Good m n p := by
  simp only [goodB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have R : ∀ r, r < m → _ := fun r hr => by have := allB_spec h5 hr; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this
  have C : ∀ r, r < n → _ := fun r hr => by have := allB_spec h6 hr; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this
  refine ⟨⟨fun r c => ?_, (movesB_iff _).1 h3⟩, h4, fun r hr => (R r hr).1, fun r hr => (C r hr).1, fun r hr => (R r hr).2, fun r hr => (C r hr).2⟩
  split
  · rename_i h; simpa using allB_spec (allB_spec h2 h.1) h.2
  · rename_i h; exact count_out h1 h

def balB (h n : Nat) (a b : List Cell) : Bool :=
  a.all (fun x => decide (x.1 < h) && decide (x.2 < n)) && b.all (fun x => decide (x.1 < h) && decide (x.2 < n)) &&
  allB h (fun r => allB n fun c => a.count (r, c) + b.count (r, c) == 1) && movesB a && movesB b &&
  2 * a.length == h * n && 2 * b.length == h * n &&
  allB h (fun r => 2 * a.countP (fun x => x.1 == r) == n && 2 * b.countP (fun x => x.1 == r) == n && rowSum a r == rowSum b r) &&
  allB n (fun c => 2 * a.countP (fun x => x.2 == c) == h && 2 * b.countP (fun x => x.2 == c) == h && colSum a c == colSum b c)

theorem balB_sound {h n : Nat} {a b : List Cell} (H : balB h n a b = true) : Strip h n a b := by
  simp only [balB, Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h3'⟩, h4⟩, h4'⟩, h5⟩, h6⟩ := H
  have R : ∀ r, r < h → _ := fun r hr => by have := allB_spec h5 hr; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this
  have C : ∀ r, r < n → _ := fun r hr => by have := allB_spec h6 hr; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this
  refine ⟨fun r c => ?_, (movesB_iff _).1 h3, (movesB_iff _).1 h3', h4, h4', fun r hr => (R r hr).1.1, fun r hr => (R r hr).1.2,
    fun r hr => (C r hr).1.1, fun r hr => (C r hr).1.2, fun r hr => (R r hr).2, fun r hr => (C r hr).2⟩
  split
  · rename_i h; simpa using allB_spec (allB_spec h2 h.1) h.2
  · rename_i h; rw [count_out h1 h, count_out h1' h]

/-! ## Tours and strips with given ends -/

/-- there is a magic tour with the ends `e` and `f` -/
def HasT (m n : Nat) (e f : Cell) : Prop := ∃ p, Good m n p ∧ p.head? = some e ∧ p.getLast? = some f

/-- there is a balanced strip; its two paths begin in `e`, `f` and end in `x`, `y` -/
def HasS (h n : Nat) (e f x y : Cell) : Prop := ∃ a b, Strip h n a b ∧ (a.head? = some e ∧ b.head? = some f) ∧ a.getLast? = some x ∧ b.getLast? = some y

theorem HasT.symm {m n : Nat} {e f : Cell} (h : HasT m n e f) : HasT m n f e := by
  obtain ⟨p, g, h1, h2⟩ := h
  exact ⟨p.reverse, g.reverse, by rw [List.head?_reverse]; exact h2, by rw [List.getLast?_reverse]; exact h1⟩

theorem HasT.turn {m n : Nat} {e f : Cell} (h : HasT m n e f) : HasT n m (swap e) (swap f) := by
  obtain ⟨p, g, h1, h2⟩ := h
  exact ⟨p.map swap, g.turn, by rw [List.head?_map, h1]; rfl, by rw [List.getLast?_map, h2]; rfl⟩

theorem HasT.magic {m n : Nat} {e f : Cell} (h : HasT m n e f) : ∃ p, IsMagic m n p := by
  obtain ⟨p, g, _⟩ := h; exact ⟨p, g.magic⟩

theorem HasT.wrap {h m n : Nat} {e f x y u v : Cell} (t : HasT m n u v) (s : HasS h n e f x y)
    (hk : (Knight x (down h u) ∧ Knight (down h v) y) ∨ (Knight x (down h v) ∧ Knight (down h u) y)) : HasT (h + m) n e f := by
  have key : ∀ u v, HasT m n u v → Knight x (down h u) → Knight (down h v) y → HasT (h + m) n e f := by
    intro u v t k1 k2
    obtain ⟨p, g, h1, h2⟩ := t
    obtain ⟨a, b, s, ⟨h3, h4⟩, h5, h6⟩ := s
    refine ⟨a ++ p.map (down h) ++ b.reverse, MagicKnight.wrap s g ?_ ?_ ?_, ?_, ?_⟩
    · intro c hc d hd; rw [h5] at hc; rw [h1] at hd; cases hc; cases hd; exact k1
    · intro c hc d hd; rw [h2] at hc; rw [h6] at hd; cases hc; cases hd; exact k2
    · intro h; rw [h] at h1; cases h1
    · rw [List.append_assoc, List.head?_append, h3]; rfl
    · rw [List.getLast?_append, List.getLast?_reverse, h4]; rfl
  cases hk with
  | inl hk => exact key u v t hk.1 hk.2
  | inr hk => exact key v u t.symm hk.1 hk.2

/-! ## Pieces that can be made longer -/

def Item.start? (k : Nat) : List Item → Option Cell
  | .c r x :: _ => if x < k then some (r, x) else none
  | _ => none

theorem expand_append (k j : Nat) (l l' : List Item) : expand k j (l ++ l') = expand k j l ++ expand k j l' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, expand, ih, List.append_assoc]

theorem expand_head {k : Nat} {l : List Item} {e : Cell} (h : Item.start? k l = some e) (j : Nat) : (expand k j l).head? = some e := by
  unfold Item.start? at h
  split at h
  · split at h
    · rename_i r x l hx; cases h; simp [expand, Item.ex, hx]
    · cases h
  · cases h

theorem expand_last {k : Nat} {l : List Item} {e : Cell} (h : Item.start? k l.reverse = some e) (j : Nat) : (expand k j l).getLast? = some e := by
  unfold Item.start? at h
  split at h
  · split at h
    · rename_i r x l' hl hx; cases h
      have : l = l'.reverse ++ [.c r x] := by rw [← List.reverse_reverse l, hl, List.reverse_cons]
      rw [this, expand_append]; simp [expand, Item.ex, hx]
    · cases h
  · cases h

theorem HasT.of {m n0 k : Nat} {l : List Item} {e f : Cell} (h : (tourB m n0 k l && Item.start? k l == some e && Item.start? k l.reverse == some f) = true)
    (j : Nat) : HasT m (n0 + 4 * j) e f := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨_, tourB_sound h.1.1 j, expand_head h.1.2 j, expand_last h.2 j⟩

theorem HasS.of {m n0 k : Nat} {a b : List Item} {e f x y : Cell}
    (h : (stripB m n0 k a b && Item.start? k a == some e && Item.start? k b == some f && Item.start? k a.reverse == some x &&
      Item.start? k b.reverse == some y) = true) (j : Nat) : HasS m (n0 + 4 * j) e f x y := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨_, _, stripB_sound h.1.1.1.1 j, ⟨expand_head h.1.1.1.2 j, expand_head h.1.1.2 j⟩, expand_last h.1.2 j, expand_last h.2 j⟩

theorem HasT.fix {m n : Nat} {p : List Cell} {e f : Cell} (h : (goodB m n p && p.head? == some e && p.getLast? == some f) = true) :
    HasT m n e f := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨p, goodB_sound h.1.1, h.1.2, h.2⟩

theorem HasS.fix {m n : Nat} {a b : List Cell} {e f x y : Cell}
    (h : (balB m n a b && a.head? == some e && b.head? == some f && a.getLast? == some x && b.getLast? == some y) = true) :
    HasS m n e f x y := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨a, b, balB_sound h.1.1.1.1, ⟨h.1.1.1.2, h.1.1.2⟩, h.1.2, h.2⟩

/-- a climbing strip backwards, with the rows 0, 1, 2, 3 moved to 2, 3, 0, 1 -/
def back (l : List Item) : List Item :=
  let f := fun x : Cell => ((x.1 + 2) % 4, x.2)
  l.reverse.map fun
    | .c r x => .c ((r + 2) % 4) x
    | .R w => .L (w.reverse.map f)
    | .L w => .R (w.reverse.map f)


/-! ## Towers with eight and ten columns -/

theorem s8 : HasS 4 8 (0, 2) (0, 5) (3, 0) (3, 7) := HasS.fix (a := S8_1) (b := S8_2) (by decide +kernel)
theorem s10 : HasS 4 10 (0, 2) (0, 5) (3, 0) (3, 7) := HasS.fix (a := S10_1) (b := S10_2) (by decide +kernel)
theorem t8 : HasS 8 8 (2, 0) (3, 0) (6, 3) (7, 3) := HasS.fix (a := T8_1) (b := T8_2) (by decide +kernel)
theorem b8a : HasT 8 8 (1, 1) (1, 6) := HasT.fix (p := B8a) (by decide +kernel)
theorem b8b : HasT 8 8 (0, 2) (1, 4) := HasT.fix (p := B8b) (by decide +kernel)
theorem b10 : HasT 10 8 (0, 2) (0, 5) := HasT.fix (p := B10) (by decide +kernel)
theorem b810 : HasT 8 10 (0, 2) (0, 5) := HasT.fix (p := B810) (by decide +kernel)

theorem HasT.cast {m m' n n' : Nat} {e f : Cell} (h : HasT m n e f) (hm : m = m') (hn : n = n') : HasT m' n' e f := by
  subst hm; subst hn; exact h

/-- towers on `B8a` -/
theorem tower8 (j : Nat) : HasT (12 + 4 * j) 8 (0, 2) (0, 5) := by
  induction j with
  | zero => exact b8a.wrap s8 (by decide)
  | succ j ih => exact (ih.wrap s8 (by decide)).cast (by omega) rfl

/-- towers on `B10` -/
theorem tower10 (j : Nat) : HasT (10 + 4 * j) 8 (0, 2) (0, 5) := by
  induction j with
  | zero => exact b10
  | succ j ih => exact (ih.wrap s8 (by decide)).cast (by omega) rfl

/-- towers with ten columns -/
theorem tower810 (j : Nat) : HasT (8 + 4 * j) 10 (0, 2) (0, 5) := by
  induction j with
  | zero => exact b810
  | succ j ih => exact (ih.wrap s10 (by decide)).cast (by omega) rfl

/-! ## The turning block and the climbing strips -/

/-- boards with eight rows; the ends lie in the top row -/
theorem turned (n : Nat) (h : n % 2 = 0) (hn : 16 ≤ n) : HasT 8 n (0, 2) (0, 3) := by
  have key : HasT n 8 (2, 0) (3, 0) := by
    by_cases h4 : n % 4 = 0
    · by_cases h16 : n = 16
      · subst h16; exact b8b.wrap t8 (by decide)
      · exact ((tower8 ((n - 20) / 4)).wrap t8 (by decide)).cast (by omega) rfl
    · exact ((tower10 ((n - 18) / 4)).wrap t8 (by decide)).cast (by omega) rfl
  exact key.turn

theorem HasS.cast {h n n' : Nat} {e f x y : Cell} (s : HasS h n e f x y) (hn : n = n') : HasS h n' e f x y := by
  subst hn; exact s

theorem climb (n : Nat) (h : n % 2 = 0) (hn : 16 ≤ n) : HasS 4 n (1, 11) (1, 10) (3, 4) (3, 5) := by
  by_cases h4 : n % 4 = 0
  · exact (HasS.of (a := D16_1) (b := D16_2) (k := 12) (n0 := 16) (by decide +kernel) ((n - 16) / 4)).cast (by omega)
  · exact (HasS.of (a := D18_1) (b := D18_2) (k := 12) (n0 := 18) (by decide +kernel) ((n - 18) / 4)).cast (by omega)

theorem climbBack (n : Nat) (h : n % 2 = 0) (hn : 16 ≤ n) : HasS 4 n (1, 4) (1, 5) (3, 11) (3, 10) := by
  by_cases h4 : n % 4 = 0
  · exact (HasS.of (a := back D16_1) (b := back D16_2) (k := 12) (n0 := 16) (by decide +kernel) ((n - 16) / 4)).cast (by omega)
  · exact (HasS.of (a := back D18_1) (b := back D18_2) (k := 12) (n0 := 18) (by decide +kernel) ((n - 18) / 4)).cast (by omega)

theorem high (n : Nat) (h : n % 2 = 0) (hn : 16 ≤ n) (j : Nat) :
    HasT (12 + 8 * j) n (1, 11) (1, 10) ∧ HasT (16 + 8 * j) n (1, 4) (1, 5) := by
  induction j with
  | zero =>
    have h1 := (turned n h hn).wrap (climb n h hn) (by decide)
    exact ⟨h1, h1.wrap (climbBack n h hn) (by decide)⟩
  | succ j ih =>
    have h1 := ih.2.wrap (climb n h hn) (by decide)
    exact ⟨h1.cast (by omega) rfl, (h1.wrap (climbBack n h hn) (by decide)).cast (by omega) rfl⟩

/-! ## Every board is covered -/

/-- there is a magic tour (with the right sums written out) -/
def Has (m n : Nat) : Prop := ∃ p, Good m n p

theorem HasT.has {m n m' n' : Nat} {e f : Cell} (h : HasT m n e f) (hm : m = m') (hn : n = n') : Has m' n' := by
  subst hm; subst hn; obtain ⟨p, g, _⟩ := h; exact ⟨p, g⟩

theorem Has.turn {m n : Nat} (h : Has m n) : Has n m := by obtain ⟨p, g⟩ := h; exact ⟨_, g.turn⟩

theorem has_big (m n : Nat) (hm : m % 4 = 0) (h8 : 8 ≤ m) (h : n % 2 = 0) (hn : 16 ≤ n) : Has m n := by
  by_cases h1 : m = 8
  · exact (turned n h hn).has h1.symm rfl
  · by_cases h2 : m % 8 = 0
    · exact (high n h hn ((m - 16) / 8)).2.has (by omega) rfl
    · exact (high n h hn ((m - 12) / 8)).1.has (by omega) rfl

theorem has_four (n : Nat) (h : n % 2 = 0) (hn : 18 ≤ n) : Has 4 n := by
  by_cases h4 : n % 4 = 0
  · have x : Has 4 (20 + 4 * ((n - 20) / 4)) := ⟨_, tourB_sound (l := A20) (k := 13) (n0 := 20) (by decide +kernel) ((n - 20) / 4)⟩
    have e : 20 + 4 * ((n - 20) / 4) = n := by omega
    rwa [e] at x
  · have x : Has 4 (18 + 4 * ((n - 18) / 4)) := ⟨_, tourB_sound (l := A18) (k := 13) (n0 := 18) (by decide +kernel) ((n - 18) / 4)⟩
    have e : 18 + 4 * ((n - 18) / 4) = n := by omega
    rwa [e] at x

theorem has_six (n : Nat) (h : n % 4 = 0) (hn : 12 ≤ n) : Has 6 n :=
  (HasT.of (l := E12) (k := 4) (n0 := 12) (e := (0, 0)) (f := (2, 3)) (by decide +kernel) ((n - 12) / 4)).has rfl (by omega)

theorem has_fourteen (n : Nat) (h : n % 4 = 0) (hn : 16 ≤ n) : Has 14 n := by
  have s : HasS 6 n (5, 0) (4, 0) (5, 1) (4, 1) :=
    (HasS.of (a := F12_1) (b := F12_2) (k := 4) (n0 := 12) (by decide +kernel) ((n - 12) / 4)).cast (by omega)
  exact ((turned n (by omega) hn).wrap s (by decide)).has rfl rfl

theorem has_all (m n : Nat) (hm : m % 4 = 0) (hn : n % 2 = 0) (h0 : m ≠ 0) (h2 : 2 < n) (h4 : ¬ (n = 4 ∧ m ≤ 16))
    (h4' : ¬ (m = 4 ∧ n ≤ 16)) (h6 : ¬ (n = 6 ∧ m ≤ 8)) : Has m n := by
  by_cases h1 : m = 4
  · subst h1; exact has_four n hn (by omega)
  by_cases h16 : 16 ≤ n
  · exact has_big m n hm (by omega) hn h16
  have : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (has_four m (by omega) (by omega)).turn
  · exact (has_six m hm (by omega)).turn
  · by_cases h : m = 8
    · subst h; exact b8a.has rfl rfl
    · exact (tower8 ((m - 12) / 4)).has (by omega) rfl
  · exact (tower810 ((m - 8) / 4)).has (by omega) rfl
  · by_cases h : m = 8
    · subst h; exact ((tower8 0).has rfl rfl).turn
    · by_cases h : m = 12
      · subst h; exact ⟨X1212, goodB_sound (by decide +kernel)⟩
      · exact (has_big 12 m (by omega) (by omega) (by omega) (by omega)).turn
  · by_cases h : m = 8
    · subst h; exact ((tower10 1).has rfl rfl).turn
    · by_cases h : m = 12
      · subst h; exact ⟨X1214, goodB_sound (by decide +kernel)⟩
      · exact (has_fourteen m hm (by omega)).turn

/-! ## Closed tours on six rows -/

def closedB (p : List Cell) : Bool :=
  match p.head?, p.getLast? with
  | some a, some b => decide (Knight b a)
  | _, _ => false

theorem closedB_sound {p : List Cell} (h : closedB p = true) : IsClosed p := by
  unfold closedB at h
  split at h
  · rename_i a b h1 h2; exact ⟨a, b, h1, h2, of_decide_eq_true h⟩
  · cases h

theorem closed_six (n : Nat) (h : n % 4 = 0) (hn : 16 ≤ n) : ∃ p, IsMagic 6 n p ∧ IsClosed p := by
  by_cases h28 : 28 ≤ n
  · have e : 28 + 4 * ((n - 28) / 4) = n := by omega
    have H := HasT.of (l := K28) (m := 6) (k := 28) (n0 := 28) (e := (2, 5)) (f := (4, 6)) (by decide +kernel) ((n - 28) / 4)
    rw [e] at H
    obtain ⟨p, g, h1, h2⟩ := H
    exact ⟨p, g.magic, _, _, h1, h2, by decide⟩
  · have : n = 16 ∨ n = 20 ∨ n = 24 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨K16, (goodB_sound (by decide +kernel)).magic, closedB_sound (by decide +kernel)⟩
    · exact ⟨K20, (goodB_sound (by decide +kernel)).magic, closedB_sound (by decide +kernel)⟩
    · exact ⟨K24, (goodB_sound (by decide +kernel)).magic, closedB_sound (by decide +kernel)⟩

end MagicKnight
