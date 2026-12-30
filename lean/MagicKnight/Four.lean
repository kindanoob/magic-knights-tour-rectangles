import MagicKnight.Bridge
import MagicKnight.SmallRun

/-!
# Boards with four rows

The tour falls into two halves, and in each half outer cells (rows 1 and 4) and inner cells (rows 2 and 3) alternate
(SEARCHES.md, section 2). So for every number only half of the cells of its colour remain.
-/

namespace MagicKnight

def out (x : Cell) : Bool := x.1 == 0 || x.1 == 3
def cls (x : Cell) : Nat := (colour x + if out x then 1 else 0) % 2

theorem cls_lt (x : Cell) : cls x = 0 ∨ cls x = 1 := by unfold cls; omega

theorem knight_out {a b : Cell} (h : Knight a b) (_ha : a.1 < 4) (_hb : b.1 < 4) :
    (out a = true ∧ out b = false ∧ cls a = cls b) ∨ (out a = false ∧ out b = true ∧ cls a = cls b) ∨
      (out a = false ∧ out b = false ∧ cls a + cls b = 1) := by
  have hc := h.colour
  have : ¬ (out a = true ∧ out b = true) := by
    unfold out Knight at *; simp only [Bool.or_eq_true, beq_iff_eq]; omega
  unfold cls
  cases h1 : out a <;> cases h2 : out b <;> simp_all <;> omega

/-- moves between two inner cells -/
def ii : List Cell → Nat
  | a :: b :: p => (if out a = false ∧ out b = false then 1 else 0) + ii (b :: p)
  | _ => 0

def headIn : List Cell → Nat
  | [] => 0
  | x :: _ => if out x then 0 else 1

theorem balance : ∀ (p : List Cell), p ≠ [] → Moves p → (∀ x ∈ p, x.1 < 4) →
    p.countP out + ii p + headIn p ≤ p.countP (fun x => !out x) + 1
  | [], h, _, _ => absurd rfl h
  | [x], _, _, _ => by cases h : out x <;> simp [ii, headIn, h]
  | a :: b :: p, _, hM, hr => by
    have ih := balance (b :: p) (by simp) hM.2 fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have k := knight_out hM.1 (hr a (by simp)) (hr b (by simp))
    rw [List.countP_cons, List.countP_cons (l := b :: p)]
    simp only [ii, headIn] at *
    rcases k with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp only [h1, h2] at * <;> simp at * <;> omega

/-- the class of the first cell -/
def hk (p : List Cell) : Nat := match p with
  | [] => 0
  | x :: _ => cls x

theorem no_change : ∀ (p : List Cell), Moves p → (∀ x ∈ p, x.1 < 4) → ii p = 0 → ∀ x ∈ p, cls x = hk p
  | [], _, _, _, x, hx => by cases hx
  | [a], _, _, _, x, hx => by simp at hx; subst hx; rfl
  | a :: b :: p, hM, hr, h, x, hx => by
    simp only [ii] at h
    have ih := no_change (b :: p) hM.2 (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (by omega)
    have k := knight_out hM.1 (hr a (by simp)) (hr b (by simp))
    have e : cls a = cls b := by
      rcases k with k | k | k
      · exact k.2.2
      · exact k.2.2
      · rw [if_pos ⟨k.1, k.2.1⟩] at h; omega
    rcases List.mem_cons.1 hx with h | h
    · subst h; rfl
    · rw [ih x h]; exact e.symm

theorem one_change : ∀ (p : List Cell), Moves p → (∀ x ∈ p, x.1 < 4) → ii p = 1 → ∀ j x, p[j]? = some x →
    cls x = if j < p.countP (fun y => cls y == hk p) then hk p else 1 - hk p
  | [], _, _, _, _, _, hx => by simp at hx
  | [a], _, _, h, _, _, _ => by simp [ii] at h
  | a :: b :: p, hM, hr, h, j, x, hx => by
    have hr' : ∀ x ∈ b :: p, x.1 < 4 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have k := knight_out hM.1 (hr a (by simp)) (hr b (by simp))
    have e0 : hk (a :: b :: p) = cls a := rfl
    have e1 : hk (b :: p) = cls b := rfl
    have hself : (cls a == cls a) = true := by simp
    rw [e0, List.countP_cons, hself, if_pos rfl]
    simp only [ii] at h
    by_cases hi : out a = false ∧ out b = false
    · rw [if_pos hi] at h
      have nc := no_change (b :: p) hM.2 hr' (by omega)
      have hs : cls a + cls b = 1 := by
        rcases k with k | k | k
        · rw [hi.1] at k; cases k.1
        · rw [hi.2] at k; cases k.2.1
        · exact k.2.2
      have c0 : (b :: p).countP (fun y => cls y == cls a) = 0 := by
        rw [List.countP_eq_zero]; intro y hy; have := nc y hy; rw [e1] at this; simp only [beq_iff_eq]; omega
      rw [c0]
      cases j with
      | zero => simp at hx; subst hx; simp
      | succ j =>
        have := nc x (List.mem_of_getElem? (by simpa using hx))
        rw [if_neg (by omega), this, e1]; omega
    · rw [if_neg hi] at h
      have e : cls a = cls b := by
        rcases k with k | k | k
        · exact k.2.2
        · exact k.2.2
        · exact absurd ⟨k.1, k.2.1⟩ hi
      have ih := one_change (b :: p) hM.2 hr' (by omega)
      rw [e1, ← e] at ih
      cases j with
      | zero => simp at hx; subst hx; simp
      | succ j =>
        have := ih j x (by simpa using hx)
        rw [this]; simp only [Nat.add_lt_add_iff_right]

theorem count_cls {n : Nat} {p : List Cell} (t : IsTour 4 n p) {q : Nat} (hq : q = 0 ∨ q = 1) : p.countP (fun x => cls x == q) = 2 * n := by
  have h := count_lines (fun x => x.2) n (p.filter fun x => cls x == q) fun x hx => (t.mem (List.mem_filter.1 hx).1).2
  rw [← List.countP_eq_length_filter, sumTo_congr (g := fun _ => 2) n, sumTo_const] at h
  · omega
  · intro c hc
    rw [List.countP_filter]
    have := countP_row' (p.map swap) (fun x => cls (swap x) == q) c 4 (fun x hx => (t.turn.mem hx).2)
    rw [List.countP_map] at this
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp only [sumTo, t.turn.once, swap]
      have h0 : ∀ r, r < 4 → (c < n ∧ r < 4) = True := fun r hr => eq_true ⟨hc, hr⟩
      simp only [h0 0 (by omega), h0 1 (by omega), h0 2 (by omega), h0 3 (by omega), if_true]
      have c0 : cls (0, c) = (c + 1) % 2 := by simp [cls, colour, out]
      have c1 : cls (1, c) = (c + 1) % 2 := by simp [cls, colour, out]; omega
      have c2 : cls (2, c) = c % 2 := by simp [cls, colour, out]
      have c3 : cls (3, c) = c % 2 := by simp [cls, colour, out]; omega
      rw [c0, c1, c2, c3]; simp only [beq_iff_eq]
      split <;> split <;> omega

theorem alt_bit {f : Nat → Prop} [DecidablePred f] {v : Nat} (hf : f v) : ∀ (l : List Nat) (x : Nat), v ∈ l ∨ x.testBit (v / 2) = true →
    (l.foldl (fun x v => if f v then x ||| 2 ^ (v / 2) else x) x).testBit (v / 2) = true
  | [], x, h => by simpa using h
  | w :: l, x, h => by
    simp only [List.foldl_cons]
    apply alt_bit hf l
    rcases h with h | h
    · rcases List.mem_cons.1 h with e | h
      · subst e; right; rw [if_pos hf, Nat.testBit_or, Nat.testBit_two_pow_self]; simp
      · exact .inl h
    · right; split
      · rw [Nat.testBit_or, h]; rfl
      · exact h

/-- the numbers alternate between outer and inner cells -/
theorem alt_true {n : Nat} (hn : 0 < n) {p : List Cell} (t : IsTour 4 n p) (h0 : hc p = 0) {v : Nat} (hv : v < 4 * n) :
    (alt n (tT 4 p v)).testBit (v / 2) = true := by
  have L := t.length
  have hr : ∀ x ∈ p, x.1 < 4 := fun x hx => (t.mem hx).1
  have hne : p ≠ [] := by intro h; rw [h] at L; simp at L; omega
  have B := balance p hne t.moves hr
  have O : p.countP out = 2 * n := by
    have := count_split out (fun x => x.1 == 0) p
    have a : p.countP (fun x => out x && x.1 == 0) = p.countP fun x => x.1 == 0 := by
      apply List.countP_congr; intro x _; simp only [out, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
    have b : p.countP (fun x => out x && !(x.1 == 0)) = p.countP fun x => x.1 == 3 := by
      apply List.countP_congr; intro x _; simp only [out, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]; omega
    rw [this, a, b, t.countRow (by omega), t.countRow (by omega)]; omega
  have I : p.countP (fun x => !out x) = 2 * n := by
    have := count_split (fun _ => true) out p
    simp only [Bool.true_and, List.countP_true] at this
    have O' : p.countP (fun x => out x) = 2 * n := O
    omega
  have hq : hk p = 0 ∨ hk p = 1 := by
    cases p with
    | nil => exact .inl rfl
    | cons x p => exact cls_lt x
  have C := count_cls t hq
  have h1 : ii p ≠ 0 := by
    intro h
    have := no_change p t.moves hr h
    have : p.countP (fun x => cls x == hk p) = p.length := by rw [List.countP_eq_length]; intro x hx; simpa using this x hx
    omega
  have hii : ii p = 1 := by omega
  have hh : headIn p = 0 := by omega
  have k1 : hk p = 1 := by
    cases p with
    | nil => exact absurd rfl hne
    | cons x p =>
      simp only [headIn] at hh
      have : out x = true := by revert hh; cases out x <;> simp
      simp only [hc] at h0
      simp [hk, cls, h0, this]
  have hT := tT_spec t hv
  have key := one_change p t.moves hr hii _ _ hT.2
  rw [C, k1] at key
  have hcol := colour_at p t.moves _ _ hT.2
  rw [h0, Nat.zero_add] at hcol
  have := mem_cellAt hv
  unfold alt
  generalize tT 4 p v = j at *
  refine alt_bit (f := fun w => (w / 4 + w % 4) % 2 = j % 2 ∧ ((w % 4 = 0 ∨ w % 4 = 3) ↔ (j % 2 = 0 ↔ j < 2 * n))) ?_ _ _ (.inl (List.mem_range.2 hv))
  have ho : out (cellAt 4 v) = true ↔ (v % 4 = 0 ∨ v % 4 = 3) := by simp [out, cellAt]
  dsimp only
  rw [← ho]
  unfold cls at key
  rw [hcol] at key
  have : colour (cellAt 4 v) = (v % 4 + v / 4) % 2 := rfl
  by_cases h1 : out (cellAt 4 v) = true <;> by_cases h2 : j < 2 * n <;> simp only [h1, h2, if_true, if_false, Bool.false_eq_true] at key ⊢ <;> simp <;> omega

/-- If the search from a position that agrees with a tour finds nothing, there is no such tour. -/
theorem noneFrom_sound {g : Cfg} {T P : Nat → Nat} (t : Truth g T P) {a : Aim} {f : Nat} {s : St} (h : Agree g T s) :
    noneFrom g a f s = false := by
  obtain ⟨x, _, hx⟩ := go_sound t (choose g a) (fun _ => ()) () f s [] h
  unfold noneFrom
  cases e : go g (choose g a) (fun _ => ()) () f s [] with
  | nil => rw [e] at hx; cases hx
  | cons y l => rfl

/-- no magic tour on `4 × n`, if the search finds none -/
theorem no_four {n : Nat} (hn : 0 < n) (h1 : cfgOK 4 n false = true) (h2 : startOK 4 n (2 * (4 * n + 1)) (n * (4 * n + 1) / 2) = true)
    (h : none4 n = true) : ¬ ∃ p, IsMagic 4 n p := by
  rintro ⟨p, t⟩
  obtain ⟨p, t, h0⟩ := t.exists_hc (by omega) (by omega)
  have C := cfgOK_sound h1
  have T := truth C t.tour h0 (fun h => by cases h)
  have A := Agree.start C t h0 h2 (cand := alt n) fun v hv => alt_true hn t.tour h0 hv
  have := noneFrom_sound T (a := aimAll (4 * n)) (f := 4 * n + 1) A
  unfold none4 at h
  rw [this] at h; cases h

end MagicKnight
