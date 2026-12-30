import MagicKnight.Four

/-!
# The board `6 × 8`

The first and the last number are put on the board first. Two reflections and walking backwards give four images of a tour
that keep the colour of the first cell, so only one of the four pairs of cells is searched.
-/

namespace MagicKnight

def e1 (x y : Nat) : Nat × Nat := (code 6 (flop 8 (flip 6 (cellAt 6 x))), code 6 (flop 8 (flip 6 (cellAt 6 y))))
def e2 (x y : Nat) : Nat × Nat := (code 6 (flip 6 (cellAt 6 y)), code 6 (flip 6 (cellAt 6 x)))
def e3 (x y : Nat) : Nat × Nat := e1 (e2 x y).1 (e2 x y).2

def leB (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- the pairs of cells that are searched -/
def jobs68 : List (Nat × Nat) :=
  ((List.range 48).flatMap fun x => (List.range 48).map fun y => (x, y)).filter fun (x, y) =>
    (x / 6 + x % 6) % 2 == 0 && (y / 6 + y % 6) % 2 == 1 && leB (x, y) (e1 x y) && leB (x, y) (e2 x y) && leB (x, y) (e3 x y)

/-- one of the four images is in the list -/
def coverOK : Bool := allB 48 fun x => allB 48 fun y =>
  (x / 6 + x % 6) % 2 == 1 || (y / 6 + y % 6) % 2 == 0 || jobs68.contains (x, y) || jobs68.contains (e1 x y) || jobs68.contains (e2 x y) || jobs68.contains (e3 x y)


/-- a tour with the first number on `x` and the last one on `y` -/
def Ends68 (x y : Nat) : Prop := ∃ p, IsMagic 6 8 p ∧ hc p = 0 ∧ p.head? = some (cellAt 6 x) ∧ p.getLast? = some (cellAt 6 y)

theorem code_cell' {c : Cell} (h : c.1 < 6) : cellAt 6 (code 6 c) = c := cellAt_code h

theorem Ends68.rot {x y : Nat} (h : Ends68 x y) : Ends68 (e1 x y).1 (e1 x y).2 := by
  obtain ⟨p, t, h0, h1, h2⟩ := h
  have hne : p ≠ [] := by intro h; rw [h] at h1; cases h1
  have b1 : ∀ x ∈ p, x.1 < 6 := fun x hx => (t.tour.mem hx).1
  have b2 : ∀ x ∈ p.map (flip 6), x.2 < 8 := fun x hx => (t.flip.tour.mem hx).2
  refine ⟨(p.map (flip 6)).map (flop 8), t.flip.flop, ?_, ?_, ?_⟩
  · rw [hc_map (fun x hx => colour_flop rfl (b2 x hx)) (by simpa using hne), hc_map (fun x hx => colour_flip rfl (b1 x hx)) hne, h0]
  · rw [List.head?_map, List.head?_map, h1]
    simp only [Option.map_some, e1]
    rw [code_cell' (by simp only [flop, flip, cellAt]; omega)]
  · rw [List.getLast?_map, List.getLast?_map, h2]
    simp only [Option.map_some, e1]
    rw [code_cell' (by simp only [flop, flip, cellAt]; omega)]

theorem Ends68.rev {x y : Nat} (h : Ends68 x y) : Ends68 (e2 x y).1 (e2 x y).2 := by
  obtain ⟨p, t, h0, h1, h2⟩ := h
  have hne : p ≠ [] := by intro h; rw [h] at h1; cases h1
  have b1 : ∀ x ∈ p.reverse, x.1 < 6 := fun x hx => (t.reverse.tour.mem hx).1
  refine ⟨p.reverse.map (flip 6), t.reverse.flip, ?_, ?_, ?_⟩
  · rw [hc_map (fun x hx => colour_flip rfl (b1 x hx)) (by simpa using hne), hc_reverse p t.tour.moves hne, t.tour.length, h0]; rfl
  · rw [List.head?_map, List.head?_reverse, h2]
    simp only [Option.map_some, e2]
    rw [code_cell' (by simp only [flip, cellAt]; omega)]
  · rw [List.getLast?_map, List.getLast?_reverse, h1]
    simp only [Option.map_some, e2]
    rw [code_cell' (by simp only [flip, cellAt]; omega)]

theorem ends68_sound {x y : Nat} (hx : x < 48) (hy : y < 48) (h : Ends68 x y) : none68 x y = false := by
  obtain ⟨p, t, h0, h1, h2⟩ := h
  have C : CfgFacts 6 8 false g68 := cfgOK_sound (by decide +kernel)
  have T := truth C t.tour h0 (fun h => by cases h)
  have A : Agree g68 (tT 6 p) start68 := Agree.start C t h0 (by decide +kernel) fun v hv => by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  have L : p.length = 48 := t.tour.length
  have n0 := t.tour.nodup
  have tx : tT 6 p x = 0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    unfold tT; rw [← Option.some.inj h1]; exact idxOf_getElem' n0 0 (by omega)
  have ty : tT 6 p y = 47 := by
    rw [List.getLast?_eq_getElem?, L, List.getElem?_eq_getElem (by omega)] at h2
    unfold tT; rw [← Option.some.inj h2]; exact idxOf_getElem' n0 47 (by omega)
  have E : ∀ v, v < 48 → emp g68 start68 v = true := by decide +kernel
  have A1 := A.place T (v := x) hx (E x hx)
  have hxy : y ≠ x := by intro h; rw [h, tx] at ty; cases ty
  have A2 := A1.place T (v := y) hy (by rw [emp_place T hx hy (E x hx), E y hy]; simpa using hxy)
  rw [tx, ty] at A2
  exact noneFrom_sound T A2

theorem no_68 (hc : coverOK = true) (h : ∀ q ∈ jobs68, none68 q.1 q.2 = true) : ¬ ∃ p, IsMagic 6 8 p := by
  rintro ⟨p, t⟩
  obtain ⟨p, t, h0⟩ := t.exists_hc (by omega) (by omega)
  have L : p.length = 48 := t.tour.length
  obtain ⟨a, ha⟩ : ∃ a, p.head? = some a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, p.getLast? = some b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
  have ma := t.tour.mem (List.mem_of_head? ha)
  have mb := t.tour.mem (List.mem_of_getLast? hb)
  have ca := colour_at p t.tour.moves 0 a (by rw [← List.head?_eq_getElem?]; exact ha)
  have cb := colour_at p t.tour.moves 47 b (by rw [List.getLast?_eq_getElem?, L] at hb; exact hb)
  rw [h0] at ca cb
  have H : Ends68 (code 6 a) (code 6 b) := ⟨p, t, h0, by rw [cellAt_code ma.1]; exact ha, by rw [cellAt_code mb.1]; exact hb⟩
  have la := code_lt ma.1 ma.2
  have lb := code_lt mb.1 mb.2
  have fin : ∀ x y, Ends68 x y → jobs68.contains (x, y) = true → False := by
    intro x y H hm
    have hm := List.contains_iff_mem.1 hm
    have h1 := h _ hm
    unfold jobs68 at hm
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.1 (List.mem_filter.1 hm).1
    obtain ⟨w, hw, e⟩ := List.mem_map.1 hm
    cases e
    rw [ends68_sound (List.mem_range.1 hu) (List.mem_range.1 hw) H] at h1; cases h1
  have cov := allB_spec (allB_spec hc la) lb
  have ea : (code 6 a / 6 + code 6 a % 6) % 2 = 0 := by unfold code colour at *; omega
  have eb : (code 6 b / 6 + code 6 b % 6) % 2 = 1 := by unfold code colour at *; omega
  rw [ea, eb] at cov
  simp only [Bool.or_eq_true] at cov
  rcases cov with (((c | c) | c) | c) | c
  · rcases c with c | c <;> cases c
  · exact fin _ _ H c
  · exact fin _ _ H.rot c
  · exact fin _ _ H.rev c
  · exact fin _ _ H.rev.rot c

end MagicKnight
