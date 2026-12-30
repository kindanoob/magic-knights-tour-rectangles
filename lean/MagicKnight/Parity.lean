import MagicKnight.Sums

/-!
# Boards excluded by odd and even numbers, and `2 × n`

Section 1 of PROOF.md.
-/

namespace MagicKnight

/-- colour of a cell -/
def colour (x : Cell) : Nat := (x.1 + x.2) % 2

theorem Knight.colour {a b : Cell} (h : Knight a b) : colour a + colour b = 1 := by
  unfold Knight at h; unfold MagicKnight.colour; omega

/-- the colour of the first cell -/
def hc (p : List Cell) : Nat := match p with
  | [] => 0
  | x :: _ => colour x

theorem hc_tail {x y : Cell} {p : List Cell} (h : Moves (x :: y :: p)) : colour x + hc (y :: p) = 1 := h.1.colour

theorem colour_lt (x : Cell) : colour x = 0 ∨ colour x = 1 := by unfold colour; omega

/-- the sums of the two colours -/
theorem sum_colour : ∀ (s : Nat) (p : List Cell), Moves p →
    if p.length % 2 = 0 then sumAt (fun x => colour x != hc p) s p = sumAt (fun x => colour x == hc p) s p + p.length / 2 ∧
        p.countP (fun x => colour x != hc p) = p.length / 2
      else sumAt (fun x => colour x == hc p) s p = sumAt (fun x => colour x != hc p) s p + s + p.length / 2 ∧
        p.countP (fun x => colour x != hc p) = p.length / 2
  | s, [], _ => by simp [sumAt]
  | s, [x], _ => by simp [sumAt, hc]
  | s, x :: y :: p, h => by
    have ih := sum_colour (s + 1) (y :: p) h.2
    have e := hc_tail h
    have e1 : (fun z => colour z != hc (x :: y :: p)) = fun z => colour z == hc (y :: p) := by
      funext z; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, beq_iff_eq, ne_eq]
      have := colour_lt z; have : hc (x :: y :: p) = colour x := rfl; omega
    have e2 : (fun z => colour z == hc (x :: y :: p)) = fun z => colour z != hc (y :: p) := by
      funext z; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, beq_iff_eq, ne_eq]
      have := colour_lt z; have : hc (x :: y :: p) = colour x := rfl; omega
    have e3 : (colour x == hc (y :: p)) = false := by rw [beq_eq_false_iff_ne]; omega
    have e4 : (y :: p).countP (fun x => colour x != hc (y :: p)) + (y :: p).countP (fun x => colour x == hc (y :: p)) = (y :: p).length := by
      have := List.length_eq_countP_add_countP (fun x => colour x == hc (y :: p)) (l := y :: p)
      have e : (y :: p).countP (fun a => decide ¬(colour a == hc (y :: p)) = true) = (y :: p).countP fun x => colour x != hc (y :: p) := by
        apply List.countP_congr; intro z _; simp
      omega
    rw [e1, e2]
    generalize hq : y :: p = q at *
    simp only [sumAt, List.countP_cons, List.length_cons, bne, e3] at *
    simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false] at *
    split at ih <;> split <;> omega

/-- a sum is odd exactly if it has an odd number of cells with the colour of the first cell -/
theorem sum_parity (f : Cell → Bool) : ∀ (s : Nat) (p : List Cell), Moves p →
    sumAt f s p % 2 = (s * p.countP (fun x => f x && colour x == hc p) + (s + 1) * p.countP fun x => f x && colour x != hc p) % 2
  | s, [], _ => by simp [sumAt]
  | s, [x], _ => by simp only [sumAt, hc, List.countP_cons, List.countP_nil]; cases f x <;> simp
  | s, x :: y :: p, h => by
    have ih := sum_parity f (s + 1) (y :: p) h.2
    have e := hc_tail h
    have e1 : (fun z => f z && colour z != hc (x :: y :: p)) = fun z => f z && colour z == hc (y :: p) := by
      funext z; congr 1; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, beq_iff_eq, ne_eq]
      have := colour_lt z; have : hc (x :: y :: p) = colour x := rfl; omega
    have e2 : (fun z => f z && colour z == hc (x :: y :: p)) = fun z => f z && colour z != hc (y :: p) := by
      funext z; congr 1; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, beq_iff_eq, ne_eq]
      have := colour_lt z; have : hc (x :: y :: p) = colour x := rfl; omega
    have e3 : (colour x == hc (y :: p)) = false := by rw [beq_eq_false_iff_ne]; omega
    rw [e1, e2]
    generalize hq : y :: p = q at *
    rw [sumAt, List.countP_cons, List.countP_cons, Nat.add_mod, ih]
    simp only [bne, e3, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, if_false]
    generalize List.countP _ q = u
    generalize List.countP _ q = v
    have k : (s + 1 + 1) * v % 2 = s * v % 2 := by rw [Nat.add_assoc, Nat.add_mul, Nat.add_mul]; omega
    cases f x <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.mul_add] <;> omega

/-- the lines with even index -/
theorem sum_even (key : Cell → Nat) (k : Nat) (s : Nat) (p : List Cell) (h : ∀ x ∈ p, key x < k) :
    sumTo (fun i => if i % 2 = 0 then sumAt (fun x => key x == i) s p else 0) k = sumAt (fun x => key x % 2 == 0) s p := by
  induction p generalizing s with
  | nil => simp only [sumAt]; rw [sumTo_congr (g := fun _ => 0) k (by intros; split <;> rfl), sumTo_const]; rfl
  | cons x p ih =>
    simp only [sumAt]
    rw [← ih (s + 1) fun y hy => h y (List.mem_cons_of_mem _ hy),
      sumTo_congr (g := fun i => (if key x == i then (if key x % 2 == 0 then s else 0) else 0) +
        if i % 2 = 0 then sumAt (fun x => key x == i) (s + 1) p else 0) k, sumTo_add, sumTo_one, if_pos (h x (List.mem_cons_self ..))]
    intro i _
    by_cases e : key x = i
    · subst e; by_cases h : key x % 2 = 0 <;> simp [h]
    · simp [e]

theorem count_even (key : Cell → Nat) (k : Nat) (p : List Cell) (h : ∀ x ∈ p, key x < k) :
    sumTo (fun i => if i % 2 = 0 then p.countP (fun x => key x == i) else 0) k = p.countP (fun x => key x % 2 == 0) := by
  induction p with
  | nil => simp only [List.countP_nil]; rw [sumTo_congr (g := fun _ => 0) k (by intros; split <;> rfl), sumTo_const]; rfl
  | cons x p ih =>
    simp only [List.countP_cons]
    rw [← ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      sumTo_congr (g := fun i => (if i % 2 = 0 then p.countP (fun x => key x == i) else 0) +
        (if key x == i then (if key x % 2 == 0 then 1 else 0) else 0)) k, sumTo_add, sumTo_one, if_pos (h x (List.mem_cons_self ..))]
    intro i _
    by_cases e : key x = i
    · subst e; by_cases h : key x % 2 = 0 <;> simp [h]
    · simp [e]

theorem sumTo_even (a : Nat) : ∀ k, sumTo (fun i => if i % 2 = 0 then a else 0) (2 * k) = k * a
  | 0 => by simp [sumTo]
  | k + 1 => by
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [e]; simp only [sumTo]; rw [sumTo_even a k, if_pos (by omega), if_neg (by omega), Nat.succ_mul]; rfl

/-- splitting by a second property -/
theorem sum_split (f g : Cell → Bool) (s : Nat) (p : List Cell) :
    sumAt f s p = sumAt (fun x => f x && g x) s p + sumAt (fun x => f x && !g x) s p := by
  induction p generalizing s with
  | nil => rfl
  | cons x p ih => simp only [sumAt, ih (s + 1)]; rcases Bool.eq_false_or_eq_true (f x) with h1 | h1 <;> rcases Bool.eq_false_or_eq_true (g x) with h2 | h2 <;> simp [h1, h2] <;> omega

theorem count_split (f g : Cell → Bool) (p : List Cell) :
    p.countP f = p.countP (fun x => f x && g x) + p.countP (fun x => f x && !g x) := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.countP_cons, ih]; cases h1 : f x <;> cases h2 : g x <;> simp <;> omega

/-- Jelliss: sides `2a` and `2b` with `a`, `b` odd -/
theorem no_magic_22 {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) {p : List Cell} (t : IsMagic (2 * a) (2 * b) p) (h0 : hc p = 0) : False := by
  have hr : ∀ x ∈ p, x.1 < 2 * a := fun x hx => (t.tour.mem hx).1
  have hcl : ∀ x ∈ p, x.2 < 2 * b := fun x hx => (t.tour.mem hx).2
  have L := t.tour.length
  have R := t.row (r := 0) (by omega)
  have C := t.col (c := 0) (by omega)
  have s1 := sum_even (fun x => x.1) _ 1 p hr
  rw [sumTo_congr (f := fun i => if i % 2 = 0 then sumAt (fun x => x.1 == i) 1 p else 0) (g := fun i => if i % 2 = 0 then rowSum p 0 else 0) _ (by intro i hi; dsimp only; split; exact t.rows i 0 hi (by omega); rfl), sumTo_even] at s1
  have s2 := sum_even (fun x => x.2) _ 1 p hcl
  rw [sumTo_congr (f := fun i => if i % 2 = 0 then sumAt (fun x => x.2 == i) 1 p else 0) (g := fun i => if i % 2 = 0 then colSum p 0 else 0) _ (by intro i hi; dsimp only; split; exact t.cols i 0 hi (by omega); rfl), sumTo_even] at s2
  have c1 := count_even (fun x => x.1) _ p hr
  rw [sumTo_congr (g := fun i => if i % 2 = 0 then 2 * b else 0) _ (by intro i hi; dsimp only; split; exact t.tour.countRow hi; rfl), sumTo_even] at c1
  have c2 := count_even (fun x => x.2) _ p hcl
  rw [sumTo_congr (g := fun i => if i % 2 = 0 then 2 * a else 0) _ (by intro i hi; dsimp only; split; exact t.tour.countCol hi; rfl), sumTo_even] at c2
  have eN : p.length = 4 * (a * b) := by rw [L]; grind
  have T := sum_all 1 p
  have co := sum_colour 1 p t.tour.moves
  rw [if_pos (by omega), h0] at co
  have tot := sum_split (fun _ => true) (fun x => colour x == 0) 1 p
  simp only [Bool.true_and] at tot
  have par := sum_parity (fun x => x.1 % 2 == 0 && x.2 % 2 == 0) 1 p t.tour.moves
  rw [h0] at par
  -- the four classes
  have A1 := sum_split (fun x => x.1 % 2 == 0) (fun x => x.2 % 2 == 0) 1 p
  have A2 := sum_split (fun x => x.2 % 2 == 0) (fun x => x.1 % 2 == 0) 1 p
  have A3 := sum_split (fun x => colour x != 0) (fun x => x.1 % 2 == 0) 1 p
  have B1 := count_split (fun x => x.1 % 2 == 0) (fun x => x.2 % 2 == 0) p
  have B2 := count_split (fun x => x.2 % 2 == 0) (fun x => x.1 % 2 == 0) p
  have B3 := count_split (fun x => colour x != 0) (fun x => x.1 % 2 == 0) p
  have q1 : (fun x : Cell => x.2 % 2 == 0 && x.1 % 2 == 0) = fun x => x.1 % 2 == 0 && x.2 % 2 == 0 := by funext x; exact Bool.and_comm ..
  have q2 : (fun x : Cell => colour x != 0 && x.1 % 2 == 0) = fun x => x.1 % 2 == 0 && !(x.2 % 2 == 0) := by
    funext x; rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, colour, ne_eq]; omega
  have q3 : (fun x : Cell => colour x != 0 && !(x.1 % 2 == 0)) = fun x => x.2 % 2 == 0 && !(x.1 % 2 == 0) := by
    funext x; rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, colour, ne_eq]; omega
  have q4 : (fun x : Cell => (x.1 % 2 == 0 && x.2 % 2 == 0) && colour x == 0) = fun x => x.1 % 2 == 0 && x.2 % 2 == 0 := by
    funext x; rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, colour]; omega
  have q6 : (fun x : Cell => !(colour x == 0)) = fun x => colour x != 0 := rfl
  rw [q1] at A2 B2; rw [q2, q3] at A3 B3; rw [q4] at par; rw [q6] at tot
  rw [eN] at T co
  rw [← s1] at A1; rw [← s2] at A2; rw [← c1] at B1; rw [← c2] at B2
  have R' : a * rowSum p 0 = a * b * (4 * (a * b) + 1) := by
    have : 2 * (a * rowSum p 0) = 2 * (a * b * (4 * (a * b) + 1)) := by
      calc 2 * (a * rowSum p 0) = a * (2 * rowSum p 0) := by grind
        _ = _ := by rw [R]; grind
    omega
  have C' : b * colSum p 0 = a * b * (4 * (a * b) + 1) := by
    have : 2 * (b * colSum p 0) = 2 * (a * b * (4 * (a * b) + 1)) := by
      calc 2 * (b * colSum p 0) = b * (2 * colSum p 0) := by grind
        _ = _ := by rw [C]; grind
    omega
  rw [R'] at A1; rw [C'] at A2
  have hab : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
  have e1 : a * (2 * b) = 2 * (a * b) := by grind
  have e2 : b * (2 * a) = 2 * (a * b) := by grind
  rw [e1] at B1; rw [e2] at B2
  have e3 : a * b * (4 * (a * b) + 1) = 4 * (a * b * (a * b)) + a * b := by grind
  have e4 : 4 * (a * b) * (2 * 1 + 4 * (a * b)) = 8 * (a * b) + 16 * (a * b * (a * b)) := by grind
  rw [e3] at A1 A2; rw [e4] at T
  generalize a * b * (a * b) = zz at *
  generalize a * b = z at *
  have cA : p.countP (fun x => x.1 % 2 == 0 && x.2 % 2 == 0) = z := by omega
  have sA : sumAt (fun x => x.1 % 2 == 0 && x.2 % 2 == 0) 1 p = 2 * zz := by omega
  rw [cA, sA] at par
  omega

theorem IsMagic.reverse {m n : Nat} {p : List Cell} (t : IsMagic m n p) : IsMagic m n p.reverse :=
  Good.magic (Good.reverse ⟨t.tour, t.tour.length, fun _ hr => t.tour.countRow hr, fun _ hr => t.tour.countCol hr, fun _ hr => t.row hr, fun _ hr => t.col hr⟩)

/-- the last cell has the other colour, if the number of cells is even -/
theorem hc_reverse : ∀ (p : List Cell), Moves p → p ≠ [] → hc p.reverse = if p.length % 2 = 0 then 1 - hc p else hc p
  | [], _, h => absurd rfl h
  | [x], _, _ => rfl
  | x :: y :: p, h, _ => by
    have ih := hc_reverse (y :: p) h.2 (by simp)
    have e := hc_tail h
    have : hc (x :: y :: p).reverse = hc (y :: p).reverse := by
      rw [List.reverse_cons]
      cases h : (y :: p).reverse with
      | nil => simp at h
      | cons z q => rfl
    rw [this, ih]
    have : hc (x :: y :: p) = colour x := rfl
    simp only [List.length_cons] at *
    split <;> split <;> omega

theorem hc_lt (p : List Cell) : hc p = 0 ∨ hc p = 1 := by
  cases p with
  | nil => exact .inl rfl
  | cons x p => exact colour_lt x

/-- we may choose the colour of the first cell -/
theorem IsMagic.exists_hc {m n : Nat} {p : List Cell} (t : IsMagic m n p) (h : m * n % 2 = 0) (h0 : m * n ≠ 0) :
    ∃ q, IsMagic m n q ∧ hc q = 0 := by
  cases hc_lt p with
  | inl e => exact ⟨p, t, e⟩
  | inr e =>
    refine ⟨p.reverse, t.reverse, ?_⟩
    have L := t.tour.length
    rw [hc_reverse p t.tour.moves (by intro h; rw [h] at L; simp at L; omega), L, if_pos h, e]

theorem countP_row' (p : List Cell) (f : Cell → Bool) (r n : Nat) (h : ∀ x ∈ p, x.2 < n) :
    p.countP (fun x => x.1 == r && f x) = sumTo (fun c => if f (r, c) then p.count (r, c) else 0) n := by
  induction p with
  | nil => simp only [List.countP_nil, List.count_nil]; rw [sumTo_congr (g := fun _ => 0) n (by intros; split <;> rfl), sumTo_const]; rfl
  | cons x p ih =>
    simp only [List.countP_cons, List.count_cons]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    have hx := h x (List.mem_cons_self ..)
    obtain ⟨x1, x2⟩ := x
    rw [sumTo_congr (f := fun c => if f (r, c) = true then List.count (r, c) p + if ((x1, x2) == (r, c)) = true then 1 else 0 else 0)
      (g := fun c => (if f (r, c) then p.count (r, c) else 0) + if x2 == c then (if x1 == r && f (x1, x2) then 1 else 0) else 0), sumTo_add, sumTo_one, if_pos hx]
    intro c _
    by_cases e : x2 = c
    · subst e
      by_cases e : x1 = r
      · subst e; cases f (x1, x2) <;> simp
      · simp [e]
    · simp [e]

/-- Kraitchik: both sides odd -/
theorem no_magic_odd {m n : Nat} (hm : 2 ≤ m) (hn : n % 2 = 1) {p : List Cell} (t : IsMagic m n p) : False := by
  have h := t.rows 0 1 (by omega) (by omega)
  have h0 := sum_parity (fun x => x.1 == 0) 1 p t.tour.moves
  have h1 := sum_parity (fun x => x.1 == 1) 1 p t.tour.moves
  have hcl : ∀ x ∈ p, x.2 < n := fun x hx => (t.tour.mem hx).2
  have c0 := countP_row' p (fun x => colour x == hc p) 0 n hcl
  have c1 := countP_row' p (fun x => colour x == hc p) 1 n hcl
  have s := sumTo_add (fun c => if colour (0, c) == hc p then p.count (0, c) else 0) (fun c => if colour (1, c) == hc p then p.count (1, c) else 0) n
  rw [sumTo_congr (g := fun _ => 1) n, sumTo_const] at s
  · unfold rowSum at h
    simp only [] at c0 c1 h0 h1
    omega
  · intro c hc
    rw [t.tour.once, t.tour.once]
    have hq := hc_lt p
    have e : colour (0, c) + colour (1, c) = 1 := by unfold colour; omega
    simp only [beq_iff_eq, show (0 < m ∧ c < n) = True from eq_true ⟨by omega, hc⟩, show (1 < m ∧ c < n) = True from eq_true ⟨by omega, hc⟩, if_true]
    generalize MagicKnight.hc p = q at *
    generalize colour (0, c) = u at *
    generalize colour (1, c) = v at *
    have : q = 0 ∨ q = 1 := hq
    split <;> split <;> omega

/-- two rows -/
theorem no_tour_two {n : Nat} (hn : 2 ≤ n) {p : List Cell} (t : IsTour 2 n p) : False := by
  have key : ∀ (p : List Cell), Moves p → (∀ x ∈ p, x.1 < 2) → ∀ x ∈ p, ∀ y ∈ p, x.2 % 2 = y.2 % 2 := by
    intro p
    induction p with
    | nil => intro _ _ x hx; cases hx
    | cons a p ih =>
      intro hM hr
      cases p with
      | nil => intro x hx y hy; simp at hx hy; rw [hx, hy]
      | cons b p =>
        have ih := ih hM.2 fun x hx => hr x (List.mem_cons_of_mem _ hx)
        have ha := hr a (List.mem_cons_self ..)
        have hb := hr b (by simp)
        have hk : a.2 % 2 = b.2 % 2 := by have := hM.1; unfold Knight at this; omega
        have h1 : ∀ x ∈ a :: b :: p, x.2 % 2 = b.2 % 2 := by
          intro x hx
          rcases List.mem_cons.1 hx with h | h
          · rw [h, hk]
          · exact ih x h b (by simp)
        intro x hx y hy; rw [h1 x hx, h1 y hy]
  have mem : ∀ c, c < n → (0, c) ∈ p := fun c hc => List.count_pos_iff.1 (by rw [t.once, if_pos ⟨by omega, hc⟩]; decide)
  have := key p t.moves (fun x hx => (t.mem hx).1) (0, 0) (mem 0 (by omega)) (0, 1) (mem 1 (by omega))
  simp at this

/-- **Which sides can occur at all** -/
theorem sides {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) {p : List Cell} (t : IsMagic m n p) :
    m % 2 = 0 ∧ n % 2 = 0 ∧ (m % 4 = 0 ∨ n % 4 = 0) ∧ m ≠ 2 ∧ n ≠ 2 := by
  have hN : m % 2 = 0 := by
    by_cases h : m % 2 = 0
    · exact h
    · exact (no_magic_odd hn (by omega) t.turn).elim
  have hN' : n % 2 = 0 := by
    by_cases h : n % 2 = 0
    · exact h
    · exact (no_magic_odd hm (by omega) t).elim
  refine ⟨hN, hN', ?_, ?_, ?_⟩
  · by_cases h1 : m % 4 = 0
    · exact .inl h1
    by_cases h2 : n % 4 = 0
    · exact .inr h2
    obtain ⟨q, t, h⟩ := t.exists_hc (by rw [Nat.mul_mod, hN]; simp) (Nat.mul_ne_zero (by omega) (by omega))
    have e1 : m = 2 * (m / 2) := by omega
    have e2 : n = 2 * (n / 2) := by omega
    rw [e1, e2] at t
    exact (no_magic_22 (by omega) (by omega) t h).elim
  · intro h; subst h; exact no_tour_two hn t.tour
  · intro h; subst h; exact no_tour_two hm t.tour.turn

end MagicKnight
