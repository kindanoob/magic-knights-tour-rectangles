import MagicKnight.Build

/-!
# Counting and sums on a board

A magic tour on `m × n` has length `m n`, every row adds up to `n (m n + 1) / 2` and every column to `m (m n + 1) / 2`.
-/

namespace MagicKnight

/-- all cells of the board -/
def cells (m n : Nat) : List Cell := (List.range m).flatMap fun r => (List.range n).map fun c => (r, c)

/-- `f 0 + … + f (k - 1)` -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_congr {f g : Nat → Nat} : ∀ k, (∀ i, i < k → f i = g i) → sumTo f k = sumTo g k
  | 0, _ => rfl
  | k + 1, h => by simp only [sumTo]; rw [sumTo_congr k (fun i hi => h i (by omega)), h k (by omega)]

theorem sumTo_const (a : Nat) : ∀ k, sumTo (fun _ => a) k = k * a
  | 0 => by simp [sumTo]
  | k + 1 => by simp only [sumTo, sumTo_const a k]; rw [Nat.succ_mul]

theorem sumTo_add (f g : Nat → Nat) : ∀ k, sumTo (fun i => f i + g i) k = sumTo f k + sumTo g k
  | 0 => rfl
  | k + 1 => by simp only [sumTo, sumTo_add f g k]; omega

theorem sumTo_one (i a : Nat) : ∀ k, sumTo (fun x => if i == x then a else 0) k = if i < k then a else 0
  | 0 => by simp [sumTo]
  | k + 1 => by
    simp only [sumTo]
    rw [sumTo_one i a k]
    simp only [beq_iff_eq]
    by_cases h : i = k
    · subst h; simp
    · have : (i < k + 1) = (i < k) := by apply propext; omega
      simp [h, this]

/-- the sum of all lines is the sum of all numbers -/
theorem sum_lines (key : Cell → Nat) (k : Nat) : ∀ (s : Nat) (p : List Cell), (∀ x ∈ p, key x < k) →
    sumTo (fun i => sumAt (fun x => key x == i) s p) k = sumAt (fun _ => true) s p
  | _, [], _ => by simp only [sumAt]; rw [sumTo_const]; simp
  | s, x :: p, h => by
    simp only [sumAt]
    rw [sumTo_add, sum_lines key k (s + 1) p fun y hy => h y (List.mem_cons_of_mem _ hy), sumTo_one,
      if_pos (h x (List.mem_cons_self ..))]
    rfl

theorem count_lines (key : Cell → Nat) (k : Nat) : ∀ (p : List Cell), (∀ x ∈ p, key x < k) →
    sumTo (fun i => p.countP fun x => key x == i) k = p.length
  | [], _ => by simp only [List.countP_nil]; rw [sumTo_const]; simp
  | x :: p, h => by
    simp only [List.countP_cons, List.length_cons]
    rw [sumTo_add, count_lines key k p fun y hy => h y (List.mem_cons_of_mem _ hy), sumTo_one, if_pos (h x (List.mem_cons_self ..))]

/-- the sum of `s, …, s + length - 1` -/
theorem sum_all : ∀ (s : Nat) (p : List Cell), 2 * sumAt (fun _ => true) s p + p.length = p.length * (2 * s + p.length)
  | _, [] => by simp [sumAt]
  | s, x :: p => by
    have := sum_all (s + 1) p
    simp only [sumAt, if_true, List.length_cons]
    grind


theorem countP_row (p : List Cell) (r n : Nat) (h : ∀ x ∈ p, x.2 < n) :
    p.countP (fun x => x.1 == r) = sumTo (fun c => p.count (r, c)) n := by
  induction p with
  | nil => simp only [List.countP_nil, List.count_nil]; rw [sumTo_const]; simp
  | cons x p ih =>
    simp only [List.countP_cons, List.count_cons]
    rw [sumTo_add, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    have hx := h x (List.mem_cons_self ..)
    congr 1
    by_cases e : x.1 = r
    · rw [sumTo_congr (g := fun c => if x.2 == c then 1 else 0) n (fun i _ => by simp only [beq_iff_eq, Prod.ext_iff, e, true_and]),
        sumTo_one, if_pos hx]; simp [e]
    · rw [sumTo_congr (g := fun _ => 0) n (fun i _ => by simp only [beq_iff_eq, Prod.ext_iff, e, false_and, if_false]), sumTo_const]
      simp [e]

theorem IsTour.turn {m n : Nat} {p : List Cell} (t : IsTour m n p) : IsTour n m (p.map swap) := by
  refine ⟨fun r c => ?_, moves_map (fun a b h => ?_) t.moves⟩
  · rw [count_swap, t.once]; simp only [and_comm]
  · unfold Knight at *; simp only [swap]; omega

theorem IsTour.countRow {m n : Nat} {p : List Cell} (t : IsTour m n p) {r : Nat} (hr : r < m) : p.countP (fun x => x.1 == r) = n := by
  rw [countP_row p r n fun x hx => (t.mem hx).2, sumTo_congr (g := fun _ => 1) n (fun c hc => by rw [t.once, if_pos ⟨hr, hc⟩]), sumTo_const]
  omega

theorem IsTour.countCol {m n : Nat} {p : List Cell} (t : IsTour m n p) {c : Nat} (hc : c < n) : p.countP (fun x => x.2 == c) = m := by
  have := t.turn.countRow hc
  rw [List.countP_map] at this; exact this

theorem IsTour.length {m n : Nat} {p : List Cell} (t : IsTour m n p) : p.length = m * n := by
  rw [← count_lines (fun x => x.1) m p fun x hx => (t.mem hx).1, sumTo_congr (g := fun _ => n) m (fun r hr => t.countRow hr), sumTo_const]

theorem IsMagic.turn {m n : Nat} {p : List Cell} (t : IsMagic m n p) : IsMagic n m (p.map swap) := by
  have h1 : ∀ c, rowSum (p.map swap) c = colSum p c := fun c => by unfold rowSum colSum; rw [sumAt_map]; rfl
  have h2 : ∀ c, colSum (p.map swap) c = rowSum p c := fun c => by unfold rowSum colSum; rw [sumAt_map]; rfl
  refine ⟨t.tour.turn, fun r r' hr hr' => ?_, fun r r' hr hr' => ?_⟩
  · rw [h1, h1]; exact t.cols r r' hr hr'
  · rw [h2, h2]; exact t.rows r r' hr hr'

theorem IsMagic.row {m n : Nat} {p : List Cell} (t : IsMagic m n p) {r : Nat} (hr : r < m) : 2 * rowSum p r = n * (m * n + 1) := by
  have h := sum_lines (fun x => x.1) m 1 p fun x hx => (t.tour.mem hx).1
  rw [sumTo_congr (f := fun i => sumAt (fun x => x.1 == i) 1 p) (g := fun _ => rowSum p r) m (fun i hi => t.rows i r hi hr), sumTo_const] at h
  have h2 := sum_all 1 p
  rw [← h, t.tour.length] at h2
  have : m * (2 * rowSum p r) = m * (n * (m * n + 1)) := by grind
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem IsMagic.col {m n : Nat} {p : List Cell} (t : IsMagic m n p) {c : Nat} (hc : c < n) : 2 * colSum p c = m * (m * n + 1) := by
  have := t.turn.row hc
  rw [Nat.mul_comm n m] at this
  rw [← this]; unfold rowSum colSum; rw [sumAt_map]; rfl

end MagicKnight
