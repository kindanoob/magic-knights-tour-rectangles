import MagicKnight.Build

/-!
# Paths that can be made longer (Lemma 2 of PROOF.md)

A path is written as a list of items: old cells, and walks through all copies of a block of four columns, to the right
or to the left. The copies stand between the columns `k - 1` and `k` of the old board; with `j` copies the old columns
from `k` on move by `4 * j`.

In every line the sum is a polynomial in `j` (for a new column: in the number of copies to its left and to its right).
`tourB` and `stripB` compute these polynomials and compare them with what they should be.
-/

namespace MagicKnight

inductive Item where
  /-- an old cell -/
  | c (r x : Nat)
  /-- walk to the right: these cells in copy 0, then in copy 1, … -/
  | R (w : List Cell)
  /-- walk to the left: these cells in copy `j - 1`, then in copy `j - 2`, … -/
  | L (w : List Cell)

def right (d : Nat) (x : Cell) : Cell := (x.1, x.2 + d)

def RR (k : Nat) (w : List Cell) : Nat → List Cell
  | 0 => []
  | j + 1 => RR k w j ++ w.map (right (k + 4 * j))

def LL (k : Nat) (w : List Cell) : Nat → List Cell
  | 0 => []
  | j + 1 => w.map (right (k + 4 * j)) ++ LL k w j

/-- the cells of an item when there are `j` copies -/
def Item.ex (k j : Nat) : Item → List Cell
  | .c r x => [(r, if x < k then x else x + 4 * j)]
  | .R w => RR k w j
  | .L w => LL k w j

def expand (k j : Nat) : List Item → List Cell
  | [] => []
  | a :: l => a.ex k j ++ expand k j l

/-! ## Lengths and sums: rows and old columns -/

/-- length `l0 + l1 * j`, number of cells on the line `c0 + c1 * j`, sum `s` with `2 * s + z * j = a0 + a1 * j + a2 * j * j` -/
structure Poly where
  l0 : Nat
  l1 : Nat
  c0 : Nat
  c1 : Nat
  a0 : Nat
  a1 : Nat
  a2 : Nat
  z : Nat

structure Poly.Is (p : Poly) (j : Nat) (f : Cell → Bool) (l : List Cell) : Prop where
  len : l.length = p.l0 + p.l1 * j
  cnt : l.countP f = p.c0 + p.c1 * j
  sum : 2 * sumAt f 1 l + p.z * j = p.a0 + p.a1 * j + p.a2 * (j * j)

def Poly.add (p q : Poly) : Poly :=
  { l0 := p.l0 + q.l0, l1 := p.l1 + q.l1, c0 := p.c0 + q.c0, c1 := p.c1 + q.c1
    a0 := p.a0 + q.a0 + 2 * (p.l0 * q.c0), a1 := p.a1 + q.a1 + 2 * (p.l0 * q.c1) + 2 * (p.l1 * q.c0)
    a2 := p.a2 + q.a2 + 2 * (p.l1 * q.c1), z := p.z + q.z }

theorem Poly.Is.append {p q : Poly} {j : Nat} {f : Cell → Bool} {l l' : List Cell} (h : p.Is j f l) (h' : q.Is j f l') :
    (p.add q).Is j f (l ++ l') where
  len := by rw [List.length_append, h.len, h'.len]; simp only [Poly.add, Nat.add_mul]; omega
  cnt := by rw [List.countP_append, h.cnt, h'.cnt]; simp only [Poly.add, Nat.add_mul]; omega
  sum := by
    have h1 := h.sum
    have h2 := h'.sum
    rw [sumAt_append, h.len, h'.cnt]
    simp only [Poly.add]
    grind

/-- `g` tests an old cell, `b` a cell of the block -/
def polyI (g b : Cell → Bool) : Item → Poly
  | .c r x => ⟨1, 0, if g (r, x) then 1 else 0, 0, if g (r, x) then 2 else 0, 0, 0, 0⟩
  | .R w | .L w => ⟨0, w.length, 0, w.countP b, 0, 2 * sumAt b 1 w, w.length * w.countP b, w.length * w.countP b⟩

def poly (g b : Cell → Bool) : List Item → Poly
  | [] => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | a :: l => (polyI g b a).add (poly g b l)

theorem RR_length (k : Nat) (w : List Cell) (j : Nat) : (RR k w j).length = w.length * j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [RR, List.length_append, List.length_map, ih, Nat.mul_succ]

theorem LL_length (k : Nat) (w : List Cell) (j : Nat) : (LL k w j).length = w.length * j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [LL, List.length_append, List.length_map, ih, Nat.mul_succ]; omega

/-- the test `f` on the longer board looks like `g` on old cells and like `b` on every copy -/
def Same (k j : Nat) (f g b : Cell → Bool) : Prop :=
  (∀ r x, f (r, if x < k then x else x + 4 * j) = g (r, x)) ∧ ∀ i x, i < j → x.2 < 4 → f (right (k + 4 * i) x) = b x

theorem blk_cnt {k n i : Nat} {f g b : Cell → Bool} (h : Same k n f g b) (hi : i < n) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    (w.map (right (k + 4 * i))).countP f = w.countP b := by
  rw [List.countP_map]; apply List.countP_congr; intro x hx; simp only [Function.comp]; rw [h.2 i x hi (hw x hx)]

theorem blk_sum {k n i : Nat} {f g b : Cell → Bool} (h : Same k n f g b) (hi : i < n) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    sumAt f 1 (w.map (right (k + 4 * i))) = sumAt b 1 w := by
  rw [sumAt_map]; apply sumAt_congr; intro x hx; exact h.2 i x hi (hw x hx)

theorem RR_poly {k n : Nat} {f g b : Cell → Bool} (h : Same k n f g b) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    ∀ j, j ≤ n → (RR k w j).countP f = w.countP b * j ∧
      2 * sumAt f 1 (RR k w j) + w.length * w.countP b * j = 2 * sumAt b 1 w * j + w.length * w.countP b * (j * j) := by
  intro j
  induction j with
  | zero => intro _; simp [RR, sumAt]
  | succ j ih =>
    intro hj
    have ⟨h1, h2⟩ := ih (by omega)
    simp only [RR]
    rw [List.countP_append, sumAt_append, RR_length, blk_cnt h (by omega) hw, blk_sum h (by omega) hw, h1]
    constructor
    · rw [Nat.mul_succ]
    · grind

theorem LL_poly {k n : Nat} {f g b : Cell → Bool} (h : Same k n f g b) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    ∀ j, j ≤ n → (LL k w j).countP f = w.countP b * j ∧
      2 * sumAt f 1 (LL k w j) + w.length * w.countP b * j = 2 * sumAt b 1 w * j + w.length * w.countP b * (j * j) := by
  intro j
  induction j with
  | zero => intro _; simp [LL, sumAt]
  | succ j ih =>
    intro hj
    have ⟨h1, h2⟩ := ih (by omega)
    simp only [LL]
    rw [List.countP_append, sumAt_append, List.length_map, blk_cnt h (by omega) hw, blk_sum h (by omega) hw, h1]
    constructor
    · rw [Nat.mul_succ]; omega
    · grind

/-- all cells of the blocks are in the four columns -/
def Item.ok (m n0 : Nat) : Item → Bool
  | .c r x => decide (r < m) && decide (x < n0)
  | .R w | .L w => w.all fun x => decide (x.1 < m) && decide (x.2 < 4)

theorem ok_w {m : Nat} {w : List Cell} (h : (w.all fun x => decide (x.1 < m) && decide (x.2 < 4)) = true) :
    ∀ x ∈ w, x.1 < m ∧ x.2 < 4 := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simpa using this

theorem poly_is {m n0 k j : Nat} {f g b : Cell → Bool} (h : Same k j f g b) {l : List Item} (hl : l.all (Item.ok m n0) = true) :
    (poly g b l).Is j f (expand k j l) := by
  induction l with
  | nil => constructor <;> simp [poly, expand, sumAt]
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    apply Poly.Is.append _ (ih hl.2)
    cases a with
    | c r x =>
      have := h.1 r x
      constructor
      · simp [Item.ex, polyI]
      · simp only [Item.ex, polyI, List.countP_cons, List.countP_nil, this]; simp
      · simp only [Item.ex, polyI, sumAt, this]; split <;> simp
    | R w =>
      have ⟨h1, h2⟩ := RR_poly h (fun x hx => (ok_w hl.1 x hx).2) j (Nat.le_refl _)
      constructor
      · simp [Item.ex, polyI, RR_length]
      · simp [Item.ex, polyI, h1]
      · simp only [Item.ex, polyI]; omega
    | L w =>
      have ⟨h1, h2⟩ := LL_poly h (fun x hx => (ok_w hl.1 x hx).2) j (Nat.le_refl _)
      constructor
      · simp [Item.ex, polyI, LL_length]
      · simp [Item.ex, polyI, h1]
      · simp only [Item.ex, polyI]; omega

theorem same_row (k j r : Nat) : Same k j (fun x => x.1 == r) (fun x => x.1 == r) (fun x => x.1 == r) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- where the old column `x` is on the longer board -/
def newCol (k j x : Nat) : Nat := if x < k then x else x + 4 * j

theorem same_col (k j x : Nat) : Same k j (fun y => y.2 == newCol k j x) (fun y => y.2 == x) (fun _ => false) := by
  constructor
  · intro r y
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; unfold newCol; dsimp only; split <;> split <;> omega
  · intro i y hi hy
    rw [beq_eq_false_iff_ne]; unfold newCol right; dsimp only; split <;> omega

/-! ## Sums: new columns -/

/-- For a column of copy `i`, with `i'` copies to its right: length `l0 + l1 * j`, number of cells `c`,
sum `a + b * i + d * i'`. -/
structure Lin where
  l0 : Nat
  l1 : Nat
  c : Nat
  a : Nat
  b : Nat
  d : Nat

structure Lin.Is (p : Lin) (i i' : Nat) (f : Cell → Bool) (l : List Cell) : Prop where
  len : l.length = p.l0 + p.l1 * (i + i' + 1)
  cnt : l.countP f = p.c
  sum : sumAt f 1 l = p.a + p.b * i + p.d * i'

def Lin.add (p q : Lin) : Lin :=
  { l0 := p.l0 + q.l0, l1 := p.l1 + q.l1, c := p.c + q.c, a := p.a + q.a + (p.l0 + p.l1) * q.c
    b := p.b + q.b + p.l1 * q.c, d := p.d + q.d + p.l1 * q.c }

theorem Lin.Is.append {p q : Lin} {i i' : Nat} {f : Cell → Bool} {l l' : List Cell} (h : p.Is i i' f l) (h' : q.Is i i' f l') :
    (p.add q).Is i i' f (l ++ l') where
  len := by rw [List.length_append, h.len, h'.len]; simp only [Lin.add, Nat.add_mul]; omega
  cnt := by rw [List.countP_append, h.cnt, h'.cnt]; rfl
  sum := by
    rw [sumAt_append, h.len, h'.cnt, h.sum, h'.sum]
    simp only [Lin.add]
    grind

def linI (y : Nat) : Item → Lin
  | .c _ _ => ⟨1, 0, 0, 0, 0, 0⟩
  | .R w => ⟨0, w.length, w.countP (fun x => x.2 == y), sumAt (fun x => x.2 == y) 1 w, w.length * w.countP (fun x => x.2 == y), 0⟩
  | .L w => ⟨0, w.length, w.countP (fun x => x.2 == y), sumAt (fun x => x.2 == y) 1 w, 0, w.length * w.countP (fun x => x.2 == y)⟩

def lin (y : Nat) : List Item → Lin
  | [] => ⟨0, 0, 0, 0, 0, 0⟩
  | a :: l => (linI y a).add (lin y l)

/-- the test for column `y` of copy `i` -/
def colT (k i y : Nat) (x : Cell) : Bool := x.2 == k + 4 * i + y

theorem blk_hit {k i y : Nat} {w : List Cell} :
    (w.map (right (k + 4 * i))).countP (colT k i y) = w.countP (fun x => x.2 == y) ∧
    sumAt (colT k i y) 1 (w.map (right (k + 4 * i))) = sumAt (fun x => x.2 == y) 1 w := by
  have e : ∀ x : Cell, colT k i y (right (k + 4 * i) x) = (x.2 == y) := by
    intro x; unfold colT right; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; dsimp only; omega
  constructor
  · rw [List.countP_map]; apply List.countP_congr; intro x _; simp only [Function.comp, e]
  · rw [sumAt_map]; apply sumAt_congr; intro x _; exact e x

theorem countP_none {f : Cell → Bool} {l : List Cell} (h : ∀ x ∈ l, f x = false) : l.countP f = 0 := by
  rw [List.countP_eq_zero]; intro x hx; rw [h x hx]; simp

theorem blk_miss {k i i2 y : Nat} (hy : y < 4) (hi : i2 ≠ i) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    ∀ x ∈ w.map (right (k + 4 * i2)), colT k i y x = false := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  have := hw z hz
  unfold colT right; rw [beq_eq_false_iff_ne]; dsimp only; omega

theorem RR_miss {k i y : Nat} (hy : y < 4) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    ∀ j, j ≤ i → ∀ x ∈ RR k w j, colT k i y x = false := by
  intro j
  induction j with
  | zero => intro _ x hx; cases hx
  | succ j ih => intro hj x hx
                 cases List.mem_append.1 hx with
                 | inl h => exact ih (by omega) x h
                 | inr h => exact blk_miss hy (by omega) hw x h

theorem LL_miss {k i y : Nat} (hy : y < 4) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    ∀ j, j ≤ i → ∀ x ∈ LL k w j, colT k i y x = false := by
  intro j
  induction j with
  | zero => intro _ x hx; cases hx
  | succ j ih => intro hj x hx
                 cases List.mem_append.1 hx with
                 | inr h => exact ih (by omega) x h
                 | inl h => exact blk_miss hy (by omega) hw x h

theorem RR_lin {k i y : Nat} (hy : y < 4) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    ∀ i', (RR k w (i + i' + 1)).countP (colT k i y) = w.countP (fun x => x.2 == y) ∧
      sumAt (colT k i y) 1 (RR k w (i + i' + 1)) = sumAt (fun x => x.2 == y) 1 w + w.length * w.countP (fun x => x.2 == y) * i := by
  intro i'
  induction i' with
  | zero =>
    simp only [RR]
    rw [List.countP_append, sumAt_append, RR_length, blk_hit.1, blk_hit.2, countP_none (RR_miss hy hw i (Nat.le_refl _)),
      sumAt_none _ _ (RR_miss hy hw i (Nat.le_refl _))]
    constructor
    · omega
    · grind
  | succ i' ih =>
    have e : i + (i' + 1) + 1 = (i + i' + 1) + 1 := by omega
    rw [e]; unfold RR
    rw [List.countP_append, sumAt_append, ih.1, ih.2, countP_none (blk_miss hy (by omega) hw), sumAt_none _ _ (blk_miss hy (by omega) hw)]
    constructor <;> simp

theorem LL_lin {k i y : Nat} (hy : y < 4) {w : List Cell} (hw : ∀ x ∈ w, x.2 < 4) :
    ∀ i', (LL k w (i + i' + 1)).countP (colT k i y) = w.countP (fun x => x.2 == y) ∧
      sumAt (colT k i y) 1 (LL k w (i + i' + 1)) = sumAt (fun x => x.2 == y) 1 w + w.length * w.countP (fun x => x.2 == y) * i' := by
  intro i'
  induction i' with
  | zero =>
    simp only [LL]
    rw [List.countP_append, sumAt_append, blk_hit.1, blk_hit.2, countP_none (LL_miss hy hw i (Nat.le_refl _)),
      sumAt_none _ _ (LL_miss hy hw i (Nat.le_refl _))]
    constructor <;> simp
  | succ i' ih =>
    have e : i + (i' + 1) + 1 = (i + i' + 1) + 1 := by omega
    rw [e]; unfold LL
    rw [List.countP_append, sumAt_append, ih.1, ih.2, countP_none (blk_miss hy (by omega) hw), sumAt_none _ _ (blk_miss hy (by omega) hw), List.length_map]
    constructor
    · omega
    · grind

theorem lin_is {m n0 k i i' y : Nat} (hy : y < 4) {l : List Item} (hl : l.all (Item.ok m n0) = true) :
    (lin y l).Is i i' (colT k i y) (expand k (i + i' + 1) l) := by
  induction l with
  | nil => constructor <;> simp [lin, expand, sumAt]
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    apply Lin.Is.append _ (ih hl.2)
    cases a with
    | c r x =>
      have : colT k i y (r, if x < k then x else x + 4 * (i + i' + 1)) = false := by
        unfold colT; rw [beq_eq_false_iff_ne]; dsimp only; split <;> omega
      constructor
      · simp [Item.ex, linI]
      · simp only [Item.ex, linI, List.countP_cons, List.countP_nil, this]; simp
      · simp only [Item.ex, linI, sumAt, this]; simp
    | R w =>
      have ⟨h1, h2⟩ := RR_lin (k := k) (i := i) hy (fun x hx => (ok_w hl.1 x hx).2) i'
      constructor
      · simp [Item.ex, linI, RR_length]
      · simp [Item.ex, linI, h1]
      · simp only [Item.ex, linI]; omega
    | L w =>
      have ⟨h1, h2⟩ := LL_lin (k := k) (i := i) hy (fun x hx => (ok_w hl.1 x hx).2) i'
      constructor
      · simp [Item.ex, linI, LL_length]
      · simp [Item.ex, linI, h1]
      · simp only [Item.ex, linI]; omega

/-! ## Every cell once -/

/-- how often the old cell `x` occurs -/
def oldCount (x : Cell) : List Item → Nat
  | [] => 0
  | .c r y :: l => (if (r, y) = x then 1 else 0) + oldCount x l
  | _ :: l => oldCount x l

/-- how often the cell `x` of the block occurs -/
def newCount (x : Cell) : List Item → Nat
  | [] => 0
  | .R w :: l | .L w :: l => w.count x + newCount x l
  | _ :: l => newCount x l

theorem count_none {x : Cell} {l : List Cell} (h : ∀ y ∈ l, y ≠ x) : l.count x = 0 :=
  List.count_eq_zero.2 fun hx => h x hx rfl

theorem count_blk (d r x : Nat) (w : List Cell) : (w.map (right d)).count (r, x) = if d ≤ x then w.count (r, x - d) else 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.count_cons, ih, right]
    split
    · rename_i hr
      congr 1
      by_cases e : a = (r, x - d)
      · subst e; simp; omega
      · have : ¬ (a.1, a.2 + d) = (r, x) := by
          intro h'; apply e; cases a; simp at h' ⊢; omega
        simp [e, this]
    · have : ¬ (a.1, a.2 + d) = (r, x) := by intro h'; simp at h'; omega
      simp [this]

theorem count_walk {k r x : Nat} {w : List Cell} (hw : ∀ y ∈ w, y.2 < 4) : ∀ j,
    ((RR k w j).count (r, x) = if k ≤ x ∧ x < k + 4 * j then w.count (r, (x - k) % 4) else 0) ∧
    ((LL k w j).count (r, x) = if k ≤ x ∧ x < k + 4 * j then w.count (r, (x - k) % 4) else 0) := by
  intro j
  induction j with
  | zero => simp only [RR, LL]; constructor <;> rw [if_neg (by omega)] <;> rfl
  | succ j ih =>
    have big : ∀ y, 4 ≤ y → w.count (r, y) = 0 := fun y hy =>
      count_none fun z hz e => by have := hw z hz; rw [e] at this; dsimp only at this; omega
    have key : (w.map (right (k + 4 * j))).count (r, x) + (if k ≤ x ∧ x < k + 4 * j then w.count (r, (x - k) % 4) else 0) =
        if k ≤ x ∧ x < k + 4 * (j + 1) then w.count (r, (x - k) % 4) else 0 := by
      rw [count_blk]
      by_cases h1 : k + 4 * j ≤ x
      · rw [if_pos h1, if_neg (by omega)]
        by_cases h2 : x < k + 4 * (j + 1)
        · rw [if_pos (by omega)]
          have : x - (k + 4 * j) = (x - k) % 4 := by omega
          rw [this]; rfl
        · rw [if_neg (by omega), big _ (by omega)]
      · rw [if_neg h1]
        by_cases h2 : k ≤ x
        · rw [if_pos (by omega), if_pos (by omega)]; omega
        · rw [if_neg (by omega), if_neg (by omega)]
    simp only [RR, LL, List.count_append, ih.1, ih.2]
    exact ⟨by rw [Nat.add_comm]; exact key, key⟩

theorem count_expand {m n0 k j r x : Nat} {l : List Item} (hl : l.all (Item.ok m n0) = true) :
    (expand k j l).count (r, x) = if x < k then oldCount (r, x) l else if x < k + 4 * j then newCount (r, (x - k) % 4) l
      else oldCount (r, x - 4 * j) l := by
  induction l with
  | nil => simp [expand, oldCount, newCount]
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    simp only [expand, List.count_append]
    rw [ih hl.2]
    cases a with
    | c r' y =>
      simp only [Item.ex, oldCount, newCount, List.count_cons, List.count_nil, Prod.mk.injEq, beq_iff_eq]
      by_cases h1 : x < k
      · simp only [if_pos h1]
        congr 1
        by_cases h2 : r' = r ∧ y = x
        · rw [if_pos h2, if_pos]; exact ⟨h2.1, by rw [if_pos (by omega)]; exact h2.2⟩
        · rw [if_neg h2, if_neg]; rintro ⟨h3, h4⟩; apply h2; refine ⟨h3, ?_⟩; split at h4 <;> omega
      · by_cases h5 : x < k + 4 * j
        · simp only [if_neg h1, if_pos h5]
          rw [if_neg]; · omega
          rintro ⟨h3, h4⟩; split at h4 <;> omega
        · simp only [if_neg h1, if_neg h5]
          congr 1
          by_cases h2 : r' = r ∧ y = x - 4 * j
          · rw [if_pos h2, if_pos]; exact ⟨h2.1, by rw [if_neg (by omega)]; omega⟩
          · rw [if_neg h2, if_neg]; rintro ⟨h3, h4⟩; apply h2; refine ⟨h3, ?_⟩; split at h4 <;> omega
    | R w =>
      simp only [Item.ex, oldCount, newCount, (count_walk (k := k) (r := r) (x := x) (fun y hy => (ok_w hl.1 y hy).2) j).1]
      by_cases h1 : x < k
      · rw [if_neg (by omega), if_pos h1, if_pos h1]; omega
      · by_cases h5 : x < k + 4 * j
        · rw [if_pos (by omega), if_neg h1, if_pos h5, if_neg h1, if_pos h5]
        · rw [if_neg (by omega), if_neg h1, if_neg h5, if_neg h1, if_neg h5]; omega
    | L w =>
      simp only [Item.ex, oldCount, newCount, (count_walk (k := k) (r := r) (x := x) (fun y hy => (ok_w hl.1 y hy).2) j).2]
      by_cases h1 : x < k
      · rw [if_neg (by omega), if_pos h1, if_pos h1]; omega
      · by_cases h5 : x < k + 4 * j
        · rw [if_pos (by omega), if_neg h1, if_pos h5, if_neg h1, if_pos h5]
        · rw [if_neg (by omega), if_neg h1, if_neg h5, if_neg h1, if_neg h5]; omega

theorem oldCount_out {m n0 : Nat} {r x : Nat} {l : List Item} (hl : l.all (Item.ok m n0) = true) (h : ¬ (r < m ∧ x < n0)) :
    oldCount (r, x) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    cases a with
    | c r' y =>
      have h1 := hl.1
      simp only [Item.ok, Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [oldCount, ih hl.2]
      rw [if_neg]; intro e; injection e; omega
    | R w => exact ih hl.2
    | L w => exact ih hl.2

theorem newCount_out {m n0 : Nat} {r x : Nat} {l : List Item} (hl : l.all (Item.ok m n0) = true) (h : ¬ r < m) :
    newCount (r, x) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    have hw : ∀ w : List Cell, (w.all fun x => decide (x.1 < m) && decide (x.2 < 4)) = true → w.count (r, x) = 0 := by
      intro w hw; apply count_none; intro z hz e; have := (ok_w hw z hz).1; rw [e] at this; exact h this
    cases a with
    | c r' y => exact ih hl.2
    | R w => simp only [newCount, ih hl.2, hw w hl.1]
    | L w => simp only [newCount, ih hl.2, hw w hl.1]

/-! ## Moves -/

/-- first cell of an item: `true` and the cell, if it does not move with `j`; `false` and the cell for `j = 0` if it moves
by `4 * j` -/
def Item.ent (k : Nat) : Item → Option (Bool × Cell)
  | .c r x => some (decide (x < k), (r, x))
  | .R w => w.head?.map fun x => (true, (x.1, x.2 + k))
  | .L w => w.head?.map fun x => (false, (x.1, x.2 + k - 4))

/-- last cell of an item -/
def Item.exi (k : Nat) : Item → Option (Bool × Cell)
  | .c r x => some (decide (x < k), (r, x))
  | .R w => w.getLast?.map fun x => (false, (x.1, x.2 + k - 4))
  | .L w => w.getLast?.map fun x => (true, (x.1, x.2 + k))

/-- the place on the board with `j` copies -/
def real (j : Nat) (x : Bool × Cell) : Cell := if x.1 then x.2 else (x.2.1, x.2.2 + 4 * j)

def movesB : List Cell → Bool
  | a :: b :: p => decide (Knight a b) && movesB (b :: p)
  | _ => true

theorem movesB_iff (p : List Cell) : movesB p = true ↔ Moves p := by
  induction p with
  | nil => simp [movesB, Moves]
  | cons a p ih =>
    cases p with
    | nil => simp [movesB, Moves]
    | cons b p => simp only [movesB, Moves, Bool.and_eq_true, decide_eq_true_eq, ih]

def optB (a b : Option Cell) (d d' : Nat) : Bool := match a, b with
  | some x, some y => decide (Knight (x.1, x.2 + d) (y.1, y.2 + d'))
  | _, _ => false

/-- the moves inside the walks -/
def Item.inner : Item → Bool
  | .c _ _ => true
  | .R w => movesB w && optB w.getLast? w.head? 0 4
  | .L w => movesB w && optB w.getLast? w.head? 4 0

def link (k : Nat) (a b : Item) : Bool := match a.exi k, b.ent k with
  | some (f, x), some (f', y) => f == f' && decide (Knight x y)
  | _, _ => false

def linksB (k : Nat) : List Item → Bool
  | a :: b :: l => a.inner && link k a b && linksB k (b :: l)
  | [a] => a.inner
  | [] => true

theorem knight_right {a b : Cell} (d : Nat) (h : Knight a b) : Knight (right d a) (right d b) := by
  unfold Knight at *; simp only [right]; omega

theorem optB_spec {a b : Option Cell} {d d' : Nat} (h : optB a b d d' = true) :
    ∃ x y, a = some x ∧ b = some y ∧ Knight (x.1, x.2 + d) (y.1, y.2 + d') := by
  unfold optB at h
  split at h
  · rename_i x y; exact ⟨x, y, rfl, rfl, by simpa using h⟩
  · cases h

theorem walk_moves {k : Nat} (hk : 4 ≤ k) {a : Item} (h : a.inner = true) : ∀ j, Moves (a.ex k (j + 1)) ∧
    (a.ex k (j + 1)).head? = (a.ent k).map (real (j + 1)) ∧ (a.ex k (j + 1)).getLast? = (a.exi k).map (real (j + 1)) := by
  cases a with
  | c r x =>
    intro j
    refine ⟨trivial, ?_, ?_⟩ <;> simp only [Item.ex, Item.ent, Item.exi, List.head?_cons, List.getLast?_singleton, Option.map_some, real] <;>
    · by_cases h : x < k <;> simp [h]
  | R w =>
    simp only [Item.inner, Bool.and_eq_true] at h
    obtain ⟨hm, hl⟩ := h
    obtain ⟨x, y, hx, hy, hK⟩ := optB_spec hl
    have hm := (movesB_iff w).1 hm
    intro j
    have hlast : (RR k w (j + 1)).getLast? = some (right (k + 4 * j) x) := by
      simp only [RR, List.getLast?_append, List.getLast?_map, hx]; rfl
    have hhead : (RR k w (j + 1)).head? = some (right k y) := by
      clear hlast
      induction j with
      | zero => simp [RR, List.head?_map, hy]
      | succ j ih => unfold RR; rw [List.head?_append, ih]; rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [Item.ex]
      clear hlast hhead
      induction j with
      | zero => simp only [RR, List.nil_append]; exact moves_map (fun _ _ => knight_right _) hm
      | succ j ih =>
        unfold RR
        rw [moves_append]
        refine ⟨ih, moves_map (fun _ _ => knight_right _) hm, ?_⟩
        intro u hu v hv
        simp only [RR, List.getLast?_append, List.getLast?_map, hx] at hu
        simp only [List.head?_map, hy] at hv
        cases hu; cases hv
        unfold Knight at *; simp only [right]; dsimp only at hK; omega
    · simp only [Item.ex, hhead, Item.ent, hy, Option.map_some, real, right]; simp
    · simp only [Item.ex, hlast, Item.exi, hx, Option.map_some, real, right]; simp; omega
  | L w =>
    simp only [Item.inner, Bool.and_eq_true] at h
    obtain ⟨hm, hl⟩ := h
    obtain ⟨x, y, hx, hy, hK⟩ := optB_spec hl
    have hm := (movesB_iff w).1 hm
    intro j
    have hhead : (LL k w (j + 1)).head? = some (right (k + 4 * j) y) := by
      simp only [LL, List.head?_append, List.head?_map, hy]; rfl
    have hlast : (LL k w (j + 1)).getLast? = some (right k x) := by
      clear hhead
      induction j with
      | zero => simp [LL, List.getLast?_map, hx]
      | succ j ih => unfold LL; rw [List.getLast?_append, ih]; rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [Item.ex]
      clear hlast hhead
      induction j with
      | zero => simp only [LL, List.append_nil]; exact moves_map (fun _ _ => knight_right _) hm
      | succ j ih =>
        unfold LL
        rw [moves_append]
        refine ⟨moves_map (fun _ _ => knight_right _) hm, ih, ?_⟩
        intro u hu v hv
        simp only [LL, List.head?_append, List.head?_map, hy] at hv
        simp only [List.getLast?_map, hx] at hu
        cases hu; cases hv
        unfold Knight at *; simp only [right]; dsimp only at hK; omega
    · simp only [Item.ex, hhead, Item.ent, hy, Option.map_some, real, right]; simp; omega
    · simp only [Item.ex, hlast, Item.exi, hx, Option.map_some, real, right]; simp

theorem ex_ne_nil {k : Nat} {a : Item} (h : a.inner = true) (_j : Nat) : ∃ x, a.ent k = some x := by
  cases a with
  | c r x => exact ⟨_, rfl⟩
  | R w => simp only [Item.inner, Bool.and_eq_true] at h
           obtain ⟨x, y, hx, hy, _⟩ := optB_spec h.2
           exact ⟨_, by simp only [Item.ent, hy, Option.map_some]; rfl⟩
  | L w => simp only [Item.inner, Bool.and_eq_true] at h
           obtain ⟨x, y, hx, hy, _⟩ := optB_spec h.2
           exact ⟨_, by simp only [Item.ent, hy, Option.map_some]; rfl⟩

theorem expand_moves {k : Nat} (hk : 4 ≤ k) (j : Nat) : ∀ l : List Item, linksB k l = true → Moves (expand k (j + 1) l) := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons a l ih =>
    intro h
    cases l with
    | nil => have := (walk_moves hk h j).1; simpa [expand] using this
    | cons b l =>
      simp only [linksB, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hb : b.inner = true := by
        cases l with
        | nil => exact h3
        | cons c l => simp only [linksB, Bool.and_eq_true] at h3; exact h3.1.1
      have e : expand k (j + 1) (a :: b :: l) = a.ex k (j + 1) ++ expand k (j + 1) (b :: l) := rfl
      rw [e, moves_append]
      refine ⟨(walk_moves hk h1 j).1, ih h3, ?_⟩
      intro u hu v hv
      rw [(walk_moves hk h1 j).2.2] at hu
      have : (expand k (j + 1) (b :: l)).head? = (b.ent k).map (real (j + 1)) := by
        obtain ⟨x, hx⟩ := ex_ne_nil (k := k) hb j
        have := (walk_moves hk hb j).2.1
        simp only [expand]; rw [List.head?_append, this, hx]; rfl
      rw [this] at hv
      unfold link at h2
      split at h2
      · rename_i f x f' y e1 e2
        rw [e1] at hu; rw [e2] at hv
        cases hu; cases hv
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        obtain ⟨rfl, hK⟩ := h2
        unfold real
        cases f
        · unfold Knight at *; simp; omega
        · simpa using hK
      · cases h2

/-- the path without copies -/
def olds : List Item → List Cell
  | [] => []
  | .c r x :: l => (r, x) :: olds l
  | _ :: l => olds l

theorem expand_zero (k : Nat) (l : List Item) : expand k 0 l = olds l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | c r x => simp only [expand, Item.ex, olds, ih]; simp
    | R w => simp only [expand, Item.ex, olds, ih, RR]; rfl
    | L w => simp only [expand, Item.ex, olds, ih, LL]; rfl

theorem moves_all {k : Nat} (hk : 4 ≤ k) {l : List Item} (h0 : movesB (olds l) = true) (h1 : linksB k l = true) :
    ∀ j, Moves (expand k j l) := by
  intro j
  cases j with
  | zero => rw [expand_zero]; exact (movesB_iff _).1 h0
  | succ j => exact expand_moves hk j l h1

/-! ## The checks -/

def allB (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f

theorem allB_spec {n : Nat} {f : Nat → Bool} (h : allB n f = true) {i : Nat} (hi : i < n) : f i = true :=
  List.all_eq_true.1 h i (List.mem_range.2 hi)

def rowP (r : Nat) (l : List Item) : Poly := poly (fun x => x.1 == r) (fun x => x.1 == r) l
def colP (x : Nat) (l : List Item) : Poly := poly (fun y => y.2 == x) (fun _ => false) l

/-- Is the path a magic tour on `m` rows and `n0 + 4 * j` columns, for every `j`? -/
def tourB (m n0 k : Nat) (l : List Item) : Bool :=
  decide (4 ≤ k) && decide (k ≤ n0) && decide (0 < m) && l.all (Item.ok m n0) &&
  allB m (fun r => allB n0 fun x => oldCount (r, x) l == 1) && allB m (fun r => allB 4 fun y => newCount (r, y) l == 1) &&
  movesB (olds l) && linksB k l &&
  allB m (fun r => let p := rowP r l; p.l0 == m * n0 && p.l1 == 4 * m && p.c0 == n0 && p.c1 == 4 && p.a0 == n0 * (m * n0 + 1) &&
    p.a1 == p.z + 8 * (m * n0) + 4 && p.a2 == 16 * m) &&
  allB n0 (fun x => let p := colP x l; p.c0 == m && p.c1 == 0 && p.a0 == m * (m * n0 + 1) && p.a1 == p.z + 4 * (m * m) && p.a2 == 0) &&
  allB 4 (fun y => let p := lin y l; p.c == m && 2 * p.a == m * (m * n0 + 1) + 4 * (m * m) && 2 * p.b == 4 * (m * m) && 2 * p.d == 4 * (m * m))

/-- Are the two paths a balanced strip with `m` rows and `n0 + 4 * j` columns, for every `j`? -/
def stripB (m n0 k : Nat) (a b : List Item) : Bool :=
  decide (4 ≤ k) && decide (k ≤ n0) && decide (0 < m) && a.all (Item.ok m n0) && b.all (Item.ok m n0) &&
  allB m (fun r => allB n0 fun x => oldCount (r, x) a + oldCount (r, x) b == 1) &&
  allB m (fun r => allB 4 fun y => newCount (r, y) a + newCount (r, y) b == 1) &&
  movesB (olds a) && linksB k a && movesB (olds b) && linksB k b &&
  allB m (fun r => let p := rowP r a; let q := rowP r b
    2 * p.l0 == m * n0 && p.l1 == 2 * m && 2 * q.l0 == m * n0 && q.l1 == 2 * m &&
    2 * p.c0 == n0 && p.c1 == 2 && 2 * q.c0 == n0 && q.c1 == 2 && p.a0 == q.a0 && p.a1 + q.z == q.a1 + p.z && p.a2 == q.a2) &&
  allB n0 (fun x => let p := colP x a; let q := colP x b
    2 * p.c0 == m && p.c1 == 0 && 2 * q.c0 == m && q.c1 == 0 && p.a0 == q.a0 && p.a1 + q.z == q.a1 + p.z && p.a2 == q.a2) &&
  allB 4 (fun y => let p := lin y a; let q := lin y b
    2 * p.c == m && 2 * q.c == m && p.a == q.a && p.b == q.b && p.d == q.d)

theorem poly_len {m n0 k j r : Nat} {l : List Item} (hl : l.all (Item.ok m n0) = true) :
    (expand k j l).length = (rowP r l).l0 + (rowP r l).l1 * j := (poly_is (same_row k j r) hl).len

/-- every column of the longer board is an old one or a new one -/
theorem col_cases {k n0 j c : Nat} (hk : k ≤ n0) (hc : c < n0 + 4 * j) :
    (∃ x, x < n0 ∧ c = newCol k j x) ∨ ∃ i i' y, y < 4 ∧ i + i' + 1 = j ∧ c = k + 4 * i + y := by
  unfold newCol
  by_cases h1 : c < k
  · exact .inl ⟨c, by omega, by rw [if_pos h1]⟩
  · by_cases h2 : c < k + 4 * j
    · exact .inr ⟨(c - k) / 4, j - 1 - (c - k) / 4, (c - k) % 4, by omega, by omega, by omega⟩
    · exact .inl ⟨c - 4 * j, by omega, by rw [if_neg (by omega)]; omega⟩

theorem colT_eq (k i y : Nat) : (fun x : Cell => x.2 == k + 4 * i + y) = colT k i y := rfl

theorem tourB_sound {m n0 k : Nat} {l : List Item} (h : tourB m n0 k l = true) (j : Nat) : Good m (n0 + 4 * j) (expand k j l) := by
  simp only [tourB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hkn⟩, hm⟩, hl⟩, ho⟩, hn⟩, hm0⟩, hm1⟩, hr⟩, hc⟩, hnc⟩ := h
  have hlen : (expand k j l).length = m * (n0 + 4 * j) := by
    have h0 := allB_spec hr hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [poly_len (r := 0) hl, h0.1.1.1.1.1.1, h0.1.1.1.1.1.2, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m 4]
  refine ⟨⟨?_, moves_all hk hm0 hm1 j⟩, hlen, ?_, ?_, ?_, ?_⟩
  · intro r c
    rw [count_expand hl]
    by_cases hr : r < m
    · have h1 : ∀ x, x < n0 → oldCount (r, x) l = 1 := fun x hx => by simpa using allB_spec (allB_spec ho hr) hx
      have h2 : ∀ x, x < 4 → newCount (r, x) l = 1 := fun x hx => by simpa using allB_spec (allB_spec hn hr) hx
      by_cases c1 : c < k
      · rw [if_pos c1, if_pos (by omega), h1 _ (by omega)]
      · by_cases c2 : c < k + 4 * j
        · rw [if_neg c1, if_pos c2, if_pos (by omega), h2 _ (by omega)]
        · rw [if_neg c1, if_neg c2]
          by_cases c3 : c < n0 + 4 * j
          · rw [if_pos ⟨hr, c3⟩, h1 _ (by omega)]
          · rw [if_neg (by omega), oldCount_out hl (by omega)]
    · have o : ∀ x, oldCount (r, x) l = 0 := fun x => oldCount_out hl (by omega)
      have o' : ∀ x, newCount (r, x) l = 0 := fun x => newCount_out hl hr
      simp [o, o', hr]
  · intro r hr'
    have h0 := allB_spec hr hr'
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [(poly_is (same_row k j r) hl).cnt]
    have e1 : (rowP r l).c0 = n0 := h0.1.1.1.1.2
    have e2 : (rowP r l).c1 = 4 := h0.1.1.1.2
    unfold rowP at e1 e2; rw [e1, e2]
  · intro c hc'
    rcases col_cases hkn hc' with ⟨x, hx, rfl⟩ | ⟨i, i', y, hy, rfl, rfl⟩
    · have h0 := allB_spec hc hx
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rw [(poly_is (same_col k j x) hl).cnt]
      have e1 : (colP x l).c0 = m := h0.1.1.1.1
      have e2 : (colP x l).c1 = 0 := h0.1.1.1.2
      unfold colP at e1 e2; rw [e1, e2]; omega
    · have h0 := allB_spec hnc hy
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rw [colT_eq, (lin_is hy hl).cnt, h0.1.1.1]
  · intro r hr'
    have h0 := allB_spec hr hr'
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    have h1 := (poly_is (same_row k j r) hl).sum
    have e1 : (rowP r l).a0 = _ := h0.1.1.2
    have e2 : (rowP r l).a1 = _ := h0.1.2
    have e3 : (rowP r l).a2 = _ := h0.2
    unfold rowP at e1 e2 e3; rw [e1, e2, e3] at h1
    unfold rowSum
    grind
  · intro c hc'
    unfold colSum
    rcases col_cases hkn hc' with ⟨x, hx, rfl⟩ | ⟨i, i', y, hy, rfl, rfl⟩
    · have h0 := allB_spec hc hx
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      have h1 := (poly_is (same_col k j x) hl).sum
      have e1 : (colP x l).a0 = _ := h0.1.1.2
      have e2 : (colP x l).a1 = _ := h0.1.2
      have e3 : (colP x l).a2 = _ := h0.2
      unfold colP at e1 e2 e3; rw [e1, e2, e3] at h1
      grind
    · have h0 := allB_spec hnc hy
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rw [colT_eq, (lin_is hy hl).sum]
      have e1 := h0.1.1.2
      have e2 := h0.1.2
      have e3 := h0.2
      grind

theorem stripB_sound {m n0 k : Nat} {a b : List Item} (h : stripB m n0 k a b = true) (j : Nat) :
    Strip m (n0 + 4 * j) (expand k j a) (expand k j b) := by
  simp only [stripB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hkn⟩, hm⟩, ha⟩, hb⟩, ho⟩, hn⟩, hma0⟩, hma1⟩, hmb0⟩, hmb1⟩, hr⟩, hc⟩, hnc⟩ := h
  have rowF : ∀ r, r < m → _ := fun r hr' => by
    have h0 := allB_spec hr hr'
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact h0
  have colF : ∀ x, x < n0 → _ := fun r hr' => by
    have h0 := allB_spec hc hr'
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact h0
  have newF : ∀ y, y < 4 → _ := fun r hr' => by
    have h0 := allB_spec hnc hr'
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact h0
  refine ⟨?_, moves_all hk hma0 hma1 j, moves_all hk hmb0 hmb1 j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c
    rw [count_expand ha, count_expand hb]
    by_cases hr : r < m
    · have h1 : ∀ x, x < n0 → oldCount (r, x) a + oldCount (r, x) b = 1 := fun x hx => by simpa using allB_spec (allB_spec ho hr) hx
      have h2 : ∀ x, x < 4 → newCount (r, x) a + newCount (r, x) b = 1 := fun x hx => by simpa using allB_spec (allB_spec hn hr) hx
      by_cases c1 : c < k
      · rw [if_pos c1, if_pos c1, if_pos (by omega), h1 _ (by omega)]
      · by_cases c2 : c < k + 4 * j
        · rw [if_neg c1, if_pos c2, if_neg c1, if_pos c2, if_pos (by omega), h2 _ (by omega)]
        · rw [if_neg c1, if_neg c2, if_neg c1, if_neg c2]
          by_cases c3 : c < n0 + 4 * j
          · rw [if_pos ⟨hr, c3⟩, h1 _ (by omega)]
          · rw [if_neg (by omega), oldCount_out ha (by omega), oldCount_out hb (by omega)]
    · have o : ∀ x, oldCount (r, x) a = 0 := fun x => oldCount_out ha (by omega)
      have o' : ∀ x, newCount (r, x) a = 0 := fun x => newCount_out ha hr
      have u : ∀ x, oldCount (r, x) b = 0 := fun x => oldCount_out hb (by omega)
      have u' : ∀ x, newCount (r, x) b = 0 := fun x => newCount_out hb hr
      simp [o, o', u, u', hr]
  · have ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := rowF 0 hm
    rw [poly_len (r := 0) ha, e2]; grind
  · have ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, e1⟩, e2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := rowF 0 hm
    rw [poly_len (r := 0) hb, e2]; grind
  · intro r hr'
    have ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, e1⟩, e2⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := rowF r hr'
    rw [(poly_is (same_row k j r) ha).cnt]; unfold rowP at e1 e2; rw [e2]; omega
  · intro r hr'
    have ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, e1⟩, e2⟩, _⟩, _⟩, _⟩ := rowF r hr'
    rw [(poly_is (same_row k j r) hb).cnt]; unfold rowP at e1 e2; rw [e2]; omega
  · intro c hc'
    rcases col_cases hkn hc' with ⟨x, hx, rfl⟩ | ⟨i, i', y, hy, rfl, rfl⟩
    · have ⟨⟨⟨⟨⟨⟨e1, e2⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := colF x hx
      rw [(poly_is (same_col k j x) ha).cnt]; unfold colP at e1 e2; rw [e2]; omega
    · have ⟨⟨⟨⟨e1, _⟩, _⟩, _⟩, _⟩ := newF y hy
      rw [colT_eq, (lin_is hy ha).cnt]; exact e1
  · intro c hc'
    rcases col_cases hkn hc' with ⟨x, hx, rfl⟩ | ⟨i, i', y, hy, rfl, rfl⟩
    · have ⟨⟨⟨⟨⟨⟨_, _⟩, e1⟩, e2⟩, _⟩, _⟩, _⟩ := colF x hx
      rw [(poly_is (same_col k j x) hb).cnt]; unfold colP at e1 e2; rw [e2]; omega
    · have ⟨⟨⟨⟨_, e1⟩, _⟩, _⟩, _⟩ := newF y hy
      rw [colT_eq, (lin_is hy hb).cnt]; exact e1
  · intro r hr'
    have ⟨⟨⟨_, e1⟩, e2⟩, e3⟩ := rowF r hr'
    have h1 := (poly_is (same_row k j r) ha).sum
    have h2 := (poly_is (same_row k j r) hb).sum
    unfold rowP at e1 e2 e3; rw [e1, e3] at h1
    unfold rowSum
    have := congrArg (· * j) e2
    simp only [Nat.add_mul] at this
    omega
  · intro c hc'
    unfold colSum
    rcases col_cases hkn hc' with ⟨x, hx, rfl⟩ | ⟨i, i', y, hy, rfl, rfl⟩
    · have ⟨⟨⟨_, e1⟩, e2⟩, e3⟩ := colF x hx
      have h1 := (poly_is (same_col k j x) ha).sum
      have h2 := (poly_is (same_col k j x) hb).sum
      unfold colP at e1 e2 e3; rw [e1, e3] at h1
      have := congrArg (· * j) e2
      simp only [Nat.add_mul] at this
      omega
    · have ⟨⟨⟨_, e1⟩, e2⟩, e3⟩ := newF y hy
      rw [colT_eq, (lin_is hy ha).sum, (lin_is hy hb).sum, e1, e2, e3]

end MagicKnight
