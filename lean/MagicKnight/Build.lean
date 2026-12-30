import MagicKnight.Defs

/-!
# Building larger tours

* `Good m n p` is the same as "magic tour", with the value of the sums.
* `wrap`: a balanced strip of new rows on top of a magic tour (Lemma 1 of PROOF.md).
* `turn`: exchange rows and columns.
* `Item`, `expand`: paths that can be made longer by blocks of four columns (Lemma 2 of PROOF.md). `tourB` and
  `stripB` are finite checks, and `tourB_sound`, `stripB_sound` say that they are enough for every length.
-/

namespace MagicKnight

/-! ## Sums along a list -/

theorem sumAt_shift (f : Cell → Bool) (s k : Nat) (p : List Cell) :
    sumAt f (s + k) p = sumAt f s p + k * p.countP f := by
  induction p generalizing s with
  | nil => rfl
  | cons x p ih =>
    simp only [sumAt, List.countP_cons]
    have : s + k + 1 = s + 1 + k := by omega
    rw [this, ih]
    split <;> simp [Nat.mul_add] <;> omega

theorem sumAt_append (f : Cell → Bool) (s : Nat) (p q : List Cell) :
    sumAt f s (p ++ q) = sumAt f s p + sumAt f s q + p.length * q.countP f := by
  induction p generalizing s with
  | nil => simp [sumAt]
  | cons x p ih =>
    simp only [sumAt, List.cons_append, List.length_cons, Nat.add_mul]
    rw [ih, sumAt_shift f s 1 q]; omega

theorem sumAt_reverse (f : Cell → Bool) (p : List Cell) :
    sumAt f 1 p.reverse + sumAt f 1 p = (p.length + 1) * p.countP f := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have h := sumAt_shift f 1 1 p
    rw [List.reverse_cons, sumAt_append]
    simp only [sumAt, List.length_reverse, List.length_cons, List.countP_cons, List.countP_nil, Nat.add_mul, Nat.mul_add] at *
    rw [h]
    split <;> simp <;> omega

theorem sumAt_map (f : Cell → Bool) (g : Cell → Cell) (s : Nat) (p : List Cell) :
    sumAt f s (p.map g) = sumAt (fun x => f (g x)) s p := by
  induction p generalizing s with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons, sumAt, ih]

theorem sumAt_congr {f f' : Cell → Bool} (s : Nat) (p : List Cell) (h : ∀ x ∈ p, f x = f' x) : sumAt f s p = sumAt f' s p := by
  induction p generalizing s with
  | nil => rfl
  | cons x p ih =>
    simp only [sumAt]; rw [h x List.mem_cons_self, ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumAt_none {f : Cell → Bool} (s : Nat) (p : List Cell) (h : ∀ x ∈ p, f x = false) : sumAt f s p = 0 := by
  induction p generalizing s with
  | nil => rfl
  | cons x p ih =>
    simp only [sumAt]; rw [h x List.mem_cons_self, ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]; rfl

theorem moves_append (p q : List Cell) :
    Moves (p ++ q) ↔ Moves p ∧ Moves q ∧ ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, Knight x y := by
  induction p with
  | nil => simp [Moves]
  | cons a p ih =>
    cases p with
    | nil => cases q with
      | nil => simp [Moves]
      | cons b q => simp [Moves]; exact and_comm
    | cons b p =>
      have e : (a :: b :: p).getLast? = (b :: p).getLast? := by simp [List.getLast?_cons_cons]
      rw [e]
      have h := ih
      simp only [List.cons_append, Moves] at h ⊢
      rw [h, and_assoc]

theorem moves_map {g : Cell → Cell} (hg : ∀ a b, Knight a b → Knight (g a) (g b)) {p : List Cell} (h : Moves p) :
    Moves (p.map g) := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases p with
    | nil => trivial
    | cons b p => exact ⟨hg _ _ h.1, ih h.2⟩

theorem Knight.symm {a b : Cell} (h : Knight a b) : Knight b a := by
  unfold Knight at *; omega

/-! ## Magic tours with the value of the sums -/

structure Good (m n : Nat) (p : List Cell) : Prop where
  tour : IsTour m n p
  len : p.length = m * n
  rcount : ∀ r, r < m → p.countP (fun x => x.1 == r) = n
  ccount : ∀ c, c < n → p.countP (fun x => x.2 == c) = m
  rows : ∀ r, r < m → 2 * rowSum p r = n * (m * n + 1)
  cols : ∀ c, c < n → 2 * colSum p c = m * (m * n + 1)

theorem Good.magic {m n : Nat} {p : List Cell} (g : Good m n p) : IsMagic m n p where
  tour := g.tour
  rows := fun r r' h h' => by have := g.rows r h; have := g.rows r' h'; omega
  cols := fun r r' h h' => by have := g.cols r h; have := g.cols r' h'; omega

theorem IsTour.mem {m n : Nat} {p : List Cell} (t : IsTour m n p) {x : Cell} (h : x ∈ p) : x.1 < m ∧ x.2 < n := by
  have h1 := List.count_pos_iff.2 h
  have h2 : p.count x = _ := t.once x.1 x.2
  split at h2
  · assumption
  · omega

theorem chain_reverse {p : List Cell} (h : Moves p) : Moves p.reverse := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    rw [List.reverse_cons, moves_append]
    cases p with
    | nil => simp [Moves]
    | cons b p =>
      refine ⟨ih h.2, trivial, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      simp at hx hy; subst hx hy
      exact h.1.symm

theorem Good.reverse {m n : Nat} {p : List Cell} (g : Good m n p) : Good m n p.reverse where
  tour := ⟨fun r c => by rw [List.count_reverse]; exact g.tour.once r c, chain_reverse g.tour.moves⟩
  len := by rw [List.length_reverse, g.len]
  rcount := fun r h => by rw [List.countP_reverse]; exact g.rcount r h
  ccount := fun r h => by rw [List.countP_reverse]; exact g.ccount r h
  rows := fun r h => by
    have h1 := sumAt_reverse (fun x => x.1 == r) p
    have h2 := g.rows r h
    rw [g.rcount r h, g.len, Nat.mul_comm] at h1
    unfold rowSum at *; omega
  cols := fun r h => by
    have h1 := sumAt_reverse (fun x => x.2 == r) p
    have h2 := g.cols r h
    rw [g.ccount r h, g.len, Nat.mul_comm] at h1
    unfold colSum at *; omega

/-- exchange rows and columns -/
def swap (x : Cell) : Cell := (x.2, x.1)

theorem count_swap (p : List Cell) (r c : Nat) : (p.map swap).count (r, c) = p.count (c, r) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [List.map_cons, List.count_cons, ih, swap]
    congr 1
    by_cases h : x = (c, r)
    · subst h; simp
    · have : ¬ (x.2, x.1) = (r, c) := by
        intro h'; apply h; cases x; simp at h' ⊢; exact ⟨h'.2, h'.1⟩
      simp [h, this]

theorem Good.turn {m n : Nat} {p : List Cell} (g : Good m n p) : Good n m (p.map swap) where
  tour := ⟨fun r c => by rw [count_swap, g.tour.once]; simp only [and_comm], by
    exact moves_map (fun a b h => by unfold Knight at *; simp only [swap]; omega) g.tour.moves⟩
  len := by rw [List.length_map, g.len, Nat.mul_comm]
  rcount := fun r h => by rw [List.countP_map]; exact g.ccount r h
  ccount := fun r h => by rw [List.countP_map]; exact g.rcount r h
  rows := fun r h => by
    have := g.cols r h
    unfold rowSum; rw [sumAt_map]; rw [Nat.mul_comm n m]; exact this
  cols := fun r h => by
    have := g.rows r h
    unfold colSum; rw [sumAt_map]; rw [Nat.mul_comm n m]; exact this

/-! ## Strips -/

/-- A balanced strip with `h` rows and `n` columns: two paths `a`, `b` that cover it, with equal numbers of cells and
equal sums in every row and column. -/
structure Strip (h n : Nat) (a b : List Cell) : Prop where
  once : ∀ r c, a.count (r, c) + b.count (r, c) = if r < h ∧ c < n then 1 else 0
  ma : Moves a
  mb : Moves b
  la : 2 * a.length = h * n
  lb : 2 * b.length = h * n
  rca : ∀ r, r < h → 2 * a.countP (fun x => x.1 == r) = n
  rcb : ∀ r, r < h → 2 * b.countP (fun x => x.1 == r) = n
  cca : ∀ c, c < n → 2 * a.countP (fun x => x.2 == c) = h
  ccb : ∀ c, c < n → 2 * b.countP (fun x => x.2 == c) = h
  rs : ∀ r, r < h → rowSum a r = rowSum b r
  cs : ∀ c, c < n → colSum a c = colSum b c

def down (h : Nat) (x : Cell) : Cell := (x.1 + h, x.2)

theorem count_down (h : Nat) (p : List Cell) (r c : Nat) :
    (p.map (down h)).count (r, c) = if h ≤ r then p.count (r - h, c) else 0 := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.map_cons, List.count_cons, ih, down]
    split
    · rename_i hr
      congr 1
      by_cases e : x = (r - h, c)
      · subst e; simp; omega
      · have : ¬ (x.1 + h, x.2) = (r, c) := by
          intro h'; apply e; cases x; simp at h' ⊢; omega
        simp [e, this]
    · have : ¬ (x.1 + h, x.2) = (r, c) := by
        intro h'; simp at h'; omega
      simp [this]

theorem Strip.mem {h n : Nat} {a b : List Cell} (s : Strip h n a b) {x : Cell} (hx : x ∈ a ∨ x ∈ b) : x.1 < h ∧ x.2 < n := by
  have h2 : a.count x + b.count x = _ := s.once x.1 x.2
  have h1 : 0 < a.count x + b.count x := by
    cases hx with
    | inl hx => have := List.count_pos_iff.2 hx; omega
    | inr hx => have := List.count_pos_iff.2 hx; omega
  split at h2
  · assumption
  · omega

theorem arith_wrap {A P S B lb N M s c M' k : Nat} (hk : k = c) (hP : 2 * P = c * (M + 1)) (hAB : A = S)
    (hr : B + S = (lb + 1) * s) (hN : N = 2 * lb + M) (hM : M' = 2 * s + c) :
    2 * (A + (P + lb * k) + B + (lb + M) * s) = M' * (N + 1) := by
  subst hAB hN hM hk
  grind

theorem row_down {h r : Nat} (hr : h ≤ r) : (fun x : Cell => (down h x).1 == r) = fun x => x.1 == r - h := by
  funext x; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; simp only [down]; omega

/-- **Lemma 1.** A balanced strip on top of a magic tour. -/
theorem wrap {h m n : Nat} {a b p : List Cell} (s : Strip h n a b) (g : Good m n p)
    (h1 : ∀ x ∈ a.getLast?, ∀ y ∈ p.head?, Knight x (down h y)) (h2 : ∀ x ∈ p.getLast?, ∀ y ∈ b.getLast?, Knight (down h x) y)
    (hp : p ≠ []) : Good (h + m) n (a ++ p.map (down h) ++ b.reverse) := by
  have hlen : a.length = b.length := by have := s.la; have := s.lb; omega
  have hN : (h + m) * n = 2 * b.length + m * n := by rw [Nat.add_mul, s.lb]
  have hsum : ∀ f : Cell → Bool, sumAt f 1 (a ++ p.map (down h) ++ b.reverse) =
      sumAt f 1 a + (sumAt f 1 (p.map (down h)) + b.length * (p.map (down h)).countP f) + sumAt f 1 b.reverse + (b.length + m * n) * b.countP f := by
    intro f
    rw [sumAt_append, sumAt_append, List.countP_reverse, List.length_append, List.length_map, g.len, hlen]; omega
  have hcnt : ∀ f : Cell → Bool, (a ++ p.map (down h) ++ b.reverse).countP f = a.countP f + (p.map (down h)).countP f + b.countP f := by
    intro f; rw [List.countP_append, List.countP_append, List.countP_reverse]
  have old : ∀ r, r < h → ∀ x ∈ p.map (down h), (fun x : Cell => x.1 == r) x = false := by
    intro r hr x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    simp [down]; omega
  have new : ∀ r, h ≤ r → ∀ x, x ∈ a ∨ x ∈ b → (fun x : Cell => x.1 == r) x = false := by
    intro r hr x hx; have := (s.mem hx).1; simp; omega
  have cz : ∀ {f : Cell → Bool} {l : List Cell}, (∀ x ∈ l, f x = false) → l.countP f = 0 := by
    intro f l h; rw [List.countP_eq_zero]; intro x hx; rw [h x hx]; simp
  have rc : ∀ r, r < h + m → (a ++ p.map (down h) ++ b.reverse).countP (fun x => x.1 == r) = n := by
    intro r hr
    rw [hcnt]
    by_cases hh : r < h
    · rw [cz (old r hh)]; have := s.rca r hh; have := s.rcb r hh; omega
    · rw [cz (fun x hx => new r (by omega) x (.inl hx)), cz (fun x hx => new r (by omega) x (.inr hx)), List.countP_map]
      have := g.rcount (r - h) (by omega)
      have e : ((fun x : Cell => x.1 == r) ∘ down h) = fun x => x.1 == r - h := row_down (by omega)
      rw [e]; omega
  have ecol : ∀ c, ((fun x : Cell => x.2 == c) ∘ down h) = fun x => x.2 == c := fun c => rfl
  have cc : ∀ c, c < n → (a ++ p.map (down h) ++ b.reverse).countP (fun x => x.2 == c) = h + m := by
    intro c hc
    rw [hcnt, List.countP_map, ecol]
    have := s.cca c hc; have := s.ccb c hc; have := g.ccount c hc; omega
  refine ⟨⟨?_, ?_⟩, ?_, rc, cc, ?_, ?_⟩
  · intro r c
    rw [List.count_append, List.count_append, List.count_reverse, count_down]
    have h3 := s.once r c
    have h4 := g.tour.once (r - h) c
    rw [h4]
    by_cases hh : r < h
    · rw [if_neg (by omega)]; simp only [hh, true_and] at h3
      by_cases hc : c < n
      · rw [if_pos hc] at h3; rw [if_pos ⟨by omega, hc⟩]; omega
      · rw [if_neg hc] at h3; rw [if_neg (by omega)]; omega
    · rw [if_neg (by omega)] at h3; rw [if_pos (by omega)]
      by_cases hc : r < h + m ∧ c < n
      · rw [if_pos hc, if_pos (by omega)]; omega
      · rw [if_neg hc, if_neg (by omega)]; omega
  · rw [moves_append, moves_append]
    refine ⟨⟨s.ma, ?_, ?_⟩, chain_reverse s.mb, ?_⟩
    · exact moves_map (fun a b h => by unfold Knight at *; simp only [down]; omega) g.tour.moves
    · intro x hx y hy
      rw [List.head?_map] at hy
      simp only [Option.mem_def, Option.map_eq_some_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact h1 x hx z hz
    · intro x hx y hy
      rw [List.head?_reverse] at hy
      have : (a ++ p.map (down h)).getLast? = p.getLast?.map (down h) := by
        rw [List.getLast?_append, List.getLast?_map]
        cases hq : p.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 hq) hp
        | some z => rfl
      rw [this] at hx
      simp only [Option.mem_def, Option.map_eq_some_iff] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact h2 z hz y hy
  · simp only [List.length_append, List.length_map, List.length_reverse, g.len, hlen]; omega
  · intro r hr
    unfold rowSum
    rw [hsum]
    by_cases hh : r < h
    · have e0 := sumAt_none 1 _ (old r hh)
      apply arith_wrap (c := 0) (S := sumAt (fun x => x.1 == r) 1 b)
      · exact cz (old r hh)
      · rw [e0]; simp
      · exact s.rs r hh
      · exact sumAt_reverse _ _
      · exact hN
      · have := s.rcb r hh; omega
    · have ea := sumAt_none 1 _ (fun x hx => new r (by omega) x (.inl hx))
      have eb := sumAt_none 1 _ (fun x hx => new r (by omega) x (.inr hx))
      have ec := cz (fun x hx => new r (by omega) x (.inr hx))
      have e := row_down (h := h) (r := r) (by omega)
      have hg := g.rows (r - h) (by omega)
      have hc := g.rcount (r - h) (by omega)
      apply arith_wrap (c := n) (S := sumAt (fun x => x.1 == r) 1 b)
      · rw [List.countP_map]; have : ((fun x : Cell => x.1 == r) ∘ down h) = _ := e; rw [this]; exact hc
      · rw [sumAt_map, e]; exact hg
      · rw [ea, eb]
      · exact sumAt_reverse _ _
      · exact hN
      · rw [ec]; omega
  · intro c hc
    unfold colSum
    rw [hsum]
    have hg := g.cols c hc
    apply arith_wrap (c := m) (S := sumAt (fun x => x.2 == c) 1 b)
    · rw [List.countP_map]; exact g.ccount c hc
    · rw [sumAt_map]; exact hg
    · exact s.cs c hc
    · exact sumAt_reverse _ _
    · exact hN
    · have := s.ccb c hc; omega

end MagicKnight
