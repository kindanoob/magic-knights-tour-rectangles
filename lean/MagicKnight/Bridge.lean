import MagicKnight.Parity
import MagicKnight.EngineSound
import MagicKnight.Lengthen

/-!
# From a tour to the search program

A magic tour gives the functions `T` (number on a cell) and `P` (cell of a number) that `EngineSound.lean` works with, and the
empty board agrees with them.
-/

namespace MagicKnight

/-! ## Reflections -/

def flip (m : Nat) (x : Cell) : Cell := (m - 1 - x.1, x.2)

theorem count_map_inv {g : Cell → Cell} {p : List Cell} {x y : Cell} (h : ∀ z ∈ p, g z = y ↔ z = x) : (p.map g).count y = p.count x := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    simp only [List.map_cons, List.count_cons, ih fun z hz => h z (List.mem_cons_of_mem _ hz), beq_iff_eq, h z (List.mem_cons_self ..)]

theorem moves_map' {g : Cell → Cell} : ∀ {p : List Cell}, (∀ a ∈ p, ∀ b ∈ p, Knight a b → Knight (g a) (g b)) → Moves p → Moves (p.map g)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: p, h, hM => ⟨h a (by simp) b (by simp) hM.1, moves_map' (p := b :: p) (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hM.2⟩

theorem IsMagic.flip {m n : Nat} {p : List Cell} (t : IsMagic m n p) : IsMagic m n (p.map (flip m)) := by
  have hb : ∀ x ∈ p, x.1 < m := fun x hx => (t.tour.mem hx).1
  have R : ∀ r, r < m → rowSum (p.map (MagicKnight.flip m)) r = rowSum p (m - 1 - r) := by
    intro r hr
    unfold rowSum; rw [sumAt_map]
    apply sumAt_congr; intro x hx
    have := hb x hx
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, MagicKnight.flip]; omega
  refine ⟨⟨fun r c => ?_, moves_map' (fun a ha b hb' h => ?_) t.tour.moves⟩, fun r r' hr hr' => ?_, fun c c' h h' => ?_⟩
  · by_cases hr : r < m
    · rw [count_map_inv (x := (m - 1 - r, c)), t.tour.once]
      · split <;> split <;> omega
      · intro z hz; have := hb z hz; simp only [MagicKnight.flip, Prod.ext_iff]; omega
    · rw [if_neg (by omega)]
      apply List.count_eq_zero.2; intro h
      obtain ⟨z, hz, e⟩ := List.mem_map.1 h
      have := hb z hz; simp only [MagicKnight.flip, Prod.ext_iff] at e; omega
  · have := hb a ha; have := hb b hb'; unfold Knight at *; simp only [MagicKnight.flip]; omega
  · rw [R r hr, R r' hr']; exact t.rows _ _ (by omega) (by omega)
  · have C : ∀ c, colSum (p.map (MagicKnight.flip m)) c = colSum p c := fun c => by unfold colSum; rw [sumAt_map]; rfl
    rw [C, C]; exact t.cols _ _ h h'

/-- reflection of the columns -/
def flop (n : Nat) (x : Cell) : Cell := (x.1, n - 1 - x.2)

theorem IsMagic.flop {m n : Nat} {p : List Cell} (t : IsMagic m n p) : IsMagic m n (p.map (flop n)) := by
  have := t.turn.flip.turn
  rw [List.map_map, List.map_map] at this
  exact this

theorem hc_map {g : Cell → Cell} {p : List Cell} (h : ∀ x ∈ p, colour (g x) = 1 - colour x) (h0 : p ≠ []) : hc (p.map g) = 1 - hc p := by
  cases p with
  | nil => exact absurd rfl h0
  | cons x p => exact h x (List.mem_cons_self ..)

theorem colour_flip {m : Nat} (hm : m % 2 = 0) {x : Cell} (h : x.1 < m) : colour (flip m x) = 1 - colour x := by
  unfold colour flip; simp only []; omega

theorem colour_flop {n : Nat} (hn : n % 2 = 0) {x : Cell} (h : x.2 < n) : colour (flop n x) = 1 - colour x := by
  unfold colour flop; simp only []; omega

theorem colour_at : ∀ (p : List Cell), Moves p → ∀ j x, p[j]? = some x → colour x = (hc p + j) % 2
  | [], _, _, _, h => by simp at h
  | [a], _, j, x, h => by
    cases j with
    | zero => simp at h; subst h; have := colour_lt a; simp only [hc]; omega
    | succ j => simp at h
  | a :: b :: p, hM, j, x, h => by
    cases j with
    | zero => simp at h; subst h; have := colour_lt a; simp only [hc]; omega
    | succ j =>
      have := colour_at (b :: p) hM.2 j x (by simpa using h)
      have e := hc_tail hM
      have : hc (a :: b :: p) = colour a := rfl
      omega

theorem moves_at : ∀ (p : List Cell), Moves p → ∀ j x y, p[j]? = some x → p[j + 1]? = some y → Knight x y
  | [], _, _, _, _, h, _ => by simp at h
  | [a], _, j, x, y, _, h => by simp at h
  | a :: b :: p, hM, j, x, y, h, h' => by
    cases j with
    | zero => simp at h h'; subst h; subst h'; exact hM.1
    | succ j => exact moves_at (b :: p) hM.2 j x y (by simpa using h) (by simpa using h')

/-! ## Numbers and cells -/

/-- the cell with the code `v` -/
def cellAt (m v : Nat) : Cell := (v % m, v / m)
def code (m : Nat) (x : Cell) : Nat := m * x.2 + x.1

theorem code_cellAt (m v : Nat) : code m (cellAt m v) = v := Nat.div_add_mod v m
theorem cellAt_code {m : Nat} {x : Cell} (h : x.1 < m) : cellAt m (code m x) = x := by
  unfold cellAt code
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]; rfl
theorem code_lt {m n : Nat} {x : Cell} (h : x.1 < m) (h' : x.2 < n) : code m x < m * n := by
  unfold code
  calc m * x.2 + x.1 < m * x.2 + m := by omega
    _ = m * (x.2 + 1) := by rw [Nat.mul_succ]
    _ ≤ m * n := Nat.mul_le_mul_left _ h'

def tT (m : Nat) (p : List Cell) (v : Nat) : Nat := p.idxOf (cellAt m v)
def tP (m : Nat) (p : List Cell) (j : Nat) : Nat := code m (p.getD j (0, 0))

theorem getElem_idxOf' {x : Cell} : ∀ {p : List Cell} (h : p.idxOf x < p.length), p[p.idxOf x] = x
  | [], h => by simp at h
  | y :: p, h => by
    by_cases e : y = x
    · subst e; simp
    · have e' : (y == x) = false := by simpa using e
      have : (y :: p).idxOf x = p.idxOf x + 1 := by rw [List.idxOf_cons, e']; rfl
      simp only [this] at h ⊢
      simp only [List.getElem_cons_succ]
      exact getElem_idxOf' (by simpa using h)

theorem idxOf_getElem' : ∀ {p : List Cell} (_ : p.Nodup) (j : Nat) (h : j < p.length), p.idxOf p[j] = j
  | [], _, j, h => by simp at h
  | y :: p, hn, 0, _ => by simp
  | y :: p, hn, j + 1, h => by
    have hj : j < p.length := by simpa using h
    have hn := List.nodup_cons.1 hn
    have e : (y == p[j]) = false := by
      rw [beq_eq_false_iff_ne]; intro e; apply hn.1; rw [e]; exact List.getElem_mem hj
    simp only [List.getElem_cons_succ, List.idxOf_cons, e, cond_false]
    rw [idxOf_getElem' hn.2 j hj]

theorem IsTour.nodup {m n : Nat} {p : List Cell} (t : IsTour m n p) : p.Nodup := by
  rw [List.nodup_iff_count]; intro ⟨r, c⟩; rw [t.once]; split <;> omega

theorem IsTour.mem_of {m n : Nat} {p : List Cell} (t : IsTour m n p) {x : Cell} (h : x.1 < m) (h' : x.2 < n) : x ∈ p :=
  List.count_pos_iff.1 (by rw [t.once, if_pos ⟨h, h'⟩]; decide)

theorem mem_cellAt {m n v : Nat} (h : v < m * n) : (cellAt m v).1 < m ∧ (cellAt m v).2 < n := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => by subst e; simp at h
  exact ⟨Nat.mod_lt _ hm, Nat.div_lt_of_lt_mul h⟩

/-- the facts about the tables that the proof uses -/
def cfgOK (m n : Nat) (cyc : Bool) : Bool :=
  let g := mkCfg m n cyc
  let N := m * n
  g.N == N && g.L == n + m && g.cyc == cyc && 4 ≤ N && N % 2 == 0 && N ≤ 128 && m % 2 == 0 &&
  allB N (fun v => g.colr.getD v 0 == (v / m + v % m) % 2 && g.cellOf (g.colr.getD v 0) (v / 2) == v &&
    g.lnA.getD v 0 == v / m && g.lnB.getD v 0 == n + v % m) &&
  allB N (fun v => allB N fun w => !decide (Knight (cellAt m v) (cellAt m w)) || (g.att.getD v 0).testBit (w / 2)) &&
  allB (n + m) (fun x => decide (sumR N (fun v => if v / m = x ∨ n + v % m = x then 1 else 0) < 32))

structure CfgFacts (m n : Nat) (cyc : Bool) (g : Cfg) : Prop where
  N : g.N = m * n
  L : g.L = n + m
  cyc : g.cyc = cyc
  four : 4 ≤ m * n
  even : m * n % 2 = 0
  le : m * n ≤ 128
  meven : m % 2 = 0
  colr : ∀ v, v < m * n → g.colr.getD v 0 = (v / m + v % m) % 2
  cell : ∀ v, v < m * n → g.cellOf (g.colr.getD v 0) (v / 2) = v
  lnA : ∀ v, v < m * n → g.lnA.getD v 0 = v / m
  lnB : ∀ v, v < m * n → g.lnB.getD v 0 = n + v % m
  att : ∀ v w, v < m * n → w < m * n → Knight (cellAt m v) (cellAt m w) → (g.att.getD v 0).testBit (w / 2) = true
  short : ∀ x, x < n + m → sumR (m * n) (fun v => if v / m = x ∨ n + v % m = x then 1 else 0) < 32

theorem cfgOK_sound {m n : Nat} {cyc : Bool} (h : cfgOK m n cyc = true) : CfgFacts m n cyc (mkCfg m n cyc) := by
  simp only [cfgOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have H : ∀ v, v < m * n → _ := fun v hv => by
    have := allB_spec h8 hv; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun v hv => (H v hv).1.1.1, fun v hv => (H v hv).1.1.2, fun v hv => (H v hv).1.2, fun v hv => (H v hv).2,
    fun v w hv hw k => ?_, fun x hx => of_decide_eq_true (allB_spec h10 hx)⟩
  have := allB_spec (allB_spec h9 hv) hw
  simpa [k] using this

theorem tP_spec {m n : Nat} {p : List Cell} (t : IsTour m n p) {j : Nat} (hj : j < m * n) :
    ∃ x, p[j]? = some x ∧ x ∈ p ∧ tP m p j = code m x ∧ cellAt m (tP m p j) = x := by
  have L := t.length
  have h : j < p.length := by omega
  refine ⟨p[j], List.getElem?_eq_getElem h, List.getElem_mem h, ?_, ?_⟩
  · unfold tP; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  · unfold tP; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact cellAt_code (t.mem (List.getElem_mem h)).1

theorem tT_spec {m n : Nat} {p : List Cell} (t : IsTour m n p) {v : Nat} (hv : v < m * n) :
    tT m p v < m * n ∧ p[tT m p v]? = some (cellAt m v) := by
  have hm := t.mem_of (mem_cellAt hv).1 (mem_cellAt hv).2
  have h := List.idxOf_lt_length_of_mem hm
  refine ⟨by rw [← t.length]; exact h, ?_⟩
  unfold tT; rw [List.getElem?_eq_getElem h, getElem_idxOf' h]

theorem knight_next {m n : Nat} {cyc : Bool} {g : Cfg} (C : CfgFacts m n cyc g) {p : List Cell} (t : IsTour m n p) (hcl : cyc = true → IsClosed p) :
    ∀ j, j < m * n → nxt g j < m * n → Knight (cellAt m (tP m p j)) (cellAt m (tP m p (nxt g j))) := by
  have L := t.length
  intro j hj hn
  obtain ⟨x, hx, _, _, hx'⟩ := tP_spec t hj
  obtain ⟨y, hy, _, _, hy'⟩ := tP_spec t hn
  rw [hx', hy']
  unfold nxt at hy hn; rw [C.N, C.cyc] at hy hn
  split at hn
  · rename_i e
    split at hn
    · rename_i hc
      obtain ⟨a, b, ha, hb, k⟩ := hcl hc
      rw [if_pos e, if_pos hc, ← List.head?_eq_getElem?, ha] at hy
      rw [List.getLast?_eq_getElem?, L] at hb
      have : m * n - 1 = j := by omega
      rw [this, hx] at hb
      cases hy; cases hb; exact k
    · omega
  · rename_i e; rw [if_neg e] at hy; exact moves_at p t.moves j x y hx hy

theorem truth {m n : Nat} {cyc : Bool} {g : Cfg} (C : CfgFacts m n cyc g) {p : List Cell} (t : IsTour m n p) (h0 : hc p = 0) (hcl : cyc = true → IsClosed p) :
    Truth g (tT m p) (tP m p) := by
  have L := t.length
  have hTP : ∀ j, j < m * n → tT m p (tP m p j) = j := by
    intro j hj
    obtain ⟨x, h1, h2, _, h4⟩ := tP_spec t hj
    have hj' : j < p.length := by omega
    unfold tT; rw [h4]
    have : p[j] = x := by rw [List.getElem?_eq_getElem hj'] at h1; exact Option.some.inj h1
    rw [← this]; exact idxOf_getElem' t.nodup j hj'
  have hPT : ∀ v, v < m * n → tP m p (tT m p v) = v := by
    intro v hv
    unfold tP; rw [List.getD_eq_getElem?_getD, (tT_spec t hv).2]; exact code_cellAt m v
  have hPl : ∀ j, j < m * n → tP m p j < m * n := by
    intro j hj; obtain ⟨x, _, h2, h3, _⟩ := tP_spec t hj
    rw [h3]; exact code_lt (t.mem h2).1 (t.mem h2).2
  have K := knight_next C t hcl
  constructor
  · rw [C.N]; exact C.four
  · rw [C.N]; exact C.even
  · rw [C.N]; exact C.le
  · rw [C.N]; exact hPl
  · rw [C.N]; exact fun v hv => (tT_spec t hv).1
  · rw [C.N]; exact hTP
  · rw [C.N]; exact hPT
  · rw [C.N]; intro v hv
    have := colour_at p t.moves _ _ (tT_spec t hv).2
    rw [C.colr v hv, h0] at *
    unfold colour cellAt at this; simp only [] at this; omega
  · rw [C.N]; exact C.cell
  · rw [C.N]; intro j hj hn
    exact ⟨C.att _ _ (hPl j hj) (hPl _ hn) (K j hj hn), C.att _ _ (hPl _ hn) (hPl j hj) (K j hj hn).symm⟩
  · rw [C.N, C.L]; intro v hv; rw [C.lnA v hv]; have := (mem_cellAt hv).2; unfold cellAt at this; simp only [] at this; omega
  · rw [C.N, C.L]; intro v hv; rw [C.lnB v hv]; have := (mem_cellAt hv).1; unfold cellAt at this; simp only [] at this; omega
  · rw [C.N]; intro v hv; rw [C.lnA v hv, C.lnB v hv]; have := (mem_cellAt hv).2; unfold cellAt at this; simp only [] at this; omega
  · rw [C.L, C.N]; intro x hx
    refine Nat.lt_of_le_of_lt (sumR_le fun v hv => ?_) (C.short x hx)
    have : g.on v x ↔ (v / m = x ∨ n + v % m = x) := by unfold Cfg.on; rw [C.lnA v hv, C.lnB v hv]
    split <;> split <;> first | omega | (rename_i a b; exact absurd (this.1 a) b)

/-! ## The sums -/

theorem sumR_zero (n : Nat) : sumR n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR, ih]

theorem sumR_one {n w a : Nat} (h : w < n) (f : Nat → Nat) (hw : f w = a) (h0 : ∀ v, v < n → v ≠ w → f v = 0) : sumR n f = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumR]
    by_cases e : w = n
    · subst e; rw [sumR_congr (f' := fun _ => 0) (fun v hv => h0 v (by omega) (by omega)), sumR_zero, hw]; omega
    · rw [ih (by omega) fun v hv => h0 v (by omega), h0 n (by omega) (by omega)]; rfl

theorem sumR_pick {m n : Nat} (f : Cell → Bool) (a : Nat) {x : Cell} (h : x.1 < m) (h' : x.2 < n) :
    sumR (m * n) (fun v => if f (cellAt m v) = true ∧ x = cellAt m v then a else 0) = if f x = true then a else 0 := by
  apply sumR_one (code_lt h h')
  · rw [cellAt_code h]; simp
  · intro v _ hne
    rw [if_neg]; intro e; apply hne; rw [e.2, code_cellAt]

theorem sumAt_cells {m n : Nat} (f : Cell → Bool) : ∀ (s : Nat) (p : List Cell), (∀ x ∈ p, x.1 < m ∧ x.2 < n) →
    sumAt f s p = sumR (m * n) fun v => if f (cellAt m v) = true then sumAt (fun x => x == cellAt m v) s p else 0
  | s, [], _ => by
    rw [sumR_congr (f' := fun _ => 0) (fun v _ => by simp only [sumAt]; split <;> rfl), sumR_zero]; rfl
  | s, x :: p, h => by
    have hx := h x (List.mem_cons_self ..)
    have e : ∀ v, v < m * n → (if f (cellAt m v) = true then sumAt (fun x => x == cellAt m v) s (x :: p) else 0) =
        (if f (cellAt m v) = true ∧ x = cellAt m v then s else 0) +
        if f (cellAt m v) = true then sumAt (fun x => x == cellAt m v) (s + 1) p else 0 := by
      intro v _
      by_cases h1 : f (cellAt m v) = true <;> by_cases h2 : x = cellAt m v <;> simp [h1, h2, sumAt]
    rw [sumR_congr e, sumR_add, sumR_pick f s hx.1 hx.2, ← sumAt_cells f (s + 1) p fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem sumAt_single {x : Cell} : ∀ (s : Nat) (p : List Cell), p.count x = 1 → sumAt (fun y => y == x) s p = s + p.idxOf x
  | s, [], h => by simp at h
  | s, y :: p, h => by
    rw [List.count_cons] at h
    by_cases e : y = x
    · subst e
      have h : p.count y = 0 := by simpa using h
      have h0 : sumAt (fun z => z == y) (s + 1) p = 0 := by
        apply sumAt_none; intro z hz
        rw [beq_eq_false_iff_ne]; intro hzx; subst hzx
        have := List.count_pos_iff.2 hz; omega
      simp only [sumAt, h0]; simp
    · have e' : (y == x) = false := by simpa using e
      have h : p.count x = 1 := by simpa [e] using h
      have ih := sumAt_single (s + 1) p h
      have e2 : (y :: p).idxOf x = p.idxOf x + 1 := by rw [List.idxOf_cons, e']; rfl
      rw [e2]; simp only [sumAt, ih]; rw [if_neg (by simpa using e)]; omega

theorem line_sum {m n : Nat} {p : List Cell} (t : IsTour m n p) (f : Cell → Bool) :
    sumAt f 1 p = sumR (m * n) fun v => if f (cellAt m v) then tT m p v + 1 else 0 := by
  rw [sumAt_cells f 1 p fun x hx => t.mem hx]
  apply sumR_congr; intro v hv
  rw [sumAt_single 1 p (by rw [show cellAt m v = ((cellAt m v).1, (cellAt m v).2) from rfl, t.once, if_pos (mem_cellAt hv)])]
  unfold tT; rw [Nat.add_comm]

theorem countP_cells {m n : Nat} (f : Cell → Bool) : ∀ (p : List Cell), (∀ x ∈ p, x.1 < m ∧ x.2 < n) →
    p.countP f = sumR (m * n) fun v => if f (cellAt m v) = true then p.count (cellAt m v) else 0
  | [], _ => by
    rw [sumR_congr (f' := fun _ => 0) (fun v _ => by simp only [List.count_nil]; split <;> rfl), sumR_zero]; rfl
  | x :: p, h => by
    have hx := h x (List.mem_cons_self ..)
    have e : ∀ v, v < m * n → (if f (cellAt m v) = true then (x :: p).count (cellAt m v) else 0) =
        (if f (cellAt m v) = true then p.count (cellAt m v) else 0) + if f (cellAt m v) = true ∧ x = cellAt m v then 1 else 0 := by
      intro v _
      rw [List.count_cons]
      by_cases h1 : f (cellAt m v) = true <;> by_cases h2 : x = cellAt m v <;> simp [h1, h2]
    rw [sumR_congr e, sumR_add, sumR_pick f 1 hx.1 hx.2, ← countP_cells f p fun y hy => h y (List.mem_cons_of_mem _ hy), List.countP_cons]

theorem line_count {m n : Nat} {p : List Cell} (t : IsTour m n p) (f : Cell → Bool) :
    p.countP f = sumR (m * n) fun v => if f (cellAt m v) then 1 else 0 := by
  rw [countP_cells f p fun x hx => t.mem hx]
  apply sumR_congr; intro v hv
  rw [show cellAt m v = ((cellAt m v).1, (cellAt m v).2) from rfl, t.once, if_pos (mem_cellAt hv)]

/-! ## The empty board agrees with every magic tour -/

/-- the start position, with facts that are checked for each board -/
def startOK (m n colT rowT : Nat) : Bool :=
  let s := start m n colT rowT fun _ => 0
  let f := 2 ^ (m * n / 2) - 1
  s.e0 == f && s.e1 == f && s.s0 == f && s.s1 == f && 2 * colT == m * (m * n + 1) && 2 * rowT == n * (m * n + 1) &&
  allB n (fun x => s.l.getD x 0 == 32 * colT + m) && allB m (fun x => s.l.getD (n + x) 0 == 32 * rowT + n)

theorem Agree.start {m n : Nat} {cyc : Bool} {g : Cfg} (C : CfgFacts m n cyc g) {p : List Cell} (t : IsMagic m n p) (_h0 : hc p = 0)
    {colT rowT : Nat} (h : startOK m n colT rowT = true) {cand : Nat → Nat}
    (hcand : ∀ v, v < m * n → (cand (tT m p v)).testBit (v / 2) = true) : Agree g (tT m p) (start m n colT rowT cand) := by
  simp only [startOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have ev := C.even
  have full : ∀ i, i < m * n / 2 → (2 ^ (m * n / 2) - 1).testBit i = true := fun i hi => by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have E : ∀ v, v < m * n → emp g (MagicKnight.start m n colT rowT cand) v = true := by
    intro v hv; unfold emp sel
    split
    · exact full _ (by omega)
    · exact full _ (by omega)
  have M : ∀ v, v < m * n → missing (MagicKnight.start m n colT rowT cand) (tT m p v) = true := by
    intro v hv; have := (tT_spec t.tour hv).1; rw [missing_eq]; unfold sel
    split
    · exact full _ (by omega)
    · exact full _ (by omega)
  constructor
  · rw [C.N]; intro v hv; rw [E v hv, M v hv]
  · rw [C.N]; intro v hv _
    have := (tT_spec t.tour hv).1
    have e : (MagicKnight.start m n colT rowT cand).c.getD (tT m p v) 0 = cand (tT m p v) := by
      show (((List.range (m * n)).map cand).toArray).getD _ 0 = _
      simp [Array.getD, this]
    rw [e]; exact hcand v hv
  · rw [C.N]; intro v hv e; rw [E v hv] at e; cases e
  · rw [C.N]; intro v _ hv _ e; rw [E v hv] at e; cases e
  · rw [C.L]; intro x hx
    have key : ∀ (f : Cell → Bool), (∀ v, v < m * n → (g.on v x ↔ f (cellAt m v) = true)) →
        load g (tT m p) (MagicKnight.start m n colT rowT cand) x = 32 * sumAt f 1 p + p.countP f := by
      intro f hf
      unfold load
      rw [C.N, line_sum t.tour, line_count t.tour, ← sumR_mul, ← sumR_add]
      apply sumR_congr; intro v hv
      have := hf v hv
      by_cases h : f (cellAt m v) = true
      · rw [if_pos ⟨this.2 h, E v hv⟩, if_pos h, if_pos h]
      · rw [if_neg (fun h' => h (this.1 h'.1)), if_neg h, if_neg h]
    by_cases hxn : x < n
    · rw [show (MagicKnight.start m n colT rowT cand).l.getD x 0 = 32 * colT + m from allB_spec h7 hxn |> beq_iff_eq.1]
      rw [key fun y => y.2 == x]
      · have a := t.col hxn
        have b := t.tour.countCol hxn
        unfold colSum at a; omega
      · intro v hv; unfold Cfg.on; rw [C.lnA v hv, C.lnB v hv]
        have := (mem_cellAt hv).2
        simp only [cellAt, beq_iff_eq] at *; omega
    · have hx' : x - n < m := by omega
      have e : n + (x - n) = x := by omega
      have := allB_spec h8 hx' |> beq_iff_eq.1
      rw [e] at this
      rw [show (MagicKnight.start m n colT rowT cand).l.getD x 0 = 32 * rowT + n from this]
      rw [key fun y => y.1 == x - n]
      · have a := t.row hx'
        have b := t.tour.countRow hx'
        unfold rowSum at a; omega
      · intro v hv; unfold Cfg.on; rw [C.lnA v hv, C.lnB v hv]
        have := (mem_cellAt hv).2
        simp only [cellAt, beq_iff_eq] at *; omega
  · rw [C.N]; show (((List.range (m * n)).map cand).toArray).size = _; simp
  · rw [C.L]; show (((List.range (n + m)).map _).toArray).size = _; simp
  · intro y hy; cases hy

end MagicKnight
