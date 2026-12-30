import MagicKnight.Engine

/-!
# The search program cannot miss a board

`Truth g T P` says that `T` (numbers by cells) and `P` (cells by numbers) describe a finished board.
`Agree g T P s` says that the state `s` of the search is a partly filled copy of this board.
The main result is `go_sound`: if the search starts in a state that agrees with a finished board, then
one of its reports comes from a state that agrees with this board, or the mark `bad` is in the reports.
-/

namespace MagicKnight

attribute [-simp] Array.getD_eq_getD_getElem?

/-! ## Small tools -/

/-- `f 0 + … + f (n - 1)` -/
def sumR : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_congr {n : Nat} {f f' : Nat → Nat} (h : ∀ v, v < n → f v = f' v) : sumR n f = sumR n f' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR]; rw [ih (fun v hv => h v (by omega)), h n (by omega)]

theorem sumR_update {n v w : Nat} {f f' : Nat → Nat} (hv : v < n) (h : ∀ u, u < n → u ≠ v → f u = f' u)
    (h2 : f v = f' v + w) : sumR n f = sumR n f' + w := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumR]
    by_cases e : v = n
    · subst e
      rw [sumR_congr (f := f) (f' := f') (fun u hu => h u (by omega) (by omega)), h2]; omega
    · rw [ih (by omega) (fun u hu hne => h u (by omega) hne), h n (by omega) (by omega)]; omega

theorem sumR_le {n : Nat} {f f' : Nat → Nat} (h : ∀ v, v < n → f v ≤ f' v) : sumR n f ≤ sumR n f' := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [sumR]; have := ih (fun v hv => h v (by omega)); have := h n (by omega); omega

theorem sumR_add {n : Nat} {f f' : Nat → Nat} : sumR n (fun v => f v + f' v) = sumR n f + sumR n f' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR]; rw [ih]; omega

theorem sumR_mul {n c : Nat} {f : Nat → Nat} : sumR n (fun v => c * f v) = c * sumR n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR]; rw [ih, Nat.mul_add]

theorem has_eq (x i : Nat) : has x i = x.testBit i := by
  unfold has
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : x / 2 ^ i % 2 = 1 <;> simp [h]

theorem pw_eq (i : Nat) : pw i = 2 ^ i := by
  unfold pw
  split
  · rename_i h
    have : ∀ k : Fin 63, ((1 : UInt64) <<< (k.val).toUInt64).toNat = 2 ^ k.val := by decide
    exact this ⟨i, h⟩
  · rfl

theorem getD_set (a : Array Nat) (i j x d : Nat) :
    (a.setIfInBounds i x).getD j d = if i = j ∧ i < a.size then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < a.size <;> simp [h2]
  · simp [h]

theorem testBit_log2 {x : Nat} (h : x ≠ 0) : x.testBit x.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le h
  have h2 : x < 2 ^ (x.log2 + 1) := (Nat.log2_lt h).1 (by omega)
  have h3 : x / 2 ^ x.log2 = 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.pow_succ] at h2; omega
  simp [h3]

theorem testBit_pow_ne {i k : Nat} (h : k ≠ i) : (2 ^ i).testBit k = false := by
  rw [Nat.testBit_two_pow]; simp; omega

theorem testBit_flip {x i k : Nat} (h : x.testBit i = true) : (x ^^^ 2 ^ i).testBit k = (x.testBit k && decide (k ≠ i)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : i = k
  · subst e; simp [h]
  · have : ¬ k = i := fun h => e h.symm
    simp [e, this]

theorem mem_bitsAux : ∀ (f x : Nat), x < 2 ^ f → ∀ i, x.testBit i = true → i ∈ bitsAux f x := by
  intro f
  induction f with
  | zero => intro x hx i hi; have : x = 0 := by omega
            subst this; simp at hi
  | succ f ih =>
    intro x hx i hi
    unfold bitsAux
    by_cases h0 : x = 0
    · subst h0; simp at hi
    rw [if_neg h0, pw_eq]
    by_cases e : i = x.log2
    · subst e; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih _ ?_ i ?_)
      · have h1 : x.log2 ≤ f := by
          have := (Nat.log2_lt h0).2 hx; omega
        have h2 : 2 ^ x.log2 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) h1
        have h3 : x ^^^ 2 ^ x.log2 < 2 ^ x.log2 := by
          apply Nat.lt_pow_two_of_testBit
          intro k hk
          rw [testBit_flip (testBit_log2 h0)]
          by_cases e : k = x.log2
          · simp [e]
          · have : x < 2 ^ k := (Nat.log2_lt h0).1 (by omega)
            simp [Nat.testBit_lt_two_pow this]
        omega
      · rw [testBit_flip (testBit_log2 h0)]; simp [hi, e]

theorem mem_bits {x i : Nat} (hi : x.testBit i = true) : i ∈ bits x := by
  unfold bits
  by_cases h0 : x = 0
  · subst h0; simp at hi
  rw [if_neg h0]
  exact mem_bitsAux _ _ ((Nat.log2_lt h0).1 (by omega)) i hi

/-! ## Finished boards -/

/-- is the cell `v` on the line `x`? -/
def Cfg.on (g : Cfg) (v x : Nat) : Prop := g.lnA.getD v 0 = x ∨ g.lnB.getD v 0 = x

instance (g : Cfg) (v x : Nat) : Decidable (g.on v x) := inferInstanceAs (Decidable (_ ∨ _))

structure Truth (g : Cfg) (T P : Nat → Nat) : Prop where
  two : 4 ≤ g.N
  even : g.N % 2 = 0
  N_le : g.N ≤ 128
  P_lt : ∀ j, j < g.N → P j < g.N
  T_lt : ∀ v, v < g.N → T v < g.N
  TP : ∀ j, j < g.N → T (P j) = j
  PT : ∀ v, v < g.N → P (T v) = v
  col : ∀ v, v < g.N → g.colr.getD v 0 = T v % 2
  cell : ∀ v, v < g.N → g.cellOf (g.colr.getD v 0) (v / 2) = v
  att : ∀ j, j < g.N → nxt g j < g.N →
    (g.att.getD (P j) 0).testBit (P (nxt g j) / 2) = true ∧ (g.att.getD (P (nxt g j)) 0).testBit (P j / 2) = true
  lnA : ∀ v, v < g.N → g.lnA.getD v 0 < g.L
  lnB : ∀ v, v < g.N → g.lnB.getD v 0 < g.L
  lnAB : ∀ v, v < g.N → g.lnA.getD v 0 ≠ g.lnB.getD v 0
  short : ∀ x, x < g.L → sumR g.N (fun v => if g.on v x then 1 else 0) < 32

/-- is the cell `v` empty? -/
def emp (g : Cfg) (s : St) (v : Nat) : Bool := (sel (g.colr.getD v 0) s.e0 s.e1).testBit (v / 2)

/-- `j'` comes directly before or after `j` -/
def Nb (g : Cfg) (j j' : Nat) : Prop := j' = nxt g j ∨ j' = prv g j

/-- the entry of a line -/
def load (g : Cfg) (T : Nat → Nat) (s : St) (x : Nat) : Nat :=
  sumR g.N fun v => if g.on v x ∧ emp g s v = true then 32 * (T v + 1) + 1 else 0

structure Agree (g : Cfg) (T : Nat → Nat) (s : St) : Prop where
  miss : ∀ v, v < g.N → missing s (T v) = emp g s v
  cand : ∀ v, v < g.N → emp g s v = true → (s.c.getD (T v) 0).testBit (v / 2) = true
  own : ∀ v, v < g.N → emp g s v = false → s.c.getD (T v) 0 = 2 ^ (v / 2)
  d : ∀ v w, v < g.N → w < g.N → emp g s v = false → emp g s w = true → Nb g (T v) (T w) →
    (sel (T v % 2) s.d0 s.d1).testBit (v / 2) = true
  lines : ∀ x, x < g.L → s.l.getD x 0 = load g T s x
  csize : s.c.size = g.N
  lsize : s.l.size = g.L
  hist : ∀ y ∈ s.h, y / 128 < g.N ∧ T (y / 128) = y % 128

variable {g : Cfg} {T P : Nat → Nat}

theorem nxt_prv {j j' : Nat} (hj : j < g.N) (hj' : j' < g.N) : j' = nxt g j ↔ j = prv g j' := by
  unfold nxt prv
  cases g.cyc <;> simp <;> split <;> split <;> omega

theorem nxt_par (t : Truth g T P) {j : Nat} (_hj : j < g.N) (h : nxt g j < g.N) : nxt g j % 2 ≠ j % 2 := by
  have := t.even
  revert h; unfold nxt
  cases g.cyc <;> simp <;> split <;> omega

theorem prv_par (t : Truth g T P) {j : Nat} (hj : j < g.N) (h : prv g j < g.N) : prv g j % 2 ≠ j % 2 := by
  have := t.even
  revert h; unfold prv
  cases g.cyc <;> simp <;> split <;> omega

theorem Nb.symm {j j' : Nat} (hj : j < g.N) (hj' : j' < g.N) (h : Nb g j j') : Nb g j' j := by
  cases h with
  | inl h => exact .inr ((nxt_prv hj hj').1 h)
  | inr h => exact .inl ((nxt_prv hj' hj).2 h)

theorem Nb.par (t : Truth g T P) {j j' : Nat} (hj : j < g.N) (hj' : j' < g.N) (h : Nb g j j') : j' % 2 ≠ j % 2 := by
  cases h with
  | inl h => exact h ▸ nxt_par t hj (h ▸ hj')
  | inr h => exact h ▸ prv_par t hj (h ▸ hj')

/-- neighbours in the tour are a knight's move apart -/
theorem Truth.adj (t : Truth g T P) {v w : Nat} (hv : v < g.N) (hw : w < g.N) (h : Nb g (T v) (T w)) :
    (g.att.getD v 0).testBit (w / 2) = true := by
  have a := t.T_lt v hv
  have b := t.T_lt w hw
  cases h with
  | inl h => have := (t.att (T v) a (h ▸ b)).1
             rwa [← h, t.PT v hv, t.PT w hw] at this
  | inr h => have h := (nxt_prv b a).2 h
             have := (t.att (T w) b (h ▸ a)).2
             rwa [← h, t.PT v hv, t.PT w hw] at this

theorem Truth.same (t : Truth g T P) {v w : Nat} (hv : v < g.N) (hw : w < g.N) (h : T v % 2 = T w % 2)
    (h2 : v / 2 = w / 2) : v = w := by
  rw [← t.cell v hv, ← t.cell w hw, t.col v hv, t.col w hw, h, h2]

theorem Truth.inj (t : Truth g T P) {v w : Nat} (hv : v < g.N) (hw : w < g.N) (h : T v = T w) : v = w := by
  rw [← t.PT v hv, ← t.PT w hw, h]

theorem sel_mod (n a b : Nat) (f : Nat → Bool) : f (sel (n % 2) a b) = if n % 2 = 0 then f a else f b := by
  unfold sel; split <;> rfl

theorem missing_eq (s : St) (j : Nat) : missing s j = (sel (j % 2) s.s0 s.s1).testBit (j / 2) := by
  unfold missing; rw [has_eq]

theorem miss'_iff (s : St) (j : Nat) : miss' g s j = true ↔ j < g.N ∧ missing s j = true := by
  unfold miss'; simp

/-! ## The entry of a line -/

theorem load_split (s : St) (x : Nat) : load g T s x =
    32 * sumR g.N (fun v => if g.on v x ∧ emp g s v = true then T v + 1 else 0) +
      sumR g.N (fun v => if g.on v x ∧ emp g s v = true then 1 else 0) := by
  unfold load
  rw [← sumR_mul, ← sumR_add]
  apply sumR_congr; intro v _; split <;> simp

theorem load_div_mod (t : Truth g T P) (s : St) {x : Nat} (hx : x < g.L) :
    load g T s x / 32 = sumR g.N (fun v => if g.on v x ∧ emp g s v = true then T v + 1 else 0) ∧
    load g T s x % 32 = sumR g.N (fun v => if g.on v x ∧ emp g s v = true then 1 else 0) := by
  have h := t.short x hx
  have h2 : sumR g.N (fun v => if g.on v x ∧ emp g s v = true then 1 else 0) ≤ sumR g.N (fun v => if g.on v x then 1 else 0) := by
    apply sumR_le; intro v _
    by_cases h : g.on v x <;> by_cases h' : emp g s v = true <;> simp [h, h']
  rw [load_split]; omega

/-- If all empty cells of a line have numbers from `lo` to `hi`, the sum is within these limits. -/
theorem load_bounds (t : Truth g T P) (s : St) {x lo hi : Nat} (hx : x < g.L)
    (h : ∀ v, v < g.N → emp g s v = true → lo ≤ T v ∧ T v ≤ hi) :
    load g T s x % 32 * (lo + 1) ≤ load g T s x / 32 ∧ load g T s x / 32 ≤ load g T s x % 32 * (hi + 1) := by
  rw [(load_div_mod t s hx).1, (load_div_mod t s hx).2, Nat.mul_comm _ (lo + 1), Nat.mul_comm _ (hi + 1), ← sumR_mul, ← sumR_mul]
  constructor <;>
  · apply sumR_le; intro v hv
    by_cases h' : g.on v x ∧ emp g s v = true
    · have := h v hv h'.2; simp [h']; omega
    · simp [h']

/-! ## Filling a cell -/

theorem emp_place (t : Truth g T P) {s : St} {v w : Nat} (hv : v < g.N) (hw : w < g.N) (he : emp g s v = true) :
    emp g (place g s (T v) v) w = (emp g s w && decide (w ≠ v)) := by
  have cv := t.col v hv
  have cw := t.col w hw
  unfold emp at *
  rw [cv] at he; rw [cw]
  simp only [place, pw_eq]
  by_cases e : w = v
  · subst e
    unfold sel at *
    split at he <;> simp_all
  · have : T v % 2 = T w % 2 → w / 2 ≠ v / 2 := fun h h2 => e (t.same hw hv h.symm h2)
    unfold sel at *
    split at he <;> split <;> simp_all [testBit_pow_ne]

theorem missing_place (_t : Truth g T P) {s : St} (a : Agree g T s) {v j : Nat} (hv : v < g.N) (he : emp g s v = true) :
    missing (place g s (T v) v) j = (missing s j && decide (j ≠ T v)) := by
  have hm : missing s (T v) = true := by rw [a.miss v hv, he]
  rw [missing_eq] at *
  rw [missing_eq]
  simp only [place, pw_eq]
  by_cases e : j = T v
  · subst e
    unfold sel at *
    split at hm <;> simp_all
  · have : T v % 2 = j % 2 → j / 2 ≠ T v / 2 := by omega
    unfold sel at *
    split at hm <;> split <;> simp_all [testBit_pow_ne]

theorem load_place (t : Truth g T P) {s : St} {v x : Nat} (hv : v < g.N) (he : emp g s v = true) :
    load g T s x = load g T (place g s (T v) v) x + if g.on v x then 32 * (T v + 1) + 1 else 0 := by
  unfold load
  apply sumR_update hv
  · intro u hu hne; rw [emp_place t hv hu he]; simp [hne]
  · rw [emp_place t hv hv he]; by_cases h : g.on v x <;> simp [h, he]

theorem lineOK_of (t : Truth g T P) {s : St} (a : Agree g T s) {v x : Nat} (hv : v < g.N) (hx : x < g.L)
    (he : emp g s v = true) (ho : g.on v x) : lineOK g.N (s.l.getD x 0) (T v + 1) = true := by
  have h1 := load_place (x := x) t hv he
  rw [if_pos ho] at h1
  have h2 := load_bounds (lo := 0) (hi := g.N - 1) t (place g s (T v) v) hx (fun w hw _ => by have := t.T_lt w hw; omega)
  have e : g.N - 1 + 1 = g.N := by have := t.two; omega
  rw [e] at h2
  have h3 := t.short x hx
  have h4 := (load_div_mod t s hx).2
  have h5 := (load_div_mod t (place g s (T v) v) hx).2
  have h6 : sumR g.N (fun v => if g.on v x ∧ emp g s v = true then 1 else 0) ≤ sumR g.N (fun v => if g.on v x then 1 else 0) := by
    apply sumR_le; intro v _
    by_cases h : g.on v x <;> by_cases h' : emp g s v = true <;> simp [h, h']
  have h7 : sumR g.N (fun u => if g.on u x ∧ emp g s u = true then 1 else 0) =
      sumR g.N (fun u => if g.on u x ∧ emp g (place g s (T v) v) u = true then 1 else 0) + 1 := by
    apply sumR_update hv
    · intro u hu hne; rw [emp_place t hv hu he]; simp [hne]
    · rw [emp_place t hv hv he]; simp [ho, he]
  unfold lineOK
  rw [a.lines x hx]
  generalize load g T s x = X at *
  generalize load g T (place g s (T v) v) x = Y at *
  have q1 : X % 32 = Y % 32 + 1 := by omega
  have q2 : X / 32 = Y / 32 + (T v + 1) := by omega
  rw [q1, q2]; simp only [Nat.add_mul]
  generalize Y % 32 * g.N = Z at *
  simp; omega

theorem sumR_single {p : Nat → Prop} [DecidablePred p] (f : Nat → Nat) : ∀ n, sumR n (fun v => if p v then 1 else 0) = 1 →
    ∃ w, w < n ∧ p w ∧ sumR n (fun v => if p v then f v else 0) = f w := by
  have zero : ∀ n, sumR n (fun v => if p v then 1 else 0) = 0 → sumR n (fun v => if p v then f v else 0) = 0 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      simp only [sumR]; intro h
      by_cases hp : p n
      · simp [hp] at h
      · rw [ih (by omega)]; simp [hp]
  intro n; induction n with
  | zero => intro h; cases h
  | succ n ih =>
    simp only [sumR]; intro h
    by_cases hp : p n
    · rw [if_pos hp] at h
      exact ⟨n, by omega, hp, by rw [zero n (by omega), if_pos hp]; omega⟩
    · rw [if_neg hp] at h
      obtain ⟨w, h1, h2, h3⟩ := ih (by omega)
      exact ⟨w, by omega, h2, by rw [h3, if_neg hp]; rfl⟩

theorem pairOK_of (t : Truth g T P) {s : St} (a : Agree g T s) {v x : Nat} (hv : v < g.N) (hx : x < g.L)
    (he : emp g s v = true) (ho : g.on v x) : pairOK g s (s.l.getD x 0) (T v) = true := by
  have h1 := load_place (x := x) t hv he
  rw [if_pos ho] at h1
  rw [a.lines x hx]
  unfold pairOK
  by_cases h : load g T s x % 32 = 2
  · have h5 := load_div_mod t (place g s (T v) v) hx
    have q : load g T (place g s (T v) v) x % 32 = 1 := by omega
    obtain ⟨w, hw, ⟨_, hwe⟩, h7⟩ := sumR_single (p := fun u => g.on u x ∧ emp g (place g s (T v) v) u = true) (fun u => T u + 1) g.N (h5.2 ▸ q)
    rw [h7] at h5
    have q2 : load g T s x / 32 - T v - 2 = T w := by omega
    rw [emp_place t hv hw he] at hwe
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwe
    rw [q2]
    have hm : miss' g s (T w) = true := (miss'_iff s _).2 ⟨t.T_lt w hw, by rw [a.miss w hw]; exact hwe.1⟩
    have hne : T w ≠ T v := fun e => hwe.2 (t.inj hw hv e)
    simp [hm, hne]
  · simp [h]

theorem placeOK_of (t : Truth g T P) {s : St} (a : Agree g T s) {v : Nat} (hv : v < g.N) (he : emp g s v = true) :
    placeOK g s (T v) v = true := by
  unfold placeOK
  simp only []
  rw [lineOK_of t a hv (t.lnA v hv) he (.inl rfl), lineOK_of t a hv (t.lnB v hv) he (.inr rfl),
    pairOK_of t a hv (t.lnA v hv) he (.inl rfl), pairOK_of t a hv (t.lnB v hv) he (.inr rfl)]; rfl

theorem getD_narrow (c : Array Nat) (b : Bool) (j a i : Nat) (hj : b = true → j < c.size) :
    (narrow c b j a).getD i 0 = if b = true ∧ i = j then c.getD i 0 &&& a else c.getD i 0 := by
  unfold narrow
  cases b
  · simp
  · simp only [if_true, true_and]
    rw [getD_set]
    by_cases e : i = j
    · subst e; simp [hj rfl]
    · have : ¬ j = i := fun h => e h.symm
      simp [e, this]

theorem size_narrow (c : Array Nat) (b : Bool) (j a : Nat) : (narrow c b j a).size = c.size := by
  unfold narrow; split <;> simp

/-- entries of `c` after the number `T v` was put into the cell `v` -/
theorem c_place (t : Truth g T P) {s : St} (a : Agree g T s) {v i : Nat} (hv : v < g.N) :
    (place g s (T v) v).c.getD i 0 =
      let x := if i = T v then 2 ^ (v / 2) else s.c.getD i 0
      let x := if miss' g s (prv g (T v)) = true ∧ i = prv g (T v) then x &&& g.att.getD v 0 else x
      if miss' g s (nxt g (T v)) = true ∧ i = nxt g (T v) then x &&& g.att.getD v 0 else x := by
  have hj := t.T_lt v hv
  simp only [place, pw_eq]
  rw [getD_narrow, getD_narrow, getD_set]
  · by_cases e : i = T v
    · subst e; simp [a.csize, hj]
    · have : ¬ T v = i := fun h => e h.symm
      simp [e, this]
  · intro h; have := ((miss'_iff s _).1 h).1; simp [a.csize, this]
  · intro h; have := ((miss'_iff s _).1 h).1; simp [a.csize, size_narrow, this]

theorem l_place (t : Truth g T P) {s : St} (a : Agree g T s) {v x : Nat} (hv : v < g.N) (hx : x < g.L)
    (he : emp g s v = true) : (place g s (T v) v).l.getD x 0 = load g T (place g s (T v) v) x := by
  have h1 := load_place (x := x) t hv he
  have ha := t.lnA v hv
  have hb := t.lnB v hv
  have hab := t.lnAB v hv
  have hl := a.lines x hx
  have hs := a.lsize
  have hp : (place g s (T v) v).l = (s.l.setIfInBounds (g.lnA.getD v 0) (s.l.getD (g.lnA.getD v 0) 0 - (32 * (T v + 1) + 1))).setIfInBounds
      (g.lnB.getD v 0) ((s.l.setIfInBounds (g.lnA.getD v 0) (s.l.getD (g.lnA.getD v 0) 0 - (32 * (T v + 1) + 1))).getD (g.lnB.getD v 0) 0 -
        (32 * (T v + 1) + 1)) := rfl
  rw [hp]
  generalize load g T (place g s (T v) v) x = Y at *
  rw [getD_set, getD_set, getD_set]
  simp only [Array.size_setIfInBounds, hs, ha, hb, and_true]
  unfold Cfg.on at h1
  by_cases e1 : g.lnA.getD v 0 = x
  · have e2 : ¬ g.lnB.getD v 0 = x := by omega
    rw [if_pos (Or.inl e1)] at h1
    rw [if_neg e2, if_pos e1, e1, hl]; omega
  · by_cases e2 : g.lnB.getD v 0 = x
    · rw [if_pos (Or.inr e2)] at h1
      rw [if_pos e2, e2, if_neg e1, hl]; omega
    · rw [if_neg (by simp [e1, e2])] at h1
      rw [if_neg e2, if_neg e1, hl]; omega

theorem not_emp_iff {b : Bool} : ¬ b = true ↔ b = false := by cases b <;> simp

theorem done_bit (t : Truth g T P) {s : St} (a : Agree g T s) {v w p p' : Nat} (_hv : v < g.N) (hw : w < g.N)
    (hpar : p < g.N → p % 2 = T w % 2)
    (hw0 : (done g s (T v) p p').testBit (w / 2) = true) : T w = p ∧ ¬ (p' ≠ T v ∧ miss' g s p' = true) := by
  unfold done at hw0
  split at hw0
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hu := t.P_lt p h1
    have hm := a.miss (P p) hu
    rw [t.TP p h1, h2] at hm
    have ho := a.own (P p) hu hm.symm
    rw [t.TP p h1] at ho
    rw [ho, Nat.testBit_two_pow] at hw0
    have e : P p = w := t.same hu hw (by rw [t.TP p h1]; exact hpar h1) (by simpa using hw0)
    refine ⟨by rw [← e, t.TP p h1], ?_⟩
    rintro ⟨h4, h5⟩
    cases h3 with
    | inl h => exact h h4
    | inr h => rw [h5] at h; cases h
  · simp at hw0

/-- Filling a cell with its true number keeps the agreement. -/
theorem Agree.place (t : Truth g T P) {s : St} (a : Agree g T s) {v : Nat} (hv : v < g.N) (he : emp g s v = true) :
    Agree g T (place g s (T v) v) where
  miss := by
    intro w hw
    rw [missing_place t a hv he, emp_place t hv hw he, a.miss w hw]
    by_cases e : w = v
    · subst e; simp
    · have : T w ≠ T v := fun h => e (t.inj hw hv h)
      simp [e, this]
  cand := by
    intro w hw h
    rw [emp_place t hv hw he] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : T w ≠ T v := fun h' => h.2 (t.inj hw hv h')
    have h0 := a.cand w hw h.1
    have hvv := t.T_lt v hv
    have hww := t.T_lt w hw
    rw [c_place t a hv]
    simp only [if_neg hne]
    split
    · rename_i h1
      have hb := t.adj hv hw (.inl h1.2)
      split <;> simp [Nat.testBit_and, h0, hb]
    · split
      · rename_i h1
        have hb := t.adj hv hw (.inr h1.2)
        simp [Nat.testBit_and, h0, hb]
      · exact h0
  own := by
    intro w hw h
    rw [emp_place t hv hw he] at h
    rw [c_place t a hv]
    have key : ∀ x, miss' g s x = true → T w ≠ T v → T w ≠ x := by
      intro x hx hne e
      subst e
      have h1 := ((miss'_iff s _).1 hx).2
      rw [a.miss w hw] at h1
      rw [h1] at h
      simp at h
      exact hne (by rw [h])
    by_cases e : T w = T v
    · have e' := t.inj hw hv e
      subst e'
      have hww := t.T_lt w hw
      have n1 : ¬ (miss' g s (prv g (T w)) = true ∧ T w = prv g (T w)) := by
        intro h'; have := prv_par t hww ((miss'_iff s _).1 h'.1).1; omega
      have n2 : ¬ (miss' g s (nxt g (T w)) = true ∧ T w = nxt g (T w)) := by
        intro h'; have := nxt_par t hww ((miss'_iff s _).1 h'.1).1; omega
      simp only [if_neg n1, if_neg n2, if_true]
    · have e' : w ≠ v := fun h => e (by rw [h])
      simp only [e', ne_eq, not_false_eq_true, decide_true, Bool.and_true] at h
      have n1 : ¬ (miss' g s (prv g (T v)) = true ∧ T w = prv g (T v)) := fun h' => key _ h'.1 e h'.2
      have n2 : ¬ (miss' g s (nxt g (T v)) = true ∧ T w = nxt g (T v)) := fun h' => key _ h'.1 e h'.2
      simp only [if_neg n1, if_neg n2, if_neg e]
      exact a.own w hw h
  d := by
    intro w u hw hu h1 h2 hn
    rw [emp_place t hv hw he] at h1
    rw [emp_place t hv hu he] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hvv := t.T_lt v hv
    have hww := t.T_lt w hw
    have huu := t.T_lt u hu
    by_cases e : w = v
    · subst e
      have hm : missing s (T u) = true := by rw [a.miss u hu]; exact h2.1
      have ho : (miss' g s (prv g (T w)) || miss' g s (nxt g (T w))) = true := by
        cases hn with
        | inl h => rw [← h, (miss'_iff s _).2 ⟨huu, hm⟩]; simp
        | inr h => rw [← h, (miss'_iff s _).2 ⟨huu, hm⟩]; simp
      have : (2 ^ (w / 2)).testBit (w / 2) = true := by rw [Nat.testBit_two_pow]; simp
      simp only [MagicKnight.place, pw_eq, ho, if_true]
      unfold sel
      split <;> simp [Nat.testBit_or, this]
    · have h1 : emp g s w = false := by
        simpa [e] using h1
      have h0 := a.d w u hw hu h1 h2.1 hn
      have hnb : T w = prv g (T v) ∨ T w = nxt g (T v) → True := fun _ => trivial
      by_cases q : T w % 2 = T v % 2
      · simp only [MagicKnight.place]
        unfold sel at *
        by_cases q2 : T v % 2 = 0
        · rw [q, if_pos q2] at h0; rw [q, if_pos q2, if_pos q2]; simp [Nat.testBit_or, h0]
        · rw [q, if_neg q2] at h0; rw [q, if_neg q2, if_neg q2]; simp [Nat.testBit_or, h0]
      · have hrm : (done g s (T v) (prv g (T v)) (prv g (prv g (T v))) ||| done g s (T v) (nxt g (T v)) (nxt g (nxt g (T v)))).testBit (w / 2) = false := by
          rw [← not_emp_iff, Nat.testBit_or, Bool.or_eq_true]
          have hum : miss' g s (T u) = true := (miss'_iff s _).2 ⟨huu, by rw [a.miss u hu]; exact h2.1⟩
          have huv : T u ≠ T v := fun h => h2.2 (t.inj hu hv h)
          rintro (h | h)
          · obtain ⟨h3, h4⟩ := done_bit t a hv hw (fun hp => by have := prv_par t hvv hp; omega) h
            apply h4
            have : T u = prv g (prv g (T v)) := by
              cases hn with
              | inl h5 => exfalso; apply huv
                          have : T v = nxt g (T w) := (nxt_prv hww hvv).2 h3
                          rw [h5, this]
              | inr h5 => rw [h5, h3]
            rw [← this]; exact ⟨huv, hum⟩
          · obtain ⟨h3, h4⟩ := done_bit t a hv hw (fun hp => by have := nxt_par t hvv hp; omega) h
            apply h4
            have : T u = nxt g (nxt g (T v)) := by
              cases hn with
              | inl h5 => rw [h5, h3]
              | inr h5 => exfalso; apply huv
                          have : T v = prv g (T w) := (nxt_prv hvv hww).1 h3
                          rw [h5, this]
            rw [← this]; exact ⟨huv, hum⟩
        simp only [MagicKnight.place]
        unfold sel at *
        by_cases q2 : T v % 2 = 0
        · have q3 : ¬ T w % 2 = 0 := by omega
          rw [if_neg q3] at h0; rw [if_neg q3, if_pos q2]; simp [Nat.testBit_xor, Nat.testBit_and, h0, hrm]
        · have q3 : T w % 2 = 0 := by omega
          rw [if_pos q3] at h0; rw [if_pos q3, if_neg q2]; simp [Nat.testBit_xor, Nat.testBit_and, h0, hrm]
  lines := fun x hx => l_place t a hv hx he
  csize := by
    have : (MagicKnight.place g s (T v) v).c.size = s.c.size := by
      simp only [MagicKnight.place]; rw [size_narrow, size_narrow, Array.size_setIfInBounds]
    rw [this, a.csize]
  lsize := by
    have : (MagicKnight.place g s (T v) v).l.size = s.l.size := by
      simp only [MagicKnight.place]; rw [Array.size_setIfInBounds, Array.size_setIfInBounds]
    rw [this, a.lsize]
  hist := by
    intro y hy
    have : (MagicKnight.place g s (T v) v).h = (128 * v + T v) :: s.h := rfl
    rw [this] at hy
    cases List.mem_cons.1 hy with
    | inl h => have h1 := t.T_lt v hv
               have h2 := t.N_le
               have e1 : y / 128 = v := by omega
               have e2 : y % 128 = T v := by omega
               rw [e1, e2]; exact ⟨hv, rfl⟩
    | inr h => exact a.hist y h

/-! ## The search -/

section Go
variable {α : Type}

theorem foldl_mono {β : Type} (step : List α → β → List α) (mono : ∀ l b x, x ∈ l → x ∈ step l b) :
    ∀ (L : List β) (acc : List α) (x : α), x ∈ acc → x ∈ L.foldl step acc := by
  intro L
  induction L with
  | nil => intro acc x h; exact h
  | cons b L ih => intro acc x h; exact ih _ _ (mono _ _ _ h)

theorem foldl_hit {β : Type} (step : List α → β → List α) (mono : ∀ l b x, x ∈ l → x ∈ step l b)
    (Q : α → Prop) {b : β} (h : ∀ l, ∃ x, Q x ∧ x ∈ step l b) :
    ∀ (L : List β) (acc : List α), b ∈ L → ∃ x, Q x ∧ x ∈ L.foldl step acc := by
  intro L
  induction L with
  | nil => intro acc h; cases h
  | cons c L ih =>
    intro acc hb
    cases List.mem_cons.1 hb with
    | inl e => subst e; obtain ⟨x, hx, hm⟩ := h acc
               exact ⟨x, hx, foldl_mono step mono L _ x hm⟩
    | inr e => exact ih _ e

theorem go_mono (g : Cfg) (hr : St → Move) (out : St → α) (bad : α) :
    ∀ (f : Nat) (s : St) (acc : List α) (x : α), x ∈ acc → x ∈ go g hr out bad f s acc := by
  intro f
  induction f with
  | zero => intro s acc x h; exact List.mem_cons_of_mem _ h
  | succ f ih =>
    intro s acc x h
    unfold go
    split
    · exact List.mem_cons_of_mem _ h
    · split
      · apply foldl_mono _ _ _ _ _ h
        intro l b y hy; dsimp only; split
        · exact ih _ _ _ hy
        · exact hy
      · exact List.mem_cons_of_mem _ h
    · dsimp only; split
      · apply foldl_mono _ _ _ _ _ h
        intro l b y hy; dsimp only; split
        · exact ih _ _ _ hy
        · exact hy
      · exact List.mem_cons_of_mem _ h
    · dsimp only; split
      · split
        · exact h
        · apply foldl_mono _ _ _ _ _ h
          intro l b y hy; dsimp only; split
          · exact ih _ _ _ hy
          · exact hy
      · exact List.mem_cons_of_mem _ h
    · dsimp only; split
      · exact h
      · exact List.mem_cons_of_mem _ h

theorem emp_eq (t : Truth g T P) (s : St) {v : Nat} (hv : v < g.N) :
    emp g s v = (sel (T v % 2) s.e0 s.e1).testBit (v / 2) := by
  unfold emp; rw [t.col v hv]

theorem numsFor_mem (t : Truth g T P) {s : St} (a : Agree g T s) {v : Nat} (hv : v < g.N) (he : emp g s v = true) :
    T v ∈ numsFor g s (g.colr.getD v 0) v := by
  have hm : missing s (T v) = true := by rw [a.miss v hv, he]
  have hj := t.T_lt v hv
  unfold numsFor
  rw [t.col v hv]
  dsimp only
  split
  · rename_i h
    have hx := t.lnA v hv
    have h1 := load_place (x := g.lnA.getD v 0) t hv he
    rw [if_pos (show g.on v (g.lnA.getD v 0) from Or.inl rfl)] at h1
    have h2 := load_bounds (lo := 0) (hi := g.N - 1) t (MagicKnight.place g s (T v) v) hx (fun w hw _ => by have := t.T_lt w hw; omega)
    rw [a.lines _ hx] at *
    have h7 : sumR g.N (fun u => if g.on u (g.lnA.getD v 0) ∧ emp g s u = true then 1 else 0) =
        sumR g.N (fun u => if g.on u (g.lnA.getD v 0) ∧ emp g (MagicKnight.place g s (T v) v) u = true then 1 else 0) + 1 := by
      apply sumR_update hv
      · intro u hu hne; rw [emp_place t hv hu he]; simp [hne]
      · rw [emp_place t hv hv he]; simp [Cfg.on, he]
    have h4 := (load_div_mod t s hx).2
    have h5 := (load_div_mod t (MagicKnight.place g s (T v) v) hx).2
    generalize load g T s (g.lnA.getD v 0) = X at *
    generalize load g T (MagicKnight.place g s (T v) v) (g.lnA.getD v 0) = Y at *
    have q1 : Y % 32 = 0 := by omega
    rw [q1] at h2
    have q2 : X / 32 - 1 = T v := by omega
    rw [q2, if_pos]
    · exact List.mem_singleton.2 rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨trivial, (miss'_iff s _).2 ⟨hj, hm⟩⟩, ?_⟩
      rw [has_eq]; exact a.cand v hv he
  · rw [List.mem_map]
    refine ⟨T v / 2, mem_bits ?_, by omega⟩
    rw [← missing_eq]; exact hm

/-- a cell with at most one open neighbour holds the first or the last number, and the tour is not closed -/
theorem tip_sound (t : Truth g T P) {s : St} (a : Agree g T s) {v : Nat} (hv : v < g.N) (he : emp g s v = true)
    (h : let x := g.att.getD v 0 &&& sel (g.colr.getD v 0) (s.e1 ||| s.d1) (s.e0 ||| s.d0); x = 0 ∨ x = 2 ^ x.log2) :
    g.cyc = false ∧ (T v = 0 ∨ T v = g.N - 1) := by
  have hj := t.T_lt v hv
  have h2 := t.two
  have h3 := t.even
  -- both neighbours of the number are on open cells
  have key : ∀ j, j < g.N → Nb g (T v) j →
      (g.att.getD v 0 &&& sel (g.colr.getD v 0) (s.e1 ||| s.d1) (s.e0 ||| s.d0)).testBit (P j / 2) = true := by
    intro j hjn hn
    have hp := t.P_lt j hjn
    have hT := t.TP j hjn
    rw [← hT] at hn
    have h4 := t.adj hv hp hn
    have hpar := Nb.par t hj (t.T_lt _ hp) hn
    rw [Nat.testBit_and, h4, t.col v hv, Bool.true_and]
    by_cases hf : emp g s (P j) = true
    · rw [emp_eq t s hp] at hf
      unfold sel at *
      by_cases q : T v % 2 = 0
      · rw [if_pos q, Nat.testBit_or]; rw [if_neg (by omega)] at hf; simp [hf]
      · rw [if_neg q, Nat.testBit_or]; rw [if_pos (by omega)] at hf; simp [hf]
    · have hd := a.d (P j) v hp hv (not_emp_iff.1 hf) he (Nb.symm hj (t.T_lt _ hp) hn)
      unfold sel at *
      by_cases q : T v % 2 = 0
      · rw [if_pos q, Nat.testBit_or]; rw [if_neg (by omega)] at hd; simp [hd]
      · rw [if_neg q, Nat.testBit_or]; rw [if_pos (by omega)] at hd; simp [hd]
  have two : ∀ j j', j < g.N → j' < g.N → j ≠ j' → j % 2 = j' % 2 → Nb g (T v) j → Nb g (T v) j' → False := by
    intro j j' hj1 hj2 hne hpar hn hn'
    have k1 := key j hj1 hn
    have k2 := key j' hj2 hn'
    dsimp only at h
    generalize g.att.getD v 0 &&& sel (g.colr.getD v 0) (s.e1 ||| s.d1) (s.e0 ||| s.d0) = x at *
    cases h with
    | inl h => subst h; simp at k1
    | inr h =>
      rw [h, Nat.testBit_two_pow] at k1 k2
      simp only [decide_eq_true_eq] at k1 k2
      have : P j = P j' := t.same (t.P_lt j hj1) (t.P_lt j' hj2) (by rw [t.TP j hj1, t.TP j' hj2, hpar]) (by omega)
      exact hne (by rw [← t.TP j hj1, ← t.TP j' hj2, this])
  cases hc : g.cyc with
  | true =>
    exfalso
    have e1 : nxt g (T v) = if T v + 1 = g.N then 0 else T v + 1 := by unfold nxt; rw [hc]; rfl
    have e2 : prv g (T v) = if T v = 0 then g.N - 1 else T v - 1 := by unfold prv; rw [hc]; rfl
    have b1 : nxt g (T v) < g.N := by rw [e1]; split <;> omega
    have b2 : prv g (T v) < g.N := by rw [e2]; split <;> omega
    have b3 : nxt g (T v) ≠ prv g (T v) := by rw [e1, e2]; split <;> split <;> omega
    have b4 := nxt_par t hj b1
    have b5 := prv_par t hj b2
    exact two _ _ b1 b2 b3 (by omega) (Or.inl rfl) (Or.inr rfl)
  | false =>
    refine ⟨rfl, ?_⟩
    apply Classical.byContradiction
    intro hne
    have e1 : nxt g (T v) = T v + 1 := by unfold nxt; rw [if_neg (by omega)]
    have e2 : prv g (T v) = T v - 1 := by unfold prv; rw [if_neg (by omega)]
    exact two (T v + 1) (T v - 1) (by omega) (by omega) (by omega) (by omega) (Or.inl e1.symm) (Or.inr e2.symm)

theorem go_sound (t : Truth g T P) (hr : St → Move) (out : St → α) (bad : α) :
    ∀ (f : Nat) (s : St) (acc : List α), Agree g T s →
      ∃ x, (x = bad ∨ ∃ s', Agree g T s' ∧ x = out s') ∧ x ∈ go g hr out bad f s acc := by
  intro f
  induction f with
  | zero => intro s acc _; exact ⟨bad, .inl rfl, List.mem_cons_self⟩
  | succ f ih =>
    intro s acc a
    have hbad : ∃ x, (x = bad ∨ ∃ s', Agree g T s' ∧ x = out s') ∧ x ∈ bad :: acc := ⟨bad, .inl rfl, List.mem_cons_self⟩
    unfold go
    split
    · exact ⟨out s, .inr ⟨s, a, rfl⟩, List.mem_cons_self⟩
    · rename_i j _
      split
      · rename_i hm
        obtain ⟨hj, hm⟩ := (miss'_iff s j).1 hm
        have hp := t.P_lt j hj
        have hT := t.TP j hj
        have he : emp g s (P j) = true := by rw [← a.miss _ hp, hT]; exact hm
        apply foldl_hit (b := P j / 2)
        · intro l b y hy; dsimp only; split
          · exact go_mono _ _ _ _ _ _ _ _ hy
          · exact hy
        · intro l
          have h1 : g.cellOf (j % 2) (P j / 2) = P j := by
            have := t.cell _ hp; rw [t.col _ hp, hT] at this; exact this
          have h2 := placeOK_of t a hp he
          rw [hT] at h2
          dsimp only
          rw [h1, if_pos h2]
          have h3 := Agree.place t a hp he
          rw [hT] at h3
          exact ih _ _ h3
        · apply mem_bits
          have h1 := a.cand _ hp he
          rw [emp_eq t s hp] at he
          rw [hT] at h1 he
          rw [Nat.testBit_and, h1, he]; rfl
      · exact hbad
    · rename_i v _
      dsimp only
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, has_eq] at h
        have he : emp g s v = true := h.2
        apply foldl_hit (b := T v)
        · intro l b y hy; dsimp only; split
          · exact go_mono _ _ _ _ _ _ _ _ hy
          · exact hy
        · intro l
          dsimp only
          rw [has_eq, a.cand v h.1 he, placeOK_of t a h.1 he]
          exact ih _ _ (Agree.place t a h.1 he)
        · exact numsFor_mem t a h.1 he
      · exact hbad
    · rename_i v _
      dsimp only
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, has_eq, Bool.or_eq_true, beq_iff_eq, pw_eq] at h
        have he : emp g s v = true := h.1.2
        obtain ⟨hc, hT⟩ := tip_sound t a h.1.1 he h.2
        rw [hc]
        simp only [Bool.false_eq_true, if_false]
        apply foldl_hit (b := T v)
        · intro l b y hy; dsimp only; split
          · exact go_mono _ _ _ _ _ _ _ _ hy
          · exact hy
        · intro l
          have hm : missing s (T v) = true := by rw [a.miss v h.1.1, he]
          rw [has_eq, a.cand v h.1.1 he, placeOK_of t a h.1.1 he, hm]
          exact ih _ _ (Agree.place t a h.1.1 he)
        · simp; exact hT
      · exact hbad
    · rename_i x lo hi _
      dsimp only
      split
      · rename_i h
        exfalso
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, pw_eq] at h
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hx⟩, h5⟩ := h
        rw [a.lines x hx] at h5
        have hb := load_bounds (lo := lo) (hi := hi) t s hx (by
          intro v hv he
          have hm : missing s (T v) = true := by rw [a.miss v hv, he]
          rw [missing_eq] at hm
          have low : ∀ {y k i : Nat}, y % 2 ^ k = 0 → y.testBit i = true → k ≤ i := by
            intro y k i h0 hi
            apply Classical.byContradiction
            intro hlt
            have := Nat.testBit_mod_two_pow y k i
            rw [h0, hi] at this
            simp at this; omega
          have high : ∀ {y k i : Nat}, y < 2 ^ k → y.testBit i = true → i < k := by
            intro y k i h0 hi
            apply Classical.byContradiction
            intro hlt
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
            cases hi
          unfold sel at hm
          split at hm
          · have := low h1 hm; have := high h3 hm; omega
          · have := low h2 hm; have := high h4 hm; omega)
        generalize load g T s x % 32 * (lo + 1) = A at *
        generalize load g T s x % 32 * (hi + 1) = B at *
        omega
      · exact hbad

end Go

end MagicKnight
