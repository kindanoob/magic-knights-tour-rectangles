import MagicKnight.Ends
import MagicKnight.EngineSound

/-!
# The list of ends is complete

A closed tour with equal columns is given by the number `T v` of each cell and the cell `P j` of each number.
The programs in `Ends.lean` go through all possible moves at the three outer columns and all possible numbers of the
paths. Here it is proved that they reach the ones of this tour. The result is kept in some type `β`, and `Q` says
that the result already contains what we look for.
-/

namespace MagicKnight
namespace Ends

/-- what is used about the tour -/
structure Loop (T P : Nat → Nat) : Prop where
  T_lt : ∀ v, v < 72 → T v < 72
  P_lt : ∀ j, j < 72 → P j < 72
  TP : ∀ j, j < 72 → T (P j) = j
  PT : ∀ v, v < 72 → P (T v) = v
  par : ∀ v, v < 72 → T v % 2 = cellColr v
  next : ∀ v, v < 18 → P ((T v + 1) % 72) ∈ adjTab.getD v []
  prev : ∀ v, v < 18 → P ((T v + 71) % 72) ∈ adjTab.getD v []
  cols : ∀ c, c < 3 → sumR 72 (fun v => if v / 6 = c then T v else 0) = 213

variable {T P : Nat → Nat}

theorem Loop.inj (t : Loop T P) {v w : Nat} (hv : v < 72) (hw : w < 72) (h : T v = T w) : v = w := by
  rw [← t.PT v hv, h, t.PT w hw]

theorem adj_lt : ∀ v, v < 18 → ∀ w ∈ adjTab.getD v [], w < 30 := by decide +kernel

/-! ## Sums over a path -/

/-- the numbers of the list go up by one, beginning with `x` -/
def Up (T : Nat → Nat) (x : Int) (l : List Nat) : Prop := ∀ (i v : Nat), l[i]? = some v → (T v : Int) = x + i

theorem Up.tail {x : Int} {v : Nat} {l : List Nat} (h : Up T x (v :: l)) : Up T (x + 1) l := fun i w hw => by
  have := h (i + 1) w (by simpa using hw); omega

/-- the numbers on the cells of column `c` -/
def tot (T : Nat → Nat) (c : Nat) : List Nat → Int
  | [] => 0
  | v :: l => (if v / 6 = c then (T v : Int) else 0) + tot T c l

theorem tot_append (c : Nat) (l l' : List Nat) : tot T c (l ++ l') = tot T c l + tot T c l' := by
  induction l with
  | nil => simp [tot]
  | cons v l ih => simp only [List.cons_append, tot, ih]; omega

theorem cnt_append (c : Nat) (l l' : List Nat) : cnt c (l ++ l') = cnt c l + cnt c l' := by
  induction l with
  | nil => simp [cnt]
  | cons v l ih => simp only [List.cons_append, cnt, ih]; omega

theorem off_append (c : Nat) (l l' : List Nat) : ∀ i, off c i (l ++ l') = off c i l + off c (i + l.length) l' := by
  induction l with
  | nil => intro i; simp [off]
  | cons v l ih =>
    intro i; simp only [List.cons_append, off, ih, List.length_cons]
    have : i + 1 + (l.length : Int) = i + ((l.length + 1 : Nat) : Int) := by omega
    rw [this]; omega

theorem off_shift (c : Nat) (l : List Nat) : ∀ i k : Int, off c (i + k) l = off c i l + k * cnt c l := by
  induction l with
  | nil => intro i k; simp [off, cnt]
  | cons v l ih =>
    intro i k; simp only [off, cnt]
    have : i + k + 1 = i + 1 + k := by omega
    rw [this, ih, Int.mul_add]; split <;> omega

theorem tot_up (c : Nat) (l : List Nat) : ∀ (x : Int) (i : Int), Up T (x + i) l → tot T c l = cnt c l * x + off c i l := by
  induction l with
  | nil => intro x i _; simp [tot, cnt, off]
  | cons v l ih =>
    intro x i h
    simp only [tot, cnt, off]
    have h0 := h 0 v (by simp)
    have := ih x (i + 1) (by have := h.tail; rwa [Int.add_assoc] at this)
    rw [this, Int.add_mul]; split <;> omega

/-- the sum of a list of paths -/
def sumP (f : Path → Int) : List Path → Int
  | [] => 0
  | p :: l => f p + sumP f l

theorem sumP_perm (f : Path → Int) {l l' : List Path} (h : l.Perm l') : sumP f l = sumP f l' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumP, ih]
  | swap => simp only [sumP]; omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem sumP_add (f f' : Path → Int) (l : List Path) : sumP (fun p => f p + f' p) l = sumP f l + sumP f' l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [sumP, ih]; omega

theorem sumP_congr {f f' : Path → Int} {l : List Path} (h : ∀ p ∈ l, f p = f' p) : sumP f l = sumP f' l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [sumP]; rw [h p (by simp), ih fun q hq => h q (by simp [hq])]

/-- a list without repetition that has all cells of column `c` -/
theorem tot_all (c : Nat) : ∀ (l : List Nat) (f : Nat → Nat), l.Nodup → (∀ v ∈ l, v < 72) → (∀ v, v < 72 → v ∉ l → f v = 0) →
    ((sumR 72 f : Nat) : Int) = (l.map fun v => (f v : Int)).sum
  | [], f, _, _, h => by
    have : sumR 72 f = 0 := by
      have e : sumR 72 f = sumR 72 fun _ => 0 := sumR_congr fun v hv => h v hv (by simp)
      rw [e]; rfl
    rw [this]; rfl
  | v :: l, f, hn, hl, h => by
    have hn := List.nodup_cons.1 hn
    have ih := tot_all c l (fun w => if w = v then 0 else f w) hn.2 (fun w hw => hl w (by simp [hw])) (by
      intro w hw hwl; dsimp only; split
      · rfl
      · rename_i e; exact h w hw (by simp [e, hwl]))
    have e := sumR_update (n := 72) (v := v) (w := f v) (f := f) (f' := fun w => if w = v then 0 else f w) (hl v (by simp))
      (by intro u _ hu; simp [hu]) (by simp)
    rw [e, Int.natCast_add, ih]
    have : (l.map fun w => (((if w = v then 0 else f w : Nat)) : Int)) = l.map fun w => (f w : Int) := by
      apply List.map_congr_left; intro w hw
      rw [if_neg]; intro e; subst e; exact hn.1 hw
    simp only [List.map_cons, List.sum_cons]; rw [this]; omega

theorem tot_eq (c : Nat) (l : List Nat) : tot T c l = (l.map fun v => (((if v / 6 = c then T v else 0 : Nat)) : Int)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [tot, List.map_cons, List.sum_cons, ih]; split <;> rfl

/-- the first number of a path -/
def X (T : Nat → Nat) (p : Path) : Nat := T (p.cells.headD 0)

/-- a path that is not broken by the step from 71 to 0 -/
structure Whole (T : Nat → Nat) (p : Path) : Prop where
  len : p.len = p.cells.length
  up : Up T (X T p) p.cells
  le : X T p + p.len ≤ 72
  lt : X T p < 72
  par : X T p % 2 = cellColr (p.cells.headD 0)

def lin (f : Path → Int) (l : List Step) : Int := sumP f (l.map fun s => s.p)

theorem free_cons {r : Runs} {y k x len : Nat} : free ((y, k) :: r) x len = true ↔ (x + len ≤ y ∨ y + k ≤ x) ∧ free r x len = true := by
  simp [free]

def apart (T : Nat → Nat) (p q : Path) : Prop := X T p + p.len ≤ X T q ∨ X T q + q.len ≤ X T p

/-! ## `solve` -/

section Solve

variable {β : Type} (Q : β → Prop) (emit : List (List Nat × Nat) → β → β) (bad : β → β)

theorem foldl_Q {γ : Type} (f : β → γ → β) (hf : ∀ b x, Q b → Q (f b x)) : ∀ (l : List γ) (b : β), Q b → Q (l.foldl f b)
  | [], _, h => h
  | x :: l, b, h => foldl_Q f hf l _ (hf b x h)

theorem foldl_reach {γ : Type} (f : β → γ → β) (hf : ∀ b x, Q b → Q (f b x)) {x : γ} (hx : ∀ b, Q (f b x)) :
    ∀ (l : List γ) (b : β), x ∈ l → Q (l.foldl f b)
  | [], _, h => by cases h
  | y :: l, b, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e; exact foldl_Q Q f hf l _ (hx b)
    · exact foldl_reach f hf hx l _ h

variable (hm : ∀ g b, Q b → Q (emit g b))
include hm

theorem solve_mono : ∀ (st : List Step) (r0 r1 r2 : Int) (runs : Runs) (got : List (List Nat × Nat)) (b : β), Q b →
    Q (solve emit st r0 r1 r2 runs got b)
  | [], _, _, _, _, _, b, h => by unfold solve; split; exact hm _ _ h; exact h
  | s :: l, r0, r1, r2, runs, got, b, h => by
    unfold solve; dsimp only
    split
    · split
      · exact solve_mono l _ _ _ _ _ _ h
      · exact h
    · apply foldl_Q Q _ _ _ _ h
      intro b x hb; dsimp only; split
      · exact solve_mono l _ _ _ _ _ _ hb
      · exact hb

theorem solve_sound : ∀ (st : List Step) (r0 r1 r2 : Int) (runs : Runs) (got : List (List Nat × Nat)) (b : β),
    planOK st = true → (∀ s ∈ st, Whole T s.p) → (∀ s ∈ st, free runs (X T s.p) s.p.len = true) →
    (st.map fun s => s.p).Pairwise (apart T) →
    r0 = lin (fun p => p.n0 * X T p) st → r1 = lin (fun p => p.n1 * X T p) st → r2 = lin (fun p => p.n2 * X T p) st →
    (∀ b, Q (emit ((st.map fun s => (s.p.cells, X T s.p)).reverse ++ got) b)) → Q (solve emit st r0 r1 r2 runs got b)
  | [], r0, r1, r2, _, _, b, _, _, _, _, h0, h1, h2, hQ => by
    unfold solve; rw [if_pos]
    · exact hQ b
    · subst h0; subst h1; subst h2; rfl
  | s :: l, r0, r1, r2, runs, got, b, hp, hw, hf, ha, h0, h1, h2, hQ => by
    simp only [planOK, Bool.and_eq_true] at hp
    have w := hw s (by simp)
    have f := hf s (by simp)
    simp only [List.map_cons, List.pairwise_cons] at ha
    simp only [lin, List.map_cons, sumP] at h0 h1 h2
    have next : ∀ b, Q (solve emit l (r0 - s.p.n0 * (X T s.p : Int)) (r1 - s.p.n1 * (X T s.p : Int)) (r2 - s.p.n2 * (X T s.p : Int))
        ((X T s.p, s.p.len) :: runs) ((s.p.cells, X T s.p) :: got) b) := by
      intro b
      apply solve_sound l _ _ _ _ _ b hp.2 (fun t ht => hw t (by simp [ht]))
      · intro t ht
        rw [free_cons]
        refine ⟨?_, hf t (by simp [ht])⟩
        have := ha.1 t.p (List.mem_map.2 ⟨t, ht, rfl⟩)
        unfold apart at this; omega
      · exact ha.2
      · unfold lin; omega
      · unfold lin; omega
      · unfold lin; omega
      · intro b
        have := hQ b
        simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at this
        exact this
    have hc := w.par
    unfold solve; dsimp only
    split
    · rename_i hu
      have hd : s.dot s.p ≠ 0 ∧ ∀ t ∈ l, s.dot t.p = 0 := by
        have := hp.1; rw [hu] at this
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq] at this
        exact this
      have e : s.a0 * r0 + s.a1 * r1 + s.a2 * r2 = s.dot s.p * (X T s.p : Int) := by
        have z : s.a0 * lin (fun p => p.n0 * X T p) l + s.a1 * lin (fun p => p.n1 * X T p) l + s.a2 * lin (fun p => p.n2 * X T p) l = 0 := by
          obtain ⟨_, hd⟩ := hd
          clear next hQ ha hf hw hp h0 h1 h2
          induction l with
          | nil => simp [lin, sumP]
          | cons t l ih =>
            have h1 := ih fun u hu => hd u (by simp [hu])
            have h2 := hd t (by simp)
            unfold Step.dot at h2
            simp only [lin, List.map_cons, sumP] at *
            have h3 : (s.a0 * t.p.n0 + s.a1 * t.p.n1 + s.a2 * t.p.n2) * (X T t.p : Int) = 0 := by rw [h2, Int.zero_mul]
            grind
        unfold lin at z
        unfold Step.dot
        rw [h0, h1, h2]; grind
      rw [e, Int.mul_ediv_cancel_left _ hd.1, Int.toNat_natCast, if_pos]
      · exact next b
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨Int.mul_comm _ _, by omega⟩, w.le⟩, hc⟩, f⟩
    · apply foldl_reach Q _ _ (x := X T s.p / 2) _ _ _ (List.mem_range.2 (by have := w.lt; omega))
      · intro b x hb; dsimp only; split
        · exact solve_mono Q emit hm l _ _ _ _ _ _ hb
        · exact hb
      · intro b
        have e : 2 * (X T s.p / 2) + cellColr (s.p.cells.headD 0) = X T s.p := by omega
        rw [e, if_pos]
        · exact next b
        · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨w.le, f⟩

end Solve

/-! ## `number` -/

/-- the cells of the paths with their first numbers -/
structure GoodGot (T : Nat → Nat) (got : List (List Nat × Nat)) : Prop where
  nodup : (got.flatMap fun y => y.1).Nodup
  val : ∀ y ∈ got, ∀ i v, y.1[i]? = some v → v < 30 ∧ T v = if y.2 + i < 72 then y.2 + i else y.2 + i - 72

theorem GoodGot.perm {T : Nat → Nat} {g g' : List (List Nat × Nat)} (h : GoodGot T g) (p : g'.Perm g) : GoodGot T g' :=
  ⟨(p.flatMap_right _).nodup_iff.2 h.nodup, fun y hy => h.val y (p.mem_iff.1 hy)⟩

/-- the paths of a tour -/
structure Paths (T : Nat → Nat) (ls : List (List Nat)) : Prop where
  nodup : ls.flatten.Nodup
  all : ∀ v, v < 18 → v ∈ ls.flatten
  lt : ∀ v ∈ ls.flatten, v < 30
  ne : ∀ l ∈ ls, l ≠ []
  up : ∀ l ∈ ls, ∀ i v, l[i]? = some v → T v = (T (l.headD 0) + i) % 72
  len : ∀ l ∈ ls, l.length ≤ 72

theorem headD_mem {l : List Nat} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons v l => simp

section Number

variable {β : Type} (Q : β → Prop) (emit : List (List Nat × Nat) → β → β) (bad : β → β)
variable (hm : ∀ g b, Q b → Q (emit g b)) (hb : ∀ b, Q (bad b)) (hQ : ∀ g b, GoodGot T g → Q (emit g b))

theorem base_eq (c : Nat) (ps : List Path) : base c ps = sumP (fun p => if c = 0 then p.o0 else if c = 1 then p.o1 else p.o2) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [base, sumP, ih]

theorem sum_paths (t : Loop T P) {ls : List (List Nat)} (h : Paths T ls) {c : Nat} (hc : c < 3) :
    sumP (fun p => tot T c p.cells) (ls.map mkPath) = 213 := by
  have e : ∀ ls : List (List Nat), sumP (fun p => tot T c p.cells) (ls.map mkPath) = tot T c ls.flatten := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons, sumP, List.flatten_cons, tot_append, ih, mkPath]
  rw [e, tot_eq, ← tot_all c _ (fun v => if v / 6 = c then T v else 0) h.nodup (fun v hv => by have := h.lt v hv; omega), t.cols c hc]
  · rfl
  · intro v _ hv
    rw [if_neg]; intro e; exact hv (h.all v (by omega))

theorem Paths.good {ls : List (List Nat)} (h : Paths T ls) (t : Loop T P) :
    GoodGot T ((ls.map mkPath).map fun p => (p.cells, X T p)) := by
  refine ⟨?_, ?_⟩
  · have e : ((ls.map mkPath).map fun p => (p.cells, X T p)).flatMap (fun y => y.1) = ls.flatten := by
      clear h
      induction ls with
      | nil => rfl
      | cons l ls ih => simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, ih, mkPath]
    rw [e]; exact h.nodup
  · intro y hy i v hv
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hy
    obtain ⟨l, hl, e'⟩ := List.mem_map.1 hp
    subst e'; subst e
    have hv : l[i]? = some v := hv
    have h1 := h.up l hl i v hv
    have h2 : v ∈ l := List.mem_of_getElem? hv
    have h3 := h.lt _ (List.mem_flatten.2 ⟨l, hl, headD_mem (h.ne l hl)⟩)
    have h4 := t.T_lt (l.headD 0) (by omega)
    have h5 := h.len l hl
    have h6 : i < l.length := by
      rcases Nat.lt_or_ge i l.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hv; cases hv
    refine ⟨h.lt v (List.mem_flatten.2 ⟨l, hl, h2⟩), ?_⟩
    show T v = if T (l.headD 0) + i < 72 then T (l.headD 0) + i else T (l.headD 0) + i - 72
    split <;> omega

/-- a path that does not meet the step from 71 to 0 -/
theorem Paths.whole {ls : List (List Nat)} (h : Paths T ls) (t : Loop T P) {l : List Nat} (hl : l ∈ ls) (h72 : T (l.headD 0) + l.length ≤ 72) :
    Whole T (mkPath l) := by
  have h3 := h.lt _ (List.mem_flatten.2 ⟨l, hl, headD_mem (h.ne l hl)⟩)
  refine ⟨rfl, ?_, h72, t.T_lt (l.headD 0) (by omega), t.par (l.headD 0) (by omega)⟩
  intro i v hv
  have hv : l[i]? = some v := hv
  have h1 := h.up l hl i v hv
  have h6 : i < l.length := by
    rcases Nat.lt_or_ge i l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hv; cases hv
  show (T v : Int) = ((T (l.headD 0) : Nat) : Int) + i
  rw [Nat.mod_eq_of_lt (by omega)] at h1; omega

/-- paths without a common cell have different numbers -/
theorem apart_of (t : Loop T P) {p q : Path} (hp : Whole T p) (hq : Whole T q) (h : ∀ v, v ∈ p.cells → v ∈ q.cells → False)
    (hp' : ∀ v ∈ p.cells, v < 72) (hq' : ∀ v ∈ q.cells, v < 72) (np : p.cells ≠ []) (nq : q.cells ≠ []) : apart T p q := by
  apply Classical.byContradiction; intro ha
  unfold apart at ha
  have np := List.length_pos_iff.2 np
  have nq := List.length_pos_iff.2 nq
  rw [← hp.len] at np; rw [← hq.len] at nq
  have key : ∀ y, X T p ≤ y → y < X T p + p.len → X T q ≤ y → y < X T q + q.len → False := by
    intro y a1 a2 a3 a4
    rw [hp.len] at a2; rw [hq.len] at a4
    have i1 : y - X T p < p.cells.length := by omega
    have i2 : y - X T q < q.cells.length := by omega
    have e1 := hp.up _ _ (List.getElem?_eq_getElem i1)
    have e2 := hq.up _ _ (List.getElem?_eq_getElem i2)
    have : T p.cells[y - X T p] = T q.cells[y - X T q] := by omega
    have := t.inj (hp' _ (List.getElem_mem i1)) (hq' _ (List.getElem_mem i2)) this
    exact h _ (List.getElem_mem i1) (this ▸ List.getElem_mem i2)
  rcases Nat.le_total (X T p) (X T q) with h | h
  · exact key (X T q) h (by omega) (by omega) (by omega)
  · exact key (X T p) (by omega) (by omega) h (by omega)

include hm hQ in
theorem run_plan {ps : List Path} {got : List (List Nat × Nat)} {runs : Runs} {r0 r1 r2 : Int} {pl : List Step}
    (hpl : (planOK pl && (pl.map fun s => s.p).isPerm ps) = true) (hw : ∀ p ∈ ps, Whole T p) (ha : ps.Pairwise (apart T))
    (hf : ∀ p ∈ ps, free runs (X T p) p.len = true)
    (h0 : r0 = sumP (fun p => p.n0 * X T p) ps) (h1 : r1 = sumP (fun p => p.n1 * X T p) ps) (h2 : r2 = sumP (fun p => p.n2 * X T p) ps)
    (hg : GoodGot T (ps.map (fun p => (p.cells, X T p)) ++ got)) (b : β) : Q (solve emit pl r0 r1 r2 runs got b) := by
  simp only [Bool.and_eq_true, List.isPerm_iff] at hpl
  have hp := hpl.2
  have mem : ∀ s ∈ pl, s.p ∈ ps := fun s hs => hp.mem_iff.1 (List.mem_map.2 ⟨s, hs, rfl⟩)
  apply solve_sound Q emit hm pl _ _ _ _ _ b hpl.1 (fun s hs => hw _ (mem s hs)) (fun s hs => hf _ (mem s hs))
  · exact (hp.pairwise_iff (fun {a b} h => by unfold apart at *; omega)).2 ha
  · rw [h0]; exact (sumP_perm _ hp).symm
  · rw [h1]; exact (sumP_perm _ hp).symm
  · rw [h2]; exact (sumP_perm _ hp).symm
  · intro b
    apply hQ
    refine hg.perm (List.Perm.append_right _ ((List.reverse_perm _).trans ?_))
    have := hp.map fun p => (p.cells, X T p)
    rw [List.map_map] at this
    exact this

theorem picks_mem {γ : Type} : ∀ (l : List γ) (x : γ), x ∈ l → ∃ r, (x, r) ∈ picks l ∧ l.Perm (x :: r)
  | [], _, h => by cases h
  | y :: l, x, h => by
    by_cases e : x = y
    · subst e; exact ⟨l, by simp [picks], .refl _⟩
    · obtain ⟨r, h1, h2⟩ := picks_mem l x (by simpa [e] using h)
      refine ⟨y :: r, ?_, (h2.cons y).trans (.swap ..)⟩
      simp only [picks]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h1, rfl⟩)

theorem pairwise_paths {ls : List (List Nat)} (h : ls.flatten.Nodup) : (ls.map mkPath).Pairwise fun p q => ∀ v, v ∈ p.cells → v ∈ q.cells → False := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatten_cons, List.nodup_append] at h
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih h.2.1⟩
    intro q hq v hv hv'
    obtain ⟨l', hl', e⟩ := List.mem_map.1 hq
    subst e
    exact h.2.2 v hv v (List.mem_flatten.2 ⟨l', hl', hv'⟩) rfl

theorem mkPath_n (l : List Nat) : (mkPath l).n0 = cnt 0 l ∧ (mkPath l).n1 = cnt 1 l ∧ (mkPath l).n2 = cnt 2 l := ⟨rfl, rfl, rfl⟩

/-- the numbers of a path with the step from 71 to 0 -/
theorem tot_broken {ls : List (List Nat)} (h : Paths T ls) (t : Loop T P) {l : List Nat} (hl : l ∈ ls) (h72 : 72 < T (l.headD 0) + l.length) (c : Nat) :
    tot T c l = cnt c l * (T (l.headD 0) : Int) + off c 0 l - 72 * cnt c (l.drop (72 - T (l.headD 0))) := by
  have h3 := h.lt _ (List.mem_flatten.2 ⟨l, hl, headD_mem (h.ne l hl)⟩)
  have h4 := t.T_lt (l.headD 0) (by omega)
  have h5 := h.len l hl
  have up := h.up l hl
  generalize T (l.headD 0) = x at *
  have hk : 72 - x ≤ l.length := by omega
  have e := List.take_append_drop (72 - x) l
  generalize ha : l.take (72 - x) = a at *
  generalize hd : l.drop (72 - x) = d at *
  have la : a.length = 72 - x := by rw [← ha, List.length_take]; omega
  have ld : d.length = l.length - (72 - x) := by rw [← hd, List.length_drop]
  have ua : Up T (x + 0) a := by
    intro i v hv
    have hi : i < a.length := by
      rcases Nat.lt_or_ge i a.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hv; cases hv
    have := up i v (by rw [← e, List.getElem?_append_left hi]; exact hv)
    omega
  have ud : Up T (0 + 0) d := by
    intro i v hv
    have hi : i < d.length := by
      rcases Nat.lt_or_ge i d.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hv; cases hv
    have := up (a.length + i) v (by rw [← e, List.getElem?_append_right (by omega)]; simpa using hv)
    omega
  have t1 := tot_up c a x 0 ua
  have t2 := tot_up c d 0 0 ud
  have t3 := off_shift c d 0 (a.length : Int)
  rw [← e, tot_append, cnt_append, off_append, t1, t2, t3, la]
  have : ((72 - x : Nat) : Int) = 72 - (x : Int) := by omega
  rw [this]; grind

include hm hb hQ in
theorem number_sound (t : Loop T P) {ls : List (List Nat)} (h : Paths T ls) (b : β) : Q (number emit bad (ls.map mkPath) b) := by
  have G := h.good t
  have mono : ∀ (b : β) (q : Path × List Path), Q b → Q (
      let pl := plan q.2
      if planOK pl && (pl.map fun s => s.p).isPerm q.2 then
        (List.range (q.1.len - 1)).foldl (fun acc i =>
          let t := i + 1
          let x := 72 - t
          if x % 2 = cellColr (q.1.cells.headD 0) then
            let xi : Int := x
            let tl := q.1.cells.drop t
            solve emit pl (213 - base 0 (ls.map mkPath) - q.1.n0 * xi + 72 * cnt 0 tl) (213 - base 1 (ls.map mkPath) - q.1.n1 * xi + 72 * cnt 1 tl)
              (213 - base 2 (ls.map mkPath) - q.1.n2 * xi + 72 * cnt 2 tl) [(x, t), (0, q.1.len - t)] [(q.1.cells, x)] acc
          else acc) b
      else bad b) := by
    intro b q hq; dsimp only; split
    · apply foldl_Q Q _ _ _ _ hq
      intro b i hb; dsimp only; split
      · exact solve_mono Q emit hm _ _ _ _ _ _ _ hb
      · exact hb
    · exact hb _
  have S := fun c (hc : c < 3) => sum_paths t h hc
  by_cases hall : ∀ l ∈ ls, T (l.headD 0) + l.length ≤ 72
  · -- no path has the step from 71 to 0
    have W : ∀ p ∈ ls.map mkPath, Whole T p := by
      intro p hp; obtain ⟨l, hl, e⟩ := List.mem_map.1 hp; subst e; exact h.whole t hl (hall l hl)
    have A : (ls.map mkPath).Pairwise (apart T) := by
      have := pairwise_paths h.nodup
      refine List.Pairwise.imp_of_mem ?_ this
      intro p q hp hq hd
      obtain ⟨l, hl, e⟩ := List.mem_map.1 hp; obtain ⟨l', hl', e'⟩ := List.mem_map.1 hq
      subst e; subst e'
      exact apart_of t (W _ hp) (W _ hq) hd (fun v hv => by have := h.lt v (List.mem_flatten.2 ⟨l, hl, hv⟩); omega)
        (fun v hv => by have := h.lt v (List.mem_flatten.2 ⟨l', hl', hv⟩); omega) (h.ne l hl) (h.ne l' hl')
    have E : ∀ (c : Nat) (n o : Path → Int), c < 3 → (∀ l, n (mkPath l) = cnt c l) → (∀ l, o (mkPath l) = off c 0 l) →
        213 - sumP o (ls.map mkPath) = sumP (fun p => n p * X T p) (ls.map mkPath) := by
      intro c n o hc hn ho
      rw [← S c hc, sumP_congr (f' := fun p => n p * X T p + o p), sumP_add]
      · omega
      · intro p hp
        obtain ⟨l, hl, e⟩ := List.mem_map.1 hp
        have := (W p hp).up
        subst e
        rw [hn, ho]
        have := tot_up c l (X T (mkPath l)) 0 (by rw [Int.add_zero]; exact this)
        exact this
    unfold number; dsimp only
    refine foldl_Q Q _ mono _ _ ?_
    split
    · rename_i hpl
      apply run_plan Q emit hm hQ hpl W A (fun _ _ => rfl)
      · rw [base_eq]; exact E 0 _ _ (by omega) (fun _ => rfl) (fun _ => rfl)
      · rw [base_eq]; exact E 1 _ _ (by omega) (fun _ => rfl) (fun _ => rfl)
      · rw [base_eq]; exact E 2 _ _ (by omega) (fun _ => rfl) (fun _ => rfl)
      · rw [List.append_nil]; exact G
    · exact hb _
  · -- one path has it
    have : ∃ l, l ∈ ls ∧ 72 < T (l.headD 0) + l.length := by
      apply Classical.byContradiction; intro hn; apply hall; intro l hl
      apply Classical.byContradiction; intro hh; exact hn ⟨l, hl, by omega⟩
    obtain ⟨l, hl, h72⟩ := this
    obtain ⟨rest, hr1, hr2⟩ := picks_mem (ls.map mkPath) (mkPath l) (List.mem_map.2 ⟨l, hl, rfl⟩)
    have h3 := h.lt _ (List.mem_flatten.2 ⟨l, hl, headD_mem (h.ne l hl)⟩)
    have hx := t.T_lt (l.headD 0) (by omega)
    have hlen := h.len l hl
    have D := (hr2.pairwise_iff (R := fun p q => ∀ v, v ∈ p.cells → v ∈ q.cells → False) (fun {a b} h v h1 h2 => h v h2 h1)).1 (pairwise_paths h.nodup)
    rw [List.pairwise_cons] at D
    -- where the numbers 0, …, and x, …, 71 are
    have inl : ∀ y, y < 72 → (T (l.headD 0) ≤ y ∨ y < T (l.headD 0) + l.length - 72) → P y ∈ l := by
      intro y hy hc
      have : ∃ i, i < l.length ∧ (T (l.headD 0) + i) % 72 = y := by
        rcases hc with hc | hc
        · exact ⟨y - T (l.headD 0), by omega, by omega⟩
        · exact ⟨y + 72 - T (l.headD 0), by omega, by omega⟩
      obtain ⟨i, hi, e⟩ := this
      have e1 := h.up l hl i _ (List.getElem?_eq_getElem hi)
      have hm : l[i] ∈ l := List.getElem_mem hi
      have : l[i] < 30 := h.lt _ (List.mem_flatten.2 ⟨l, hl, hm⟩)
      have : P y = l[i] := by rw [← e, ← e1]; exact t.PT _ (by omega)
      rw [this]; exact hm
    have mem : ∀ p ∈ rest, ∃ l', l' ∈ ls ∧ mkPath l' = p := fun p hp =>
      List.mem_map.1 (hr2.mem_iff.2 (List.mem_cons_of_mem _ hp))
    -- numbers of the other paths
    have oth : ∀ p ∈ rest, ∀ v ∈ p.cells, T v < T (l.headD 0) ∧ T (l.headD 0) + l.length - 72 ≤ T v := by
      intro p hp v hv
      obtain ⟨l', hl', e⟩ := mem p hp; subst e
      have hv30 := h.lt v (List.mem_flatten.2 ⟨l', hl', hv⟩)
      have hTv := t.T_lt v (by omega)
      apply Classical.byContradiction; intro hc
      have := inl (T v) hTv (by omega)
      rw [t.PT v (by omega)] at this
      exact D.1 _ hp v this hv
    have W : ∀ p ∈ rest, Whole T p := by
      intro p hp
      obtain ⟨l', hl', e⟩ := mem p hp
      have o := oth p hp
      subst e
      apply h.whole t hl'
      apply Classical.byContradiction; intro hc
      have hx' := h.lt _ (List.mem_flatten.2 ⟨l', hl', headD_mem (h.ne l' hl')⟩)
      have hx' := t.T_lt (l'.headD 0) (by omega)
      have hi : 72 - T (l'.headD 0) < l'.length := by omega
      have e1 := h.up l' hl' _ _ (List.getElem?_eq_getElem hi)
      have := o _ (List.getElem_mem hi)
      omega
    have A : rest.Pairwise (apart T) := by
      refine List.Pairwise.imp_of_mem ?_ D.2
      intro p q hp hq hd
      obtain ⟨l1, hl1, e⟩ := mem p hp; obtain ⟨l2, hl2, e'⟩ := mem q hq
      have w1 := W _ hp; have w2 := W _ hq
      subst e; subst e'
      exact apart_of t w1 w2 hd (fun v hv => by have := h.lt v (List.mem_flatten.2 ⟨l1, hl1, hv⟩); omega)
        (fun v hv => by have := h.lt v (List.mem_flatten.2 ⟨l2, hl2, hv⟩); omega) (h.ne l1 hl1) (h.ne l2 hl2)
    have F : ∀ p ∈ rest, free [(T (l.headD 0), 72 - T (l.headD 0)), (0, l.length - (72 - T (l.headD 0)))] (X T p) p.len = true := by
      intro p hp
      have w := W p hp
      have o := oth p hp
      have hne : 0 < p.cells.length := by
        obtain ⟨l', hl', e⟩ := mem p hp; subst e; exact List.length_pos_iff.2 (h.ne l' hl')
      have a1 := o _ (List.getElem_mem hne)
      have a2 := o _ (List.getElem_mem (show p.cells.length - 1 < p.cells.length by omega))
      have b1 := w.up _ _ (List.getElem?_eq_getElem hne)
      have b2 := w.up _ _ (List.getElem?_eq_getElem (show p.cells.length - 1 < p.cells.length by omega))
      have := w.len
      simp only [free, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega
    have E : ∀ (c : Nat) (n o : Path → Int), c < 3 → (∀ l, n (mkPath l) = cnt c l) → (∀ l, o (mkPath l) = off c 0 l) →
        213 - sumP o (ls.map mkPath) - n (mkPath l) * ((T (l.headD 0) : Nat) : Int) + 72 * cnt c (l.drop (72 - T (l.headD 0))) =
          sumP (fun p => n p * X T p) rest := by
      intro c n o hc hn ho
      have s1 := S c hc
      rw [sumP_perm _ hr2] at s1 ⊢
      simp only [sumP] at s1 ⊢
      rw [sumP_congr (f' := fun p => n p * X T p + o p), sumP_add] at s1
      · have := tot_broken h t hl h72 c
        have e : (mkPath l).cells = l := rfl
        rw [e, this] at s1
        rw [hn, ho]; omega
      · intro p hp
        have u := (W p hp).up
        obtain ⟨l', hl', e⟩ := mem p hp
        subst e
        rw [hn, ho]
        exact tot_up c l' (X T (mkPath l')) 0 (by rw [Int.add_zero]; exact u)
    unfold number; dsimp only
    refine foldl_reach Q _ mono (x := (mkPath l, rest)) ?_ _ _ hr1
    intro b; dsimp only; split
    · rename_i hpl
      refine foldl_reach Q _ ?_ (x := 71 - T (l.headD 0)) ?_ _ _ (List.mem_range.2 (by show _ < l.length - 1; omega))
      · intro b i hb; dsimp only; split
        · exact solve_mono Q emit hm _ _ _ _ _ _ _ hb
        · exact hb
      · intro b
        have e1 : 71 - T (l.headD 0) + 1 = 72 - T (l.headD 0) := by omega
        have e2 : 72 - (72 - T (l.headD 0)) = T (l.headD 0) := by omega
        rw [e1, e2, if_pos (show T (l.headD 0) % 2 = cellColr ((mkPath l).cells.headD 0) from t.par (l.headD 0) (by omega))]
        apply run_plan Q emit hm hQ hpl W A F
        · rw [base_eq]; exact E 0 _ _ (by omega) (fun _ => rfl) (fun _ => rfl)
        · rw [base_eq]; exact E 1 _ _ (by omega) (fun _ => rfl) (fun _ => rfl)
        · rw [base_eq]; exact E 2 _ _ (by omega) (fun _ => rfl) (fun _ => rfl)
        · refine G.perm ?_
          have := (hr2.map fun p => (p.cells, X T p)).symm
          refine List.Perm.trans ?_ this
          exact (List.perm_append_comm (l₁ := rest.map fun p => (p.cells, X T p)) (l₂ := [(l, T (l.headD 0))]))
    · exact hb _

end Number

/-! ## The moves -/

/-- `sc` and `pd` say of some cells which cell comes next and which one before, and they are right -/
structure Arr (T P : Nat → Nat) (sc pd : Array Nat) : Prop where
  ssize : sc.size = 30
  psize : pd.size = 30
  next : ∀ v, v < 30 → sc.getD v U ≠ U → sc.getD v U < 30 ∧ sc.getD v U = P ((T v + 1) % 72) ∧ pd.getD (sc.getD v U) U = v
  prev : ∀ v, v < 30 → pd.getD v U ≠ U → pd.getD v U < 30 ∧ pd.getD v U = P ((T v + 71) % 72) ∧ sc.getD (pd.getD v U) U = v

theorem Arr.lt_of {sc pd : Array Nat} (a : Arr T P sc pd) {v : Nat} (h : sc.getD v U ≠ U) : v < 30 := by
  apply Classical.byContradiction; intro hn
  apply h; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by have := a.ssize; omega)]; rfl

theorem follow_spec (t : Loop T P) {sc pd : Array Nat} (a : Arr T P sc pd) : ∀ (f v i w : Nat), v < 30 → (follow sc f v)[i]? = some w →
    w < 30 ∧ T w = (T v + i) % 72
  | 0, v, i, w, _, h => by simp [follow] at h
  | f + 1, v, i, w, hv, h => by
    unfold follow at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      have := t.T_lt v (by omega); exact ⟨hv, by omega⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      split at h
      · simp at h
      · rename_i hU
        have n := a.next v hv hU
        obtain ⟨h1, h2⟩ := follow_spec t a f _ i w n.1 h
        refine ⟨h1, ?_⟩
        rw [h2, n.2.1, t.TP _ (Nat.mod_lt _ (by omega))]; omega

theorem follow_len (sc : Array Nat) : ∀ (f v : Nat), (follow sc f v).length ≤ f
  | 0, _ => by simp [follow]
  | f + 1, v => by
    unfold follow; simp only [List.length_cons]; split
    · simp
    · have := follow_len sc f (sc.getD v U); omega

/-- the way through the tour does not come back after few steps -/
theorem returns_false (t : Loop T P) {sc pd : Array Nat} (a : Arr T P sc pd) {v0 : Nat} (h0 : v0 < 30) : ∀ (f v k : Nat), v < 30 →
    T v = (T v0 + k) % 72 → k + f < 72 → returns sc v0 f v = false
  | 0, _, _, _, _, _ => rfl
  | f + 1, v, k, hv, h, hk => by
    unfold returns; dsimp only
    split
    · rfl
    · rename_i hU
      have n := a.next v hv hU
      have e : T (sc.getD v U) = (T v0 + (k + 1)) % 72 := by
        rw [n.2.1, t.TP _ (Nat.mod_lt _ (by omega))]; omega
      rw [returns_false t a h0 f _ (k + 1) n.1 e (by omega), Bool.or_false, beq_eq_false_iff_ne]
      intro hh; rw [hh] at e
      have := t.T_lt v0 (by omega); omega

theorem nodupB_sound : ∀ {l : List Nat}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_contains] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, nodupB_sound h.2⟩
    have h1 := h.1
    rw [List.contains_iff_mem.2 hx] at h1; cases h1

section Shapes

variable {β : Type} (Q : β → Prop) (emit : List (List Nat × Nat) → β → β) (bad : β → β)

theorem number_mono (hm : ∀ g b, Q b → Q (emit g b)) (hb : ∀ b, Q b → Q (bad b)) (ps : List Path) (b : β) (h : Q b) : Q (number emit bad ps b) := by
  unfold number; dsimp only
  apply foldl_Q Q
  · intro b q hq; dsimp only; split
    · apply foldl_Q Q _ _ _ _ hq
      intro b i hb; dsimp only; split
      · exact solve_mono Q emit hm _ _ _ _ _ _ _ hb
      · exact hb
    · exact hb _ hq
  · split
    · exact solve_mono Q emit hm _ _ _ _ _ _ _ h
    · exact hb _ h

theorem leaf_mono (hm : ∀ g b, Q b → Q (emit g b)) (hb : ∀ b, Q b → Q (bad b)) (sc pd : Array Nat) (b : β) (h : Q b) : Q (leaf emit bad sc pd b) := by
  unfold leaf; dsimp only
  split
  · split
    · exact number_mono Q emit bad hm hb _ _ h
    · exact hb _ h
  · split
    · exact h
    · exact hb _ h

theorem leaf_sound (t : Loop T P) (hm : ∀ g b, Q b → Q (emit g b)) (hb : ∀ b, Q (bad b)) (hQ : ∀ g b, GoodGot T g → Q (emit g b))
    {sc pd : Array Nat} (a : Arr T P sc pd) (b : β) : Q (leaf emit bad sc pd b) := by
  unfold leaf; dsimp only
  generalize hs : (List.range 30).filter (fun v => pd.getD v U == U && sc.getD v U != U) = starts
  have hs' : ∀ v ∈ starts, v < 30 := by
    intro v hv; rw [← hs] at hv; exact List.mem_range.1 (List.mem_filter.1 hv).1
  split
  · rename_i hall
    split
    · rename_i hn
      apply number_sound Q emit bad hm hb hQ t
      have F : ∀ l ∈ starts.map (follow sc 31), ∃ v, v < 30 ∧ l = follow sc 31 v ∧ l.headD 0 = v := by
        intro l hl
        obtain ⟨v, hv, e⟩ := List.mem_map.1 hl
        exact ⟨v, hs' v hv, e.symm, by subst e; unfold follow; rfl⟩
      refine ⟨nodupB_sound hn, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        have := List.all_eq_true.1 hall v (List.mem_range.2 hv)
        exact List.elem_iff.1 this
      · intro v hv
        obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
        obtain ⟨u, hu, e, _⟩ := F l hl
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hvl
        rw [e] at hi; exact (follow_spec t a _ _ _ _ hu hi).1
      · intro l hl
        obtain ⟨u, hu, e, _⟩ := F l hl
        rw [e]; unfold follow; simp
      · intro l hl i v hv
        obtain ⟨u, hu, e, e'⟩ := F l hl
        rw [e']; rw [e] at hv; exact (follow_spec t a _ _ _ _ hu hv).2
      · intro l hl
        obtain ⟨u, hu, e, _⟩ := F l hl
        rw [e]; have := follow_len sc 31 u; omega
    · exact hb _
  · split
    · rename_i hr
      exfalso
      obtain ⟨v, hv, h⟩ := List.any_eq_true.1 hr
      have hv := List.mem_range.1 hv
      rw [returns_false t a (v0 := v) (by omega) 40 v 0 (by omega) (by have := t.T_lt v (by omega); omega) (by omega)] at h
      cases h
    · exact hb _

theorem getD_setA (a : Array Nat) (i x j : Nat) (hi : i < a.size) : (a.setIfInBounds i x).getD j U = if i = j then x else a.getD j U := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split
  · simp
  · rfl

/-- the step from `v` to `w` is put in -/
theorem Arr.add (t : Loop T P) {sc pd : Array Nat} (a : Arr T P sc pd) {v w : Nat} (hv : v < 30) (hw : w < 30) (h : w = P ((T v + 1) % 72))
    (h1 : sc.getD v U = U) (h2 : pd.getD w U = U) : Arr T P (sc.setIfInBounds v w) (pd.setIfInBounds w v) := by
  have e : v = P ((T w + 71) % 72) := by
    rw [h, t.TP _ (Nat.mod_lt _ (by omega))]
    have := t.T_lt v (by omega)
    have : ((T v + 1) % 72 + 71) % 72 = T v := by omega
    rw [this, t.PT v (by omega)]
  have hvU : v ≠ U := by unfold U; omega
  have hwU : w ≠ U := by unfold U; omega
  refine ⟨by simp [a.ssize], by simp [a.psize], ?_, ?_⟩
  · intro u hu
    rw [getD_setA _ _ _ _ (by rw [a.ssize]; exact hv)]
    split
    · rename_i e'; subst e'; intro _
      exact ⟨hw, h, by rw [getD_setA _ _ _ _ (by rw [a.psize]; exact hw), if_pos rfl]⟩
    · intro hs
      have n := a.next u hu hs
      refine ⟨n.1, n.2.1, ?_⟩
      rw [getD_setA _ _ _ _ (by rw [a.psize]; exact hw), if_neg]
      · exact n.2.2
      · intro e'; rw [← e', h2] at n; have := n.2.2; unfold U at this; omega
  · intro u hu
    rw [getD_setA _ _ _ _ (by rw [a.psize]; exact hw)]
    split
    · rename_i e'; subst e'; intro _
      exact ⟨hv, e, by rw [getD_setA _ _ _ _ (by rw [a.ssize]; exact hv), if_pos rfl]⟩
    · intro hs
      have n := a.prev u hu hs
      refine ⟨n.1, n.2.1, ?_⟩
      rw [getD_setA _ _ _ _ (by rw [a.ssize]; exact hv), if_neg]
      · exact n.2.2
      · intro e'; rw [← e', h1] at n; have := n.2.2; unfold U at this; omega

variable (fin : Array Nat → Array Nat → β → β)

theorem shapes_mono (hm : ∀ sc pd b, Q b → Q (fin sc pd b)) : ∀ (ts : List (Nat × Bool)) (sc pd : Array Nat) (b : β), Q b → Q (shapes fin ts sc pd b)
  | [], _, _, b, h => hm _ _ _ h
  | (v, true) :: ts, sc, pd, b, h => by
    unfold shapes; split
    · apply foldl_Q Q _ _ _ _ h
      intro b w hb; split
      · exact shapes_mono hm ts _ _ _ hb
      · exact hb
    · exact shapes_mono hm ts _ _ _ h
  | (v, false) :: ts, sc, pd, b, h => by
    unfold shapes; split
    · apply foldl_Q Q _ _ _ _ h
      intro b w hb; split
      · exact shapes_mono hm ts _ _ _ hb
      · exact hb
    · exact shapes_mono hm ts _ _ _ h

theorem shapes_sound (t : Loop T P) (hm : ∀ sc pd b, Q b → Q (fin sc pd b)) (hf : ∀ sc pd b, Arr T P sc pd → Q (fin sc pd b)) :
    ∀ (ts : List (Nat × Bool)) (sc pd : Array Nat) (b : β), (∀ x ∈ ts, x.1 < 18) → Arr T P sc pd → Q (shapes fin ts sc pd b)
  | [], _, _, _, _, a => hf _ _ _ a
  | (v, true) :: ts, sc, pd, b, h18, a => by
    have hv : v < 18 := h18 (v, true) (by simp)
    have h18' : ∀ x ∈ ts, x.1 < 18 := fun x hx => h18 x (by simp [hx])
    unfold shapes; split
    · rename_i hs
      have hw := t.next v hv
      have hw30 := adj_lt v hv _ hw
      apply foldl_reach Q _ _ _ _ _ hw
      · intro b w hb; split
        · exact shapes_mono Q fin hm ts _ _ _ hb
        · exact hb
      · intro b
        have hp : pd.getD (P ((T v + 1) % 72)) U = U := by
          apply Classical.byContradiction; intro hp
          have n := a.prev _ hw30 hp
          have e : ((T v + 1) % 72 + 71) % 72 = T v := by have := t.T_lt v (by omega); omega
          rw [t.TP _ (Nat.mod_lt _ (by omega)), e, t.PT v (by omega)] at n
          rw [n.2.1, hs] at n; have := n.2.2; unfold U at this; omega
        rw [if_pos hp]
        exact shapes_sound t hm hf ts _ _ _ h18' (a.add t (by omega) hw30 rfl hs hp)
    · exact shapes_sound t hm hf ts _ _ _ h18' a
  | (v, false) :: ts, sc, pd, b, h18, a => by
    have hv : v < 18 := h18 (v, false) (by simp)
    have h18' : ∀ x ∈ ts, x.1 < 18 := fun x hx => h18 x (by simp [hx])
    unfold shapes; split
    · rename_i hs
      have hw := t.prev v hv
      have hw30 := adj_lt v hv _ hw
      apply foldl_reach Q _ _ _ _ _ hw
      · intro b w hb; split
        · exact shapes_mono Q fin hm ts _ _ _ hb
        · exact hb
      · intro b
        have e : ((T v + 71) % 72 + 1) % 72 = T v := by have := t.T_lt v (by omega); omega
        have hp : sc.getD (P ((T v + 71) % 72)) U = U := by
          apply Classical.byContradiction; intro hp
          have n := a.next _ hw30 hp
          rw [t.TP _ (Nat.mod_lt _ (by omega)), e, t.PT v (by omega)] at n
          rw [n.2.1, hs] at n; have := n.2.2; unfold U at this; omega
        rw [if_pos hp]
        exact shapes_sound t hm hf ts _ _ _ h18' (a.add t hw30 (by omega)
          (by rw [t.TP _ (Nat.mod_lt _ (by omega)), e, t.PT v (by omega)]) hp hs)
    · exact shapes_sound t hm hf ts _ _ _ h18' a

theorem Arr.empty : Arr T P (Array.replicate 30 U) (Array.replicate 30 U) := by
  have : ∀ v, (Array.replicate 30 U).getD v U = U := by
    intro v; rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  exact ⟨by simp, by simp, fun v _ h => absurd (this v) h, fun v _ h => absurd (this v) h⟩

theorem tasks_lt : ∀ x ∈ tasks, x.1 < 18 := by decide

end Shapes

end Ends
end MagicKnight
