import MagicKnight.Join
import MagicKnight.EndsSound
import MagicKnight.Four

/-!
# There is no closed magic tour on `6 × 12`, if the search finds none

The left end of a tour is in the list of ends, and so is the right end after a turn by 180 degrees. The search
compares every pair of ends. Here it is proved that it would find the tour.
-/

namespace MagicKnight
namespace Join
open Ends

/-- the numbers and cells of a closed magic tour -/
structure Side (T P : Nat → Nat) : Prop where
  t : Truth g12 T P
  a : Agree g12 T start12
  nb : ∀ j j', j < 72 → j' < 72 → Nb g12 j j' → P j' / 6 ≤ P j / 6 + 2 ∧ (P j < 18 → P j' ∈ adjTab.getD (P j) [])

variable {T P : Nat → Nat}

theorem gN : g12.N = 72 := rfl
theorem gL : g12.L = 18 := rfl

/-! ## Facts about the board, checked by the kernel -/

theorem c12 : CfgFacts 6 12 true g12 := cfgOK_sound (by decide +kernel)

theorem startOK12 : startOK 6 12 219 438 = true := by decide +kernel

theorem fact1 {v : Nat} (h : v < 72) : g12.colr.getD v 0 = cellColr v ∧ emp g12 start12 v = true ∧ g12.lnA.getD v 0 = v / 6 ∧ g12.lnB.getD v 0 = 12 + v % 6 := by
  refine ⟨c12.colr v h, ?_, c12.lnA v h, c12.lnB v h⟩
  unfold emp sel
  split
  · show (2 ^ 36 - 1).testBit _ = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  · show (2 ^ 36 - 1).testBit _ = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)

def setsOK : Bool := let t := sets; allB 72 (fun v => decide (v < 36) == (sel (cellColr v) t.i0 t.i1).testBit (v / 2) &&
    decide (36 ≤ v) == (sel (cellColr v) t.o0 t.o1).testBit (v / 2) &&
    decide (30 ≤ v) == (sel (cellColr v) t.p0 t.p1).testBit (v / 2) &&
    decide (42 ≤ v) == (sel (cellColr v) t.q0 t.q1).testBit (v / 2))

theorem fact3 {v : Nat} (h : v < 72) :
    ((sel (cellColr v) sets.i0 sets.i1).testBit (v / 2) = decide (v < 36)) ∧ ((sel (cellColr v) sets.o0 sets.o1).testBit (v / 2) = decide (36 ≤ v)) ∧
    ((sel (cellColr v) sets.p0 sets.p1).testBit (v / 2) = decide (30 ≤ v)) ∧ ((sel (cellColr v) sets.q0 sets.q1).testBit (v / 2) = decide (42 ≤ v)) := by
  have := allB_spec (show setsOK = true by decide +kernel) h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1.1.symm, this.1.1.2.symm, this.1.2.symm, this.2.symm⟩

theorem fact4 {x : Nat} (h : x < 12) : start12.l.getD x 0 = 32 * 219 + 6 := by
  have := startOK12
  simp only [startOK, Bool.and_eq_true] at this
  exact beq_iff_eq.1 (allB_spec this.1.2 h)

theorem fact5 {x : Nat} (h : x < 6) : start12.l.getD (12 + x) 0 = 32 * 438 + 12 := by
  have := startOK12
  simp only [startOK, Bool.and_eq_true] at this
  exact beq_iff_eq.1 (allB_spec this.2 h)

/-! ## Neighbours -/

namespace Side

variable (S : Side T P)
include S

theorem T_lt {v : Nat} (h : v < 72) : T v < 72 := S.t.T_lt v h
theorem P_lt {j : Nat} (h : j < 72) : P j < 72 := S.t.P_lt j h
theorem TP {j : Nat} (h : j < 72) : T (P j) = j := S.t.TP j h
theorem PT {v : Nat} (h : v < 72) : P (T v) = v := S.t.PT v h
theorem col {v : Nat} (h : v < 72) : T v % 2 = cellColr v := by rw [← S.t.col v h, (fact1 h).1]
theorem colP {j : Nat} (h : j < 72) : cellColr (P j) = j % 2 := by rw [← S.col (S.P_lt h), S.TP h]

theorem near {j j' : Nat} (h : j < 72) (h' : j' < 72) (hn : Nb g12 j j') :
    P j' / 6 ≤ P j / 6 + 2 ∧ (P j < 18 → P j' ∈ adjTab.getD (P j) []) := S.nb j j' h h' hn

theorem loop : Loop T P := by
  have nx : ∀ j, j < 72 → (j + 1) % 72 = nxt g12 j := by
    intro j hj; unfold nxt
    have : g12.cyc = true := rfl
    rw [this, gN]; simp only [if_true]; split <;> omega
  have pv : ∀ j, j < 72 → (j + 71) % 72 = prv g12 j := by
    intro j hj; unfold prv
    have : g12.cyc = true := rfl
    rw [this, gN]; simp only [if_true]; split <;> omega
  refine ⟨fun v h => S.T_lt h, fun j h => S.P_lt h, fun j h => S.TP h, fun v h => S.PT h, fun v h => S.col h, ?_, ?_, ?_⟩
  · intro v hv
    have h1 := S.T_lt (v := v) (by omega)
    have := (S.near h1 (Nat.mod_lt _ (by omega) : (T v + 1) % 72 < 72) (.inl (nx _ h1))).2
    rw [S.PT (by omega)] at this; exact this hv
  · intro v hv
    have h1 := S.T_lt (v := v) (by omega)
    have := (S.near h1 (Nat.mod_lt _ (by omega) : (T v + 71) % 72 < 72) (.inr (pv _ h1))).2
    rw [S.PT (by omega)] at this; exact this hv
  · intro c hc
    have h1 := S.a.lines c (by rw [gL]; omega)
    have h2 := load_div_mod S.t start12 (x := c) (by rw [gL]; omega)
    rw [← h1, fact4 (by omega)] at h2
    have e : ∀ v, v < 72 → (g12.on v c ↔ v / 6 = c) := by
      intro v hv; unfold Cfg.on; rw [(fact1 hv).2.2.1, (fact1 hv).2.2.2]; omega
    have e1 : sumR g12.N (fun v => if g12.on v c ∧ emp g12 start12 v = true then T v + 1 else 0) =
        sumR 72 (fun v => if v / 6 = c then T v else 0) + sumR 72 (fun v => if v / 6 = c then 1 else 0) := by
      rw [← sumR_add, gN]; apply sumR_congr; intro v hv
      by_cases h : v / 6 = c
      · rw [if_pos ⟨(e v hv).2 h, (fact1 hv).2.1⟩, if_pos h, if_pos h]
      · rw [if_neg (fun h' => h ((e v hv).1 h'.1)), if_neg h, if_neg h]
    have e2 : sumR g12.N (fun v => if g12.on v c ∧ emp g12 start12 v = true then 1 else 0) = sumR 72 (fun v => if v / 6 = c then 1 else 0) := by
      rw [gN]; apply sumR_congr; intro v hv
      by_cases h : v / 6 = c
      · rw [if_pos ⟨(e v hv).2 h, (fact1 hv).2.1⟩, if_pos h]
      · rw [if_neg (fun h' => h ((e v hv).1 h'.1)), if_neg h]
    rw [e1, e2] at h2; omega

end Side

/-! ## The list of ends -/

/-- Is the wanted record in the list? -/
def Hit (T : Nat → Nat) (l : List Rec) : Prop := ∃ x ∈ l, x = badRec ∨ ∃ s, Agree g12 T s ∧ x = mkRec s

theorem Side.putPath (S : Side T P) : ∀ (l : List Nat) (x : Nat) (s : St), Agree g12 T s → l.Nodup → (∀ v ∈ l, v < 72 ∧ emp g12 s v = true) →
    (∀ i v, l[i]? = some v → T v = if x + i < 72 then x + i else x + i - 72) →
    ∃ s', putPath g12 l x (some s) = some s' ∧ Agree g12 T s' ∧ ∀ w, w < 72 → w ∉ l → emp g12 s' w = emp g12 s w
  | [], x, s, a, _, _, _ => ⟨s, rfl, a, fun _ _ _ => rfl⟩
  | v :: l, x, s, a, hn, he, hT => by
    have hn := List.nodup_cons.1 hn
    have hv := he v (by simp)
    have h0 := hT 0 v (by simp)
    simp only [Nat.add_zero] at h0
    have h1 := a.cand v hv.1 hv.2
    have h2 := placeOK_of S.t a hv.1 hv.2
    have h3 := a.place S.t hv.1 hv.2
    have h4 : ∀ w, w < 72 → w ≠ v → emp g12 (place g12 s (T v) v) w = emp g12 s w := by
      intro w hw hne; rw [emp_place S.t hv.1 hw hv.2]; simp [hne]
    unfold Join.putPath
    dsimp only
    rw [← h0, has_eq, h1, h2]
    obtain ⟨s', e1, e2, e3⟩ := Side.putPath S l (x + 1) _ h3 hn.2
      (fun w hw => ⟨(he w (by simp [hw])).1, by rw [h4 w (he w (by simp [hw])).1 (fun e => hn.1 (e ▸ hw))]; exact (he w (by simp [hw])).2⟩)
      (fun i w hw => by have := hT (i + 1) w (by simpa using hw); rw [this]; have : x + (i + 1) = x + 1 + i := by omega
                        rw [this])
    exact ⟨s', e1, e2, fun w hw hl => by
      simp only [List.mem_cons, not_or] at hl
      rw [e3 w hw hl.2, h4 w hw hl.1]⟩

theorem Side.putAll (S : Side T P) : ∀ (got : List (List Nat × Nat)), GoodGot T got →
    ∃ s', putAll g12 start12 got = some s' ∧ Agree g12 T s' ∧ ∀ w, w < 72 → w ∉ got.flatMap (fun y => y.1) → emp g12 s' w = true
  | [], _ => ⟨start12, rfl, S.a, fun w hw _ => (fact1 hw).2.1⟩
  | (l, x) :: got, h => by
    have hn := h.nodup
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨s1, e1, e2, e3⟩ := Side.putAll S got ⟨hn.2.1, fun y hy => h.val y (by simp [hy])⟩
    have hv := h.val (l, x) (by simp)
    have hl : ∀ v ∈ l, v < 72 := by
      intro v hv'; obtain ⟨i, hi⟩ := List.getElem?_of_mem hv'
      have := (hv i v hi).1; omega
    obtain ⟨s2, f1, f2, f3⟩ := S.putPath l x s1 e2 hn.1 (fun v hv' => ⟨hl v hv', e3 v (hl v hv') fun h => hn.2.2 v hv' v h rfl⟩) (fun i v hi => (hv i v hi).2)
    refine ⟨s2, by simp only [Join.putAll, e1]; exact f1, f2, fun w hw hw' => ?_⟩
    simp only [List.flatMap_cons, List.mem_append, not_or] at hw'
    rw [f3 w hw hw'.1]; exact e3 w hw hw'.2

theorem Side.endsFrom (S : Side T P) : ∃ x ∈ firsts, Hit T (endsFrom g12 start12 x) := by
  have h1 : ∃ x ∈ firsts, Arr T P x.1 x.2 := by
    have ht : ∀ x ∈ tasks.take 8, x.1 < 18 := fun x hx => tasks_lt x (List.mem_of_mem_take hx)
    unfold firsts
    generalize tasks.take 8 = ts at ht
    refine shapes_sound (fun l : List (Array Nat × Array Nat) => ∃ x ∈ l, Arr T P x.1 x.2) (fun sc pd l => (sc, pd) :: l) S.loop ?_ ?_ ts _ _ _ ht Arr.empty
    · rintro sc pd b ⟨x, hx, h⟩; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · intro sc pd b h; exact ⟨(sc, pd), List.mem_cons_self .., h⟩
  obtain ⟨x, hx, a⟩ := h1
  refine ⟨x, hx, ?_⟩
  have m1 : ∀ g b, Hit T b → Hit T (emit g12 start12 g b) := by
    rintro g b ⟨x, hx, h⟩
    refine ⟨x, ?_, h⟩
    unfold emit; split
    · exact hx
    · exact go_mono _ _ _ _ _ _ _ _ hx
  have m2 : ∀ b, Hit T (badRec :: b) := fun b => ⟨badRec, List.mem_cons_self .., .inl rfl⟩
  have m3 : ∀ g b, GoodGot T g → Hit T (emit g12 start12 g b) := by
    intro g b h
    obtain ⟨s, e, a, _⟩ := S.putAll g h
    unfold emit; rw [e]; dsimp only
    obtain ⟨x, h, hx⟩ := go_sound S.t (fin g12) mkRec badRec 73 s b a
    exact ⟨x, hx, h⟩
  have ht : ∀ x ∈ tasks.drop 8, x.1 < 18 := fun x hx => tasks_lt x (List.mem_of_mem_drop hx)
  unfold Join.endsFrom
  generalize tasks.drop 8 = ts at ht
  refine shapes_sound (Hit T) _ S.loop ?_ ?_ ts _ _ _ ht a
  · intro sc pd b h
    exact leaf_mono (Hit T) _ _ m1 (fun b _ => m2 b) sc pd b h
  · intro sc pd b a
    exact leaf_sound (Hit T) _ _ S.loop m1 m2 m3 a b

/-! ## What a record says -/

structure Fact (T P : Nat → Nat) (s0 s1 : Nat) (w : Bool) (e : End) : Prop where
  dig : ∀ v, v < 30 → e.dig v ≠ 0 → T v = e.dig v - 1
  num : ∀ j, j < 72 → (sel (j % 2) s0 s1).testBit (j / 2) = false → P j < 30
  le0 : s0 ≤ full
  le1 : s1 ≤ full
  wrap : w = true → P 0 < 18 ∨ P 71 < 18

theorem Side.fact (S : Side T P) {s : St} (a : Agree g12 T s) (h : (mkRec s).ok = true) :
    Fact T P (mkRec s).s0 (mkRec s).s1 (mkRec s).w (mkRec s).e := by
  simp only [mkRec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have D : ∀ v, v < 30 → (mkRec s).e.dig v ≠ 0 → T v = (mkRec s).e.dig v - 1 := by
    intro v hv hd
    have := List.all_eq_true.1 h1 v (List.mem_range.2 hv)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    have := List.elem_iff.1 (this.resolve_left hd)
    have := (a.hist _ this).2
    have hlt : (mkRec s).e.dig v < 128 := by unfold End.dig; exact Nat.mod_lt _ (by omega)
    have e1 : (128 * v + ((mkRec s).e.dig v - 1)) / 128 = v := by omega
    have e2 : (128 * v + ((mkRec s).e.dig v - 1)) % 128 = (mkRec s).e.dig v - 1 := by omega
    change T ((128 * v + ((mkRec s).e.dig v - 1)) / 128) = (128 * v + ((mkRec s).e.dig v - 1)) % 128 at this
    rw [e1, e2] at this; exact this
  refine ⟨D, ?_, h4, h5, ?_⟩
  · intro j hj hb
    apply Classical.byContradiction; intro hn
    have hP := S.P_lt hj
    have hb : missing s j = false := by rw [missing_eq]; exact hb
    have e := a.miss _ hP
    rw [S.TP hj, hb] at e
    have : emp g12 s (P j) = true := by
      unfold emp
      have k : ∀ x : Nat, x / 2 ^ 15 = 2 ^ 21 - 1 → x.testBit (P j / 2) = true := by
        intro x hx
        have e : P j / 2 = (P j / 2 - 15) + 15 := by omega
        rw [e, ← Nat.testBit_div_two_pow, hx, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      unfold sel; split
      · exact k _ h2
      · exact k _ h3
    rw [this] at e; cases e
  · intro hw
    obtain ⟨v, hv, h⟩ := List.any_eq_true.1 (show (List.range 18).any (fun v => (mkRec s).e.dig v == 1 || (mkRec s).e.dig v == 72) = true from hw)
    have hv := List.mem_range.1 hv
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · left; have := D v (by omega) (by omega); rw [h] at this
      have e := S.PT (v := v) (by omega); rw [this] at e; exact e ▸ hv
    · right; have := D v (by omega) (by omega); rw [h] at this
      have e := S.PT (v := v) (by omega); rw [this] at e; exact e ▸ hv

/-! ## The table -/

def InTable (m : Table) (x : Rec) : Prop := ∃ l, m[(x.s0, x.s1, x.w)]? = some l ∧ x.e ∈ l

theorem addRec_self (m : Table) (x : Rec) : InTable (addRec m x) x := by
  unfold InTable addRec
  rw [Std.HashMap.getElem?_alter]
  simp only [beq_self_eq_true, if_true]
  cases m[(x.s0, x.s1, x.w)]? with
  | none => exact ⟨_, rfl, by simp⟩
  | some l => exact ⟨_, rfl, by simp⟩

theorem addRec_other {m : Table} {x y : Rec} (h : InTable m y) : InTable (addRec m x) y := by
  obtain ⟨l, h1, h2⟩ := h
  unfold InTable addRec
  rw [Std.HashMap.getElem?_alter]
  split
  · rename_i e
    have e := beq_iff_eq.1 e
    rw [e, h1]; exact ⟨_, rfl, List.mem_cons_of_mem _ h2⟩
  · exact ⟨l, h1, h2⟩

theorem addAll_mono : ∀ (l : List Rec) (mb : Table × Bool) (y : Rec), InTable mb.1 y → InTable (addAll mb l).1 y
  | [], _, _, h => h
  | _ :: l, _, y, h => addAll_mono l _ y (addRec_other h)

theorem addAll_ok : ∀ (l : List Rec) (mb : Table × Bool), (addAll mb l).2 = true → mb.2 = true ∧ ∀ x ∈ l, x.ok = true
  | [], mb, h => ⟨h, by simp⟩
  | x :: l, mb, h => by
    have := addAll_ok l _ h
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1, by intro y hy; rcases List.mem_cons.1 hy with e | hy; exact e ▸ this.1.2; exact this.2 y hy⟩

theorem addAll_mem : ∀ (l : List Rec) (mb : Table × Bool) (x : Rec), x ∈ l → InTable (addAll mb l).1 x
  | y :: l, mb, x, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e; exact addAll_mono l _ x (addRec_self _ _)
    · exact addAll_mem l _ x h

theorem addAlls (ls : List (List Rec)) : ∀ (mb : Table × Bool), (ls.foldl addAll mb).2 = true →
    mb.2 = true ∧ (∀ l ∈ ls, ∀ x ∈ l, x.ok = true ∧ InTable (ls.foldl addAll mb).1 x) ∧ (∀ y, InTable mb.1 y → InTable (ls.foldl addAll mb).1 y) := by
  induction ls with
  | nil => intro mb h; exact ⟨h, by simp, fun _ h => h⟩
  | cons l ls ih =>
    intro mb h
    obtain ⟨h1, h2, h3⟩ := ih _ h
    have h4 := addAll_ok l mb h1
    refine ⟨h4.1, ?_, fun y hy => h3 y (addAll_mono l mb y hy)⟩
    intro l' hl' x hx
    rcases List.mem_cons.1 hl' with e | hl'
    · subst e; exact ⟨h4.2 x hx, h3 x (addAll_mem _ mb x hx)⟩
    · exact h2 l' hl' x hx

theorem groupsOf_sound {α : Type} {f : α → List Rec} {fs : List α} {u : Nat} (h : (groupsOf f fs u).2 = true) {x : α} (hx : x ∈ fs) {r : Rec} (hr : r ∈ f x) :
    r.ok = true ∧ ∃ i, i < (groupsOf f fs u).1.size ∧ ∃ l, (groupsOf f fs u).1.getD i default = ⟨r.s0, r.s1, r.w, l⟩ ∧ r.e ∈ l := by
  have e : ∀ (ts : List (Task (List Rec))) (mb : Table × Bool), ts.foldl (fun mb t => addAll mb t.get) mb = (ts.map Task.get).foldl addAll mb := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons t ts ih => intro mb; exact ih _
  unfold groupsOf at h ⊢
  dsimp only at h ⊢
  rw [e] at h ⊢
  obtain ⟨_, h2, _⟩ := addAlls _ _ h
  have hl : f x ∈ ((fs.map fun x => Task.spawn fun _ => f x).map Task.get) := by
    rw [List.map_map]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨ok, l, h3, h4⟩ := h2 _ hl r hr
  generalize ((fs.map fun x => Task.spawn fun _ => f x).map Task.get).foldl addAll _ = mb at *
  have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 h3
  have hm := List.mem_map_of_mem (f := fun (x : (Nat × Nat × Bool) × List End) => (⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩ : Group)) hm
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  refine ⟨ok, i, by simpa using hi, l, ?_, h4⟩
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  exact (congrArg (fun x => Option.getD x default) (List.getElem?_eq_getElem hi)).trans e

/-- the end of the tour is in one of the groups -/
theorem Side.group (S : Side T P) {u : Nat} (h : (groups u).2 = true) :
    ∃ i, i < (groups u).1.size ∧ ∃ e, e ∈ ((groups u).1.getD i default).v ∧
      Fact T P ((groups u).1.getD i default).s0 ((groups u).1.getD i default).s1 ((groups u).1.getD i default).w e := by
  obtain ⟨x, hx, r, hr, hh⟩ := S.endsFrom
  unfold groups at h ⊢
  obtain ⟨ok, i, hi, l, h1, h2⟩ := groupsOf_sound h hx hr
  refine ⟨i, hi, ?_⟩
  rw [h1]
  have hr : ∃ s, Agree g12 T s ∧ r = mkRec s := by
    rcases hh with e | h
    · rw [e] at ok; cases ok
    · exact h
  obtain ⟨s, a, e⟩ := hr
  rw [e] at ok h2 ⊢
  exact ⟨_, h2, S.fact a ok⟩

/-! ## Halves -/

theorem of_mem_bits {x i : Nat} (h : i ∈ bits x) : x.testBit i = true := by
  have key : ∀ (f x : Nat), i ∈ bitsAux f x → x.testBit i = true := by
    intro f; induction f with
    | zero => intro x h; simp [bitsAux] at h
    | succ f ih =>
      intro x h
      unfold bitsAux at h
      split at h
      · cases h
      · rename_i hx
        rcases List.mem_cons.1 h with e | h
        · rw [e]; exact testBit_log2 hx
        · have := ih _ h
          rw [pw_eq, testBit_flip (testBit_log2 hx)] at this
          simp only [Bool.and_eq_true] at this; exact this.1
  unfold bits at h
  split at h
  · cases h
  · exact key _ _ h

/-- the cells for each number are right -/
def Cand (T : Nat → Nat) (s : St) (c : Array Nat) : Prop := c.size = 72 ∧
  (∀ v, v < 72 → emp g12 s v = true → (c.getD (T v) 0).testBit (v / 2) = true) ∧
  (∀ v, v < 72 → emp g12 s v = false → c.getD (T v) 0 = 2 ^ (v / 2))

theorem Side.narrow (S : Side T P) {s : St} {c : Array Nat} (h : Cand T s c) {j a : Nat} (hj : j < 72 → a.testBit (P j / 2) = true) :
    Cand T s (narrow c true j a) := by
  by_cases hj72 : j < 72
  · have hj := hj hj72
    refine ⟨by rw [size_narrow]; exact h.1, ?_, ?_⟩
    · intro v hv he
      rw [getD_narrow _ _ _ _ _ (fun _ => by rw [h.1]; exact hj72)]
      split
      · rename_i e
        rw [Nat.testBit_and, h.2.1 v hv he, ← S.PT hv, e.2, hj]; rfl
      · exact h.2.1 v hv he
    · intro v hv he
      rw [getD_narrow _ _ _ _ _ (fun _ => by rw [h.1]; exact hj72)]
      split
      · rename_i e
        rw [h.2.2 v hv he]
        have e2 : P j = v := by rw [← e.2, S.PT hv]
        rw [e2] at hj
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases hi : v / 2 = i
        · subst hi; simp [hj]
        · simp [hi]
      · exact h.2.2 v hv he
  · have : MagicKnight.narrow c true j a = c := by
      unfold MagicKnight.narrow; simp only [if_true]
      apply Array.ext
      · simp
      · intro i h1 h2; rw [Array.getElem_setIfInBounds_ne _ (by have := h.1; omega)]
    rw [this]; exact h

theorem Side.keep (S : Side T P) {s : St} (h : Agree g12 T s) {x0 x1 a0 a1 : Nat}
    (hx : ∀ j, j < 72 → (sel (j % 2) x0 x1).testBit (j / 2) = true → (sel (j % 2) a0 a1).testBit (P j / 2) = true) :
    Agree g12 T (keep x0 x1 a0 a1 s) := by
  have C : Cand T s s.c := ⟨h.csize, h.cand, h.own⟩
  have F : ∀ (q x a : Nat), (∀ i, i ∈ bits x → 2 * i + q < 72 → a.testBit (P (2 * i + q) / 2) = true) → ∀ c, Cand T s c →
      Cand T s ((bits x).foldl (fun c i => MagicKnight.narrow c true (2 * i + q) a) c) := by
    intro q x a h
    generalize bits x = l at h
    induction l with
    | nil => intro c hc; exact hc
    | cons i l ih =>
      intro c hc
      exact ih (fun i hi => h i (by simp [hi])) _ (S.narrow hc (h i (by simp)))
  have h0 := F 0 x0 a0 (by
    intro i hi hj
    have := hx (2 * i + 0) hj
    have e1 : (2 * i + 0) % 2 = 0 := by omega
    have e2 : (2 * i + 0) / 2 = i := by omega
    rw [e1, e2] at this; exact this (of_mem_bits hi)) _ C
  have h1 := F 1 x1 a1 (by
    intro i hi hj
    have := hx (2 * i + 1) hj
    have e1 : (2 * i + 1) % 2 = 1 := by omega
    have e2 : (2 * i + 1) / 2 = i := by omega
    rw [e1, e2] at this; exact this (of_mem_bits hi)) _ h0
  obtain ⟨e0, e1, s0, s1, d0, d1, c, l, hh⟩ := s
  exact ⟨h.miss, h1.2.1, h1.2.2, h.d, h.lines, h1.1, h.lsize, h.hist⟩

theorem Side.putEnd (S : Side T P) {e : End} (he : ∀ v, v < 30 → e.dig v ≠ 0 → T v = e.dig v - 1) : Agree g12 T (putEnd g12 start12 e) := by
  have key : ∀ (l : List Nat) (s : St), Agree g12 T s → l.Nodup → (∀ v ∈ l, v < 30 ∧ emp g12 s v = true) →
      Agree g12 T (l.foldl (fun s v => let d := e.dig v; if d = 0 then s else place g12 s (d - 1) v) s) := by
    intro l; induction l with
    | nil => intro s a _ _; exact a
    | cons v l ih =>
      intro s a hn hl
      have hn := List.nodup_cons.1 hn
      have hv := hl v (by simp)
      simp only [List.foldl_cons]
      split
      · exact ih s a hn.2 fun w hw => hl w (by simp [hw])
      · rename_i hd
        rw [← he v hv.1 hd]
        apply ih _ (a.place S.t (by rw [gN]; omega) hv.2) hn.2
        intro w hw
        have := hl w (by simp [hw])
        refine ⟨this.1, ?_⟩
        rw [emp_place S.t (by rw [gN]; omega) (by rw [gN]; omega) hv.2, this.2]
        have : w ≠ v := fun e => hn.1 (e ▸ hw)
        simpa using this
  unfold Join.putEnd
  exact key _ _ S.a List.nodup_range fun v hv => ⟨List.mem_range.1 hv, (fact1 (by have := List.mem_range.1 hv; omega)).2.1⟩

/-- what is known about the numbers in the other half -/
structure Other (P : Nat → Nat) (b0 b1 i0 i1 o0 o1 : Nat) : Prop where
  b : ∀ j, j < 72 → (sel (j % 2) b0 b1).testBit (j / 2) = true → 42 ≤ P j
  le0 : b0 ≤ full
  le1 : b1 ≤ full
  i : ∀ j, j < 72 → (sel (j % 2) i0 i1).testBit (j / 2) = true → P j < 36
  o : ∀ j, j < 72 → (sel (j % 2) o0 o1).testBit (j / 2) = true → 36 ≤ P j

theorem high_bit {x i : Nat} (h : x ≤ full) (hi : 36 ≤ i) : x.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have : 2 ^ 36 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  unfold full at h; omega

theorem near0_bit {x i : Nat} (hx : x ≤ full) (h : (near0 x).testBit i = true) :
    i < 36 ∧ ∃ j', j' < 72 ∧ Nb g12 (2 * i) j' ∧ j' % 2 = 1 ∧ x.testBit (j' / 2) = true := by
  have cyc : g12.cyc = true := rfl
  unfold near0 at h
  have e : full + 1 = 2 ^ 36 := by decide
  rw [e, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_div_two_pow] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hi, h | h⟩ | h
  · refine ⟨hi, 2 * i + 1, by omega, .inl ?_, by omega, by rw [show (2 * i + 1) / 2 = i by omega]; exact h⟩
    unfold nxt; rw [gN, if_neg (by omega)]
  · have : 2 * x = x * 2 ^ 1 := by omega
    rw [this, Nat.testBit_mul_two_pow] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨hi, 2 * i - 1, by omega, .inr ?_, by omega, by rw [show (2 * i - 1) / 2 = i - 1 by omega]; exact h.2⟩
    unfold prv; rw [if_neg (by omega)]
  · have : i = 0 := by
      apply Classical.byContradiction; intro hi
      rw [high_bit hx (by omega)] at h; cases h
    subst this
    refine ⟨by omega, 71, by omega, .inr ?_, by omega, by simpa using h⟩
    unfold prv; rw [cyc]; rfl

theorem near1_bit {x i : Nat} (hx : x ≤ full) (h : (near1 x).testBit i = true) :
    i < 36 ∧ ∃ j', j' < 72 ∧ Nb g12 (2 * i + 1) j' ∧ j' % 2 = 0 ∧ x.testBit (j' / 2) = true := by
  have cyc : g12.cyc = true := rfl
  unfold near1 at h
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_mul_two_pow] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · have hi : i < 36 := by
      apply Classical.byContradiction; intro hi
      rw [high_bit hx (by omega)] at h; cases h
    refine ⟨hi, 2 * i, by omega, .inr ?_, by omega, by rw [show (2 * i) / 2 = i by omega]; exact h⟩
    unfold prv; rw [if_neg (by omega)]; omega
  · rw [← Nat.pow_one 2, Nat.testBit_div_two_pow] at h
    have hi : i + 1 < 36 := by
      apply Classical.byContradiction; intro hi
      rw [high_bit hx (by omega)] at h; cases h
    refine ⟨by omega, 2 * i + 2, by omega, .inl ?_, by omega, by rw [show (2 * i + 2) / 2 = i + 1 by omega]; exact h⟩
    unfold nxt; rw [gN, if_neg (by omega)]
  · have h2 : i - 35 = 0 := by
      apply Classical.byContradiction; intro hi
      have : x % 2 < 2 ^ (i - 35) := by
        have : 2 ^ 1 ≤ 2 ^ (i - 35) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.testBit_lt_two_pow this] at h; cases h.2
    have hi : i = 35 := by omega
    subst hi
    refine ⟨by omega, 0, by omega, .inl ?_, by omega, ?_⟩
    · unfold nxt; rw [cyc]; rfl
    · have := h.2
      rw [Nat.testBit_mod_two_pow x 1] at this
      simp only [Bool.and_eq_true] at this; exact this.2

theorem sel_bit {j x0 x1 : Nat} : (sel (j % 2) x0 x1).testBit (j / 2) = true →
    (∃ i, j = 2 * i ∧ x0.testBit i = true) ∨ (∃ i, j = 2 * i + 1 ∧ x1.testBit i = true) := by
  unfold sel; split
  · intro h; exact .inl ⟨j / 2, by omega, h⟩
  · intro h; exact .inr ⟨j / 2, by omega, h⟩

theorem sel_even (i x0 x1 : Nat) : (sel ((2 * i) % 2) x0 x1).testBit ((2 * i) / 2) = x0.testBit i := by
  unfold sel; rw [if_pos (by omega), show (2 * i) / 2 = i by omega]
theorem sel_odd (i x0 x1 : Nat) : (sel ((2 * i + 1) % 2) x0 x1).testBit ((2 * i + 1) / 2) = x1.testBit i := by
  unfold sel; rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]

/-- a number next to a number of `x0`, `x1` -/
theorem near_bit {j x0 x1 : Nat} (h0 : x0 ≤ full) (h1 : x1 ≤ full) (h : (sel (j % 2) (near0 x1) (near1 x0)).testBit (j / 2) = true) :
    j < 72 ∧ ∃ j', j' < 72 ∧ Nb g12 j j' ∧ (sel (j' % 2) x0 x1).testBit (j' / 2) = true := by
  rcases sel_bit h with ⟨i, e, h⟩ | ⟨i, e, h⟩
  · obtain ⟨a, j', b, c, d, f⟩ := near0_bit h1 h
    exact ⟨by omega, j', b, e ▸ c, by unfold sel; rw [if_neg (by omega)]; exact f⟩
  · obtain ⟨a, j', b, c, d, f⟩ := near1_bit h0 h
    exact ⟨by omega, j', b, e ▸ c, by unfold sel; rw [if_pos (by omega)]; exact f⟩

theorem Side.setBit (S : Side T P) {j : Nat} (hj : j < 72) :
    ((sel (j % 2) sets.i0 sets.i1).testBit (P j / 2) = decide (P j < 36)) ∧ ((sel (j % 2) sets.o0 sets.o1).testBit (P j / 2) = decide (36 ≤ P j)) ∧
    ((sel (j % 2) sets.p0 sets.p1).testBit (P j / 2) = decide (30 ≤ P j)) ∧ ((sel (j % 2) sets.q0 sets.q1).testBit (P j / 2) = decide (42 ≤ P j)) := by
  have := fact3 (S.P_lt hj)
  rw [S.colP hj] at this; exact this

theorem Side.halves (S : Side T P) {α : Type} {out : Nat → Nat → St → α} {bad : α} {b0 b1 i0 i1 o0 o1 : Nat} (O : Other P b0 b1 i0 i1 o0 o1)
    {e : End} (he : ∀ v, v < 30 → e.dig v ≠ 0 → T v = e.dig v - 1) : ∀ (v : List End) (acc : List α), e ∈ v →
    ∃ x ∈ halves g12 start12 sets out bad b0 b1 i0 i1 o0 o1 v acc, x = bad ∨ ∃ s, Agree g12 T s ∧ x = out sets.o0 sets.o1 s := by
  have mono : ∀ (v : List End) (acc : List α) (x : α), x ∈ acc → x ∈ Join.halves g12 start12 sets out bad b0 b1 i0 i1 o0 o1 v acc := by
    intro v; induction v with
    | nil => intro acc x h; exact h
    | cons e v ih => intro acc x h; unfold Join.halves; exact ih _ _ (go_mono _ _ _ _ _ _ _ _ h)
  intro v; induction v with
  | nil => intro _ h; cases h
  | cons e' v ih =>
    intro acc h
    by_cases hee : e = e'
    · subst hee
      unfold Join.halves; dsimp only
      have a0 := S.putEnd he
      have a1 : Agree g12 T (Join.keep (near0 b1) (near1 b0) sets.p0 sets.p1 (Join.putEnd g12 start12 e)) := by
        apply S.keep a0
        intro j hj hb
        obtain ⟨_, j', h1, h2, h3⟩ := near_bit O.le0 O.le1 hb
        have h4 := O.b j' h1 h3
        have h5 := (S.near hj h1 h2).1
        rw [(S.setBit hj).2.2.1]; exact decide_eq_true (by omega)
      have a2 := S.keep a1 (x0 := b0) (x1 := b1) (a0 := sets.q0) (a1 := sets.q1) (by
        intro j hj hb; rw [(S.setBit hj).2.2.2]; exact decide_eq_true (O.b j hj hb))
      have a3 := S.keep a2 (x0 := o0) (x1 := o1) (a0 := sets.o0) (a1 := sets.o1) (by
        intro j hj hb; rw [(S.setBit hj).2.1]; exact decide_eq_true (O.o j hj hb))
      have a4 := S.keep a3 (x0 := i0) (x1 := i1) (a0 := sets.i0) (a1 := sets.i1) (by
        intro j hj hb; rw [(S.setBit hj).1]; exact decide_eq_true (O.i j hj hb))
      obtain ⟨x, h1, h2⟩ := go_sound S.t (chooseJ g12 ⟨sets.i0, sets.i1, sets.o0, sets.o1, false⟩) (out sets.o0 sets.o1) bad 73 _ acc a4
      exact ⟨x, mono _ _ _ h2, h1⟩
    · unfold Join.halves
      exact ih _ (by simpa [hee] using h)

/-! ## A tour and the same tour after a turn by 180 degrees -/

structure Pair (T P T' P' : Nat → Nat) : Prop where
  l : Side T P
  r : Side T' P'
  T : ∀ v, v < 72 → T' v = T (71 - v)
  P : ∀ j, j < 72 → P' j = 71 - P j

variable {T' P' : Nat → Nat}

theorem Pair.symm (H : Pair T P T' P') : Pair T' P' T P := by
  refine ⟨H.r, H.l, fun v hv => ?_, fun j hj => ?_⟩
  · rw [H.T (71 - v) (by omega), show 71 - (71 - v) = v by omega]
  · rw [H.P j hj]; have := H.l.P_lt hj; omega

theorem half_emp {s : St} (h : halfOK sets.o0 sets.o1 s = true) {v : Nat} (hv : v < 72) : emp g12 s v = decide (36 ≤ v) := by
  simp only [halfOK, Bool.and_eq_true, beq_iff_eq] at h
  unfold emp; rw [h.1.1.1, h.1.1.2, (fact1 hv).1]; exact (fact3 hv).2.1

/-- which numbers are missing when the left half is full -/
theorem Side.half_miss (S : Side T P) {s : St} (a : Agree g12 T s) (h : halfOK sets.o0 sets.o1 s = true) {j : Nat} (hj : j < 72) :
    (sel (j % 2) s.s0 s.s1).testBit (j / 2) = decide (36 ≤ P j) := by
  rw [← missing_eq, ← half_emp h (S.P_lt hj), ← a.miss _ (S.P_lt hj), S.TP hj]

theorem sumR_rev (f : Nat → Nat) : ∀ n, sumR n (fun v => f (n - 1 - v)) = sumR n f := by
  have front : ∀ n (f : Nat → Nat), sumR (n + 1) f = f 0 + sumR n (fun v => f (v + 1)) := by
    intro n; induction n with
    | zero => intro f; simp [sumR]
    | succ n ih =>
      intro f
      rw [show sumR (n + 1 + 1) f = sumR (n + 1) f + f (n + 1) from rfl, ih f]
      show _ = f 0 + (sumR n (fun v => f (v + 1)) + f (n + 1))
      omega
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [front]
    show _ = sumR n f + f n
    rw [← ih]
    have : sumR n (fun v => f (n + 1 - 1 - (v + 1))) = sumR n fun v => f (n - 1 - v) := by
      apply sumR_congr; intro v _; congr 1; omega
    rw [this]; simp only [Nat.add_sub_cancel, Nat.sub_zero]; omega

/-- the row sums of the two halves -/
theorem Pair.rows (H : Pair T P T' P') {s s' : St} (a : Agree g12 T s) (a' : Agree g12 T' s') (h : halfOK sets.o0 sets.o1 s = true)
    (h' : halfOK sets.o0 sets.o1 s' = true) {r : Nat} (hr : r < 6) : rem s r = 438 - rem s' (5 - r) := by
  have line : ∀ {T P : Nat → Nat} (_ : Side T P) {s : St} (_ : Agree g12 T s) (_ : halfOK sets.o0 sets.o1 s = true) {r : Nat} (_ : r < 6),
      rem s r = sumR 72 fun v => if v % 6 = r ∧ 36 ≤ v then T v + 1 else 0 := by
    intro T P S s a h r hr
    unfold rem
    rw [a.lines _ (by rw [gL]; omega), (load_div_mod S.t s (by rw [gL]; omega)).1, gN]
    apply sumR_congr; intro v hv
    have e : g12.on v (12 + r) ↔ v % 6 = r := by unfold Cfg.on; rw [(fact1 hv).2.2.1, (fact1 hv).2.2.2]; omega
    rw [half_emp h hv]
    by_cases h1 : v % 6 = r ∧ 36 ≤ v
    · rw [if_pos h1, if_pos ⟨e.2 h1.1, decide_eq_true h1.2⟩]
    · rw [if_neg h1, if_neg fun h2 => h1 ⟨e.1 h2.1, of_decide_eq_true h2.2⟩]
  have total : sumR 72 (fun v => if v % 6 = r then T v + 1 else 0) = 438 := by
    have h1 := H.l.a.lines (12 + r) (by rw [gL]; omega)
    have h2 := (load_div_mod H.l.t start12 (x := 12 + r) (by rw [gL]; omega)).1
    rw [← h1, fact5 hr, gN] at h2
    have : (32 * 438 + 12) / 32 = 438 := by decide
    rw [this] at h2; rw [h2]
    apply sumR_congr; intro v hv
    have e : g12.on v (12 + r) ↔ v % 6 = r := by unfold Cfg.on; rw [(fact1 hv).2.2.1, (fact1 hv).2.2.2]; omega
    by_cases h1 : v % 6 = r
    · rw [if_pos h1, if_pos ⟨e.2 h1, (fact1 hv).2.1⟩]
    · rw [if_neg h1, if_neg fun h2 => h1 (e.1 h2.1)]
  rw [line H.l a h hr, line H.r a' h' (by omega), ← total]
  have : sumR 72 (fun v => if v % 6 = 5 - r ∧ 36 ≤ v then T' v + 1 else 0) = sumR 72 (fun v => if v % 6 = r ∧ v < 36 then T v + 1 else 0) := by
    rw [← sumR_rev (fun v => if v % 6 = r ∧ v < 36 then T v + 1 else 0)]
    apply sumR_congr; intro v hv
    dsimp only
    rw [H.T v hv, show 72 - 1 - v = 71 - v by omega]
    by_cases h1 : v % 6 = 5 - r ∧ 36 ≤ v
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  rw [this]
  have : sumR 72 (fun v => if v % 6 = r then T v + 1 else 0) =
      sumR 72 (fun v => if v % 6 = r ∧ 36 ≤ v then T v + 1 else 0) + sumR 72 (fun v => if v % 6 = r ∧ v < 36 then T v + 1 else 0) := by
    rw [← sumR_add]; apply sumR_congr; intro v _
    by_cases h1 : v % 6 = r <;> by_cases h2 : 36 ≤ v <;> simp [h1, h2] <;> omega
  omega

theorem half_le {s : St} (h : halfOK sets.o0 sets.o1 s = true) : s.s0 ≤ full ∧ s.s1 ≤ full := by
  simp only [halfOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.2, h.2⟩

theorem full_xor {x i : Nat} (hi : i < 36) : (full ^^^ x).testBit i = !x.testBit i := by
  rw [Nat.testBit_xor]; unfold full; rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]; simp

theorem full_xor_high {x i : Nat} (hx : x ≤ full) (hi : 36 ≤ i) : (full ^^^ x).testBit i = false := by
  rw [Nat.testBit_xor, high_bit hx hi, high_bit (Nat.le_refl _) hi]; rfl

theorem full_xor_le {x : Nat} (hx : x ≤ full) : full ^^^ x ≤ full := by
  have : full ^^^ x < 2 ^ 36 := Nat.xor_lt_two_pow (by decide) (by unfold full at hx; omega)
  unfold full at *; omega

theorem Pair.key (H : Pair T P T' P') {s s' : St} (a : Agree g12 T s) (a' : Agree g12 T' s') (h : halfOK sets.o0 sets.o1 s = true)
    (h' : halfOK sets.o0 sets.o1 s' = true) :
    (⟨s.s0, s.s1, pack (rem s 0) (rem s 1) (rem s 2) (rem s 3) (rem s 4) (rem s 5)⟩ : Key) = ⟨full ^^^ s'.s0, full ^^^ s'.s1,
      pack (438 - rem s' 5) (438 - rem s' 4) (438 - rem s' 3) (438 - rem s' 2) (438 - rem s' 1) (438 - rem s' 0)⟩ := by
  have B : ∀ j, j < 72 → (sel (j % 2) s.s0 s.s1).testBit (j / 2) = !(sel (j % 2) s'.s0 s'.s1).testBit (j / 2) := by
    intro j hj
    rw [H.l.half_miss a h hj, H.r.half_miss a' h' hj, H.P j hj]
    by_cases h : 36 ≤ P j
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  have e0 : s.s0 = full ^^^ s'.s0 := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 36
    · have := B (2 * i) (by omega); rw [sel_even, sel_even] at this; rw [this, full_xor hi]
    · rw [high_bit (half_le h).1 (by omega), full_xor_high (half_le h').1 (by omega)]
  have e1 : s.s1 = full ^^^ s'.s1 := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 36
    · have := B (2 * i + 1) (by omega); rw [sel_odd, sel_odd] at this; rw [this, full_xor hi]
    · rw [high_bit (half_le h).2 (by omega), full_xor_high (half_le h').2 (by omega)]
  rw [H.rows a a' h h' (r := 0) (by omega), H.rows a a' h h' (r := 1) (by omega), H.rows a a' h h' (r := 2) (by omega),
    H.rows a a' h h' (r := 3) (by omega), H.rows a a' h h' (r := 4) (by omega), H.rows a a' h h' (r := 5) (by omega), ← e0, ← e1]

/-- what `common` finds -/
theorem common_spec {l : List (Option (Key × St))} {k : Key} {s : St} (h : some (k, s) ∈ l) :
    (∀ i, (common l).1.testBit i = true → k.s0.testBit i = true) ∧ (∀ i, (common l).2.1.testBit i = true → k.s1.testBit i = true) ∧
    (∀ i, k.s0.testBit i = true → (common l).2.2.1.testBit i = true) ∧ (∀ i, k.s1.testBit i = true → (common l).2.2.2.testBit i = true) := by
  let G : Nat × Nat × Nat × Nat → Prop := fun x => (∀ i, x.1.testBit i = true → k.s0.testBit i = true) ∧ (∀ i, x.2.1.testBit i = true → k.s1.testBit i = true) ∧
    (∀ i, k.s0.testBit i = true → x.2.2.1.testBit i = true) ∧ (∀ i, k.s1.testBit i = true → x.2.2.2.testBit i = true)
  unfold common
  refine foldl_reach G _ ?_ (x := some (k, s)) ?_ l _ h
  · rintro x y ⟨h1, h2, h3, h4⟩
    cases y with
    | none => exact ⟨h1, h2, h3, h4⟩
    | some y =>
      refine ⟨fun i h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
      · simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h1 i h.1
      · simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h2 i h.1
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact .inl (h3 i h)
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact .inl (h4 i h)
  · intro x
    refine ⟨fun i h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
    · simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    · simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    · simp only [Nat.testBit_or, Bool.or_eq_true]; exact .inr h
    · simp only [Nat.testBit_or, Bool.or_eq_true]; exact .inr h

/-- numbers of one end stand at the other side for the other end -/
theorem Fact.other {T P T' P' : Nat → Nat} (H : Pair T P T' P') {s0 s1 : Nat} {w : Bool} {e : End} (F : Fact T' P' s0 s1 w e) {j : Nat} (hj : j < 72)
    (h : (sel (j % 2) (full ^^^ s0) (full ^^^ s1)).testBit (j / 2) = true) : 42 ≤ P j := by
  have : (sel (j % 2) s0 s1).testBit (j / 2) = false := by
    unfold sel at *
    split <;> rename_i q
    · rw [if_pos q, full_xor (by omega)] at h; simpa using h
    · rw [if_neg q, full_xor (by omega)] at h; simpa using h
  have := F.num j hj this
  rw [H.P j hj] at this; have := H.l.P_lt hj; omega

theorem fit_sound {T P T' P' : Nat → Nat} (H : Pair T P T' P') {a b : Group} {e e' : End} (he : e ∈ a.v) (he' : e' ∈ b.v)
    (F : Fact T P a.s0 a.s1 a.w e) (F' : Fact T' P' b.s0 b.s1 b.w e') : fitOK g12 start12 sets a b = false := by
  cases hfit : fitOK g12 start12 sets a b with
  | false => rfl
  | true =>
  exfalso
  have O : Other P (full ^^^ b.s0) (full ^^^ b.s1) 0 0 0 0 := by
    refine ⟨fun j hj h => F'.other H hj h, full_xor_le F'.le0, full_xor_le F'.le1, ?_, ?_⟩ <;>
    · intro j _ h; unfold sel at h; split at h <;> simp at h
  obtain ⟨x, hx, hx'⟩ := H.l.halves (out := outL) (bad := none) O F.dig a.v [] he
  unfold fitOK at hfit
  dsimp only at hfit
  generalize hl : halves g12 start12 sets outL none (full ^^^ b.s0) (full ^^^ b.s1) 0 0 0 0 a.v [] = l at hfit hx
  have hne : l.isEmpty = false := by cases l with
    | nil => cases hx
    | cons _ _ => rfl
  rw [hne, Bool.false_or, Bool.and_eq_true] at hfit
  obtain ⟨hs, hfit⟩ := hfit
  have hsome := List.all_eq_true.1 hs x hx
  obtain ⟨s, as, hh, hxe⟩ : ∃ s, Agree g12 T s ∧ halfOK sets.o0 sets.o1 s = true ∧
      x = some (⟨s.s0, s.s1, pack (rem s 0) (rem s 1) (rem s 2) (rem s 3) (rem s 4) (rem s 5)⟩, s) := by
    rcases hx' with h | ⟨s, a, h⟩
    · rw [h] at hsome; cases hsome
    · unfold outL at h; split at h
      · rename_i hh; exact ⟨s, a, hh, h⟩
      · rw [h] at hsome; cases hsome
  subst hxe
  obtain ⟨c1, c2, c3, c4⟩ := common_spec hx
  dsimp only at c1 c2 c3 c4
  have M := fun j (hj : j < 72) => H.l.half_miss as hh hj
  have O' : Other P' (full ^^^ a.s0) (full ^^^ a.s1) (common l).1 (common l).2.1 (full ^^^ (common l).2.2.1) (full ^^^ (common l).2.2.2) := by
    refine ⟨fun j hj h => F.other H.symm hj h, full_xor_le F.le0, full_xor_le F.le1, ?_, ?_⟩
    · intro j hj h
      have m := M j hj
      have : (sel (j % 2) s.s0 s.s1).testBit (j / 2) = true := by
        unfold sel at *; split <;> rename_i q
        · rw [if_pos q] at h; exact c1 _ h
        · rw [if_neg q] at h; exact c2 _ h
      rw [this] at m
      have := of_decide_eq_true m.symm
      rw [H.P j hj]; omega
    · intro j hj h
      have m := M j hj
      have : (sel (j % 2) s.s0 s.s1).testBit (j / 2) = false := by
        cases hb : (sel (j % 2) s.s0 s.s1).testBit (j / 2) with
        | false => rfl
        | true =>
          unfold sel at h hb
          split at h <;> rename_i q
          · rw [if_pos q] at hb; rw [full_xor (by omega), c3 _ hb] at h; cases h
          · rw [if_neg q] at hb; rw [full_xor (by omega), c4 _ hb] at h; cases h
      rw [this] at m
      have := of_decide_eq_false m.symm
      rw [H.P j hj]; omega
  obtain ⟨y, hy, hy'⟩ := H.r.halves (out := outR) (bad := none) O' F'.dig b.v [] he'
  generalize halves g12 start12 sets outR none (full ^^^ a.s0) (full ^^^ a.s1) (common l).1 (common l).2.1 (full ^^^ (common l).2.2.1)
    (full ^^^ (common l).2.2.2) b.v [] = r at hfit hy
  have hne' : r.isEmpty = false := by cases r with
    | nil => cases hy
    | cons _ _ => rfl
  rw [hne', Bool.false_or, Bool.and_eq_true] at hfit
  obtain ⟨hn, hall⟩ := hfit
  have hin : ∀ k, k ∈ r → (Std.HashSet.ofList r).contains k = true := by
    intro k hk; rw [Std.HashSet.contains_ofList]; exact List.contains_iff_mem.2 hk
  have hynone : y ≠ none := by
    intro e; rw [e] at hy; rw [hin _ hy] at hn; cases hn
  have hd := List.all_eq_true.1 hall _ hx
  unfold dropped at hd
  dsimp only at hd
  have hyk : (Std.HashSet.ofList r).contains (some (⟨s.s0, s.s1, pack (rem s 0) (rem s 1) (rem s 2) (rem s 3) (rem s 4) (rem s 5)⟩ : Key)) = true := by
    apply hin
    rcases hy' with h | ⟨s', as', h⟩
    · exact absurd h hynone
    · unfold outR at h; split at h
      · rename_i hh'
        rw [H.key as as' hh hh', ← h]; exact hy
      · exact absurd h hynone
  rw [hyk, Bool.not_true, Bool.false_or] at hd
  obtain ⟨z, _, hz⟩ := go_sound H.l.t (chooseF g12) (fun _ => ()) () 73 s [] as
  generalize go g12 (chooseF g12) (fun _ => ()) () 73 s [] = q at hd hz
  cases q with
  | nil => cases hz
  | cons _ _ => cases hd

theorem test_sound {T P T' P' : Nat → Nat} (H : Pair T P T' P') {a b : Group} {e e' : End} (he : e ∈ a.v) (he' : e' ∈ b.v)
    (F : Fact T P a.s0 a.s1 a.w e) (F' : Fact T' P' b.s0 b.s1 b.w e') : testOK g12 start12 sets a b = false := by
  unfold testOK
  split
  · exact fit_sound H he he' F F'
  · exact fit_sound H.symm he' he F' F

/-! ## All pairs -/

theorem row_sound {test : Group → Group → Bool} {gs : Array Group} {a : Group} {c0 c1 : Nat} : ∀ (n : Nat), row test gs a c0 c1 n = true →
    ∀ j, j < n → c0 &&& (gs.getD j default).s0 = c0 → c1 &&& (gs.getD j default).s1 = c1 → (a.w && (gs.getD j default).w) = false →
      test a (gs.getD j default) = true
  | 0, _, j, hj, _, _, _ => by omega
  | n + 1, h, j, hj, h0, h1, h2 => by
    unfold row at h; dsimp only at h
    by_cases e : j = n
    · subst e
      rw [if_pos (by rw [h2, h0, h1]; simp)] at h
      simp only [Bool.and_eq_true] at h; exact h.1
    · refine row_sound n ?_ j (by omega) h0 h1 h2
      split at h
      · simp only [Bool.and_eq_true] at h; exact h.2
      · exact h

theorem and_eq_of {x y : Nat} (h : ∀ i, x.testBit i = true → y.testBit i = true) : x &&& y = x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  cases hx : x.testBit i with
  | false => rfl
  | true => rw [h i hx]; rfl

/-- the two ends of a tour pass the comparison of the number sets -/
theorem Pair.compat {T P T' P' : Nat → Nat} (H : Pair T P T' P') {a b : Group} {e e' : End}
    (F : Fact T P a.s0 a.s1 a.w e) (F' : Fact T' P' b.s0 b.s1 b.w e') :
    ((full ^^^ a.s0) ||| near0 (full ^^^ a.s1)) &&& b.s0 = (full ^^^ a.s0) ||| near0 (full ^^^ a.s1) ∧
    ((full ^^^ a.s1) ||| near1 (full ^^^ a.s0)) &&& b.s1 = (full ^^^ a.s1) ||| near1 (full ^^^ a.s0) ∧ (a.w && b.w) = false := by
  have B : ∀ j, j < 72 → P j < 42 → (sel (j % 2) b.s0 b.s1).testBit (j / 2) = true := by
    intro j hj h
    cases hb : (sel (j % 2) b.s0 b.s1).testBit (j / 2) with
    | true => rfl
    | false => have := F'.num j hj hb; rw [H.P j hj] at this; omega
  have A : ∀ j, j < 72 → (sel (j % 2) (full ^^^ a.s0) (full ^^^ a.s1)).testBit (j / 2) = true → P j < 30 := by
    intro j hj h
    have := F.other H.symm hj h
    rw [H.P j hj] at this; omega
  have N : ∀ j, (sel (j % 2) (near0 (full ^^^ a.s1)) (near1 (full ^^^ a.s0))).testBit (j / 2) = true → (sel (j % 2) b.s0 b.s1).testBit (j / 2) = true := by
    intro j h
    obtain ⟨hj, j', h1, h2, h3⟩ := near_bit (full_xor_le F.le0) (full_xor_le F.le1) h
    have h4 := A j' h1 h3
    have h5 := (H.l.near h1 hj (Nb.symm (by rw [gN]; exact hj) (by rw [gN]; exact h1) h2)).1
    exact B j hj (by omega)
  refine ⟨and_eq_of fun i h => ?_, and_eq_of fun i h => ?_, ?_⟩
  · rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have hi : i < 36 := by
        apply Classical.byContradiction; intro hi
        rw [full_xor_high F.le0 (by omega)] at h; cases h
      have := A (2 * i) (by omega) (by rw [sel_even]; exact h)
      have := B (2 * i) (by omega) (by omega)
      rwa [sel_even] at this
    · have := N (2 * i) (by rw [sel_even]; exact h)
      rwa [sel_even] at this
  · rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have hi : i < 36 := by
        apply Classical.byContradiction; intro hi
        rw [full_xor_high F.le1 (by omega)] at h; cases h
      have := A (2 * i + 1) (by omega) (by rw [sel_odd]; exact h)
      have := B (2 * i + 1) (by omega) (by omega)
      rwa [sel_odd] at this
    · have := N (2 * i + 1) (by rw [sel_odd]; exact h)
      rwa [sel_odd] at this
  · cases hw : a.w && b.w with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true] at hw
      have w1 := F.wrap hw.1
      have w2 := F'.wrap hw.2
      rw [H.P 0 (by omega), H.P 71 (by omega)] at w2
      have cyc : g12.cyc = true := rfl
      have n1 : Nb g12 71 0 := by left; unfold nxt; rw [cyc]; rfl
      have n2 : Nb g12 0 71 := by right; unfold prv; rw [cyc]; rfl
      have m1 := (H.l.near (by omega) (by omega) n1).1
      have m2 := (H.l.near (by omega) (by omega) n2).1
      have := H.l.P_lt (j := 0) (by omega)
      have := H.l.P_lt (j := 71) (by omega)
      omega

end Join
end MagicKnight
