import MagicKnight.JoinSound

/-!
# The search on `6 × 12` finds every closed magic tour
-/

namespace MagicKnight
namespace Join
open Ends

theorem Pair.none {T P T' P' : Nat → Nat} (H : Pair T P T' P') (u : Nat) : none612 u = false := by
  cases h : none612 u with
  | false => rfl
  | true =>
  exfalso
  unfold none612 at h
  have G1 := H.l.group (u := u)
  have G2 := H.r.group (u := u)
  generalize groups u = x at h G1 G2
  obtain ⟨gs, ok⟩ := x
  unfold allPairs at h
  dsimp only at h G1 G2
  simp only [Bool.and_eq_true] at h
  obtain ⟨ok, h⟩ := h
  obtain ⟨i, hi, e, he, F⟩ := G1 ok
  obtain ⟨j, hj, e', he', F'⟩ := G2 ok
  -- every row was looked at
  have R : ∀ i, i < gs.size → rowOK g12 start12 sets gs i = true := by
    intro i hi
    have := List.all_eq_true.1 h (Task.spawn fun _ => part g12 start12 sets gs 512 (i % 512))
      (List.mem_map.2 ⟨i % 512, List.mem_range.2 (Nat.mod_lt _ (by omega)), rfl⟩)
    have := List.all_eq_true.1 (show (List.range gs.size).all (fun k => k % 512 != i % 512 || rowOK g12 start12 sets gs k) = true from this) i (List.mem_range.2 hi)
    simpa using this
  have key : ∀ {T P T' P' : Nat → Nat} (_ : Pair T P T' P') {i j : Nat}, i < gs.size → j ≤ i → ∀ {e e' : End},
      e ∈ (gs.getD i default).v → e' ∈ (gs.getD j default).v →
      Fact T P (gs.getD i default).s0 (gs.getD i default).s1 (gs.getD i default).w e →
      Fact T' P' (gs.getD j default).s0 (gs.getD j default).s1 (gs.getD j default).w e' → False := by
    intro T P T' P' H i j hi hj e e' he he' F F'
    have r := R i hi
    obtain ⟨c0, c1, cw⟩ := H.compat F F'
    unfold rowOK at r
    have := row_sound _ r j (by omega) c0 c1 cw
    rw [test_sound H he he' F F'] at this; cases this
  rcases Nat.le_total j i with h | h
  · exact key H hi h he he' F F'
  · exact key H.symm hj h he' he F' F

/-! ## From a tour to `Pair` -/

theorem mem_adjTab {v w : Nat} (hv : v < 18) (hw : w < 72) (h : Knight (cellAt 6 v) (cellAt 6 w)) : w ∈ adjTab.getD v [] := by
  have e : adjTab.getD v [] = adjs v := by
    unfold adjTab; rw [Array.getD_eq_getD_getElem?]; simp [hv]
  rw [e]; unfold adjs
  rw [List.mem_filter, List.mem_range]
  unfold Knight cellAt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  omega

theorem side_of {p : List Cell} (t : IsMagic 6 12 p) (h0 : hc p = 0) (hcl : IsClosed p) : Side (tT 6 p) (tP 6 p) := by
  refine ⟨truth c12 t.tour h0 fun _ => hcl, Agree.start c12 t h0 startOK12 fun v hv => ?_, ?_⟩
  · show (2 ^ 36 - 1).testBit _ = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  · intro j j' hj hj' hn
    have K := knight_next c12 t.tour (fun _ => hcl)
    have k : Knight (cellAt 6 (tP 6 p j)) (cellAt 6 (tP 6 p j')) := by
      rcases hn with h | h
      · rw [h]; exact K j hj (h ▸ hj')
      · have e := (nxt_prv (g := g12) hj' hj).2 h
        have := K j' hj' (e ▸ hj)
        rw [← e] at this; exact this.symm
    have T := truth c12 t.tour h0 fun _ => hcl
    refine ⟨?_, fun h => mem_adjTab h (T.P_lt j' hj') k⟩
    unfold Knight cellAt at k; simp only [] at k; omega

theorem no_closed_612 {u : Nat} (h : none612 u = true) : ¬ ∃ p, IsMagic 6 12 p ∧ IsClosed p := by
  rintro ⟨p, t, hcl⟩
  have ne : ∀ {p : List Cell}, IsMagic 6 12 p → p ≠ [] := by
    intro p t e; have := t.tour.length; rw [e] at this; cases this
  -- the first cell has colour 0 after a reflection
  have : ∃ p, IsMagic 6 12 p ∧ IsClosed p ∧ hc p = 0 := by
    rcases hc_lt p with h | h
    · exact ⟨p, t, hcl, h⟩
    · refine ⟨p.map (flip 6), t.flip, ?_, ?_⟩
      · obtain ⟨a, b, ha, hb, k⟩ := hcl
        refine ⟨flip 6 a, flip 6 b, by rw [List.head?_map, ha]; rfl, by rw [List.getLast?_map, hb]; rfl, ?_⟩
        have := (t.tour.mem (List.mem_of_head? ha)).1
        have := (t.tour.mem (List.mem_of_getLast? hb)).1
        unfold Knight at *; simp only [flip]; omega
      · rw [hc_map (fun x hx => colour_flip rfl (t.tour.mem hx).1) (ne t), h]
  clear t hcl p
  obtain ⟨p, t, hcl, h0⟩ := this
  have t' := t.flip.flop
  have b1 : ∀ x ∈ p, x.1 < 6 := fun x hx => (t.tour.mem hx).1
  have b2 : ∀ x ∈ p.map (flip 6), x.2 < 12 := fun x hx => (t.flip.tour.mem hx).2
  have h0' : hc ((p.map (flip 6)).map (flop 12)) = 0 := by
    rw [hc_map (fun x hx => colour_flop rfl (b2 x hx)) (by simpa using ne t), hc_map (fun x hx => colour_flip rfl (b1 x hx)) (ne t), h0]
  have hcl' : IsClosed ((p.map (flip 6)).map (flop 12)) := by
    obtain ⟨a, b, ha, hb, k⟩ := hcl
    refine ⟨flop 12 (flip 6 a), flop 12 (flip 6 b), by rw [List.head?_map, List.head?_map, ha]; rfl, by rw [List.getLast?_map, List.getLast?_map, hb]; rfl, ?_⟩
    have := t.tour.mem (List.mem_of_head? ha)
    have := t.tour.mem (List.mem_of_getLast? hb)
    unfold Knight at *; simp only [flip, flop]; omega
  have S := side_of t h0 hcl
  have S' := side_of t' h0' hcl'
  have hP : ∀ j, j < 72 → tP 6 ((p.map (flip 6)).map (flop 12)) j = 71 - tP 6 p j := by
    intro j hj
    obtain ⟨x, h1, h2, h3, _⟩ := tP_spec t.tour (j := j) hj
    obtain ⟨y, k1, _, k3, _⟩ := tP_spec t'.tour (j := j) hj
    rw [h3, k3]
    rw [List.getElem?_map, List.getElem?_map, h1] at k1
    have k1 := Option.some.inj k1
    have := t.tour.mem h2
    rw [← k1]; simp only [code, flip, flop]; omega
  have H : Pair (tT 6 p) (tP 6 p) (tT 6 ((p.map (flip 6)).map (flop 12))) (tP 6 ((p.map (flip 6)).map (flop 12))) := by
    refine ⟨S, S', fun v hv => ?_, hP⟩
    have h1 := S.T_lt (v := 71 - v) (by omega)
    have h2 := hP _ h1
    rw [S.PT (by omega), show 71 - (71 - v) = v by omega] at h2
    rw [← S'.TP h1, h2]
  rw [H.none u] at h; cases h

end Join
end MagicKnight
