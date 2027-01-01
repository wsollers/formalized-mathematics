import Kinsey.TopologyOfSurfaces.Chapter04.Moves

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words

set_option linter.unusedSimpArgs false

lemma back_cons (c : ℕ) (b : Bool) (w : Word) :
    back (Mark.mk c b :: w) = back w ++ [Mark.mk c !b] := back_append [Mark.mk c b] w

/-- A block may pass from one end of an inner arc to the other. -/
lemma inside {a : ℕ} {U P Q : Word} {R : List Word} (hU : Free a U)
    (hP : Free a P) (hQ : Free a Q) (hR : ∀ w ∈ R, Free a w) :
    Same ((U ++ [Mark.mk a true] ++ P ++ Q ++ [Mark.mk a false]) :: R)
      ((U ++ [Mark.mk a true] ++ Q ++ P ++ [Mark.mk a false]) :: R) := by
  simpa using twist (V := []) hU free_nil hP hQ hR

/-- The form of `cross` which makes the two equal edges adjacent. -/
theorem gather {a : ℕ} {U P : Word} {R : List Word} (hU : Free a U)
    (hP : Free a P) (hR : ∀ w ∈ R, Free a w) :
    Same ((U ++ [Mark.mk a true] ++ P ++ [Mark.mk a true]) :: R)
      ((back U ++ P ++ [Mark.mk a true,Mark.mk a true]) :: R) := by
  have h := cross (V := []) (Q := []) hU free_nil hP free_nil hR
  have k := roll (P ++ [Mark.mk a true,Mark.mk a true]) (back U) R
  simp only [back_nil,List.append_nil,List.append_assoc,
    List.cons_append,List.nil_append] at *
  exact h.trans k

lemma flip_top {a : ℕ} {w v : Word} {R : List Word} (hR : ∀ w ∈ R, Free a w)
    (h : w.map (paint (Equiv.refl ℕ) fun c => decide (c ≠ a)) = v) :
    Same (w :: R) (v :: R) := by
  have := flip (a := a) (w :: R)
  rwa [List.map_cons,flip_free_all hR,h] at this

/-- Two interlocked opposing pairs are gathered into a handle. -/
theorem assemble {a b : ℕ} (ab : a ≠ b) {U X Y Z : Word} {R : List Word}
    (aU : Free a U) (aX : Free a X) (aY : Free a Y) (aZ : Free a Z)
    (bU : Free b U) (bX : Free b X) (bY : Free b Y) (bZ : Free b Z)
    (aR : ∀ w ∈ R, Free a w) (bR : ∀ w ∈ R, Free b w) :
    Same ((U ++ [Mark.mk a true] ++ X ++ [Mark.mk b true] ++ Y ++ [Mark.mk a false] ++ Z ++
        [Mark.mk b false]) :: R)
      ((U ++ Z ++ Y ++ X ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]) :: R) := by
  have s1 := roll (U ++ [Mark.mk a true] ++ X ++ [Mark.mk b true] ++ Y ++ [Mark.mk a false])
    (Z ++ [Mark.mk b false]) R
  have s2 := inside (a := a) (U := Z ++ [Mark.mk b false] ++ U) (P := X)
    (Q := [Mark.mk b true] ++ Y) (R := R) (by simp [free_append,free_cons,ab.symm, *])
    aX (by simp [free_append,free_cons,ab.symm, *]) aR
  have s3 := roll Z ([Mark.mk b false] ++ U ++ [Mark.mk a true] ++ [Mark.mk b true] ++ Y ++ X ++
    [Mark.mk a false]) R
  have s4 := roll [Mark.mk b false] (U ++ [Mark.mk a true] ++ [Mark.mk b true] ++ Y ++ X ++
    [Mark.mk a false] ++ Z) R
  have s5 := inside (a := b) (U := U ++ [Mark.mk a true]) (P := Y ++ X)
    (Q := [Mark.mk a false] ++ Z) (R := R) (by simp [free_append,free_cons,free_nil,ab, *])
    (by simp [free_append, *]) (by simp [free_append,free_cons,ab, *]) bR
  have s6 := roll (U ++ [Mark.mk a true] ++ [Mark.mk b true] ++ [Mark.mk a false])
    (Z ++ Y ++ X ++ [Mark.mk b false]) R
  have s7 := twist (a := a) (U := Z ++ Y ++ X) (V := [Mark.mk b false] ++ U)
    (P := []) (Q := [Mark.mk b true]) (R := R) (by simp [free_append, *])
    (by simp [free_append,free_cons,ab.symm, *]) free_nil
    (by simp [free_cons,ab.symm,free_nil]) aR
  have s8 := roll [Mark.mk b false] (U ++ Z ++ Y ++ X ++ [Mark.mk a true] ++ [Mark.mk b true] ++
    [Mark.mk a false]) R
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))

/-- A conjugating pair of edges around a handle can be removed. -/
theorem unwind {a b c : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {U : Word} {R : List Word}
    (aU : Free a U) (bU : Free b U) (cU : Free c U)
    (aR : ∀ w ∈ R, Free a w) (bR : ∀ w ∈ R, Free b w) (cR : ∀ w ∈ R, Free c w) :
    Same ((U ++ [Mark.mk c true,Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false,
        Mark.mk c false]) :: R)
      ((U ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]) :: R) := by
  have t0 := roll (U ++ [Mark.mk c true,Mark.mk a true,Mark.mk b true,Mark.mk a false,
    Mark.mk b false]) [Mark.mk c false] R
  have t1 := (assemble ab (U := [Mark.mk c false] ++ U) (X := []) (Y := [])
    (Z := [Mark.mk c true]) (R := R)
    (by simp [free_append,free_cons,ac.symm, *]) free_nil free_nil
    (by simp [free_cons,ac.symm,free_nil])
    (by simp [free_append,free_cons,bc.symm, *]) free_nil free_nil
    (by simp [free_cons,bc.symm,free_nil]) aR bR).symm
  have t2 := twist (a := b) (U := [Mark.mk c false] ++ U) (V := [Mark.mk a true])
    (P := [Mark.mk a false]) (Q := [Mark.mk c true]) (R := R)
    (by simp [free_append,free_cons,bc.symm, *]) (by simp [free_cons,ab,free_nil])
    (by simp [free_cons,ab,free_nil]) (by simp [free_cons,bc.symm,free_nil]) bR
  have t3 := roll ([Mark.mk a true,Mark.mk c false] ++ U ++ [Mark.mk b true,Mark.mk c true,
    Mark.mk a false]) [Mark.mk b false] R
  have t4 := inside (a := a) (U := [Mark.mk b false]) (P := [Mark.mk c false] ++ U)
    (Q := [Mark.mk b true,Mark.mk c true]) (R := R) (by simp [free_cons,ab.symm,free_nil])
    (by simp [free_append,free_cons,ac.symm, *])
    (by simp [free_cons,ac.symm,ab.symm,free_nil]) aR
  have t5 := roll [Mark.mk b false,Mark.mk a true,Mark.mk b true,Mark.mk c true,Mark.mk c false]
    (U ++ [Mark.mk a false]) R
  have t6 := zip (a := c) (B := U ++ [Mark.mk a false,Mark.mk b false,Mark.mk a true,Mark.mk b true])
    (R := R) (by simp) (by simp [free_append,free_cons,ac,bc,free_nil, *]) cR
  have t7 := roll (U ++ [Mark.mk a false,Mark.mk b false]) [Mark.mk a true,Mark.mk b true] R
  have t8 := assemble ab (U := []) (X := []) (Y := U) (Z := []) (R := R)
    free_nil free_nil aU free_nil free_nil free_nil bU free_nil aR bR
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact t0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans t8)))))))

/-- A conjugating pair of edges around a crosscap can be removed. -/
theorem untwist {a c : ℕ} (ac : a ≠ c) {U : Word} {R : List Word}
    (aU : Free a U) (cU : Free c U) (aR : ∀ w ∈ R, Free a w) (cR : ∀ w ∈ R, Free c w) :
    Same ((U ++ [Mark.mk c true,Mark.mk a true,Mark.mk a true,Mark.mk c false]) :: R)
      ((U ++ [Mark.mk a true,Mark.mk a true]) :: R) := by
  have bU := aU.back
  have dU := cU.back
  have s0 := roll (U ++ [Mark.mk c true,Mark.mk a true,Mark.mk a true]) [Mark.mk c false] R
  have s1 := (gather (a := a) (U := back U ++ [Mark.mk c true]) (P := [Mark.mk c true]) (R := R)
    (by simp [free_append,free_cons,ac.symm,free_nil, *])
    (by simp [free_cons,ac.symm,free_nil]) aR).symm
  have s2 := roll (back U ++ [Mark.mk c true,Mark.mk a true,Mark.mk c true]) [Mark.mk a true] R
  have s3 := gather (a := c) (U := [Mark.mk a true] ++ back U) (P := [Mark.mk a true]) (R := R)
    (by simp [free_append,free_cons,ac,free_nil, *])
    (by simp [free_cons,ac,free_nil]) cR
  have s4 := roll (U ++ [Mark.mk a false,Mark.mk a true]) [Mark.mk c true,Mark.mk c true] R
  have s5 := flip_top (a := a) (R := R)
    (w := [Mark.mk c true,Mark.mk c true] ++ U ++ [Mark.mk a false,Mark.mk a true])
    (v := [Mark.mk c true,Mark.mk c true] ++ U ++ [Mark.mk a true,Mark.mk a false]) aR
    (by simp only [List.map_append,flip_free aU]; simp [paint,ac.symm])
  have s6 := zip (a := a) (B := [Mark.mk c true,Mark.mk c true] ++ U) (R := R) (by simp)
    (by simp [free_append,free_cons,ac.symm, *]) aR
  have s7 := recolor (Equiv.swap c a) (fun _ => true)
    (([Mark.mk c true,Mark.mk c true] ++ U) :: R)
  have keep {w : Word} (h : Free a w) (k : Free c w) :
      w.map (paint (Equiv.swap c a) fun _ => true) = w :=
    paint_free fun m hm => ⟨Equiv.swap_apply_of_ne_of_ne (k m hm) (h m hm),rfl⟩
  have keepR : R.map (List.map (paint (Equiv.swap c a) fun _ => true)) = R :=
    (List.map_congr_left fun w hw => keep (aR w hw) (cR w hw)).trans (List.map_id R)
  have s8 := roll [Mark.mk a true,Mark.mk a true] U R
  simp only [List.map_cons,List.map_append,keep,keepR,aU,cU,List.map_nil,paint,
    Equiv.swap_apply_left,beq_true] at s7
  simp only [back_append,back_back,back_cons,back_nil,Bool.not_true,
    List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8)))))))

/-- Lemma 4.15 on words: next to a crosscap, a handle is worth two crosscaps. -/
theorem trade {a b c : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {U : Word} {R : List Word}
    (aU : Free a U) (bU : Free b U) (cU : Free c U)
    (aR : ∀ w ∈ R, Free a w) (bR : ∀ w ∈ R, Free b w) (cR : ∀ w ∈ R, Free c w) :
    Same ((U ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false,
        Mark.mk c true,Mark.mk c true]) :: R)
      ((U ++ [Mark.mk b true,Mark.mk b true,Mark.mk a true,Mark.mk a true,
        Mark.mk c true,Mark.mk c true]) :: R) := by
  have aB := aU.back
  have bB := bU.back
  have cB := cU.back
  have s1 := (gather (a := c) (U := [Mark.mk b false,Mark.mk a false] ++ back U)
    (P := [Mark.mk a false,Mark.mk b false]) (R := R)
    (by simp [free_append,free_cons,ac,bc,free_nil, *])
    (by simp [free_cons,ac,bc,free_nil]) cR).symm
  have s2 := flip_top (a := b) (R := R)
    (w := [Mark.mk b false,Mark.mk a false] ++ back U ++ [Mark.mk c true] ++
      [Mark.mk a false,Mark.mk b false] ++ [Mark.mk c true])
    (v := [Mark.mk b true,Mark.mk a false] ++ back U ++ [Mark.mk c true] ++
      [Mark.mk a false,Mark.mk b true] ++ [Mark.mk c true]) bR
    (by simp only [List.map_append,flip_free bB]; simp [paint,ab,bc.symm])
  have s3 := flip_top (a := a) (R := R)
    (w := [Mark.mk b true,Mark.mk a false] ++ back U ++ [Mark.mk c true] ++
      [Mark.mk a false,Mark.mk b true] ++ [Mark.mk c true])
    (v := [Mark.mk b true,Mark.mk a true] ++ back U ++ [Mark.mk c true] ++
      [Mark.mk a true,Mark.mk b true] ++ [Mark.mk c true]) aR
    (by simp only [List.map_append,flip_free aB]; simp [paint,ab.symm,ac.symm])
  have s4 := roll ([Mark.mk b true,Mark.mk a true] ++ back U ++ [Mark.mk c true] ++
      [Mark.mk a true,Mark.mk b true]) [Mark.mk c true] R
  have s5 := gather (a := b) (U := [Mark.mk c true]) (R := R)
    (P := [Mark.mk a true] ++ back U ++ [Mark.mk c true,Mark.mk a true])
    (by simp [free_cons,bc.symm,free_nil])
    (by simp [free_append,free_cons,ab,bc.symm,free_nil, *]) bR
  have s6 := roll ([Mark.mk c false,Mark.mk a true] ++ back U ++ [Mark.mk c true,Mark.mk a true])
    [Mark.mk b true,Mark.mk b true] R
  have s7 := gather (a := a) (U := [Mark.mk b true,Mark.mk b true,Mark.mk c false]) (R := R)
    (P := back U ++ [Mark.mk c true]) (by simp [free_cons,ab.symm,ac.symm,free_nil])
    (by simp [free_append,free_cons,ac.symm,free_nil, *]) aR
  have s8 := roll ([Mark.mk c true,Mark.mk b false,Mark.mk b false] ++ back U ++ [Mark.mk c true])
    [Mark.mk a true,Mark.mk a true] R
  have s9 := gather (a := c) (U := [Mark.mk a true,Mark.mk a true]) (R := R)
    (P := [Mark.mk b false,Mark.mk b false] ++ back U) (by simp [free_cons,ac,free_nil])
    (by simp [free_append,free_cons,bc, *]) cR
  have s10 := overturn ([Mark.mk a false,Mark.mk a false,Mark.mk b false,Mark.mk b false] ++
    back U ++ [Mark.mk c true,Mark.mk c true]) R
  have s11 := roll [Mark.mk c false,Mark.mk c false] (U ++ [Mark.mk b true,Mark.mk b true,
    Mark.mk a true,Mark.mk a true]) R
  have s12 := flip_top (a := c) (R := R)
    (w := U ++ [Mark.mk b true,Mark.mk b true,Mark.mk a true,Mark.mk a true,
      Mark.mk c false,Mark.mk c false])
    (v := U ++ [Mark.mk b true,Mark.mk b true,Mark.mk a true,Mark.mk a true,
      Mark.mk c true,Mark.mk c true]) cR
    (by simp only [List.map_append,flip_free cU]; simp [paint,ac,bc])
  simp only [back_append,back_back,back_cons,back_nil,Bool.not_true,Bool.not_false,
    List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans
    (s9.trans (s10.trans (s11.trans s12))))))))))

end Kinsey.TopologyOfSurfaces.Chapter04.Words
