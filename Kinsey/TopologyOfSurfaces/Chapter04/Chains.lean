import Kinsey.TopologyOfSurfaces.Chapter04.Assembly
import Kinsey.TopologyOfSurfaces.Chapter04.Spheres
import Kinsey.TopologyOfSurfaces.Chapter04.WordModels

/-! The word moves of Section 4.4, stated for arbitrary unspecified remaining edges. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set

/-- Reverse the arrows of two names so that both first copies point along the perimeter. -/
lemma straighten {x y : ℕ} (s r : Bool) {w v : Word}
    (h : w.map (paint (Equiv.refl ℕ) fun c => if c = x then s else if c = y then r else true) = v) :
    Same [w] [v] := by
  have := recolor (Equiv.refl ℕ) (fun c => if c = x then s else if c = y then r else true) [w]
  rwa [List.map_cons,h] at this

lemma straighten_free {x y : ℕ} (s r : Bool) {w : Word} (hx : Free x w) (hy : Free y w) :
    w.map (paint (Equiv.refl ℕ) fun c => if c = x then s else if c = y then r else true) = w :=
  paint_free fun m hm => ⟨rfl,by simp [hx m hm,hy m hm]⟩

/-- Cut the triangle on two consecutive sides off and paste it back along the second side,
whose other copy is opposing. -/
lemma corner_opposing {x y : ℕ} (xy : x ≠ y) {s r : Bool} {U V : Word} (yU : Free y U) (yV : Free y V) :
    Same [[Mark.mk x s,Mark.mk y r] ++ U ++ [Mark.mk y !r] ++ V]
      [[Mark.mk y r] ++ U ++ [Mark.mk y !r,Mark.mk x s] ++ V] := by
  have j : Same [[Mark.mk x s] ++ [Mark.mk y r] ++ U ++ [Mark.mk y !r] ++ V]
      [[Mark.mk x s] ++ [Mark.mk y true] ++ U ++ [Mark.mk y false] ++ V] := by
    cases r
    · refine flip_top (a := y) (by simp) ?_
      simp only [List.map_append,flip_free yU,flip_free yV]
      simp [paint,xy]
    · exact .refl _
  have j' : Same [[Mark.mk y true] ++ U ++ [Mark.mk y false,Mark.mk x s] ++ V]
      [[Mark.mk y r] ++ U ++ [Mark.mk y !r,Mark.mk x s] ++ V] := by
    cases r
    · refine flip_top (a := y) (by simp) ?_
      simp only [List.map_append,flip_free yU,flip_free yV]
      simp [paint,xy]
    · exact .refl _
  have k1 := cyc ([Mark.mk x s] ++ [Mark.mk y true] ++ U ++ [Mark.mk y false]) V
  have k2 := twist (a := y) (U := V) (V := [Mark.mk x s]) (P := U) (Q := []) (R := []) yV
    (by simp [free_single,xy]) yU free_nil (by simp)
  have k3 := cyc ([Mark.mk x s] ++ V) ([Mark.mk y true] ++ U ++ [Mark.mk y false])
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact j.trans (k1.trans (k2.trans (k3.trans j')))

/-- The same cut when the two copies of the second side agree in direction. -/
lemma corner_twisted {x y : ℕ} (xy : x ≠ y) {s r : Bool} {U V : Word} (yU : Free y U) (yV : Free y V) :
    Same [[Mark.mk x s,Mark.mk y r] ++ U ++ [Mark.mk y r] ++ V]
      [[Mark.mk y r] ++ U ++ [Mark.mk x !s,Mark.mk y r] ++ V] := by
  have xf (b : Bool) : Free y [Mark.mk x b] := by simp [free_single,xy]
  have g1 := twist_step (a := y) (s := r) (P := [Mark.mk x s]) (Q := U) (T := V) (S := []) (V := [])
    (xf s) yU yV free_nil free_nil
  have g2 := twist_step (a := y) (s := r) (P := []) (Q := U ++ [Mark.mk x !s]) (T := V) (S := []) (V := [])
    free_nil (free_append.mpr ⟨yU,xf _⟩) yV free_nil free_nil
  simp only [back_append,back_cons,back_nil,Bool.not_not,
    List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact g1.trans g2.symm

/-- Two consecutive sides repeated in the same order may be read as one side. -/
lemma pair_same {x y : ℕ} (xy : x ≠ y) {s r : Bool} {A B C : Word} (xA : Free x A) (xB : Free x B)
    (xC : Free x C) (yA : Free y A) (yB : Free y B) (yC : Free y C) :
    Same [A ++ [Mark.mk x s,Mark.mk y r] ++ B ++ [Mark.mk x s,Mark.mk y r] ++ C]
      [A ++ [Mark.mk x true] ++ B ++ [Mark.mk x true] ++ C] := by
  have j := straighten (x := x) (y := y) s r
    (w := A ++ [Mark.mk x s,Mark.mk y r] ++ B ++ [Mark.mk x s,Mark.mk y r] ++ C)
    (v := A ++ [Mark.mk x true,Mark.mk y true] ++ B ++ [Mark.mk x true,Mark.mk y true] ++ C) (by
      simp only [List.map_append,straighten_free s r xA yA,straighten_free s r xB yB,
        straighten_free s r xC yC]
      simp [paint,xy.symm])
  have k1 := cyc A ([Mark.mk x true,Mark.mk y true] ++ B ++ [Mark.mk x true,Mark.mk y true] ++ C)
  have k2 := corner_twisted (x := x) (y := y) xy (s := true) (r := true) (U := B ++ [Mark.mk x true])
    (V := C ++ A) (by simp [free_append,free_cons,free_nil,yB,xy]) (by simp [free_append,yC,yA])
  have k3 := cyc ([Mark.mk y true] ++ B) ([Mark.mk x true,Mark.mk x false,Mark.mk y true] ++ C ++ A)
  have k4 := cyc [Mark.mk x true,Mark.mk x false] ([Mark.mk y true] ++ C ++ A ++ [Mark.mk y true] ++ B)
  have k5 := zip (a := x) (B := [Mark.mk y true] ++ C ++ A ++ [Mark.mk y true] ++ B) (R := [])
    (by simp) (by simp [free_append,free_cons,xA,xB,xC,xy.symm]) (by simp)
  have k6 := cyc ([Mark.mk y true] ++ C) (A ++ [Mark.mk y true] ++ B)
  have k7 := recolor (Equiv.swap y x) (fun _ => true) [A ++ [Mark.mk y true] ++ B ++ [Mark.mk y true] ++ C]
  have e : (A ++ [Mark.mk y true] ++ B ++ [Mark.mk y true] ++ C).map
      (paint (Equiv.swap y x) fun _ => true) =
      A ++ [Mark.mk x true] ++ B ++ [Mark.mk x true] ++ C := by
    have f {w : Word} (hx : Free x w) (hy : Free y w) :
        w.map (paint (Equiv.swap y x) fun _ => true) = w :=
      paint_free fun m hm => ⟨Equiv.swap_apply_of_ne_of_ne (hy m hm) (hx m hm),rfl⟩
    simp only [List.map_append,f xA yA,f xB yB,f xC yC]
    simp [paint]
  rw [List.map_cons,e] at k7
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,Bool.not_true,
    List.map_nil] at *
  exact j.trans (k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k7))))))

/-- Two consecutive sides met again in the opposite sense may be read as one side. -/
lemma pair_back {x y : ℕ} (xy : x ≠ y) {s r : Bool} {A B C : Word} (xA : Free x A) (xB : Free x B)
    (xC : Free x C) (yA : Free y A) (yB : Free y B) (yC : Free y C) :
    Same [A ++ [Mark.mk x s,Mark.mk y r] ++ B ++ [Mark.mk y !r,Mark.mk x !s] ++ C]
      [A ++ [Mark.mk x true] ++ B ++ [Mark.mk x false] ++ C] := by
  have j := straighten (x := x) (y := y) s r
    (w := A ++ [Mark.mk x s,Mark.mk y r] ++ B ++ [Mark.mk y !r,Mark.mk x !s] ++ C)
    (v := A ++ [Mark.mk x true,Mark.mk y true] ++ B ++ [Mark.mk y false,Mark.mk x false] ++ C) (by
      simp only [List.map_append,straighten_free s r xA yA,straighten_free s r xB yB,
        straighten_free s r xC yC]
      cases s <;> cases r <;> simp [paint,xy.symm])
  have k1 := cyc A ([Mark.mk x true,Mark.mk y true] ++ B ++ [Mark.mk y false,Mark.mk x false] ++ C)
  have k2 := corner_opposing (x := x) (y := y) xy (s := true) (r := true) (U := B)
    (V := [Mark.mk x false] ++ C ++ A) yB (by simp [free_append,free_cons,free_nil,yC,yA,xy])
  have k3 := cyc ([Mark.mk y true] ++ B ++ [Mark.mk y false])
    ([Mark.mk x true,Mark.mk x false] ++ C ++ A)
  have k4 := cyc [Mark.mk x true,Mark.mk x false] (C ++ A ++ [Mark.mk y true] ++ B ++ [Mark.mk y false])
  have k5 := zip (a := x) (B := C ++ A ++ [Mark.mk y true] ++ B ++ [Mark.mk y false]) (R := [])
    (by simp) (by simp [free_append,free_cons,free_nil,xA,xB,xC,xy.symm]) (by simp)
  have k6 := cyc C (A ++ [Mark.mk y true] ++ B ++ [Mark.mk y false])
  have k7 := recolor (Equiv.swap y x) (fun _ => true) [A ++ [Mark.mk y true] ++ B ++ [Mark.mk y false] ++ C]
  have e : (A ++ [Mark.mk y true] ++ B ++ [Mark.mk y false] ++ C).map
      (paint (Equiv.swap y x) fun _ => true) =
      A ++ [Mark.mk x true] ++ B ++ [Mark.mk x false] ++ C := by
    have f {w : Word} (hx : Free x w) (hy : Free y w) :
        w.map (paint (Equiv.swap y x) fun _ => true) = w :=
      paint_free fun m hm => ⟨Equiv.swap_apply_of_ne_of_ne (hy m hm) (hx m hm),rfl⟩
    simp only [List.map_append,f xA yA,f xB yB,f xC yC]
    simp [paint]
  rw [List.map_cons,e] at k7
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,Bool.not_true,
    List.map_nil] at *
  exact j.trans (k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k7))))))

/-- Figure 4.47. A chain of distinct sides which is met twice, in the same or in the opposite
sense, may be replaced in both places by one side. The jagged parts `A`, `B`, `C` are arbitrary. -/
theorem figure_4_47 (m : Mark) (l : Word) {A B C : Word} (hl : ((m :: l).map Mark.label).Nodup)
    (away : ∀ k ∈ m :: l, Free k.label A ∧ Free k.label B ∧ Free k.label C) :
    Same [A ++ (m :: l) ++ B ++ (m :: l) ++ C]
      [A ++ [Mark.mk m.label true] ++ B ++ [Mark.mk m.label true] ++ C] ∧
    Same [A ++ (m :: l) ++ B ++ back (m :: l) ++ C]
      [A ++ [Mark.mk m.label true] ++ B ++ [Mark.mk m.label false] ++ C] := by
  induction l generalizing m with
  | nil =>
    obtain ⟨c,b⟩ := m
    obtain ⟨cA,cB,cC⟩ := away ⟨c,b⟩ (by simp)
    dsimp only at cA cB cC ⊢
    cases b
    · constructor <;> refine flip_top (a := c) (by simp) ?_ <;>
        simp only [List.map_append,flip_free cA,flip_free cB,flip_free cC] <;>
        simp [paint,back,Mark.turn]
    · exact ⟨.refl _,.refl _⟩
  | cons k l ih =>
    obtain ⟨x,s⟩ := m
    obtain ⟨y,r⟩ := k
    obtain ⟨xA,xB,xC⟩ := away ⟨x,s⟩ (by simp)
    obtain ⟨yA,yB,yC⟩ := away ⟨y,r⟩ (by simp)
    have hl' : x ≠ y ∧ Free x l ∧ Free y l ∧ (l.map Mark.label).Nodup := by
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,
        not_and] at hl
      exact ⟨hl.1.1,fun m hm => hl.1.2 m hm,fun m hm => hl.2.1 m hm,hl.2.2⟩
    obtain ⟨xy,xl,yl,nl⟩ := hl'
    dsimp only at xA xB xC yA yB yC
    obtain ⟨i1,i2⟩ := ih ⟨x,true⟩ (by
        simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
        exact ⟨fun m hm => xl m hm,nl⟩) (by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | h
        · exact ⟨xA,xB,xC⟩
        · exact away k (by simp [h]))
    have bx := xl.back
    have by' := yl.back
    constructor
    · have k := pair_same (s := s) (r := r) xy (A := A) (B := l ++ B) (C := l ++ C) xA
        (free_append.mpr ⟨xl,xB⟩) (free_append.mpr ⟨xl,xC⟩) yA (free_append.mpr ⟨yl,yB⟩)
        (free_append.mpr ⟨yl,yC⟩)
      simp only [List.append_assoc,List.cons_append,List.nil_append] at *
      exact k.trans i1
    · have k := pair_back (s := s) (r := r) xy (A := A) (B := l ++ B ++ back l) (C := C) xA
        (by simp [free_append,xl,xB,bx]) xC yA (by simp [free_append,yl,yB,by']) yC
      simp only [back_cons,List.append_assoc,List.cons_append,List.nil_append,Bool.not_true] at *
      exact k.trans i2
abbrev RepeatedChainBecomesOneSide := @figure_4_47

/-- Figure 4.50. An adjacent opposing pair is folded in. If nothing else remains the surface
is the sphere. -/
theorem figure_4_50 {a : ℕ} {s : Bool} :
    (∀ {A B : Word}, A ++ B ≠ [] → Free a A → Free a B →
      Same [A ++ [Mark.mk a s,Mark.mk a !s] ++ B] [A ++ B]) ∧
    Nonempty (Pasted [[Mark.mk a s,Mark.mk a !s]] ≃ₜ Chapter01.Globe) := by
  constructor
  · intro A B ne aA aB
    have j : Same [A ++ [Mark.mk a s,Mark.mk a !s] ++ B] [A ++ [Mark.mk a true,Mark.mk a false] ++ B] := by
      cases s
      · refine flip_top (a := a) (by simp) ?_
        simp only [List.map_append,flip_free aA,flip_free aB]
        simp [paint]
      · exact .refl _
    have k1 := cyc (A ++ [Mark.mk a true,Mark.mk a false]) B
    have k2 := zip (a := a) (B := B ++ A) (R := []) (by simpa [and_comm] using ne)
      (free_append.mpr ⟨aB,aA⟩) (by simp)
    have k3 := cyc B A
    simp only [List.append_assoc] at *
    exact j.trans (k1.trans (k2.trans k3))
  · obtain ⟨e⟩ := sphere_word a
    cases s
    · obtain ⟨f⟩ := cyc [Mark.mk a false] [Mark.mk a true]
      exact ⟨f.trans e⟩
    · exact ⟨e⟩
abbrev FoldingAnAdjacentOpposingPair := @figure_4_50

end Kinsey.TopologyOfSurfaces.Chapter04.Words
