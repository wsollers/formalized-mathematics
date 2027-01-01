import Kinsey.TopologyOfSurfaces.Chapter04.Chains
import Kinsey.TopologyOfSurfaces.Chapter04.Script

/-! Polygon words and the connected sums which they present (Sections 4.2 and 4.4). -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set

lemma IteratedSum.congr {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} (h : IteratedSum A n X) (e : Y ≃ₜ X) : IteratedSum A n Y := by
  cases h with
  | one f => exact .one (e.trans f)
  | add p h ha a b φ f => exact .add p h ha a b φ (e.trans f)

lemma Standard.congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : Standard X)
    (e : Y ≃ₜ X) : Standard Y := by
  rcases h with ⟨⟨f⟩⟩ | ⟨n,hn,s⟩ | ⟨n,hn,s⟩
  · exact .inl ⟨e.trans f⟩
  · exact .inr (.inl ⟨n,hn,s.congr e⟩)
  · exact .inr (.inr ⟨n,hn,s.congr e⟩)

/-- `S` is a connected sum of `X` and `Y`, for some choice of the two discs and of the
identification of their rims. -/
def SumOf (X Y S : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] : Prop :=
  ∃ (hX : Surface X) (hY : Surface Y) (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle),
    Nonempty (S ≃ₜ ConnectedSum hX hY p q φ)

lemma SumOf.congr {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    [TopologicalSpace T] (h : SumOf X Y S) (e : T ≃ₜ S) : SumOf X Y T := by
  obtain ⟨hX,hY,p,q,φ,⟨f⟩⟩ := h
  exact ⟨hX,hY,p,q,φ,⟨e.trans f⟩⟩

namespace Words

lemma word_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {w v : Word}
    (hw : w ≠ []) (hv : v ≠ []) (wv : ∀ m ∈ v, Free m.label w) (uv : Unwinds v)
    (e : Pasted [w] ≃ₜ X) (f : Pasted [v] ≃ₜ Y) (hX : Surface X) (hY : Surface Y) :
    SumOf X Y (Pasted [w ++ v]) := by
  obtain ⟨_,p,q,h⟩ := add_word hw hv wv uv e f hX hY
  exact ⟨hX,hY,p,q,_,h⟩

instance (W : List Word) : CompactSpace (Pasted W) := by
  unfold Pasted; infer_instance

lemma one_connected (w : Word) : ConnectedSpace (Pasted [w]) := by
  have c : Continuous (tile [w] 0) := by fun_prop
  have s : Function.Surjective (tile [w] 0) := by
    intro x
    obtain ⟨j,z,rfl⟩ := tile_cover [w] x
    exact ⟨z,by rw [Subsingleton.elim (α := Fin 1) j 0]⟩
  letI : PreconnectedSpace Chapter01.Disc := Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  letI : PreconnectedSpace (Pasted [w]) := s.denseRange.preconnectedSpace c
  exact ⟨⟨tile [w] 0 ⟨0,by simp⟩⟩⟩

lemma paired_of {w : Word} (h : ∀ m ∈ w, tally m.label w = 2) : Paired w := by
  intro a
  rcases Nat.eq_zero_or_pos (tally a w) with z | z
  · exact .inl z
  · obtain ⟨A,s,B,e⟩ := tally_split z
    exact .inr (h (Mark.mk a s) (by simp [e]))

/-- Every polygon whose sides are identified in pairs is a closed connected surface, and is one
of the three standard kinds. -/
theorem polygon_surface {w : Word} (hp : Paired w) (ne : w ≠ []) :
    Surface (Pasted [w]) ∧ CompactSpace (Pasted [w]) ∧ ConnectedSpace (Pasted [w]) ∧
      Standard (Pasted [w]) := by
  refine ⟨?_,inferInstance,one_connected w,?_⟩
  · rcases word_types hp ne with ⟨_,⟨a,⟨e⟩⟩ | ⟨n,⟨e⟩⟩⟩ | ⟨_,n,⟨e⟩⟩
    · obtain ⟨f⟩ := sphere_word a
      exact Surface.pull (e.trans (f.trans globeCoordinates)) p071_l13
    · exact Surface.pull e (handles n).1
    · exact Surface.pull e (crosscaps n).1
  · rcases word_types hp ne with ⟨_,⟨a,⟨e⟩⟩ | ⟨n,⟨e⟩⟩⟩ | ⟨_,n,⟨e⟩⟩
    · obtain ⟨f⟩ := sphere_word a
      exact .inl ⟨e.trans f⟩
    · exact .inr (.inl ⟨n+1,n.succ_pos,(handles n).2.congr e⟩)
    · exact .inr (.inr ⟨n+1,n.succ_pos,(crosscaps n).2.congr e⟩)

/-- Figure 4.27. The octagon made of two torus blocks is a connected sum of two tori. -/
theorem figure_4_27 : SumOf Torus Torus (Pasted [HandleWord 2]) := by
  obtain ⟨e⟩ := handle_word 0
  obtain ⟨f⟩ := handle_word 1
  exact word_sum (w := handle 0) (v := handle 1) (by simp [handle]) (by simp [handle])
    (by decide) (handle_unwinds 1) e f p071_l27 p071_l27
abbrev OctagonIsSumOfTwoTori := figure_4_27

/-- The polygon with `n` torus blocks is the sum of `n` tori. -/
theorem p076_l05_models {n : ℕ} (hn : 0 < n) :
    Surface (Pasted [HandleWord n]) ∧ IteratedSum Torus n (Pasted [HandleWord n]) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact handles n
abbrev HandlePolygonIsTorusSum := @p076_l05_models

/-- The polygon `a₁a₁ ⋯ aₙaₙ` is the sum of `n` projective planes. -/
theorem p078_l10 {n : ℕ} (hn : 0 < n) :
    Surface (Pasted [CrosscapWord n]) ∧ IteratedSum ProjectivePlane n (Pasted [CrosscapWord n]) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact crosscaps n
abbrev CrosscapPolygonIsProjectiveSum := @p078_l10

/-- A doubled letter passes over a neighbouring block, whatever surrounds them. -/
lemma twin_slide {a : ℕ} {P Q V : Word} (aP : Free a P) (aQ : Free a Q) (aV : Free a V) :
    Same [P ++ Q ++ [Mark.mk a true,Mark.mk a true] ++ V]
      [P ++ [Mark.mk a true,Mark.mk a true] ++ Q ++ V] := by
  have k1 := cyc (P ++ Q ++ [Mark.mk a true,Mark.mk a true]) V
  have k2 := twin_past (a := a) (X := V ++ P) (Q := Q) (free_append.mpr ⟨aV,aP⟩) aQ
  have k3 := cyc V (P ++ [Mark.mk a true,Mark.mk a true] ++ Q)
  simp only [List.append_assoc] at *
  exact k1.trans (k2.trans k3)

lemma free_twins {c : ℕ} {l : List ℕ} : Free c (twins l) ↔ c ∉ l := by
  simp [Free,twins]
  aesop

/-- A row of doubled letters can be released from between two opposing sides. -/
lemma twins_unwind {l : List ℕ} (ne : l ≠ []) (nd : l.Nodup) : Unwinds (twins l) := by
  induction l with
  | nil => exact absurd rfl ne
  | cons a l ih =>
    rcases eq_or_ne l [] with rfl | nl
    · exact twin_unwinds a
    intro U c cU cv vU
    have al : a ∉ l := (List.nodup_cons.mp nd).1
    have ca : c ∉ a :: l := free_twins.mp cv
    have aU : Free a U := vU ⟨a,true⟩ (by simp [twins_cons])
    have k1 := twin_slide (a := a) (P := U) (Q := [Mark.mk c true]) (V := twins l ++ [Mark.mk c false])
      aU (free_single.mpr fun h => ca (by simp [h]))
      (by simp [free_append,free_single,free_twins,al]; exact fun h => ca (by simp [h]))
    have k2 := ih nl (List.nodup_cons.mp nd).2 (U ++ [Mark.mk a true,Mark.mk a true]) c
      (by simp [free_append,free_cons,free_nil,cU]; exact fun h => ca (by simp [h]))
      (free_twins.mpr fun h => ca (by simp [h])) (by
        intro m hm
        have h1 := vU m (by simp [twins_cons,hm])
        have h2 : m.label ∈ l := by
          simp only [twins,List.mem_flatMap] at hm
          obtain ⟨b,hb,hm⟩ := hm
          simp at hm; subst hm; exact hb
        simp [free_append,free_cons,free_nil,h1]
        rintro rfl; exact al h2)
    simp only [twins_cons,List.append_assoc,List.cons_append,List.nil_append] at *
    exact k1.trans k2

/-- The rearrangement of Figure 4.30, next to arbitrary other sides. -/
lemma klein_turn {a b : ℕ} (ab : a ≠ b) {P V : Word} (aP : Free a P) (bP : Free b P) (aV : Free a V)
    (bV : Free b V) :
    Same [P ++ [Mark.mk a true,Mark.mk b true,Mark.mk a true,Mark.mk b false] ++ V]
      [P ++ twins [b,a] ++ V] := by
  have k1 := twist_step (a := a) (s := true) (P := P) (Q := [Mark.mk b true]) (T := [Mark.mk b false])
    (S := []) (V := V) aP (free_single.mpr ab.symm) (free_single.mpr ab.symm) free_nil aV
  have k2 := flip_top (a := b) (R := [])
    (w := P ++ [Mark.mk b false] ++ [Mark.mk b false] ++ [Mark.mk a true,Mark.mk a true] ++ V)
    (v := P ++ [Mark.mk b true] ++ [Mark.mk b true] ++ [Mark.mk a true,Mark.mk a true] ++ V)
    (by simp) (by
      simp only [List.map_append,flip_free bP,flip_free bV]
      simp [paint,ab])
  simp only [back_single,Bool.not_true,twins_cons,show twins [] = [] from rfl,
    List.append_assoc,List.cons_append,List.nil_append] at *
  exact k1.trans k2

lemma klein_unwinds {a b : ℕ} (ab : a ≠ b) :
    Unwinds [Mark.mk a true,Mark.mk b true,Mark.mk a true,Mark.mk b false] := by
  intro U c cU cv vU
  simp only [free_cons,free_nil,and_true] at cv
  have aU : Free a U := vU ⟨a,true⟩ (by simp)
  have bU : Free b U := vU ⟨b,true⟩ (by simp)
  have k1 := klein_turn ab (P := U ++ [Mark.mk c true]) (V := [Mark.mk c false])
    (by simp [free_append,free_single,aU,cv.1.symm]) (by simp [free_append,free_single,bU,cv.2.1.symm])
    (free_single.mpr cv.1.symm) (free_single.mpr cv.2.1.symm)
  have k2 := twins_unwind (l := [b,a]) (by simp) (by simp [ab.symm]) U c cU
    (free_twins.mpr (by simp [cv.1.symm,cv.2.1.symm])) (by
      intro m hm
      simp only [twins,List.flatMap_cons,List.flatMap_nil,List.mem_append,List.mem_cons,
        List.not_mem_nil,or_false,or_self] at hm
      rcases hm with rfl | rfl
      · exact bU
      · exact aU)
  have k3 := klein_turn ab (P := U) (V := []) aU bU free_nil free_nil
  simp only [List.append_assoc,List.append_nil] at *
  exact k1.trans (k2.trans k3.symm)

/-- Figure 4.30. A connected sum of two projective planes is the Klein bottle. -/
theorem figure_4_30 : SumOf ProjectivePlane ProjectivePlane KleinBottle := by
  obtain ⟨e⟩ := plane_word 0
  obtain ⟨f⟩ := plane_word 1
  obtain ⟨k⟩ := klein_word (a := 1) (b := 0) (by decide)
  obtain ⟨g⟩ := klein_turn (a := 1) (b := 0) (by decide) (P := []) (V := []) free_nil free_nil
    free_nil free_nil
  exact (word_sum (w := [Mark.mk 0 true,Mark.mk 0 true]) (v := [Mark.mk 1 true,Mark.mk 1 true])
    (by simp) (by simp) (by decide) (twin_unwinds 1) e f p077_l04 p077_l04).congr (k.symm.trans g)
abbrev TwoProjectivePlanesMakeKleinBottle := figure_4_30

/-- Handles followed by at least one doubled letter form a sum of projective planes only. -/
lemma mixed {h : List (ℕ × ℕ)} {t : List ℕ} (ht : t ≠ []) (hp : Paired (grips h ++ twins t)) :
    IteratedSum ProjectivePlane (2*h.length + t.length) (Pasted [grips h ++ twins t]) := by
  obtain ⟨t',l,p,⟨e⟩⟩ := convert h t ht hp
  obtain ⟨f⟩ := twins_same p
  rw [← l]
  have : 0 < t'.length := by
    have := List.length_pos_iff.mpr ht
    omega
  exact (p078_l10 this).2.congr (e.trans f)

/-- Lemma 4.15. The sum of a torus and a projective plane is the sum of three projective
planes. -/
theorem lemma_4_15 : ∃ (S : Type) (_ : TopologicalSpace S),
    SumOf Torus ProjectivePlane S ∧ IteratedSum ProjectivePlane 3 S := by
  obtain ⟨e⟩ := handle_word 0
  obtain ⟨f⟩ := plane_word 2
  exact ⟨_,inferInstance,word_sum (w := handle 0) (v := twins [2]) (by simp [handle])
    (by simp [twins]) (by decide) (twin_unwinds 2) e f p071_l27 p077_l04,
    mixed (h := [(0,1)]) (t := [2]) (by simp) (paired_of (by decide))⟩
abbrev TorusPlusPlaneIsThreePlanes := lemma_4_15

lemma handle_grips (m : ℕ) : HandleWord m = grips ((List.range m).map fun i => (2*i,2*i+1)) := by
  rw [HandleWord,figure_4_28,grips,List.flatMap_map]
  rfl

lemma handle_tally (m a : ℕ) : tally a (HandleWord m) = if a < 2*m then 2 else 0 := by
  induction m with
  | zero => simp [HandleWord,figure_4_28,tally_nil]
  | succ m ih =>
    rw [handle_step,tally_append,ih,handle,tally_cons,tally_cons,tally_cons,tally_cons,tally_nil]
    split_ifs <;> omega

/-- Every sum of `m` tori and `n` projective planes, with `n` positive, is a sum of `2m + n`
projective planes. -/
theorem p091_l10 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ (X Y S : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : TopologicalSpace S),
      IteratedSum Torus m X ∧ IteratedSum ProjectivePlane n Y ∧ SumOf X Y S ∧
      IteratedSum ProjectivePlane (2*m + n) S := by
  set l := (List.range n).map (2*m + ·) with hl
  have ln : l.length = n := by simp [hl]
  have l0 : l ≠ [] := by rw [← List.length_pos_iff,ln]; exact hn
  have nd : l.Nodup := List.nodup_range.map (fun _ _ h => by simpa using h)
  have tw (a : ℕ) : tally a (twins l) = 2 * l.count a := by
    clear hl ln l0 nd
    induction l with
    | nil => rfl
    | cons b l ih => rw [twins_cons,tally_cons,tally_cons,ih,List.count_cons]; split_ifs <;> simp_all <;> try omega
  have hw := handle_tally m
  have lt (a : ℕ) (ha : 0 < l.count a) : 2*m ≤ a := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp ha)
    omega
  have pt : Paired (twins l) := by
    intro a
    have := List.nodup_iff_count_le_one.mp nd a
    rw [tw]; omega
  have ph : Paired (HandleWord m ++ twins l) := by
    intro a
    have h1 := List.nodup_iff_count_le_one.mp nd a
    have h2 := lt a
    rw [tally_append,tw,hw]
    split_ifs <;> omega
  obtain ⟨f⟩ := twins_same pt
  rw [ln] at f
  have s := word_sum (w := HandleWord m) (v := twins l)
    (by obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'; exact handle_ne m)
    (by obtain ⟨a,l',e⟩ := List.exists_cons_of_ne_nil l0; rw [e,twins_cons]; simp)
    (by
      intro k hk
      have h1 : 0 < tally k.label (twins l) := by
        by_contra h
        exact free_tally.mpr (Nat.eq_zero_of_not_pos h) k hk rfl
      rw [tw] at h1
      rw [free_tally,hw,if_neg (not_lt.mpr (lt _ (by omega)))])
    (twins_unwind l0 nd) (.refl _) f (p076_l05_models hm).1 (p078_l10 hn).1
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,(p076_l05_models hm).2,(p078_l10 hn).2,s,?_⟩
  rw [handle_grips] at ph ⊢
  have := mixed l0 ph
  rwa [ln,List.length_map,List.length_range] at this
abbrev ToriAndPlanesAreOnlyPlanes := @p091_l10

/-- Exercise 4.14, first part: the sum of a torus and a Klein bottle is the sum of four
projective planes. -/
theorem exercise_4_14_1 : ∃ (S : Type) (_ : TopologicalSpace S),
    SumOf Torus KleinBottle S ∧ IteratedSum ProjectivePlane 4 S := by
  obtain ⟨e⟩ := handle_word 0
  obtain ⟨f⟩ := klein_word (a := 2) (b := 3) (by decide)
  obtain ⟨g⟩ := klein_turn (a := 2) (b := 3) (by decide) (P := handle 0) (V := []) (by decide)
    (by decide) free_nil free_nil
  rw [List.append_nil,List.append_nil] at g
  exact ⟨_,inferInstance,word_sum (w := handle 0) (by simp [handle]) (by simp) (by decide)
    (klein_unwinds (by decide)) e f p071_l27 p073_l16,
    (mixed (h := [(0,1)]) (t := [3,2]) (by simp) (paired_of (by decide))).congr g⟩
abbrev TorusPlusKleinBottle := exercise_4_14_1

/-- Exercise 4.14, second part: the sum of two Klein bottles is the sum of four projective
planes. -/
theorem exercise_4_14_2 : ∃ (S : Type) (_ : TopologicalSpace S),
    SumOf KleinBottle KleinBottle S ∧ IteratedSum ProjectivePlane 4 S := by
  obtain ⟨e⟩ := klein_word (a := 0) (b := 1) (by decide)
  obtain ⟨f⟩ := klein_word (a := 2) (b := 3) (by decide)
  have g1 := klein_turn (a := 2) (b := 3) (by decide)
    (P := [Mark.mk 0 true,Mark.mk 1 true,Mark.mk 0 true,Mark.mk 1 false]) (V := []) (by decide)
    (by decide) free_nil free_nil
  have g2 := klein_turn (a := 0) (b := 1) (by decide) (P := []) (V := twins [3,2]) free_nil free_nil
    (by decide) (by decide)
  obtain ⟨g⟩ := g1.trans g2
  exact ⟨_,inferInstance,word_sum (by simp) (by simp) (by decide)
    (klein_unwinds (by decide)) e f p073_l16 p073_l16,
    (mixed (h := []) (t := [1,0,3,2]) (by simp) (paired_of (by decide))).congr g⟩
abbrev TwoKleinBottles := exercise_4_14_2

/-- Exercise 4.17(1). Five projective planes. -/
theorem exercise_4_17_1 : IteratedSum ProjectivePlane 5 (Pasted [[Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 true,Mark.mk 3 true,Mark.mk 4 true,
    Mark.mk 2 false,Mark.mk 3 true,Mark.mk 0 false,Mark.mk 1 false,Mark.mk 4 false]]) := by
  obtain ⟨e⟩ := run_same (W := [[Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 true,Mark.mk 3 true,Mark.mk 4 true,
    Mark.mk 2 false,Mark.mk 3 true,Mark.mk 0 false,Mark.mk 1 false,Mark.mk 4 false]]) (V := [CrosscapWord 5]) [
    .roll 7,.gather 3 6,.flip 2,.roll 8,.gather 2 2,.roll 8,.gather 4 6,.roll 8,.gather 0 2,
    .roll 8,.gather 1 4,.flip 0,.flip 2,.name 4 0,.name 4 1,.name 3 2] (by decide +kernel)
  exact (p078_l10 (by decide)).2.congr e
abbrev FirstDirectedPolygon := exercise_4_17_1

/-- Exercise 4.17(2). The two-handled torus. -/
theorem exercise_4_17_2 : IteratedSum Torus 2 (Pasted [[Mark.mk 0 true,Mark.mk 4 false,Mark.mk 0 false,Mark.mk 1 true,Mark.mk 3 true,
    Mark.mk 1 false,Mark.mk 2 true,Mark.mk 4 true,Mark.mk 3 false,Mark.mk 2 false]]) := by
  obtain ⟨e⟩ := run_same (W := [[Mark.mk 0 true,Mark.mk 4 false,Mark.mk 0 false,Mark.mk 1 true,Mark.mk 3 true,
    Mark.mk 1 false,Mark.mk 2 true,Mark.mk 4 true,Mark.mk 3 false,Mark.mk 2 false]]) (V := [HandleWord 2]) [
    .roll 9,.split 2 5,.roll 2,.pick 1,.roll 2,.pick 1,.join 0,.roll 1,.split 2 0,.roll 2,.pick 1,
    .roll 2,.pick 1,.join 1,.roll 3,.flip 2,.zip 2,.flip 3,.roll 7,.assemble 4 3 1 0 1,.roll 4,
    .assemble 0 5 4 0 0,.name 4 0,.name 3 1,.name 4 2,.name 5 3] (by decide +kernel)
  exact (p076_l05_models (by decide)).2.congr e
abbrev SecondDirectedPolygon := exercise_4_17_2

/-- Exercise 4.17(4). Eight projective planes. -/
theorem exercise_4_17_4 : IteratedSum ProjectivePlane 8 (Pasted [[Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 true,Mark.mk 3 true,Mark.mk 1 true,
    Mark.mk 4 true,Mark.mk 0 true,Mark.mk 5 true,Mark.mk 6 true,Mark.mk 3 false,
    Mark.mk 6 false,Mark.mk 7 true,Mark.mk 2 true,Mark.mk 8 true,Mark.mk 5 true,
    Mark.mk 4 false,Mark.mk 8 true,Mark.mk 7 false]]) := by
  obtain ⟨e⟩ := run_same (W := [[Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 true,Mark.mk 3 true,Mark.mk 1 true,
    Mark.mk 4 true,Mark.mk 0 true,Mark.mk 5 true,Mark.mk 6 true,Mark.mk 3 false,
    Mark.mk 6 false,Mark.mk 7 true,Mark.mk 2 true,Mark.mk 8 true,Mark.mk 5 true,
    Mark.mk 4 false,Mark.mk 8 true,Mark.mk 7 false]]) (V := [CrosscapWord 8]) [
    .roll 17,.split 2 9,.roll 2,.pick 1,.roll 6,.over,.roll 1,.pick 1,.join 0,.roll 1,.split 2 0,
    .roll 2,.pick 1,.roll 7,.join 4,.roll 17,.split 2 4,.roll 2,.pick 1,.roll 7,.over,.roll 1,
    .join 5,.roll 17,.split 2 5,.roll 2,.pick 1,.roll 2,.pick 1,.join 6,.roll 3,.flip 7,.zip 7,
    .roll 8,.gather 2 8,.flip 0,.roll 11,.gather 0 10,.roll 14,.gather 4 3,.roll 10,.gather 9 6,
    .flip 8,.roll 10,.assemble 8 3 8 0 1,.flip 1,.roll 12,.assemble 5 1 4 2 6,.roll 6,
    .trade 8 3 9,.roll 12,.trade 5 1 3,.flip 4,.flip 0,.flip 2,.name 8 0,.name 9 1,.name 4 2,
    .name 8 3,.name 9 5,.name 9 6,.name 8 7] (by decide +kernel)
  exact (p078_l10 (by decide)).2.congr e
abbrev FourthDirectedPolygon := exercise_4_17_4

/-- Figure 4.54. The two sides of a twisted pair can be made adjacent, whatever the other sides
are. Repeating this, every polygon with a twisted pair becomes a sum of projective planes. -/
theorem figure_4_54 :
    (∀ {a : ℕ} {s : Bool} {P Q T : Word}, Free a P → Free a Q → Free a T →
      Same [P ++ [Mark.mk a s] ++ Q ++ [Mark.mk a s] ++ T]
        [P ++ back Q ++ T ++ [Mark.mk a true,Mark.mk a true]]) ∧
    ∀ {w : Word}, Paired w → w ≠ [] → ¬ Level w →
      ∃ n, 0 < n ∧ IteratedSum ProjectivePlane n (Pasted [w]) := by
  constructor
  · intro a s P Q T aP aQ aT
    have := twist_step (s := s) (S := []) (V := []) aP aQ aT free_nil free_nil
    simpa only [List.append_nil] using this
  · intro w hp ne tw
    rcases word_types hp ne with ⟨l,_⟩ | ⟨_,n,⟨e⟩⟩
    · exact absurd l tw
    · exact ⟨n+1,n.succ_pos,(crosscaps n).2.congr e⟩
abbrev CollectingTwistedPairs := @figure_4_54

/-- Figure 4.57. Two interlocked opposing pairs can be gathered into one torus block, whatever
the other sides are. Without twisted pairs the surface is the sphere or a sum of tori. -/
theorem figure_4_57 :
    (∀ {a b : ℕ} {s r : Bool} {P X Y Z T : Word}, a ≠ b →
      Free a P → Free a X → Free a Y → Free a Z → Free a T →
      Free b P → Free b X → Free b Y → Free b Z → Free b T →
      Same [P ++ [Mark.mk a s] ++ X ++ [Mark.mk b r] ++ Y ++ [Mark.mk a !s] ++ Z ++ [Mark.mk b !r] ++ T]
        [P ++ Z ++ Y ++ X ++ T ++
          [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]]) ∧
    ∀ {w : Word}, Paired w → w ≠ [] → Level w → Nonempty (Pasted [w] ≃ₜ Chapter01.Globe) ∨
      ∃ n, 0 < n ∧ IteratedSum Torus n (Pasted [w]) := by
  constructor
  · intro a b s r P X Y Z T ab aP aX aY aZ aT bP bX bY bZ bT
    have := handle_step' (s := s) (r := r) (S := []) ab aP aX aY aZ aT free_nil bP bX bY bZ bT free_nil
    simpa only [List.append_nil] using this
  · intro w hp ne lv
    rcases word_types hp ne with ⟨_,⟨a,⟨e⟩⟩ | ⟨n,⟨e⟩⟩⟩ | ⟨l,_⟩
    · obtain ⟨f⟩ := sphere_word a
      exact .inl ⟨e.trans f⟩
    · exact .inr ⟨n+1,n.succ_pos,(handles n).2.congr e⟩
    · exact absurd lv l
abbrev CollectingOpposingPairs := @figure_4_57

end Words
end Kinsey.TopologyOfSurfaces.Chapter04
