import Kinsey.TopologyOfSurfaces.Chapter05.MergedCountries

/-! When only two countries meet at a junction, the two borders ending there are one border drawn in
two pieces. One of the pieces can be deleted from the pasting instructions. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Set Chapter04 Chapter04.Words

/-- Remove all sides with one label. -/
def drop (b : ℕ) (w : Word) : Word := w.filter fun m => decide (m.label ≠ b)

/-- Removing a label does not change the pasted space. -/
def Slims (b : ℕ) (W : List Word) : Prop := Same W (W.map (drop b))

lemma drop_append (b : ℕ) (v w : Word) : drop b (v ++ w) = drop b v ++ drop b w := List.filter_append ..
lemma drop_cons (b c : ℕ) (s : Bool) (w : Word) :
    drop b (Mark.mk c s :: w) = if c = b then drop b w else Mark.mk c s :: drop b w := by
  by_cases h : c = b <;> simp [drop,h]
lemma drop_nil (b : ℕ) : drop b [] = [] := rfl
lemma drop_free {b : ℕ} {w : Word} (h : Free b w) : drop b w = w :=
  List.filter_eq_self.mpr fun m hm => decide_eq_true (h m hm)
lemma drop_all {b : ℕ} {S : List Word} (h : ∀ w ∈ S, Free b w) : S.map (drop b) = S :=
  (List.map_congr_left fun w hw => drop_free (h w hw)).trans (List.map_id S)
lemma drop_back (b : ℕ) (w : Word) : drop b (back w) = back (drop b w) := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨c,s⟩ := m
    have e (w : Word) : back (Mark.mk c s :: w) = back w ++ [Mark.mk c !s] := by simp [back,Mark.turn]
    rw [e,drop_append,ih,drop_cons,drop_cons]
    split_ifs
    · simp [drop_nil]
    · rw [e,drop_nil]
lemma drop_paint (b : ℕ) (s : ℕ → Bool) (w : Word) :
    drop b (w.map (paint (Equiv.refl ℕ) s)) = (drop b w).map (paint (Equiv.refl ℕ) s) := by
  simp only [drop,List.filter_map]
  rfl

lemma Slims.perm {b : ℕ} {W V : List Word} (h : Slims b V) (p : W.Perm V) : Slims b W :=
  (shuffle p).trans (h.trans (shuffle (p.map _).symm))

lemma Slims.roll {b : ℕ} {A B : Word} {R : List Word} (h : Slims b ((B++A)::R)) : Slims b ((A++B)::R) := by
  refine (Words.roll A B R).trans (h.trans ?_)
  simp only [List.map_cons,drop_append]
  exact Words.roll _ _ _

lemma Slims.turn {b : ℕ} {w : Word} {R : List Word} (h : Slims b (back w::R)) : Slims b (w::R) := by
  refine (overturn w R).trans (h.trans ?_)
  simp only [List.map_cons,drop_back]
  exact (overturn _ _).symm

lemma Slims.signs {b : ℕ} {W : List Word} (s : ℕ → Bool)
    (h : Slims b (W.map (List.map (paint (Equiv.refl ℕ) s)))) : Slims b W := by
  refine (recolor (Equiv.refl ℕ) s W).trans (h.trans ?_)
  have e : (W.map (List.map (paint (Equiv.refl ℕ) s))).map (drop b) =
      (W.map (drop b)).map (List.map (paint (Equiv.refl ℕ) s)) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun w _ => drop_paint b s w
  rw [e]
  exact (recolor _ s _).symm

lemma swap_words (u v : Word) (S : List Word) : Same (u::v::S) (v::u::S) := shuffle (.swap v u S)

lemma roll_second (u A B : Word) (S : List Word) : Same (u::(A++B)::S) (u::(B++A)::S) :=
  (swap_words _ _ _).trans ((roll A B _).trans (swap_words _ _ _))

lemma turn_second (u w : Word) (S : List Word) : Same (u::w::S) (u::back w::S) :=
  (swap_words _ _ _).trans ((overturn w _).trans (swap_words _ _ _))

lemma zip_back {B : Word} {R : List Word} {a : ℕ} (hB : B ≠ []) (fB : Free a B)
    (fR : ∀ w ∈ R, Free a w) : Same ((B ++ [Mark.mk a false,Mark.mk a true]) :: R) (B :: R) := by
  refine (flip (a := a) _).trans ?_
  simp only [List.map_cons,List.map_append,flip_free fB,flip_free_all fR]
  simpa [paint] using zip hB fB fR

/-- A triangle and a polygon that share two consecutive sides make one polygon. -/
lemma close {a b c : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {T : Word} {S : List Word}
    (aT : Free a T) (bT : Free b T) (aS : ∀ w ∈ S, Free a w) (bS : ∀ w ∈ S, Free b w) :
    Same ([Mark.mk a true,Mark.mk b true,Mark.mk c true] :: (T ++ [Mark.mk b false,Mark.mk a false]) :: S)
      ((Mark.mk c true :: T) :: S) := by
  have one := roll [Mark.mk a true] [Mark.mk b true,Mark.mk c true]
    ((T ++ [Mark.mk b false,Mark.mk a false]) :: S)
  have two := (cut (A := [Mark.mk b true,Mark.mk c true]) (B := T ++ [Mark.mk b false]) (R := S) (d := a)
    (by simp) (by simp) (by simp [free_cons,free_nil,ab.symm,ac.symm])
    (by simp [free_append,free_cons,free_nil,aT,ab.symm]) aS).symm
  have three := roll [Mark.mk b true] (Mark.mk c true :: T ++ [Mark.mk b false]) S
  have four := zip_back (B := Mark.mk c true :: T) (R := S) (a := b) (by simp)
    (by simp [free_cons,bT,bc.symm]) bS
  refine one.trans ?_
  simp only [List.append_assoc,List.cons_append,List.nil_append] at two three four ⊢
  exact two.trans (three.trans four)

/-- Rename the auxiliary side. -/
lemma settle {a c : ℕ} (ac : a ≠ c) {W : List Word} : Same W
    (W.map (List.map (paint (Equiv.swap c a) fun k => decide (k ≠ c)))) := recolor _ _ _

lemma settle_free {a c : ℕ} {w : Word} (ha : Free a w) (hc : Free c w) :
    w.map (paint (Equiv.swap c a) fun k => decide (k ≠ c)) = w :=
  paint_free fun m hm => ⟨Equiv.swap_apply_of_ne_of_ne (hc m hm) (ha m hm),decide_eq_true (hc m hm)⟩

lemma settle_all {a c : ℕ} {S : List Word} (ha : ∀ w ∈ S, Free a w) (hc : ∀ w ∈ S, Free c w) :
    S.map (List.map (paint (Equiv.swap c a) fun k => decide (k ≠ c))) = S :=
  (List.map_congr_left fun w hw => settle_free (ha w hw) (hc w hw)).trans (List.map_id S)

/-- Two polygons share two consecutive sides. -/
lemma pair_plain {a b : ℕ} (ab : a ≠ b) {U T : Word} {S : List Word} (ne : U ≠ [])
    (aU : Free a U) (bU : Free b U) (aT : Free a T) (bT : Free b T)
    (aS : ∀ w ∈ S, Free a w) (bS : ∀ w ∈ S, Free b w) :
    Slims b (([Mark.mk a true,Mark.mk b true] ++ U) :: (T ++ [Mark.mk b false,Mark.mk a false]) :: S) := by
  obtain ⟨c,hc⟩ := fresh (([Mark.mk a true,Mark.mk b true] ++ U) :: (T ++ [Mark.mk b false,Mark.mk a false]) :: S)
  simp only [List.forall_mem_cons,free_append,free_cons,free_nil,and_true] at hc
  obtain ⟨⟨⟨ac,bc⟩,cU⟩,⟨cT,_⟩,cS⟩ := hc
  have one := cut (A := [Mark.mk a true,Mark.mk b true]) (B := U)
    (R := (T ++ [Mark.mk b false,Mark.mk a false]) :: S) (d := c) (by simp) ne
    (by simp [free_cons,free_nil,ac,bc]) cU
    (by simpa [free_append,free_cons,free_nil,ac,bc,cT] using cS)
  have two := shuffle (.cons [Mark.mk a true,Mark.mk b true,Mark.mk c true]
    (.swap (T ++ [Mark.mk b false,Mark.mk a false]) (U ++ [Mark.mk c false]) S))
  have three := close ab ac bc aT bT (S := (U ++ [Mark.mk c false]) :: S)
    (by simpa [free_append,free_cons,free_nil,aU,ac.symm] using aS)
    (by simpa [free_append,free_cons,free_nil,bU,bc.symm] using bS)
  refine one.trans (two.trans (three.trans ((settle ac).trans ?_)))
  simp only [List.map_cons,List.map_append,settle_free aU cU,settle_free aT cT,settle_all aS cS,drop_append,
    drop_cons,drop_nil,drop_free bU,drop_free bT,drop_all bS,if_neg ab,if_pos,List.map_nil]
  have f : paint (Equiv.swap c a) (fun k => decide (k ≠ c)) (Mark.mk c true) = Mark.mk a false := by simp [paint]
  have g : paint (Equiv.swap c a) (fun k => decide (k ≠ c)) (Mark.mk c false) = Mark.mk a true := by simp [paint]
  rw [f,g]
  exact (swap_words _ _ _).trans ((roll U [Mark.mk a true] _).trans (roll_second _ [Mark.mk a false] T S))

/-- One polygon has two consecutive sides twice, in opposite directions. -/
lemma twice_plain {a b : ℕ} (ab : a ≠ b) {P Q : Word} {S : List Word}
    (aP : Free a P) (bP : Free b P) (aQ : Free a Q) (bQ : Free b Q)
    (aS : ∀ w ∈ S, Free a w) (bS : ∀ w ∈ S, Free b w) :
    Slims b (([Mark.mk a true,Mark.mk b true] ++ (P ++ [Mark.mk b false,Mark.mk a false] ++ Q)) :: S) := by
  obtain ⟨c,hc⟩ := fresh (([Mark.mk a true,Mark.mk b true] ++ (P ++ [Mark.mk b false,Mark.mk a false] ++ Q)) :: S)
  simp only [List.forall_mem_cons,free_append,free_cons,free_nil,and_true] at hc
  obtain ⟨⟨⟨ac,bc⟩,⟨cP,_⟩,cQ⟩,cS⟩ := hc
  have one := cut (A := [Mark.mk a true,Mark.mk b true]) (B := P ++ [Mark.mk b false,Mark.mk a false] ++ Q)
    (R := S) (d := c) (by simp) (by simp)
    (by simp [free_cons,free_nil,ac,bc]) (by simp [free_append,free_cons,free_nil,ac,bc,cP,cQ]) cS
  have two := roll_second [Mark.mk a true,Mark.mk b true,Mark.mk c true]
    (P ++ [Mark.mk b false,Mark.mk a false]) (Q ++ [Mark.mk c false]) S
  have three := close ab ac bc (T := Q ++ [Mark.mk c false] ++ P) (S := S)
    (by simp [free_append,free_cons,free_nil,aP,aQ,ac.symm])
    (by simp [free_append,free_cons,free_nil,bP,bQ,bc.symm]) aS bS
  simp only [List.append_assoc,List.cons_append,List.nil_append] at one two three ⊢
  refine one.trans (two.trans (three.trans ((settle ac).trans ?_)))
  simp only [List.map_cons,List.map_append,settle_free aP cP,settle_free aQ cQ,settle_all aS cS,drop_append,
    drop_cons,drop_nil,drop_free bP,drop_free bQ,drop_all bS,if_neg ab,if_pos,List.map_nil]
  have f : paint (Equiv.swap c a) (fun k => decide (k ≠ c)) (Mark.mk c true) = Mark.mk a false := by simp [paint]
  have g : paint (Equiv.swap c a) (fun k => decide (k ≠ c)) (Mark.mk c false) = Mark.mk a true := by simp [paint]
  rw [f,g]
  have := roll (Mark.mk a false :: Q) (Mark.mk a true :: P) S
  simpa using this

/-- One polygon has two consecutive sides twice, in the same direction. -/
lemma again_plain {a b : ℕ} (ab : a ≠ b) {P Q : Word} {S : List Word}
    (aP : Free a P) (bP : Free b P) (aQ : Free a Q) (bQ : Free b Q)
    (aS : ∀ w ∈ S, Free a w) (bS : ∀ w ∈ S, Free b w) :
    Slims b (([Mark.mk a true,Mark.mk b true] ++ (P ++ [Mark.mk a true,Mark.mk b true] ++ Q)) :: S) := by
  obtain ⟨c,hc⟩ := fresh (([Mark.mk a true,Mark.mk b true] ++ (P ++ [Mark.mk a true,Mark.mk b true] ++ Q)) :: S)
  simp only [List.forall_mem_cons,free_append,free_cons,free_nil,and_true] at hc
  obtain ⟨⟨⟨ac,bc⟩,⟨cP,_⟩,cQ⟩,cS⟩ := hc
  have one := cut (A := [Mark.mk a true,Mark.mk b true]) (B := P ++ [Mark.mk a true,Mark.mk b true] ++ Q)
    (R := S) (d := c) (by simp) (by simp)
    (by simp [free_cons,free_nil,ac,bc]) (by simp [free_append,free_cons,free_nil,ac,bc,cP,cQ]) cS
  have two := turn_second [Mark.mk a true,Mark.mk b true,Mark.mk c true]
    (P ++ [Mark.mk a true,Mark.mk b true] ++ Q ++ [Mark.mk c false]) S
  have e : back (P ++ [Mark.mk a true,Mark.mk b true] ++ Q ++ [Mark.mk c false]) =
      (Mark.mk c true :: back Q ++ [Mark.mk b false,Mark.mk a false]) ++ back P := by
    simp [back,Mark.turn]
  rw [e] at two
  have more := roll_second [Mark.mk a true,Mark.mk b true,Mark.mk c true]
    (Mark.mk c true :: back Q ++ [Mark.mk b false,Mark.mk a false]) (back P) S
  have three := close ab ac bc (T := back P ++ Mark.mk c true :: back Q) (S := S)
    (by simp [free_append,free_cons,free_nil,aP.back,aQ.back,ac.symm])
    (by simp [free_append,free_cons,free_nil,bP.back,bQ.back,bc.symm]) aS bS
  have four := overturn (Mark.mk c true :: (back P ++ Mark.mk c true :: back Q)) S
  have e' : back (Mark.mk c true :: (back P ++ Mark.mk c true :: back Q)) =
      Q ++ Mark.mk c false :: P ++ [Mark.mk c false] := by
    have k (w : Word) : back (Mark.mk c true :: w) = back w ++ [Mark.mk c false] := by simp [back,Mark.turn]
    rw [k,back_append,k,back_back,back_back]; simp
  rw [e'] at four
  simp only [List.append_assoc,List.cons_append,List.nil_append] at one two more three four ⊢
  refine one.trans (two.trans (more.trans (three.trans (four.trans ((settle ac).trans ?_)))))
  simp only [List.map_cons,List.map_append,settle_free aP cP,settle_free aQ cQ,settle_all aS cS,drop_append,
    drop_cons,drop_nil,drop_free bP,drop_free bQ,drop_all bS,if_neg ab,if_pos,List.map_nil]
  have g : paint (Equiv.swap c a) (fun k => decide (k ≠ c)) (Mark.mk c false) = Mark.mk a true := by simp [paint]
  rw [g]
  have := roll (Q ++ [Mark.mk a true]) (P ++ [Mark.mk a true]) S
  have that := roll P (Mark.mk a true :: Q ++ [Mark.mk a true]) S
  have last := roll (Mark.mk a true :: Q) (Mark.mk a true :: P) S
  simp only [List.append_assoc,List.cons_append,List.nil_append] at this that last ⊢
  exact this.trans (that.trans last)

end Kinsey.TopologyOfSurfaces.Chapter05.Seven
