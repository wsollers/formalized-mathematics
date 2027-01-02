import Kinsey.TopologyOfSurfaces.Chapter04.MeshDevelop

/-! A connected pile of polygons whose sides are glued in pairs can be joined into one polygon
(Theorem 4.14, Step 1, for arbitrary polygons). -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Function

private lemma with_twins (A : Word) {b : ℕ} (hA : Free b A) (R : List Word) (hR : ∀ w ∈ R, Free b w)
    (ne : A ≠ []) : Same ((A ++ [Mark.mk b true,Mark.mk b false]) :: R) (A :: R) := zip ne hA hR

/-- Two polygons glued along one side are one polygon; nothing but a folded pair is left when that
side was all there was. -/
lemma join_pair {Q P : Word} {R : List Word} {a : ℕ} (aQ : Free a Q) (aP : Free a P)
    (aR : ∀ w ∈ R, Free a w) : ∃ V, V ≠ [] ∧ Same ((Q ++ [Mark.mk a true]) :: (P ++ [Mark.mk a false]) :: R) (V :: R) ∧
      (V = Q ++ P ∨ Q = [] ∧ P = [] ∧ ∃ b, (∀ w ∈ R, Free b w) ∧ V = [Mark.mk b true,Mark.mk b false]) := by
  obtain ⟨b,hb⟩ := fresh ((Q ++ [Mark.mk a true]) :: (P ++ [Mark.mk a false]) :: R)
  have b1 := hb _ (List.mem_cons_self)
  have b2 := hb _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bR (w) (h : w ∈ R) := hb w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  obtain ⟨d,hd⟩ := fresh ([Mark.mk b true] :: (Q ++ [Mark.mk a true]) :: (P ++ [Mark.mk a false]) :: R)
  have db : b ≠ d := free_single.mp (hd _ List.mem_cons_self)
  have d1 := hd _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have d2 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have dR (w) (h : w ∈ R) := hd w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  rw [free_append] at b1 b2 d1 d2
  have ab : a ≠ b := free_single.mp b1.2
  have ad : a ≠ d := free_single.mp d1.2
  let B : Word := [Mark.mk b true,Mark.mk b false]
  let D : Word := [Mark.mk d true,Mark.mk d false]
  have aB : Free a B := by simp [B,Free,ab.symm]
  have aD : Free a D := by simp [D,Free,ad.symm]
  have dB : Free d B := by simp [B,Free,db]
  have bD : Free b D := by simp [D,Free,db.symm]
  have all : ∀ w ∈ (P ++ [Mark.mk a false]) :: R, Free b w := by
    intro w h
    rcases List.mem_cons.mp h with rfl | h
    · exact free_append.mpr b2
    · exact bR w h
  have s1 := (with_twins _ (free_append.mpr b1) _ all (by simp)).symm.trans
    (roll (Q ++ [Mark.mk a true]) B _)
  have s2 : Same ((B ++ (Q ++ [Mark.mk a true])) :: (P ++ [Mark.mk a false]) :: R)
      ((D ++ (P ++ [Mark.mk a false])) :: (B ++ (Q ++ [Mark.mk a true])) :: R) := by
    refine (shuffle (List.Perm.swap _ _ _)).trans ((with_twins _ (free_append.mpr d2) _ ?_ (by simp)).symm.trans
      (roll (P ++ [Mark.mk a false]) D _))
    intro w h
    rcases List.mem_cons.mp h with rfl | h
    · exact free_append.mpr ⟨dB,free_append.mpr d1⟩
    · exact dR w h
  have s3 := cut (A := B ++ Q) (B := D ++ P) (R := R) (d := a) (by simp [B]) (by simp [D])
    (free_append.mpr ⟨aB,aQ⟩) (free_append.mpr ⟨aD,aP⟩) aR
  have s4 : Same ((Q ++ [Mark.mk a true]) :: (P ++ [Mark.mk a false]) :: R) ((B ++ Q ++ (D ++ P)) :: R) := by
    refine s1.trans (s2.trans ((shuffle (List.Perm.swap _ _ _)).trans ?_))
    simpa only [List.append_assoc] using s3.symm
  have s5 : Same ((B ++ Q ++ (D ++ P)) :: R) ((Q ++ D ++ P) :: R) := by
    have k := roll B (Q ++ D ++ P) R
    have l := with_twins (Q ++ D ++ P) (free_append.mpr ⟨free_append.mpr ⟨b1.1,bD⟩,b2.1⟩) R bR (by simp [D])
    simp only [List.append_assoc] at *
    exact k.trans l
  have s6 : Same ((Q ++ D ++ P) :: R) ((P ++ Q ++ D) :: R) := by
    simpa only [List.append_assoc] using roll (Q ++ D) P R
  by_cases e : P ++ Q = []
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e
    exact ⟨D,by simp [D],s4.trans (s5.trans s6),.inr ⟨rfl,rfl,d,dR,rfl⟩⟩
  · refine ⟨Q ++ P,fun h => e (by rw [List.append_eq_nil_iff] at *; exact h.symm),?_,.inl rfl⟩
    exact s4.trans (s5.trans (s6.trans ((with_twins (P ++ Q) (free_append.mpr ⟨d2.1,d1.1⟩) R dR e).trans
      (roll P Q R))))

/-- Bring a side with a given label to the end of its polygon, pointing along the perimeter or
against it as wished. -/
lemma bring {w : Word} {a : ℕ} (h : 0 < tally a w) (b : Bool) :
    ∃ P, (∀ R, Same (w :: R) ((P ++ [Mark.mk a b]) :: R)) ∧
      (∀ c, tally c (P ++ [Mark.mk a b]) = tally c w) ∧
      (Mark.mk a (!b) ∉ w → ∀ c, tilt c (P ++ [Mark.mk a b]) = tilt c w) := by
  obtain ⟨A,s,B,rfl⟩ := tally_split h
  by_cases e : s = b
  · subst e
    refine ⟨B ++ A,fun R => ?_,fun c => ?_,fun _ c => ?_⟩
    · simpa only [List.append_assoc] using roll (A ++ [Mark.mk a s]) B R
    · simp only [tally_append]; omega
    · simp only [tilt_append]; ring
  · obtain rfl : b = !s := by cases s <;> cases b <;> simp_all
    refine ⟨back A ++ back B,fun R => ?_,fun c => ?_,fun n => (n (by simp)).elim⟩
    · have k := roll A ([Mark.mk a s] ++ B) R
      have l := overturn ([Mark.mk a s] ++ B ++ A) R
      simp only [back_append,back_single,List.append_assoc] at *
      have m := (k.trans l).trans (by simpa only [List.append_assoc] using Same.refl _)
      exact m
    · simp only [tally_append,tally_back,tally_cons,tally_nil]; omega

lemma flatten_cons (a : ℕ) (w : Word) (R : List Word) :
    tally a (w :: R).flatten = tally a w + tally a R.flatten := by rw [List.flatten_cons,tally_append]

lemma free_flatten {a : ℕ} {R : List Word} (h : tally a R.flatten = 0) : ∀ w ∈ R, Free a w := by
  intro w hw m hm
  exact (free_tally.mpr h) m (List.mem_flatten.mpr ⟨w,hw,hm⟩)

/-- In a connected pile of at least two polygons the first one shares a label with another one. -/
lemma linked_first {w : Word} {R : List Word} (hR : R ≠ []) [PreconnectedSpace (Pasted (w :: R))] :
    ∃ a, 0 < tally a w ∧ 0 < tally a R.flatten := by
  by_contra no
  push Not at no
  let P : Pasted (w :: R) → Prop := Quot.lift (fun x => x.1.val = 0) fun x y r => by
    obtain ⟨c,t,⟨i,b,hi,_⟩,⟨j,d,hj,_⟩⟩ := r
    have key {x y : Fin (w :: R).length} {i j : ℕ} {b d : Bool} (hi : ((w :: R).get x)[i]? = some ⟨c,b⟩)
        (hj : ((w :: R).get y)[j]? = some ⟨c,d⟩) (hx : x.val = 0) : y.val = 0 := by
      by_contra hy
      obtain rfl : x = ⟨0,Nat.succ_pos _⟩ := Fin.ext hx
      obtain ⟨k,rfl⟩ : ∃ k : Fin R.length, y = k.succ := ⟨_,(Fin.succ_pred y fun h => hy (congrArg Fin.val h)).symm⟩
      have m1 : Mark.mk c b ∈ w := List.mem_of_getElem? hi
      have m2 : Mark.mk c d ∈ R.get k := List.mem_of_getElem? hj
      have t1 : 0 < tally c w := List.count_pos_iff.mpr (List.mem_map_of_mem m1)
      have t2 : 0 < tally c R.flatten := List.count_pos_iff.mpr
        (List.mem_map_of_mem (f := Mark.label) (List.mem_flatten.mpr ⟨_,List.get_mem R k,m2⟩))
      exact absurd (no c t1) (by omega)
    exact propext ⟨key hi hj,key hj hi⟩
  have op (r : Fin (w :: R).length → Prop) : IsOpen {x : Fin (w :: R).length × Chapter01.Disc | r x.1} :=
    (isOpen_discrete {i | r i}).preimage continuous_fst
  have c : IsClopen {x | P x} :=
    ⟨⟨isQuotientMap_quot_mk.isOpen_preimage.mp (op fun i => ¬ i.val = 0)⟩,
      isQuotientMap_quot_mk.isOpen_preimage.mp (op fun i => i.val = 0)⟩
  have at_ (i : Fin (w :: R).length) :
      (Quot.mk _ (i,(⟨0,by simp⟩ : Chapter01.Disc)) : Pasted (w :: R)) ∈ {x | P x} ↔ i.val = 0 := Iff.rfl
  have h0 := at_ ⟨0,Nat.succ_pos _⟩
  have h1 := at_ ⟨1,by simpa using List.length_pos_iff.mpr hR⟩
  rcases isClopen_iff.mp c with k | k
  · rw [k] at h0; simp at h0
  · rw [k] at h1; simp at h1

lemma tilt_one {w : Word} {a : ℕ} {b : Bool} (h : tally a w = 1) (m : Mark.mk a b ∈ w) :
    tilt a w = (if b then 1 else -1) ∧ Mark.mk a (!b) ∉ w := by
  obtain ⟨A,s,B,rfl⟩ := tally_split (a := a) (w := w) (by omega)
  simp only [tally_append,tally_cons,tally_nil,if_true] at h
  have fA : Free a A := free_tally.mpr (by omega)
  have fB : Free a B := free_tally.mpr (by omega)
  have key {c : Bool} (m : Mark.mk a c ∈ A ++ [Mark.mk a s] ++ B) : c = s := by
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with (m | m) | m
    · exact (fA _ m rfl).elim
    · exact (Mark.mk.inj m).2
    · exact (fB _ m rfl).elim
  obtain rfl := key m
  refine ⟨?_,fun n => by simpa using key n⟩
  rw [tilt_append,tilt_append,tilt_free fA,tilt_free fB,tilt_cons,tilt_nil]; simp

lemma tilt_flatten (a : ℕ) (W : List Word) : tilt a W.flatten = (W.map (tilt a)).sum := by
  induction W with
  | nil => rfl
  | cons w W ih => rw [List.flatten_cons,tilt_append,ih,List.map_cons,List.sum_cons]

lemma tilt_perm {W V : List Word} (h : W.Perm V) (a : ℕ) : tilt a W.flatten = tilt a V.flatten := by
  rw [tilt_flatten,tilt_flatten]; exact (h.map _).sum_eq

lemma tally_perm {W V : List Word} (h : W.Perm V) (a : ℕ) : tally a W.flatten = tally a V.flatten := by
  rw [tally_flatten,tally_flatten]; exact (h.map _).sum_eq

/-- A connected closed pile of polygons is pasted into one polygon. If the sides of each pair run
against each other in the pile, they still do in the polygon. -/
theorem one_word : ∀ (W : List Word), W ≠ [] → (∀ w ∈ W, w ≠ []) →
    (∀ a, tally a W.flatten = 0 ∨ tally a W.flatten = 2) → PreconnectedSpace (Pasted W) →
    ∃ v, v ≠ [] ∧ Paired v ∧ Same W [v] ∧ ((∀ a, tilt a W.flatten = 0) → Level v)
  | [],h,_,_,_ => (h rfl).elim
  | [w],_,ne,two,_ => ⟨w,ne w (by simp),fun a => by simpa using two a,.refl _,fun h a => by simpa using h a⟩
  | w :: u :: R,_,ne,two,hc => by
    obtain ⟨a,ha,hb⟩ := linked_first (w := w) (R := u :: R) (by simp)
    obtain ⟨z,hz,hza⟩ : ∃ z ∈ u :: R, 0 < tally a z := by
      by_contra no
      push Not at no
      have f : Free a (u :: R).flatten := fun m hm => by
        obtain ⟨z,hz,hm⟩ := List.mem_flatten.mp hm
        exact free_tally.mpr (Nat.le_zero.mp (no z hz)) m hm
      rw [free_tally.mp f] at hb
      exact hb.false
    obtain ⟨T,pT⟩ : ∃ T, (u :: R).Perm (z :: T) := ⟨_,List.perm_cons_erase hz⟩
    have sum (c) : tally c w + (tally c z + tally c T.flatten) = tally c (w :: u :: R).flatten := by
      rw [flatten_cons,tally_perm pT,flatten_cons]
    have turn (c) : tilt c (w :: u :: R).flatten = tilt c w + (tilt c z + tilt c T.flatten) := by
      rw [List.flatten_cons,tilt_append,tilt_perm pT,List.flatten_cons,tilt_append]
    have wa : tally a w = 1 := by have := two a; rw [← sum] at this; omega
    have za : tally a z = 1 := by have := two a; rw [← sum] at this; omega
    have Ta : tally a T.flatten = 0 := by have := two a; rw [← sum] at this; omega
    have Tt : tilt a T.flatten = 0 := tilt_free (free_tally.mpr Ta)
    obtain ⟨x,y,S,p,hx,hy,lS,dir⟩ : ∃ x y S, (w :: u :: R).Perm (x :: y :: S) ∧ 0 < tally a x ∧ 0 < tally a y ∧
        S.length = R.length ∧ ((∀ a, tilt a (w :: u :: R).flatten = 0) → Mark.mk a false ∉ x ∧ Mark.mk a true ∉ y) := by
      have lT : T.length = R.length := by simpa using pT.length_eq.symm
      by_cases k : Mark.mk a false ∈ w
      · refine ⟨z,w,T,(pT.cons w).trans (List.Perm.swap _ _ _),hza,ha,lT,fun o => ⟨fun m => ?_,(tilt_one wa k).2⟩⟩
        have := o a
        rw [turn,(tilt_one wa k).1,(tilt_one za m).1,Tt] at this
        simp at this
      · obtain ⟨A,s,B,e⟩ := tally_split ha
        have mw : Mark.mk a s ∈ w := by rw [e]; simp
        obtain rfl : s = true := by
          by_contra n
          rw [Bool.not_eq_true] at n
          exact k (n ▸ mw)
        refine ⟨w,z,T,pT.cons w,ha,hza,lT,fun o => ⟨k,fun m => ?_⟩⟩
        have := o a
        rw [turn,(tilt_one wa mw).1,(tilt_one za m).1,Tt] at this
        simp at this
    obtain ⟨Q,sQ,tQ,oQ⟩ := bring hx true
    obtain ⟨P,sP,tP,oP⟩ := bring hy false
    have tot (c) : tally c x + (tally c y + tally c S.flatten) = 0 ∨
        tally c x + (tally c y + tally c S.flatten) = 2 := by
      rw [← flatten_cons,← flatten_cons,← tally_perm p]
      exact two c
    have q (c) := tQ c
    have p' (c) := tP c
    simp only [tally_append,tally_cons,tally_nil] at q p'
    have qa := q a
    have pa := p' a
    have ta := tot a
    simp only [if_true] at qa pa
    have aQ : Free a Q := free_tally.mpr (by omega)
    have aP : Free a P := free_tally.mpr (by omega)
    have aS : ∀ w ∈ S, Free a w := free_flatten (by omega)
    obtain ⟨V,nV,sV,hV⟩ := join_pair aQ aP aS
    have s : Same (w :: u :: R) (V :: S) := by
      refine (shuffle p).trans ((sQ _).trans ((shuffle (List.Perm.swap _ _ _)).trans
        ((sP _).trans ((shuffle (List.Perm.swap _ _ _)).trans sV))))
    have hn : ∀ w ∈ V :: S, w ≠ [] := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact nV
      · exact ne v (p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
    have ht (c) : tally c (V :: S).flatten = 0 ∨ tally c (V :: S).flatten = 2 := by
      rw [flatten_cons]
      rcases hV with rfl | ⟨rfl,rfl,b,hb,rfl⟩
      · by_cases e : a = c
        · subst e
          left
          rw [free_tally.mp (free_append.mpr ⟨aQ,aP⟩)]
          omega
        · have := tot c
          have qc := q c
          have pc := p' c
          rw [if_neg e] at qc pc
          rw [tally_append]
          omega
      · have bS : tally b S.flatten = 0 := free_tally.mp fun m hm => by
          obtain ⟨w,hw,hm⟩ := List.mem_flatten.mp hm
          exact hb w hw m hm
        by_cases e : b = c
        · subst e
          right
          simp [tally_cons,tally_nil,bS]
        · have := tot c
          have qc := q c
          have pc := p' c
          simp only [tally_cons,tally_nil,if_neg e]
          simp only [tally_nil] at qc pc
          by_cases k : a = c
          · subst k; simp only [if_true] at qc pc; omega
          · rw [if_neg k] at qc pc; omega
    have hl (o : ∀ a, tilt a (w :: u :: R).flatten = 0) (c) : tilt c (V :: S).flatten = 0 := by
      have t := o c
      rw [tilt_perm p,List.flatten_cons,tilt_append,List.flatten_cons,tilt_append,
        ← oQ (dir o).1 c,← oP (dir o).2 c,tilt_append,tilt_append,tilt_cons,tilt_cons,tilt_nil] at t
      rw [List.flatten_cons,tilt_append]
      have v : tilt c V = tilt c Q + tilt c P := by
        rcases hV with rfl | ⟨rfl,rfl,b,_,rfl⟩
        · exact tilt_append _ _ _
        · by_cases e : b = c <;> simp [tilt_cons,tilt_nil,e]
      rw [v]
      split_ifs at t <;> simp_all <;> linarith
    have hP : PreconnectedSpace (Pasted (V :: S)) := by
      obtain ⟨e⟩ := s
      exact e.surjective.denseRange.preconnectedSpace e.continuous
    obtain ⟨v,v0,vp,k,l⟩ := one_word (V :: S) (by simp) hn ht hP
    exact ⟨v,v0,vp,s.trans k,fun o => l (hl o)⟩
termination_by W => W.length
decreasing_by simp [lS]

end Kinsey.TopologyOfSurfaces.Chapter04.Words
