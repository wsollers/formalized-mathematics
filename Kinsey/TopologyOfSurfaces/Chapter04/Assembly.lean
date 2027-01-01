import Kinsey.TopologyOfSurfaces.Chapter04.Classify

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words

set_option linter.unusedSimpArgs false
open Set
private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- In a connected pasted space the first polygon shares a name with another one. -/
lemma shared {w : Word} {R : List Word} (hc : PreconnectedSpace (Pasted (w :: R))) (hR : R ≠ []) :
    ∃ c, 0 < tally c w ∧ ∃ v ∈ R, 0 < tally c v := by
  by_contra h
  push Not at h
  have mem {v : Word} {z : D} {c : ℕ} {t : I} (m : Marks v z c t) : 0 < tally c v := by
    obtain ⟨i,b,hi,_⟩ := m
    have : Mark.mk c b ∈ v := List.mem_of_getElem? hi
    exact List.count_pos_iff.mpr (List.mem_map_of_mem this)
  let f : Pasted (w :: R) → Bool := Quot.lift (fun p => decide (p.1.val = 0)) (by
    rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ ⟨c,t,mx,my⟩
    have a := mem mx
    have b := mem my
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exact absurd b (by have := h c a (R[j]'(by simpa using hj)) (List.getElem_mem _); simpa using this)
    · exact absurd a (by have := h c b (R[i]'(by simpa using hi)) (List.getElem_mem _); simpa using this)
    · rfl)
  have hf : Continuous f := continuous_quot_lift _
    ((continuous_of_discreteTopology (f := fun i : Fin (w :: R).length => decide (i.val = 0))).comp
      continuous_fst)
  have l : 1 < (w :: R).length := by
    have := List.length_pos_iff.mpr hR
    simp only [List.length_cons]; omega
  have z : D := ⟨0,by simp⟩
  have e := PreconnectedSpace.constant hc hf (x := Quot.mk _ (⟨0,by omega⟩,z))
    (y := Quot.mk _ (⟨1,l⟩,z))
  exact absurd e (by simp [f])

/-- Two polygons with a common name are pasted along that side. -/
lemma merge {c : ℕ} {A B C E : Word} {s r : Bool} {R : List Word} (w : A ++ B ≠ []) (v : C ++ E ≠ [])
    (cA : Free c A) (cB : Free c B) (cC : Free c C) (cE : Free c E) (cR : ∀ u ∈ R, Free c u) :
    ∃ X, X.length = (A ++ B ++ C ++ E).length ∧ (∀ d, tally d X = tally d (A ++ B ++ C ++ E)) ∧
      Same ((A ++ [Mark.mk c s] ++ B) :: (C ++ [Mark.mk c r] ++ E) :: R) (X :: R) := by
  have sw (a b : Word) : Same (a :: b :: R) (b :: a :: R) := shuffle (List.Perm.swap _ _ _)
  have p1 := roll (A ++ [Mark.mk c s]) B ((C ++ [Mark.mk c r] ++ E) :: R)
  have p2 := sw (B ++ (A ++ [Mark.mk c s])) (C ++ [Mark.mk c r] ++ E)
  have p3 := roll (C ++ [Mark.mk c r]) E ((B ++ (A ++ [Mark.mk c s])) :: R)
  have p4 := sw (E ++ (C ++ [Mark.mk c r])) (B ++ (A ++ [Mark.mk c s]))
  have p := p1.trans (p2.trans (p3.trans p4))
  have w' : B ++ A ≠ [] := by simp at w ⊢; tauto
  have v' : E ++ C ≠ [] := by simp at v ⊢; tauto
  have fw : Free c (B ++ A) := free_append.mpr ⟨cB,cA⟩
  have fv : Free c (E ++ C) := free_append.mpr ⟨cE,cC⟩
  have same {s : Bool} (h : Same ((A ++ [Mark.mk c s] ++ B) :: (C ++ [Mark.mk c r] ++ E) :: R)
      ((B ++ A ++ [Mark.mk c true]) :: (E ++ C ++ [Mark.mk c true]) :: R)) :
      ∃ X, X.length = (A ++ B ++ C ++ E).length ∧ (∀ d, tally d X = tally d (A ++ B ++ C ++ E)) ∧
      Same ((A ++ [Mark.mk c s] ++ B) :: (C ++ [Mark.mk c r] ++ E) :: R) (X :: R) := by
    refine ⟨B ++ A ++ back (E ++ C),by simp [back_length]; omega,fun d => by
      simp only [tally_append,tally_back]; omega,h.trans ?_⟩
    have q1 := sw (B ++ A ++ [Mark.mk c true]) (E ++ C ++ [Mark.mk c true])
    have q2 := overturn (E ++ C ++ [Mark.mk c true]) ((B ++ A ++ [Mark.mk c true]) :: R)
    have q3 := roll [Mark.mk c false] (back (E ++ C)) ((B ++ A ++ [Mark.mk c true]) :: R)
    rw [back_append,back_single] at q2
    have q4 := sw (back (E ++ C) ++ [Mark.mk c false]) (B ++ A ++ [Mark.mk c true])
    have q5 := (cut w' (fun h => v' (by rw [← back_back (E ++ C),h]; rfl)) fw fv.back cR).symm
    exact q1.trans (q2.trans (q3.trans (q4.trans q5)))
  have fl := flip (a := c) ((B ++ A ++ [Mark.mk c s]) :: (E ++ C ++ [Mark.mk c r]) :: R)
  simp only [List.map_cons,flip_free_all cR,List.map_append,flip_free cA,flip_free cB,flip_free cC,
    flip_free cE] at fl
  simp only [← List.append_assoc] at p
  cases s <;> cases r
  · refine same (p.trans ?_)
    simpa [paint] using fl
  · refine ⟨B ++ A ++ (E ++ C),by simp; omega,fun d => by simp only [tally_append]; omega,
      p.trans (.trans ?_ (cut w' v' fw fv cR).symm)⟩
    simpa [paint] using fl
  · exact ⟨B ++ A ++ (E ++ C),by simp; omega,fun d => by simp only [tally_append]; omega,
      p.trans (cut w' v' fw fv cR).symm⟩
  · exact same p

/-- A connected collection of polygons with paired sides develops into a single polygon. -/
theorem develop (n : ℕ) : ∀ (w : Word) (R : List Word), R.length = n → 2 ≤ w.length →
    (∀ v ∈ R, 2 ≤ v.length) → Paired (w ++ R.flatten) → PreconnectedSpace (Pasted (w :: R)) →
    ∃ v, v ≠ [] ∧ Paired v ∧ Same (w :: R) [v] := by
  induction n with
  | zero =>
    intro w R hn hw _ hp _
    obtain rfl := List.length_eq_zero_iff.mp hn
    exact ⟨w,by rintro rfl; simp at hw,by simpa using hp,.refl _⟩
  | succ n ih =>
    intro w R hn hw hR hp hc
    obtain ⟨c,cw,v,hv,cv⟩ := shared hc (by rintro rfl; simp at hn)
    obtain ⟨S,T,rfl⟩ := List.append_of_mem hv
    have pm : (S ++ v :: T).Perm (v :: (S ++ T)) := List.perm_middle
    have s1 := shuffle (pm.cons w)
    have tal (d : ℕ) : tally d (S ++ v :: T).flatten = tally d v + tally d (S ++ T).flatten := by
      simp [tally_append]; omega
    obtain ⟨A,s,B,rfl⟩ := tally_split cw
    obtain ⟨C,r,E,rfl⟩ := tally_split cv
    have q := hp c
    rw [tally_append,tal] at q
    simp only [tally_append,tally_cons,tally_nil,if_true] at q
    have hv2 := hR _ hv
    obtain ⟨X,l,hX,s2⟩ := merge (c := c) (A := A) (B := B) (C := C) (E := E) (s := s) (r := r)
      (R := S ++ T) (by intro h; simp at h hw; simp [h.1,h.2] at hw)
      (by intro h; simp at h hv2; simp [h.1,h.2] at hv2) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (by
        have : Free c (S ++ T).flatten := free_tally.mpr (by omega)
        intro u hu m hm
        exact this m (List.mem_flatten.mpr ⟨u,hu,hm⟩))
    obtain ⟨e⟩ := s1.trans s2
    obtain ⟨v,h1,h2,h3⟩ := ih X (S ++ T) (by simp at hn ⊢; omega)
      (by rw [l]; simp at hw hv2 ⊢; omega)
      (fun u hu => hR u (by simp at hu ⊢; tauto)) (by
        intro d
        have := hp d
        rw [tally_append,tal] at this
        rw [tally_append,hX]
        simp only [tally_append,tally_cons,tally_nil] at *
        by_cases cd : c = d
        · subst cd; simp only [if_true] at *; omega
        · simp only [if_neg cd] at *; omega) (by
        letI := hc
        exact e.surjective.denseRange.preconnectedSpace e.continuous)
    exact ⟨v,h1,h2,Same.trans ⟨e⟩ h3⟩

end Kinsey.TopologyOfSurfaces.Chapter04.Words
