import Kinsey.TopologyOfSurfaces.Chapter04.PileWords
import Kinsey.TopologyOfSurfaces.Chapter05.PastedCells
import Kinsey.TopologyOfSurfaces.Chapter05.Refinements

/-! A connected pile of polygons whose labels come in pairs is one of the standard closed surfaces,
and the Euler number of the pile tells which one. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Topology Function Chapter04 Chapter04.Words Finset
noncomputable section

variable {W V : List Word}

/-- The Euler number of a pile: corners minus labels plus polygons. -/
def pileEuler (W : List Word) : ℤ := euler (nooks W).card (labels W).card W.length

lemma tally_places (a : ℕ) (w : Word) :
    (univ.filter fun k : Fin w.length => (w.get k).label = a).card = tally a w := by
  rw [← Fintype.card_subtype]
  induction w with
  | nil => simp [tally]
  | cons m w ih =>
    rw [tally_cons,← ih,Fintype.card_subtype,Fintype.card_subtype]
    rw [card_filter,card_filter]
    have := Fin.sum_univ_succ (fun k : Fin (w.length+1) => if ((m :: w).get k).label = a then 1 else 0)
    exact this.trans (add_comm _ _)

/-- The sides of a pile with a given label, counted. -/
lemma tally_sides (a : ℕ) (W : List Word) :
    (univ.filter fun g : Slice W => (letter W g).label = a).card = tally a W.flatten := by
  rw [tally_flatten,card_filter,Fintype.sum_sigma]
  have h (j : Fin W.length) : ∑ k : Fin (W.get j).length, (if (letter W ⟨j,k⟩).label = a then 1 else 0) =
      tally a (W.get j) := by
    rw [← tally_places,card_filter]; rfl
  rw [sum_congr rfl fun j _ => h j]
  have := List.sum_ofFn (f := fun j : Fin W.length => tally a (W.get j))
  rw [← this]
  congr 1
  exact (List.ofFn_getElem_eq_map W (tally a))

lemma in_labels {c : ℕ} : c ∈ labels W ↔ 0 < tally c W.flatten := by
  rw [← tally_sides,card_pos]
  constructor
  · intro h
    obtain ⟨f,_,e⟩ := mem_image.mp h
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  · rintro ⟨f,h⟩
    exact mem_image.mpr ⟨f,mem_univ _,(mem_filter.mp h).2⟩

/-- Two piles pasted into the same compact surface, with or without boundary, have the same
Euler number. -/
theorem pile_euler_same (hW : W ≠ []) (hV : V ≠ []) (ne : ∀ w ∈ W, w ≠ []) (ne' : ∀ w ∈ V, w ≠ [])
    [T2Space (Pasted W)] [ConnectedSpace (Pasted W)] (h : definition_4_6 1 (Pasted W))
    (e : Pasted W ≃ₜ Pasted V) : pileEuler W = pileEuler V := by
  haveI : T2Space (Pasted V) := e.symm.isEmbedding.t2Space
  haveI : CompactSpace (Pasted W) := Quot.compactSpace
  let u : Realization (pastedCells W) (pile W) ≃ₜ Pasted W :=
    (Homeomorph.setCongr pasted_fills).trans (Homeomorph.Set.univ _)
  let v : Realization (pastedCells V) (pile V) ≃ₜ Pasted V :=
    (Homeomorph.setCongr pasted_fills).trans (Homeomorph.Set.univ _)
  haveI : CompactSpace (Realization (pastedCells W) (pile W)) := u.symm.compactSpace
  haveI : T2Space (Realization (pastedCells W) (pile W)) := u.isEmbedding.t2Space
  haveI : ConnectedSpace (Realization (pastedCells W) (pile W)) := u.symm.surjective.connectedSpace u.symm.continuous
  have dim {U : List Word} [T2Space (Pasted U)] (hU : U ≠ []) : HasDimension (pastedCells U) (pile U) 2 := by
    refine ⟨⟨.inl ⟨0,List.length_pos_iff.mpr hU⟩,.inl ⟨_,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨a,_,rfl⟩
    exact pile_flat
  rw [pileEuler,pileEuler,← pasted_euler ne,← pasted_euler ne']
  exact theorem_5_13 (pasted_complex ne) (pasted_complex ne') (dim hW) (dim hV) (boundary_transport u.symm h)
    (u.trans (e.trans v.symm))

lemma one_corner {w : Word} (h : ∀ k ≤ w.length, corner w k = corner w 0) (hw : w ≠ []) : (nooks [w]).card = 1 := by
  refine card_eq_one.mpr ⟨corner w 0,ext fun x => ?_⟩
  rw [mem_singleton,nooks,Set.Finite.mem_toFinset]
  have q (f : Slice [w]) : nook [w] f = corner w 0 := by
    obtain ⟨j,i⟩ := f
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine Eq.trans ?_ (h i i.isLt.le)
    rw [← corner_start]; rfl
  refine ⟨fun ⟨f,e⟩ => e ▸ q f,?_⟩
  rintro rfl
  exact ⟨⟨0,⟨0,List.length_pos_iff.mpr hw⟩⟩,q _⟩

lemma word_some (a : Normal) : a.word ≠ [] := by
  rcases h : a.twisted with _ | _
  · by_cases g : a.genus = 0
    · simp [Normal.word,h,g]
    · intro k
      have l := handle_length a.genus
      rw [show HandleWord a.genus = a.word by simp [Normal.word,h,g],k] at l
      simp at l; omega
  · intro k
    have l := crosscap_length a.genus
    have := a.positive h
    rw [show CrosscapWord a.genus = a.word by simp [Normal.word,h],k] at l
    simp at l; omega

/-- The Euler number of a standard polygon is the one of its type. -/
lemma standard_euler {a : Normal} (ha : a.holes = 0) : pileEuler [a.word] = a.chi := by
  have p := a.positive
  have count {n : ℕ} {w : Word} (h : ∀ c, tally c w = if c < n then 2 else 0) : (labels [w]).card = n := by
    have : labels [w] = range n := by
      ext c
      rw [in_labels,List.flatten_singleton,h,mem_range]
      split_ifs <;> simp_all
    rw [this,card_range]
  rcases h : a.twisted with _ | _
  · by_cases g : a.genus = 0
    · obtain ⟨e⟩ := sphere_word 0
      have := pasted_sphere (W := [[Mark.mk 0 true,Mark.mk 0 false]]) (by simp) (by simp) e
      rw [show a.word = [Mark.mk 0 true,Mark.mk 0 false] by simp [Normal.word,h,g]]
      exact this.trans (by simp [Normal.chi,h,g,ha])
    · have w : a.word = HandleWord a.genus := by simp [Normal.word,h,g]
      have n : HandleWord a.genus ≠ [] := fun k => g (by have := handle_length a.genus; rw [k] at this; simpa using this)
      have c := one_corner (fun k hk => handle_corner (by rwa [handle_length] at hk)) n
      rw [w,pileEuler,c,count (handle_tally a.genus)]
      simp [euler,Normal.chi,h,ha]
      ring
  · have w : a.word = CrosscapWord a.genus := by simp [Normal.word,h]
    have n : CrosscapWord a.genus ≠ [] := fun k => (p h).ne' (by
      have := crosscap_length a.genus; rw [k] at this; simpa using this)
    have t (c : ℕ) : tally c (CrosscapWord a.genus) = if c < a.genus then 2 else 0 := by
      generalize a.genus = m
      induction m with
      | zero => simp [CrosscapWord,figure_4_31,tally_nil]
      | succ m ih =>
        rw [crosscap_step,tally_append,ih,tally_cons,tally_cons,tally_nil]
        split_ifs <;> omega
    have c := one_corner (fun k hk => crosscap_corner (by rwa [crosscap_length] at hk)) n
    rw [w,pileEuler,c,count t]
    simp [euler,Normal.chi,h,ha]
    ring

/-- A connected pile whose labels come in pairs is a standard closed surface, recognized by its Euler
number; if the sides of each pair run against each other it is the sphere or a sum of tori. -/
theorem pile_normal (hW : W ≠ []) (ne : ∀ w ∈ W, w ≠ [])
    (two : ∀ a, tally a W.flatten = 0 ∨ tally a W.flatten = 2) [PreconnectedSpace (Pasted W)] :
    ∃ a : Normal, a.holes = 0 ∧ Nonempty (Pasted W ≃ₜ Pasted [a.word]) ∧ pileEuler W = a.chi ∧
      ((∀ a, tilt a W.flatten = 0) → a.twisted = false) ∧ Surface (Pasted W) := by
  obtain ⟨v,v0,vp,⟨e⟩,lv⟩ := one_word W hW ne two inferInstance
  have s := Surface.pull e (polygon_surface vp v0).1
  haveI : T2Space (Pasted W) := s.1
  haveI : Nonempty (Pasted W) := ⟨Quot.mk _ (⟨0,List.length_pos_iff.mpr hW⟩,⟨0,by simp⟩)⟩
  haveI : ConnectedSpace (Pasted W) := ⟨inferInstance⟩
  have build {a : Normal} (ha : a.holes = 0) (f : Pasted [v] ≃ₜ Pasted [a.word]) :
      pileEuler W = a.chi := by
    rw [← standard_euler ha]
    exact pile_euler_same hW (by simp) ne (by simpa using word_some a) (fun x => .inl (s.2 x)) (e.trans f)
  by_cases l : Level v
  · obtain ⟨a,ha,⟨f⟩,at'⟩ : ∃ a : Normal, a.holes = 0 ∧ Nonempty (Pasted [v] ≃ₜ Pasted [a.word]) ∧ a.twisted = false := by
      rcases word_types vp v0 with ⟨_,⟨c,⟨f⟩⟩ | ⟨k,f⟩⟩ | ⟨n,_⟩
      · obtain ⟨g⟩ := sphere_word c
        obtain ⟨g'⟩ := sphere_word 0
        exact ⟨⟨false,0,0,by simp⟩,rfl,⟨(f.trans g).trans g'.symm⟩,rfl⟩
      · exact ⟨⟨false,k+1,0,by simp⟩,rfl,f,rfl⟩
      · exact (n l).elim
    exact ⟨a,ha,⟨e.trans f⟩,build ha f,fun _ => at',s⟩
  · obtain ⟨a,ha,⟨f⟩⟩ := word_normal vp v0
    exact ⟨a,ha,⟨e.trans f⟩,build ha f,fun o => (l (lv o)).elim,s⟩

end
end Kinsey.TopologyOfSurfaces.Chapter05
