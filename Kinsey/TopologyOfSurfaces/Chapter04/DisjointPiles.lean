import Kinsey.TopologyOfSurfaces.Chapter04.Pasting
import Kinsey.TopologyOfSurfaces.Chapter04.Collars

/-! Two piles of polygons without common labels are pasted into two separate spaces. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function
noncomputable section

/-- Two surfaces side by side are a surface. -/
theorem surface_beside {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (hX : Surface X)
    (hY : Surface Y) : Surface (X ⊕ Y) := by
  haveI := hX.1
  haveI := hY.1
  refine ⟨inferInstance,?_⟩
  rintro (x | y)
  · exact round_push .inl (hX.2 x)
  · exact round_push .inr (hY.2 y)

namespace Words

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

variable {A B : List Word}

private def low (B : List Word) (i : Fin A.length) : Fin (A ++ B).length :=
  ⟨i,by have := i.2; rw [List.length_append]; omega⟩
private def high (A : List Word) (i : Fin B.length) : Fin (A ++ B).length :=
  ⟨A.length+i,by have := i.2; rw [List.length_append]; omega⟩

private lemma low_get (i : Fin A.length) : (A ++ B).get (low B i) = A.get i :=
  List.getElem_append_left i.2
private lemma high_get (i : Fin B.length) : (A ++ B).get (high A i) = B.get i := by
  simp [high]

theorem pasted_beside (hA : A ≠ []) (hB : B ≠ [])
    (apart : ∀ v ∈ A, ∀ w ∈ B, ∀ m ∈ v, ∀ n ∈ w, m.label ≠ n.label) :
    Nonempty (Pasted (A ++ B) ≃ₜ Pasted A ⊕ Pasted B) := by
  classical
  haveI : Nonempty (Pasted A) := ⟨tile A ⟨0,List.length_pos_iff.mpr hA⟩ (Chapter01.rim 1)⟩
  haveI : Nonempty (Pasted B) := ⟨tile B ⟨0,List.length_pos_iff.mpr hB⟩ (Chapter01.rim 1)⟩
  haveI : Nonempty (Pasted (A ++ B)) :=
    ⟨tile (A ++ B) (low B ⟨0,List.length_pos_iff.mpr hA⟩) (Chapter01.rim 1)⟩
  let used (c : ℕ) : Prop := ∃ v ∈ A, ∃ m ∈ v, m.label = c
  have mark {w : Word} {z : D} {c : ℕ} {t : I} (h : Marks w z c t) : ∃ m ∈ w, m.label = c := by
    obtain ⟨i,b,hi,_⟩ := h
    exact ⟨_,List.mem_of_getElem? hi,rfl⟩
  let e (c : ℕ) (t : I) : Pasted A ⊕ Pasted B := if used c then .inl (edge A c t) else .inr (edge B c t)
  let g (j : Fin (A ++ B).length) : C(D,Pasted A ⊕ Pasted B) :=
    if h : j.val < A.length then ⟨fun z => .inl (tile A ⟨j,h⟩ z),continuous_inl.comp (tile A _).continuous⟩
    else ⟨fun z => .inr (tile B ⟨j-A.length,by have := j.2.trans_eq List.length_append; omega⟩ z),
      continuous_inr.comp (tile B _).continuous⟩
  have gl (i : Fin A.length) (z : D) : g (low B i) z = .inl (tile A i z) := by
    have h : (low B i).val < A.length := i.2
    simp only [g,dif_pos h]
    rfl
  have gh (i : Fin B.length) (z : D) : g (high A i) z = .inr (tile B i z) := by
    have h : ¬ (high A i).val < A.length := by simp [high]
    simp only [g,dif_neg h]
    exact congrArg (fun k => Sum.inr (tile B k z)) (Fin.ext (Nat.add_sub_cancel_left _ _))
  have parts (j : Fin (A ++ B).length) : (∃ i, j = low B i) ∨ ∃ i, j = high A i := by
    have b := j.2.trans_eq List.length_append
    by_cases h : j.val < A.length
    · exact .inl ⟨⟨j,h⟩,rfl⟩
    · exact .inr ⟨⟨j-A.length,by omega⟩,Fin.ext (by simp only [high]; omega)⟩
  have hg (j) : Reads ((A ++ B).get j) (g j) e := by
    intro z c t h
    rcases parts j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [low_get] at h
      obtain ⟨m,hm,hc⟩ := mark h
      rw [gl,tile_reads A i z c t h]
      exact (if_pos ⟨_,List.get_mem A i,m,hm,hc⟩).symm
    · rw [high_get] at h
      obtain ⟨m,hm,hc⟩ := mark h
      rw [gh,tile_reads B i z c t h]
      exact (if_neg fun ⟨v,hv,n,hn,k⟩ => apart v hv _ (List.get_mem B i) n hn m hm (k.trans hc.symm)).symm
  let f := paste (A ++ B) g e hg
  let p := paste A (fun i => tile (A ++ B) (low B i)) (edge (A ++ B)) fun i => by
    have := tile_reads (A ++ B) (low B i); rwa [low_get] at this
  let q := paste B (fun i => tile (A ++ B) (high A i)) (edge (A ++ B)) fun i => by
    have := tile_reads (A ++ B) (high A i); rwa [high_get] at this
  refine ⟨⟨⟨f,Sum.elim p q,fun x => ?_,fun x => ?_⟩,f.continuous,p.continuous.sumElim q.continuous⟩⟩
  · obtain ⟨j,z,rfl⟩ := tile_cover _ x
    change Sum.elim p q (g j z) = _
    rcases parts j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [gl]; rfl
    · rw [gh]; rfl
  · rcases x with x | x <;> obtain ⟨i,z,rfl⟩ := tile_cover _ x
    · exact gl i z
    · exact gh i z

end Words
end
end Kinsey.TopologyOfSurfaces.Chapter04
