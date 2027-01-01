import Kinsey.TopologyOfSurfaces.Chapter04.PolygonFans
import Kinsey.TopologyOfSurfaces.Chapter04.RimSubdivision
import Kinsey.TopologyOfSurfaces.Chapter05.CappedSpaces
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariance
import Kinsey.TopologyOfSurfaces.Chapter05.NaturalStars

/-!
Complexes on homeomorphic surfaces, with or without boundary, are refined to triangulations and then
reduced to one and the same standard diagram.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Function Topology
open Chapter04 hiding Flag
open Chapter04.Words
noncomputable section

/-- `X` is the surface of the standard diagram `a`: the closed surface pasted from the polygon of `a`,
with `a.holes` open discs removed, whose rims are the boundary of `X`. -/
def HasDiagram (X : Type) [TopologicalSpace X] (a : Normal) : Prop :=
  Pierced X a ∧ Nonempty (BoundaryParam X a.holes)

/-- The polygon of a diagram gives a closed surface. -/
lemma word_surface (a : Normal) : Surface (Pasted [a.word]) := by
  rcases h : a.twisted with _ | _
  · by_cases g : a.genus = 0
    · have e : a.word = [Mark.mk 0 true,Mark.mk 0 false] := by simp [Normal.word,h,g]
      rw [e]
      obtain ⟨e⟩ := sphere_word 0
      obtain ⟨t⟩ : Nonempty (Chapter01.Globe ≃ₜ Chapter02.UnitTwoSphere) := ⟨globeCoordinates⟩
      exact (p071_l13.pull t).pull e
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero g
      have e : a.word = HandleWord (n+1) := by simp [Normal.word,h,hn]
      rw [e]; exact (handles n).1
  · have p := a.positive h
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    have e : a.word = CrosscapWord (n+1) := by simp [Normal.word,h,hn]
    rw [e]; exact (crosscaps n).1

/-- A space has at most one standard diagram, and homeomorphic spaces have the same one. -/
theorem diagram_unique {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    (f : X ≃ₜ Y) {a b : Normal} (ha : HasDiagram X a) (hb : HasDiagram Y b) : a = b := by
  obtain ⟨holes,⟨e⟩⟩ := capped_same (word_surface a) (word_surface b) ha.1 hb.1 ha.2.some hb.2.some f
  have same : ({a with holes := 0} : Normal) = {b with holes := 0} := (p096_l07 rfl rfl).mp ⟨e⟩
  cases a; cases b
  simp only [Normal.mk.injEq] at same holes ⊢
  exact ⟨same.1,same.2.1,holes⟩

/-- A finite triangulation of a surface can be refined to one with the conditions of Definition 4.16. -/
theorem refined {m n : ℕ} {X : Type} [TopologicalSpace X] (T : Triangulation (Fin m) (Fin n) X)
    (s : definition_4_6 1 X) :
    ∃ m' n', ∃ S : Triangulation (Fin m') (Fin n') X, definition_4_16 S := by
  classical
  obtain ⟨edges,stars⟩ := natural_stars T s
  obtain ⟨S,_,_,he,hs,hc⟩ := p093_l17 T edges stars
  obtain ⟨m',⟨i⟩⟩ := Finite.exists_equiv_fin (Chapter04.Flag (Fin m))
  obtain ⟨n',⟨j⟩⟩ := Finite.exists_equiv_fin (NewPoint (Fin n) (Pair (Fin n)) (Fin m))
  let R := S.rename i.symm j (.refl X)
  have hM (k) : S.labels (i.symm k) = (R.labels k).map j.symm.toEmbedding := by
    change _ = ((S.labels (i.symm k)).map j.toEmbedding).map j.symm.toEmbedding
    rw [Finset.map_map]
    ext v; simp
  obtain ⟨he',hs'⟩ := pull_bordered i.symm j.symm.toEmbedding hM he hs
  refine ⟨m',n',R,by convert he',by convert hs',fun e c ne rim => ?_⟩
  refine (pull_rim i.symm j.symm.toEmbedding hM e).mpr (hc _ (by rw [Finset.card_map,c]) ?_ ?_)
  · obtain ⟨k,hk⟩ := ne
    rw [pull_star i.symm j.symm.toEmbedding hM] at hk
    exact ⟨_,hk⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨d,hd,wd⟩ := rim w hw
    exact ⟨_,(pull_rim i.symm j.symm.toEmbedding hM d).mp hd,Finset.mem_map_of_mem _ wd⟩

/-- A compact connected surface, with or without boundary, that has a finite triangulation is reduced
to exactly one standard diagram. -/
theorem one_diagram {X : Type} [TopologicalSpace X] [ConnectedSpace X] (h : definition_4_9 X)
    (s : definition_4_6 1 X) :
    (∃ m n, ∃ S : Triangulation (Fin m) (Fin n) X, definition_4_16 S) ∧ ∃! a : Normal, HasDiagram X a := by
  obtain ⟨_,_,_,⟨T⟩⟩ := h
  obtain ⟨m,n,S,hS⟩ := refined T s
  have : CompactSpace X := (theorem_4_12 S).mpr inferInstance
  obtain ⟨a,ha⟩ := theorem_4_17_triangulated S hS
  exact ⟨⟨m,n,S,hS⟩,a,ha,fun b hb => diagram_unique (.refl X) hb ha⟩

set_option synthInstance.maxSize 1000 in
/-- Page 104. Two finite complexes of triangles, glued along edges and vertices in any pattern, whose
spaces are homeomorphic connected surfaces with or without boundary. Barycentric subdivision, applied
twice, makes each of them a triangulation, and the two triangulations reduce to one and the same
standard diagram. -/
theorem p110_l26_refinement {V E F V' E' F' : Type} [Finite F] [Finite F'] [DecidableEq V]
    [DecidableEq E] [DecidableEq F] [DecidableEq V'] [DecidableEq E'] [DecidableEq F']
    (K : Incidences V E F) (K' : Incidences V' E' F') [ConnectedSpace (Bary.Realized K)]
    (f : Bary.Realized K ≃ₜ Bary.Realized K') (s : definition_4_6 1 (Bary.Realized K)) :
    (∃ T : Triangulation (Chapter04.Flag (Chapter04.Flag F)) _ (Bary.Realized K),
      T.labels = Bary.names (definition_4_10 K)) ∧
    (∃ T : Triangulation (Chapter04.Flag (Chapter04.Flag F')) _ (Bary.Realized K'),
      T.labels = Bary.names (definition_4_10 K')) ∧
    (∃! a : Normal, HasDiagram (Bary.Realized K) a) ∧
    (∃! a : Normal, HasDiagram (Bary.Realized K') a) ∧
    ∃ a : Normal, HasDiagram (Bary.Realized K) a ∧ HasDiagram (Bary.Realized K') a := by
  have : ConnectedSpace (Bary.Realized K') := f.surjective.connectedSpace f.continuous
  have : Nonempty F := by
    obtain ⟨x⟩ : Nonempty (Bary.Realized K) := inferInstance
    obtain ⟨p,_⟩ := Quot.exists_rep x
    exact ⟨p.1⟩
  have : Nonempty F' := by
    obtain ⟨x⟩ : Nonempty (Bary.Realized K') := inferInstance
    obtain ⟨p,_⟩ := Quot.exists_rep x
    exact ⟨p.1⟩
  have t := second_subdivision_finite K
  obtain ⟨_,a,ha,ua⟩ := one_diagram t s
  obtain ⟨_,b,hb,ub⟩ := one_diagram (second_subdivision_finite K') (boundary_transport f s)
  have : CompactSpace (Bary.Realized K) := by
    obtain ⟨_,_,_,⟨T⟩⟩ := t
    exact (theorem_4_12 T).mpr inferInstance
  refine ⟨second_subdivision K,second_subdivision K',⟨a,ha,ua⟩,⟨b,hb,ub⟩,a,ha,?_⟩
  rw [diagram_unique f ha hb]; exact hb
abbrev RefinedPresentationsAgree := @p110_l26_refinement

/-- Page 170. A connected surface, with or without boundary, pasted from finitely many polygons has a
triangulation in the sense of Definition 4.16, and it reduces to exactly one standard diagram. -/
theorem p176_l15 {W : List Word} (ne : ∀ w ∈ W, w ≠ []) [ConnectedSpace (Pasted W)]
    (s : definition_4_6 1 (Pasted W)) :
    (∃ m n, ∃ S : Triangulation (Fin m) (Fin n) (Pasted W), definition_4_16 S) ∧
      ∃! a : Normal, HasDiagram (Pasted W) a := by
  refine one_diagram (pasted_triangulated ?_ ne) s
  rintro rfl
  obtain ⟨x⟩ : Nonempty (Pasted []) := inferInstance
  obtain ⟨p,_⟩ := Quot.exists_rep x
  exact p.1.elim0
abbrev PolygonsReduceToStandardDiagram := @p176_l15

end
end Kinsey.TopologyOfSurfaces.Chapter05
