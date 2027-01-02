import Kinsey.TopologyOfSurfaces.Chapter05.BandCriterion
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariant
import Kinsey.TopologyOfSurfaces.Chapter04.Latitude

/-!
An embedded Möbius band is the obstruction to directing the triangles of a closed surface.
Theorem 5.14 follows, with the Euler characteristic computed from any finite complex.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Set Topology Function
noncomputable section

lemma no_triangles {X : Type} [TopologicalSpace X] [IsEmpty X] (S : Triangulation (Fin m) (Fin n) X) :
    IsEmpty (Fin m) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [S.three i]; norm_num : 0 < (S.labels i).card)
  haveI : Nonempty (S.labels i) := ⟨⟨v,hv⟩⟩
  exact isEmptyElim (S.chart i (Classical.arbitrary _))

lemma empty_count {X : Type} [TopologicalSpace X] [IsEmpty X] (S : Triangulation (Fin m) (Fin n) X) :
    meshEuler S.labels = 0 := by
  have := no_triangles S
  simp [meshEuler,euler,used,sides]

lemma empty_band {X : Type} [TopologicalSpace X] [IsEmpty X] : ¬ ContainsMobiusBand X :=
  fun ⟨f,_⟩ => isEmptyElim (f ⟨_,mem_range_self (0,0)⟩)

/-- The triangles of a compact connected surface without boundary cannot all be directed
consistently exactly when the surface contains a Möbius band. -/
theorem p143_l04 {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    (h : Surface X) (S : Triangulation (Fin m) (Fin n) X) {s : Fin m → Corners n}
    (us : ∀ i, Rising (s i)) (es : S.labels = fun i => corners (s i)) :
    ¬ Directed s ↔ ContainsMobiusBand X := by
  rcases isEmpty_or_nonempty X with _ | _
  · have := no_triangles S
    exact iff_of_false (not_not.mpr ⟨fun _ => 1,fun _ => .inl rfl,fun _ _ => by simp⟩) empty_band
  haveI : ConnectedSpace X := ⟨inferInstance⟩
  have := h.1
  obtain ⟨a,ha,⟨e⟩⟩ := surface_normal h
  obtain ⟨i⟩ := surface_root S
  obtain ⟨g⟩ := meshCoordinates S
  have iS : ClosedSurfaceIncidence S.labels := closed_incidence S h
  rw [es] at g iS
  rw [band_twisted h ha e,(mesh_type us i iS ha (g.symm.trans e)).2]
  cases a.twisted <;> simp
abbrev DirectedExactlyWithoutBand := @p143_l04

/-- Any finite two-complex on a closed surface has the characteristic of the standard polygon. -/
theorem cells_chi {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (h : Surface X) {a : Normal} (ha : a.holes = 0) (e : X ≃ₜ Pasted [a.word])
    {I Y : Type*} [TopologicalSpace Y] {C : Cells I Y} {K : Set I} (hK : CellComplex C K)
    (hd : HasDimension C K 2) (f : X ≃ₜ Realization C K) : CellEuler C K hK = a.chi := by
  have := h.1
  obtain ⟨m,n,_,⟨T⟩⟩ := surface_triangulable h
  obtain ⟨root⟩ := surface_root T
  have hd' : HasDimension (simplexCells T) {s | Simplex T.labels s} 2 := by
    refine ⟨⟨T.labels root,⟨Finset.card_pos.mp (by rw [T.three]; norm_num),root,subset_rfl⟩,?_⟩,?_⟩
    · change (T.labels root).card - 1 = 2
      rw [T.three]
    · rintro _ ⟨s,hs,rfl⟩
      exact simplex_flat T hs
  haveI : CompactSpace (Realization C K) := f.compactSpace
  haveI : T2Space (Realization C K) := f.symm.isEmbedding.t2Space
  haveI : ConnectedSpace (Realization C K) := f.surjective.connectedSpace f.continuous
  rw [theorem_5_13 hK (simplex_complex T) hd hd' (boundary_transport f fun x => .inl (h.2 x))
    (f.symm.trans ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr (simplex_fills T).symm))),
    simplex_euler,triangulated_chi T (closed_incidence T h) ha e]

/-- Theorem 5.14. Nonempty compact connected surfaces without boundary are homeomorphic exactly when
they have the same Euler characteristic, computed from any finite two-complexes, and both or neither
are orientable.
-- Nonempty (in `ConnectedSpace`): added because of Errata Kinsey-002. -/
theorem theorem_5_14_corrected {X Y : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y] (hX : Surface X) (hY : Surface Y)
    {I J V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    {C : Cells I V} {K : Set I} (hK : CellComplex C K) (dK : HasDimension C K 2)
    (f : X ≃ₜ Realization C K)
    {D : Cells J W} {L : Set J} (hL : CellComplex D L) (dL : HasDimension D L 2)
    (g : Y ≃ₜ Realization D L) :
    Nonempty (X ≃ₜ Y) ↔
      CellEuler C K hK = CellEuler D L hL ∧ (ContainsMobiusBand X ↔ ContainsMobiusBand Y) := by
  obtain ⟨a,ha,⟨e⟩⟩ := surface_normal hX
  obtain ⟨b,hb,⟨k⟩⟩ := surface_normal hY
  have same : Nonempty (X ≃ₜ Y) ↔ a = b := by
    rw [← p096_l07 ha hb]
    exact ⟨fun ⟨u⟩ => ⟨(e.symm.trans u).trans k⟩,fun ⟨u⟩ => ⟨(e.trans u).trans k.symm⟩⟩
  rw [same,theorem_5_14_normal a b ha hb,cells_chi hX ha e hK dK f,cells_chi hY hb k hL dL g,
    band_twisted hX ha e,band_twisted hY hb k]
  refine and_congr_right fun _ => ?_
  cases a.twisted <;> cases b.twisted <;> simp
abbrev ClosedSurfacesClassifiedByCharacteristic := @theorem_5_14_corrected

/-- The shortcuts after Theorem 5.14, for a compact connected surface without boundary: a count of
two gives the sphere, an odd count a sum of projective planes, and a twisted pair in any polygon
with paired sides for the surface gives a Möbius band and again a sum of projective planes. -/
theorem p113_l14 {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    (h : Surface X) :
    (∀ m n, ∀ S : Triangulation (Fin m) (Fin n) X,
      (meshEuler S.labels = 2 → Nonempty (X ≃ₜ Chapter02.UnitTwoSphere)) ∧
      (Odd (meshEuler S.labels) → ∃ k > 0, IteratedSum ProjectivePlane k X)) ∧
    ∀ w : Word, w ≠ [] → Paired w → Nonempty (X ≃ₜ Pasted [w]) → ¬ Level w →
      ContainsMobiusBand X ∧ ∃ k > 0, IteratedSum ProjectivePlane k X := by
  constructor
  · intro m n S
    rcases isEmpty_or_nonempty X with _ | _
    · rw [empty_count S]; exact ⟨by norm_num,fun o => absurd o (by decide)⟩
    haveI : ConnectedSpace X := ⟨inferInstance⟩
    have := h.1
    obtain ⟨a,ha,⟨e⟩⟩ := surface_normal h
    rw [triangulated_chi S (closed_incidence S h) ha e]
    have key := p113_l06 a ha
    refine ⟨fun two => ?_,fun odd => ?_⟩
    · obtain ⟨g,t⟩ := key.1 two
      have w : a.word = [Mark.mk 0 true,Mark.mk 0 false] := by simp [Normal.word,g,t]
      rw [w] at e
      obtain ⟨j⟩ := sphere_word 0
      exact ⟨(e.trans j).trans globeCoordinates⟩
    · have t := key.2 odd
      have w : a.word = CrosscapWord a.genus := by simp [Normal.word,t]
      rw [w] at e
      exact ⟨_,a.positive t,(p078_l10 (a.positive t)).2.congr e⟩
  · rintro w ne hp ⟨e⟩ nl
    rcases word_types hp ne with ⟨l,_⟩ | ⟨_,k,⟨s⟩⟩
    · exact absurd l nl
    · have sum := (p078_l10 k.succ_pos).2.congr (e.trans s)
      exact ⟨projective_band sum,_,k.succ_pos,sum⟩
abbrev TwistedPairGivesProjectiveSum := @p113_l14

lemma torus_normal : ∃ _ : Torus ≃ₜ Pasted [(⟨false,1,0,by simp⟩ : Normal).word],
    ConnectedSpace Torus ∧ CompactSpace Torus := by
  have a : (⟨false,1,0,by simp⟩ : Normal).word =
      [Mark.mk 0 true,Mark.mk 1 true,Mark.mk 0 false,Mark.mk 1 false] := by decide
  rw [a]
  obtain ⟨e⟩ := torus_word (a := 0) (b := 1) (by decide)
  haveI := one_connected [Mark.mk 0 true,Mark.mk 1 true,Mark.mk 0 false,Mark.mk 1 false]
  exact ⟨e.symm,e.surjective.connectedSpace e.continuous,e.compactSpace⟩

/-- The torus contains no Möbius band. -/
theorem torus_bandless : ¬ ContainsMobiusBand Torus := by
  obtain ⟨e,_,_⟩ := torus_normal
  rw [band_twisted p071_l27 rfl e]
  simp

/-- The sphere contains no Möbius band. -/
theorem sphere_bandless : ¬ ContainsMobiusBand Chapter02.UnitTwoSphere := by
  obtain ⟨j⟩ := sphere_word 0
  have e := j.trans globeCoordinates
  haveI := one_connected [Mark.mk 0 true,Mark.mk 0 false]
  haveI : ConnectedSpace Chapter02.UnitTwoSphere := e.surjective.connectedSpace e.continuous
  haveI : CompactSpace Chapter02.UnitTwoSphere := e.compactSpace
  have a : (⟨false,0,0,by simp⟩ : Normal).word = [Mark.mk 0 true,Mark.mk 0 false] := by decide
  rw [band_twisted (a := ⟨false,0,0,by simp⟩) p071_l13 rfl (by rw [a]; exact e.symm)]
  simp

/-- The cylinder is part of a sphere and contains no Möbius band. -/
theorem cylinder_bandless : ¬ ContainsMobiusBand Cylinder := by
  rintro ⟨f,hf⟩
  obtain ⟨_,_,_,_,_,_,_,⟨e⟩⟩ := exercise_4_20_cylinder
  exact sphere_bandless ⟨_,globeCoordinates.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hf))⟩

/-- The empty surface and the torus both have characteristic zero and contain no Möbius band. -/
theorem theorem_5_14_counterexample :
    ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], Surface X → Surface Y →
      CompactSpace X → CompactSpace Y → PreconnectedSpace X → PreconnectedSpace Y →
      ∀ (m n m' n' : ℕ) (S : Triangulation (Fin m) (Fin n) X) (T : Triangulation (Fin m') (Fin n') Y),
        (Nonempty (X ≃ₜ Y) ↔ meshEuler S.labels = meshEuler T.labels ∧
          (ContainsMobiusBand X ↔ ContainsMobiusBand Y)) := by
  intro all
  letI : TopologicalSpace Empty := ⊥
  have hs : Surface Empty := ⟨inferInstance,fun x => nomatch x⟩
  obtain ⟨e,_,_⟩ := torus_normal
  obtain ⟨m,n,⟨S⟩⟩ := p083_l04 hs
  obtain ⟨m',n',⟨T⟩⟩ := p083_l04 p071_l27
  have count : meshEuler T.labels = 0 := by
    have := p071_l27.1
    rw [triangulated_chi T (closed_incidence T p071_l27) rfl e]
    simp [Normal.chi]
  obtain ⟨u⟩ := (all Empty Torus hs p071_l27 inferInstance inferInstance inferInstance inferInstance
    m n m' n' S T).mpr ⟨by rw [empty_count S,count],iff_of_false empty_band torus_bandless⟩
  exact (u.symm (Classical.arbitrary _)).elim
abbrev EmptySurfaceSharesTorusInvariants := theorem_5_14_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter05
