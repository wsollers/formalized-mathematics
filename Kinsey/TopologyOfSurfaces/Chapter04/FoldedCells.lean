import Kinsey.TopologyOfSurfaces.Chapter04.CellTools

/-! Cells of a quotient. A map may identify whole cells with each other, as long as it is injective
on each closed cell and the image cells are equal or disjoint. Choosing one representative of
each class of cells gives a cell complex on the image. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Metric Topology
noncomputable section
variable {I X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image cells, with faces named by their representatives. -/
def Cells.fold (C : Cells I X) (f : X → Y) (rep : I → I) : Cells I Y where
  dim := C.dim
  core i := f '' C.core i
  faces i := rep '' C.faces i

theorem fold_complex [T2Space Y] {C : Cells I X} {K : Set I} (hK : CellComplex C K)
    (hc : IsCompact (Realization C K)) {f : X → Y} (cf : ContinuousOn f (Realization C K))
    (inj : ∀ i ∈ K, InjOn f (closure (C.core i))) {rep : I → I} (inK : ∀ i ∈ K, rep i ∈ K)
    (same : ∀ i ∈ K, f '' C.core (rep i) = f '' C.core i)
    (dims : ∀ i ∈ K, C.dim (rep i) = C.dim i) (twice : ∀ i ∈ K, rep (rep i) = rep i)
    (apart : ∀ i ∈ K, ∀ j ∈ K, ∀ x ∈ C.core i, ∀ y ∈ C.core j, f x = f y → rep i = rep j) :
    CellComplex (C.fold f rep) {i | i ∈ K ∧ rep i = i} ∧
      Realization (C.fold f rep) {i | i ∈ K ∧ rep i = i} = f '' Realization C K := by
  have sub {i} (hi : i ∈ K) : closure (C.core i) ⊆ Realization C K := fun x hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩
  have comp {i} (hi : i ∈ K) : IsCompact (closure (C.core i)) := hc.of_isClosed_subset isClosed_closure (sub hi)
  have cl {i} (hi : i ∈ K) : closure (f '' C.core i) = f '' closure (C.core i) := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) ?_
    · exact ((comp hi).image_of_continuousOn (cf.mono (sub hi))).isClosed
    · exact (cf.mono (sub hi)).image_closure
  have rim {i} (hi : i ∈ K) :
      closure (f '' C.core i) \ f '' C.core i = ⋃ j ∈ C.faces i, f '' C.core j := by
    rw [cl hi,← image_iUnion₂,← (hK.2.1 i hi).1.2.2.2]
    exact ((inj i hi).image_sdiff_subset subset_closure).symm
  have faceK {i a} (hi : i ∈ K) (ha : a ∈ C.faces i) : a ∈ K := hK.2.2.1 i hi ha
  have carried {i} (hi : i ∈ K) : rep '' C.faces (rep i) ⊆ rep '' C.faces i := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨x,hx⟩ := core_nonempty C (hK.2.1 a (faceK (inK i hi) ha))
    have h : f x ∈ ⋃ j ∈ C.faces (rep i), f '' C.core j := mem_iUnion₂.mpr ⟨a,ha,x,hx,rfl⟩
    rw [← rim (inK i hi),same i hi,rim hi] at h
    obtain ⟨b,hb,y,hy,e⟩ := mem_iUnion₂.mp h
    exact ⟨b,hb,apart b (faceK hi hb) a (faceK (inK i hi) ha) y hy x hx e⟩
  refine ⟨complex_of (hK.1.subset fun _ h => h.1) ?_ ?_ ?_,?_⟩
  · rintro i ⟨hi,-⟩
    refine ⟨?_,(hK.2.1 i hi).1.2.1.image rep,?_,?_⟩
    · obtain ⟨e⟩ := (hK.2.1 i hi).1.1
      haveI : CompactSpace (closure (C.core i)) := isCompact_iff_compactSpace.mp (comp hi)
      have emb : IsEmbedding ((closure (C.core i)).restrict f) :=
        ((cf.mono (sub hi)).restrict.isClosedEmbedding (injOn_iff_injective.mp (inj i hi))).isEmbedding
      have h : IsEmbedding (fun x : C.core i => f x.val) :=
        emb.comp (IsEmbedding.inclusion subset_closure)
      have r : range (fun x : C.core i => f x.val) = f '' C.core i := (image_eq_range _ _).symm
      exact ⟨((Homeomorph.setCongr r).symm.trans h.toHomeomorph.symm).trans e⟩
    · rintro _ ⟨a,ha,rfl⟩
      refine ⟨(dims a (faceK hi ha)).trans_lt ((hK.2.1 i hi).1.2.2.1 a ha).1,?_⟩
      exact (carried (faceK hi ha)).trans (image_mono ((hK.2.1 i hi).1.2.2.1 a ha).2)
    · change closure (f '' C.core i) \ f '' C.core i = ⋃ j ∈ rep '' C.faces i, f '' C.core j
      rw [rim hi,biUnion_image]
      exact iUnion₂_congr fun a ha => (same a (faceK hi ha)).symm
  · rintro i ⟨hi,-⟩ _ ⟨a,ha,rfl⟩
    exact ⟨inK a (faceK hi ha),twice a (faceK hi ha)⟩
  · rintro i ⟨hi,ri⟩ j ⟨hj,rj⟩ n
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact n (ri.symm.trans ((apart i hi j hj x hx y hy e.symm).trans rj))
  · change ⋃ i ∈ {i | i ∈ K ∧ rep i = i}, closure (f '' C.core i) = f '' ⋃ i ∈ K, closure (C.core i)
    rw [image_iUnion₂]
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hi => ?_
      rw [cl hi.1]
      exact subset_iUnion₂_of_subset i hi.1 subset_rfl
    · refine iUnion₂_subset fun i hi => ?_
      rw [← cl hi,← same i hi]
      exact subset_iUnion₂_of_subset (rep i) ⟨inK i hi,twice i hi⟩ subset_rfl

end
end Kinsey.TopologyOfSurfaces.Chapter04
