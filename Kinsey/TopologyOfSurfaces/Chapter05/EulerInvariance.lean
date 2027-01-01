import Kinsey.TopologyOfSurfaces.Chapter05.AngleCells
import Mathlib.Analysis.Normed.Module.Connected

/-! Theorems 5.10 and 5.13 for arbitrary finite two-complexes. The argument is not the book's: no
triangulation is used, only maps to the circle. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Topology Module Chapter04 Angles
noncomputable section

section Inside
variable {I X : Type*} [TopologicalSpace X]

/-- The same cells, seen in the space they fill. -/
def insideCells (C : Cells I X) (K : Set I) : Cells I (Realization C K) where
  dim := C.dim
  core i := Subtype.val ⁻¹' C.core i
  faces := C.faces

variable {C : Cells I X} {K : Set I}

lemma core_inside {i : I} (hi : i ∈ K) : C.core i ⊆ Realization C K := fun _ hx =>
  mem_iUnion₂.mpr ⟨i,hi,subset_closure hx⟩

lemma image_inside {i : I} (hi : i ∈ K) :
    (Subtype.val : Realization C K → X) '' (Subtype.val ⁻¹' C.core i) = C.core i := by
  rw [Subtype.image_preimage_coe,inter_eq_right.mpr (core_inside hi)]

lemma closure_inside {i : I} (hi : i ∈ K) :
    closure ((insideCells C K).core i) = Subtype.val ⁻¹' closure (C.core i) := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change Subtype.val ⁻¹' closure (Subtype.val '' (Subtype.val ⁻¹' C.core i)) = _
  rw [image_inside hi]

lemma data_inside {i : I} (hi : i ∈ K) (h : CellData C i) : CellData (insideCells C K) i := by
  obtain ⟨⟨e⟩,f,d,b⟩ := h
  refine ⟨⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (image_inside hi))).trans e⟩,f,d,?_⟩
  rw [closure_inside hi]
  change Subtype.val ⁻¹' closure (C.core i) \ Subtype.val ⁻¹' C.core i =
    ⋃ j ∈ C.faces i, Subtype.val ⁻¹' C.core j
  rw [← preimage_sdiff,b,preimage_iUnion₂]

lemma complex_inside (hK : CellComplex C K) : CellComplex (insideCells C K) K :=
  ⟨hK.1,fun i hi => ⟨data_inside hi (hK.2.1 i hi).1,
    fun j hj => data_inside (hK.2.2.1 i hi hj) ((hK.2.1 i hi).2.1 j hj),
    fun _ hj _ hk ne => ((hK.2.1 i hi).2.2 hj hk ne).preimage _⟩,hK.2.2.1,
    fun _ hi _ hj ne => (hK.2.2.2 hi hj ne).preimage _⟩

lemma whole_inside : Realization (insideCells C K) K = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp x.2
  refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
  rw [closure_inside hi]; exact hx

end Inside

lemma boundary_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {k : ℕ} (h : definition_4_6 k X) : definition_4_6 k Y := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rcases h x with h | ⟨r,hr,U,oU,xU,⟨f⟩⟩
  · exact .inl (round_push e.isOpenEmbedding h)
  · exact .inr ⟨r,hr,e '' U,e.isOpenMap U oU,mem_image_of_mem e xU,⟨(e.image U).symm.trans f⟩⟩

variable {I J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Theorem 5.13. Two finite two-complexes that fill homeomorphic compact connected surfaces, with
or without boundary, have the same Euler characteristic. -/
theorem theorem_5_13 {C : Cells I X} {K : Set I} {C' : Cells J Y} {K' : Set J}
    (hK : CellComplex C K) (hK' : CellComplex C' K')
    (hd : HasDimension C K 2) (hd' : HasDimension C' K' 2)
    [CompactSpace (Realization C K)] [T2Space (Realization C K)]
    [ConnectedSpace (Realization C K)] (hS : definition_4_6 1 (Realization C K))
    (e : Realization C K ≃ₜ Realization C' K') : CellEuler C K hK = CellEuler C' K' hK' := by
  haveI : CompactSpace (Realization C' K') := e.compactSpace
  haveI : T2Space (Realization C' K') := e.symm.isEmbedding.t2Space
  haveI : PreconnectedSpace (Realization C' K') :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  obtain ⟨p,fp,finp,rp⟩ := cells_rank (complex_inside hK) whole_inside hd hS
  obtain ⟨q,fq,finq,rq⟩ := cells_rank (complex_inside hK') whole_inside hd' (boundary_transport e hS)
  have fq' : Flat (e.symm q) := by
    obtain ⟨ψ,hψ,rfl⟩ := fq
    exact ⟨e.symm ∘ ψ,e.symm.isOpenEmbedding.comp hψ,rfl⟩
  obtain ⟨L⟩ := rank_along e.symm (S := {q}ᶜ) (T := {e.symm q}ᶜ)
    (by rw [image_compl_eq e.symm.bijective,image_singleton])
  have r := (rank_anywhere fp fq' (bond_all hS fp fq')).2 finp
  have rp : CellEuler C K hK = _ := rp
  have rq : CellEuler C' K' hK' = _ := rq
  rw [rp,rq,r,L.finrank_eq]
abbrev EulerCharacteristicInvariant := @theorem_5_13

lemma sphere_flat (q : Chapter02.UnitTwoSphere) : ang ({q}ᶜ : Set Chapter02.UnitTwoSphere) =
    cont ({q}ᶜ : Set Chapter02.UnitTwoSphere) := by
  letI : Fact (finrank ℝ (Chapter02.Point 3) = 2 + 1) :=
    ⟨by simp [Chapter02.Point,Chapter02.p013_l25]⟩
  refine le_antisymm (ang_le _) fun f hf => ang_of_logged ?_
  let s := stereographic' 2 q
  let g : ({q}ᶜ : Set Chapter02.UnitTwoSphere) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.setCongr (stereographic'_source q).symm).trans s.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (stereographic'_target q)).trans (Homeomorph.Set.univ _))
  obtain ⟨L,hL⟩ := Chapter01.lift_log 0 (fun z => (f (g.symm z).val : ℂ))
    ((continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp
      ((continuousOn_iff_continuous_restrict.mp hf).comp g.symm.continuous))
    fun _ => Circle.coe_ne_zero _
  refine ⟨L.comp ⟨g,g.continuous⟩,fun x => (hL (g x)).trans ?_⟩
  rw [g.symm_apply_apply]

/-- Theorem 5.10. -/
theorem theorem_5_10 {C : Cells I X} {K : Set I} (hK : CellComplex C K)
    (hd : HasDimension C K 2) (e : Realization C K ≃ₜ Chapter02.UnitTwoSphere) :
    CellEuler C K hK = 2 := by
  haveI : CompactSpace (Realization C K) := e.symm.compactSpace
  haveI : T2Space (Realization C K) := e.isEmbedding.t2Space
  haveI : PreconnectedSpace Chapter02.UnitTwoSphere := by
    refine isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere ?_ 0 1)
    rw [← finrank_eq_rank]
    simp [Chapter02.Point,Chapter02.p013_l25]
  haveI : PreconnectedSpace (Realization C K) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  obtain ⟨p,fp,finp,rp⟩ := cells_rank (complex_inside hK) whole_inside hd
    (boundary_transport e.symm fun x => .inl (p071_l13.2 x))
  obtain ⟨L⟩ := rank_along e (S := {p}ᶜ) (T := {e p}ᶜ)
    (by rw [image_compl_eq e.bijective,image_singleton])
  have sub : Subsingleton (Winding ({e p}ᶜ : Set Chapter02.UnitTwoSphere)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨f,rfl⟩ := wind_onto _ a
    obtain ⟨g,rfl⟩ := wind_onto _ b
    exact ((wind_zero f.toMul).mpr ((sphere_flat (e p)).ge f.toMul.2)).trans
      ((wind_zero g.toMul).mpr ((sphere_flat (e p)).ge g.toMul.2)).symm
  have rp : CellEuler C K hK = _ := rp
  rw [rp,L.finrank_eq,finrank_zero_of_subsingleton]
  norm_num
abbrev SphericalComplexHasEulerTwo := @theorem_5_10

end
end Kinsey.TopologyOfSurfaces.Chapter05
