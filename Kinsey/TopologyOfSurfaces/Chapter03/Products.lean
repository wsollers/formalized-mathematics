import Kinsey.TopologyOfSurfaces.Chapter03.Separation
import Kinsey.TopologyOfSurfaces.Chapter03.Connectedness
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set TopologicalSpace Topology
noncomputable section

abbrev definition_3_27 (X Y : Type*) := X × Y
abbrev CartesianProduct := definition_3_27

def p054_l03 : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
abbrev PlaneAsProduct := p054_l03

abbrev figure_3_4_square := unitInterval × unitInterval
abbrev Square := figure_3_4_square
abbrev figure_3_4_cylinder := Circle × unitInterval
abbrev Cylinder := figure_3_4_cylinder
abbrev figure_3_4_torus := Circle × Circle
abbrev Torus := figure_3_4_torus

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem definition_3_28 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    IsTopologicalBasis (image2 (· ×ˢ ·) {U : Set X | IsOpen U} {V : Set Y | IsOpen V}) :=
  isTopologicalBasis_opens.prod isTopologicalBasis_opens
abbrev ProductOpenBasis := definition_3_28

abbrev definition_3_28_left (X Y : Type*) := @Prod.fst X Y
abbrev FirstProjection := definition_3_28_left
abbrev definition_3_28_right (X Y : Type*) := @Prod.snd X Y
abbrev SecondProjection := definition_3_28_right

theorem p054_l15 :
    ∃ S : Set (ℝ × ℝ), IsOpen S ∧ ∀ U V : Set ℝ, S ≠ U ×ˢ V := by
  let S := {p : ℝ × ℝ | p.1 < p.2}
  refine ⟨S, isOpen_lt continuous_fst continuous_snd, fun U V rectangle => ?_⟩
  have firstPoint : ((0,1) : ℝ × ℝ) ∈ U ×ˢ V := rectangle ▸ (show ((0,1) : ℝ × ℝ) ∈ S by
    change (0 : ℝ) < 1; exact zero_lt_one)
  have secondPoint : ((2,3) : ℝ × ℝ) ∈ U ×ˢ V := rectangle ▸ (show ((2,3) : ℝ × ℝ) ∈ S by
    change (2 : ℝ) < 3; norm_num)
  have mixedCorner : ((2,1) : ℝ × ℝ) ∈ S := by
    rw [rectangle]
    exact ⟨secondPoint.1, firstPoint.2⟩
  exact (by norm_num : ¬ (2 : ℝ) < 1) mixedCorner
abbrev OpenSetNotRectangle := p054_l15

theorem exercise_3_28_x (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (definition_3_28_left X Y) := continuous_fst
abbrev LeftProjectionContinuous := exercise_3_28_x

theorem exercise_3_28_y (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (definition_3_28_right X Y) := continuous_snd
abbrev RightProjectionContinuous := exercise_3_28_y

theorem exercise_3_29_0 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] [T0Space Y] : T0Space (X × Y) := inferInstance
abbrev ProductTZero := exercise_3_29_0

theorem exercise_3_29_1 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] : T1Space (X × Y) := inferInstance
abbrev ProductTOne := exercise_3_29_1

theorem exercise_3_29_2 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] : T2Space (X × Y) := inferInstance
abbrev ProductHausdorff := exercise_3_29_2

theorem p054_l24_regular (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [T3Space X] [T3Space Y] : T3Space (X × Y) := inferInstance
abbrev ProductRegular := p054_l24_regular

theorem p054_l24_metric (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    ∃ d : MetricSpace (X × Y), IsTopologicalBasis (@definition_3_2 (X × Y) d) :=
  ⟨inferInstance,(exercise_3_2 (X × Y)).1⟩
abbrev ProductMetric := p054_l24_metric

theorem lemma_3_30 {ι : Type*} (A : ι → Set X) (a : X) (ha : ∀ i, a ∈ A i)
    (hc : ∀ i, IsPreconnected (A i)) : IsPreconnected (⋃ i, A i) :=
  isPreconnected_iUnion ⟨a,mem_iInter.mpr ha⟩ hc
abbrev PointedUnionConnected := @lemma_3_30

theorem p055_l13 (x : X) (y : Y) :
    Nonempty (Y ≃ₜ range (fun b : Y => (x,b))) ∧ Nonempty (X ≃ₜ range (fun a : X => (a,y))) :=
  ⟨⟨(isEmbedding_prodMkRight x).toHomeomorph⟩,⟨(isEmbedding_prodMkLeft y).toHomeomorph⟩⟩
abbrev SlicesAreCopies := @p055_l13

def cross (x : X) (y : Y) : Set (X × Y) :=
  range (fun b : Y => (x,b)) ∪ range (fun a : X => (a,y))

theorem figure_3_5 [PreconnectedSpace X] [PreconnectedSpace Y] (a : X) (b : Y) :
    (∀ y : Y, (a,b) ∈ cross a y ∧ IsPreconnected (cross a y)) ∧
    (⋃ y : Y, cross a y) = univ := by
  constructor
  · intro y
    exact ⟨Or.inl ⟨b,rfl⟩,
      (isPreconnected_range (continuous_const.prodMk continuous_id)).union (a,y)
        ⟨y,rfl⟩ ⟨a,rfl⟩ (isPreconnected_range (continuous_id.prodMk continuous_const))⟩
  · exact eq_univ_iff_forall.mpr fun p => mem_iUnion.mpr ⟨p.2,Or.inr ⟨p.1,rfl⟩⟩
abbrev PointedCrossCover := @figure_3_5

theorem theorem_3_29 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace X] [PreconnectedSpace Y] : PreconnectedSpace (X × Y) := by
  apply preconnectedSpace_iff_univ.mpr
  rcases isEmpty_or_nonempty (X × Y) with h | ⟨a,b⟩
  · exact subsingleton_univ.isPreconnected
  · obtain ⟨hc,e⟩ := figure_3_5 a b
    rw [← e]
    exact lemma_3_30 _ (a,b) (fun y => (hc y).1) (fun y => (hc y).2)
abbrev ConnectedProduct := theorem_3_29

end
end Kinsey.TopologyOfSurfaces.Chapter03
