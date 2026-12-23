import Wilansky.TopologyForAnalysis.Chapter03.FilterConvergence

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology TopologicalSpace Chapter02
variable {X Y Z : Type*}

section
variable [TopologicalSpace X] {S : Set X}

abbrev p053_l58 (S : Set X) : TopologicalSpace S := induced (Subtype.val : S → X) inferInstance
abbrev RelativeTopology := @p053_l58

abbrev p053_l62 [TopologicalSpace Y] (inclusion : Y → X) := IsEmbedding inclusion
abbrev TopologicalSubspace := @p053_l62

abbrev p053_l63 (U : Set S) := IsOpen U
abbrev RelativelyOpen := @p053_l63

theorem problem_3_2_7 (U : Set S) : IsOpen[RelativeTopology S] U ↔
    ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U := isOpen_induced_iff
abbrev RelativeOpenTrace := @problem_3_2_7

theorem theorem_3_2_3 {B : Set (Set S)} (base : IsFilterBase B) (x : S) :
    BaseLimit base x ↔ BaseLimit (problem_3_2_5_a (Subtype.val : S → X) base) (x : X) := by
  change BaseFilter base ≤ 𝓝 x ↔ BaseFilter _ ≤ 𝓝 (x : X)
  rw [imageBaseFilter,nhds_subtype_eq_comap,map_le_iff_le_comap]
abbrev RelativeFilterBaseConvergence := @theorem_3_2_3

theorem corollary_3_2_3 [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (inner : IsEmbedding f) (outer : IsEmbedding g) : IsEmbedding (g ∘ f) := outer.comp inner
abbrev TransitiveSubspace := @corollary_3_2_3

theorem problem_3_2_8_a (opened : IsOpen S) {U : Set S} (relative : IsOpen U) :
    IsOpen ((Subtype.val : S → X) '' U) := opened.isOpenMap_subtype_val U relative
abbrev OpenTraceInOpenSubspace := @problem_3_2_8_a

theorem problem_3_2_9 {U : Set X} (opened : IsOpen U) :
    IsOpen ((Subtype.val : S → X) ⁻¹' U) := opened.preimage continuous_subtype_val
abbrev AmbientOpenRestricts := @problem_3_2_9

theorem problem_3_2_11 {B : Set (Set X)} (basis : IsTopologicalBasis B) :
    IsTopologicalBasis (Set.preimage (Subtype.val : S → X) '' B) := basis.induced _
abbrev SubspaceBasis := @problem_3_2_11

theorem problem_3_2_12 (U : Set S) : IsClosed U ↔
    ∃ F : Set X, IsClosed F ∧ Subtype.val ⁻¹' F = U := isClosed_induced_iff
abbrev RelativeClosedTrace := @problem_3_2_12

theorem problem_3_2_12_hint {U : Set S} (relative : IsClosed U) :
    (Subtype.val : S → X) ⁻¹' closure (Subtype.val '' U) = U := by
  obtain ⟨F,closed,rfl⟩ := (problem_3_2_12 U).1 relative
  exact Subset.antisymm (preimage_mono (closure_minimal (image_preimage_subset _ _) closed))
    ((subset_preimage_image _ _).trans (preimage_mono subset_closure))
abbrev AmbientClosureRealizesTrace := @problem_3_2_12_hint

theorem problem_3_2_13_a (closed : IsClosed S) {U : Set S} (relative : IsClosed U) :
    IsClosed ((Subtype.val : S → X) '' U) := closed.isClosedMap_subtype_val U relative
abbrev ClosedTraceInClosedSubspace := @problem_3_2_13_a

theorem problem_3_2_14 (opened : IsOpen S) {D : Set X} (dense : Dense D) :
    Dense ((Subtype.val : S → X) ⁻¹' D) := dense.preimage opened.isOpenMap_subtype_val
abbrev DenseTraceOnOpenSet := @problem_3_2_14

theorem problem_3_2_109 (opened : IsOpen S) {D : Set S} (relative : IsOpen D) (dense : Dense D) :
    ∃ V : Set X, IsOpen V ∧ Dense V ∧ V ∩ S = Subtype.val '' D := by
  let A : Set X := Subtype.val '' D
  have inside : A ⊆ S := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have approximates : S ⊆ closure A := by
    intro x member
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x,member⟩,dense _,rfl⟩
  refine ⟨A ∪ (closure S)ᶜ,(problem_3_2_8_a opened relative).union isClosed_closure.isOpen_compl,?_,?_⟩
  · intro x
    by_cases adherent : x ∈ closure S
    · exact closure_mono subset_union_left (closure_minimal approximates isClosed_closure adherent)
    · exact subset_closure (Or.inr adherent)
  · exact Subset.antisymm (fun _ h => h.1.resolve_right (fun out => out (subset_closure h.2)))
      fun _ h => ⟨Or.inl h,inside h⟩
abbrev ExtendDenseOpenTrace := @problem_3_2_109
end

theorem problem_3_2_10 [PseudoMetricSpace X] (S : Set X) :
    IsSemimetric (fun x y : S => dist (x : X) (y : X)) ∧
      DistanceTopology (fun x y : S => dist (x : X) (y : X)) = RelativeTopology S :=
  ⟨distSemimetric (X := S),p035_l32 (X := S)⟩
abbrev RestrictedSemimetricTopology := @problem_3_2_10

section
local instance : TopologicalSpace Bool := ⊤
private def point : Set Bool := {false}

private theorem pointNotOpen : ¬ IsOpen point := by
  rw [isOpen_top_iff]
  simp [point,Set.ext_iff]

theorem problem_3_2_8_b : ∃ S : Set Bool, IsOpen (univ : Set S) ∧ ¬ IsOpen S :=
  ⟨point,isOpen_univ,pointNotOpen⟩
abbrev RelativeOpenNeedNotBeAmbient := problem_3_2_8_b

theorem problem_3_2_13_b : ∃ S : Set Bool, IsClosed (univ : Set S) ∧ ¬ IsClosed S :=
  ⟨pointᶜ,isClosed_univ,fun closed => pointNotOpen (isClosed_compl_iff.mp closed)⟩
abbrev RelativeClosedNeedNotBeAmbient := problem_3_2_13_b

theorem problem_3_2_15 : ∃ S D : Set Bool, ¬ IsOpen S ∧ Dense D ∧
    ¬ Dense ((Subtype.val : S → Bool) ⁻¹' D) := by
  refine ⟨point,pointᶜ,pointNotOpen,?_,?_⟩
  · apply dense_iff_inter_open.2
    intro U opened inhabited
    rcases (isOpen_top_iff U).1 opened with rfl | rfl
    · exact (inhabited.ne_empty rfl).elim
    · exact ⟨true,trivial,by simp [point]⟩
  · intro dense
    obtain ⟨x,_,outside⟩ := dense_iff_inter_open.1 dense _ isOpen_univ ⟨⟨false,rfl⟩,trivial⟩
    exact outside x.property
abbrev DenseTraceCanBeEmpty := problem_3_2_15
end

theorem problem_3_2_16_a : ∃ B : Set (Set ℝ), IsTopologicalBasis B ∧ ¬ IsFilterBase B :=
  ⟨_,isTopologicalBasis_opens,fun base =>
    (base.nonempty ∅ (show IsOpen (∅ : Set ℝ) from isOpen_empty)).ne_empty rfl⟩
abbrev GlobalBasisNeedNotBeFilterBase := problem_3_2_16_a

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem p052_l51 : IsFilterBase {U : Set Plane | 0 ∈ interior U ∧
    ∃ c r, U = Metric.closedBall c r} := by
  apply problem_3_2_16_b (x := 0)
  refine ⟨fun _ member => mem_interior_iff_mem_nhds.1 member.1,fun N near => ?_⟩
  obtain ⟨A,⟨n,rfl⟩,inside⟩ := (example_2_6_1_b (0 : Plane)).2 N near
  exact ⟨_,⟨mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ (reciprocalPositive n)),
    0,_,rfl⟩,inside⟩
abbrev DiscsAroundOriginBase := p052_l51

theorem problem_3_2_102 :
    let cells := {U : Set Plane | 0 ∈ U ∧ ∃ c r, U = Metric.ball c r}
    IsFilterBase cells ∧ ¬ IsProperFilter cells := by
  constructor
  · apply problem_3_2_16_b (x := 0)
    constructor
    · rintro _ ⟨member,c,r,rfl⟩; exact Metric.isOpen_ball.mem_nhds member
    · intro N near
      obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.1 near
      exact ⟨_,⟨Metric.mem_ball_self positive,0,r,rfl⟩,inside⟩
  · intro filter
    obtain ⟨c,r,full⟩ := filter.1.2
    exact NormedSpace.unbounded_univ ℝ Plane (full.symm ▸ Metric.isBounded_ball (x := c) (r := r))
abbrev OriginCellsBaseOnly := problem_3_2_102

theorem problem_3_2_201 (S : Set ℝ) [DiscreteTopology S] : S.Countable :=
  countable_coe_iff.1 (separableSpace_iff_countable.mp inferInstance)
abbrev DiscreteRealSubspacesCountable := problem_3_2_201

end Wilansky.TopologyForAnalysis.Chapter03
