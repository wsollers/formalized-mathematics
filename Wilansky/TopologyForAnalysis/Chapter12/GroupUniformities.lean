import Wilansky.TopologyForAnalysis.Chapter12.Neighborhoods
import Wilansky.TopologyForAnalysis.Chapter12.Invariance
import Wilansky.TopologyForAnalysis.Chapter11.Vertical
import Wilansky.TopologyForAnalysis.Chapter11.Covers
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.UniformSpace.Uniformizable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology UniformSpace Chapter11
open scoped Uniformity SetRel Pointwise
variable {G : Type*} [Group G]

def p262_l13 (U : Set G) : SetRel G G := {pair | pair.1⁻¹ * pair.2 ∈ U}
abbrev LeftConnector := @p262_l13 -- 262:12-18
def problem_12_1_18_connector (U : Set G) : SetRel G G := {pair | pair.1 * pair.2⁻¹ ∈ U}
abbrev RightDifferenceRelation := @problem_12_1_18_connector -- 268:59-60
def RightConnector (U : Set G) : SetRel G G := {pair | pair.2 * pair.1⁻¹ ∈ U}
def p262_l59 (U : Set G) := LeftConnector U ∩ RightDifferenceRelation U
abbrev BilateralConnector := @p262_l59 -- 262:58-59
theorem p262_l14 {U : Set G} (centered : 1 ∈ U) : diagonal G ⊆ LeftConnector U := by
  rintro ⟨x,y⟩ (equal : x = y)
  change x⁻¹*y ∈ U
  simpa [equal]
abbrev CenteredConnectorContainsDiagonal := @p262_l14 -- 262:14-17
theorem p262_l17 (U : Set G) (x : G) : ball x (LeftConnector U) = LeftTranslate x U := by
  ext y
  change x⁻¹*y ∈ U ↔ ∃ z ∈ U, x*z = y
  exact ⟨fun hit => ⟨_,hit,mul_inv_cancel_left _ _⟩, by rintro ⟨z,member,rfl⟩; simpa⟩
abbrev LeftConnectorSection := @p262_l17 -- 262:17-18
theorem p262_l21 (U V : Set G) :
    LeftConnector U ∩ LeftConnector V = LeftConnector (U ∩ V) := rfl
abbrev LeftConnectorIntersection := @p262_l21 -- 262:20-24
theorem p262_l24 (U : Set G) : ConverseRelation (LeftConnector U) = LeftConnector U⁻¹ := by
  ext ⟨x,y⟩
  change y⁻¹*x ∈ U ↔ (x⁻¹*y)⁻¹ ∈ U
  simp
abbrev LeftConnectorConverse := @p262_l24 -- 262:24-29
theorem p262_l29 (U V : Set G) :
    ConnectorComposition (LeftConnector U) (LeftConnector V) = LeftConnector (V*U) := by
  ext ⟨x,y⟩
  change (∃ z, x⁻¹*z ∈ V ∧ z⁻¹*y ∈ U) ↔ x⁻¹*y ∈ V*U
  constructor
  · rintro ⟨z,first,second⟩
    exact ⟨_,first,_,second,by group⟩
  rintro ⟨v,first,u,second,factor⟩
  exact ⟨x*v,by simpa,by simpa [mul_assoc,← factor]⟩
abbrev LeftConnectorCompositionReversesFactors := @p262_l29 -- 262:29-32

section
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
abbrev p262_l44 := IsTopologicalGroup.leftUniformSpace G
abbrev LeftStructure := p262_l44 -- 262:43-44 =IsTopologicalGroup.leftUniformSpace
abbrev p262_l52 := IsTopologicalGroup.rightUniformSpace G
abbrev RightStructure := p262_l52 -- 262:52-54 =IsTopologicalGroup.rightUniformSpace
def p262_l54 := LeftStructure G ⊓ RightStructure G
abbrev BilateralStructure := p262_l54 -- 262:54-55
end

section
variable [t : TopologicalSpace G] [IsTopologicalGroup G]
theorem problem_12_1_13 {ι : Type*} {admitted : ι → Prop} {basic : ι → Set G}
    (basis : (𝓝 (1 : G)).HasBasis admitted basic) :
    (𝓤[LeftStructure G]).HasBasis admitted (fun i => LeftConnector (basic i)) :=
  basis.comap (fun pair : G × G => pair.1⁻¹*pair.2)
abbrev LeftUniformBasisFromUnitBasis := @problem_12_1_13 -- 268:43-46 Filter.HasBasis.comap
theorem theorem_12_1_1 :
    (𝓤[LeftStructure G]).HasBasis (fun U => U ∈ 𝓝 (1 : G)) LeftConnector ∧
      (LeftStructure G).toTopologicalSpace = t :=
  ⟨problem_12_1_13 (𝓝 (1 : G)).basis_sets,rfl⟩
abbrev LeftUniformityInducesGroupTopology := @theorem_12_1_1 -- 262:33-50
theorem problem_12_1_18_a :
    (𝓤[RightStructure G]).HasBasis (fun U => U ∈ 𝓝 (1 : G)) RightConnector :=
  (𝓝 (1 : G)).basis_sets.comap (fun pair : G × G => pair.2*pair.1⁻¹)
abbrev RightUniformityBasis := @problem_12_1_18_a -- 268:59-62
theorem problem_12_1_18_orientation :
    (𝓤[RightStructure G]).HasBasis (fun U => U ∈ 𝓝 (1 : G)) RightDifferenceRelation := by
  have swapped := (problem_12_1_18_a (G := G)).comap Prod.swap
  rw [@comap_swap_uniformity G (RightStructure G)] at swapped
  exact swapped
abbrev RightDifferenceBasisInSourceOrder := @problem_12_1_18_orientation -- 268:59-62 comap_swap_uniformity
theorem problem_12_1_18_b :
    (RightStructure G).toTopologicalSpace = (LeftStructure G).toTopologicalSpace := rfl
abbrev OneSidedUniformitiesAreCompatible := @problem_12_1_18_b -- 268:62-63
theorem p262_l55 : (BilateralStructure G).toTopologicalSpace = t := by
  rw [BilateralStructure,p262_l54,toTopologicalSpace_inf]
  change t ⊓ t = t
  rw [inf_idem]
abbrev BilateralUniformityInducesGroupTopology := @p262_l55 -- 262:54-56
theorem problem_12_1_20 [CompactSpace G] :
    LeftStructure G = RightStructure G ∧ RightStructure G = BilateralStructure G := by
  have same : LeftStructure G = RightStructure G := corollary_11_2_2 rfl
  exact ⟨same,by rw [BilateralStructure,p262_l54,same,inf_idem]⟩
abbrev CompactGroupUniformitiesCoincide := @problem_12_1_20 -- 269:22-24
theorem p262_l56 [CompactSpace G] : LeftStructure G = BilateralStructure G :=
  problem_12_1_20.1.trans problem_12_1_20.2
abbrev CompactGroupHasOneUniformity := @p262_l56 -- 262:56-57

theorem theorem_12_1_2 : (𝓤[BilateralStructure G]).HasBasis
    (fun U => U ∈ 𝓝 (1 : G) ∧ SymmetricSubset U) BilateralConnector := by
  refine ⟨fun E => ⟨fun near => ?_,?_⟩⟩
  · obtain ⟨A,left,B,right,inside⟩ := Filter.mem_inf_iff_superset.mp
      (show E ∈ 𝓤[LeftStructure G] ⊓ 𝓤[RightStructure G] from near)
    obtain ⟨V,v,smallV⟩ := theorem_12_1_1.1.mem_iff.mp left
    obtain ⟨W,w,smallW⟩ := problem_12_1_18_orientation.mem_iff.mp right
    obtain ⟨U,valid,sub⟩ := p261_l44.mem_iff.mp (inter_mem v w)
    exact ⟨U,valid,fun pair hit => inside ⟨smallV (show pair.1⁻¹*pair.2 ∈ V from
      (sub hit.1).1),smallW (show pair.1*pair.2⁻¹ ∈ W from (sub hit.2).2)⟩⟩
  rintro ⟨U,valid,sub⟩
  exact mem_inf_of_inter (theorem_12_1_1.1.mem_of_mem valid.1)
    (problem_12_1_18_orientation.mem_of_mem valid.1) sub
abbrev SymmetricBilateralBasis := @theorem_12_1_2 -- 263:4-12

theorem p263_l29 (A U : Set G) : Expansion (LeftConnector U) A = A*U := by
  ext x
  simp only [Expansion,p221_l21,mem_iUnion,exists_prop,p262_l17,LeftTranslate,p258_l11,
    mem_image,Set.mem_mul]
abbrev LeftExpansionIsProduct := @p263_l29 -- 263:28-31

theorem problem_12_1_14 {ι : Type*} {admitted : ι → Prop} {basic : ι → Set G}
    (basis : (𝓝 (1 : G)).HasBasis admitted basic) (A : Set G) :
    closure A = ⋂ i, ⋂ (_ : admitted i), A * basic i := by
  letI := LeftStructure G
  simpa only [p263_l29] using theorem_11_1_3 (problem_12_1_13 basis) A
abbrev ClosureFromUnitBasis := @problem_12_1_14 -- 268:47-48
theorem theorem_12_1_3 (A : Set G) : closure A = ⋂ U ∈ 𝓝 (1 : G), A*U :=
  problem_12_1_14 (𝓝 (1 : G)).basis_sets A
abbrev ClosureByRightThickenings := @theorem_12_1_3 -- 263:15-34
theorem corollary_12_1_1 (A : Set G) {U : Set G} (near : U ∈ 𝓝 1) : closure A ⊆ A*U :=
  (theorem_12_1_3 A).le.trans (iInter₂_subset U near)
abbrev ClosureInsideAnyRightThickening := @corollary_12_1_1 -- 263:35-36

theorem problem_12_1_102 (A : Set G) : closure A = ⋂ U ∈ 𝓝 (1 : G), U*A := by
  letI := RightStructure G
  have formula (U : Set G) : Expansion (RightConnector U) A = U*A := by
    ext x
    simp only [Expansion,p221_l21,mem_iUnion,exists_prop]
    change (∃ y ∈ A, x*y⁻¹ ∈ U) ↔ x ∈ U*A
    exact ⟨fun ⟨y,hit,close⟩ => ⟨_,close,y,hit,by group⟩,by
      rintro ⟨u,member,y,hit,rfl⟩; exact ⟨y,hit,by simpa⟩⟩
  simpa only [formula] using theorem_11_1_3 problem_12_1_18_a A
abbrev ClosureByLeftThickenings := @problem_12_1_102 -- 269:43-45
theorem problem_12_1_103 (A : Set G) {U : Set G} (near : U ∈ 𝓝 1) :
    closure A ⊆ A*U ∧ closure A ⊆ U*A :=
  ⟨corollary_12_1_1 A near,(problem_12_1_102 A).le.trans (iInter₂_subset U near)⟩
abbrev ClosureInsideBothThickenings := @problem_12_1_103 -- 269:46-48

theorem theorem_12_1_4_regular : CompletelyRegularSpace G :=
  @UniformSpace.toCompletelyRegularSpace G (LeftStructure G)
abbrev EveryGroupCompletelyRegular := @theorem_12_1_4_regular -- 263:38-39
theorem theorem_12_1_4_ii : T0Space G ↔ T35Space G :=
  ⟨fun separated => @T35Space.mk G t separated theorem_12_1_4_regular,
    fun stronger => stronger.toT0Space⟩
abbrev GroupTychonoffIffKolmogorov := @theorem_12_1_4_ii -- 263:40-42
theorem p263_l45 : (⋂ U ∈ 𝓝 (1 : G), U) = closure ({1} : Set G) := by
  simpa using (theorem_12_1_3 ({1} : Set G)).symm
abbrev UnitNeighborhoodKernel := @p263_l45 -- 263:45-46
theorem theorem_12_1_4_iii : T0Space G ↔ (⋂ U ∈ 𝓝 (1 : G), U) = {1} := by
  rw [p263_l45,closure_eq_iff_isClosed,← IsTopologicalGroup.t2Space_iff_one_closed]
  exact ⟨fun separated => by infer_instance,fun hausdorff => by infer_instance⟩
abbrev GroupSeparationByUnitKernel := @theorem_12_1_4_iii -- 263:41-49 IsTopologicalGroup.t2Space_iff_one_closed

theorem problem_12_1_111_a (U : Set G) : LeftConnector (closure U) = closure (LeftConnector U) := by
  apply Subset.antisymm
  · rintro ⟨x,y⟩ (hit : x⁻¹*y ∈ closure U)
    have continuous : Continuous (fun z : G => (x,x*z)) :=
      continuous_const.prodMk (continuous_const.mul continuous_id)
    have member := continuous.closure_preimage_subset (LeftConnector U)
    have sub : U ⊆ (fun z => (x,x*z)) ⁻¹' LeftConnector U := by
      intro z inside
      change x⁻¹*(x*z) ∈ U
      simpa
    have result : (x,x*(x⁻¹*y)) ∈ closure (LeftConnector U) := member (closure_mono sub hit)
    simpa using result
  exact closure_minimal (fun _ hit => subset_closure hit)
    (isClosed_closure.preimage (continuous_fst.inv.mul continuous_snd))
abbrev LeftConnectorClosure := @problem_12_1_111_a -- 270:13-16
theorem problem_12_1_111_b (U : Set G) :
    letI := LeftStructure G
    closure (LeftConnector U) = VerticalClosure (LeftConnector U) := by
  letI := LeftStructure G
  rw [← problem_12_1_111_a]
  ext ⟨x,y⟩
  change y ∈ ball x (LeftConnector (closure U)) ↔ y ∈ closure (ball x (LeftConnector U))
  rw [p262_l17,p262_l17]
  exact Set.ext_iff.mp ((Homeomorph.mulLeft x).image_closure U) y
abbrev LeftConnectorVerticalClosure := @problem_12_1_111_b -- 270:13-16
end

section
variable [m : PseudoMetricSpace G] [IsTopologicalGroup G]
theorem example_12_1_7 (left : LeftInvariant (dist : G → G → ℝ)) :
    m.toUniformSpace = LeftStructure G := by
  apply UniformSpace.ext
  have basis := problem_12_1_13 (Metric.nhds_basis_ball (x := (1 : G)))
  have strips (r : ℝ) : LeftConnector (Metric.ball (1 : G) r) =
      {pair : G × G | dist pair.1 pair.2 < r} := by
    ext ⟨x,y⟩
    change dist (x⁻¹*y) 1 < r ↔ dist x y < r
    rw [p259_l26 left Chapter02.distSemimetric]
  simp_rw [strips] at basis
  exact Metric.uniformity_basis_dist.eq_of_same_basis basis
abbrev LeftInvariantDistanceInducesLeftUniformity := @example_12_1_7 -- 263:51-264:3
theorem p264_l04 (right : RightInvariant (dist : G → G → ℝ)) :
    m.toUniformSpace = RightStructure G := by
  apply UniformSpace.ext
  have basis := (Metric.nhds_basis_ball (x := (1 : G))).comap
    (fun pair : G × G => pair.2*pair.1⁻¹)
  have strips (r : ℝ) : (fun pair : G × G => pair.2*pair.1⁻¹) ⁻¹' Metric.ball 1 r =
      {pair : G × G | dist pair.1 pair.2 < r} := by
    ext ⟨x,y⟩
    change dist (y*x⁻¹) 1 < r ↔ dist x y < r
    have equal : dist (y*x⁻¹) 1 = dist x y := by
      simpa [dist_comm y x] using (right x (y*x⁻¹) 1).symm
    rw [equal]
  simp_rw [strips] at basis
  exact Metric.uniformity_basis_dist.eq_of_same_basis basis
abbrev RightInvariantDistanceInducesRightUniformity := @p264_l04 -- 264:3-6
theorem p264_l07 (both : BiInvariant (dist : G → G → ℝ)) :
    m.toUniformSpace = BilateralStructure G := by
  rw [BilateralStructure,p262_l54,← example_12_1_7 both.1,← p264_l04 both.2,inf_idem]
abbrev BiInvariantDistanceInducesBoth := @p264_l07 -- 264:7-9
theorem example_12_1_8 (bilateral : BilateralSemimetric (dist : G → G → ℝ)) :
    m.toUniformSpace = BilateralStructure G := by
  apply UniformSpace.ext
  have radius := p264_l23 bilateral
  refine Metric.uniformity_basis_dist.ext theorem_12_1_2 ?_ ?_
  · intro r positive
    obtain ⟨U,valid,sub⟩ := p261_l44.mem_iff.mp (Metric.ball_mem_nhds (1 : G) positive)
    refine ⟨U,valid,?_⟩
    rintro ⟨x,y⟩ ⟨left,right⟩
    have first : dist (x⁻¹*y) 1 < r := sub left
    have second : dist (x*y⁻¹) 1 < r := sub right
    exact show dist x y < r by linarith [radius x y]
  rintro U ⟨near,_⟩
  obtain ⟨r,positive,small⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r/2,half_pos positive,?_⟩
  rintro ⟨x,y⟩ (close : dist x y < r/2)
  exact ⟨small (show dist (x⁻¹*y) 1 < r by linarith [radius x y,dist_nonneg (x:=x*y⁻¹) (y:=1)]),
    small (show dist (x*y⁻¹) 1 < r by linarith [radius x y,dist_nonneg (x:=x⁻¹*y) (y:=1)])⟩
end
abbrev BilateralDistanceInducesJoin := @example_12_1_8 -- 264:18-36

end Wilansky.TopologyForAnalysis.Chapter12
