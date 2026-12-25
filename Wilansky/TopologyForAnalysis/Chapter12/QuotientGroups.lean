import Wilansky.TopologyForAnalysis.Chapter12.Morphisms
import Wilansky.TopologyForAnalysis.Chapter06.Gluing
import Wilansky.TopologyForAnalysis.Chapter06.Quotients
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace Filter
open scoped Pointwise
variable {G H : Type*} [Group G] [Group H]

theorem problem_12_3_7 (f : G →* H) (A : Set G) :
    f ⁻¹' (f '' A) = A * (f.ker : Set G) := by
  ext x
  constructor
  · rintro ⟨a,member,equal⟩
    exact ⟨a,member,a⁻¹*x,show f (a⁻¹*x) = 1 by simp [equal],by group⟩
  rintro ⟨a,member,k,inKernel,rfl⟩
  exact ⟨a,member,by simp [show f k = 1 from inKernel]⟩
abbrev SaturationByKernel := @problem_12_3_7 -- 285:30-33
theorem problem_12_3_12 (N : Subgroup G) [N.Normal] (A : Set G) :
    let q := QuotientGroup.mk' N
    q ⁻¹' (q '' A) = A * (N : Set G) ∧ A * (N : Set G) = (N : Set G) * A := by
  have saturation := problem_12_3_7 (QuotientGroup.mk' N) A
  rw [QuotientGroup.ker_mk'] at saturation
  refine ⟨saturation,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a,ha,k,hk,rfl⟩
    exact ⟨_,Subgroup.Normal.conj_mem (inferInstance : N.Normal) k hk a,a,ha,by group⟩
  rintro _ ⟨k,hk,a,ha,rfl⟩
  exact ⟨a,ha,_,Subgroup.Normal.conj_mem (inferInstance : N.Normal) k hk a⁻¹,by group⟩
abbrev QuotientSaturationFromEitherSide := @problem_12_3_12 -- 285:43-44
theorem problem_12_3_10 {p : G → ℝ} (length : AbsoluteValueFunction p) :
    (∀ x y, p (x*y) = p x * p y) ↔ p = 0 := by
  constructor
  · intro law
    exact funext fun x => by simpa [length.unit] using law x 1
  rintro rfl
  simp
abbrev OnlyZeroLengthIsMultiplicative := @problem_12_3_10 -- 285:39-40

variable [TopologicalSpace G] [IsTopologicalGroup G]
abbrev p282_l36 (N : Subgroup G) [N.Normal] := QuotientGroup.mk' N
abbrev NormalQuotientProjection := @p282_l36 -- 282:35-39 =QuotientGroup.mk'
theorem p282_l39 (N : Subgroup G) [N.Normal] (x y : G) :
    (x : G ⧸ N) = y ↔ x⁻¹*y ∈ N := QuotientGroup.eq
abbrev EqualCosetsByDifference := @p282_l39 -- 282:39-44 QuotientGroup.eq
theorem theorem_12_3_2_subgroup (N : Subgroup G) [N.Normal] :
    T2Space (G ⧸ N) ↔ IsClosed (N : Set G) := by
  refine ⟨fun separated => QuotientGroup.t1Space_iff.mp inferInstance,fun closed => ?_⟩
  letI := closed
  infer_instance
abbrev HausdorffQuotientIffClosedSubgroup := @theorem_12_3_2_subgroup -- 282:55-63 QuotientGroup.t1Space_iff
theorem problem_12_3_2_b (N : Subgroup G) :
    DiscreteTopology (G ⧸ N) ↔ (interior (N : Set G)).Nonempty := by
  rw [QuotientGroup.discreteTopology_iff]
  exact ⟨fun opened => ⟨1,by rw [opened.interior_eq]; exact N.one_mem⟩,
    fun inside => (problem_12_1_113 N inside).2⟩
abbrev DiscreteCosetsIffSubgroupHasInterior := @problem_12_3_2_b -- 285:18-20 QuotientGroup.discreteTopology_iff
theorem problem_12_3_3 : (Subgroup.connectedComponentOfOne G).Normal := by
  constructor
  intro x member a
  have regular : Continuous (fun z : G => a*z*a⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have inclusion := regular.image_connectedComponent_subset (1 : G)
  simp only [mul_one,mul_inv_cancel] at inclusion
  exact inclusion ⟨x,member,rfl⟩
abbrev IdentityComponentNormal := @problem_12_3_3 -- 285:21-25 Subgroup.connectedComponentOfOne
theorem problem_12_3_4_hint :
    (Subgroup.center G : Set G) = ⋂ a : G, {x : G | x*a*x⁻¹*a⁻¹ = 1} := by
  ext x
  rw [SetLike.mem_coe,Subgroup.mem_center_iff,mem_iInter]
  simp only [mem_setOf_eq,mul_inv_eq_iff_eq_mul,one_mul]
  exact ⟨fun central a => (central a).symm,fun commutes a => (commutes a).symm⟩
abbrev CenterIsCommonCommutatorFiber := @problem_12_3_4_hint -- 285:26-27
theorem problem_12_3_4 [T2Space G] : IsClosed (Subgroup.center G : Set G) := by
  rw [problem_12_3_4_hint]
  exact isClosed_iInter fun a =>
    isClosed_eq (show Continuous (fun x : G => x*a*x⁻¹*a⁻¹) by fun_prop) continuous_const
abbrev HausdorffGroupCenterClosed := @problem_12_3_4 -- 285:26-27
theorem problem_12_3_11 [LocallyCompactSpace G] (N : Subgroup G) :
    LocallyCompactSpace (G ⧸ N) := inferInstance
abbrev LocallyCompactQuotient := @problem_12_3_11 -- 285:41-42 =QuotientGroup.instLocallyCompactSpace
theorem problem_12_3_105_a :
    (⊥ : Subgroup G).topologicalClosure.Normal ∧
      T2Space (G ⧸ (⊥ : Subgroup G).topologicalClosure) := by
  letI := problem_12_1_23_b (⊥ : Subgroup G)
  exact ⟨inferInstance,(theorem_12_3_2_subgroup _).mpr (Subgroup.isClosed_topologicalClosure _)⟩
abbrev QuotientByUnitClosureIsSeparated := @problem_12_3_105_a -- 286:34-36
theorem problem_12_3_109_a [ConnectedSpace G] (N : Subgroup G) :
    ConnectedSpace (G ⧸ N) :=
  (QuotientGroup.isQuotientMap_mk N).surjective.connectedSpace QuotientGroup.continuous_mk
abbrev ConnectedCosetSpace := @problem_12_3_109_a -- 286:52-54

variable [target : TopologicalSpace H] {f : G →* H}
abbrev p283_l11 (f : G →* H) := IsQuotientMap f
abbrev QuotientHomomorphism := @p283_l11 -- 283:11-12 =Topology.IsQuotientMap

theorem theorem_12_3_3_a (quotient : IsQuotientMap f) : IsOpenMap f :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap quotient).isOpenMap
abbrev QuotientHomomorphismsOpen := @theorem_12_3_3_a -- 283:13-14 MonoidHom.isOpenQuotientMap_of_isQuotientMap
theorem theorem_12_3_3_b (regular : Continuous f) :
    IsQuotientMap f ↔ IsOpenMap f ∧ Function.Surjective f :=
  ⟨fun quotient => ⟨theorem_12_3_3_a quotient,quotient.surjective⟩,
    fun ⟨opened,onto⟩ => opened.isQuotientMap regular onto⟩
abbrev ContinuousQuotientIffOpenSurjection := @theorem_12_3_3_b -- 283:15-24
theorem p283_l25 : IsQuotientMap Chapter06.wrap ∧ ¬ IsOpenMap Chapter06.wrap :=
  ⟨Chapter06.problem_6_5_7_b.1,Chapter06.problem_6_5_7_b.2.2⟩
abbrev NonopenQuotientWithoutGroupLaw := p283_l25 -- 283:25-27
theorem p283_l26 :
    ∃ f : (ℝ × ℝ) →+ ℝ, IsQuotientMap f ∧ ¬ IsClosedMap f :=
  ⟨AddMonoidHom.fst ℝ ℝ,Chapter06.problem_6_5_7_a.1,Chapter06.problem_6_5_7_a.2.2⟩
abbrev AdditiveQuotientNeedNotBeClosed := p283_l26 -- 283:25-27
theorem theorem_12_3_1_a (quotient : IsQuotientMap f) : IsTopologicalGroup H := by
  have openQuotient := MonoidHom.isOpenQuotientMap_of_isQuotientMap quotient
  exact {
    continuous_mul := by
      rw [← (openQuotient.prodMap openQuotient).continuous_comp_iff]
      simpa [Function.comp_def,Prod.map] using
        quotient.continuous.comp (continuous_mul : Continuous fun p : G × G => p.1*p.2)
    continuous_inv := by
      rw [← openQuotient.continuous_comp_iff]
      simpa [Function.comp_def] using quotient.continuous.comp (continuous_inv (G := G)) }
abbrev QuotientHasGroupOperations := @theorem_12_3_1_a -- 282:5-7
theorem theorem_12_3_1_b (quotient : IsQuotientMap f) :
    (𝓝 (1 : H)).HasBasis (fun U => SymmetricSubset U ∧ f ⁻¹' U ∈ 𝓝 (1 : G)) id := by
  haveI := theorem_12_3_1_a quotient
  have equal := (MonoidHom.isOpenQuotientMap_of_isQuotientMap quotient).map_nhds_eq 1
  rw [map_one] at equal
  have exchange (U : Set H) : f ⁻¹' U ∈ 𝓝 (1 : G) ↔ U ∈ 𝓝 (1 : H) := by
    rw [← equal]; exact Iff.rfl
  simpa only [exchange,and_comm] using (p261_l44 (G := H))
abbrev SymmetricQuotientUnitBasis := @theorem_12_3_1_b -- 282:7-34
theorem theorem_12_3_2_kernel (quotient : IsQuotientMap f) :
    T2Space H ↔ IsClosed (f.ker : Set G) := by
  haveI := theorem_12_3_1_a quotient
  rw [IsTopologicalGroup.t2Space_iff_one_closed,← quotient.isClosed_preimage]
  rfl
abbrev HausdorffRangeIffClosedKernel := @theorem_12_3_2_kernel -- 282:51-55
theorem problem_12_3_1 (quotient : IsQuotientMap f) {t : TopologicalSpace H}
    (regular : @Continuous G H _ t f) : target ≤ t := by
  obtain ⟨⟨coinduced_eq⟩,_⟩ := quotient
  rw [coinduced_eq]
  exact continuous_iff_coinduced_le.mp regular
abbrev QuotientFinestCompatibleTopology := @problem_12_3_1 -- 285:12-16
theorem theorem_12_3_6 (regular : Continuous f) :
    ∃ g : G ⧸ f.ker →* H, Continuous g ∧ Function.Injective g ∧
      ∀ x, g (QuotientGroup.mk x) = f x := by
  refine ⟨QuotientGroup.kerLift f,?_,QuotientGroup.kerLift_injective f,
    QuotientGroup.kerLift_mk f⟩
  exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr regular
abbrev ContinuousInjectionAfterDividingOutKernel := @theorem_12_3_6 -- 284:58-285:8 QuotientGroup.kerLift
theorem problem_12_3_6 (f : G →* H) (x : G) :
    QuotientGroup.kerLift f (QuotientGroup.mk x) = f x := QuotientGroup.kerLift_mk f x
abbrev KernelLiftOnCosets := @problem_12_3_6 -- 285:29 QuotientGroup.kerLift_mk
theorem p282_l45 (quotient : IsQuotientMap f) : IsHomeomorph (QuotientGroup.kerLift f) := by
  have projected := QuotientGroup.isOpenQuotientMap_mk (N := f.ker)
  exact ⟨projected.isQuotientMap.continuous_iff.mpr quotient.continuous,
    projected.isOpenMap_iff.mpr (theorem_12_3_3_a quotient),
    QuotientGroup.kerLift_injective f,fun y => by
      obtain ⟨x,rfl⟩ := quotient.surjective y
      exact ⟨QuotientGroup.mk x,rfl⟩⟩
abbrev QuotientFirstIsomorphism := @p282_l45 -- 282:45-50

end Wilansky.TopologyForAnalysis.Chapter12
