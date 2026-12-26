import Wilansky.TopologyForAnalysis.Chapter12.QuotientLengths
import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Wilansky.TopologyForAnalysis.Chapter12.Characters
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace
open scoped Uniformity Pointwise

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem problem_12_2_208_matrix : @CompleteSpace RealSpecialLinearPlane
    (BilateralStructure RealSpecialLinearPlane) := by
  haveI := p266_l53.2
  exact problem_12_2_4 problem_12_2_127
abbrev SpecialLinearPlaneBilaterallyComplete := problem_12_2_208_matrix -- 281:51-52

theorem inducedLeft {f : G →* H} (induced : IsInducing f) :
    @IsUniformInducing G H (LeftStructure G) (LeftStructure H) f := by
  refine @IsUniformInducing.mk G H (LeftStructure G) (LeftStructure H) f ?_
  change comap (Prod.map f f) (comap (fun p : H × H => p.1⁻¹*p.2) (𝓝 1)) =
    comap (fun p : G × G => p.1⁻¹*p.2) (𝓝 1)
  rw [IsTopologicalGroup.isInducing_iff_nhds_one.mp induced,comap_comap,comap_comap]
  simp [Function.comp_def]

theorem theorem_12_3_5 [FirstCountableTopology G] (N : Subgroup G) [N.Normal]
    (complete : @CompleteSpace G (LeftStructure G)) :
    @CompleteSpace (G ⧸ N) (LeftStructure (G ⧸ N)) :=
  QuotientGroup.completeSpace_left' G N
abbrev LeftCompleteFirstCountableQuotients := @theorem_12_3_5 -- 284:51-57 QuotientGroup.completeSpace_left'
theorem lemma_12_3_2 [FirstCountableTopology G] {f : G →* H}
    (quotient : IsQuotientMap f) (complete : @CompleteSpace G (LeftStructure G)) :
    @CompleteSpace H (LeftStructure H) := by
  have homeomorphism := p282_l45 quotient
  have induced := (homeomorphism.homeomorph _).isInducing
  exact (@IsUniformInducing.completeSpace_congr (G ⧸ f.ker) H (LeftStructure (G ⧸ f.ker))
    (LeftStructure H) (QuotientGroup.kerLift f) (inducedLeft (f := QuotientGroup.kerLift f) induced)
    homeomorphism.bijective.2).mp (theorem_12_3_5 f.ker complete)
abbrev LeftCompletenessDescendsAlongQuotient := @lemma_12_3_2 -- 284:27-50

private theorem indiscreteOfDenseSingleton {X : Type*} [TopologicalSpace X]
    (dense : ∀ x : X, Dense ({x} : Set X)) : IndiscreteTopology X := by
  constructor
  apply le_antisymm le_top
  intro U opened
  apply (isOpen_top_iff U).mpr
  rcases U.eq_empty_or_nonempty with empty | inhabited
  · exact Or.inl empty
  right
  apply eq_univ_of_forall
  intro x
  obtain ⟨y,inside,rfl⟩ := (dense x).inter_open_nonempty U opened inhabited
  exact inside

theorem problem_12_3_2_a (N : Subgroup G) :
    IndiscreteTopology (G ⧸ N) ↔ Dense (N : Set G) := by
  constructor
  · intro indiscrete
    have full := (QuotientGroup.dense_preimage_mk (N := N)).mpr
      (dense_indiscrete (singleton_nonempty (QuotientGroup.mk (1 : G) : G ⧸ N)))
    apply full.mono
    intro x member
    have same : (QuotientGroup.mk (1 : G) : G ⧸ N) = QuotientGroup.mk x :=
      Eq.symm member
    simpa using QuotientGroup.eq.mp same
  intro dense
  apply indiscreteOfDenseSingleton
  intro y
  obtain ⟨a,rfl⟩ := (QuotientGroup.isQuotientMap_mk N).surjective y
  apply (QuotientGroup.dense_preimage_mk (N := N)).mp
  apply (dense.preimage (Homeomorph.mulLeft a⁻¹).isOpenMap).mono
  intro x member
  exact (QuotientGroup.eq.mpr (show a⁻¹*x ∈ N from member)).symm
abbrev IndiscreteCosetsIffDenseSubgroup := @problem_12_3_2_a -- 285:17-19 QuotientGroup.dense_preimage_mk

private theorem unitKernelInducing {f : G →* H} (quotient : IsQuotientMap f)
    (kernel : (f.ker : Set G) = closure {1}) : IsInducing f := by
  apply IsTopologicalGroup.isInducing_iff_nhds_one.mpr
  refine le_antisymm (tendsto_iff_comap.mp (by simpa using quotient.continuous.tendsto 1)) ?_
  intro U near
  obtain ⟨V,inside,opened,member⟩ := mem_nhds_iff.mp near
  have imageOpen := theorem_12_3_3_a quotient V opened
  have imageNear : f '' V ∈ 𝓝 (1 : H) := imageOpen.mem_nhds ⟨1,member,map_one f⟩
  refine mem_of_superset (preimage_mem_comap imageNear) ?_
  rwa [problem_12_3_7,kernel,problem_12_1_119_open opened]

theorem problem_12_3_104 {f : G →* H} (quotient : IsQuotientMap f)
    (kernel : (f.ker : Set G) = closure {1}) (F : Filter H) :
    @Cauchy H (LeftStructure H) F ↔
      ∃ L : Filter G, @Cauchy G (LeftStructure G) L ∧ map f L = F := by
  have reflect (L : Filter G) := @IsUniformInducing.cauchy_map_iff G H
    (LeftStructure G) (LeftStructure H) f (inducedLeft (unitKernelInducing quotient kernel)) L
  constructor
  · intro small
    have equal := map_comap_of_surjective quotient.surjective F
    exact ⟨_,(reflect (comap f F)).mp (by rwa [equal]),equal⟩
  rintro ⟨L,small,rfl⟩
  exact (reflect L).mpr small
abbrev UnitKernelQuotientLiftsCauchyFilters := @problem_12_3_104 -- 286:22-31

theorem problem_12_3_104_reflection {f : G →* H} (quotient : IsQuotientMap f)
    (kernel : (f.ker : Set G) = closure {1}) (F : Filter G) :
    @Cauchy H (LeftStructure H) (map f F) ↔ @Cauchy G (LeftStructure G) F :=
  @IsUniformInducing.cauchy_map_iff G H (LeftStructure G) (LeftStructure H) f
    (inducedLeft (unitKernelInducing quotient kernel)) F
abbrev UnitClosureKernelReflectsLeftCauchyFilters := @problem_12_3_104_reflection -- 286:24-31

theorem problem_12_3_104_note :
    let q := QuotientGroup.mk' (⊤ : Subgroup (Multiplicative ℤ))
    let F := (⊤ : Filter (Multiplicative ℤ))
    IsQuotientMap q ∧ @Cauchy _ (LeftStructure _) (map q F) ∧
      ¬ @Cauchy _ (LeftStructure _) F := by
  intro q F
  have constant : q = (fun _ => 1 : Multiplicative ℤ → Multiplicative ℤ ⧸
      (⊤ : Subgroup (Multiplicative ℤ))) := by
    funext x
    rw [← map_one q]
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  refine ⟨QuotientGroup.isQuotientMap_mk _,?_,fun small => ?_⟩
  · rw [constant,Filter.map_const]
    exact @cauchy_pure _ (LeftStructure _) _
  letI := LeftStructure (Multiplicative ℤ)
  obtain ⟨A,large,close⟩ := (theorem_12_1_1.1.cauchy_iff.mp small).2 {1}
    ((isOpen_discrete _).mem_nhds rfl)
  have all : A = univ := mem_top.mp large
  have same : (1 : Multiplicative ℤ)⁻¹ * Multiplicative.ofAdd 1 = 1 :=
    close 1 (by simp [all]) (.ofAdd 1) (by simp [all])
  have impossible := congrArg Multiplicative.toAdd same
  norm_num at impossible
abbrev TrivialQuotientCanHideNonCauchyFilter := problem_12_3_104_note -- 286:31-33
theorem problem_12_3_105_b :
    let N := (⊥ : Subgroup G).topologicalClosure
    letI : N.Normal := (problem_12_3_105_a (G := G)).1
    @CompleteSpace (G ⧸ N) (LeftStructure (G ⧸ N)) ↔ @CompleteSpace G (LeftStructure G) := by
  let N := (⊥ : Subgroup G).topologicalClosure
  letI : N.Normal := (problem_12_3_105_a (G := G)).1
  have quotient : IsQuotientMap (QuotientGroup.mk' N) := QuotientGroup.isQuotientMap_mk N
  have kernel : ((QuotientGroup.mk' N).ker : Set G) = closure {1} := by
    rw [QuotientGroup.ker_mk']; rfl
  exact (@IsUniformInducing.completeSpace_congr G (G ⧸ N) (LeftStructure G)
    (LeftStructure (G ⧸ N)) (QuotientGroup.mk' N)
    (inducedLeft (unitKernelInducing quotient kernel)) quotient.surjective).symm
abbrev UnitClosureQuotientPreservesLeftCompleteness := @problem_12_3_105_b -- 286:36-37

theorem problem_12_3_5 (noncentral : ∃ x y : G, x*y ≠ y*x) :
    ¬ @IsClosed G ⊤ (Subgroup.center G : Set G) := by
  letI : TopologicalSpace G := ⊤
  intro closed
  obtain ⟨x,y,different⟩ := noncentral
  have dense := dense_indiscrete (show (Subgroup.center G : Set G).Nonempty from
    ⟨1,(Subgroup.center G).one_mem⟩)
  have member : y ∈ Subgroup.center G := closed.closure_subset (dense y)
  exact different (Subgroup.mem_center_iff.mp member x)
abbrev IndiscreteNoncommutativeCenterNotClosed := @problem_12_3_5 -- 285:28
theorem problem_12_3_109_b (disconnected : ¬ ConnectedSpace G) :
    ConnectedSpace (G ⧸ (⊤ : Subgroup G)) ∧ ¬ ConnectedSpace G := by
  have single : (univ : Set (G ⧸ (⊤ : Subgroup G))).Subsingleton := by
    intro x _ y _
    have onto := (QuotientGroup.isQuotientMap_mk (⊤ : Subgroup G)).surjective
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  haveI : PreconnectedSpace (G ⧸ (⊤ : Subgroup G)) := ⟨single.isPreconnected⟩
  exact ⟨⟨⟨1⟩⟩,disconnected⟩
abbrev WholeSubgroupCanDestroyDisconnectedness := @problem_12_3_109_b -- 286:52-54
theorem problem_12_3_109_c :
    ConnectedSpace (G ⧸ (⊥ : Subgroup G).topologicalClosure) ↔ ConnectedSpace G := by
  let N := (⊥ : Subgroup G).topologicalClosure
  letI : N.Normal := (problem_12_3_105_a (G := G)).1
  let q := QuotientGroup.mk' N
  have quotient : IsQuotientMap q := QuotientGroup.isQuotientMap_mk N
  have inducing := unitKernelInducing quotient (by unfold q; rw [QuotientGroup.ker_mk']; rfl)
  refine ⟨fun connected => ?_,fun connected => problem_12_3_109_a N⟩
  obtain ⟨sectionMap,right⟩ := quotient.surjective.hasRightInverse
  have regular : Continuous sectionMap := inducing.continuous_iff.mpr
    (show Continuous (q ∘ sectionMap) by rw [right.comp_eq_id]; exact continuous_id)
  have dense : DenseRange sectionMap := by
    intro x
    rw [inducing.closure_eq_preimage_closure_image]
    exact subset_closure ⟨_,mem_range_self (q x),right _⟩
  haveI := dense.preconnectedSpace regular
  exact ⟨⟨1⟩⟩
abbrev ConnectednessReflectedByUnitClosureQuotient := @problem_12_3_109_c -- 286:54-58

end Wilansky.TopologyForAnalysis.Chapter12
