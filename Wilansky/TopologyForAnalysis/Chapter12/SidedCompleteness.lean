import Wilansky.TopologyForAnalysis.Chapter12.Morphisms

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology
open scoped Uniformity
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem problem_12_2_105_a :
    @UniformContinuous G G (RightStructure G) (LeftStructure G) Inv.inv := by
  apply (problem_12_1_18_a.tendsto_iff theorem_12_1_1.1).mpr
  intro U near
  refine ⟨Inv.inv ⁻¹' U,continuous_inv.continuousAt.preimage_mem_nhds (by simpa),?_⟩
  rintro ⟨x,y⟩ (hit : (y*x⁻¹)⁻¹ ∈ U)
  exact show (x⁻¹)⁻¹*y⁻¹ ∈ U by simpa using hit
abbrev InversionRightToLeftUniform := @problem_12_2_105_a -- 278:48-50
theorem problem_12_2_105_b :
    @UniformContinuous G G (LeftStructure G) (RightStructure G) Inv.inv := by
  apply (theorem_12_1_1.1.tendsto_iff problem_12_1_18_a).mpr
  intro U near
  refine ⟨Inv.inv ⁻¹' U,continuous_inv.continuousAt.preimage_mem_nhds (by simpa),?_⟩
  rintro ⟨x,y⟩ (hit : (x⁻¹*y)⁻¹ ∈ U)
  exact show y⁻¹*(x⁻¹)⁻¹ ∈ U by simpa using hit
abbrev InversionLeftToRightUniform := @problem_12_2_105_b -- 278:50-51
theorem problem_12_2_105_c :
    @UniformContinuous G G (BilateralStructure G) (BilateralStructure G) Inv.inv := by
  exact tendsto_inf.mpr ⟨tendsto_inf_right problem_12_2_105_a,
    tendsto_inf_left problem_12_2_105_b⟩
abbrev InversionTwoSidedUniform := @problem_12_2_105_c -- 278:50-51
theorem problem_12_2_105_d :
    @UniformContinuous G G (LeftStructure G) (LeftStructure G) Inv.inv ↔
      LeftStructure G = RightStructure G := by
  constructor
  · intro regular
    have comparison : 𝓤[LeftStructure G] ≤ 𝓤[RightStructure G] := by
      apply p272_l42.mp
      simpa [Function.comp_def] using (problem_12_2_105_b (G := G)).comp regular
    have reverse : 𝓤[RightStructure G] ≤ 𝓤[LeftStructure G] := by
      have mapped := regular.comp (problem_12_2_105_a (G := G))
      have trivial : @UniformContinuous G G (RightStructure G) (LeftStructure G) id := by
        simpa [Function.comp_def] using mapped
      exact tendsto_id'.mp trivial
    exact UniformSpace.ext (le_antisymm comparison reverse)
  intro equal
  have exchange := problem_12_2_105_b (G := G)
  rwa [← equal] at exchange
abbrev LeftUniformInversionIffEqualSides := @problem_12_2_105_d -- 278:51-53

private theorem twice (F : Filter G) : map Inv.inv (map Inv.inv F) = F := by
  simp [map_map,Function.comp_def]

theorem lemma_12_2_3_a (F : Filter G) :
    @Cauchy G (LeftStructure G) F ↔ @Cauchy G (RightStructure G) (map Inv.inv F) :=
  ⟨fun small => small.map problem_12_2_105_b,fun small => by
    simpa only [twice] using small.map problem_12_2_105_a⟩
abbrev LeftCauchyIffInverseRightCauchy := @lemma_12_2_3_a -- 274:50-54
theorem lemma_12_2_3_b (F : Filter G) :
    @Cauchy G (BilateralStructure G) F ↔ @Cauchy G (LeftStructure G) F ∧
      @Cauchy G (LeftStructure G) (map Inv.inv F) := by
  rw [BilateralStructure,p262_l54,cauchy_inf_uniformSpace,lemma_12_2_3_a (map Inv.inv F),twice]
abbrev TwoSidedCauchyByTwoLeftTests := @lemma_12_2_3_b -- 274:55-56 cauchy_inf_uniformSpace
theorem lemma_12_2_3_c {F : Filter G} (small : @Cauchy G (BilateralStructure G) F) :
    @Cauchy G (BilateralStructure G) (map Inv.inv F) := small.map problem_12_2_105_c
abbrev TwoSidedCauchyStableUnderInversion := @lemma_12_2_3_c -- 274:57-58
theorem lemma_12_2_3_nets {ι : Type*} (F : Filter ι) (x : ι → G) :
    (@Cauchy G (LeftStructure G) (map x F) ↔ @Cauchy G (RightStructure G) (map (fun i => (x i)⁻¹) F)) ∧
    (@Cauchy G (BilateralStructure G) (map x F) ↔ @Cauchy G (LeftStructure G) (map x F) ∧
      @Cauchy G (LeftStructure G) (map (fun i => (x i)⁻¹) F)) ∧
    (@Cauchy G (BilateralStructure G) (map x F) →
      @Cauchy G (BilateralStructure G) (map (fun i => (x i)⁻¹) F)) := by
  simpa only [map_map,Function.comp_def] using And.intro (lemma_12_2_3_a (map x F))
    (And.intro (lemma_12_2_3_b (map x F)) (lemma_12_2_3_c (F := map x F)))
abbrev NetCauchyTestsByInversion := @lemma_12_2_3_nets -- 274:59-275:12

def SidesCauchyEquivalent (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  ∀ F : Filter G, @Cauchy G (LeftStructure G) F ↔ @Cauchy G (RightStructure G) F

theorem problem_12_2_2 : SidesCauchyEquivalent G ↔
    ∀ F : Filter G, @Cauchy G (LeftStructure G) F → @Cauchy G (LeftStructure G) (map Inv.inv F) := by
  refine ⟨fun same F small => (same _).mpr ((lemma_12_2_3_a F).mp small),fun stable F => ?_⟩
  have exchange : @Cauchy G (RightStructure G) F ↔ @Cauchy G (LeftStructure G) (map Inv.inv F) :=
    by simpa only [twice] using (lemma_12_2_3_a (map Inv.inv F)).symm
  rw [exchange]
  exact ⟨stable F,fun small => by simpa only [twice] using stable _ small⟩
abbrev CauchyEquivalenceByInversion := @problem_12_2_2 -- 278:19-20

private theorem exchangeComplete {u v : UniformSpace G}
    (source : u.toTopologicalSpace = ‹TopologicalSpace G›)
    (target : v.toTopologicalSpace = ‹TopologicalSpace G›)
    (invert : @UniformContinuous G G v u Inv.inv) (complete : @CompleteSpace G u) :
    @CompleteSpace G v := by
  constructor
  intro F small
  obtain ⟨x,limit⟩ := complete.complete (small.map invert)
  rw [source] at limit
  refine ⟨x⁻¹,?_⟩
  rw [target,← twice F]
  exact (map_mono limit).trans (continuous_inv.tendsto x)

theorem problem_12_2_3 : @CompleteSpace G (LeftStructure G) ↔ @CompleteSpace G (RightStructure G) :=
  ⟨exchangeComplete rfl rfl problem_12_2_105_a,exchangeComplete rfl rfl problem_12_2_105_b⟩
abbrev LeftCompleteIffRightComplete := @problem_12_2_3 -- 278:21-23
theorem problem_12_2_4 (complete : @CompleteSpace G (LeftStructure G)) :
    @CompleteSpace G (BilateralStructure G) := by
  constructor
  intro F small
  rw [p262_l55]
  exact complete.complete ((lemma_12_2_3_b F).mp small).1
abbrev LeftCompletenessImpliesTwoSided := @problem_12_2_4 -- 278:24-25
theorem problem_12_2_5 : @CompleteSpace G (LeftStructure G) ↔
    @CompleteSpace G (BilateralStructure G) ∧ SidesCauchyEquivalent G := by
  constructor
  · intro complete
    refine ⟨problem_12_2_4 complete,problem_12_2_2.mpr fun F small => ?_⟩
    obtain ⟨x,limit⟩ := complete.complete small
    exact cauchy_nhds.mono' (small.1.map _) ((map_mono limit).trans (continuous_inv.tendsto x))
  rintro ⟨complete,same⟩
  constructor
  intro F small
  have both := complete.complete ((lemma_12_2_3_b F).mpr ⟨small,problem_12_2_2.mp same F small⟩)
  rwa [p262_l55] at both
abbrev LeftCompletenessByTwoSidedAndCauchyEquivalence := @problem_12_2_5 -- 278:26-28
theorem problem_12_1_208 (precompact : @TotallyBounded G (LeftStructure G) univ) :
    @TotallyBounded G (RightStructure G) univ := by
  have image := precompact.image problem_12_2_105_b
  rwa [image_univ, inv_surjective.range_eq] at image
abbrev PrecompactnessExchangesSides := @problem_12_1_208 -- 271:34-35 TotallyBounded.image

end Wilansky.TopologyForAnalysis.Chapter12
