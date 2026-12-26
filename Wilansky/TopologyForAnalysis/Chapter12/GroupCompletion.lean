import Wilansky.TopologyForAnalysis.Chapter12.CompleteQuotients
import Wilansky.TopologyForAnalysis.Chapter12.CauchyProducts
import Wilansky.TopologyForAnalysis.Chapter11.Completion

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology UniformSpace
open scoped Pointwise
universe u v

variable {G : Type u} [Group G] [topology : TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem inducedRight {f : G →* H} (induced : IsInducing f) :
    @IsUniformInducing G H (RightStructure G) (RightStructure H) f := by
  refine @IsUniformInducing.mk G H (RightStructure G) (RightStructure H) f ?_
  change Filter.comap (Prod.map f f) (Filter.comap (fun p : H × H => p.2*p.1⁻¹) (𝓝 1)) =
    Filter.comap (fun p : G × G => p.2*p.1⁻¹) (𝓝 1)
  rw [IsTopologicalGroup.isInducing_iff_nhds_one.mp induced,Filter.comap_comap,Filter.comap_comap]
  simp [Function.comp_def]

theorem p276_l30 {f : G →* H} (induced : IsInducing f) :
    (BilateralStructure H).comap f = BilateralStructure G := by
  rw [BilateralStructure,p262_l54,UniformSpace.comap_inf,
    @IsUniformInducing.comap_uniformSpace G H (LeftStructure G) (LeftStructure H) f
      (inducedLeft (f := f) induced),
    @IsUniformInducing.comap_uniformSpace G H (RightStructure G) (RightStructure H) f
      (inducedRight (f := f) induced)]
  rfl
abbrev BilateralUniformityRestrictsToSubgroups := @p276_l30 -- 276:30-32

theorem p276_l27 {f : G →* H} (induced : IsInducing f)
    (complete : @CompleteSpace H (LeftStructure H)) : SidesCauchyEquivalent G := by
  intro F
  rw [← @IsUniformInducing.cauchy_map_iff G H (LeftStructure G) (LeftStructure H) f
      (inducedLeft (f := f) induced) F,
    ← @IsUniformInducing.cauchy_map_iff G H (RightStructure G) (RightStructure H) f
      (inducedRight (f := f) induced) F]
  exact (problem_12_2_5.mp complete).2 _
abbrev LeftCompleteAmbientForcesCauchyEquivalence := @p276_l27 -- 276:25-33

private theorem recoverUniformity {Y : Type v} {u₁ u₂ : UniformSpace Y} {e : G → Y}
    (dense : @DenseRange Y u₁.toTopologicalSpace G e)
    (compatible : u₁.toTopologicalSpace = u₂.toTopologicalSpace)
    (same : u₁.comap e = u₂.comap e) : u₁ = u₂ := by
  refine Chapter11.problem_11_5_203_b (u := u₁) (v := u₂) (D := range e)
    (fun y => dense y) compatible ?_
  choose sectionMap identifies using fun y : range e => y.property
  have factor : (Subtype.val : range e → Y) = e ∘ sectionMap :=
    funext fun y => (identifies y).symm
  rw [factor,UniformSpace.comap_comap,UniformSpace.comap_comap,same]

theorem theorem_12_2_4 [T2Space G] :
    ∃ (Y : Type u) (_ : Group Y) (t : TopologicalSpace Y) (_ : @IsTopologicalGroup Y t _)
      (e : G →* Y), T2Space Y ∧ @CompleteSpace Y (BilateralStructure Y) ∧
        IsEmbedding e ∧ DenseRange e := by
  let uG := BilateralStructure G
  have same : uG.toTopologicalSpace = topology := p262_l55
  have separated : @T0Space G uG.toTopologicalSpace := by rw [same]; infer_instance
  letI : UniformSpace G := uG
  let Y := Completion G
  let e : G → Y := (↑)
  have dense : DenseRange e := Completion.denseRange_coe
  have uniform : IsUniformInducing e := Completion.isUniformInducing_coe G
  have denseMap : IsDenseInducing e := by
    rw [← same]
    exact Completion.isDenseInducing_coe
  have traced (y : Y) : @Cauchy G uG (Filter.comap e (𝓝 y)) := by
    haveI := denseMap.comap_nhds_neBot y
    exact uniform.cauchy_map_iff.mp (cauchy_nhds.mono' (by infer_instance) map_comap_le)
  let multiply (p : G × G) := e (p.1*p.2)
  let invert (x : G) := e (x⁻¹)
  have productLimits (q : Y × Y) :
      ∃ z, Tendsto multiply (Filter.comap (Prod.map e e) (𝓝 q)) (𝓝 z) := by
    have small := lemma_12_2_4_both (traced q.1) (traced q.2)
    have image := small.map uniform.uniformContinuous
    unfold productFilter at image
    rw [map_map] at image
    rw [nhds_prod_eq,comap_prodMap_prod]
    exact CompleteSpace.complete image
  have inverseLimits (y : Y) : ∃ z, Tendsto invert (Filter.comap e (𝓝 y)) (𝓝 z) := by
    have image := (lemma_12_2_3_c (traced y)).map uniform.uniformContinuous
    rw [map_map] at image
    exact CompleteSpace.complete image
  let pairs := denseMap.prodMap denseMap
  let operation := pairs.extend multiply
  let inversion := denseMap.extend invert
  have continuousProduct : Continuous operation := pairs.continuous_extend productLimits
  have continuousInverse : Continuous inversion := denseMap.continuous_extend inverseLimits
  have products (x y : G) : operation (e x,e y) = e (x*y) :=
    pairs.extend_eq' productLimits (x,y)
  have inverses (x : G) : inversion (e x) = e x⁻¹ := denseMap.extend_eq' inverseLimits x
  letI : Group Y := {
    one := e 1
    mul := fun x y => operation (x,y)
    inv := inversion
    one_mul := isClosed_property dense
      (isClosed_eq (continuousProduct.comp (continuous_const.prodMk continuous_id)) continuous_id)
      (fun x => by change operation (e 1,e x) = e x; rw [products,one_mul])
    mul_one := isClosed_property dense
      (isClosed_eq (continuousProduct.comp (continuous_id.prodMk continuous_const)) continuous_id)
      (fun x => by change operation (e x,e 1) = e x; rw [products,mul_one])
    inv_mul_cancel := isClosed_property dense
      (isClosed_eq (continuousProduct.comp (continuousInverse.prodMk continuous_id)) continuous_const)
      (fun x => by change operation (inversion (e x),e x) = e 1; rw [inverses,products,inv_mul_cancel])
    mul_assoc := isClosed_property3 dense
      (isClosed_eq
        (continuousProduct.comp ((continuousProduct.comp
          (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))
        (continuousProduct.comp (continuous_fst.prodMk (continuousProduct.comp continuous_snd))))
      (fun x y z => by
        change operation (operation (e x,e y),e z) = operation (e x,operation (e y,e z))
        simp only [products,mul_assoc]) }
  haveI : IsTopologicalGroup Y :=
    { continuous_mul := continuousProduct, continuous_inv := continuousInverse }
  let inclusion : G →* Y := ⟨⟨e,rfl⟩,fun x y => (products x y).symm⟩
  have embedding : @IsEmbedding G Y topology _ e := by
    rw [← same]
    exact (Completion.isUniformEmbedding_coe G).isEmbedding
  have agrees : (inferInstance : UniformSpace Y) = BilateralStructure Y :=
    recoverUniformity dense p262_l55.symm
      (uniform.comap_uniformSpace.trans (p276_l30 (f := inclusion) embedding.isInducing).symm)
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inclusion,inferInstance,
    by rw [← agrees]; infer_instance,embedding,dense⟩
abbrev SeparatedBilateralGroupCompletion := @theorem_12_2_4 -- 277:28-59 IsDenseInducing.continuous_extend

end Wilansky.TopologyForAnalysis.Chapter12
