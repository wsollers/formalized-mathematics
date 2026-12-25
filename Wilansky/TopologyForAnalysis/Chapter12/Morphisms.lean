import Wilansky.TopologyForAnalysis.Chapter12.GroupUniformities
import Wilansky.TopologyForAnalysis.Chapter12.Products
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.UniformSpace.Cauchy

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace
open scoped Uniformity Pointwise

variable {G H : Type*} [Group G] [Group H]

abbrev p278_l30 (f : G →* H) := f.ker
abbrev HomomorphismKernel := @p278_l30 -- 278:30-31 =MonoidHom.ker
theorem problem_12_2_7 (f : G →* H) : Function.Injective f ↔ f.ker = ⊥ :=
  f.ker_eq_bot_iff.symm
abbrev TrivialKernelCharacterizesInjections := @problem_12_2_7 -- 278:30-32 MonoidHom.ker_eq_bot_iff

variable [TopologicalSpace H] [IsTopologicalGroup H]

theorem problem_12_2_110 [T2Space H] :
    IsClosed {f : G → H | ∀ a b, f (a*b) = f a * f b} := by
  simp only [setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
abbrev HomomorphismsClosedUnderPointwiseLimits := @problem_12_2_110 -- 279:20-24

variable [TopologicalSpace G] [IsTopologicalGroup G] {f : G →* H}

theorem theorem_12_2_1 {a : G} (atPoint : ContinuousAt f a) : Continuous f := by
  apply continuous_of_continuousAt_one
  have shift : Tendsto (a * ·) (𝓝 1) (𝓝 a) := (map_mul_left_nhds_one a).le
  have translated := (atPoint.tendsto.comp shift).const_mul (f a)⁻¹
  rw [inv_mul_cancel] at translated
  rw [ContinuousAt,map_one]
  exact translated.congr fun x => by simp [Function.comp_def]
abbrev ContinuityAtAnyPointSuffices := @theorem_12_2_1 -- 271:40-50 continuous_of_continuousAt_one

theorem lemma_12_2_1 (images : ∀ U ∈ 𝓝 (1 : G), f '' U ∈ 𝓝 (1 : H)) : IsOpenMap f := by
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  intro U near
  exact mem_of_superset (images _ (mem_map.mp near)) (image_preimage_subset _ _)
abbrev OpenHomomorphismTestAtUnit := @lemma_12_2_1 -- 271:51-272:11 IsTopologicalGroup.isOpenMap_iff_nhds_one

theorem lemma_12_2_2 (g : G → H) :
    @UniformContinuous G H (LeftStructure G) (LeftStructure H) g ↔
      ∀ U ∈ 𝓝 (1 : H), ∃ V ∈ 𝓝 (1 : G), ∀ x, g '' LeftTranslate x V ⊆ LeftTranslate (g x) U := by
  unfold UniformContinuous
  rw [theorem_12_1_1.1.tendsto_iff theorem_12_1_1.1]
  refine forall_congr' fun U => imp_congr_right fun _ => exists_congr fun V =>
    and_congr_right fun _ => ?_
  simp only [← p262_l17,subset_def,mem_preimage,Prod.forall]
  constructor
  · intro control
    rintro x _ ⟨y,close,rfl⟩
    exact control x y close
  intro images x y close
  exact images x (g y) ⟨y,close,rfl⟩
abbrev UniformityByCommonTranslateControl := @lemma_12_2_2 -- 272:16-32

theorem theorem_12_2_2 (regular : Continuous f) :
    @UniformContinuous G H (LeftStructure G) (LeftStructure H) f := by
  apply (lemma_12_2_2 f).mpr
  intro U near
  refine ⟨f ⁻¹' U,regular.continuousAt.preimage_mem_nhds (by simpa),?_⟩
  rintro x _ ⟨_,⟨v,member,rfl⟩,rfl⟩
  exact ⟨f v,member,(map_mul f x v).symm⟩
abbrev LeftUniformContinuityOfHomomorphisms := @theorem_12_2_2 -- 272:33-40
theorem p272_l41_right (regular : Continuous f) :
    @UniformContinuous G H (RightStructure G) (RightStructure H) f := by
  apply (problem_12_1_18_a.tendsto_iff problem_12_1_18_a).mpr
  intro U near
  refine ⟨f ⁻¹' U,regular.continuousAt.preimage_mem_nhds (by simpa),?_⟩
  rintro ⟨x,y⟩ (hit : f (y*x⁻¹) ∈ U)
  exact show f y * (f x)⁻¹ ∈ U by simpa using hit
abbrev RightUniformContinuityOfHomomorphisms := @p272_l41_right -- 272:40-41
theorem p272_l41_both (regular : Continuous f) :
    @UniformContinuous G H (BilateralStructure G) (BilateralStructure H) f :=
  Filter.Tendsto.inf (theorem_12_2_2 regular) (p272_l41_right regular)
abbrev TwoSidedUniformContinuityOfHomomorphisms := @p272_l41_both -- 272:40-41
theorem p272_l42 :
    @UniformContinuous G G (LeftStructure G) (RightStructure G) id ↔
      𝓤[LeftStructure G] ≤ 𝓤[RightStructure G] := by
  change Tendsto id _ _ ↔ _
  exact tendsto_id'
abbrev ChangingSidesRequiresUniformityComparison := @p272_l42 -- 272:41-45

theorem problem_12_2_111 (g : G →* H) : Dense (g.ker : Set G) ↔
    ∀ U ∈ 𝓝 (1 : G), g '' U = range g := by
  constructor
  · intro dense U near
    apply Subset.antisymm (image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    have shifted : (x * ·) ⁻¹' U ∈ 𝓝 x⁻¹ :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa)
    obtain ⟨k,hit,member⟩ := mem_closure_iff_nhds.mp (dense x⁻¹) _ shifted
    exact ⟨x*k,hit,by rw [map_mul,show g k = 1 from member,mul_one]⟩
  intro full x
  apply mem_closure_iff_nhds.mpr
  intro U near
  have shifted : (x * ·) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨k,hit,equal⟩ := (full _ shifted).ge (mem_range_self (f := g) x⁻¹)
  exact ⟨x*k,hit,show g (x*k) = 1 by simp [equal]⟩
abbrev DenseKernelByLocalImages := @problem_12_2_111 -- 279:25-26

def AlmostOpenAtUnit (f : G →* H) :=
  ∀ U ∈ 𝓝 (1 : G), closure (f '' U) ∈ 𝓝 (1 : H)

private theorem imageDivImage {V U : Set G} (small : ∀ x ∈ V, ∀ y ∈ V, x / y ∈ U)
    {x y : H} (first : x ∈ f '' V) (second : y ∈ f '' V) : x / y ∈ f '' U := by
  obtain ⟨a,ha,rfl⟩ := first
  obtain ⟨b,hb,rfl⟩ := second
  exact ⟨_,small a ha b hb,map_div f a b⟩

private theorem smallDifferences {U : Set G} (near : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ V, ∀ y ∈ V, x / y ∈ U := by
  obtain ⟨W,valid,small⟩ := exists_nhds_one_split near
  refine ⟨W ∩ Inv.inv ⁻¹' W,inter_mem valid
    (continuous_inv.continuousAt.preimage_mem_nhds (by simpa)),?_⟩
  exact fun x hx y hy => by rw [div_eq_mul_inv]; exact small x hx.1 _ hy.2

theorem problem_12_2_112 (large : ∀ U ∈ 𝓝 (1 : G), (interior (closure (f '' U))).Nonempty) :
    AlmostOpenAtUnit f := by
  intro U near
  obtain ⟨V,valid,small⟩ := smallDifferences near
  obtain ⟨y,inside⟩ := large _ valid
  have shifted : (· * y) ⁻¹' closure (f '' V) ∈ 𝓝 (1 : H) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp inside)
  refine mem_of_superset shifted fun x hit => ?_
  have pair : (x*y,y) ∈ closure ((f '' V) ×ˢ (f '' V)) := by
    rw [closure_prod_eq]
    exact ⟨hit,interior_subset inside⟩
  have inclusion : (f '' V) ×ˢ (f '' V) ⊆
      (fun p : H × H => p.1 / p.2) ⁻¹' (f '' U) :=
    fun _ h => imageDivImage (fun a ha b hb => by simpa [div_eq_mul_inv] using small a ha b hb) h.1 h.2
  have division : Continuous (fun p : H × H => p.1 / p.2) := continuous_div'
  have result : x*y/y ∈ closure (f '' U) :=
    division.closure_preimage_subset _ (closure_mono inclusion pair)
  simpa using result
abbrev SomewhereDenseImagesGiveAlmostOpenness := @problem_12_2_112 -- 279:27-33

theorem problem_12_2_113_a (large : ∀ S : Set G, (interior S).Nonempty →
    (interior (f '' S)).Nonempty) : IsOpenMap f := by
  apply lemma_12_2_1
  intro U near
  obtain ⟨V,valid,small⟩ := smallDifferences near
  obtain ⟨y,inside⟩ := large V ⟨1,mem_interior_iff_mem_nhds.mpr valid⟩
  have shifted : (· * y) ⁻¹' (f '' V) ∈ 𝓝 (1 : H) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp inside)
  refine mem_of_superset shifted fun x hit => ?_
  simpa using imageDivImage (f := f) (V := V) (U := U)
    (fun a ha b hb => by simpa [div_eq_mul_inv] using small a ha b hb)
    (show x*y ∈ f '' V from hit) (interior_subset inside)
abbrev InteriorPreservingImagesForceOpenness := @problem_12_2_113_a -- 279:34-37
theorem problem_12_2_113_b (large : ∀ S : Set H, (interior S).Nonempty →
    (interior (f ⁻¹' S)).Nonempty) : Continuous f := by
  apply continuous_of_tendsto_nhds_one
  apply tendsto_def.mpr
  intro U near
  obtain ⟨V,valid,small⟩ := smallDifferences near
  obtain ⟨y,inside⟩ := large V ⟨1,mem_interior_iff_mem_nhds.mpr valid⟩
  have member : y ∈ f ⁻¹' V := interior_subset inside
  have shifted : (· * y) ⁻¹' (f ⁻¹' V) ∈ 𝓝 (1 : G) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp inside)
  exact mem_of_superset shifted fun x hit => by
    change f x ∈ U
    simpa using small (f (x*y)) hit (f y) member
abbrev InteriorPreservingPreimagesForceContinuity := @problem_12_2_113_b -- 279:38-41

theorem problem_12_2_116 [LocallyCompactSpace G] [T2Space H] (continuous : Continuous f)
    (_onto : Function.Surjective f) (almost : AlmostOpenAtUnit f) : IsOpenMap f := by
  apply lemma_12_2_1
  intro U near
  obtain ⟨K,contained,inside,compact⟩ := local_compact_nhds near
  have imageNear := almost K contained
  rw [(compact.image continuous).isClosed.closure_eq] at imageNear
  exact mem_of_superset imageNear (image_mono inside)
abbrev UpgradeAlmostOpenUsingCompactNeighborhoods := @problem_12_2_116 -- 279:50-54
theorem problem_12_2_117_a [LocallyCompactSpace G] [SeparableSpace G] [T2Space H]
    [BaireSpace H] (regular : Continuous f) (onto : Function.Surjective f) : IsOpenMap f :=
  f.isOpenMap_of_sigmaCompact onto regular
abbrev LocallyCompactSeparableOpenMapping := @problem_12_2_117_a -- 279:55-58 MonoidHom.isOpenMap_of_sigmaCompact
theorem problem_12_2_117_b [LocallyCompactSpace G] [SeparableSpace G] [T2Space H]
    [BaireSpace H] (regular : Continuous f) (bijective : Function.Bijective f) : IsHomeomorph f :=
  ⟨regular,problem_12_2_117_a regular bijective.2,bijective⟩
abbrev LocallyCompactBaireInverseTheorem := @problem_12_2_117_b -- 279:59-61

end Wilansky.TopologyForAnalysis.Chapter12
