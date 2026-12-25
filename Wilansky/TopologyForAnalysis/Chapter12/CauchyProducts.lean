import Wilansky.TopologyForAnalysis.Chapter12.SidedCompleteness
import Wilansky.TopologyForAnalysis.Chapter12.Displacement
import Wilansky.TopologyForAnalysis.Chapter11.Initial

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter
open scoped Uniformity Pointwise

theorem lemma_12_2_5 {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y] [RegularSpace Y]
    {D : Set T} (dense : Dense D) (f : T → Y)
    (regular : ∀ t, ContinuousOn f (insert t D)) : Continuous f := by
  have localTest (x : T) {V : Set Y} (near : V ∈ 𝓝 (f x)) :
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ D → f y ∈ V := by
    have test := (regular x x (mem_insert _ _)).mono (subset_insert x D)
    obtain ⟨U,opened,inside⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (test.preimage_mem_nhdsWithin near)
    exact ⟨U,opened,fun y hy member => inside ⟨hy,member⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (closed_nhds_basis (f x)).tendsto_right_iff.mpr
  rintro V ⟨near,closed⟩
  obtain ⟨U,valid,inside⟩ := localTest x near
  filter_upwards [interior_mem_nhds.mpr valid] with y member
  apply closed.closure_eq.subset
  apply mem_closure_iff_nhds.mpr
  intro W nearY
  obtain ⟨A,contains,test⟩ := localTest y nearY
  obtain ⟨z,⟨inU,inA⟩,inD⟩ := mem_closure_iff_nhds.mp (dense y) _
    (inter_mem (mem_interior_iff_mem_nhds.mp member) contains)
  exact ⟨f z,test z inA inD,inside z inU inD⟩
abbrev DenseRestrictionWithOneExtraPoint := @lemma_12_2_5 -- 276:59-277:24

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem tripleSmall {U : Set G} (near : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : G), ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a*b*c ∈ U := by
  obtain ⟨W,valid,pairs⟩ := exists_nhds_one_split near
  obtain ⟨V,small,closer⟩ := exists_nhds_one_split valid
  exact ⟨V ∩ W,inter_mem small valid,fun a ha b hb c hc =>
    pairs _ (closer _ ha.1 _ hb.1) _ hc.2⟩

def productFilter (F L : Filter G) := map (fun p : G × G => p.1*p.2) (F ×ˢ L)
theorem lemma_12_2_4_left {F L : Filter G} (first : @Cauchy G (LeftStructure G) F)
    (second : @Cauchy G (LeftStructure G) L) :
    @Cauchy G (LeftStructure G) (productFilter F L) := by
  letI := LeftStructure G
  haveI := first.1
  haveI := second.1
  refine theorem_12_1_1.1.cauchy_iff.mpr ⟨by unfold productFilter; infer_instance,?_⟩
  intro U near
  obtain ⟨V,valid,triple⟩ := tripleSmall near
  obtain ⟨B,inside,closeB⟩ := (theorem_12_1_1.1.cauchy_iff.mp second).2 V valid
  obtain ⟨b,member⟩ := Filter.nonempty_of_mem inside
  have shifted : (fun x => b⁻¹*x*b) ⁻¹' V ∈ 𝓝 (1 : G) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa)
  obtain ⟨A,hit,closeA⟩ := (theorem_12_1_1.1.cauchy_iff.mp first).2 _ shifted
  refine ⟨A*B,mem_map.mpr (mem_of_superset (prod_mem_prod hit inside)
    (fun _ both => mul_mem_mul both.1 both.2)),?_⟩
  rintro _ ⟨a,ha,c,hc,rfl⟩ _ ⟨d,hd,e,he,rfl⟩
  change (a*c)⁻¹*(d*e) ∈ U
  rw [show (a*c)⁻¹*(d*e) = c⁻¹*b*(b⁻¹*(a⁻¹*d)*b)*(b⁻¹*e) by group]
  exact triple _ (closeB _ hc _ member) _ (closeA _ ha _ hd) _ (closeB _ member _ he)
abbrev LeftCauchyFilterProduct := @lemma_12_2_4_left -- 276:38-58

private theorem inverseProduct (F L : Filter G) :
    map Inv.inv (productFilter F L) = productFilter (map Inv.inv L) (map Inv.inv F) := by
  unfold productFilter
  rw [map_map,prod_map_map_eq,map_map,Filter.prod_comm (f := F) (g := L)]
  simp [map_map,Function.comp_def]

theorem lemma_12_2_4_right {F L : Filter G} (first : @Cauchy G (RightStructure G) F)
    (second : @Cauchy G (RightStructure G) L) :
    @Cauchy G (RightStructure G) (productFilter F L) := by
  have small := lemma_12_2_4_left
    (@Cauchy.map G G (RightStructure G) (LeftStructure G) L Inv.inv second problem_12_2_105_a)
    (@Cauchy.map G G (RightStructure G) (LeftStructure G) F Inv.inv first problem_12_2_105_a)
  rw [← inverseProduct] at small
  have mapped := (lemma_12_2_3_a _).mp small
  rwa [map_map,show (Inv.inv : G → G) ∘ Inv.inv = id from funext inv_inv,map_id] at mapped
abbrev RightCauchyFilterProduct := @lemma_12_2_4_right -- 276:41-45
theorem lemma_12_2_4_both {F L : Filter G} (first : @Cauchy G (BilateralStructure G) F)
    (second : @Cauchy G (BilateralStructure G) L) :
    @Cauchy G (BilateralStructure G) (productFilter F L) := by
  rw [lemma_12_2_3_b] at first second ⊢
  rw [inverseProduct]
  exact ⟨lemma_12_2_4_left first.1 second.1,lemma_12_2_4_left second.2 first.2⟩
abbrev BilateralCauchyFilterProduct := @lemma_12_2_4_both -- 276:41-45

theorem problem_12_2_201 {u x : ℕ → G}
    (small : @Cauchy G (BilateralStructure G) (map u atTop)) (limit : Tendsto x atTop (𝓝 1)) :
    Tendsto (fun n => u n * x n * (u n)⁻¹) atTop (𝓝 1) := by
  letI := RightStructure G
  have right := (cauchy_inf_uniformSpace.mp small).2
  apply tendsto_def.mpr
  intro U near
  obtain ⟨V,valid,triple⟩ := tripleSmall near
  obtain ⟨A,inside,close⟩ := (problem_12_1_18_a.cauchy_iff.mp right).2 V valid
  obtain ⟨k,member⟩ := (show ∀ᶠ n in atTop, u n ∈ A from inside).exists
  have shifted : Tendsto (fun n => u k*x n*(u k)⁻¹) atTop (𝓝 1) := by
    simpa using ((limit.const_mul (u k)).mul_const (u k)⁻¹)
  change ∀ᶠ n in atTop, u n * x n * (u n)⁻¹ ∈ U
  filter_upwards [mem_map.mp inside,shifted.eventually_mem valid] with n hn smallX
  rw [show u n*x n*(u n)⁻¹ =
    u n*(u k)⁻¹*(u k*x n*(u k)⁻¹)*(u k*(u n)⁻¹) by group]
  exact triple _ (close _ member _ hn) _ smallX _ (close _ hn _ member)
abbrev MovingConjugationAlongBilateralCauchySequence := @problem_12_2_201 -- 281:14-19

abbrev IntervalMaps := C(unitInterval,unitInterval)
theorem problem_12_2_103 :
    IsClosed (range (fun f : IntervalGroup => (asMap f,asMap f⁻¹))) := by
  have equations : range (fun f : IntervalGroup => (asMap f,asMap f⁻¹)) =
      {p : IntervalMaps × IntervalMaps | ∀ x, p.1 (p.2 x) = x ∧ p.2 (p.1 x) = x} := by
    ext ⟨f,g⟩
    constructor
    · rintro ⟨a,equal⟩
      rw [← equal]
      simp [asMap]
    intro cancellation
    let e : IntervalGroup := {
      toFun := f
      invFun := g
      left_inv := fun x => (cancellation x).2
      right_inv := fun x => (cancellation x).1
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
    exact ⟨e,rfl⟩
  rw [equations]
  simp only [setOf_forall,setOf_and]
  exact isClosed_iInter fun x =>
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
abbrev IntervalHomeomorphismsClosedInverseGraph := problem_12_2_103 -- 278:41-45
open UniformSpace in
theorem problem_12_2_104 :
    @CompleteSpace IntervalGroup
      (UniformSpace.comap asMap inferInstance ⊓
        UniformSpace.comap (fun f : IntervalGroup => asMap f⁻¹) inferInstance) := by
  letI : UniformSpace IntervalGroup := UniformSpace.comap asMap inferInstance ⊓
    UniformSpace.comap (fun f : IntervalGroup => asMap f⁻¹) inferInstance
  have inducing : IsUniformInducing (fun f : IntervalGroup => (asMap f,asMap f⁻¹)) := by
    constructor
    rw [uniformity_prod,Filter.comap_inf,Filter.comap_comap,Filter.comap_comap]
    rfl
  exact (completeSpace_iff_isComplete_range inducing).mpr problem_12_2_103.isComplete
abbrev SimultaneousUniformCompletenessOfMapsAndInverses := problem_12_2_104 -- 278:46-47

end Wilansky.TopologyForAnalysis.Chapter12
