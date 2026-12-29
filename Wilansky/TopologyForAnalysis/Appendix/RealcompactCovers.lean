import Wilansky.TopologyForAnalysis.Chapter08.ZeroFamilies
import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Wilansky.TopologyForAnalysis.Chapter11.Gauges
import Wilansky.TopologyForAnalysis.Chapter11.Sizes
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.ShrinkingLemma

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter08 Chapter10 Chapter11
open scoped Uniformity

-- For an ultrafilter, countable intersection implies countable completeness:
-- otherwise add the complement of the intersection to the family.
def NonmeasurableSize (X : Type*) : Prop :=
  ∀ u : Ultrafilter X, (∀ A : ℕ → Set X, (∀ n, A n ∈ u) → ∃ i, ∀ n, i ∈ A n) →
    ∃ i, {i} ∈ u

private def MeetsZeroFamilies {X : Type*} [TopologicalSpace X] (u : Ultrafilter X) : Prop :=
  ∀ f : Finset ℕ → C(X,ℝ), (∀ s, {x | f s x = 0} ∈ u) → ∃ x, ∀ s, f s x = 0

variable {X : Type*} [TopologicalSpace X] {u : Ultrafilter X}

private theorem finitePointFilter [T35Space X] (z : Upsilon X) :
    ∃ v : Ultrafilter X, Tendsto upsilonMap (v : Filter X) (𝓝 z) ∧ MeetsZeroFamilies v := by
  haveI : (comap upsilonMap (𝓝 z)).NeBot := comap_neBot fun S near => by
    obtain ⟨_,hit,x,rfl⟩ := mem_closure_iff_nhds.mp (upsilonDense z) _ near
    exact ⟨x,hit⟩
  obtain ⟨v,finer⟩ := Ultrafilter.exists_le (comap upsilonMap (𝓝 z))
  have limit : Tendsto upsilonMap (v : Filter X) (𝓝 z) := tendsto_iff_comap.mpr finer
  refine ⟨v,limit,fun f large => ?_⟩
  choose F agrees using fun s => upsilonExtends (f s)
  have zero (s : Finset ℕ) : F s z = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (((F s).continuous.tendsto z).comp limit)
      tendsto_const_nhds
    exact mem_of_superset (show {x | f s x = 0} ∈ (v : Filter X) from large s)
      fun x hit => (congrFun (agrees s) x).trans hit
  obtain ⟨list,onto⟩ := exists_surjective_nat (Finset ℕ)
  obtain ⟨x,roots⟩ := p181_l48 (F ∘ list) (fun n => zero (list n))
  refine ⟨x,fun s => ?_⟩
  obtain ⟨n,rfl⟩ := onto s
  exact (congrFun (agrees (list n)) x).symm.trans (roots n)

private theorem coverMember [NormalSpace X] [ParacompactSpace X]
    (size : NonmeasurableSize X) (meets : MeetsZeroFamilies u) (U : X → Set X)
    (opened : ∀ i, IsOpen (U i)) (cover : ⋃ i, U i = univ) : ∃ i, U i ∈ u := by
  classical
  obtain ⟨V,openV,full,sparse,inside⟩ := precise_refinement U opened cover
  obtain ⟨F,covers,closed,smaller⟩ :=
    exists_iUnion_eq_closed_subset openV sparse.point_finite full
  have finite : LocallyFinite F := sparse.subset smaller
  choose label picked using iUnion_eq_univ_iff.mp covers
  -- Push the filter to the chosen labels. Finite intersections of large sets of
  -- labels are detected by zero sets between the closed and open refinements.
  have principal : ∃ i, {i} ∈ u.map label := by
    apply size
    intro A large
    let B (s : Finset ℕ) := ⋂ n ∈ s, A n
    have big (s : Finset ℕ) : B s ∈ (u.map label : Filter X) :=
      (biInter_finset_mem s).mpr fun n _ => large n
    let K (s : Finset ℕ) := ⋃ i : B s, F i.val
    let W (s : Finset ℕ) := ⋃ i : B s, V i.val
    have sealed (s) : IsClosed (K s) :=
      (finite.comp_injective (Subtype.val_injective (p := (· ∈ B s)))).isClosed_iUnion
        (fun i => closed i.val)
    have apart (s) : Disjoint (K s) (W s)ᶜ := by
      apply disjoint_left.mpr
      intro x member miss
      obtain ⟨i,hit⟩ := mem_iUnion.mp member
      exact miss (mem_iUnion.mpr ⟨i,smaller i.val hit⟩)
    choose f zero one _bounds using fun s => theorem_4_2_11 (sealed s)
      (isOpen_iUnion (fun i : B s => openV i.val)).isClosed_compl (apart s)
    have roots (s) : {x | f s x = 0} ∈ u := by
      have hit : label ⁻¹' B s ∈ (u : Filter X) := big s
      exact mem_of_superset hit fun x member =>
        zero s (mem_iUnion.mpr ⟨⟨label x,member⟩,picked x⟩)
    obtain ⟨x,common⟩ := meets f roots
    by_contra! absent
    choose missed avoids using absent
    let s := (sparse.point_finite x).toFinset.image missed
    have member : x ∈ W s := by
      by_contra outside
      exact zero_ne_one ((common s).symm.trans (one s outside))
    obtain ⟨i,hit⟩ := mem_iUnion.mp member
    have listed : missed i.val ∈ s :=
      Finset.mem_image.mpr ⟨i.val,(sparse.point_finite x).mem_toFinset.mpr hit,rfl⟩
    exact avoids i.val (mem_iInter₂.mp i.property _ listed)
  obtain ⟨i,single⟩ := principal
  refine ⟨i,mem_of_superset (show label ⁻¹' {i} ∈ (u : Filter X) from single) ?_⟩
  intro x hit
  rw [← show label x = i from hit]
  exact inside _ (smaller _ (picked x))

theorem p374_l39 [T1Space X] (para : RegularParacompact X) (size : NonmeasurableSize X) :
    Realcompact X := by
  haveI := para.1
  haveI := para.2
  haveI : T4Space X := T4Space.of_paracompactSpace_t2Space
  refine Subset.antisymm (fun p finite => ?_) p180_l43
  let z : Upsilon X := ⟨p,finite⟩
  obtain ⟨v,limit,meets⟩ := finitePointFilter z
  by_contra outside
  have different (x : X) : upsilonMap x ≠ z :=
    fun equal => outside ⟨x,congrArg Subtype.val equal⟩
  choose U V left right hit near apart using fun x => t2_separation (different x)
  obtain ⟨i,large⟩ := coverMember size meets (fun x => upsilonMap ⁻¹' U x)
    (fun x => (left x).preimage upsilonContinuous)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x,hit x⟩)
  obtain ⟨x,first,second⟩ := Filter.nonempty_of_mem
    (inter_mem (show upsilonMap ⁻¹' U i ∈ (v : Filter X) from large)
      (limit ((right i).mem_nhds (near i))))
  exact disjoint_left.mp (apart i) first second
abbrev ParacompactNonmeasurableSizeRealcompact := @p374_l39

theorem p374_l21 [DiscreteTopology X] (size : NonmeasurableSize X) : Realcompact X :=
  p374_l39 problem_10_2_123_discrete size
abbrev DiscreteNonmeasurableSizeRealcompact := @p374_l21

theorem p374_l35 [MetrizableSpace X] (size : NonmeasurableSize X) : Realcompact X := by
  letI := metrizableSpaceMetric X
  exact p374_l39 ⟨inferInstance,inferInstance⟩ size
abbrev MetrizableNonmeasurableSizeRealcompact := @p374_l35

private theorem smallCells {M : Type*} [PseudoMetricSpace M] {v : Ultrafilter M}
    (size : NonmeasurableSize M) (meets : MeetsZeroFamilies v) : Cauchy (v : Filter M) := by
  haveI := theorem_4_3_3_a M
  apply p220_l20.mpr
  intro r positive
  exact coverMember size meets (fun x => Metric.ball x r) (fun _ => Metric.isOpen_ball)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x,Metric.mem_ball_self positive⟩)

theorem p374_l52 {M : Type*} [space : UniformSpace M] [T2Space M] [CompleteSpace M]
    (size : NonmeasurableSize M) : Realcompact M := by
  haveI : T35Space M := @T35Space.mk M _ inferInstance theorem_11_5_2
  refine Subset.antisymm (fun p finite => ?_) p180_l43
  let z : Upsilon M := ⟨p,finite⟩
  obtain ⟨v,limit,meets⟩ := finitePointFilter z
  have small : Cauchy (v : Filter M) := by
    refine cauchy_iff.mpr ⟨inferInstance,fun U member => ?_⟩
    obtain ⟨d,coarser,contains⟩ := lemma_11_5_2 member
    have tests : @MeetsZeroFamilies M d.toUniformSpace.toTopologicalSpace v := by
      intro f large
      exact meets (fun s => ⟨f s,continuous_le_dom (UniformSpace.toTopologicalSpace_mono coarser)
        (@ContinuousMap.continuous M ℝ d.toUniformSpace.toTopologicalSpace _ (f s))⟩) large
    exact ((@cauchy_iff M d.toUniformSpace _).mp (@smallCells M d v size tests)).2 U contains
  obtain ⟨x,converges⟩ := CompleteSpace.complete small
  have same : upsilonMap x = z :=
    tendsto_nhds_unique ((upsilonContinuous.tendsto x).mono_left converges) limit
  exact ⟨x,congrArg Subtype.val same⟩
abbrev CompleteHausdorffUniformNonmeasurableSizeRealcompact := @p374_l52

end Wilansky.TopologyForAnalysis.Appendix
