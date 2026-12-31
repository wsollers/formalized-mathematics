import Wilansky.TopologyForAnalysis.Appendix.RealcompactCovers
import Wilansky.TopologyForAnalysis.Chapter07.Ultrafilters
import Wilansky.TopologyForAnalysis.Chapter08.FiniteTests
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Mathlib.Order.Filter.Cocardinal

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter07 Chapter08 Chapter10
open scoped Function

variable {X I : Type*} [TopologicalSpace X] [T35Space X]

theorem compactTraceBounded {K : Set (↥(Upsilon X))} (compact : IsCompact K)
    {A : Set X} (inside : ∀ x ∈ A, upsilonMap x ∈ K) : Pseudobounded A := by
  apply (problem_8_6_114 A).mpr
  have sub : eta '' A ⊆ (Subtype.val : Upsilon X → Beta X) '' K := by
    rintro _ ⟨x,hit,rfl⟩
    exact ⟨upsilonMap x,inside x hit,rfl⟩
  intro z near
  obtain ⟨y,_,rfl⟩ := closure_minimal sub (compact.image continuous_subtype_val).isClosed near
  exact y.property

theorem noBoundedPatches {A : Set X} (bounded : Pseudobounded A)
    {V : ℕ → Set X} (limited : LocallyFinite V) (opened : ∀ n, IsOpen (V n))
    (apart : Pairwise (Disjoint on V)) {x : ℕ → X} (hit : ∀ n, x n ∈ V n)
    (inside : ∀ n, x n ∈ A) : False := by
  obtain ⟨f,values⟩ := p212_l14 limited opened apart hit (fun n => (n : ℝ))
  obtain ⟨b,upper⟩ := (bounded f).1
  obtain ⟨n,large⟩ := exists_nat_gt b
  exact large.not_ge ((values n).symm.trans_le (upper (mem_image_of_mem _ (inside n))))

theorem closedRangeOfCompactTraces {Y : Type*} [TopologicalSpace Y]
    [CompactlyCoherentSpace Y] (e : I → Y)
    (trace : ∀ K : Set Y, IsCompact K → IsClosed (e '' (e ⁻¹' K))) : IsClosed (range e) := by
  apply (CompactlyCoherentSpace.isClosed_iff _).mpr
  intro K compact
  have closed := trace K compact
  rw [image_preimage_eq_inter_range] at closed
  have same : (Subtype.val : K → Y) ⁻¹' range e = Subtype.val ⁻¹' (K ∩ range e) :=
    Set.ext fun y => ⟨fun h => ⟨y.property,h⟩,fun h => h.2⟩
  rw [same]
  exact closed.preimage continuous_subtype_val

-- A point outside the finite locus is cut out by a zero set missing X.
-- A countably complete ultrafilter cannot converge to such a point.
private theorem discreteSize [DiscreteTopology X] (real : Realcompact X) :
    NonmeasurableSize X := by
  intro u meets
  obtain ⟨z,limit⟩ := theorem_7_3_6.mp (inferInstance : CompactSpace (Beta X)) (u.map eta)
  have reaches : Tendsto eta (u : Filter X) (𝓝 z) := limit
  have finite : z ∈ Upsilon X := by
    by_contra outside
    obtain ⟨f,zero,avoids⟩ := remainderZero outside
    obtain ⟨U,opened,equal⟩ := isGδ_iff_eq_iInter_nat.mp (IsGδ.singleton (0 : ℝ))
    have all : f z ∈ ⋂ n, U n := by rw [← equal,zero]; exact rfl
    obtain ⟨x,hit⟩ := meets (fun n => (f ∘ eta) ⁻¹' U n) (fun n =>
      ((f.continuous.tendsto z).comp reaches) ((opened n).mem_nhds (mem_iInter.mp all n)))
    exact avoids x (equal.ge (mem_iInter.mpr hit))
  obtain ⟨x,rfl⟩ := (show Upsilon X = range eta from real).le finite
  have original : (u : Filter X) ≤ 𝓝 x :=
    tendsto_id'.mp (etaEmbedding.tendsto_nhds_iff.mpr reaches)
  exact ⟨x,original ((isOpen_discrete {x}).mem_nhds rfl)⟩

theorem continuumNonmeasurable {D : Type} (size : Cardinal.mk D ≤ Cardinal.continuum) :
    NonmeasurableSize D := by
  letI : TopologicalSpace D := ⊥
  haveI : DiscreteTopology D := ⟨rfl⟩
  exact discreteSize (problem_8_6_111 size)

theorem p365_l55 [DiscreteTopology X] (measurable : ¬ NonmeasurableSize X) :
    ¬ CompactlyCoherentSpace (↥(Upsilon X)) := by
  intro coherent
  have ns : NSSpace X := by
    letI := metrizableSpaceMetric X
    exact problem_8_6_116 X
  have closed : IsClosed (range (upsilonMap (X := X))) := by
    apply closedRangeOfCompactTraces
    intro K compact
    let A := upsilonMap ⁻¹' K
    have small := ns.2 A (isClosed_discrete _) (compactTraceBounded compact (fun _ h => h))
    exact (small.image upsilonContinuous).isClosed
  apply measurable
  apply discreteSize
  refine Subset.antisymm (fun p finite => ?_) p180_l43
  obtain ⟨x,equal⟩ := closed.closure_subset (upsilonDense ⟨p,finite⟩)
  exact ⟨x,congrArg Subtype.val equal⟩
abbrev MeasurableDiscreteRealcompactificationFailsCompactTest := @p365_l55

-- On either deleted grid the real tests are constant off countably many
-- edge points. The cocountable filter therefore reaches a new finite point.
theorem newEdgePoint [Uncountable I] (e : I → X)
    (isolated : ∀ i, ∃ U : Set X, IsOpen U ∧ e i ∈ U ∧ ∀ j, e j ∈ U → j = i)
    (stable : ∀ f : C(X,ℝ), ∃ b, {i | f (e i) ≠ b}.Countable) :
    ∃ z : Upsilon X, z ∈ closure (range (upsilonMap ∘ e)) ∧ z ∉ range (upsilonMap ∘ e) := by
  haveI : (cocountable : Filter I).NeBot := by
    refine ⟨fun bottom => ?_⟩
    have small := mem_cocountable.mp (empty_mem_iff_bot.mpr bottom)
    rw [compl_empty] at small
    exact not_countable_univ small
  obtain ⟨u,finer⟩ := Ultrafilter.exists_le (cocountable : Filter I)
  obtain ⟨p,limit⟩ := theorem_7_3_6.mp (inferInstance : CompactSpace (Beta X)) (u.map (eta ∘ e))
  have reaches : Tendsto (eta ∘ e) (u : Filter I) (𝓝 p) := limit
  have finite : p ∈ Upsilon X := by
    by_contra outside
    obtain ⟨F,zero,avoids⟩ := remainderZero outside
    obtain ⟨b,small⟩ := stable ⟨F ∘ eta,F.continuous.comp etaContinuous⟩
    have same : ∀ᶠ i in (u : Filter I), F (eta (e i)) = b :=
      finer (mem_cocountable.mpr small)
    have value : F p = b :=
      tendsto_nhds_unique_of_eventuallyEq ((F.continuous.tendsto p).comp reaches)
        tendsto_const_nhds same
    obtain ⟨i,hit⟩ := same.exists
    exact avoids (e i) (hit.trans (value.symm.trans zero))
  let z : Upsilon X := ⟨p,finite⟩
  have converges : Tendsto (upsilonMap ∘ e) (u : Filter I) (𝓝 z) :=
    IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr reaches
  refine ⟨z,mem_closure_of_tendsto converges (.of_forall fun i => mem_range_self i),?_⟩
  rintro ⟨i,equal⟩
  rw [← equal] at converges
  have original : Tendsto e (u : Filter I) (𝓝 (e i)) :=
    upsilonEmbedding.tendsto_nhds_iff.mpr converges
  obtain ⟨U,opened,hit,only⟩ := isolated i
  have away : {i}ᶜ ∈ (u : Filter I) :=
    finer (mem_cocountable.mpr (by rw [compl_compl]; exact countable_singleton _))
  have visits : e ⁻¹' U ∈ (u : Filter I) := original (opened.mem_nhds hit)
  obtain ⟨j,member,different⟩ := Filter.nonempty_of_mem (inter_mem visits away)
  exact different (only j member)

end Wilansky.TopologyForAnalysis.Appendix
