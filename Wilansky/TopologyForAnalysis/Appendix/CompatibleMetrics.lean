import Wilansky.TopologyForAnalysis.Chapter09.Completion
import Wilansky.TopologyForAnalysis.Chapter09.Escape

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter07 Chapter08 Chapter09

private def completeOrBounded (X : Type*) (m : MetricSpace X) :=
  letI := m.toPseudoMetricSpace.toUniformSpace
  letI := m.toPseudoMetricSpace.toBornology
  CompleteSpace X ∨ Bornology.IsBounded (univ : Set X)

-- Only the topology on X is fixed here, so the pullback is the sole metric.
private theorem badPullback {X Y : Type*} [t : TopologicalSpace X] [MetricSpace Y]
    {g : X → Y} (embedded : IsEmbedding g) {v : ℕ → X} (small : CauchySeq (g ∘ v))
    (missing : ∀ x, ¬ Tendsto v atTop (𝓝 x)) (large : ¬ Bornology.IsBounded (range g)) :
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
      ¬ completeOrBounded X m := by
  letI m := embedded.comapMetricSpace g
  have iso : Isometry g := fun _ _ => rfl
  refine ⟨m,rfl,?_⟩
  unfold completeOrBounded
  rintro (complete | bounded)
  · have pulled : CauchySeq v := by
      change Cauchy (Filter.map v atTop)
      rw [← iso.isUniformInducing.cauchy_map_iff,Filter.map_map]
      exact small
    obtain ⟨x,limit⟩ := cauchySeq_tendsto_of_complete pulled
    exact missing x limit
  apply large
  rw [← image_univ]
  exact iso.lipschitz.isBounded_image bounded

-- Make one subsequence escape to infinity in a new coordinate, while
-- a disjoint subsequence stays Cauchy and still has no limit.
private theorem unboundedIncomplete {X : Type*} [original : MetricSpace X]
    (failure : ¬ CompleteSpace X) :
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      original.toUniformSpace.toTopologicalSpace ∧ ¬ completeOrBounded X m := by
  rw [theorem_9_1_3_sequences] at failure
  push Not at failure
  obtain ⟨u,small,missing⟩ := failure
  have cauchy : CauchySeq u := (theorem_9_1_2 u).mp small
  have escapes (x : X) (cluster : MapClusterPt x atTop u) : False :=
    missing x (le_nhds_of_cauchy_adhp cauchy cluster)
  have large : (range u).Infinite := by
    intro finite
    obtain ⟨x,_,cluster⟩ := finite.isCompact.exists_mapClusterPt_of_frequently
      (l := atTop) (f := u) (.of_forall fun n => mem_range_self n)
    exact escapes x cluster
  have none (x : X) (acc : AccPt x (𝓟 (range u))) : False :=
    escapes x (problem_7_1_103_a (theorem_7_1_1.mp acc))
  have closed : IsClosed (range u) := isClosed_iff_accPt.mpr fun x h => (none x h).elim
  haveI : DiscreteTopology (range u) := discreteTopology_of_noAccPts fun x _ => none x
  let e := Set.Infinite.natEmbedding (range u) large
  let label (n : ℕ) : ℝ := if n % 2 = 0 then 0 else n
  let g : C(↥(range u),ℝ) := ⟨label ∘ Function.invFun e,continuous_of_discreteTopology⟩
  obtain ⟨f,agrees⟩ := theorem_8_5_3 closed g
  have value (n : ℕ) : f (e n).val = label n := by
    change (f ∘ Subtype.val) (e n) = _
    rw [agrees]
    exact congrArg label (Function.leftInverse_invFun e.injective n)
  choose index selected using fun n : ℕ =>
    show ∃ i, u i = (e (2*n)).val from (e (2*n)).property
  have inj : Function.Injective index := by
    intro i j eq
    have same := e.injective (show e (2*i) = e (2*j) from
      Subtype.ext ((selected i).symm.trans ((congrArg u eq).trans (selected j))))
    omega
  let v := u ∘ index
  have zero (n : ℕ) : f (v n) = 0 := by
    change f (u (index n)) = 0
    rw [selected,value]
    simp [label]
  let graph := fun x : X => (x,f x)
  have embedded : IsEmbedding graph := isEmbedding_graph f.continuous
  refine badPullback embedded (v := v) ?_ ?_ ?_
  · have second : CauchySeq (fun n => f (v n)) := by
      rw [show (fun n => f (v n)) = (fun _ => 0) from funext zero]
      exact cauchySeq_const 0
    exact (cauchy.comp_injective inj).prodMk second
  · intro x limit
    have cofinal : Tendsto index atTop atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact inj.tendsto_cofinite
    exact missing x (tendsto_nhds_of_cauchySeq_of_subseq cauchy cofinal limit)
  intro bounded
  have projected : Bornology.IsBounded (range ⇑f) := by
    apply bounded.image_snd.subset
    rintro _ ⟨x,rfl⟩
    exact ⟨graph x,mem_range_self x,rfl⟩
  obtain ⟨C,upper⟩ := Metric.isBounded_range_iff.mp projected
  obtain ⟨n,larger⟩ := exists_nat_gt C
  have far := upper (e (2*n+1)).val (e 0).val
  rw [value,value] at far
  have odd : label (2*n+1) = ((2*n+1 : ℕ) : ℝ) := if_neg (by omega)
  rw [odd,show label 0 = 0 from rfl,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at far
  push_cast at far
  linarith

theorem p355_l27 {X : Type*} [t : TopologicalSpace X] [MetrizableSpace X]
    (test : ∀ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t →
      (letI := m.toPseudoMetricSpace.toUniformSpace
       letI := m.toPseudoMetricSpace.toBornology
       CompleteSpace X ∨ Bornology.IsBounded (univ : Set X))) : CompactSpace X := by
  by_contra noncompact
  have separated : @T0Space X t := inferInstance
  letI original := metrizableSpaceMetric X
  obtain ⟨d,law,same,incomplete⟩ := problem_9_1_202 noncompact
  have compatible : (asSpace law).toUniformSpace.toTopologicalSpace = t :=
    (@p035_l32 X (asSpace law)).symm.trans
      (same.symm.trans (@p035_l32 X original.toPseudoMetricSpace))
  have sep : @T0Space X (asSpace law).toUniformSpace.toTopologicalSpace := by
    rw [compatible]
    exact separated
  let metric := @MetricSpace.ofT0PseudoMetricSpace X (asSpace law) sep
  obtain ⟨m,agrees,bad⟩ := @unboundedIncomplete X metric incomplete
  exact bad (test m (agrees.trans compatible))
abbrev CompleteOrBoundedForEveryMetricForcesCompactness := @p355_l27

private theorem pullbackComplete {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [CompleteSpace Y] (q : X → Y) (induces : IsInducing q) (onto : Function.Surjective q) :
    TopologicallyComplete X := by
  letI := induces.comapPseudoMetricSpace
  have preserves : Isometry q := fun _ _ => rfl
  haveI : CompleteSpace X :=
    (preserves.isUniformInducing.completeSpace_congr onto).mpr inferInstance
  infer_instance

-- Pull back the quotient's new complete metric, not its original distance.
theorem p356_l09_quotient {X : Type*} [PseudoMetricSpace X]
    (complete : CechComplete (SeparationQuotient X)) : TopologicallyComplete X := by
  haveI : IsCompletelyMetrizableSpace (SeparationQuotient X) :=
    problem_9_1_208_corrected.mpr complete
  exact @pullbackComplete X (SeparationQuotient X) _
    (completelyMetrizableMetric (SeparationQuotient X))
    (complete_completelyMetrizableMetric (SeparationQuotient X)) SeparationQuotient.mk
    SeparationQuotient.isInducing_mk SeparationQuotient.surjective_mk
abbrev CechCompleteSeparationQuotientGivesCompletePseudometric := @p356_l09_quotient

-- Some compatible semimetric is complete because of Errata Wilansky-054.
theorem p356_l09_compatible {X : Type*} [PseudoMetricSpace X]
    (complete : CechComplete X) : TopologicallyComplete X := by
  haveI : T0Space X := by
    obtain ⟨K,top,compact,separated,e,embedded,_⟩ := complete
    exact embedded.t0Space
  letI := MetricSpace.ofT0PseudoMetricSpace X
  haveI : IsCompletelyMetrizableSpace X := problem_9_1_208_corrected.mpr complete
  infer_instance
abbrev CechCompleteSemimetricAdmitsCompleteDistance := @p356_l09_compatible

end Wilansky.TopologyForAnalysis.Appendix
