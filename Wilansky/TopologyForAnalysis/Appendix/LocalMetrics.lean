import Wilansky.TopologyForAnalysis.Chapter08.DistanceProfiles
import Wilansky.TopologyForAnalysis.Chapter09.Local
import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Wilansky.TopologyForAnalysis.Chapter05.CompactificationExamples
import Wilansky.TopologyForAnalysis.Chapter03.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Metric Topology TopologicalSpace Chapter02 Chapter03 Chapter05 Chapter07 Chapter09
open scoped BoundedContinuousFunction

variable {X : Type*} [MetricSpace X]

-- The profile vanishes on S. Away from its closure the profile still
-- detects all sufficiently small balls, even when X is not separable.
private def clippedProfile (S : Set X) (x : X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (dist x z) (infDist x S),by fun_prop⟩ (infDist x S) (by
      intro y z
      change dist (min (dist x y) (infDist x S)) (min (dist x z) (infDist x S)) ≤ _
      rw [Real.dist_eq,abs_le]
      have bounds (t : X) : 0 ≤ min (dist x t) (infDist x S) ∧
          min (dist x t) (infDist x S) ≤ infDist x S :=
        ⟨le_min dist_nonneg infDist_nonneg,min_le_right _ _⟩
      constructor <;> linarith [(bounds y).1,(bounds y).2,(bounds z).1,(bounds z).2])

private def sampledProfile (S : Set X) (x : X) : (S → unitInterval) × (X →ᵇ ℝ) :=
  (fun z => ⟨min 1 (dist x z.val),le_min zero_le_one dist_nonneg,min_le_left _ _⟩,
    clippedProfile S x)

private theorem sampledEmbedding {S : Set X} (inhabited : S.Nonempty) :
    IsEmbedding (sampledProfile S) := by
  have regular : Continuous (clippedProfile S) := by
    apply Metric.continuous_iff.mpr
    intro x ε positive
    refine ⟨ε,positive,fun y near => lt_of_le_of_lt ?_ near⟩
    apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro z
    change dist (min (dist y z) (infDist y S)) (min (dist x z) (infDist x S)) ≤ _
    rw [Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_dist_sub_le _ _ _) (lemma_2_2_1 y x inhabited))
  have continuous : Continuous (sampledProfile S) := by
    refine Continuous.prodMk ?_ regular
    change Continuous (fun x : X => fun z : S =>
      (⟨min 1 (dist x z.val),le_min zero_le_one dist_nonneg,min_le_left _ _⟩ : unitInterval))
    exact continuous_pi fun z => Continuous.subtype_mk (by fun_prop) _
  apply IsInducing.isEmbedding
  refine isInducing_iff_nhds.mpr fun x =>
    le_antisymm (map_le_iff_le_comap.mp (continuous.tendsto x)) ?_
  intro U near
  obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.mp near
  by_cases hit : x ∈ closure S
  · obtain ⟨z,member,close⟩ := Metric.mem_closure_iff.mp hit (min 1 (r/2))
      (lt_min zero_lt_one (half_pos positive))
    let observe := fun p : (S → unitInterval) × (X →ᵇ ℝ) => (p.1 ⟨z,member⟩).val
    have cont : Continuous observe :=
      continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
    have below : observe (sampledProfile S x) < min 1 (r/2) :=
      (min_le_right _ _).trans_lt close
    refine mem_comap.mpr ⟨_,cont.continuousAt.preimage_mem_nhds (gt_mem_nhds below),?_⟩
    intro y small
    change min 1 (dist y z) < min 1 (r/2) at small
    have short := (min_lt_iff.mp small).resolve_left (not_lt.mpr (min_le_left _ _))
    apply inside
    exact (dist_triangle_right y x z).trans_lt
      ((add_lt_add (short.trans_le (min_le_right _ _))
        (close.trans_le (min_le_right _ _))).trans_eq (add_halves r))
  have positiveCost := (infDist_pos_iff_notMem_closure inhabited).mp hit
  have window : Prod.snd ⁻¹' ball (clippedProfile S x) (min r (infDist x S)) ∈
      𝓝 (sampledProfile S x) :=
    continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (lt_min positive positiveCost))
  refine mem_comap.mpr ⟨_,window,fun y small => inside ?_⟩
  have bound := (BoundedContinuousFunction.dist_coe_le_dist
    (f := clippedProfile S y) (g := clippedProfile S x) y).trans_lt (mem_ball.mp small)
  change dist (min (dist y y) (infDist y S)) (min (dist x y) (infDist x S)) < _ at bound
  rw [dist_self,min_eq_left infDist_nonneg,Real.dist_eq,zero_sub,abs_neg,
    abs_of_nonneg (le_min dist_nonneg infDist_nonneg)] at bound
  rw [mem_ball,dist_comm]
  exact ((min_lt_iff.mp bound).resolve_right (not_lt.mpr (min_le_right _ _))).trans_le
    (min_le_left _ _)

private theorem compactTraceNear {A Y : Type*} [t : TopologicalSpace A] [TopologicalSpace Y]
    [MetrizableSpace Y]
    (test : ∀ m : MetricSpace A, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t →
      @LocallyComplete A m.toPseudoMetricSpace)
    {f : A → Y} (embedding : IsEmbedding f) {K : Set Y} (compact : IsCompact K) (a : A) :
    ∃ V ∈ 𝓝 a, IsCompact (V ∩ f ⁻¹' K) := by
  letI := metrizableSpaceMetric Y
  letI m := embedding.comapMetricSpace f
  have iso : Isometry f := fun _ _ => rfl
  obtain ⟨V,near,_,complete⟩ := test m rfl a univ univ_mem
  refine ⟨V,near,embedding.isCompact_iff.mpr ?_⟩
  rw [image_inter_preimage]
  exact compact.inter_left ((isComplete_image_iff iso.isUniformInducing).mpr complete).isClosed

theorem p367_l33 {A : Type*} [t : TopologicalSpace A] [MetrizableSpace A]
    (test : ∀ m : MetricSpace A, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t →
      @LocallyComplete A m.toPseudoMetricSpace) : LocallyCompactSpace A := by
  letI := metrizableSpaceMetric A
  apply (p104_l42 A (.inl inferInstance)).1.mpr
  constructor
  intro x
  obtain ⟨U,_,around,basis⟩ := problem_3_1_7 (inferInstance : FirstCountableAt x)
  choose F near closed smaller using fun n =>
    exists_mem_nhds_isClosed_subset (around _ (mem_range_self n))
  by_contra failure
  -- One escaping sequence per closed neighborhood suffices. Make all
  -- their images lie in the same compact slice of a metrizable product.
  have escapes (n : ℕ) : ∃ u : ℕ → A, (∀ i, u i ∈ F n) ∧
      ∀ y ∈ F n, ¬ NetCluster u y := by
    have bad : ¬ IsCountablyCompact (F n) := fun h =>
      failure ⟨_,isCompact_iff_compactSpace.mpr (theorem_7_2_1.1.mpr
        (isCountablyCompact_iff_countablyCompactSpace.mp h)),near n⟩
    rw [p143_l37] at bad
    push Not at bad
    exact bad
  choose u visits missing using escapes
  let S := ⋃ n, range (u n)
  haveI : Countable S := (countable_iUnion fun n => countable_range (u n)).to_subtype
  have sampled (n i : ℕ) : u n i ∈ S := mem_iUnion.mpr ⟨n,mem_range_self i⟩
  let K : Set ((S → unitInterval) × (A →ᵇ ℝ)) := univ ×ˢ {0}
  have compact : IsCompact K := isCompact_univ.prod isCompact_singleton
  obtain ⟨V,neighborhood,trace⟩ := compactTraceNear test
    (sampledEmbedding (S := S) ⟨_,sampled 0 0⟩) compact x
  obtain ⟨_,⟨n,rfl⟩,inside⟩ := basis V neighborhood
  have covered (i : ℕ) : u n i ∈ (V ∩ sampledProfile S ⁻¹' K) ∩ F n := by
    refine ⟨⟨inside (smaller n (visits n i)),mem_univ _,?_⟩,visits n i⟩
    change clippedProfile S (u n i) = 0
    ext z
    change min (dist (u n i) z) (infDist (u n i) S) = 0
    rw [infDist_zero_of_mem (sampled n i),min_eq_right dist_nonneg]
  obtain ⟨y,hit,cluster⟩ := (trace.inter_right (closed n)).exists_mapClusterPt_of_frequently
    (l := atTop) (f := u n) (.of_forall covered)
  exact missing n y hit.2 cluster
abbrev LocallyCompleteForEveryCompatibleMetricImpliesLocallyCompact := @p367_l33

end Wilansky.TopologyForAnalysis.Appendix
