import Wilansky.TopologyForAnalysis.Chapter11.CompactOrders
import Wilansky.TopologyForAnalysis.Chapter04.RealFunctions
import Mathlib.Topology.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace Chapter04 Chapter08
open scoped Uniformity OnePoint

theorem problem_11_4_5_a :
    (inferInstance : UniformSpace ℝ) < CompressedDistance.toUniformSpace :=
  example_11_1_2_strict
abbrev EuclideanStrictlyFinerThanTwoEnds := problem_11_4_5_a -- 244:41-49 =example_11_1_2_strict

theorem problem_11_4_5_b :
    CompressedDistance.toUniformSpace < AlphaUniformity ℝ := by
  refine lt_of_le_not_ge (problem_11_5_106_b _ example_11_1_2_topology) ?_
  intro reverse
  letI : UniformSpace (OnePoint ℝ) := uniformSpaceOfCompactR1
  have small := UniformSpace.le_def.mp reverse
    ((@Metric.uniformity_basis_dist ℝ CompressedDistance).mem_of_mem one_pos)
  obtain ⟨U,member,inside⟩ := mem_comap.mp small
  obtain ⟨V,known,symmetric,short⟩ := comp_symm_of_uniformity member
  obtain ⟨K,⟨_,compact⟩,outside⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp
    (ball_mem_nhds (∞ : OnePoint ℝ) known)
  obtain ⟨a,lower⟩ := compact.bddBelow
  obtain ⟨b,upper⟩ := compact.bddAbove
  let r := |a| + |b| + 2
  have large : 1 < r := by unfold r; linarith [abs_nonneg a,abs_nonneg b]
  have first : r ∉ K := fun hit => by
    have bound := upper hit
    unfold r at bound
    linarith [le_abs_self b,abs_nonneg a]
  have last : -r ∉ K := fun hit => by
    have bound := lower hit
    unfold r at bound
    linarith [neg_le_abs a,abs_nonneg b]
  have close : dist (r/(1+|r|)) ((-r)/(1+|-r|)) < 1 :=
    inside (a := (r,-r)) (short ⟨∞,symmetric (outside (.inl ⟨r,first,rfl⟩)),
      outside (.inl ⟨-r,last,rfl⟩)⟩)
  rw [Real.dist_eq,abs_neg,abs_of_pos (zero_lt_one.trans large),← sub_div,abs_lt] at close
  linarith [(div_lt_iff₀ (show 0 < 1+r by linarith)).mp close.2]
abbrev TwoEndsStrictlyFinerThanOneEnd := problem_11_4_5_b -- 244:41-245:12

private def twoEnds : ℝ → Icc (-1:ℝ) 1 := inclusion Ioo_subset_Icc_self ∘ LineToOpenInterval
private def oneEnd : ℝ → Circle := circleIn ∘ openSegmentLine.symm

theorem problem_11_4_5_segment :
    @SeparatedCompletion _ _ CompressedDistance.toUniformSpace _ twoEnds := by
  have chart : @IsUniformEmbedding _ _ CompressedDistance.toUniformSpace _ LineToOpenInterval :=
    isUniformEmbedding_comap LineToOpenInterval.injective
  have dense : DenseRange (inclusion (Ioo_subset_Icc_self : Ioo (-1:ℝ) 1 ⊆ Icc (-1:ℝ) 1)) :=
    (denseRange_inclusion_iff _).mpr (closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)).ge
  exact ⟨⟨inferInstance,@IsUniformEmbedding.comp ℝ (Ioo (-1:ℝ) 1) (Icc (-1:ℝ) 1)
    CompressedDistance.toUniformSpace _ _ _ (isUniformEmbedding_set_inclusion Ioo_subset_Icc_self)
    LineToOpenInterval chart,
    dense.comp LineToOpenInterval.surjective.denseRange (continuous_inclusion _)⟩,inferInstance⟩
abbrev TwoEndsCompleteToClosedSegment := problem_11_4_5_segment -- 244:43-47

theorem problem_11_4_5_circle : @SeparatedCompletion _ _ (AlphaUniformity ℝ) _ oneEnd := by
  have image : range oneEnd = {Chapter06.wrap 0}ᶜ := by
    rw [← example_8_4_3_one.2,compl_compl]
    rfl
  let model := OnePoint.equivOfIsEmbeddingOfRangeEq (Chapter06.wrap 0) oneEnd
    example_8_4_3_one.1.1.2.1 image
  letI : UniformSpace (OnePoint ℝ) := uniformSpaceOfCompactR1
  have embedded := model.toEquiv.isUniformEmbedding
    (CompactSpace.uniformContinuous_of_continuous model.continuous)
    (CompactSpace.uniformContinuous_of_continuous model.symm.continuous)
  exact ⟨⟨inferInstance,@IsUniformEmbedding.comp ℝ (OnePoint ℝ) Circle (AlphaUniformity ℝ) _ _
    model embedded (↑) (isUniformEmbedding_comap (OnePoint.coe_injective (X := ℝ))),
    example_8_4_3_one.1.1.2.2⟩,inferInstance⟩
abbrev OneEndCompletesToCircle := problem_11_4_5_circle -- 244:43-47

theorem problem_11_4_5_hint :
    ∃ wrap : Icc (-1:ℝ) 1 → Circle, UniformContinuous wrap ∧ Function.Surjective wrap ∧
      wrap ∘ twoEnds = oneEnd := by
  obtain ⟨⟨_,⟨induced,_⟩,dense⟩,_⟩ := problem_11_4_5_circle
  have uniform : UniformContinuous[CompressedDistance.toUniformSpace,inferInstance] oneEnd := by
    rw [uniformContinuous_iff_le_comap,
      @IsUniformInducing.comap_uniformSpace ℝ Circle (AlphaUniformity ℝ) _ oneEnd induced]
    exact problem_11_4_5_b.le
  obtain ⟨wrap,regular,agrees⟩ := @p251_l48 ℝ (Icc (-1:ℝ) 1) Circle
    CompressedDistance.toUniformSpace _ _ twoEnds problem_11_4_5_segment.1 _ oneEnd uniform
  refine ⟨wrap,regular,fun z => ?_,agrees⟩
  have included : range oneEnd ⊆ range wrap := by
    rw [← agrees]
    exact range_comp_subset_range _ _
  exact (isCompact_range regular.continuous).isClosed.closure_subset
    (closure_mono included (dense z))
abbrev ContinuousWrapIdentifiesEnds := problem_11_4_5_hint -- 244:48-245:12

private theorem closedEscapingRange (x : ℕ → ℝ) (lower : ∀ n : ℕ, (n:ℝ) ≤ x n) :
    IsClosed (range x) := by
  have escapes : Tendsto x atTop atTop :=
    tendsto_atTop_mono lower tendsto_natCast_atTop_atTop
  exact isClosed_range_of_not_tendsto fun a _ increasing =>
    not_tendsto_nhds_of_tendsto_atTop (escapes.comp increasing.tendsto_atTop) a

theorem problem_11_4_201 :
    ∃ u : UniformSpace ℝ, u.toTopologicalSpace = Real.pseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
      @CompleteSpace ℝ u ∧ ¬ SemimetrizableUniformity u := by
  have topology := example_11_4_4_b (X := ℝ)
  refine ⟨RealUniformity ℝ,topology,
    (example_11_4_5 (X := ℝ)).mpr (theorem_8_6_3 (X := ℝ)),?_⟩
  rintro ⟨d,same⟩
  letI : PseudoMetricSpace ℝ := Real.pseudoMetricSpace
  have compatible := (congrArg (fun u : UniformSpace ℝ => u.toTopologicalSpace) same).trans topology
  let radius := fun n : ℕ => 1 / ((n:ℝ)+1)
  have chooseRight (n : ℕ) : ∃ y : ℝ, (n:ℝ) < y ∧ y < (n:ℝ)+1 ∧
      @dist ℝ d.toDist n y < radius n := by
    have near := @Metric.ball_mem_nhds ℝ d n (radius n) (by unfold radius; positivity)
    rw [compatible] at near
    obtain ⟨y,⟨left,right⟩,hit⟩ := Filter.nonempty_of_mem
      (inter_mem (Ioo_mem_nhdsGT (show (n:ℝ) < n+1 by linarith)) (mem_nhdsWithin_of_mem_nhds near))
    exact ⟨y,left,right,(@dist_comm ℝ d _ _).trans_lt hit⟩
  choose y left right close using chooseRight
  have apart : Disjoint (range ((↑) : ℕ → ℝ)) (range y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n,rfl⟩ ⟨m,samePoint⟩
    have below : m < n := by exact_mod_cast (left m).trans_eq samePoint
    have above : n < m + 1 := by exact_mod_cast samePoint.symm.trans_lt (right m)
    omega
  obtain ⟨f,zero,one,_⟩ := theorem_4_2_11 (closedEscapingRange _ (fun _ => le_rfl))
    (closedEscapingRange y (fun n => (left n).le)) apart
  have uniform : UniformContinuous[d.toUniformSpace,inferInstance] f := by
    rw [same]; exact realTestUniform f
  obtain ⟨δ,positive,control⟩ := (@Metric.uniformContinuous_iff ℝ ℝ d _ f).mp uniform 1 one_pos
  obtain ⟨n,big⟩ := exists_nat_gt (1/δ)
  have short : radius n < δ := by
    unfold radius
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ positive).mp big]
  have jump := control ((close n).trans short)
  rw [zero (mem_range_self n),one (mem_range_self n),Real.dist_eq] at jump
  norm_num at jump
abbrev CompleteNonmetrizableRealUniformity := problem_11_4_201 -- 247:27-28 isClosed_range_of_not_tendsto

private theorem compressedUniformity {X : Type*} [d : PseudoMetricSpace X] :
    (Chapter02.asSpace (Chapter02.problem_2_3_102_a (Chapter02.distSemimetric (X := X))).1).toUniformSpace =
      d.toUniformSpace := by
  let e := Chapter02.asSpace (Chapter02.problem_2_3_102_a (Chapter02.distSemimetric (X := X))).1
  letI : PseudoMetricSpace X := d
  refine le_antisymm ?_ (problem_11_1_9 d e fun x y =>
    div_le_self (dist_nonneg (x := x) (y := y)) (le_add_of_nonneg_right dist_nonneg))
  apply UniformSpace.le_def.mpr
  apply (@Metric.uniformity_basis_dist X d).ge_iff.mpr
  intro r positive
  apply mem_of_superset ((@Metric.uniformity_basis_dist X e).mem_of_mem
    (show 0 < r/(1+r) by positivity))
  rintro ⟨x,y⟩ small
  change dist x y / (1 + dist x y) < r/(1+r) at small
  change dist x y < r
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at small
  nlinarith

theorem problem_11_5_201_interval :
    let usualDist : unitInterval → unitInterval → ℝ := dist
    let usualUniformity : UniformSpace unitInterval := inferInstance
    ∃ d e : PseudoMetricSpace unitInterval,
      (∀ x y, @dist _ d.toDist x y = usualDist x y / (1 + usualDist x y)) ∧
      (∀ x y, @dist _ e.toDist x y = min (usualDist x y) 1) ∧
      @SeparatedCompletion _ _ _ usualUniformity segmentIn ∧
      @SeparatedCompletion _ _ (d.toUniformSpace.comap segmentIn) d.toUniformSpace segmentIn ∧
      @SeparatedCompletion _ _ (e.toUniformSpace.comap segmentIn) e.toUniformSpace segmentIn := by
  have segment : SeparatedCompletion segmentIn :=
    ⟨p251_l45 (e := segmentIn) Chapter09.example_9_2_2_interval,inferInstance⟩
  have induced := segment.1.2.1.toIsUniformInducing.comap_uniformSpace
  have base := Chapter02.distSemimetric (X := unitInterval)
  refine ⟨Chapter02.asSpace (Chapter02.problem_2_3_102_a base).1,
    Chapter02.asSpace (Chapter02.problem_2_3_102_b base).1,
    fun _ _ => rfl,fun _ _ => rfl,segment,?_,?_⟩
  · rw [compressedUniformity,induced]
    exact segment
  · rw [problem_11_2_101,induced]
    exact segment
abbrev ThreeClosedIntervalCompletionModels := problem_11_5_201_interval -- 256:3-5
end Wilansky.TopologyForAnalysis.Chapter11
