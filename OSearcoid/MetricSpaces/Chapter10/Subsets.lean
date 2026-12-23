import OSearcoid.MetricSpaces.Chapter10.Criteria
import OSearcoid.MetricSpaces.Chapter04.Discrete
import OSearcoid.MetricSpaces.Chapter07.FiniteSpan
import OSearcoid.MetricSpaces.Chapter07.Subspaces
import OSearcoid.MetricSpaces.Chapter06.SingularLimit

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Filter Metric Bornology Chapter01 Chapter02 Chapter04 Chapter06 Chapter07
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem example_10_2_2 : CompleteSpace ℝ := inferInstance
abbrev UsualRealLineIsComplete := example_10_2_2

theorem example_10_2_3 (T : Type*) : completeFor (example_1_1_7 T).toSpace := by
  letI := (example_1_1_7 T).toSpace
  apply Metric.complete_of_cauchySeq_tendsto
  intro sequence cauchy
  obtain ⟨value, constant⟩ := (p137_l46 T sequence).mp cauchy
  exact ⟨value, tendsto_const_nhds.congr' (constant.mono fun _ equality => equality.symm)⟩
abbrev EveryUnitDiscreteMetricIsComplete := example_10_2_3

theorem example_10_2_3_inverse : DiscreteTopology reciprocals ∧ ¬ IsComplete reciprocals := by
  refine ⟨example_4_3_8_inverse.1, fun complete => example_2_6_3.2.1 ?_⟩
  exact complete.isClosed.mem_of_tendsto example_6_1_7 (Eventually.of_forall mem_range_self)
abbrev DiscreteReciprocalSetMissesItsLimit := example_10_2_3_inverse

theorem example_10_2_4 (nearest : definition_7_11_2 X) : CompleteSpace X :=
  (theorem_7_11_1_v.mp nearest).1
abbrev UniversalNearestPointsImplyCompleteness := @example_10_2_4

theorem example_10_2_4_finite (K E : Type*) [NormedField K] [ProperSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] : CompleteSpace E :=
  example_10_2_4 (exercise_7_23 (E := E) K)
abbrev FiniteDimensionalSpacesOverProperFieldsAreComplete := @example_10_2_4_finite

theorem example_10_2_5 (T : Type*) [Infinite T] :
    letI := (example_1_1_7 T).toSpace
    CompleteSpace T ∧ IsBounded (univ : Set T) ∧ diam (univ : Set T) = 1 ∧
      AccumulationPoints (univ : Set T) = ∅ ∧ ¬ definition_7_11_2 T := by
  classical
  letI := (example_1_1_7 T).toSpace
  obtain ⟨complete, isolated, failure⟩ := example_7_11_4_discrete T
  have bounded := (example_7_8_6 (univ : Set T) infinite_univ).1
  refine ⟨complete, bounded, le_antisymm ?_ ?_, isolated, failure⟩
  · apply diam_le_of_forall_dist_le zero_le_one
    intro x _ y _
    change Chapter01.discrete x y ≤ 1
    unfold Chapter01.discrete
    split <;> norm_num
  obtain ⟨x,y,different⟩ := exists_pair_ne T
  have unit : dist x y = 1 := if_neg different
  exact unit.symm.trans_le (dist_le_diam_of_mem bounded (mem_univ _) (mem_univ _))
abbrev InfiniteDiscreteDiameterOneDoesNotGiveUniversalNearestPoints := @example_10_2_5

theorem p183_l31 : IsClosed (range (id : reciprocals → reciprocals)) ∧
    Isometry (Subtype.val : reciprocals → ℝ) ∧ ¬ IsClosed (range (Subtype.val : reciprocals → ℝ)) :=
  ⟨by simp, isometry_subtype_coe, by
    rw [Subtype.range_coe]; exact fun closed => example_10_2_3_inverse.2 closed.isComplete⟩
abbrev ClosednessDependsOnTheChosenSuperspace := p183_l31

theorem p183_l33 {copy : X → Y} (embedding : Isometry copy) :
    CompleteSpace X ↔ IsComplete (range copy) :=
  completeSpace_iff_isComplete_range embedding.isUniformInducing
abbrev CompletenessPassesBothWaysThroughIsometricCopies := @p183_l33

theorem definition_10_3_1 (S : Set X) : IsComplete S ↔ CompleteSpace S :=
  completeSpace_coe_iff_isComplete.symm
abbrev CompleteSubsetMeansCompleteInducedSpace := @definition_10_3_1

theorem theorem_10_3_2 [CompleteSpace X] (S : Set X) : IsComplete S ↔ IsClosed S :=
  ⟨IsComplete.isClosed, IsClosed.isComplete⟩
abbrev CompleteSubsetsOfCompleteSpacesAreExactlyClosed := @theorem_10_3_2

theorem example_10_3_3 (S : Set ℝ) : IsComplete S ↔ definition_7_11_2 S :=
  (theorem_10_3_2 S).trans (theorem_7_12_1 example_7_11_3 S).symm
abbrev CompleteRealSubsetsExactlyThoseWithUniversalNearestPoints := example_10_3_3

theorem example_10_3_3_intervals (a b : ℝ) :
    IsComplete (Icc a b) ∧ IsComplete (Ici a) ∧ IsComplete (Iic b) :=
  ⟨isClosed_Icc.isComplete, isClosed_Ici.isComplete, isClosed_Iic.isComplete⟩
abbrev ClosedRealIntervalsAndRaysAreComplete := example_10_3_3_intervals

theorem example_10_3_3_cantor : IsComplete cantorSet := isClosed_cantorSet.isComplete
abbrev CantorSetIsComplete := example_10_3_3_cantor

theorem p184_l29 {U : Set X} (_open : IsOpen U) (notClosed : ¬ IsClosed U) : ¬ IsComplete U :=
  fun complete => notClosed complete.isClosed
abbrev NonclosedOpenSetsAreIncomplete := @p184_l29

def p184_l33 (U : Set X) (x : U) := (infDist x.val Uᶜ)⁻¹
abbrev ReciprocalClearance := @p184_l33

def p184_l34 (U : Set X) : MetricSpace U :=
  (exercise_1_16 (metricDist U) (p184_l33 U)).toSpace
abbrev DistancePlusReciprocalClearanceVariation := @p184_l34

-- Keep the clearance metric distinct from the ordinary subspace metric on U.
private theorem cauchyDistances {T : Type*} {space : MetricSpace T} {sequence : ℕ → T}
    (cauchy : cauchyFor space sequence) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, space.dist (sequence m) (sequence n) < ε := by
  letI := space
  exact Metric.cauchySeq_iff.mp cauchy

private theorem convergesOfDistances {T : Type*} {space : MetricSpace T} {sequence : ℕ → T}
    {target : T} (limit : Tendsto (fun n => space.dist (sequence n) target) atTop (𝓝 0)) :
    convergesFor space sequence target := by
  letI := space
  exact tendsto_iff_dist_tendsto_zero.mpr limit

theorem p184_l35 {U : Set X} {sequence : ℕ → U}
    (cauchy : cauchyFor (p184_l34 U) sequence) :
    CauchySeq (fun n => (sequence n).val) ∧ CauchySeq (p184_l33 U ∘ sequence) := by
  have pair : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      dist (sequence m).val (sequence n).val +
        |p184_l33 U (sequence m) - p184_l33 U (sequence n)| < ε :=
    cauchyDistances cauchy
  constructor <;> apply Metric.cauchySeq_iff.mpr <;> intro ε positive <;>
    obtain ⟨N, near⟩ := pair ε positive <;> refine ⟨N, fun m hm n hn => ?_⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) (near m hm n hn)
  rw [Function.comp_apply, Function.comp_apply, Real.dist_eq]
  exact lt_of_le_of_lt (le_add_of_nonneg_left dist_nonneg) (near m hm n hn)
abbrev BarrierCauchySequencesControlBothCoordinates := @p184_l35

theorem example_10_3_4 [CompleteSpace X] {U : Set X} (opened : IsOpen U)
    (_inhabited : U.Nonempty) (proper : Uᶜ.Nonempty) : completeFor (p184_l34 U) := by
  apply (@theorem_10_2_1_iii U (p184_l34 U)).mpr
  intro sequence cauchy
  obtain ⟨first, second⟩ := p184_l35 (U := U) (sequence := sequence) cauchy
  obtain ⟨z, limit⟩ := cauchySeq_tendsto_of_complete first
  obtain ⟨height, heights⟩ := cauchySeq_tendsto_of_complete second
  have clearance := (continuous_infDist_pt (s := Uᶜ)).tendsto z |>.comp limit
  have product : infDist z Uᶜ * height = 1 := by
    apply tendsto_nhds_unique (clearance.mul heights)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (mul_inv_cancel₀ ((opened.isClosed_compl.notMem_iff_infDist_pos proper).mp
      (not_not.mpr (sequence n).property)).ne').symm
  have inside : z ∈ U := by
    by_contra outside
    rw [infDist_zero_of_mem (show z ∈ Uᶜ from outside), zero_mul] at product
    exact zero_ne_one product
  let target : U := ⟨z,inside⟩
  have equal : p184_l33 U target = height := by
    unfold p184_l33
    exact inv_eq_of_mul_eq_one_right product
  have sum := (tendsto_iff_dist_tendsto_zero.mp limit).add
    (tendsto_iff_dist_tendsto_zero.mp heights)
  rw [zero_add, ← equal] at sum
  refine ⟨target, convergesOfDistances (space := p184_l34 U) (sequence := sequence)
    (target := target) ?_⟩
  simp only [Real.dist_eq, Function.comp_apply] at sum
  exact sum
abbrev ReciprocalClearanceMakesAnOpenPartComplete := @example_10_3_4

theorem theorem_10_4_1_i_counterexample :
    (∀ A ∈ (∅ : Set (Set reciprocals)), IsComplete A) ∧
      ¬ IsComplete (⋂₀ (∅ : Set (Set reciprocals))) := by
  rw [sInter_empty, ← completeSpace_iff_isComplete_univ, completeSpace_coe_iff_isComplete]
  exact ⟨by simp, example_10_2_3_inverse.2⟩
abbrev EmptyIntersectionCanRecoverAnIncompleteAmbientSpace := theorem_10_4_1_i_counterexample

theorem theorem_10_4_1_i_nonempty {family : Set (Set X)} (inhabited : family.Nonempty)
    (complete : ∀ A ∈ family, IsComplete A) : IsComplete (⋂₀ family) := by
  obtain ⟨A, member⟩ := inhabited
  intro filter cauchy lives
  obtain ⟨z, _, limit⟩ := complete A member filter cauchy
    (lives.trans (principal_mono.mpr (sInter_subset_of_mem member)))
  have closed := isClosed_sInter (fun B hB => (complete B hB).isClosed)
  letI := cauchy.1
  exact ⟨z, closed.mem_of_tendsto (tendsto_id.mono_right limit) (le_principal_iff.mp lives), limit⟩
abbrev NonemptyIntersectionsOfCompleteSetsAreComplete := @theorem_10_4_1_i_nonempty

theorem theorem_10_4_1_ii {family : Set (Set X)} (finite : family.Finite)
    (complete : ∀ A ∈ family, IsComplete A) : IsComplete (⋃₀ family) := by
  induction family, finite using Set.Finite.induction_on with
  | empty => rw [sUnion_empty]; exact isCompact_empty.isComplete
  | @insert A rest absent finite induction =>
    rw [sUnion_insert]
    exact (complete A (mem_insert _ _)).union (induction fun B hB => complete B (.inr hB))
abbrev FiniteUnionsOfCompleteSetsAreComplete := @theorem_10_4_1_ii

theorem example_10_4_2 :
    (∀ n, IsComplete {reciprocal n}) ∧ ¬ IsComplete (⋃ n, {reciprocal n}) := by
  exact ⟨fun _ => isClosed_singleton.isComplete,
    by rw [← Set.range_eq_iUnion]; exact example_10_2_3_inverse.2⟩
abbrev CountablyManyCompleteSingletonsCanHaveIncompleteUnion := example_10_4_2

theorem exercise_10_1 : ¬ completeFor exercise_1_13_a.toSpace := by
  letI := exercise_1_13_a.toSpace
  intro complete
  exact example_6_8_6 ((theorem_10_2_1_iii _).mp complete approximation example_6_8_6_cauchy)
abbrev IntegralDistanceOnContinuousCurvesIsIncomplete := exercise_10_1

end OSearcoid.MetricSpaces.Chapter10
