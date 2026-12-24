import OSearcoid.MetricSpaces.Chapter13.Stronger
import OSearcoid.MetricSpaces.Chapter09.Growth
import OSearcoid.MetricSpaces.Chapter10.Products

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Function Metric Chapter01 Chapter04 Chapter07 Chapter09
variable {X Y : Type*} [domain : MetricSpace X] [target : MetricSpace Y]
  {f : X → Y} (injective : Injective f)

def pullbackDistance := MetricSpace.induced f injective target

theorem p246_l22 (x : X) :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃y⦄, dist y x < δ →
      (pullbackDistance injective).dist y x < ε := Metric.continuousAt_iff
abbrev PointwiseContinuityEqualsLocalControlOfPullbackDistance := @p246_l22

theorem question_13_1_8 :
    TopologicallyStronger domain (pullbackDistance injective) ↔ Continuous f :=
  theorem_13_1_1_i.trans Metric.continuous_iff.symm
abbrev ContinuousInjectionsInduceExactlyTheWeakerPullbacks := @question_13_1_8

theorem p307_l27 :
    Continuous (Equiv.ofInjective f injective).symm ↔
      ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, dist (f y) (f x) < δ → dist y x < ε := by
  let pairing := Equiv.ofInjective f injective
  rw [Metric.continuous_iff]
  constructor
  · intro regular x ε positive
    obtain ⟨δ, above, controls⟩ := regular (pairing x) ε positive
    refine ⟨δ, above, fun y near => ?_⟩
    simpa only [pairing, Equiv.symm_apply_apply] using controls (pairing y) near
  intro controls z ε positive
  obtain ⟨x, rfl⟩ := pairing.surjective z
  obtain ⟨δ, above, bound⟩ := controls x ε positive
  refine ⟨δ, above, fun w near => ?_⟩
  obtain ⟨y, rfl⟩ := pairing.surjective w
  simpa only [pairing, Equiv.symm_apply_apply] using bound y near
abbrev TestContinuityOfTheRangeInverseOnOriginalPairs := @p307_l27

theorem exercise_13_3 : TopologicallyStronger (pullbackDistance injective) domain ↔
    Continuous (Equiv.ofInjective f injective).symm :=
  theorem_13_1_1_i.trans (p307_l27 injective).symm
abbrev RangeInverseContinuityCharacterizesStrongerPullbacks := @exercise_13_3

theorem p246_l30 : TopologicallyEquivalent exponentialMetric (inferInstance : MetricSpace ℝ) :=
  example_7_13_4_topology.1
abbrev ExponentialPullbackPreservesTheRealTopology := p246_l30

theorem exercise_13_4_forward : UniformlyStronger domain (pullbackDistance injective) ↔
    UniformContinuous f :=
  (uniformRadii _ _ id).trans Metric.uniformContinuous_iff.symm
abbrev UniformContinuityCharacterizesUniformlyWeakerPullbacks := @exercise_13_4_forward

theorem p307_l37 : UniformContinuous (Equiv.ofInjective f injective).symm ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y⦄, dist (f x) (f y) < δ → dist x y < ε := by
  let pairing := Equiv.ofInjective f injective
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro regular ε positive
    obtain ⟨δ, above, controls⟩ := regular ε positive
    refine ⟨δ, above, fun x y near => ?_⟩
    simpa only [pairing, Equiv.symm_apply_apply] using @controls (pairing x) (pairing y) near
  intro test ε positive
  obtain ⟨δ, above, controls⟩ := test ε positive
  refine ⟨δ, above, fun z w near => ?_⟩
  obtain ⟨x, rfl⟩ := pairing.surjective z
  obtain ⟨y, rfl⟩ := pairing.surjective w
  simpa only [pairing, Equiv.symm_apply_apply] using @controls x y near
abbrev TestUniformContinuityOfTheRangeInverseOnOriginalPairs := @p307_l37

theorem exercise_13_4_inverse : UniformlyStronger (pullbackDistance injective) domain ↔
    UniformContinuous (Equiv.ofInjective f injective).symm :=
  (uniformRadii _ _ id).trans (p307_l37 injective).symm
abbrev UniformRangeInverseCharacterizesUniformlyStrongerPullbacks := @exercise_13_4_inverse

theorem exercise_13_6_forward : LipschitzStronger domain (pullbackDistance injective) ↔
    hasConstant f := Iff.rfl
abbrev LipschitzInjectionsInduceExactlyTheLipschitzWeakerPullbacks := @exercise_13_6_forward

theorem p307_l45 (k : ℝ) : PositiveLipschitzConstant k (Equiv.ofInjective f injective).symm ↔
    0 < k ∧ ∀ x y, dist x y ≤ k * dist (f x) (f y) := by
  let pairing := Equiv.ofInjective f injective
  constructor
  · rintro ⟨positive, controls⟩
    refine ⟨positive, fun x y => ?_⟩
    have inverseBound := controls (pairing x) (pairing y)
    change dist (pairing.symm (pairing x)) (pairing.symm (pairing y)) ≤
      k * dist (f x) (f y) at inverseBound
    rwa [pairing.symm_apply_apply, pairing.symm_apply_apply] at inverseBound
  rintro ⟨positive, controls⟩
  refine ⟨positive, fun z w => ?_⟩
  obtain ⟨x, rfl⟩ := pairing.surjective z
  obtain ⟨y, rfl⟩ := pairing.surjective w
  change dist (pairing.symm (pairing x)) (pairing.symm (pairing y)) ≤ k * dist (f x) (f y)
  rw [pairing.symm_apply_apply, pairing.symm_apply_apply]
  exact controls x y
abbrev TestTheSameInverseLipschitzConstantOnOriginalPairs := @p307_l45

theorem exercise_13_6_inverse : LipschitzStronger (pullbackDistance injective) domain ↔
    hasConstant (Equiv.ofInjective f injective).symm :=
  (exists_congr (p307_l45 injective)).symm
abbrev LipschitzRangeInverseCharacterizesLipschitzStrongerPullbacks := @exercise_13_6_inverse

theorem exercise_13_5_weaker :
    LipschitzStronger (inferInstance : MetricSpace UpperRay) Chapter10.p187_l30 := by
  apply unitComparison
  intro x y
  have first : 0 < x.val := zero_lt_one.trans_le x.property
  have second : 0 < y.val := zero_lt_one.trans_le y.property
  change dist x.val⁻¹ y.val⁻¹ ≤ dist x.val y.val
  rw [Real.dist_eq, Real.dist_eq, show x.val⁻¹-y.val⁻¹ =
      (y.val-x.val)/(x.val*y.val) by field_simp <;> ring,
    abs_div, abs_sub_comm, abs_of_pos (mul_pos first second)]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le x.property y.property)
abbrev UpperRayInversionNeverIncreasesDistance := exercise_13_5_weaker

theorem exercise_13_5_not_equivalent :
    ¬ LipschitzEquivalent (inferInstance : MetricSpace UpperRay) Chapter10.p187_l30 :=
  fun same => Chapter10.example_10_6_3.2.1
    ((completeSpacesAgree (theorem_13_3_2_ii same)).mp Chapter10.example_10_6_3.1)
abbrev UpperRayInversionLosesLipschitzEquivalence := exercise_13_5_not_equivalent

theorem example_13_2_4_line :
    ¬ UniformlyEquivalent (inferInstance : MetricSpace ℝ) exponentialMetric :=
  fun same => example_9_1_3_exp.2 ((exercise_13_4_forward Real.exp_injective).mp same.1)
abbrev ExponentialPullbackChangesTheUniformityOnTheLine := example_13_2_4_line

theorem p249_l35 : UniformContinuousOn Real.exp (Icc 0 1) ∧
    UniformContinuousOn Real.log (Icc 1 (Real.exp 1)) ∧
    Real.exp '' Icc 0 1 = Icc 1 (Real.exp 1) := by
  refine ⟨isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn,
    isCompact_Icc.uniformContinuousOn_of_continuous
      (fun x member => (Real.continuousAt_log (zero_lt_one.trans_le member.1).ne').continuousWithinAt),
    ?_⟩
  ext y
  constructor
  · rintro ⟨x, bounds, rfl⟩
    exact ⟨Real.one_le_exp_iff.mpr bounds.1, Real.exp_le_exp.mpr bounds.2⟩
  intro bounds
  have positive := zero_lt_one.trans_le bounds.1
  exact ⟨Real.log y, ⟨Real.log_nonneg bounds.1, (Real.log_le_iff_le_exp positive).mpr bounds.2⟩,
    Real.exp_log positive⟩
abbrev ExponentialAndLogarithmAreUniformOnPairedCompactIntervals := p249_l35

theorem example_13_2_4_interval :
    UniformlyEquivalent (inferInstance : MetricSpace Segment)
      (restrictedMetric exponentialMetric Segment) := by
  refine ⟨(uniformRadii _ _ id).mpr ?_, (uniformRadii _ _ id).mpr ?_⟩
  · intro ε positive
    obtain ⟨δ, above, controls⟩ := Metric.uniformContinuousOn_iff.mp p249_l35.1 ε positive
    exact ⟨δ, above, fun x y near => controls _ x.property _ y.property near⟩
  intro ε positive
  obtain ⟨δ, above, controls⟩ := Metric.uniformContinuousOn_iff.mp p249_l35.2.1 ε positive
  rw [← p249_l35.2.2] at controls
  refine ⟨δ, above, fun x y near => ?_⟩
  change dist x.val y.val < ε
  simpa only [Real.log_exp] using controls _ (mem_image_of_mem _ x.property)
    _ (mem_image_of_mem _ y.property) near
abbrev ExponentialPullbackPreservesTheUniformityOnTheUnitInterval := example_13_2_4_interval

theorem p259_l28 {T : Type*} {first second : MetricSpace T}
    (compact : @CompactSpace T (underlyingTopology first))
    (same : TopologicallyEquivalent first second) : UniformlyEquivalent first second := by
  have transfer (source target : MetricSpace T) (finite : @CompactSpace T (underlyingTopology source))
      (regular : continuousBetween source target id) : uniformBetween source target id :=
    @CompactSpace.uniformContinuous_of_continuous T T source.toUniformSpace target.toUniformSpace
      finite id regular
  obtain ⟨forward, backward⟩ := corollary_13_1_3_iv.mp same
  exact ⟨transfer _ _ compact forward,
    transfer _ _ ((Chapter12.p224_l05 same).mp compact) backward⟩
abbrev CompatibleMetricsOnCompactSpacesAreUniformlyEquivalent := @p259_l28

end OSearcoid.MetricSpaces.Chapter13
