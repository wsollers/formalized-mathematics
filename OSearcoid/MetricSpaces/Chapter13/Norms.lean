import OSearcoid.MetricSpaces.Chapter13.Stronger
import OSearcoid.MetricSpaces.Chapter09.Linear
import OSearcoid.MetricSpaces.Chapter01.Norms
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Filter Chapter01 Chapter02 Chapter04 Chapter06 Chapter07 Chapter09
open scoped Topology

section Norms
variable {K V : Type*} [RCLike K] [group : AddCommGroup V] [moduleV : Module K V]
  {first second : V → ℝ} (source : IsNorm K first) (target : IsNorm K second)

def normMetric := (theorem_1_7_2 source).toSpace

def asNormedGroup : NormedAddCommGroup V where
  toAddCommGroup := group
  toMetricSpace := normMetric source
  norm := first
  dist_eq x y := by
    change first (x - y) = first (-x + y)
    rw [add_comm, ← sub_eq_add_neg]
    exact (theorem_1_7_2 source).symm _ _

def asNormedSpace : letI := asNormedGroup source; NormedSpace K V := by
  letI := asNormedGroup source
  exact { toModule := moduleV, norm_smul_le := fun a x => (source.homogeneous a x).le }

private theorem linearBound {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace K A] [NormedSpace K B] (map : A ≃ₗ[K] B) (regular : Continuous map) :
    hasConstant map :=
  example_9_4_7 (f := map.toLinearMap) (z := 0) regular.continuousAt

theorem normComparison (stronger : TopologicallyStronger (normMetric source) (normMetric target)) :
    LipschitzStronger (normMetric source) (normMetric target) :=
  @linearBound K _ V V (asNormedGroup source) (asNormedGroup target)
    (asNormedSpace source) (asNormedSpace target) (LinearEquiv.refl K V)
    (theorem_13_1_1_iv.mp stronger)

theorem theorem_13_5_1 : TopologicallyEquivalent (normMetric source) (normMetric target) ↔
    LipschitzEquivalent (normMetric source) (normMetric target) := by
  constructor
  · intro same
    obtain ⟨forward, reverse⟩ := definition_13_1_2_equivalent.mp same
    exact ⟨normComparison source target forward, normComparison target source reverse⟩
  exact fun same => theorem_13_2_2_ii (theorem_13_3_2_ii same)
abbrev CompatibleNormsAreExactlyTheLipschitzEquivalentNorms := @theorem_13_5_1

theorem example_13_5_2 (completeFirst : completeFor (normMetric source))
    (completeSecond : completeFor (normMetric target))
    (stronger : TopologicallyStronger (normMetric source) (normMetric target)) :
    LipschitzEquivalent (normMetric source) (normMetric target) := by
  have reverse := (@Chapter10.example_10_11_8 K V V _ (asNormedGroup source)
    (asNormedGroup target) (asNormedSpace source) (asNormedSpace target)
    completeFirst completeSecond (LinearEquiv.refl K V)).mp (theorem_13_1_1_iv.mp stronger)
  exact (theorem_13_5_1 source target).mp
    (corollary_13_1_3_iv.mpr ⟨theorem_13_1_1_iv.mp stronger, reverse⟩)
abbrev ComparableCompleteNormsAreEquivalent := @example_13_5_2

private theorem finiteComparison {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace K A] [NormedSpace K B] [FiniteDimensional K A] (map : A ≃ₗ[K] B) :
    hasConstant map := linearBound map map.toLinearMap.continuous_of_finiteDimensional

theorem theorem_13_5_4 [finite : FiniteDimensional K V] :
    LipschitzEquivalent (normMetric source) (normMetric target) :=
  ⟨@finiteComparison K _ V V (asNormedGroup source) (asNormedGroup target)
      (asNormedSpace source) (asNormedSpace target) finite (LinearEquiv.refl K V),
    @finiteComparison K _ V V (asNormedGroup target) (asNormedGroup source)
      (asNormedSpace target) (asNormedSpace source) finite (LinearEquiv.refl K V)⟩
abbrev AllNormsInFiniteDimensionAreEquivalent := @theorem_13_5_4

theorem p255_l33 {ι : Type*} [Fintype ι] (basis : Module.Basis ι K V) :
    IsNorm K (fun x => ∑ i, ‖basis.repr x i‖) := by
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_, ?_, ?_⟩
  · intro x
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)]
    constructor
    · intro all
      apply basis.repr.injective
      ext i
      simpa using norm_eq_zero.mp (all i (Finset.mem_univ _))
    rintro rfl
    simp
  · intro c x
    simp [Finset.mul_sum, norm_mul]
  intro x y
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using norm_add_le (basis.repr x i) (basis.repr y i)
abbrev TheSumOfAbsoluteBasisCoordinatesIsANorm := @p255_l33

-- `[Nonempty ι]` added because of Errata OSearcoid-002.
theorem p256_l03_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (basis : Module.Basis ι K V) :
    ∃ m, IsGreatest (range (fun i => first (basis i))) m := by
  obtain ⟨index, _, longest⟩ := Finset.exists_max_image Finset.univ
    (fun i => first (basis i)) Finset.univ_nonempty
  refine ⟨first (basis index), mem_range_self index, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact longest i (Finset.mem_univ i)
abbrev TheNonemptyFiniteFamilyOfBasisLengthsHasAMaximum := @p256_l03_nonempty

theorem p256_l03_empty {ι : Type*} [IsEmpty ι] (basis : Module.Basis ι K V) :
    ¬ ∃ m, IsGreatest (range (fun i => first (basis i))) m := by
  rintro ⟨_, ⟨i, _⟩, _⟩
  exact isEmptyElim i
abbrev AnEmptyBasisHasNoLargestLength := @p256_l03_empty

include source in
theorem p256_l05 {ι : Type*} [Fintype ι] (basis : Module.Basis ι K V) {m : ℝ}
    (bound : ∀ i, first (basis i) ≤ m) (x : V) :
    first x ≤ m * ∑ i, ‖basis.repr x i‖ := by
  letI := asNormedGroup source
  calc
    first x = ‖∑ i, basis.repr x i • basis i‖ := by rw [basis.sum_repr]; rfl
    _ ≤ ∑ i, ‖basis.repr x i • basis i‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (source.homogeneous _ _).trans_le ((mul_le_mul_of_nonneg_left (bound i)
          (norm_nonneg _)).trans_eq (mul_comm _ _))
abbrev ACommonBasisLengthBoundControlsEveryExpansion := @p256_l05

private theorem compactUnitSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [FiniteDimensional K E] : IsCompact {x : E | ‖x‖ = 1} := by
  letI := FiniteDimensional.proper K E
  simpa only [Metric.sphere, dist_zero_right] using (isCompact_sphere (0 : E) 1)

include target in
theorem p256_l19 [finite : FiniteDimensional K V] :
    (letI := normMetric source; hasConstant second) ∧
    IsCompact (second '' {x : V | first x = 1}) ∧ 0 ∉ second '' {x : V | first x = 1} := by
  letI := asNormedGroup source
  letI := asNormedSpace source
  obtain ⟨constant, positive, control⟩ := (theorem_13_5_4 source target).1
  have bounded : PositiveLipschitzConstant constant second := by
    refine ⟨positive, fun x y => ?_⟩
    have estimate := theorem_1_1_2 (theorem_1_7_2 target) x 0 y
    change |second (x-0) - second (0-y)| ≤ second (x-y) at estimate
    have reflect : second (0-y) = second (y-0) := (theorem_1_7_2 target).symm _ _
    rw [reflect, sub_zero, sub_zero] at estimate
    rw [Real.dist_eq]
    exact estimate.trans (control x y)
  have compact : IsCompact {x : V | first x = 1} :=
    @compactUnitSphere K _ V (asNormedGroup source) (asNormedSpace source) finite
  refine ⟨⟨_, bounded⟩, compact.image (asLipschitz bounded).continuous, ?_⟩
  rintro ⟨x, unit, zero⟩
  have equal := (target.zero x).mp zero
  exact zero_ne_one (((source.zero x).mpr equal).symm.trans unit)
abbrev EachOtherNormIsLipschitzAndTakesTheUnitSphereToACompactSetAvoidingZero := @p256_l19

include target in
theorem p256_l21 [finite : FiniteDimensional K V] :
    (letI := normMetric source; IsCompact {x : V | first x = 1}) ∧
    ∃ k > 0, (∀ x, first x = 1 → k ≤ second x) ∧ ∀ x, first x ≤ k⁻¹ * second x := by
  letI := asNormedGroup source
  letI := asNormedSpace source
  have compact : IsCompact {x : V | first x = 1} :=
    @compactUnitSphere K _ V (asNormedGroup source) (asNormedSpace source) finite
  obtain ⟨C, positive, control⟩ := (theorem_13_5_4 source target).2
  have estimate (x : V) : first x ≤ C * second x := by
    have pair : first (x-0) ≤ C * second (x-0) := control x 0
    simpa only [sub_zero] using pair
  refine ⟨compact, C⁻¹, inv_pos.mpr positive, fun x unit => ?_, by simpa using estimate⟩
  have lower := mul_le_mul_of_nonneg_left (unit.symm.trans_le (estimate x)) (inv_pos.mpr positive).le
  simpa [← mul_assoc, positive.ne'] using lower
abbrev TheCompactUnitSphereHasAPositiveLowerBoundForEveryOtherNorm := @p256_l21

end Norms

abbrev curves := C(Segment, ℝ)
abbrev areaMetric := exercise_1_13_a.toSpace

theorem p252_l37 (f g : curves) : areaGap f g ≤ dist f g := by
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := dist f g) (f := pointGap f g) (fun t _ => by
      rw [Real.norm_eq_abs, pointGap, abs_abs, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (clamp t))
  apply (le_abs_self _).trans
  simpa [Real.norm_eq_abs, areaGap] using estimate
abbrev IntegratedAbsoluteErrorIsBoundedByUniformError := p252_l37

theorem example_13_3_5_forward : LipschitzStronger (inferInstance : MetricSpace curves) areaMetric :=
  unitComparison p252_l37
abbrev UniformDistanceLipschitzDominatesAreaDistance := example_13_3_5_forward

theorem p252_l47 (n : ℕ) : areaGap (ramp n) 0 = reciprocal n / 2 ∧ dist (ramp n) 0 = 1 := by
  refine ⟨example_7_7_5_area n, le_antisymm ((ContinuousMap.dist_le zero_le_one).mpr ?_) ?_⟩
  · intro x
    change dist (max (1 - height n * x.val) 0) (0 : ℝ) ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (mul_nonneg (heightPositive n).le x.property.1)) zero_le_one
  simpa [ramp, Real.dist_eq] using
    (ContinuousMap.dist_apply_le_dist (f := ramp n) (g := 0) ⟨0, le_rfl, zero_le_one⟩)
abbrev LeftRampsKeepHeightOneWhileTheirAreasShrink := p252_l47

theorem p252_l54 : areaGap (ramp 6) 0 = 1/14 := by
  rw [(p252_l47 _).1]
  norm_num [reciprocal]
abbrev SeventhRampHasAreaOneFourteenth := p252_l54

theorem example_13_3_5_reverse :
    ¬ TopologicallyStronger areaMetric (inferInstance : MetricSpace curves) := by
  intro stronger
  have limit : Tendsto ramp atTop (𝓝 0) :=
    theorem_13_1_1_v.mp stronger _ _ example_7_7_5_area_limit
  obtain ⟨N, small⟩ := Metric.tendsto_atTop.mp limit 1 zero_lt_one
  exact (small N le_rfl).ne (p252_l47 N).2
abbrev AreaConvergenceDoesNotImplyUniformConvergence := example_13_3_5_reverse

theorem p255_l23 : IsNorm ℝ (fun f : curves => areaGap f 0) ∧
    definition_1_7_3 (fun f : curves => areaGap f 0) = areaGap := by
  apply example_1_7_8 exercise_1_13_a
  · intro a b
    unfold areaGap
    congr 1
    funext t
    simp [pointGap, abs_sub_comm]
  intro c f
  unfold areaGap
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  simp [pointGap, abs_mul, Real.norm_eq_abs]
abbrev AbsoluteAreaIsANormInducingTheIntegralMetric := p255_l23

theorem example_13_5_3 : CompleteSpace curves ∧ ¬ completeFor areaMetric := by
  refine ⟨inferInstance, fun complete => example_13_3_5_reverse ?_⟩
  have supFormula : normMetric (standardNorm ℝ curves) = (inferInstance : MetricSpace curves) :=
    MetricSpace.ext (congrArg Dist.mk (funext fun x => funext fun y => (dist_eq_norm x y).symm))
  have areaFormula : normMetric p255_l23.1 = areaMetric :=
    MetricSpace.ext (congrArg Dist.mk p255_l23.2)
  have comparable := theorem_13_2_2_i (theorem_13_3_2_i example_13_3_5_forward)
  rw [← supFormula, ← areaFormula] at comparable ⊢
  apply theorem_13_2_2_i
  apply theorem_13_3_2_i
  exact (example_13_5_2 (standardNorm ℝ curves) p255_l23.1
    (by rw [supFormula]; exact (inferInstance : CompleteSpace curves))
    (by rwa [areaFormula]) comparable).2
abbrev ComparableNormsAndTheRampsForceAreaIncompleteness := example_13_5_3

end OSearcoid.MetricSpaces.Chapter13
