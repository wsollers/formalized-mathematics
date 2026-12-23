import OSearcoid.MetricSpaces.Chapter07.Functions
import OSearcoid.MetricSpaces.Chapter06.Interleaving

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Bornology Set Filter Metric Chapter06
open scoped Topology ENNReal

abbrev definition_7_4_4 := lp (fun _ : ℕ => ℝ) ∞
abbrev BoundedSequences := definition_7_4_4

theorem example_7_4_4 (x y : BoundedSequences) :
    BoundedFunction (fun i => x i) ∧ ‖x‖ = ⨆ i, |x i| ∧
      dist x y = ⨆ i, |x i - y i| := by
  refine ⟨(boundedIffInfinity _).mpr (lp.memℓp x), ?_, ?_⟩
  · simp only [lp.norm_eq_ciSup, Real.norm_eq_abs]
  rw [dist_eq_norm, lp.norm_eq_ciSup]
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
abbrev SupremumNormAndDistanceOnBoundedSequences := example_7_4_4

abbrev definition_7_4_5_one := lp (fun _ : ℕ => ℝ) 1
abbrev AbsolutelySummableSequences := definition_7_4_5_one
abbrev definition_7_4_5_two := lp (fun _ : ℕ => ℝ) 2
abbrev SquareSummableSequences := definition_7_4_5_two

theorem example_7_4_5_one (x : ℕ → ℝ) :
    Memℓp x 1 ↔ Summable (fun n => |x n|) := by
  rw [memℓp_gen_iff (by simp)]
  simp [Real.norm_eq_abs]
abbrev AbsoluteSummabilityExactlyLpOneMembership := example_7_4_5_one

theorem example_7_4_5_two (x : ℕ → ℝ) :
    Memℓp x 2 ↔ Summable (fun n => |x n| ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [Real.norm_eq_abs, Real.rpow_two]
abbrev SquareSummabilityExactlyLpTwoMembership := example_7_4_5_two

theorem example_7_4_5_norm_one (x : AbsolutelySummableSequences) :
    ‖x‖ = ∑' n, |x n| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by simp) x
abbrev AbsoluteSumIsTheOneNorm := example_7_4_5_norm_one

theorem example_7_4_5_norm_two (x : SquareSummableSequences) :
    ‖x‖ = Real.sqrt (∑' n, |x n| ^ 2) := by
  rw [Real.sqrt_eq_rpow, lp.norm_eq_tsum_rpow (by norm_num)]
  norm_num [Real.norm_eq_abs, Real.rpow_two]
abbrev SquareRootOfSquareSumIsTheTwoNorm := example_7_4_5_norm_two

theorem p125_l28 {p : ℝ≥0∞} {x : ℕ → ℝ} (member : Memℓp x p) : BoundedFunction x :=
  (boundedIffInfinity _).mpr (member.of_exponent_ge le_top)
abbrev SummabilityControlsEveryCoordinate := @p125_l28

theorem example_7_6_2 :
    BoundedFunction (fun n : ℕ => (-1 : ℝ)^(n+1)) ∧
    ¬ CauchySeq (fun n : ℕ => (-1 : ℝ)^(n+1)) := by
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩, fun cauchy =>
    p108_l30.2.2 (cauchySeq_tendsto_of_complete cauchy)⟩
  rintro _ ⟨n, rfl⟩
  simp [abs_pow]
abbrev AlternatingSignsAreBoundedButNotCauchy := example_7_6_2

variable (𝕜 : Type*) [NormedField 𝕜]

def definition_7_6_2_c : Set (lp (fun _ : ℕ => 𝕜) ∞) :=
  {x | ∃ z, Tendsto (fun n => x n) atTop (𝓝 z)}
abbrev ConvergentSequences := @definition_7_6_2_c

def definition_7_6_2_zero : Set (lp (fun _ : ℕ => 𝕜) ∞) :=
  {x | Tendsto (fun n => x n) atTop (𝓝 0)}
abbrev NullSequences := @definition_7_6_2_zero

theorem p127_l11 (x y : lp (fun _ : ℕ => 𝕜) ∞) (a : 𝕜)
    (first : x ∈ definition_7_6_2_c 𝕜) (second : y ∈ definition_7_6_2_c 𝕜) :
    x + y ∈ definition_7_6_2_c 𝕜 ∧ x * y ∈ definition_7_6_2_c 𝕜 ∧
      a • x ∈ definition_7_6_2_c 𝕜 := by
  obtain ⟨s, left⟩ := first
  obtain ⟨t, right⟩ := second
  exact ⟨⟨s+t, left.add right⟩, ⟨s*t, left.mul right⟩,
    ⟨a*s, (tendsto_const_nhds (x := a)).mul left⟩⟩
abbrev ConvergentSequencesClosedUnderPointwiseOperations := @p127_l11

theorem p127_l12 (x y : lp (fun _ : ℕ => 𝕜) ∞) (a : 𝕜)
    (first : x ∈ definition_7_6_2_zero 𝕜) (second : y ∈ definition_7_6_2_zero 𝕜) :
    x + y ∈ definition_7_6_2_zero 𝕜 ∧ x * y ∈ definition_7_6_2_zero 𝕜 ∧
      a • x ∈ definition_7_6_2_zero 𝕜 := by
  change Tendsto (fun n => x n) atTop (𝓝 0) at first
  change Tendsto (fun n => y n) atTop (𝓝 0) at second
  have sumLimit := first.add second
  have productLimit := first.mul second
  have scaledLimit := (tendsto_const_nhds (x := a)).mul first
  rw [zero_add] at sumLimit
  rw [zero_mul] at productLimit
  rw [mul_zero] at scaledLimit
  exact ⟨sumLimit, productLimit, scaledLimit⟩
abbrev NullSequencesClosedUnderPointwiseOperations := @p127_l12

theorem p301_l07 : (1 : BoundedSequences) ∈ definition_7_6_2_c ℝ ∧
    (1 : BoundedSequences) ∉ definition_7_6_2_zero ℝ :=
  ⟨⟨1, tendsto_const_nhds⟩, fun limit => one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) limit)⟩
abbrev ConstantOnesConvergeWithoutVanishing := p301_l07

theorem exercise_7_11_zero : definition_7_6_2_zero ℝ ⊂ definition_7_6_2_c ℝ :=
  ⟨fun _ limit => ⟨0, limit⟩, fun reverse => p301_l07.2 (reverse p301_l07.1)⟩
abbrev NullSequencesFormAProperSubsetOfConvergentSequences := exercise_7_11_zero

def binaryAlternation : BoundedSequences :=
  ⟨weave (fun _ => 0) (fun _ => 1), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    by_cases even : n % 2 = 0 <;> norm_num [weave, even]⟩⟩

theorem p301_l08 : binaryAlternation ∉ definition_7_6_2_c ℝ := by
  rintro ⟨z, limit⟩
  change Tendsto (weave (fun _ => 0) (fun _ => 1)) atTop (𝓝 z) at limit
  have zeros : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 z) := by
    simpa [Function.comp_def] using theorem_6_7_1 limit oddIndices
  have ones : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 z) := by
    simpa [Function.comp_def] using theorem_6_7_1 limit evenIndices
  exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds zeros).trans
    (tendsto_nhds_unique ones tendsto_const_nhds))
abbrev BinaryAlternationHasNoLimit := p301_l08

theorem exercise_7_11_bounded : definition_7_6_2_c ℝ ⊂ univ :=
  ⟨subset_univ _, fun reverse => p301_l08 (reverse (mem_univ _))⟩
abbrev ConvergentSequencesFormAProperSubsetOfBoundedSequences := exercise_7_11_bounded

end OSearcoid.MetricSpaces.Chapter07
