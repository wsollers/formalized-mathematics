import Vasudeva.MetricSpaces.Chapter05.Ascoli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Topology Real Chapter01 Chapter02

def p206_l18 (E : Set ℝ) (u : ℕ → E → ℝ) :=
  ∀ x, ∃ M > 0, ∀ n, |u n x| ≤ M
abbrev PointwiseBoundedSequence := p206_l18

def envelope (u : ℕ → UnitSegment → ℝ) (x : UnitSegment) := ⨆ n, |u n x|

private lemma valueBound {u : ℕ → UnitSegment → ℝ} (bounded : p206_l18 UnitSegment u)
    (n : ℕ) (x : UnitSegment) : |u n x| ≤ envelope u x := by
  obtain ⟨M, _, estimate⟩ := bounded x
  apply le_ciSup _ n
  exact ⟨M, forall_mem_range.mpr estimate⟩

theorem p206_l25 {u : ℕ → UnitSegment → ℝ} (bounded : p206_l18 UnitSegment u)
    (common : UniformEquicontinuous u) : UniformContinuous (envelope u) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε positive
  obtain ⟨δ, radius, controls⟩ := Metric.uniformEquicontinuous_iff.mp common _
    (half_pos positive)
  have oneSide (x y : UnitSegment) (near : dist x y < δ) :
      envelope u x ≤ envelope u y + ε/2 := by
    apply ciSup_le
    intro n
    have small := controls x y near n
    rw [Real.dist_eq] at small
    have triangle := abs_add_le (u n x - u n y) (u n y)
    rw [sub_add_cancel] at triangle
    linarith [valueBound bounded n y]
  refine ⟨δ, radius, fun {x y} near => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [oneSide x y near, oneSide y x (by rwa [dist_comm])]
abbrev ContinuousAbsoluteEnvelope := @p206_l25

theorem exercise_5_6_21 {u : ℕ → UnitSegment → ℝ} (bounded : p206_l18 UnitSegment u)
    (common : UniformEquicontinuous u) : ∃ M > 0, ∀ n x, |u n x| ≤ M := by
  obtain ⟨x, _, largest⟩ := isCompact_univ.exists_isMaxOn ⟨origin, mem_univ _⟩
    (p206_l25 bounded common).continuous.continuousOn
  exact ⟨max (envelope u x) 1, zero_lt_one.trans_le (le_max_right _ _),
    fun n y => (valueBound bounded n y).trans
      ((largest (mem_univ y)).trans (le_max_left _ _))⟩
abbrev CommonModulusMakesBoundsUniform := @exercise_5_6_21

def harmonics (n : ℕ) (x : Icc (-π) π) := Real.sin (((n : ℝ)+1)*x.val)

theorem exercise_5_6_22_bound : ∀ n x, |harmonics n x| ≤ 1 :=
  fun _ _ => Real.abs_sin_le_one _
abbrev SineFamilyBound := exercise_5_6_22_bound

theorem p206_l35 {δ : ℝ} (positive : 0 < δ) :
    ∃ n, ∃ x y : Icc (-π) π, dist x y < δ ∧ dist (harmonics n x) (harmonics n y) = 2 := by
  obtain ⟨n, small⟩ := smallRadius (div_pos positive Real.pi_pos)
  let t := π * stepRadius n / 2
  have unit := (p177_l07.1 n).2
  have twice : 2*t < δ := by
    have product := (lt_div_iff₀ Real.pi_pos).mp small
    unfold t
    linarith
  have nonnegative : 0 ≤ t := (half_pos (mul_pos Real.pi_pos (radiusPositive n))).le
  have upper : t ≤ π := by
    unfold t
    linarith [mul_le_mul_of_nonneg_left unit Real.pi_pos.le, Real.pi_pos]
  have angle : ((n : ℝ)+1)*t = π/2 := by unfold t stepRadius; field_simp
  refine ⟨n, ⟨-t, by constructor <;> linarith⟩, ⟨t, by constructor <;> linarith⟩, ?_, ?_⟩
  · change dist (-t) t < δ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  norm_num [harmonics, mul_neg, angle, Real.sin_neg, Real.sin_pi_div_two, Real.dist_eq]
abbrev OppositeSineExtremaArbitrarilyClose := @p206_l35

theorem exercise_5_6_22_failure : ¬UniformEquicontinuous harmonics := by
  intro common
  obtain ⟨δ, positive, estimate⟩ := Metric.uniformEquicontinuous_iff.mp common 2 (by norm_num)
  obtain ⟨n, x, y, near, extremes⟩ := p206_l35 positive
  exact extremes.not_lt (estimate x y near n)
abbrev SinesLackCommonModulus := exercise_5_6_22_failure

def rationalPeaks (n : ℕ) (x : UnitSegment) :=
  x.val^2 / (x.val^2 + (1-((n : ℝ)+1)*x.val)^2)

theorem exercise_5_6_23_bound : ∀ n x, |rationalPeaks n x| ≤ 1 := by
  intro n x
  by_cases zero : x.val = 0
  · simp [rationalPeaks, zero]
  unfold rationalPeaks
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  simpa using le_add_of_nonneg_right (a := x.val^2) (sq_nonneg (1-((n : ℝ)+1)*x.val))
abbrev RationalPeakFamilyBound := exercise_5_6_23_bound

theorem p207_l02 (n : ℕ) :
    rationalPeaks n (reciprocalPoint n) = 1 ∧ rationalPeaks n origin = 0 := by
  have cancel : ((n : ℝ)+1)*stepRadius n = 1 := by unfold stepRadius; field_simp
  simp [rationalPeaks, reciprocalPoint, origin, cancel, (radiusPositive n).ne']
abbrev MovingRationalExtremes := p207_l02

theorem exercise_5_6_23_failure : ¬UniformEquicontinuous rationalPeaks := by
  intro common
  obtain ⟨δ, radius, estimate⟩ := Metric.uniformEquicontinuous_iff.mp common 1 zero_lt_one
  obtain ⟨n, small⟩ := smallRadius radius
  have near := estimate (reciprocalPoint n) origin (by
    simpa [Subtype.dist_eq, Real.dist_eq, reciprocalPoint, origin,
      abs_of_pos (radiusPositive n)] using small) n
  norm_num [(p207_l02 n).1, (p207_l02 n).2, Real.dist_eq] at near
abbrev RationalPeaksLackCommonModulus := exercise_5_6_23_failure

end Vasudeva.MetricSpaces.Chapter05
