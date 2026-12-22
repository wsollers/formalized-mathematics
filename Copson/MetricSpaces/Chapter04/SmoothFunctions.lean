import Copson.MetricSpaces.Chapter04.UniformFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Filter Set Topology
namespace Copson.MetricSpaces.Chapter04
open Chapter02

variable {a b : ℝ} {ordered : a ≤ b}

def initialValue (f : SmoothInterval ordered) := f.val ⟨a, left_mem_Icc.mpr ordered⟩

def smoothDistance (f g : SmoothInterval ordered) :=
  dist (initialValue f) (initialValue g) + dist (derivativeTrace ordered f) (derivativeTrace ordered g)

theorem p063_l27 (ordered : a ≤ b) : IsMetric (smoothDistance (ordered := ordered)) := by
  change IsMetric (fun f g : SmoothInterval ordered => smoothDistance f g)
  simpa only [smoothDistance, initialValue, Real.dist_eq, Chapter01.p007_l14]
    using exercise_2_3 ordered
abbrev SmoothIntervalMetric := @p063_l27

private lemma realizeData (value : ℝ) (slope : C(Icc a b, ℝ))
    (degenerate : a = b → slope = 0) :
    ∃ f : SmoothInterval ordered, initialValue f = value ∧ derivativeTrace ordered f = slope := by
  let extension := extendInterval ordered slope
  have continuous : Continuous extension := slope.continuous.comp continuous_projIcc
  let primitive := fun x => value + ∫ t in a..x, extension t
  let trace : Icc a b → ℝ := fun t => primitive t
  have agrees : EqOn (extendInterval ordered trace) primitive (Icc a b) := by
    intro t member
    simp [extendInterval, projIcc_of_mem _ member, trace]
  have derives (x : ℝ) (member : x ∈ Icc a b) :
      HasDerivWithinAt (extendInterval ordered trace) (extension x) (Icc a b) x :=
    ((continuous.integral_hasStrictDerivAt a x).hasDerivAt.const_add value).hasDerivWithinAt.congr_of_mem
      agrees member
  have equal : EqOn (derivWithin (extendInterval ordered trace) (Icc a b)) extension (Icc a b) := by
    intro x member
    rcases ordered.eq_or_lt with same | strict
    · have constant : EqOn (extendInterval ordered trace) (fun _ => value) (Icc a b) := by
        intro t inside
        rw [agrees inside, show t = a from le_antisymm (inside.2.trans_eq same.symm) inside.1]
        simp [primitive]
      rw [derivWithin_congr constant (constant member)]
      unfold extension
      rw [degenerate same]
      simp [extendInterval]
    · exact (derives x member).derivWithin (uniqueDiffOn_Icc strict x member)
  let f : SmoothInterval ordered :=
    ⟨trace, fun x member => (derives x member).differentiableWithinAt,
      continuous.continuousOn.congr equal⟩
  refine ⟨f, by simp [initialValue, f, trace, primitive], ContinuousMap.ext fun t => ?_⟩
  change derivWithin (extendInterval ordered trace) (Icc a b) t.val = slope t
  rw [equal t.property]
  simp [extension, extendInterval]

private lemma pointwiseControl (f g : SmoothInterval ordered) (t : Icc a b) :
    dist (f.val t) (g.val t) ≤ dist (initialValue f) (initialValue g) +
      dist (derivativeTrace ordered f) (derivativeTrace ordered g) * (b - a) := by
  let error := fun x => extendInterval ordered f.val x - extendInterval ordered g.val x
  let bound := dist (derivativeTrace ordered f) (derivativeTrace ordered g)
  have slope (x : ℝ) (member : x ∈ Ico a b) :
      ‖derivWithin (extendInterval ordered f.val) (Icc a b) x -
        derivWithin (extendInterval ordered g.val) (Icc a b) x‖ ≤ bound := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := derivativeTrace ordered f)
      (g := derivativeTrace ordered g) ⟨x, Ico_subset_Icc_self member⟩
  have variation : ‖error t - error a‖ ≤ bound * (t.val - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x member => (f.property.1 x member).hasDerivWithinAt.sub
        (g.property.1 x member).hasDerivWithinAt) slope _ t.property
  have estimate : ‖error t‖ ≤ ‖error a‖ + bound * (b - a) := by
    have increase := mul_le_mul_of_nonneg_left (show t.val - a ≤ b - a by linarith [t.property.2])
      (show 0 ≤ bound from dist_nonneg)
    linarith [norm_sub_norm_le (error t) (error a)]
  simpa only [dist_eq_norm, error, extendInterval, Function.comp_apply, projIcc_val, projIcc_left,
    initialValue, bound] using estimate

theorem p063_l32 (terms : ℕ → SmoothInterval ordered)
    (cauchy : CauchyFor smoothDistance terms) :
    ∃ limit : SmoothInterval ordered,
      TendstoUniformly (fun n => (terms n).val) limit.val atTop ∧
      TendstoUniformly (fun n t => derivativeTrace ordered (terms n) t)
        (derivativeTrace ordered limit) atTop ∧
      Tendsto (fun n => smoothDistance (terms n) limit) atTop (𝓝 0) := by
  let data := fun n => (initialValue (terms n), derivativeTrace ordered (terms n))
  have dataCauchy : CauchySeq data := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨start, bound⟩ := cauchy ε positive
    refine ⟨start, fun m lateM n lateN => ?_⟩
    rw [Prod.dist_eq]
    exact (max_le (le_add_of_nonneg_right dist_nonneg)
      (le_add_of_nonneg_left dist_nonneg)).trans_lt (bound m lateM n lateN)
  obtain ⟨⟨value, slope⟩, converges⟩ := cauchySeq_tendsto_of_complete dataCauchy
  have slopes : Tendsto (fun n => derivativeTrace ordered (terms n)) atTop (𝓝 slope) :=
    converges.snd_nhds
  have degenerate (same : a = b) : slope = 0 := by
    apply tendsto_nhds_unique slopes
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    apply ContinuousMap.ext
    intro t
    let f := (terms n).val
    have constant : extendInterval ordered f = fun _ => f t := by
      funext x
      apply congrArg f
      apply Subtype.ext
      exact (le_antisymm ((projIcc a b ordered x).property.2.trans_eq same.symm)
        (projIcc a b ordered x).property.1).trans
          (le_antisymm (t.property.2.trans_eq same.symm) t.property.1).symm
    change 0 = derivWithin (extendInterval ordered f) (Icc a b) t.val
    rw [constant]
    simp
  obtain ⟨limit, initial, derivative⟩ := realizeData (ordered := ordered) value slope degenerate
  rw [← derivative] at slopes
  have values : Tendsto (fun n => initialValue (terms n)) atTop (𝓝 (initialValue limit)) := by
    rw [initial]
    exact converges.fst_nhds
  have initialErrors := tendsto_iff_dist_tendsto_zero.mp values
  have slopeErrors := tendsto_iff_dist_tendsto_zero.mp slopes
  refine ⟨limit, ?_, ContinuousMap.tendsto_iff_tendstoUniformly.mp slopes, ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε positive
    have small := initialErrors.add (slopeErrors.mul_const (b - a))
    rw [zero_mul, add_zero] at small
    filter_upwards [small.eventually (gt_mem_nhds positive)] with n near t
    rw [dist_comm]
    exact (pointwiseControl (terms n) limit t).trans_lt near
  · simpa only [smoothDistance, add_zero] using initialErrors.add slopeErrors
abbrev UniformFunctionAndDerivativeLimits := @p063_l32

theorem p063_l31 (ordered : a ≤ b) : CompleteFor (smoothDistance (ordered := ordered)) := by
  intro terms cauchy
  obtain ⟨limit, _, _, converges⟩ := p063_l32 terms cauchy
  exact ⟨limit, converges⟩
abbrev CompleteSmoothInterval := @p063_l31

end Copson.MetricSpaces.Chapter04
