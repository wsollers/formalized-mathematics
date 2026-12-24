import Zorich.MathematicalAnalysis2.Chapter10.Norms
import Zorich.MathematicalAnalysis2.Chapter09.UniformCompleteness
import Mathlib.Analysis.RCLike.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology MeasureTheory
open Zorich.MathematicalAnalysis2.Chapter09
open Zorich.MathematicalAnalysis1.Chapter06

variable {a b p : ℝ} {K : Type} [RCLike K]

abbrev ScalarCurve (K : Type) [RCLike K] (a b : ℝ) := C(↥(Icc a b), K)

-- PDF 61:32–37. The supremum of the absolute values is attained.
def formula_10_11 (f : ScalarCurve K a b) := ‖f‖

theorem p061_l35 (order : a ≤ b) (f : ScalarCurve K a b) :
    IsGreatest (range fun x => ‖f x‖) (formula_10_11 f) := by
  have inhabited : (univ : Set (↥(Icc a b))).Nonempty :=
    ⟨⟨a, left_mem_Icc.mpr order⟩, mem_univ _⟩
  obtain ⟨x, _, largest⟩ := isCompact_univ.exists_isMaxOn inhabited f.continuous.norm.continuousOn
  have bound := (ContinuousMap.norm_le f (norm_nonneg (f x))).mpr fun y => largest (mem_univ y)
  exact ⟨⟨x, le_antisymm (f.norm_coe_le_norm x) bound⟩,
    by rintro _ ⟨y, rfl⟩; exact f.norm_coe_le_norm y⟩

-- PDF 61:38–40. The induced distance is the uniform metric of §9.5.
theorem p061_l38 (K : Type) [RCLike K] (a b : ℝ) :
    definition_10_1_1 K (formula_10_11 (K := K) (a := a) (b := b)) :=
  definition_10_1_1.ofNormedSpace K _

theorem p061_l39 (f g : ScalarCurve K a b) :
    formula_10_3 formula_10_11 f g = dist f g := (dist_eq_norm f g).symm

-- Apply the real uniform completeness theorem to each scalar
-- component. This covers both real and complex functions.
private theorem componentLimit (order : a ≤ b) (u : ℕ → ScalarCurve K a b)
    (cauchy : CauchySeq u) (part : K →+ ℝ) (continuous : Continuous part)
    (bounded : ∀ z, |part z| ≤ ‖z‖) :
    ∃ v : SegmentFunction a b, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, |part (u n x) - v x| < ε := by
  let w := fun n => (⟨fun x => part (u n x), continuous.comp (u n).continuous⟩ : SegmentFunction a b)
  have component : CauchySeq w := by
    apply (p039_l06 order _).mpr
    intro ε positive
    obtain ⟨N, small⟩ := (definition_9_5_1 u).mp cauchy ε positive
    refine ⟨N, fun m hm n hn x => ?_⟩
    change |part (u m x) - part (u n x)| < _
    rw [← map_sub]
    exact (bounded _).trans_lt (((u m - u n).norm_coe_le_norm x).trans_lt
      (by rw [← dist_eq_norm]; exact small m hm n hn))
  obtain ⟨v, limit⟩ := (definition_9_5_3 _).mp (example_9_5_4 order) w component
  refine ⟨v, fun ε positive => ?_⟩
  obtain ⟨N, small⟩ := Metric.tendsto_atTop.mp limit ε positive
  exact ⟨N, fun n hn x => ((p020_l24 order (w n) v).2 ⟨x, rfl⟩).trans_lt (small n hn)⟩

theorem example_10_1_8 (K : Type) [RCLike K] (order : a ≤ b) :
    definition_10_1_4 (p061_l38 K a b) := by
  apply (banachCriterion _).mpr
  intro u cauchy
  have uniform : CauchySeq u := by
    apply (definition_9_5_1 u).mpr
    simpa only [dist_eq_norm, formula_10_11] using cauchy
  obtain ⟨v, realPart⟩ := componentLimit order u uniform RCLike.re RCLike.continuous_re
    RCLike.abs_re_le_norm
  obtain ⟨w, imaginaryPart⟩ := componentLimit order u uniform RCLike.im RCLike.continuous_im
    RCLike.abs_im_le_norm
  let f : ScalarCurve K a b := ⟨fun x => (v x : K) + (w x : K) * RCLike.I,
    (RCLike.continuous_ofReal.comp v.continuous).add
      ((RCLike.continuous_ofReal.comp w.continuous).mul continuous_const)⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε positive => ?_⟩
  have third : 0 < ε/3 := by positivity
  obtain ⟨M, smallRe⟩ := realPart _ third
  obtain ⟨N, smallIm⟩ := imaginaryPart _ third
  refine ⟨max M N, fun n late => ?_⟩
  rw [Real.dist_eq, sub_zero, formula_10_11, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (show 0 ≤ 2*(ε/3) by positivity)).mpr ?_)
    (by linarith)
  intro x
  have first := smallRe n ((le_max_left _ _).trans late) x
  have second := smallIm n ((le_max_right _ _).trans late) x
  let z := u n x
  have split : (u n - f) x = ((RCLike.re z - v x : ℝ) : K) +
      ((RCLike.im z - w x : ℝ) : K) * RCLike.I := by
    change z - ((v x : K) + (w x : K) * RCLike.I) = _
    rw [RCLike.ofReal_sub, RCLike.ofReal_sub]
    linear_combination -RCLike.re_add_im z
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
  have bound := mul_le_of_le_one_right (abs_nonneg (RCLike.im z - w x))
    (show ‖(RCLike.I : K)‖ ≤ 1 by rw [RCLike.norm_I]; split <;> simp)
  change |RCLike.re z - v x| < ε/3 at first
  change |RCLike.im z - w x| < ε/3 at second
  linarith

-- PDF 61:42–49. Apply the integral metric of §9.1 to the real
-- magnitude of the function and zero.
def magnitudes (f : ScalarCurve K a b) : SegmentFunction a b :=
  ⟨fun x => ‖f x‖, f.continuous.norm⟩

def formula_10_12 (p : ℝ) (f : ScalarCurve K a b) :=
  powerMean (onSegment (magnitudes f)) p a b

theorem magnitudeValue (f : ScalarCurve K a b) (t : ℝ) (ht : t ∈ Icc a b) :
    onSegment (magnitudes f) t = ‖f ⟨t, ht⟩‖ := onSegment_value _ ⟨t, ht⟩

theorem magnitudeIntegral (p : ℝ) (ab : a < b) (f : ScalarCurve K a b) :
    formula_10_12 p f = p020_l40 a b p (onSegment (magnitudes f)) (onSegment (0 : SegmentFunction a b)) := by
  unfold formula_10_12 p020_l40 powerMean
  apply congrArg (fun r : ℝ => r ^ (1 / p))
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ab.le] at ht
  simp [Pi.sub_apply, show onSegment (0 : SegmentFunction a b) t = 0 from
    onSegment_value _ ⟨t, ht⟩]

theorem example_10_1_9 (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p) :
    definition_10_1_1 K (formula_10_12 (K := K) (a := a) (b := b) p) := by
  have positive := zero_lt_one.trans_le hp
  have proper (f : ScalarCurve K a b) :=
    corollary_6_1_1 ab (onSegment_continuous (magnitudes f))
  refine ⟨fun f => ?_, fun c f => ?_, fun f g => ?_⟩
  · rw [magnitudeIntegral p ab, (example_9_1_8 ab hp).zero]
    constructor
    · intro zero
      apply ContinuousMap.ext
      intro x
      exact norm_eq_zero.mp (DFunLike.congr_fun zero x)
    rintro rfl
    exact ContinuousMap.ext fun _ => by simp [magnitudes]
  · unfold formula_10_12 powerMean
    have scale : (∫ t in a..b, |onSegment (magnitudes (c • f)) t|^p) =
        ‖c‖^p * (∫ t in a..b, |onSegment (magnitudes f) t|^p) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ab.le] at ht
      dsimp only
      rw [magnitudeValue _ _ ht, magnitudeValue _ _ ht, ContinuousMap.smul_apply, norm_smul,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), abs_of_nonneg (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [scale, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (intervalIntegral.integral_nonneg ab.le fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      one_div, Real.rpow_rpow_inv (norm_nonneg c) positive.ne']
  refine le_trans ?_ (exercise_6_2_4_c (proper f) (proper g) hp)
  have integrable {h : ℝ → ℝ} (continuous : ContinuousOn h (Icc a b)) :
      IntervalIntegrable (fun t => |h t|^p) volume a b :=
    (continuous.abs.rpow_const fun _ _ => Or.inr positive.le).intervalIntegrable_of_Icc ab.le
  unfold formula_10_12 powerMean
  apply Real.rpow_le_rpow
  · exact intervalIntegral.integral_nonneg ab.le fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  · apply intervalIntegral.integral_mono_on ab.le (integrable (onSegment_continuous _))
      (integrable ((onSegment_continuous _).add (onSegment_continuous _)))
    intro t ht
    apply Real.rpow_le_rpow (abs_nonneg _) _ positive.le
    rw [Pi.add_apply, magnitudeValue _ _ ht, magnitudeValue _ _ ht, magnitudeValue _ _ ht,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_add_le _ _
  positivity

theorem p061_l49 (ab : a < b) (f : ScalarCurve K a b) :
    Tendsto (fun p => formula_10_12 p f) atTop (𝓝 (formula_10_11 f)) := by
  have attained : IsGreatest (range fun x => |magnitudes f x - (0 : SegmentFunction a b) x|)
      (formula_10_11 f) := by
    simpa [magnitudes, abs_of_nonneg (norm_nonneg _)] using p061_l35 ab.le f
  have same := attained.unique (p020_l24 ab.le (magnitudes f) 0)
  rw [same]
  exact (p021_l10 ab (magnitudes f) 0).congr'
    (Eventually.of_forall fun p => (magnitudeIntegral p ab f).symm)

abbrev MaximumFunctionNorm := @formula_10_11
abbrev AttainedFunctionNorm := @p061_l35
abbrev MaximumFunctionNormAxioms := @p061_l38
abbrev UniformDistanceFromNorm := @p061_l39
abbrev CompleteUniformFunctionNorm := @example_10_1_8
abbrev IntegralFunctionNorm := @formula_10_12
abbrev IntegralFunctionNormAxioms := @example_10_1_9
abbrev IntegralFunctionNormAtInfinity := @p061_l49

end
end Zorich.MathematicalAnalysis2.Chapter10
