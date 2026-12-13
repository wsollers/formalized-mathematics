import Bruckner.ElementaryRealAnalysis.Chapter10.FejerEstimates
import Mathlib.Analysis.Normed.Group.Bounded

/-! Theorem 10.36. Use the same near-field cutoff and tail bound for
every evaluation point, then descend to the original closed interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set Real MeasureTheory
open scoped Topology

variable {f : ℝ → ℝ}

theorem p658_l04 (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    (n : ℕ) (x : ℝ) :
    π * |FejerMean f n x - f x| ≤
      ∫ t in (0 : ℝ)..π, |f (x + t) + f (x - t) - 2 * f x| * FejerKernel n t := by
  let v (t : ℝ) := f (x + t) + f (x - t)
  have hv : Continuous v := (hc.comp (continuous_const.add continuous_id)).add
    (hc.comp (continuous_const.sub continuous_id))
  have he : π * (FejerMean f n x - f x) =
      ∫ t in (0 : ℝ)..π, (v t - 2 * f x) * FejerKernel n t := by
    simp_rw [show ∀ t, (v t - 2 * f x) * FejerKernel n t =
      v t * FejerKernel n t - 2 * f x * FejerKernel n t from fun t => sub_mul _ _ _]
    rw [intervalIntegral.integral_sub (f := fun t => v t * FejerKernel n t) (g := fun t => 2 * f x * FejerKernel n t) ((hv.mul (fejerContinuous n)).intervalIntegrable _ _)
      ((continuous_const.mul (fejerContinuous n)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, fejerMass, fejerIntegral hc hp]
    change π * (1 / π * (∫ t in (0 : ℝ)..π, v t * FejerKernel n t) - f x) = _
    field_simp [pi_ne_zero]
    <;> ring
  calc
    π * |FejerMean f n x - f x| = |π * (FejerMean f n x - f x)| := by
      rw [abs_mul, abs_of_pos pi_pos]
    _ = |∫ t in (0 : ℝ)..π, (v t - 2 * f x) * FejerKernel n t| := congrArg abs he
    _ ≤ ∫ t in (0 : ℝ)..π, |(v t - 2 * f x) * FejerKernel n t| :=
      intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [abs_mul, abs_of_nonneg (fejerNonneg n t)]

abbrev FourierMeanErrorBySymmetricIncrements := @p658_l04

private theorem farBound (hc : Continuous f) {M δ : ℝ} (hb : ∀ z, |f z| ≤ M)
    (hd : 0 < δ) (hdπ : δ ≤ π) (n : ℕ) (x : ℝ) :
    (∫ t in δ..π, |f (x + t) + f (x - t) - 2 * f x| * FejerKernel n t) ≤
      FejerTailSup δ n * ((π - δ) * (4 * M)) := by
  let u (t : ℝ) := f (x + t) + f (x - t) - 2 * f x
  have hu : Continuous u := ((hc.comp (continuous_const.add continuous_id)).add
    (hc.comp (continuous_const.sub continuous_id))).sub continuous_const
  have hn : 0 ≤ FejerTailSup δ n := (fejerNonneg n δ).trans
    (((p658_l23 hd hdπ).1 n).2 (mem_image_of_mem _ (left_mem_Icc.mpr hdπ)))
  refine (p658_l24_corrected n hu hd hdπ).trans (mul_le_mul_of_nonneg_left ?_ hn)
  have hi : (∫ t in δ..π, |u t|) ≤ ∫ _t in δ..π, 4 * M := by
    refine intervalIntegral.integral_mono_on hdπ (hu.abs.intervalIntegrable _ _) intervalIntegrable_const ?_
    intro t _
    unfold u
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (f (x + t)) (f (x - t)), hb (x + t), hb (x - t), hb x]
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hi

theorem p658_l30 (hc : Continuous f) (hp : Function.Periodic f (2 * π)) :
    Chapter09.UniformLimitOn (FejerMean f) f Set.univ := by
  refine (Chapter09.definition_9_9_iff ..).mpr fun ε hε => ?_
  obtain ⟨δ, ⟨hd, hdπ⟩, hs⟩ := p657_l29 hc hp hε
  obtain ⟨M, hb⟩ := (hp.isBounded_of_continuous (by positivity) hc).exists_norm_le
  have hM (z : ℝ) : |f z| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hb _ (mem_range_self z)
  have ht := ((p658_l23 hd hdπ.le).2).mul_const ((π - δ) * (4 * M))
  rw [zero_mul] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show 0 < ε * (π / 2) by positivity)))
  refine ⟨N, fun n hn x _ => ?_⟩
  let u (t : ℝ) := f (x + t) + f (x - t) - 2 * f x
  have hu : Continuous u := ((hc.comp (continuous_const.add continuous_id)).add
    (hc.comp (continuous_const.sub continuous_id))).sub continuous_const
  have hi := (hu.abs.mul (fejerContinuous n)).intervalIntegrable (μ := volume)
  have he := p658_l04 hc hp n x
  change π * |FejerMean f n x - f x| ≤ ∫ t in (0 : ℝ)..π, ((fun t => |u t|) * FejerKernel n) t at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ π)] at he
  have h₁ := p658_l16 n hu hd.le hdπ.le hε.le (fun t h => (hs x t h).le)
  have h₂ := (farBound hc hM hd hdπ.le n x).trans_lt (hN n hn)
  apply lt_of_mul_lt_mul_left _ pi_pos.le
  exact he.trans_lt ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (by ring))

abbrev PeriodicFourierMeansConvergeUniformlyOnTheLine := @p658_l30

theorem fejerPeriodic (hc : Continuous f) (hp : Function.Periodic f (2 * π)) :
    Chapter09.UniformLimitOn (FejerMean f) f Set.univ :=
  p658_l30 hc hp

private theorem partialEq {g : ℝ → ℝ} (he : EqOn g f (Icc (-π) π)) :
    FourierPartial g = FourierPartial f := by
  have h (w : ℝ → ℝ) :
      (∫ t in -π..π, g t * w t) = ∫ t in -π..π, f t * w t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_lt_self pi_pos).le]
    exact fun t ht => by dsimp only; rw [he ht]
  have ha : CosineCoeff g = CosineCoeff f :=
    funext fun j => congrArg ((1 / π) * ·) (h fun t => cos (j * t))
  have hb : SineCoeff g = SineCoeff f :=
    funext fun j => congrArg ((1 / π) * ·) (h fun t => sin (j * t))
  rw [FourierPartial, definition_10_35, ha, hb]

theorem theorem_10_36 (hc : ContinuousOn f (Icc (-π) π)) (he : f (-π) = f π) :
    Chapter09.UniformLimitOn (FejerMean f) f (Icc (-π) π) := by
  obtain ⟨g, hg, hp, hgf⟩ := p656_l11 hc he
  have hm : FejerMean g = FejerMean f := by
    funext n x
    unfold FejerMean p656_l20
    rw [partialEq hgf]
  rw [← hm]
  exact ((fejerPeriodic hg hp).mono (subset_univ _)).congr_right hgf

abbrev FejerUniformConvergenceForMatchingEndpoints := @theorem_10_36

end Bruckner.ElementaryRealAnalysis.Chapter10
