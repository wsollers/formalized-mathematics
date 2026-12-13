import Bruckner.ElementaryRealAnalysis.Chapter10.FourierConvolution
import Bruckner.ElementaryRealAnalysis.Chapter10.FourierKernels
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-! §10.8.3. Control the near part by uniform continuity, and the
remaining part by uniform decay of the kernels away from zero. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set Real MeasureTheory
open scoped Topology

variable {f : ℝ → ℝ} {δ ε : ℝ}

theorem p656_l11 (hc : ContinuousOn f (Icc (-π) π)) (he : f (-π) = f π) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g (2 * π) ∧ EqOn g f (Icc (-π) π) := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have he' : -π + 2 * π = π := by ring
  let F := AddCircle.liftIco (2 * π) (-π) f
  have hF : Continuous F := AddCircle.liftIco_continuous
    (by rwa [he'] : f (-π) = f (-π + 2 * π)) (by rwa [he'])
  let g (x : ℝ) := F (x : AddCircle (2 * π))
  have hp : Function.Periodic g (2 * π) := by
    intro x
    exact congrArg F (AddCircle.coe_add_period (2 * π) x)
  have hag : EqOn g f (Ico (-π) π) := by
    intro x hx
    exact AddCircle.liftIco_coe_apply (by rwa [he'] : x ∈ Ico (-π) (-π + 2 * π))
  refine ⟨g, hF.comp (AddCircle.continuous_mk' _), hp, fun x hx => ?_⟩
  rcases hx.2.eq_or_lt with h | h
  · subst x
    have hper := hp (-π)
    rw [he'] at hper
    exact hper.trans ((hag (left_mem_Ico.mpr (neg_lt_self pi_pos))).trans he)
  exact hag ⟨hx.1, h⟩

abbrev ExtendMatchingEndpointsContinuouslyAndPeriodically := @p656_l11

theorem p657_l29 (hc : Continuous f) (hp : Function.Periodic f (2 * π)) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) π, ∀ x : ℝ, ∀ t ∈ Icc 0 δ,
      |f (x + t) + f (x - t) - 2 * f x| < ε := by
  have hu := (isCompact_Icc (a := -π) (b := 3 * π)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨δ, hd, hδ⟩ := exists_between (lt_min hη pi_pos)
  obtain ⟨hηδ, hπδ⟩ := lt_min_iff.mp hδ
  refine ⟨δ, ⟨hd, hπδ⟩, fun x t ht => ?_⟩
  have hper : 0 < 2 * π := by positivity
  let k := toIcoDiv hper 0 x
  let y := x - k • (2 * π)
  have hy : y ∈ Ico (0 : ℝ) (0 + 2 * π) := sub_toIcoDiv_zsmul_mem_Ico hper 0 x
  have hy' : y ∈ Icc (-π) (3 * π) := ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, pi_pos]⟩
  have ha := h (y + t) ⟨by linarith [ht.1, hy'.1], by linarith [ht.2, hy.2]⟩ y hy'
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]; exact ht.2.trans_lt hηδ)
  have hb := h (y - t) ⟨by linarith [ht.2, hy.1], by linarith [ht.1, hy'.2]⟩ y hy'
    (by rw [Real.dist_eq, show y - t - y = -t by ring, abs_neg, abs_of_nonneg ht.1]
        exact ht.2.trans_lt hηδ)
  rw [Real.dist_eq, show y + t = x + t - k • (2 * π) by unfold y; ring,
    hp.sub_zsmul_eq k, show f y = f x from hp.sub_zsmul_eq k] at ha
  rw [Real.dist_eq, show y - t = x - t - k • (2 * π) by unfold y; ring,
    hp.sub_zsmul_eq k, show f y = f x from hp.sub_zsmul_eq k] at hb
  rw [show f (x + t) + f (x - t) - 2 * f x = (f (x + t) - f x) + (f (x - t) - f x) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

abbrev UniformSmallnessOfSymmetricIncrements := @p657_l29

theorem p657_l32 (n : ℕ) (v : ℝ) :
    (2 / π) * (∫ t in (0 : ℝ)..π, v * FejerKernel n t) = v := by
  rw [intervalIntegral.integral_const_mul, fejerMass]
  field_simp [pi_ne_zero]

abbrev FejerKernelReproducesConstants := p657_l32

def p658_l22 (δ : ℝ) (n : ℕ) := sSup (FejerKernel n '' Icc δ π)

abbrev FejerTailSup := p658_l22

theorem p658_l23 (hd : 0 < δ) (hdπ : δ ≤ π) :
    (∀ n, IsGreatest (FejerKernel n '' Icc δ π) (FejerTailSup δ n)) ∧
    Tendsto (FejerTailSup δ) atTop (𝓝 0) := by
  have hm (n : ℕ) : IsGreatest (FejerKernel n '' Icc δ π) (FejerTailSup δ n) := by
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hdπ)
      (fejerContinuous n).continuousOn
    have hg : IsGreatest (FejerKernel n '' Icc δ π) (FejerKernel n t) :=
      ⟨mem_image_of_mem _ ht, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
    rw [FejerTailSup, p658_l22, hg.csSup_eq]
    exact hg
  refine ⟨hm, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (π ^ 2 / (2 * δ ^ 2)) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (π ^ 2 / (2 * δ ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (fejerNonneg n δ).trans ((hm n).2 (mem_image_of_mem _ (left_mem_Icc.mpr hdπ)))) ?_
  intro n
  obtain ⟨t, ht, he⟩ := (hm n).1
  rw [← he]
  refine (fejerBound n (hd.trans_le ht.1) ht.2).trans ?_
  dsimp only
  rw [div_mul_div_comm, mul_one, show 2 * δ ^ 2 * ((n : ℝ) + 1) =
    2 * ((n : ℝ) + 1) * δ ^ 2 by ring]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le ht.1 2) (by positivity))

abbrev FejerKernelSupremaVanishAwayFromZero := @p658_l23

theorem p658_l16 (n : ℕ) {u : ℝ → ℝ} (hu : Continuous u)
    (hd : 0 ≤ δ) (hdπ : δ ≤ π) (hε : 0 ≤ ε) (hs : ∀ t ∈ Icc 0 δ, |u t| ≤ ε) :
    (∫ t in (0 : ℝ)..δ, |u t| * FejerKernel n t) ≤ ε * (π / 2) := by
  have h := intervalIntegral.integral_mono_on hd
    ((hu.abs.mul (fejerContinuous n)).intervalIntegrable (μ := volume) _ _)
    (((continuous_const (y := ε)).mul (fejerContinuous n)).intervalIntegrable (μ := volume) _ _)
    (fun t ht => mul_le_mul_of_nonneg_right (hs t ht) (fejerNonneg n t))
  simp only [Pi.mul_apply] at h
  rw [intervalIntegral.integral_const_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hε)
  rw [← fejerMass n, ← intervalIntegral.integral_add_adjacent_intervals
    ((fejerContinuous n).intervalIntegrable (μ := volume) 0 δ)
    ((fejerContinuous n).intervalIntegrable (μ := volume) δ π)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hdπ (fejerNonneg n))

abbrev NearIntegralControlledByKernelMass := @p658_l16

theorem p658_l24_corrected (n : ℕ) {u : ℝ → ℝ} (hu : Continuous u)
    (hd : 0 < δ) (hdπ : δ ≤ π) :
    (∫ t in δ..π, |u t| * FejerKernel n t) ≤
      FejerTailSup δ n * ∫ t in δ..π, |u t| := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hdπ
    ((hu.abs.mul (fejerContinuous n)).intervalIntegrable _ _)
    ((continuous_const.mul hu.abs).intervalIntegrable _ _) ?_
  intro t ht
  rw [mul_comm (FejerTailSup δ n)]
  exact mul_le_mul_of_nonneg_left (((p658_l23 hd hdπ).1 n).2 (mem_image_of_mem _ ht)) (abs_nonneg _)

abbrev FarIntegralUsesTheTailSupremumWithoutExtraTolerance := @p658_l24_corrected

end Bruckner.ElementaryRealAnalysis.Chapter10
