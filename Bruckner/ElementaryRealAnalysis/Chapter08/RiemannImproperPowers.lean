import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperCancellation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Exercise 8.8.1. On (0,1] each quotient is a real power times a
strictly positive continuous weight on [0,1]. In particular the answer
does not depend on assigning the removable endpoint its limiting value. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter
open scoped Topology

noncomputable section

private theorem powerAtZero (r : ℝ) :
    CauchyLeftConverges (fun x => x ^ r) 0 1 ↔ -1 < r := by
  constructor
  · rintro ⟨I, hi⟩
    by_contra hn
    have ha := p527_l29 hi (fun _ hx => Real.rpow_nonneg hx.1.le _)
    apply p526_l36_divergent.2.2.2
    refine (exercise_8_4_4 p526_l36_divergent.2.1 ha ?_).1
    intro x hx
    rw [abs_of_pos (inv_pos.mpr hx.1), abs_of_pos (Real.rpow_pos_of_pos hx.1 r),
      ← Real.rpow_neg_one x]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (le_of_not_gt hn)
  · intro hr
    let F := fun t : ℝ => ((1 : ℝ) ^ (r + 1) - t ^ (r + 1)) / (r + 1)
    have hc : Continuous F :=
      (continuous_const.sub (Real.continuous_rpow_const (by linarith : 0 ≤ r + 1))).div_const _
    refine ⟨F 0, continuousOn_id.rpow_const (fun _ hx => Or.inl hx.1.ne'), zero_lt_one, ?_⟩
    apply ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (integral_rpow (a := t) (b := 1) (Or.inl hr)).symm

private theorem boundedOnUnit {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    ∃ M : ℝ, ∀ x ∈ Ioc 0 1, |w x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact ⟨M, fun x hx => by simpa only [Real.norm_eq_abs] using hM x ⟨hx.1.le, hx.2⟩⟩

private theorem multiplyWeight {w g : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hg : CauchyLeftAbsolutelyConverges g 0 1) :
    CauchyLeftConverges (fun x => w x * g x) 0 1 := by
  obtain ⟨_, hM⟩ := boundedOnUnit hw
  exact (p527_l28 (hw.mono Ioc_subset_Icc_self) hg hM).1

private theorem weightedPowerAtZero {f w : ℝ → ℝ} {r : ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hp : ∀ x ∈ Icc 0 1, 0 < w x)
    (he : ∀ x ∈ Ioc 0 1, f x = w x * x ^ r) :
    CauchyLeftConverges f 0 1 ↔ -1 < r := by
  constructor
  · rintro ⟨I, hi⟩
    have ha := p527_l29 hi (fun x hx => by
      rw [he x hx]
      exact mul_nonneg (hp x ⟨hx.1.le, hx.2⟩).le (Real.rpow_nonneg hx.1.le _))
    obtain ⟨J, hj⟩ := multiplyWeight (hw.inv₀ fun x hx => (hp x hx).ne') ha
    apply (powerAtZero r).mp
    refine ⟨J, leftLimitCongr hj ?_⟩
    intro x hx
    change (w x)⁻¹ * f x = x ^ r
    rw [he x hx, inv_mul_cancel_left₀ (hp x ⟨hx.1.le, hx.2⟩).ne']
  · intro hr
    obtain ⟨_, hi⟩ := (powerAtZero r).mpr hr
    obtain ⟨J, hj⟩ := multiplyWeight hw (p527_l29 hi fun _ hx => Real.rpow_nonneg hx.1.le _)
    exact ⟨J, leftLimitCongr hj fun x hx => (he x hx).symm⟩

theorem exercise_8_8_1 (f w : ℝ → ℝ) (r : ℝ)
    (hw : ContinuousOn w (Icc 0 1)) (hp : ∀ x ∈ Icc 0 1, 0 < w x)
    (he : ∀ x ∈ Ioc 0 1, f x = w x * x ^ r) :
    (RiemannIntegrable f 0 1 ↔ 0 ≤ r) ∧
    (RiemannLeftConverges f 0 1 ↔ -1 < r ∧ r < 0) ∧
    (RiemannLeftAbsolutelyConverges f 0 1 ↔ -1 < r ∧ r < 0) ∧
    (RiemannLeftDiverges f 0 1 ↔ r ≤ -1) := by
  have hf : ContinuousOn f (Ioc 0 1) :=
    ((hw.mono Ioc_subset_Icc_self).mul (continuousOn_id.rpow_const
      (p := r) fun _ hx => Or.inl hx.1.ne')).congr (fun x hx => he x hx)
  have hreg (hr : 0 ≤ r) : RiemannIntegrable f 0 1 := by
    obtain ⟨M, hM⟩ := boundedOnUnit (hw.mul (Real.continuous_rpow_const hr).continuousOn)
    obtain ⟨I, _, hi, _⟩ := exercise_8_4_6 zero_lt_one hf
      ⟨M, fun x hx => by rw [he x hx]; exact hM x hx⟩
    exact ⟨I, hi⟩
  have hbad (hu : UnboundedFromRight f 0) : ¬ RiemannIntegrable f 0 1 := by
    intro h
    obtain ⟨M, hM⟩ := p550_l07 h
    obtain ⟨x, hx, hm⟩ := hu 1 zero_lt_one M
    rw [zero_add] at hx
    exact hm.not_ge (hM x ⟨hx.1.le, hx.2.le⟩)
  have hu : UnboundedFromRight f 0 ↔ r < 0 := by
    refine ⟨fun h => lt_of_not_ge fun hr => hbad h (hreg hr), fun hr => ?_⟩
    have ht : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) :=
      (hw 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
          Ioo_subset_Icc_self))
    apply unboundedOfInfiniteLimit
    apply (ht.pos_mul_atTop (hp 0 (left_mem_Icc.mpr zero_le_one))
      (tendsto_rpow_neg_nhdsGT_zero hr)).congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (he x ⟨hx.1, hx.2.le⟩).symm
  have hc : RiemannLeftConverges f 0 1 ↔ -1 < r ∧ r < 0 := by
    have hlim := weightedPowerAtZero hw hp he
    constructor
    · rintro ⟨I, hi⟩
      obtain ⟨hs, h⟩ := (p550_l22 hf).mp hi
      exact ⟨hlim.mp ⟨I, h⟩, hu.mp hs⟩
    · rintro ⟨hr, hs⟩
      obtain ⟨I, hi⟩ := hlim.mpr hr
      exact ⟨I, (p550_l22 hf).mpr ⟨hu.mpr hs, hi⟩⟩
  refine ⟨⟨fun h => le_of_not_gt fun hr => hbad (hu.mpr hr) h, hreg⟩, hc,
    ⟨fun h => hc.mp h.1, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨I, hi⟩ := hc.mpr h
    obtain ⟨hs, hi'⟩ := (p550_l22 hf).mp hi
    obtain ⟨J, hj⟩ := (p527_l29 hi' (fun x hx => by
      rw [he x hx]
      exact mul_nonneg (hp x ⟨hx.1.le, hx.2⟩).le (Real.rpow_nonneg hx.1.le _))).2
    refine ⟨⟨I, hi⟩, J, (p550_l22 hf.abs).mpr ⟨?_, hj⟩⟩
    simpa only [UnboundedFromRight, p527_l07, abs_abs] using hs
  · intro h
    exact le_of_not_gt fun hr => h.2.2.2 (hc.mpr ⟨hr, hu.mp h.2.1⟩)
  · intro hr
    refine ⟨zero_lt_one, hu.mpr (by linarith), fun δ hδ => ?_,
      fun h => hr.not_gt (hc.mp h).1⟩
    exact p533_l42 (by linarith [hδ.2])
      (hf.mono fun _ hx => ⟨(lt_add_of_pos_right _ hδ.1).trans_le hx.1, hx.2⟩)

abbrev PositiveContinuousWeightPowerClassification := exercise_8_8_1

private theorem sincPositiveOnUnit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < Real.sinc x := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, Real.sinc_zero]
    exact zero_lt_one
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h
      (hx.2.trans_lt (one_lt_two.trans_le Real.two_le_pi))) h

theorem exercise_8_8_1_a (p : ℝ) :
    (RiemannIntegrable (fun x => Real.sin x / x ^ p) 0 1 ↔ p ≤ 1) ∧
    (RiemannLeftConverges (fun x => Real.sin x / x ^ p) 0 1 ↔ 1 < p ∧ p < 2) ∧
    (RiemannLeftAbsolutelyConverges (fun x => Real.sin x / x ^ p) 0 1 ↔ 1 < p ∧ p < 2) ∧
    (RiemannLeftDiverges (fun x => Real.sin x / x ^ p) 0 1 ↔ 2 ≤ p) := by
  have h := exercise_8_8_1 (fun x => Real.sin x / x ^ p) Real.sinc (1 - p)
    Real.continuous_sinc.continuousOn sincPositiveOnUnit (by
      intro x hx
      rw [Real.sinc_of_ne_zero hx.1.ne', Real.rpow_sub hx.1, Real.rpow_one,
        ← mul_div_assoc, div_mul_cancel₀ _ hx.1.ne'])
  have hr : -1 < 1 - p ∧ 1 - p < 0 ↔ 1 < p ∧ p < 2 := by
    constructor <;> intro t <;> constructor <;> linarith [t.1, t.2]
  exact ⟨h.1.trans sub_nonneg, h.2.1.trans hr, h.2.2.1.trans hr,
    h.2.2.2.trans (by constructor <;> intro t <;> linarith)⟩

abbrev SineOverPowerIntegralClassification := exercise_8_8_1_a

theorem exercise_8_8_1_b (q : ℝ) :
    (RiemannIntegrable (fun x => Real.sin x ^ q / x) 0 1 ↔ 1 ≤ q) ∧
    (RiemannLeftConverges (fun x => Real.sin x ^ q / x) 0 1 ↔ 0 < q ∧ q < 1) ∧
    (RiemannLeftAbsolutelyConverges (fun x => Real.sin x ^ q / x) 0 1 ↔ 0 < q ∧ q < 1) ∧
    (RiemannLeftDiverges (fun x => Real.sin x ^ q / x) 0 1 ↔ q ≤ 0) := by
  have h := exercise_8_8_1 (fun x => Real.sin x ^ q / x) (fun x => Real.sinc x ^ q)
    (q - 1) (Real.continuous_sinc.continuousOn.rpow_const fun x hx =>
      Or.inl (sincPositiveOnUnit x hx).ne')
    (fun x hx => Real.rpow_pos_of_pos (sincPositiveOnUnit x hx) q) (by
      intro x hx
      have hs := sincPositiveOnUnit x ⟨hx.1.le, hx.2⟩
      rw [Real.rpow_sub_one hx.1.ne', ← mul_div_assoc, ← Real.mul_rpow hs.le hx.1.le,
        Real.sinc_of_ne_zero hx.1.ne', div_mul_cancel₀ _ hx.1.ne'])
  have hr : -1 < q - 1 ∧ q - 1 < 0 ↔ 0 < q ∧ q < 1 := by
    constructor <;> intro t <;> constructor <;> linarith [t.1, t.2]
  exact ⟨h.1.trans sub_nonneg, h.2.1.trans hr, h.2.2.1.trans hr,
    h.2.2.2.trans (by constructor <;> intro t <;> linarith)⟩

abbrev PowerOfSineOverVariableIntegralClassification := exercise_8_8_1_b

end
end Bruckner.ElementaryRealAnalysis.Chapter08
