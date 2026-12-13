import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchyPowers
import Mathlib.Algebra.Order.Field.GeomSum

/-! Example 9.15 and Exercise 9.3.16. Use the Cauchy criterion on `[0,η]`,
then identify its unspecified limit. On `(-1,1)` use the exact remainder. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

theorem p574_l48 :
    PointwiseSeriesOn (fun k x => x ^ k) (fun x => (1 - x)⁻¹) (Ioo (-1) 1) := by
  refine (definition_9_3_iff ..).mpr fun x hx => ?_
  exact (Chapter03.p146_l47 x _).mpr ⟨abs_lt.mpr hx, (one_div _).symm⟩

abbrev OrderedGeometricSeriesInsideUnitInterval := p574_l48

private theorem geometricBounds {η : ℝ} (hη' : η < 1) {x : ℝ} (hx : x ∈ Icc 0 η)
    (m n : ℕ) :
    |∑ j ∈ Finset.Icc m n, x ^ j| ≤ |x ^ m / (1 - x)| ∧
      |x ^ m / (1 - x)| ≤ η ^ m / (1 - η) := by
  have h₁ := hx.2.trans_lt hη'
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc m n, x ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hx.1 j
  rw [abs_of_nonneg hsum, abs_of_nonneg (div_nonneg (pow_nonneg hx.1 m)
    (sub_nonneg.mpr h₁.le)), ← Finset.Ico_add_one_right_eq_Icc]
  exact ⟨geom_sum_Ico_le_of_lt_one hx.1 h₁,
    div_le_div₀ (pow_nonneg (hx.1.trans hx.2) m) (pow_le_pow_left₀ hx.1 hx.2 m)
      (sub_pos.mpr hη') (sub_le_sub_left hx.2 1)⟩

theorem p575_l04 {η : ℝ} (hη : 0 < η) (hη' : η < 1) (m n : ℕ) :
    sSup ((fun x => |∑ j ∈ Finset.Icc m n, x ^ j|) '' Icc (0 : ℝ) η) ≤
      sSup ((fun x => |x ^ m / (1 - x)|) '' Icc (0 : ℝ) η) ∧
    sSup ((fun x => |x ^ m / (1 - x)|) '' Icc (0 : ℝ) η) ≤ η ^ m / (1 - η) := by
  have hb : η ^ m / (1 - η) ∈ upperBounds ((fun x => |x ^ m / (1 - x)|) '' Icc (0 : ℝ) η) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (geometricBounds hη' hx m n).2
  have hne := nonempty_Icc.mpr hη.le
  refine ⟨csSup_le (hne.image _) ?_, csSup_le (hne.image _) (fun _ hy => hb hy)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (geometricBounds hη' hx m n).1.trans
    (le_csSup ⟨_, hb⟩ (mem_image_of_mem (fun y => |y ^ m / (1 - y)|) hx))

abbrev GeometricTailSupremumThroughInfiniteRemainder := @p575_l04

theorem p575_l42 {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    Tendsto (fun m : ℕ => η ^ m / (1 - η)) atTop (𝓝 0) := by
  simpa only [zero_div] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hη').div_const (1 - η)

abbrev GeometricTailMajorantVanishes := @p575_l42

theorem p575_l46 {η ε : ℝ} (hη : 0 < η) (hη' : η < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m, ∀ x ∈ Icc (0 : ℝ) η,
      |∑ j ∈ Finset.Icc m n, x ^ j| ≤ η ^ m / (1 - η) ∧ η ^ m / (1 - η) < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((p575_l42 hη hη').eventually (gt_mem_nhds hε))
  refine ⟨N, fun m hm n _ x hx => ?_⟩
  have hb := geometricBounds hη' hx m n
  exact ⟨hb.1.trans hb.2, hN m hm⟩

abbrev GeometricTailEstimateUniformInTheUpperIndex := @p575_l46

theorem example_9_15 {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    UniformSeriesOn (fun k x => x ^ k) (fun x => (1 - x)⁻¹) (Icc 0 η) := by
  have hs : ∃ f, UniformSeriesOn (fun k x => x ^ k) f (Icc 0 η) := by
    refine (theorem_9_14 ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := p575_l46 hη hη' hε
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have h := hN m hm n hn x hx
    exact h.1.trans_lt h.2
  obtain ⟨f, hf⟩ := hs
  refine TendstoUniformlyOn.congr_right hf ?_
  intro x hx
  exact tendsto_nhds_unique (hf.tendsto_at hx)
    (p574_l48 x ⟨neg_one_lt_zero.trans_le hx.1, hx.2.trans_lt hη'⟩)

abbrev UniformGeometricSeriesByCauchyCriterion := @example_9_15

/-- Note 245 uses the length `n` formula for the `n + 1` terms through `x^n`. -/
theorem note_245_counterexample :
    (∑ k ∈ Finset.range (1 + 1), (1 / 2 : ℝ) ^ k) ≠
      (1 - (1 / 2 : ℝ) ^ 1) / (1 - 1 / 2) := by
  rw [Chapter03.p146_l35 (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  norm_num

abbrev InclusiveGeometricPrefixNeedsOneMorePower := note_245_counterexample

theorem note_245_corrected {x : ℝ} (hx : x ≠ 1) (n : ℕ) :
    FunctionPartialSum (fun k y => y ^ k) (n + 1) x = (1 - x ^ (n + 1)) / (1 - x) :=
  Chapter03.p146_l35 hx n

abbrev GeometricPrefixThroughDegreeN := @note_245_corrected

theorem p575_l55 (n : ℕ) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, 1 / 10 ≤
      |FunctionPartialSum (fun k y => y ^ k) (n + 1) x - (1 - x)⁻¹| := by
  obtain ⟨x, hx, hb⟩ := p570_l24 (n + 1)
  refine ⟨x, ⟨neg_one_lt_zero.trans hx.1, hx.2⟩, ?_⟩
  have hp := pow_nonneg hx.1.le (n + 1)
  have hd := sub_pos.mpr hx.2
  rw [note_245_corrected hx.2.ne, ← one_div (1 - x), ← sub_div,
    sub_right_comm (1 : ℝ), sub_self, zero_sub, neg_div, abs_neg,
    abs_of_nonneg (div_nonneg hp hd.le)]
  rw [abs_of_nonneg hp] at hb
  exact hb.trans ((le_div_iff₀ hd).mpr (mul_le_of_le_one_right hp (sub_le_self _ hx.1.le)))

abbrev GeometricPrefixErrorStaysLargeSomewhere := p575_l55

theorem exercise_9_3_16 :
    PointwiseSeriesOn (fun k x => x ^ k) (fun x => (1 - x)⁻¹) (Ioo (-1) 1) ∧
      ¬ ∃ f, UniformSeriesOn (fun k x => x ^ k) f (Ioo (-1) 1) := by
  refine ⟨p574_l48, ?_⟩
  rintro ⟨f, hf⟩
  have hu : UniformSeriesOn (fun k x => x ^ k) (fun x => (1 - x)⁻¹) (Ioo (-1) 1) :=
    TendstoUniformlyOn.congr_right hf (fun x hx =>
      tendsto_nhds_unique (hf.tendsto_at hx) (p574_l48 x hx))
  obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp hu (1 / 10) (by norm_num)
  obtain ⟨x, hx, hb⟩ := p575_l55 N
  exact hb.not_gt (hN (N + 1) (Nat.le_succ N) x hx)

abbrev GeometricSeriesPointwiseButNotUniformOnOpenUnitBall := exercise_9_3_16

end Bruckner.ElementaryRealAnalysis.Chapter09
