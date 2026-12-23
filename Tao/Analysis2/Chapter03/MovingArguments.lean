import Tao.Analysis2.Chapter03.Powers
import Tao.Analysis2.Chapter03.UniformContinuityLimits
import Mathlib.Algebra.Order.Ring.Pow

/-! Exercises 3.3.1, 3.3.3 and 3.3.5. The powers exhibit each obstruction (PDF 61–62). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter Topology

theorem exercise_3_3_1_pointwise :
    (∀ n, ContinuousIn dist RealDistance (segmentPower n)) ∧
    PointwiseIn RealDistance segmentPower (fun x => endpointValue x) ∧
    ¬ ContinuousAtIn dist RealDistance (fun x : Chapter01.UnitSegment => endpointValue x) rightEnd ∧
    ¬ ∃ f, UniformLimitIn RealDistance segmentPower f := by
  refine ⟨example_3_2_4.1,example_3_2_4.2.2.1,?_,p059_l04⟩
  intro h
  obtain ⟨δ,hδ,hb⟩ := h 1 zero_lt_one
  obtain ⟨x,hx,hx'⟩ := example_1_3_2.1 δ hδ
  have hh := hb ⟨x,hx'.1,hx'.2.le⟩ hx
  norm_num [RealDistance,p016_l14,rightEnd,endpointValue,hx'.2.ne] at hh

abbrev PointwiseApproximationFailsAtEndpoint := exercise_3_3_1_pointwise

theorem exercise_3_3_3 :
    CompleteIn RealDistance ∧ (1 : ℝ) ∈ ClosureOf RealDistance (Ico 0 1) ∧
    (∀ n : ℕ, LimitIn RealDistance RealDistance (Ico 0 1) (fun x => (x : ℝ)^n) 1 1) ∧
    PointwiseIn RealDistance (fun n (x : ↥(Ico (0 : ℝ) 1)) => (x : ℝ)^n) (fun x => endpointValue x) ∧
    ¬ ∃ f, UniformLimitIn RealDistance (fun n (x : ↥(Ico (0 : ℝ) 1)) => (x : ℝ)^n) f := by
  refine ⟨example_1_4_11.1,example_1_3_2.1,example_3_2_5.1,example_3_2_5.2.1,?_⟩
  rintro ⟨f,h⟩
  rw [remark_3_2_8 example_1_1_4 h example_3_2_5.2.1] at h
  obtain ⟨u,L,hu,hL,hl⟩ :=
    proposition_3_3_3 example_1_1_4 example_1_4_11.1 h example_1_3_2.1
      (fun n _ => ⟨1,example_3_2_5.1 n⟩)
  have h₁ : ConvergesIn RealDistance 1 u 1 := by
    refine fun ε hε => ⟨1,by omega,fun n hn => ?_⟩
    have he := remark_3_1_6 example_1_1_4 example_1_1_4 (hu n hn) (example_3_2_5.1 n)
    rw [he,example_1_1_4.self]
    exact hε.le
  have he := proposition_1_1_20 example_1_1_4 hL h₁
  exact example_3_2_5.2.2.2 (he ▸ hl)

abbrev MissingUniformityForInterchange := exercise_3_3_3

def approachingOne (n : ℕ) : Chapter01.UnitSegment :=
  ⟨1 - 1 / ((n : ℝ)+1),sub_nonneg.mpr (by
    simpa using one_div_le_one_div_of_le zero_lt_one (show (1 : ℝ) ≤ n+1 by simp)),
    sub_le_self _ (by positivity)⟩

theorem diagonalPowerBound (n : ℕ) (hn : 0 < n) : segmentPower n (approachingOne n) ≤ 1/2 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (approachingOne n : ℝ) = (1 + (1 : ℝ)/n)⁻¹ := by
    change 1 - 1 / ((n : ℝ) + 1) = _
    field_simp
    ring
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (n : ℝ) from
    le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) n
  rw [mul_one_div,div_self hp.ne',one_add_one_eq_two] at h
  unfold segmentPower
  rw [he,inv_pow,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem exercise_3_3_5 :
    (∀ n, ContinuousIn dist RealDistance (segmentPower n)) ∧
    PointwiseIn RealDistance segmentPower (fun x => endpointValue x) ∧
    ConvergesIn dist 1 approachingOne rightEnd ∧
    ¬ ConvergesIn RealDistance 1 (fun n => segmentPower n (approachingOne n)) (endpointValue rightEnd) := by
  refine ⟨example_3_2_4.1,example_3_2_4.2.2.1,?_,?_⟩
  · change ConvergesIn RealDistance 1 (fun n => 1 - 1 / ((n : ℝ)+1)) 1
    apply convergenceBridge.mpr
    simpa only [sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  · intro h
    obtain ⟨N,hN,hb⟩ := h (1/4) (by norm_num)
    have hc := hb N le_rfl
    simp only [RealDistance,p016_l14,rightEnd,endpointValue,if_true] at hc
    linarith [(abs_le.mp hc).1,diagonalPowerBound N (by omega)]

abbrev PointwiseFailsAtMovingArguments := exercise_3_3_5

end

end Tao.Analysis2.Chapter03
