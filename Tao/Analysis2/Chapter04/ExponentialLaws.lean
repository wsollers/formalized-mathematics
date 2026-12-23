import Tao.Analysis2.Chapter04.ExponentialSeries
import Tao.Analysis1.Chapter07.Products
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Theorem 4.5.2(d–f) and Exercise 4.5.1, PDF 92–94. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08

theorem exponentialConvolution (x y : ℝ) :
    sequenceConvolution (expTerms x) (expTerms y) = expTerms (x+y) := by
  funext n
  unfold sequenceConvolution remark_4_4_2 expTerms
  rw [exercise_7_1_4,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

theorem exponentialScaled (x : ℝ) :
    Expansion (centered 0 2) (fun t => seriesExp (x*t)) 0 2 (expTerms x) := by
  refine expansionOfSums (by norm_num) Subset.rfl (fun t _ => ?_)
  have he : terms 0 (expTerms x) t = expTerms (x*t) := by
    funext n
    simp only [terms,PowerTerm,definition_4_1_1,expTerms,sub_zero,mul_pow]
    ring
  rw [he]
  exact exponentialSum _

theorem theorem_4_5_2_d (x y : ℝ) : seriesExp (x+y) = seriesExp x * seriesExp y := by
  have h := (theorem_4_4_1 (exponentialScaled x) (exponentialScaled y)).2
  rw [exponentialConvolution] at h
  have hx : (1:ℝ) ∈ centered 0 2 := by norm_num [centered]
  simpa using remark_7_2_3 ((exponentialScaled (x+y)).2.2.2 _ hx) (h.2.2.2 _ hx)

abbrev ExponentialAdditionFormula := theorem_4_5_2_d

theorem seriesExpZero : seriesExp 0 = 1 := by
  have h := sumOfConvergentTerms (p079_l25 0 reciprocalFactorial).1
  simpa [seriesExp,definition_4_5_1,reciprocalFactorial] using h

theorem seriesExpPositive (x : ℝ) : 0 < seriesExp x := by
  have h := theorem_4_5_2_d x (-x)
  rw [add_neg_cancel,seriesExpZero] at h
  have hn : seriesExp x ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hp := theorem_4_5_2_d (x/2) (x/2)
  rw [add_halves] at hp
  apply lt_of_le_of_ne _ hn.symm
  rw [hp]
  exact mul_self_nonneg _

theorem theorem_4_5_2_e :
    seriesExp 0 = 1 ∧ ∀ x, 0 < seriesExp x ∧ seriesExp (-x) = 1 / seriesExp x := by
  refine ⟨seriesExpZero,fun x => ⟨seriesExpPositive x,?_⟩⟩
  rw [eq_div_iff (seriesExpPositive x).ne',← theorem_4_5_2_d,neg_add_cancel,seriesExpZero]

abbrev ExponentialPositiveAndInverse := theorem_4_5_2_e

theorem exercise_4_5_1_positive {x : ℝ} (hx : 0 < x) : 1 < seriesExp x := by
  have hp (n : ℕ) : 0 ≤ expTerms x n := by unfold expTerms; positivity
  apply lt_of_lt_of_le _ (prefix_le_limit hp (exponentialSum x) 2)
  norm_num [Prefix,definition_7_2_2_prefix,Finset.sum_range_succ,expTerms,hx]

abbrev PositiveArgumentExceedsOne := @exercise_4_5_1_positive

theorem seriesExpStrictMono : StrictMono seriesExp := by
  intro x y h
  have h' := mul_lt_mul_of_pos_left (exercise_4_5_1_positive (sub_pos.mpr h))
    (seriesExpPositive x)
  rwa [mul_one,← theorem_4_5_2_d,show x+(y-x)=y by ring] at h'

theorem theorem_4_5_2_f (x y : ℝ) : seriesExp x < seriesExp y ↔ x < y :=
  seriesExpStrictMono.lt_iff_lt

abbrev ExponentialOrderEquivalence := theorem_4_5_2_f

theorem seriesExpBridge : seriesExp = Real.exp := by
  funext x
  rw [Real.exp_eq_exp_ℝ]
  exact remark_7_2_3 (exponentialSum x) (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

abbrev exercise_4_5_1 :=
  And.intro theorem_4_5_2_a (And.intro theorem_4_5_2_b (And.intro theorem_4_5_2_c
    (And.intro theorem_4_5_2_d (And.intro theorem_4_5_2_e theorem_4_5_2_f))))

abbrev VerifyExponentialLaws := exercise_4_5_1

end

end Tao.Analysis2.Chapter04
