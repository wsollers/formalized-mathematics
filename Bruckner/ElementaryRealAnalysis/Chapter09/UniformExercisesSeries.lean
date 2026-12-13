import Bruckner.ElementaryRealAnalysis.Chapter09.UniformExercisesCompact
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTests
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! §9.3. Series tests and the two open-interval failures. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

theorem exercise_9_3_21 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ}
    (h : UniformSeriesOn F f D) : UniformLimitOn F (fun _ => 0) D := by
  refine (definition_9_9_iff F _ D).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := (theorem_9_14 F D).mp ⟨f, h⟩ ε hε
  exact ⟨N, fun n hn x hx => by simpa using hN n hn n le_rfl x hx⟩

abbrev UniformSeriesTermsVanishUniformly := @exercise_9_3_21

private theorem derivativeGeometricSummable {r : ℝ} (hr : |r| < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) := by
  have h : ‖r‖ < 1 := by rwa [Real.norm_eq_abs]
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 h).add
    (summable_geometric_of_norm_lt_one h)).congr fun k => ?_
  simp [add_mul]

theorem exercise_9_3_17_a :
    PointwiseSeriesOn (fun k x => ((k : ℝ) + 1) * x ^ k)
      (fun x => ∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) (Ioo (-1) 1) :=
  fun _ hx => (derivativeGeometricSummable (abs_lt.mpr hx)).hasSum.tendsto_sum_nat

abbrev DifferentiatedGeometricSeriesConvergesPointwise := exercise_9_3_17_a

theorem exercise_9_3_17_b :
    ¬ ∃ f, UniformSeriesOn (fun k x => ((k : ℝ) + 1) * x ^ k) f (Ioo (-1) 1) := by
  rintro ⟨f, hf⟩
  have h := exercise_9_3_21 hf
  have hcl : Icc (-1 : ℝ) 1 ⊆ closure (Ioo (-1) 1) :=
    (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).ge
  obtain ⟨g, hg⟩ := uniformLimitExistsOnClosure Ioo_subset_Icc_self hcl
    (F := fun k x => ((k : ℝ) + 1) * x ^ k)
    (fun k => (continuous_const.mul (continuous_id.pow k)).continuousOn) ⟨_, h⟩
  have ht := hg.tendsto_at (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have htop : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply not_tendsto_nhds_of_tendsto_atTop htop (g 1)
  simpa using ht

abbrev DifferentiatedGeometricSeriesFailsUniformly := exercise_9_3_17_b

theorem exercise_9_3_17_c {a b : ℝ} (hab : Icc a b ⊆ Ioo (-1) 1) :
    ∃ f, UniformSeriesOn (fun k x => ((k : ℝ) + 1) * x ^ k) f (Icc a b) := by
  by_cases h : a ≤ b
  · let r := max |a| |b|
    have hr₀ : 0 ≤ r := (abs_nonneg a).trans (le_max_left _ _)
    have hr : |r| < 1 := by
      rw [abs_of_nonneg hr₀]
      exact max_lt (abs_lt.mpr (hab (left_mem_Icc.mpr h)))
        (abs_lt.mpr (hab (right_mem_Icc.mpr h)))
    refine theorem_9_16 ?_ (derivativeGeometricSummable hr)
    intro k x hx
    have hxr : |x| ≤ r := abs_le.mpr
      ⟨((neg_le_neg (le_max_left |a| |b|)).trans (neg_abs_le a)).trans hx.1,
       hx.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
    rw [abs_mul, abs_pow, abs_of_pos (show 0 < (k : ℝ) + 1 by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxr _) (by positivity)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h)]
    exact ⟨fun _ => 0, tendstoUniformlyOn_empty⟩

abbrev DifferentiatedGeometricSeriesUniformOnClosedSubintervals := @exercise_9_3_17_c

theorem exercise_9_3_18 :
    ∃ f, UniformSeriesOn
      (fun k x => Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2) f univ := by
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  refine theorem_9_16 ?_ hs
  intro k x _
  rw [abs_div, abs_of_nonneg (sq_nonneg ((k : ℝ) + 1))]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)

abbrev CosineOverSquaresConvergesUniformlyEverywhere := exercise_9_3_18

/- The displayed lower index is 0. There is no real quotient satisfying
the defining multiplication equation at that index, even when x = 0. -/
theorem exercise_9_3_20_obstruction (x : ℝ) : ¬ ∃ q : ℝ, q * 0 = x ^ (0 : ℕ) := by
  simp

abbrev LogSeriesHasNoRealZerothQuotient := exercise_9_3_20_obstruction

theorem exercise_9_3_20_corrected_a {b : ℝ} (hb : b ∈ Ico (0 : ℝ) 1) :
    ∃ f, UniformSeriesOn (fun k x => x ^ (k + 1) / ((k : ℝ) + 1)) f (Icc 0 b) := by
  have hs := (summable_nat_add_iff (f := fun k : ℕ => b ^ k) 1).mpr
    (summable_geometric_of_lt_one hb.1 hb.2)
  refine theorem_9_16 ?_ hs
  intro k x hx
  rw [abs_of_nonneg (div_nonneg (pow_nonneg hx.1 _) (by positivity))]
  exact (div_le_self (pow_nonneg hx.1 _) (by simp)).trans (pow_le_pow_left₀ hx.1 hx.2 _)

abbrev LogSeriesUniformBelowOne := @exercise_9_3_20_corrected_a

theorem exercise_9_3_20_corrected_b :
    ¬ ∃ f, UniformSeriesOn (fun k x => x ^ (k + 1) / ((k : ℝ) + 1)) f (Ico 0 1) := by
  intro h
  let F := fun (k : ℕ) (x : ℝ) => x ^ (k + 1) / ((k : ℝ) + 1)
  have hc (n : ℕ) : ContinuousOn (FunctionPartialSum F n) (Icc 0 1) := by
    apply Continuous.continuousOn
    exact continuous_finsetSum (Finset.range n) fun k _ =>
      (continuous_id.pow (k + 1)).div_const ((k : ℝ) + 1)
  obtain ⟨g, hg⟩ := uniformLimitExistsOnClosure Ico_subset_Icc_self
    (closure_Ico zero_ne_one).ge hc h
  have ht := hg.tendsto_at (show (1 : ℝ) ∈ Icc 0 1 by simp)
  apply not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop (g 1)
  simpa only [FunctionPartialSum, p562_l05, F, one_pow] using ht

abbrev LogSeriesCannotConvergeUniformlyUpToOne := exercise_9_3_20_corrected_b

theorem exercise_9_3_25 {F G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {E : Set ℝ}
    (h : ∀ k, ∀ x ∈ E, |F k x| ≤ G k x) (hg : UniformSeriesOn G g E) :
    ∃ f, UniformSeriesOn F f E := by
  refine (theorem_9_14 F E).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := (theorem_9_14 G E).mp ⟨g, hg⟩ ε hε
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
    ((Finset.sum_le_sum (fun k _ => h k x hx)).trans_lt
      ((le_abs_self _).trans_lt (hN m hm n hn x hx)))

abbrev UniformSeriesComparisonByFunctionMajorants := @exercise_9_3_25

end Bruckner.ElementaryRealAnalysis.Chapter09
