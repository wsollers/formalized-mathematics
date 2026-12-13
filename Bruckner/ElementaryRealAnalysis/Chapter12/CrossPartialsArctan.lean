import Bruckner.ElementaryRealAnalysis.Chapter12.CrossPartials
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Exercise 12.2.10. The totalized quotient gives the prescribed
extension on the axes. We differentiate there separately. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Real
open scoped Topology

namespace CrossProof

def skew (x y : ℝ) := x ^ 2 * arctan (y / x) - y ^ 2 * arctan (x / y)

def skewDx (x y : ℝ) := 2 * x * arctan (y / x) - y

def skewDxy (x y : ℝ) := 2 * x * (1 / (1 + (y / x) ^ 2) * (1 / x)) - 1

private theorem boundedFactor (y : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ 2 * arctan (y / s)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, smul_eq_mul]
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun s : ℝ => |s| * (π / 2)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using ht.abs.mul_const (π / 2)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb
  have hn : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hn] with s hs
  simp only [Function.comp_apply]
  rw [← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ hs, one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩) (abs_nonneg s)

private theorem atanRatio {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    1 / (1 + (y / x) ^ 2) = x ^ 2 / (x ^ 2 + y ^ 2) := by
  have hd := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)).ne'
  have hp := (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (y / x))).ne'
  rw [div_eq_div_iff hp hd]
  field_simp <;> ring

theorem skewFirst (x y : ℝ) : HasDerivAt (fun s => skew s y) (skewDx x y) x := by
  by_cases hy : y = 0
  · subst y
    simpa [skew, skewDx] using hasDerivAt_const x (0 : ℝ)
  have hr := ((hasDerivAt_id' x).div_const y).arctan.const_mul (y ^ 2)
  by_cases hx : x = 0
  · subst x
    refine ((boundedFactor y).fun_sub hr).congr_deriv ?_
    simp only [skewDx, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero, div_one, one_mul,
      mul_zero, zero_mul]
    field_simp <;> ring
  have hl := (Chapter07.example_7_2 x).2.fun_mul
    ((hasDerivAt_const x y).fun_div (hasDerivAt_id' x) hx).arctan
  refine (hl.fun_sub hr).congr_deriv ?_
  change 2 * x * arctan (y / x) + x ^ 2 * (1 / (1 + (y / x) ^ 2) *
    ((0 * x - y * 1) / x ^ 2)) - y ^ 2 * (1 / (1 + (x / y) ^ 2) * (1 / y)) =
      2 * x * arctan (y / x) - y
  rw [atanRatio hx, atanRatio hy, add_comm (y ^ 2) (x ^ 2)]
  have hd := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)).ne'
  field_simp <;> ring

theorem firstMixed (x y : ℝ) : HasDerivAt (skewDx x) (skewDxy x y) y :=
  ((((hasDerivAt_id' y).div_const x).arctan.const_mul (2 * x)).fun_sub (hasDerivAt_id' y))

end CrossProof

def exercise_12_2_10_function (z : Rn 2) : ℝ := CrossProof.skew (z 0) (z 1)

abbrev SkewArctangentExample := exercise_12_2_10_function

open CrossProof in
theorem exercise_12_2_10_first (z : Rn 2) :
    ((z 0 = 0 ∨ z 1 = 0) → SkewArctangentExample z = 0) ∧
    HasPartialAt SkewArctangentExample 0 z (skewDx (z 0) (z 1)) ∧
    HasPartialAt SkewArctangentExample 1 z (-skewDx (z 1) (z 0)) := by
  refine ⟨?_, horizontal (U := skew) (z := z) (skewFirst _ _),
    vertical (U := skew) (z := z) ?_⟩
  · rintro (hz | hz) <;> simp [SkewArctangentExample, exercise_12_2_10_function, skew, hz]
  · have he : (fun t => skew (z 0) t) = (fun t => -skew t (z 0)) :=
      funext fun _ => (neg_sub _ _).symm
    rw [he]
    exact (skewFirst (z 1) (z 0)).fun_neg

abbrev ArctangentExtensionAndBothFirstPartials := exercise_12_2_10_first

open CrossProof in
theorem exercise_12_2_10_mixed (z : Rn 2) :
    HasSecondPartialAt SkewArctangentExample 0 1 z (skewDxy (z 0) (z 1)) ∧
    HasSecondPartialAt SkewArctangentExample 1 0 z (-skewDxy (z 1) (z 0)) := by
  have hx : Partial SkewArctangentExample 0 = fun w : Rn 2 => skewDx (w 0) (w 1) :=
    funext fun w => p713_l18 (exercise_12_2_10_first w).2.1
  have hy : Partial SkewArctangentExample 1 = fun w : Rn 2 => -skewDx (w 1) (w 0) :=
    funext fun w => p713_l18 (exercise_12_2_10_first w).2.2
  refine ⟨⟨Eventually.of_forall fun w => ⟨_, (exercise_12_2_10_first w).2.1⟩, ?_⟩,
    ⟨Eventually.of_forall fun w => ⟨_, (exercise_12_2_10_first w).2.2⟩, ?_⟩⟩
  · rw [hx]
    exact vertical (U := skewDx) (z := z) (firstMixed _ _)
  · rw [hy]
    exact horizontal (U := fun x y => -skewDx y x) (z := z) (firstMixed (z 1) (z 0)).fun_neg

abbrev ArctangentMixedPartialsExistEverywhere := exercise_12_2_10_mixed

theorem exercise_12_2_10 :
    HasSecondPartialAt SkewArctangentExample 0 1 0 (-1) ∧
    HasSecondPartialAt SkewArctangentExample 1 0 0 1 ∧
    ¬ ContinuousAt (Partial (Partial SkewArctangentExample 0) 1) 0 ∧
    ¬ ContinuousAt (Partial (Partial SkewArctangentExample 1) 0) 0 := by
  have h : HasSecondPartialAt SkewArctangentExample 0 1 0 (-1) ∧
      HasSecondPartialAt SkewArctangentExample 1 0 0 1 := by
    simpa [CrossProof.skewDxy] using exercise_12_2_10_mixed 0
  have hn : ¬ (ContinuousAt (Partial (Partial SkewArctangentExample 0) 1) 0 ∨
      ContinuousAt (Partial (Partial SkewArctangentExample 1) 0) 0) := by
    intro hc
    have he := p722_l28 (f := SkewArctangentExample) (z := 0)
      (Eventually.of_forall fun z => ⟨_, (exercise_12_2_10_mixed z).1⟩)
      (Eventually.of_forall fun z => ⟨_, (exercise_12_2_10_mixed z).2⟩) hc
    rw [p714_l54 h.1, p714_l54 h.2] at he
    norm_num at he
  exact ⟨h.1, h.2, fun hc => hn (.inl hc), fun hc => hn (.inr hc)⟩

abbrev UnequalArctangentMixedPartialsViolateBothContinuityHypotheses := exercise_12_2_10

end Bruckner.ElementaryRealAnalysis.Chapter12
