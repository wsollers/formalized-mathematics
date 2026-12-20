import Hunter.AnIntroductionToRealAnalysis.Chapter04.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Set Filter Topology
open scoped Nat

lemma globalTaylor {f : ℝ → ℝ} (h : ∀ k, Differentiable ℝ (iteratedDeriv k f))
    (n : ℕ) (c x : ℝ) : ∃ ξ ∈ uIcc c x, (c ≠ x → ξ ∈ uIoo c x) ∧
    f x = jet f n c x + iteratedDeriv (n + 1) f ξ / (n + 1)! * (x - c) ^ (n + 1) := by
  have hc : c ∈ Ioo (min c x - 1) (max c x + 1) :=
    ⟨by linarith [min_le_left c x], by linarith [le_max_left c x]⟩
  have hx : x ∈ Ioo (min c x - 1) (max c x + 1) :=
    ⟨by linarith [min_le_right c x], by linarith [le_max_right c x]⟩
  exact theorem_4_41 (n := n) (f := f) (fun k _ t _ => h k t) hc hx

lemma polynomialIterate (p : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun x => ((Polynomial.derivative^[k] p).hasDerivAt x).deriv

theorem example_4_35 (p : Polynomial ℝ) (n : ℕ) (hn : p.natDegree ≤ n) (c x : ℝ) :
    jet (fun t => p.eval t) n c x = p.eval x := by
  have hd (k : ℕ) : Differentiable ℝ (iteratedDeriv k (fun x => p.eval x)) := by
    rw [polynomialIterate]
    exact Polynomial.differentiable _
  obtain ⟨ξ, _, _, he⟩ := globalTaylor hd n c x
  rw [polynomialIterate, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hn)] at he
  simpa using he.symm

abbrev ExactPolynomialRecovery := example_4_35

theorem example_4_36 (n : ℕ) (x : ℝ) :
    jet Real.exp n 0 x = ∑ k ∈ Finset.range (n + 1), x ^ k / k ! := by
  unfold jet definition_4_34 TaylorCoefficient p057_l41
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero, sub_zero]
  ring

abbrev ExponentialMaclaurin := example_4_36

lemma cosOdd (n : ℕ) (x : ℝ) : jet Real.cos (2 * n + 1) 0 x = jet Real.cos (2 * n) 0 x := by
  rw [jet_succ]
  simp [TaylorCoefficient, p057_l41, Real.iteratedDeriv_odd_cos]

theorem example_4_37 (n : ℕ) (x : ℝ) :
    jet Real.cos (2 * n) 0 x =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (2 * k)! * x ^ (2 * k)) ∧
    jet Real.cos (2 * n + 1) 0 x = jet Real.cos (2 * n) 0 x := by
  refine ⟨?_, cosOdd n x⟩
  induction n with
  | zero => simp [jet_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      jet_succ, cosOdd, ih]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    simp [TaylorCoefficient, p057_l41, Real.iteratedDeriv_even_cos]

abbrev CosineMaclaurin := example_4_37

lemma sinEven (n : ℕ) (x : ℝ) :
    jet Real.sin (2 * n + 2) 0 x = jet Real.sin (2 * n + 1) 0 x := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, jet_succ,
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  simp [TaylorCoefficient, p057_l41, Real.iteratedDeriv_even_sin]

theorem example_4_38 (n : ℕ) (x : ℝ) :
    jet Real.sin (2 * n + 1) 0 x =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (2 * k + 1)! * x ^ (2 * k + 1)) ∧
    jet Real.sin (2 * n + 2) 0 x = jet Real.sin (2 * n + 1) 0 x := by
  refine ⟨?_, sinEven n x⟩
  induction n with
  | zero =>
    rw [jet_succ, jet_zero]
    simp [TaylorCoefficient, p057_l41, Real.deriv_sin]
  | succ n ih =>
    have he : jet Real.sin (2 * (n + 1)) 0 x = jet Real.sin (2 * n + 1) 0 x := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, sinEven]
    rw [jet_succ, he, ih, Finset.sum_range_succ (n := n + 1)]
    simp [TaylorCoefficient, p057_l41, Real.iteratedDeriv_odd_sin]

abbrev SineMaclaurin := example_4_38

lemma reciprocalIterate (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => 1 / y) 1 = (-1 : ℝ) ^ k * k ! := by
  have h := iteratedDerivWithin_one_div (𝕜 := ℝ) k isOpen_univ (mem_univ 1)
  simpa only [iteratedDerivWithin_univ, one_zpow, mul_one] using h

theorem example_4_39 (n : ℕ) (x : ℝ) :
    jet (fun y => 1 / y) n 1 x =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (x - 1) ^ k := by
  unfold jet definition_4_34 TaylorCoefficient p057_l41
  apply Finset.sum_congr rfl
  intro k _
  rw [reciprocalIterate, mul_div_cancel_right₀ _ (by positivity : (↑(k !) : ℝ) ≠ 0)]

abbrev ReciprocalAtOne := example_4_39

lemma logCoefficient (k : ℕ) :
    TaylorCoefficient Real.log (k + 1) 1 = (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
  have h : deriv Real.log = fun y : ℝ => 1 / y := by
    funext y
    rw [Real.deriv_log, one_div]
  unfold TaylorCoefficient p057_l41
  rw [iteratedDeriv_succ', h, reciprocalIterate, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap,
    mul_div_cancel_right₀ _ (by positivity : (↑(k !) : ℝ) ≠ 0)]

theorem example_4_40_counterexample :
    TaylorCoefficient Real.log 4 1 = -1 / 4 ∧ TaylorCoefficient Real.log 4 1 ≠ (-1 : ℝ) ^ 5 := by
  rw [show 4 = 3 + 1 by rfl, logCoefficient]
  norm_num

abbrev FourthLogCoefficientObstruction := example_4_40_counterexample

theorem example_4_40_corrected (n : ℕ) (x : ℝ) :
    jet Real.log n 1 x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (k + 1 : ℝ) * (x - 1) ^ (k + 1) := by
  induction n with
  | zero => simp [jet_zero]
  | succ n ih => rw [jet_succ, ih, logCoefficient, Finset.sum_range_succ]

abbrev LogarithmAtOne := example_4_40_corrected

theorem p059_l18 (x : ℝ) :
    ∃ ξ ∈ uIcc 0 x, (x ≠ 0 → ξ ∈ uIoo 0 x) ∧
      Real.cos x = 1 - x ^ 2 / 2 + Real.cos ξ * x ^ 4 / 24 := by
  obtain ⟨ξ, hξ, hi, he⟩ := globalTaylor Real.differentiable_iteratedDeriv_cos 3 0 x
  have hj : jet Real.cos 3 0 x = 1 - x ^ 2 / 2 := by
    rw [(example_4_37 1 x).2, (example_4_37 1 x).1]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    <;> ring
  have h4 : iteratedDeriv (3 + 1) Real.cos ξ = Real.cos ξ := by
    rw [show 3 + 1 = 2 * 2 by rfl, Real.iteratedDeriv_even_cos]
    norm_num
  refine ⟨ξ, hξ, fun h => hi h.symm, ?_⟩
  rw [he, hj, h4]
  norm_num [Nat.factorial]
  <;> ring

abbrev FourthOrderCosineRemainder := p059_l18

theorem p059_l22 {x : ℝ} (hx : x ≠ 0) :
    (∃ ξ ∈ uIoo 0 x, (1 - Real.cos x) / x ^ 2 - 1 / 2 = -Real.cos ξ * x ^ 2 / 24) ∧
    |(1 - Real.cos x) / x ^ 2 - 1 / 2| ≤ x ^ 2 / 24 := by
  obtain ⟨ξ, _, hξ, he⟩ := p059_l18 x
  have h : (1 - Real.cos x) / x ^ 2 - 1 / 2 = -Real.cos ξ * x ^ 2 / 24 := by
    rw [he]
    field_simp
    <;> ring
  refine ⟨⟨ξ, hξ hx, h⟩, ?_⟩
  rw [h, abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg x), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg x)
    (Real.abs_cos_le_one ξ)) (by norm_num)

abbrev CosineRatioErrorBound := @p059_l22

theorem example_4_42 :
    Tendsto (fun x : ℝ => (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun x : ℝ => |(1 - Real.cos x) / x ^ 2 - 1 / 2|) (𝓝[≠] 0) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun x : ℝ => x ^ 2 / 24) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hi.pow 2).div_const 24
  have he : Tendsto (fun x : ℝ => |(1 - Real.cos x) / x ^ 2 - 1 / 2|) (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (eventually_nhdsWithin_of_forall fun x hx => (p059_l22 hx).2) ht
  exact ⟨tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using he), he⟩

abbrev CosineRatioLimit := example_4_42

end Hunter.AnIntroductionToRealAnalysis.Chapter04
