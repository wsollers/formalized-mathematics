import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Continuity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA
open Lebl.BasicAnalysis1.Chapter07 Set Filter
open scoped NNReal

theorem exercise_A_5_15_a {c : ℝ} (h : 0 < c) :
    Slope (fun x : Ioi c => 1 / x.val) (1 / c^2) := by
  intro x y
  have a : 0 < x.val := h.trans x.property
  have b : 0 < y.val := h.trans y.property
  have e : 1 / x.val - 1 / y.val = (y.val - x.val) / (x.val * y.val) := by
    field_simp <;> ring
  have d : c^2 ≤ x.val * y.val := by
    rw [sq]
    exact mul_le_mul (le_of_lt x.property) (le_of_lt y.property) h.le a.le
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, e, abs_div,
    abs_of_pos (mul_pos a b), abs_sub_comm y.val x.val, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos h) d
abbrev ReciprocalBeyondPositiveCutoff := @exercise_A_5_15_a -- 263:53-55

theorem exercise_A_5_15_b :
    (¬∃ k, Slope (fun x : Ioi (0 : ℝ) => 1 / x.val) k) ∧
    ¬UniformContinuous (fun x : Ioi (0 : ℝ) => 1 / x.val) := by
  suffices h : ¬UniformContinuous (fun x : Ioi (0 : ℝ) => 1 / x.val) from
    ⟨fun k => h (example_7_5_13 k), h⟩
  intro h
  obtain ⟨δ, d, hδ⟩ := definition_7_5_10.mp h 1 zero_lt_one
  let t := min (δ / 2) (1 / 2)
  have p : 0 < t := lt_min (half_pos d) (by norm_num)
  have a : t < δ := (min_le_left _ _).trans_lt (half_lt_self d)
  have b : 2 * t ≤ 1 := by linarith [show t ≤ 1 / 2 from min_le_right _ _]
  have m := hδ ⟨t, p⟩ ⟨2*t, by show 0 < 2*t; positivity⟩
  have q : |1 / t - 1 / (2*t)| < 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at m
    apply m
    change |t - 2*t| < δ
    rwa [show t - 2*t = -t by ring, abs_neg, abs_of_pos p]
  have r : 1 / t - 1 / (2*t) = 1 / (2*t) := by field_simp <;> ring
  rw [r] at q
  have w : 1 ≤ 1 / (2*t) := (le_div_iff₀ (by positivity)).mpr (by simpa using b)
  exact w.not_gt (abs_lt.mp q).2
abbrev ReciprocalFailsUniformContinuity := @exercise_A_5_15_b -- 263:56-57

theorem exercise_A_5_16 {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (b : definition_7_1_12 (range (deriv f))) : ∃ k, Slope f k := by
  obtain ⟨r, p, m⟩ := (exercise_7_1_9_a _).mp b 0
  let K : ℝ≥0 := ⟨r, p.le⟩
  have d : ∀ x, ‖deriv f x‖₊ ≤ K := by
    intro x
    change ‖deriv f x‖ ≤ r
    simpa using m (deriv f x) (mem_range_self x)
  exact ⟨r, (lipschitzWith_of_nnnorm_deriv_le h d).dist_le_mul⟩
abbrev BoundedDerivativeGivesLipschitz := @exercise_A_5_16 -- 263:58-59

theorem exercise_A_5_17 (k : C(Slab × Slab,ℝ)) : Slope (kernelMap k) ‖k‖ := by
  intro f g
  refine (ContinuousMap.dist_le (mul_nonneg (norm_nonneg _) dist_nonneg)).mpr fun x => ?_
  let row (u : UnitMaps) : UnitMaps :=
    ⟨fun y => k (x, y) * u y, by fun_prop⟩
  have bound : dist (row f) (row g) ≤ ‖k‖ * dist f g := by
    refine (ContinuousMap.dist_le (mul_nonneg (norm_nonneg _) dist_nonneg)).mpr fun y => ?_
    change dist (k (x, y) * f y) (k (x, y) * g y) ≤ _
    rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    exact mul_le_mul (k.norm_coe_le_norm (x, y)) (ContinuousMap.dist_apply_le_dist y)
      dist_nonneg (norm_nonneg _)
  rw [Real.dist_eq]
  have h := p292_l51 zero_le_one (row f) (row g)
  rw [sub_zero, mul_one] at h
  exact h.trans bound
abbrev KernelSupremumControlsOperator := @exercise_A_5_17 -- 264:3-4

theorem exercise_A_5_18 (p : Polynomial ℝ) (d : 2 ≤ p.natDegree) :
    ¬∃ k, Slope (fun x => p.eval x) k := by
  rintro ⟨k, h⟩
  let K : ℝ≥0 := ⟨max k 0, le_max_right _ _⟩
  have L : LipschitzWith K (fun x => p.eval x) :=
    LipschitzWith.of_dist_le_mul fun x y =>
      (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have m : 0 < p.derivative.natDegree := by
    rw [Polynomial.natDegree_derivative]
    omega
  obtain ⟨x, hx⟩ := ((p.derivative.abs_tendsto_atTop
    (Polynomial.natDegree_pos_iff_degree_pos.mp m)).eventually (eventually_gt_atTop (K : ℝ))).exists
  exact hx.not_ge (by simpa [Real.norm_eq_abs] using (p.hasDerivAt x).le_of_lipschitz L)
abbrev NonlinearPolynomialFailsLipschitz := @exercise_A_5_18 -- 264:5-6

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
