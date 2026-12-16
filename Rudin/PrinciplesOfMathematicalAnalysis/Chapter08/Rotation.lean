import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Jump
import Mathlib.NumberTheory.Real.Irrational

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory
variable {α : ℝ}

def exercise_8_19_average (α x : ℝ) (f : ℝ → ℂ) (N : ℕ) :=
  (∑ n ∈ Finset.range N, f (x+(n+1)*α))/(N:ℂ)
noncomputable abbrev RotationMean := @exercise_8_19_average

theorem helper_nonresonant (A : Irrational (α/π)) {k : ℤ} (h : k ≠ 0) :
    Mode k α ≠ 1 := by
  intro E
  obtain ⟨n,H⟩ := Complex.exp_eq_one_iff.mp E
  have F := congrArg Complex.im H
  simp [Complex.mul_im,Complex.mul_re] at F
  apply A.ne_rational (2*n) k
  push_cast
  field_simp
  linarith
noncomputable abbrev IrrationalNonresonance := @helper_nonresonant

theorem exercise_8_19_mode (A : Irrational (α/π)) (x : ℝ) (k : ℤ) :
    Tendsto (RotationMean α x (Mode k)) atTop (𝓝 (if k = 0 then 1 else 0)) := by
  by_cases h : k = 0
  · subst k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [RotationMean,exercise_8_19_average,Mode,definition_8_9_mode,hn.ne']
  rw [if_neg h]
  let z := Mode k α
  have Z : z ≠ 1 := helper_nonresonant A h
  have S (n : ℕ) : Mode k (x+(n+1)*α) = Mode k (x+α)*z^n := by
    unfold z Mode definition_8_9_mode
    rw [← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have V := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2/‖z-1‖)
  refine squeeze_zero_norm (fun n => ?_) V
  unfold RotationMean exercise_8_19_average
  simp_rw [S]
  rw [← Finset.mul_sum,geom_sum_eq Z,norm_div,norm_mul,helper_mode_unit,one_mul,
    norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,show ‖z‖ = 1 from helper_mode_unit _ _,one_pow,norm_one]
  norm_num
noncomputable abbrev IrrationalModeAverage := @exercise_8_19_mode

theorem exercise_8_19_poly (A : Irrational (α/π)) (x : ℝ) {f : ℝ → ℂ}
    (H : TrigonometricPolynomial f) :
    Tendsto (RotationMean α x f) atTop (𝓝 ((∫ t in -π..π, f t)/(2*π:ℂ))) := by
  obtain ⟨N,c,rfl⟩ := definition_8_9_convert H
  let s := Finset.Icc (-(N:ℤ)) N
  have T := tendsto_finsetSum s (fun k _ => (exercise_8_19_mode A x k).const_mul (c k))
  have E : (∫ t in -π..π, TrigPartial c N t)/(2*π:ℂ) =
      ∑ k ∈ s, c k * (if k = 0 then 1 else 0) := by
    unfold TrigPartial definition_8_9_partial
    rw [intervalIntegral.integral_finsetSum (f := fun k t => c k*Mode k t)
      (fun k _ => Continuous.intervalIntegrable (by unfold Mode definition_8_9_mode;fun_prop) _ _),
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul,definition_8_9_mean]
    split <;> simp [pi_ne_zero]
  rw [E]
  apply T.congr
  intro n
  unfold RotationMean exercise_8_19_average TrigPartial definition_8_9_partial
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum,mul_div_assoc]
noncomputable abbrev IrrationalPolynomialAverage := @exercise_8_19_poly

theorem exercise_8_19 (A : Irrational (α/π)) (x : ℝ) {f : ℝ → ℂ}
    (C : Continuous f) (P : Function.Periodic f (2*π)) :
    Tendsto (RotationMean α x f) atTop (𝓝 ((∫ t in -π..π, f t)/(2*π:ℂ))) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  have q : 0 < ε/3 := by positivity
  obtain ⟨g,H,W⟩ := theorem_8_15 C P q
  have G : Continuous g := by
    obtain ⟨N,c,rfl⟩ := definition_8_9_convert H
    unfold TrigPartial definition_8_9_partial Mode definition_8_9_mode
    fun_prop
  have V : dist ((∫ t in -π..π, g t)/(2*π:ℂ)) ((∫ t in -π..π, f t)/(2*π:ℂ)) ≤ ε/3 := by
    rw [dist_eq_norm,← sub_div,← intervalIntegral.integral_sub (G.intervalIntegrable _ _)
      (C.intervalIntegrable _ _),norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pi_pos,div_le_iff₀ two_pi_pos]
    convert! intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
      (f := fun t => g t-f t) (fun t _ => (W t).le) using 1
    rw [show π - -π = 2*π by ring,abs_of_pos two_pi_pos]
  filter_upwards [Metric.tendsto_nhds.mp (exercise_8_19_poly A x H) _ q,eventually_gt_atTop 0]
    with n hn h
  have K : dist (RotationMean α x f n) (RotationMean α x g n) ≤ ε/3 := by
    unfold RotationMean exercise_8_19_average
    rw [dist_comm,dist_eq_norm,← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast,
      div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    apply (norm_sum_le _ _).trans
    apply le_trans (Finset.sum_le_sum (fun (i : ℕ) _ => (W (x+((i:ℝ)+1)*α)).le))
    simp [mul_comm]
  exact (dist_triangle4 _ (RotationMean α x g n) ((∫ t in -π..π, g t)/(2*π:ℂ)) _).trans_lt
    (by linarith)
noncomputable abbrev IrrationalAverages := @exercise_8_19

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
