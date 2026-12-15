import Bartle.RealAnalysis.Chapter09.Abel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real
variable {a : SeqR} {x : ℝ}

-- 277:43-45 FiniteCosineIdentity
theorem p277_l43 (x : ℝ) (n : ℕ) :
    2*sin (x/2)*ps (fun i => cos (i*x)) n = sin ((n+1/2)*x)-sin (x/2) := by
  induction n with
  | zero => simp [ps,definition_3_7_1,div_eq_mul_inv,mul_comm]
  | succ n ih =>
    rw [(p101_l26 _).2,mul_add,ih]; push_cast
    rw [show ((n:ℝ)+1+1/2)*x = (n+1)*x+x/2 by ring,
      show ((n:ℝ)+1/2)*x = (n+1)*x-x/2 by ring,sin_add,sin_sub]; ring
-- 277:56-58 FiniteSineIdentity
theorem p277_l56 (x : ℝ) (n : ℕ) :
    2*sin (x/2)*ps (fun i => sin (i*x)) n = cos (x/2)-cos ((n+1/2)*x) := by
  induction n with
  | zero => simp [ps,definition_3_7_1,div_eq_mul_inv,mul_comm]
  | succ n ih =>
    rw [(p101_l26 _).2,mul_add,ih]; push_cast
    rw [show ((n:ℝ)+1+1/2)*x = (n+1)*x+x/2 by ring,
      show ((n:ℝ)+1/2)*x = (n+1)*x-x/2 by ring,cos_add,cos_sub]; ring

theorem trigBound {s a b : ℝ} (g : sin (x/2) ≠ 0) (e : 2*sin (x/2)*s = a-b)
    (p : |a| ≤ 1) (q : |b| ≤ 1) : |s| ≤ 1/|sin (x/2)| := by
  have l := (abs_sub a b).trans (add_le_add p q)
  rw [← e,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
  rw [le_div_iff₀ (abs_pos.mpr g)]; linarith

-- 277:45-55 CosineResonance
theorem example_9_3_6_a_counterexample :
    (∀ k : ℕ, 1 ≤ k → (0:ℝ) ≠ 2*k*π) ∧ definition_3_3_1_b recips ∧ Lim recips 0 ∧
      divergent (fun i => recips i*cos (i*0)) := by
  exact ⟨fun k hk => ne_of_lt (by positivity),
    (p081_l22 (by norm_num : (0:ℝ)<1/2) (by norm_num)).1,example_3_1_6_a,
    by simpa [recips] using example_3_7_6_b.2⟩
-- 277:45-55 CosineOffResonance
theorem example_9_3_6_a_corrected (m : definition_3_3_1_b a) (t : Lim a 0)
    (e : ∀ k : ℤ, x ≠ 2*k*π) :
    (∀ n, |ps (fun i => cos (i*x)) n| ≤ 1/|sin (x/2)|) ∧ ordered (fun i => a i*cos (i*x)) := by
  have g : sin (x/2) ≠ 0 := by
    intro l; obtain ⟨k,u⟩ := sin_eq_zero_iff.mp l
    exact e k (by linarith)
  have b (n) := trigBound g (p277_l43 x n) (abs_sin_le_one _) (abs_sin_le_one _)
  exact ⟨b,theorem_9_3_4 m t ⟨_,by positivity,fun i _ => b i⟩⟩

-- 277:58-64 SineDenominatorObstruction
theorem p277_l58_counterexample :
    (∀ k : ℕ, 1 ≤ k → (0:ℝ) ≠ 2*k*π) ∧ sin ((0:ℝ)/2) = 0 :=
  ⟨example_9_3_6_a_counterexample.1,by simp⟩
-- 277:58-64 HalfAngleSineBound
theorem p277_l58_corrected (g : sin (x/2) ≠ 0) (n) :
    |ps (fun i => sin (i*x)) n| ≤ 1/|sin (x/2)| :=
  trigBound g (p277_l56 x n) (abs_cos_le_one _) (abs_cos_le_one _)
-- 277:56-67 SineConvergence
theorem example_9_3_6_b (m : definition_3_3_1_b a) (t : Lim a 0) (x : ℝ) :
    ordered (fun i => a i*sin (i*x)) := by
  by_cases g : sin (x/2) = 0
  · obtain ⟨k,u⟩ := sin_eq_zero_iff.mp g
    convert (show ordered (fun _ => 0) from ⟨_,p107_l12.1⟩) using 1
    ext i
    rw [show (i:ℝ)*x = ((i*2*k : ℤ):ℝ)*π by push_cast; nlinarith [congrArg ((i:ℝ) * ·) u],
      sin_int_mul_pi,mul_zero]
  · exact theorem_9_3_4 m t ⟨_,by positivity,fun n _ => p277_l58_corrected g n⟩

-- 278:72-72 SineMultiplierCounterexample
theorem exercise_9_3_15_c : ∃ a : SeqR, ordered a ∧ divergent (fun n => a n*sin n) := by
  have m := (p081_l22 (by norm_num : (0:ℝ)<1/2) (by norm_num)).1
  have a := example_9_3_6_b m example_3_1_6_a 1
  simp only [mul_one] at a
  have h : ∀ k : ℤ, (2:ℝ) ≠ 2*k*π := by
    intro k e
    have p : (0:ℝ) < k := by
      by_contra! f; nlinarith [mul_nonpos_of_nonpos_of_nonneg f pi_pos.le]
    have l : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by exact_mod_cast (show (0:ℤ)<k by exact_mod_cast p))
    nlinarith [pi_gt_three]
  refine ⟨_,a,fun g => example_3_7_6_b.2 ?_⟩
  convert exercise_3_7_4 (scaleSeries 2 g) (example_9_3_6_a_corrected m example_3_1_6_a h).2 using 1
  ext n; simp only [Pi.add_apply,mul_comm (n:ℝ) 2,cos_two_mul']; linear_combination -(1/(n:ℝ)) * sin_sq_add_cos_sq (n:ℝ)

abbrev FiniteCosineIdentity := @p277_l43
abbrev FiniteSineIdentity := @p277_l56
abbrev CosineResonance := @example_9_3_6_a_counterexample
abbrev CosineOffResonance := @example_9_3_6_a_corrected
abbrev SineDenominatorObstruction := @p277_l58_counterexample
abbrev HalfAngleSineBound := @p277_l58_corrected
abbrev SineConvergence := @example_9_3_6_b
abbrev SineMultiplierCounterexample := @exercise_9_3_15_c

end
end Bartle.RealAnalysis.Chapter09
