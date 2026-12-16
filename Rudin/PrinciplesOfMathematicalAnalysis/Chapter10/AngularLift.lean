import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AngularCharts
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AngularHomotopy

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "η" => example_10_36
local notation "γ" => example_10_36_circle
local notation "idx" => Chapter08.helper_index
variable {a b : ℝ} {g : ℝ → R 2}

local notation "Z" => helper_complex_path
local notation "H" => helper_angular_period
local notation "D" => Icc (0:ℝ) (2*π)

def helper_angle_speed (g : ℝ → R 2) (t : ℝ) :=
  ∑ j, η (fun _ => j) (g t) * deriv (fun u => g u j) t
noncomputable abbrev AngularSpeed := @helper_angle_speed
local notation "V" => helper_angle_speed

theorem helper_chart_exists {x : R 2} (h : x ≠ 0) :
    ∃ (i : Fin 2) (f : (R 2) → ℝ), x i ≠ 0 ∧
    (∀ a : ℝ, a ≠ 0 → ∀ y, f (a • y) = f y) ∧
    ∀ y, y i ≠ 0 → DifferentiableAt ℝ f y ∧ ∀ I, definition_10_18_df f I y = η I y := by
  by_cases p : x 0 = 0
  · have b : x 1 ≠ 0 := fun z => h (by funext j; fin_cases j <;> assumption)
    refine ⟨1,fun y => -arctan (y 0 / y 1),b,?_,?_⟩
    · intro a ha y; simp [mul_div_mul_left _ _ ha]
    intro y hy
    refine ⟨?_,fun I => (exercise_10_21_d y I).2.1 hy⟩
    exact ((differentiableAt_arctan _).comp y
      (show DifferentiableAt ℝ (fun z : R 2 => z 0 / z 1) y by fun_prop (disch := exact hy))).neg
  refine ⟨0,fun y => arctan (y 1 / y 0),p,?_,?_⟩
  · intro a ha y; simp [mul_div_mul_left _ _ ha]
  intro y hy
  refine ⟨?_,fun I => (exercise_10_21_d y I).1 hy⟩
  exact (differentiableAt_arctan _).comp y
    (show DifferentiableAt ℝ (fun z : R 2 => z 1 / z 0) y by fun_prop (disch := exact hy))
noncomputable abbrev ScaleInvariantAngularChart := @helper_chart_exists

theorem helper_chart_speed {f : (R 2) → ℝ} {t : ℝ} (c : DifferentiableAt ℝ g t)
    (h : DifferentiableAt ℝ f (g t) ∧ ∀ I, definition_10_18_df f I (g t) = η I (g t)) :
    HasDerivAt (f ∘ g) (V g t) t := by
  apply (h.1.comp t c).hasDerivAt.congr_deriv
  rw [← example_10_19_chain h.1 c]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * deriv (fun u => g u i) t) (h.2 (fun _ => i))
noncomputable abbrev ChartAngularSpeed := @helper_chart_speed

theorem helper_circle_speed (t : ℝ) : V (γ 1) t = 1 := by
  simp [helper_angle_speed,Fin.sum_univ_two,example_10_36,example_10_36_circle,
    cos_sq_add_sin_sq]
  <;> nlinarith [sin_sq_add_cos_sq t]
noncomputable abbrev UnitCircleSpeed := @helper_circle_speed

theorem helper_lift_speed {L : ℝ → ℂ} (l : Chapter08.helper_lift 0 (2*π) (Z g) L)
    {t : ℝ} (ht : t ∈ Ioo 0 (2*π)) (c : DifferentiableAt ℝ g t) :
    HasDerivAt (fun s => (L s).im) (V g t) t := by
  let θ := fun s => (L s).im
  have h : D ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have e (s) (hs : s ∈ D) : g s = exp (L s).re • γ 1 (θ s) := by
    have z := l.2 s hs
    funext i
    fin_cases i
    · simpa [helper_complex_path,θ,example_10_36_circle,Complex.exp_re] using congrArg Complex.re z.symm
    simpa [helper_complex_path,θ,example_10_36_circle,Complex.exp_im] using congrArg Complex.im z.symm
  obtain ⟨i,f,a,b,d⟩ := helper_chart_exists ((example_10_36_loop one_pos).2.1 (θ t))
  have p : g t i ≠ 0 := by rw [e t (mem_of_mem_nhds h),Pi.smul_apply,smul_eq_mul]; exact mul_ne_zero (exp_pos _).ne' a
  have m := helper_chart_speed ((example_10_36_loop one_pos).1.differentiable (by simp) (θ t)) (d _ a)
  rw [helper_circle_speed] at m
  have j : ContinuousAt θ t := Complex.continuous_im.continuousAt.comp (l.1.continuousAt h)
  have q : (f ∘ γ 1) ∘ θ =ᶠ[𝓝 t] f ∘ g := by
    filter_upwards [h] with s hs
    simp only [Function.comp_apply,e s hs,b _ (exp_pos _).ne']
  simpa only [div_one] using HasDerivAt.of_comp_left j m (helper_chart_speed c (d _ p)) one_ne_zero q
noncomputable abbrev LocalAngleLiftDerivative := @helper_lift_speed

theorem helper_chart_period {L : ℝ → ℂ} (l : Chapter08.helper_lift 0 (2*π) (Z g) L)
    (c : ∀ t ∈ D, ContDiffAt ℝ 1 g t) : H g 0 (2*π) = (L (2*π)).im - (L 0).im := by
  have p : ContinuousOn (V g) D := by
    apply continuousOn_finsetSum
    intro i _
    have n (t) (ht : t ∈ D) : g t ≠ 0 := by
      rw [ne_eq,← helper_complex_zero,← l.2 t ht]
      exact Complex.exp_ne_zero _
    apply ContinuousOn.mul
    · have a (i : Fin 2) : ContinuousOn (fun t => g t i) D :=
        fun t ht => (contDiffAt_pi.mp (c t ht) i).continuousAt.continuousWithinAt
      apply ContinuousOn.div
      · split
        · exact (a 1).neg
        exact a 0
      · exact ((a 0).pow 2).add ((a 1).pow 2)
      exact fun t ht => helper_radius_ne (n t ht)
    exact fun t ht => ((contDiffAt_pi.mp (c t ht) i).derivWithin (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  rw [helper_angular_period,definition_10_11_line _ (by positivity) (fun t ht j =>
    (contDiffAt_pi.mp (c t ht) j).differentiableAt one_ne_zero)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity)
    (Complex.continuous_im.comp_continuousOn l.1)
    (fun t ht => helper_lift_speed l ht ((c t (Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero))
    (p.intervalIntegrable_of_Icc (by positivity))
noncomputable abbrev ChartPeriodFormula := @helper_chart_period

theorem exercise_10_21_e {r : ℝ} (p : 0 < r) (c : ∀ t ∈ D, ContDiffAt ℝ 1 g t)
    (e : g 0 = g (2*π)) (a : ∀ t ∈ D, ∀ u ∈ Icc (0:ℝ) 1,
      (1-u) • g t + u • γ r t ≠ 0) : H g 0 (2*π) = 2*π := by
  obtain ⟨f,n,q⟩ := example_10_36_loop p
  have d : ∀ t ∈ D, ContDiffAt ℝ 1 (γ r) t := fun _ _ => f.contDiffAt.of_le (by simp)
  have w : ∀ t ∈ D, Z (γ r) t ≠ 0 :=
    fun t _ => mt (helper_complex_zero _ _).mp (n t)
  have z : ∀ t ∈ D, Z g t / Z (γ r) t ∈ Complex.slitPlane := by
    intro t ht
    apply helper_ratio_slit (w t ht)
    intro u hu h
    apply a t ht u hu
    have b := congrArg Complex.re h
    have j := congrArg Complex.im h
    simp [helper_complex_path] at b j
    funext i
    fin_cases i <;> simp <;> linarith
  obtain ⟨L,l⟩ := Chapter08.helper_lift_exists (by positivity) (helper_complex_continuous d) w
  let K := fun t => Complex.log (Z g t / Z (γ r) t)
  have m : Chapter08.helper_lift 0 (2*π) (Z g) (fun t => L t + K t) := by
    refine ⟨l.1.add (((helper_complex_continuous c).div (helper_complex_continuous d) w).clog z),?_⟩
    intro t ht
    rw [Complex.exp_add,l.2 t ht,show Complex.exp (K t) = _ from Complex.exp_log
      (Complex.slitPlane_ne_zero (z t ht)),mul_div_cancel₀ _ (w t ht)]
  have u : K 0 = K (2*π) := by simp [K,helper_complex_path,e,q]
  have y : H (γ r) 0 (2*π) = 2*π := example_10_36_integral p
  rw [helper_chart_period l d] at y
  rw [helper_chart_period m c,Complex.add_im,Complex.add_im,u,add_sub_add_right_eq_sub,y]
noncomputable abbrev AngularLocalHomotopy := @exercise_10_21_e

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
