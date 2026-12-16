import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AngularIndex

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

theorem helper_ratio_slit {z w : ℂ} (h : w ≠ 0)
    (a : ∀ t ∈ Icc (0:ℝ) 1, (1-(t:ℂ)) * z + t*w ≠ 0) :
    z / w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! b
  let x := (z/w).re
  have l : x ≤ 0 := b.1
  have e : (x:ℂ) = z/w := by apply Complex.ext <;> simp [x,b.2]
  have p : 0 < 1-x := by linarith
  apply a (-x/(1-x)) ⟨div_nonneg (neg_nonneg.mpr l) p.le,(div_le_one p).mpr (by linarith)⟩
  have k : z = x*w := (div_eq_iff h).mp e.symm
  have n : 1 - (x:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  push_cast
  rw [k]
  field_simp
  ring
noncomputable abbrev StraightSegmentSlitRatio := @helper_ratio_slit

theorem helper_complex_continuous (c : ∀ t ∈ D, ContDiffAt ℝ 1 g t) :
    ContinuousOn (Z g) D := by
  have d (i : Fin 2) : ContinuousOn (fun t => g t i) D :=
    fun t h => (contDiffAt_pi.mp (c t h) i).continuousAt.continuousWithinAt
  exact (Complex.continuous_ofReal.comp_continuousOn (d 0)).add
    ((Complex.continuous_ofReal.comp_continuousOn (d 1)).mul continuousOn_const)
noncomputable abbrev ComplexPathContinuity := @helper_complex_continuous

theorem exercise_10_21_b {r : ℝ} (p : 0 < r) (c : ∀ t ∈ D, ContDiffAt ℝ 1 g t)
    (e : g 0 = g (2*π)) (a : ∀ t ∈ D, ∀ u ∈ Icc (0:ℝ) 1,
      (1-u) • g t + u • γ r t ≠ 0) : H g 0 (2*π) = 2*π := by
  obtain ⟨f,n,q⟩ := example_10_36_loop p
  have d : ∀ t ∈ D, ContDiffAt ℝ 1 (γ r) t := fun _ _ => f.contDiffAt.of_le (by simp)
  have k : ∀ t ∈ D, g t ≠ 0 := fun t h => by simpa using a t h 0 (by simp)
  have l : ∀ t ∈ D, γ r t ≠ 0 := fun t _ => n t
  have w : ∀ t ∈ D, Z (γ r) t ≠ 0 :=
    fun t h => mt (helper_complex_zero _ _).mp (l t h)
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
  have m := Chapter08.helper_index_ratio (by positivity) (helper_complex_continuous d)
    (by simp [helper_complex_path,q]) w (helper_complex_continuous c)
    (by simp [helper_complex_path,e]) z
  rw [← exercise_10_21_f (by positivity) c e k,← exercise_10_21_f (by positivity) d q l] at m
  have y : H (γ r) 0 (2*π) = 2*π := example_10_36_integral p
  rw [y] at m
  exact (div_left_inj' (by positivity : 2*π ≠ 0)).mp (Complex.ofReal_injective m)
noncomputable abbrev AngularStraightHomotopy := @exercise_10_21_b

theorem exercise_10_21_c (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0:ℝ)..2*π, a*b / (a^2*cos t^2 + b^2*sin t^2)) = 2*π := by
  let f := fun t => (![a*cos t,b*sin t] : R 2)
  have d : ContDiff ℝ 1 f := contDiff_pi.mpr fun i => by
    fin_cases i <;> simp [f] <;> fun_prop
  have z : H f 0 (2*π) = 2*π := by
    apply exercise_10_21_b one_pos (fun _ _ => d.contDiffAt) (by simp [f])
    intro t _ u hu h
    have w (x : ℝ) (p : 0 < x) : 0 < (1-u)*x + u := by
      rcases hu.1.eq_or_lt with e|e
      · rw [← e]; simpa
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) p.le) e
    have v := congrFun h 0
    have y := congrFun h 1
    simp [f,example_10_36_circle] at v y
    have i := (mul_eq_zero.mp (show ((1-u)*a+u)*cos t = 0 by linarith)).resolve_left (w a ha).ne'
    have j := (mul_eq_zero.mp (show ((1-u)*b+u)*sin t = 0 by linarith)).resolve_left (w b hb).ne'
    simpa [i,j] using sin_sq_add_cos_sq t
  rw [helper_angular_period,definition_10_11_line _ (by positivity)
    (fun t _ i => (contDiff_pi.mp d i).differentiable one_ne_zero t)] at z
  refine Eq.trans ?_ z
  apply intervalIntegral.integral_congr
  intro t _
  have v := ((hasDerivAt_cos t).const_mul a).deriv
  have y := ((hasDerivAt_sin t).const_mul b).deriv
  simp [Fin.sum_univ_two,f,example_10_36,v,y,mul_pow]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← neg_div,← add_div]
  congr 1
  linear_combination -a*b*(sin_sq_add_cos_sq t)
noncomputable abbrev AngularEllipseIntegral := @exercise_10_21_c

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
