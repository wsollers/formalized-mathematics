import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Angular
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Stability

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "η" => example_10_36
local notation "γ" => example_10_36_circle
local notation "idx" => Chapter08.helper_index
variable {a b : ℝ} {g : ℝ → R 2}

theorem exercise_10_21 :
    definition_10_34_closed ({0}ᶜ : Set (R 2)) η ∧
    ∀ r : ℝ, 0 < r → definition_10_11_integral η
      ((fun u : R 1 => u 0) ⁻¹' Icc 0 (2*π)) (fun u => γ r (u 0)) = 2*π :=
  ⟨example_10_36_closed,fun _ h => example_10_36_integral h⟩
noncomputable abbrev AngularClosedness := @exercise_10_21

def helper_complex_path (g : ℝ → R 2) (t : ℝ) : ℂ :=
  (g t 0 : ℂ) + g t 1 * Complex.I
noncomputable abbrev ComplexPlanePath := @helper_complex_path

def helper_angular_period (g : ℝ → R 2) (a b : ℝ) :=
  definition_10_11_integral η ((fun u : R 1 => u 0) ⁻¹' Icc a b) (fun u => g (u 0))
noncomputable abbrev AngularPeriod := @helper_angular_period

local notation "Z" => helper_complex_path
local notation "H" => helper_angular_period

theorem helper_complex_zero (g : ℝ → R 2) (t : ℝ) : Z g t = 0 ↔ g t = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · simpa [helper_complex_path] using congrArg Complex.re h
    simpa [helper_complex_path] using congrArg Complex.im h
  intro h; simp [helper_complex_path,h]
noncomputable abbrev PlanePathZero := @helper_complex_zero

theorem exercise_10_21_f (h : a ≤ b) (c : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t)
    (e : g a = g b) (u : ∀ t ∈ Icc a b, g t ≠ 0) :
    ((H g a b / (2*π) : ℝ) : ℂ) = idx a b (Z g) := by
  let d (j : Fin 2) := deriv (fun t => g t j)
  let v := fun t => (d 0 t : ℂ) + d 1 t * Complex.I
  have D (j : Fin 2) (t) (ht : t ∈ Icc a b) :=
    (contDiffAt_pi.mp (c t ht) j).differentiableAt one_ne_zero
  have p (j : Fin 2) : ContinuousOn (d j) (Icc a b) :=
    fun t ht => ((contDiffAt_pi.mp (c t ht) j).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have w (t) (ht : t ∈ Icc a b) : HasDerivAt (Z g) (v t) t :=
    (D 0 t ht).hasDerivAt.ofReal_comp.add ((D 1 t ht).hasDerivAt.ofReal_comp.mul_const _)
  have z : ContinuousOn (Z g) (Icc a b) := fun t ht => (w t ht).continuousAt.continuousWithinAt
  have n (t) (ht : t ∈ Icc a b) := mt (helper_complex_zero g t).mp (u t ht)
  have l : ContinuousOn v (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn (p 0)).add ((Complex.continuous_ofReal.comp_continuousOn (p 1)).mul continuousOn_const)
  have r (t) (ht : t ∈ Ico a b) := (w t (Ico_subset_Icc_self ht)).hasDerivWithinAt (s := Ici t)
  obtain ⟨m,q⟩ := Chapter08.exercise_8_23 h z (by simp [helper_complex_path,e]) n l r
  rw [Chapter08.exercise_8_23_lift h z n l r,q]
  have y : H g a b = (∫ t in a..b, v t / Z g t).im := by
    rw [helper_angular_period,definition_10_11_line _ h (fun t ht j => D j t ht),
      intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    have i := (l.div z n).integrableOn_compact isCompact_Icc (μ := volume)
    rw [← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
    refine Eq.trans ?_ (integral_im (𝕜 := ℂ) i)
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    simp [RCLike.im,Fin.sum_univ_two,example_10_36,v,d,helper_complex_path,
      Complex.div_im,Complex.normSq_apply]
    <;> ring
  rw [y,(div_eq_iff (by exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero)).mp q]
  simp [Complex.mul_im,Complex.mul_re]
noncomputable abbrev AngularIndex := @exercise_10_21_f

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
