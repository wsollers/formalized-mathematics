import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Polar
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Complex
open scoped Real

theorem exercise_9_18 (z : ℂ) : (z^2).re = z.re^2-z.im^2 ∧ (z^2).im = 2*z.re*z.im := by
  simp [sq]; ring
noncomputable abbrev ComplexSquareMap := @exercise_9_18

theorem helper_half_exp {w : ℂ} (h : w ≠ 0) : exp (log w / 2)^2 = w := by
  rw [sq,← exp_add,add_halves,exp_log h]
noncomputable abbrev HalfLogSquare := @helper_half_exp

theorem exercise_9_18_range : Function.Surjective (fun z : ℂ => z^2) := by
  intro w
  by_cases h : w = 0
  · exact ⟨0,by simp [h]⟩
  exact ⟨_,helper_half_exp h⟩
noncomputable abbrev SquareSurjective := @exercise_9_18_range

theorem exercise_9_18_derivative (z : ℂ) :
    (∀ v, fderiv ℝ (fun u : ℂ => u^2) z v = v*(2*z)) ∧
    exercise_9_17_jacobian (fun u : ℂ => u^2) z = 4*‖z‖^2 := by
  have d : HasDerivAt (fun u : ℂ => u^2) (2*z) z := by
    simpa using! (hasDerivAt_id' z).pow 2
  simpa [norm_mul,mul_pow,show (2:ℝ)^2 = 4 by norm_num] using helper_complex_jacobian d
noncomputable abbrev SquareJacobian := @exercise_9_18_derivative

theorem exercise_9_18_origin (s : Set ℂ) (hs : s ∈ 𝓝 0) :
    ¬ InjOn (fun z : ℂ => z^2) s := by
  have L : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℂ)
  obtain ⟨z,hz,u,v⟩ := ((show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).and
    ((show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ s from hs).and (L.eventually hs) |>.filter_mono
      nhdsWithin_le_nhds)).exists
  intro h
  have e : z = -z := h u v (by simp)
  exact hz (by linear_combination e / 2)
noncomputable abbrev BranchPoint := @exercise_9_18_origin

def exercise_9_18_inverse (a w : ℂ) := a * exp (log (w/a^2)/2)
noncomputable abbrev LocalSquareRoot := @exercise_9_18_inverse

theorem exercise_9_18_right {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    exercise_9_18_inverse a w ^ 2 = w := by
  rw [exercise_9_18_inverse,mul_pow,helper_half_exp (div_ne_zero hw (pow_ne_zero _ ha))]
  field_simp
noncomputable abbrev SquareRightInverse := @exercise_9_18_right

theorem exercise_9_18_branch {a : ℂ} (ha : a ≠ 0) :
    exercise_9_18_inverse a (a^2) = a ∧
    HasDerivAt (exercise_9_18_inverse a) (2*a)⁻¹ (a^2) := by
  have h := pow_ne_zero 2 ha
  have E : exercise_9_18_inverse a (a^2) = a := by simp [exercise_9_18_inverse,div_self h]
  have H : a^2/a^2 ∈ slitPlane := by simp [div_self h]
  have d : DifferentiableAt ℂ (exercise_9_18_inverse a) (a^2) := by
    unfold exercise_9_18_inverse
    fun_prop (disch := assumption)
  have L := d.hasDerivAt.pow 2
  have Z := L.congr_of_eventuallyEq (f₁ := fun z => z) (by
    filter_upwards [eventually_ne_nhds h] with w hw using (exercise_9_18_right ha hw).symm)
  have k := Z.unique (hasDerivAt_id' _)
  simp only [E, Nat.cast_ofNat, Nat.reduceSub, pow_one] at k
  refine ⟨E,?_⟩
  rw [inv_eq_of_mul_eq_one_right k]
  exact d.hasDerivAt
noncomputable abbrev SquareRootDerivative := @exercise_9_18_branch

theorem exercise_9_18_left {a : ℂ} (ha : a ≠ 0) :
    ∀ᶠ z in 𝓝 a, exercise_9_18_inverse a (z^2) = z := by
  obtain ⟨e,d⟩ := exercise_9_18_branch ha
  have L : Tendsto (fun z => exercise_9_18_inverse a (z^2) + z) (𝓝 a) (𝓝 (a+a)) := by
    have c := d.continuousAt.tendsto.comp ((continuous_id.pow 2).tendsto a)
    rw [e] at c
    exact c.add tendsto_id
  filter_upwards [eventually_ne_nhds ha, L.eventually (eventually_ne_nhds
    (by rw [← two_mul]; exact mul_ne_zero (by norm_num) ha : a+a ≠ 0))] with z hz hn
  have H := exercise_9_18_right ha (pow_ne_zero 2 hz)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← sq_sub_sq, H, sub_self] :
    (exercise_9_18_inverse a (z^2)+z)*(exercise_9_18_inverse a (z^2)-z) = 0)).resolve_left hn)
noncomputable abbrev SquareLeftInverse := @exercise_9_18_left

theorem exercise_9_18_local {a : ℂ} (ha : a ≠ 0) :
    (∃ U ∈ 𝓝 a, InjOn (fun z : ℂ => z^2) U) ∧
    ContinuousAt (exercise_9_18_inverse a) (a^2) ∧
    (∀ v, fderiv ℝ (exercise_9_18_inverse a) (a^2)
      (fderiv ℝ (fun z : ℂ => z^2) a v) = v) := by
  have d := (exercise_9_18_branch ha).2
  refine ⟨⟨_,exercise_9_18_left ha,?_⟩,d.continuousAt,fun v => ?_⟩
  · intro x hx y hy e
    exact Eq.trans (Eq.symm hx) ((congrArg (exercise_9_18_inverse a) e).trans hy)
  rw [(helper_complex_jacobian d).1,(exercise_9_18_derivative a).1,
    mul_inv_cancel_right₀ (mul_ne_zero (by norm_num) ha)]
noncomputable abbrev RegularSquareInverse := @exercise_9_18_local

theorem exercise_9_18_point :
    let a : ℂ := ⟨0,π/3⟩
    (a^2).re = -(π/3)^2 ∧ (a^2).im = 0 ∧
    exercise_9_18_inverse a (a^2) = a ∧
    HasDerivAt (exercise_9_18_inverse a) (2*a)⁻¹ (a^2) := by
  dsimp only
  refine ⟨by simp [sq],by simp [sq],exercise_9_18_branch ?_⟩
  intro e
  have h := congrArg Complex.im e
  simp at h
noncomputable abbrev SquareAtImaginaryPoint := @exercise_9_18_point

theorem exercise_9_18_lines (c : ℝ) :
    (fun z : ℂ => z^2) '' {z | z.re = c} = range (fun t : ℝ => (⟨c^2-t^2,2*c*t⟩ : ℂ)) ∧
    (fun z : ℂ => z^2) '' {z | z.im = c} = range (fun t : ℝ => (⟨t^2-c^2,2*t*c⟩ : ℂ)) := by
  constructor
  · ext w
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      change x = c at h
      subst x
      exact ⟨y,(Complex.ext (exercise_9_18 _).1 (exercise_9_18 _).2).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨⟨c,t⟩,rfl,Complex.ext (exercise_9_18 _).1 (exercise_9_18 _).2⟩
  · ext w
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      change y = c at h
      subst y
      exact ⟨x,(Complex.ext (exercise_9_18 _).1 (exercise_9_18 _).2).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨⟨t,c⟩,rfl,Complex.ext (exercise_9_18 _).1 (exercise_9_18 _).2⟩
noncomputable abbrev ParabolicLineImages := @exercise_9_18_lines

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
