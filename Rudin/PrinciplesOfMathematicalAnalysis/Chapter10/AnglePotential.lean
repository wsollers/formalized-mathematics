import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SolidAngle
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Curl

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function Real
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
local notation "N" => definition_10_46
local notation "ζ" => example_10_37
local notation "Z" => example_10_32
local notation "D" => Icc (0 : R 2) ![π,2*π]
local notation "F" => definition_10_11_integral
local notation "ρ" => helper_radius
variable {E : Set (R 2)} {Φ : (R 2) → R 3} {u : R 2}

def helper_axis_radius (x : R 3) := x 0^2+x 1^2
noncomputable abbrev AxialRadiusSquared := @helper_axis_radius
local notation "P" => helper_axis_radius
local notation "W" => (P ⁻¹' Ioi (0:ℝ))

def helper_polar_factor (x : R 3) := x 2 / (P x * √(ρ x))
noncomputable abbrev AxialPotentialFactor := @helper_polar_factor
local notation "q" => helper_polar_factor

def exercise_10_22_potential (x : R 3) : R 3 :=
  ![q x * x 1,-(q x * x 0),0]
noncomputable abbrev SolidAnglePotentialField := @exercise_10_22_potential
local notation "A" => exercise_10_22_potential

theorem helper_axis_open : IsOpen W := isOpen_Ioi.preimage (by unfold helper_axis_radius; fun_prop)
noncomputable abbrev OffAxisOpen := @helper_axis_open

theorem helper_axis_positive {x : R 3} (h : x ∈ W) : 0 < ρ x :=
  add_pos_of_pos_of_nonneg (show 0 < P x from h) (sq_nonneg _)
noncomputable abbrev OffAxisPositiveRadius := @helper_axis_positive

theorem helper_factor_smooth : ContDiffOn ℝ 1 q W := by
  unfold helper_polar_factor
  apply ContDiffOn.div (by fun_prop)
  · apply ContDiffOn.mul (by unfold helper_axis_radius; fun_prop)
    exact (show ContDiffOn ℝ 1 helper_radius W by unfold helper_radius; fun_prop).sqrt
      (fun x hx => (helper_axis_positive hx).ne')
  exact fun x hx => (mul_pos (show 0 < P x from hx) (Real.sqrt_pos.mpr (helper_axis_positive hx))).ne'
noncomputable abbrev AxialFactorSmooth := @helper_factor_smooth

theorem helper_potential_smooth : ContDiffOn ℝ 1 A W := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i <;> simp [exercise_10_22_potential]
  · exact helper_factor_smooth.mul (by fun_prop)
  · exact (helper_factor_smooth.mul (by fun_prop)).neg
  · exact contDiffOn_const
noncomputable abbrev OffAxisPotentialSmooth := @helper_potential_smooth

theorem helper_potential_derivative {x : R 3} (h : x ∈ W) (j : Fin 3) :
    fderiv ℝ q x (v j) =
    (((v j : R 3) 2) * (P x * √(ρ x)) -
    x 2 * (2*(x 0*(v j : R 3) 0 + x 1*(v j : R 3) 1)*√(ρ x) +
      P x * (2*x j / (2*√(ρ x))))) / (P x * √(ρ x))^2 := by
  have b := helper_axis_positive h
  have c := (helper_factor_smooth.contDiffAt (helper_axis_open.mem_nhds h)).differentiableAt one_ne_zero
  apply (c.hasFDerivAt.hasLineDerivAt (v j)).unique
  let y : ℝ → R 3 := fun t => x + t • (v j)
  have g (l : Fin 3) : HasDerivAt (fun t => y t l) ((v j : R 3) l) 0 := by
    simpa [y] using ((hasDerivAt_id' (0:ℝ)).mul_const ((v j : R 3) l)).const_add (x l)
  have t : y 0 = x := by simp [y]
  have r : HasDerivAt (fun t => ρ (y t)) (2*x j) 0 := by
    have z := (((g 0).pow 2).add ((g 1).pow 2)).add ((g 2).pow 2)
    fin_cases j <;> simpa [helper_radius,t,Pi.single_apply] using! z
  have a : HasDerivAt (fun t => P (y t))
      (2*(x 0*(v j : R 3) 0 + x 1*(v j : R 3) 1)) 0 := by
    apply (((g 0).pow 2).add ((g 1).pow 2)).congr_deriv
    simp [t]; ring
  have z := (g 2).div (a.mul (r.sqrt (by rw [t]; exact b.ne')))
    (by simp only [Pi.mul_apply,t]; exact (mul_pos h (Real.sqrt_pos.mpr b)).ne')
  simp only [Pi.mul_apply,t] at z
  unfold HasLineDerivAt
  convert! z using 1
  <;> ring
noncomputable abbrev AxialFactorPartial := @helper_potential_derivative

set_option maxHeartbeats 1200000 in
theorem exercise_10_22_curl {x : R 3} (h : x ∈ W) :
    definition_10_42_curl A x = fun j => helper_flux j x := by
  have b := helper_axis_positive h
  have p : 0 < P x := h
  have l := sqrt_pos.mpr b
  have c := (helper_factor_smooth.contDiffAt (helper_axis_open.mem_nhds h)).differentiableAt one_ne_zero
  have d (i j : Fin 3) :
      fderiv ℝ (fun y => q y * y i) x (v j) =
      q x * (v j : R 3) i + x i * fderiv ℝ q x (v j) := by
    have a := c.hasFDerivAt.mul (hasFDerivAt_apply (𝕜 := ℝ) i x)
    change HasFDerivAt (fun y => q y * y i) _ x at a
    rw [a.fderiv]; rfl
  have e : ρ x = P x + x 2 ^ 2 := rfl
  have w : x 0 ^ 2 + x 1 ^ 2 = P x := rfl
  funext j
  fin_cases j <;>
    simp only [definition_10_42_curl,exercise_10_22_potential,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two, fderiv_fun_neg,neg_apply,d,
      helper_potential_derivative h,helper_flux] <;>
    simp [helper_polar_factor,Pi.single_apply] <;>
    field_simp <;> ring_nf <;> simp only [Real.sq_sqrt b.le] <;>
    rw [e] <;> unfold helper_axis_radius <;> ring
noncomputable abbrev SolidAnglePotentialCurl := @exercise_10_22_curl

theorem exercise_10_22_e : definition_10_34 W ζ ∧
    definition_10_13 W ζ (definition_10_18 (definition_10_42_line A)) := by
  have e : ζ = definition_10_42_flux (fun x j => helper_flux j x) := by
    funext I x; unfold example_10_37 definition_10_42_flux; split_ifs <;> rfl
  have s : W ⊆ ({0}ᶜ : Set (R 3)) := by
    intro x h a
    have b := helper_axis_positive h
    rw [show x = 0 from a] at b
    simp [helper_radius] at b
  have c : ContinuousOn (fun x j => helper_flux j x) W :=
    continuousOn_pi.mpr (fun j => (helper_flux_c1 j).continuousOn.mono s)
  rw [e]
  have t := (theorem_10_43_field_curl helper_axis_open c helper_potential_smooth).mp
    (fun x hx => (exercise_10_22_curl hx).symm)
  exact ⟨⟨helper_axis_open,_,helper_field_smooth helper_potential_smooth,t⟩,t⟩
noncomputable abbrev SolidAnglePrimitive := @exercise_10_22_e

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
