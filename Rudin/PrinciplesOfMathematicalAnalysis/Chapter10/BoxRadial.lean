import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BoxFlux
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AnglePotential

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
local notation "I" => Icc (0:ℝ) 1
variable {E : Set (R 3)} {p : Fin 3} {b : ℝ} {f : (R 3) → ℝ}

local notation "B" => helper_reset
local notation "J" => helper_box_integral

local notation "D" => definition_10_42_div
local notation "K" => definition_10_42_curl
local notation "F" => definition_10_42_flux
local notation "L" => definition_10_42_line
variable {G : (R 3) → R 3} {c : ℝ}

local notation "A" => exercise_10_22_potential
local notation "W" => (helper_axis_radius ⁻¹' Ioi (0:ℝ))

theorem exercise_10_27_radial (b : ℝ) {x : R 3} (hx : x ∈ W) :
    exercise_10_27_field (fun y j => helper_flux j y) b 0 x = A x := by
  have m : MapsTo (fun s => B 2 s x) (uIcc 0 (x 2)) W := by
    intro s _
    simpa [helper_reset,helper_axis_radius] using hx
  have k (i : Fin 3) := helper_box_ftc helper_axis_open
    (contDiffOn_pi.mp helper_potential_smooth i) m
  have r (i : Fin 3) : A (B 2 0 x) i = 0 := by
    fin_cases i <;> simp [helper_reset,exercise_10_22_potential,helper_polar_factor]
  have e (s : ℝ) (hs : s ∈ uIcc 0 (x 2)) := exercise_10_22_curl (m hs)
  have z : J 1 b (helper_flux 2) (B 2 0 x) = 0 := by
    simp [helper_box_integral,helper_flux,helper_reset]
  have a : J 2 0 (helper_flux 1) x = A x 0 := by
    have u := k 0
    rw [r,sub_zero] at u
    refine Eq.trans ?_ u
    apply intervalIntegral.integral_congr
    intro s hs
    have q := congrFun (e s hs) 1
    simp only [definition_10_42_curl,Matrix.cons_val_one] at q
    rw [show (fun y => A y 2) = fun _ => 0 from rfl] at q
    simpa using q.symm
  have d : J 2 0 (helper_flux 0) x = - A x 1 := by
    have u := k 1
    rw [r,sub_zero] at u
    rw [← u,helper_box_integral,helper_box_integral,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    have q := congrFun (e s hs) 0
    simp only [definition_10_42_curl,Matrix.cons_val_zero] at q
    rw [show (fun y => A y 2) = fun _ => 0 from rfl] at q
    simpa using q.symm
  change ![J 2 0 (helper_flux 1) x - J 1 b (helper_flux 2) (B 2 0 x),
    -J 2 0 (helper_flux 0) x,0] = A x
  rw [a,d,z,sub_zero,neg_neg]
  rfl
noncomputable abbrev BoxRadialPrimitive := @exercise_10_27_radial

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
