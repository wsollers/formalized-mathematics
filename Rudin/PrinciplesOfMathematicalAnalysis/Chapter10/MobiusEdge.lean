import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Spiral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
variable {δ : ℝ}

local notation "M" => exercise_10_32_map
local notation "r" => helper_band_radius

local notation "H" => helper_angular_period
local notation "Z" => helper_complex_path
local notation "idx" => Chapter08.helper_index

local notation "P" => helper_xy
local notation "X" => (fun u : ℝ => M (0+π*u) (-δ))
local notation "Y" => (fun u : ℝ => M π (-δ+2*δ*u))
local notation "Z₃" => (fun u : ℝ => M (π+(-π)*u) δ)
local notation "U" => (fun u : ℝ => M 0 (δ-2*δ*u))
local notation "Γ" => (fun u : ℝ => M u (-δ))

theorem exercise_10_32_boundary :
    X 0 = ![1,0,-δ] ∧ X 1 = ![1,0,δ] ∧ Z₃ 0 = X 0 ∧ Z₃ 1 = X 1 ∧
    Y = U ∧ U = fun u : ℝ => ![1,0,δ-2*δ*u] := by
  have e : Y = U := by
    funext u
    simp [exercise_10_32_map,helper_band_radius,sub_eq_add_neg,add_comm]
  rw [e]
  simp [exercise_10_32_map,helper_band_radius]
noncomputable abbrev MobiusParametricBoundary := @exercise_10_32_boundary

theorem exercise_10_32_edge :
    (∀ u : ℝ, Γ (π*u) = X u) ∧
    (∀ u : ℝ, Γ (π+π*u) = Z₃ (1-u)) ∧ Γ 0 = Γ (2*π) := by
  refine ⟨fun u => by simp,?_,by simp [exercise_10_32_map,helper_band_radius,
    show 2*(2*π) = 2*π+2*π by ring,cos_add,sin_add]⟩
  intro u
  dsimp only
  rw [show π+-π*(1-u) = π*u by ring]
  simp [exercise_10_32_map,helper_band_radius,show 2*(π+π*u) = 2*π+2*(π*u) by ring,
    sin_add,cos_add]
noncomputable abbrev MobiusGeometricEdge := @exercise_10_32_edge

theorem exercise_10_32_winding (h : 0 < δ) (p : δ < 1) :
    idx 0 1 (Z (P X)) = 1 ∧ idx 0 1 (Z (P Z₃)) = -1 := by
  have a := helper_band_spiral (t := -δ) (by rwa [abs_neg,abs_of_pos h]) 0 π
  have b := helper_band_spiral (t := δ) (by rwa [abs_of_pos h]) π (-π)
  have u : P X 0 = P X 1 := by simp [helper_xy,exercise_10_32_map,helper_band_radius]
  have w : P Z₃ 0 = P Z₃ 1 := by simp [helper_xy,exercise_10_32_map,helper_band_radius]
  rw [← exercise_10_21_f zero_le_one (fun _ _ => a.1.contDiffAt) u (fun t _ => a.2.1 t),
    ← exercise_10_21_f zero_le_one (fun _ _ => b.1.contDiffAt) w (fun t _ => b.2.1 t),
    a.2.2,b.2.2]
  have k : 2 * π ≠ 0 := by positivity
  simp [k]
noncomputable abbrev SpiralWindingNumbers := @exercise_10_32_winding

theorem exercise_10_32_integrals (h : 0 < δ) (p : δ < 1) :
    H (P X) 0 1 + H (P Y) 0 1 + H (P Z₃) 0 1 + H (P U) 0 1 = 0 ∧
    H (P Γ) 0 (2*π) = 4*π := by
  have a := helper_band_spiral (t := -δ) (by rwa [abs_neg,abs_of_pos h]) 0 π
  have b := helper_band_spiral (t := δ) (by rwa [abs_of_pos h]) π (-π)
  have e : P U = fun _ => ![1,0] := by
    funext u; simp [helper_xy,exercise_10_32_map,helper_band_radius]
  have l : H (P U) 0 1 = 0 := by
    rw [e,helper_angular_period,definition_10_11_line (γ := fun _ : ℝ => (![1,0] : R 2)) _ zero_le_one
      (fun _ _ _ => differentiableAt_const _)]
    simp
  constructor
  · rw [(exercise_10_32_boundary (δ := δ)).2.2.2.2.1,l,a.2.2,b.2.2];ring
  have d (u : ℝ) : HasDerivAt (fun s => 2*s) 2 u := by
    simpa using (hasDerivAt_id' u).const_mul 2
  have q := helper_spiral_period (ρ := fun u => r u (-δ)) (a := 0) (b := 2*π)
    (by positivity) (by unfold helper_band_radius; fun_prop)
    (fun _ => helper_band_positive _ (by rwa [abs_neg,abs_of_pos h])) d
  exact q.trans (by ring)
noncomputable abbrev MobiusAngularIntegrals := @exercise_10_32_integrals

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
