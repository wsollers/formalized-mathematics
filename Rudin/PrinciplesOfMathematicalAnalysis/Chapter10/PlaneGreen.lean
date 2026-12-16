import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.GreenFields

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
variable {E : Set (R 2)} {g h : (R 2) → ℝ} {x : R 2}

local notation "G" => helper_nabla
local notation "D" => helper_div
local notation "W" => helper_weighted
local notation "A" => helper_skew_field

variable {t : List ((R 2) → R 2)}
local notation "Ω" => helper_region

/-- The outward normal times arc length along a positive planar boundary is (dy, -dx). -/
def helper_plane_flux (t : List ((R 2) → R 2)) (H : (R 2) → R 2) :=
  definition_10_30_integral (definition_10_31_union t)
    (helper_green (fun x => -H x 1) (fun x => H x 0))
noncomputable abbrev PlanarOutwardFlux := @helper_plane_flux

theorem helper_plane_divergence (o : IsOpen E) (r : helper_decomposition E t)
    {H : (R 2) → R 2} (a : ContDiffOn ℝ 1 H E) :
    (∫ x in Ω t, D H x) = helper_plane_flux t H := by
  unfold helper_plane_flux
  rw [theorem_10_45 o r (contDiffOn_pi.mp a 1).neg (contDiffOn_pi.mp a 0)]
  simp [helper_div,Fin.sum_univ_two,fderiv_fun_neg,sub_eq_add_neg]
noncomputable abbrev PlaneDivergenceTheorem := @helper_plane_divergence

theorem exercise_10_31_d (o : IsOpen E) (a : ContDiffOn ℝ 2 g E)
    (b : ContDiffOn ℝ 2 h E) (r : helper_decomposition E t) :
    (∫ y in Ω t, g y * D (G h) y + G g y ⬝ᵥ G h y) = helper_plane_flux t (W g h) ∧
    (∫ y in Ω t, g y * D (G h) y - h y * D (G g) y) = helper_plane_flux t (A g h) := by
  have m := helper_region_compact r.1
  have u : ContDiffOn ℝ 1 (A g h) E :=
    (helper_weighted_c1 o a b).sub (helper_weighted_c1 o b a)
  rw [← helper_plane_divergence o r (helper_weighted_c1 o a b),← helper_plane_divergence o r u]
  exact ⟨setIntegral_congr_fun m.1.measurableSet fun y hy => (exercise_10_31 o a b (m.2 hy)).symm,
    setIntegral_congr_fun m.1.measurableSet fun y hy => (helper_skew_div o a b (m.2 hy)).symm⟩
noncomputable abbrev PlanarGreenIdentities := @exercise_10_31_d

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
