import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.GreenFields

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
variable {E : Set (R 3)} {g h : (R 3) → ℝ} {x : R 3}

local notation "G" => helper_nabla
local notation "D" => helper_div
local notation "W" => helper_weighted
local notation "A" => helper_skew_field

local notation "N" => definition_10_49_normal
local notation "B" => definition_10_31_union
local notation "Ω" => helper_region
variable {t : List ((R 3) → R 3)}

def helper_boundary_integral (t : List ((R 3) → R 3)) (f : (R 3) → (R 3) → ℝ) :=
  ((B t).map fun z => ((z.1 : ℤ) : ℝ) * ∫ u in example_10_4_simplex 2,
    f (z.2 u) (N z.2 u) * helper_length (definition_10_46 z.2 u)).sum
noncomputable abbrev ScalarNormalBoundaryIntegral := @helper_boundary_integral
local notation "S" => helper_boundary_integral

theorem exercise_10_31_first (o : IsOpen E) (a : ContDiffOn ℝ 2 g E)
    (b : ContDiffOn ℝ 2 h E) (r : helper_decomposition E t) :
    (∫ y in Ω t, g y * D (G h) y + G g y ⬝ᵥ G h y) =
      S t (fun y ν => g y * (G h y ⬝ᵥ ν)) := by
  trans ∫ y in Ω t, definition_10_42_div (W g h) y
  · have m := helper_region_compact r.1
    exact setIntegral_congr_fun m.1.measurableSet fun y hy => (exercise_10_31 o a b (m.2 hy)).symm
  rw [theorem_10_51 o (helper_weighted_c1 o a b) r]
  simp only [helper_boundary_integral,helper_flux_integral,helper_weighted,smul_dotProduct,smul_eq_mul]
noncomputable abbrev FirstGreenIdentity := @exercise_10_31_first

theorem exercise_10_31_second (o : IsOpen E) (a : ContDiffOn ℝ 2 g E)
    (b : ContDiffOn ℝ 2 h E) (r : helper_decomposition E t) :
    (∫ y in Ω t, g y * D (G h) y - h y * D (G g) y) =
      S t (fun y ν => g y * (G h y ⬝ᵥ ν) - h y * (G g y ⬝ᵥ ν)) := by
  trans ∫ y in Ω t, definition_10_42_div (A g h) y
  · have m := helper_region_compact r.1
    exact setIntegral_congr_fun m.1.measurableSet fun y hy => (helper_skew_div o a b (m.2 hy)).symm
  have u : ContDiffOn ℝ 1 (A g h) E :=
    (helper_weighted_c1 o a b).sub (helper_weighted_c1 o b a)
  rw [theorem_10_51 o u r]
  simp only [helper_boundary_integral,helper_flux_integral,helper_skew_field,Pi.sub_apply,
    helper_weighted,sub_dotProduct,smul_dotProduct,smul_eq_mul]
noncomputable abbrev SecondGreenIdentity := @exercise_10_31_second

theorem exercise_10_31_normal (o : IsOpen E) (b : ContDiffOn ℝ 2 h E)
    (r : helper_decomposition E t) (z : EqOn (D (G h)) 0 E) :
    S t (fun y ν => G h y ⬝ᵥ ν) = 0 := by
  change helper_flux_integral (G h) (B t) = 0
  rw [← theorem_10_51 o (helper_nabla_c1 o b) r]
  exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => z ((helper_region_compact r.1).2 hy)
noncomputable abbrev HarmonicTotalNormalDerivative := @exercise_10_31_normal

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
