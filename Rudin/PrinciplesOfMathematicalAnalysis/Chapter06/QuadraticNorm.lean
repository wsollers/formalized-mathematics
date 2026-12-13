import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Holder

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real

def exercise_6_11_norm (f α : ℝ → ℝ) (a b : ℝ) := √(RSIntegral (fun t => f t^2) α a b)
noncomputable abbrev QuadraticSeminorm := @exercise_6_11_norm

theorem helper_square (H : RSIntegrable f α a b) :
    RSIntegrable (fun t => f t^2) α a b := by
  simpa only [sq] using theorem_6_13 H H
noncomputable abbrev IntegrableSquare := @helper_square

theorem helper_square_norm (H : RSIntegrable f α a b) :
    (QuadraticSeminorm f α a b)^2 = RSIntegral (fun t => f t^2) α a b :=
  sq_sqrt (helper_integral_nonneg (helper_square H) (fun t _ => sq_nonneg _))
noncomputable abbrev SquareOfQuadraticSeminorm := @helper_square_norm

theorem exercise_6_11_schwarz (H : RSIntegrable f α a b) (K : RSIntegrable g α a b) :
    RSIntegral (fun t => f t*g t) α a b ≤ QuadraticSeminorm f α a b * QuadraticSeminorm g α a b := by
  have T := exercise_6_10_real (theorem_6_13_abs H).1 (theorem_6_13_abs K).1
    (fun t _ => abs_nonneg _) (fun t _ => abs_nonneg _) Real.HolderConjugate.two_two
  have D : ∀ t : ℝ, |t| ^ (2:ℝ) = t^2 := by intro t; rw [Real.rpow_two,sq_abs]
  simp only [D] at T
  unfold QuadraticSeminorm exercise_6_11_norm
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,one_div]
  apply le_trans _ T
  exact theorem_6_12_b (theorem_6_13 H K)
    (theorem_6_13 (theorem_6_13_abs H).1 (theorem_6_13_abs K).1)
    (fun t _ => by rw [← abs_mul]; exact le_abs_self _)
noncomputable abbrev IntegralSchwarz := @exercise_6_11_schwarz

theorem exercise_6_11_minkowski (H : RSIntegrable f α a b) (K : RSIntegrable g α a b) :
    QuadraticSeminorm (fun t => f t+g t) α a b ≤ QuadraticSeminorm f α a b + QuadraticSeminorm g α a b := by
  have X := theorem_6_12_scale (theorem_6_13 H K) 2
  have Y := theorem_6_12 (helper_square H) X.1
  have Z := (theorem_6_12 Y.1 (helper_square K)).2
  rw [Y.2,X.2,← helper_square_norm H,← helper_square_norm K] at Z
  have E := helper_square_norm (theorem_6_12 H K).1
  rw [show (fun t => (f t+g t)^2) = (fun t => f t^2+2*(f t*g t)+g t^2) by
    funext t; ring,Z] at E
  have A : 0 ≤ QuadraticSeminorm f α a b := sqrt_nonneg _
  have B : 0 ≤ QuadraticSeminorm g α a b := sqrt_nonneg _
  nlinarith [exercise_6_11_schwarz H K]
noncomputable abbrev IntegralMinkowski := @exercise_6_11_minkowski

theorem exercise_6_11 (H : RSIntegrable f α a b) (K : RSIntegrable g α a b)
    {h : ℝ → ℝ} (J : RSIntegrable h α a b) :
    QuadraticSeminorm (fun t => f t-h t) α a b ≤
      QuadraticSeminorm (fun t => f t-g t) α a b + QuadraticSeminorm (fun t => g t-h t) α a b := by
  have E := exercise_6_11_minkowski (helper_sub_integral H K).1 (helper_sub_integral K J).1
  simpa only [sub_add_sub_cancel] using E
noncomputable abbrev QuadraticSeminormTriangleInequality := @exercise_6_11

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
