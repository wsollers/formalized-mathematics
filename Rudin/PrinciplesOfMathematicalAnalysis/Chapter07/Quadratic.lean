import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Polynomials
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Approximation

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Chapter06 Polynomial

theorem exercise_7_22 {f α : ℝ → ℝ} (H : RSIntegrable f α a b) :
    ∃ p : ℕ → Polynomial ℝ, Tendsto
      (fun n => RSIntegral (fun t => (f t - (p n).eval t)^2) α a b) atTop (𝓝 0) := by
  have R (ε : ℝ) (he : 0 < ε) : ∃ p : Polynomial ℝ,
      QuadraticSeminorm (fun t => f t - p.eval t) α a b < ε := by
    obtain ⟨g,C,B⟩ := exercise_6_12 H (half_pos he)
    obtain ⟨δ,h,D⟩ := helper_budget (α b-α a) (sq_pos_of_pos (half_pos he))
    obtain ⟨p,P⟩ := exists_polynomial_near_of_continuousOn a b g C.continuousOn
      (Real.sqrt δ) (Real.sqrt_pos.mpr h)
    have I := theorem_6_8 H.1 H.2.1 C.continuousOn
    have J := theorem_6_8 H.1 H.2.1 p.continuous.continuousOn
    refine ⟨p,(exercise_6_11 H I J).trans_lt ?_⟩
    have K := (helper_sub_integral I J).1
    have L := theorem_6_12_d (helper_square K) (M := δ) (by
      intro t ht
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs,abs_sub_comm]
      exact (pow_le_pow_left₀ (abs_nonneg _) (P t ht).le 2).trans_eq (Real.sq_sqrt h.le))
    have Q := (le_abs_self _).trans (L.trans D.le)
    rw [← helper_square_norm K] at Q
    nlinarith
  choose p P using fun n : ℕ => R (1/(n+1:ℝ)) (by positivity)
  have T : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (lt_add_one _).le)
      tendsto_natCast_atTop_atTop)
  have U := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T
    (fun n => Real.sqrt_nonneg (RSIntegral (fun t => (f t - (p n).eval t)^2) α a b))
    (fun n => (P n).le)
  refine ⟨p,?_⟩
  have V := U.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at V
  exact V.congr fun n => helper_square_norm (helper_sub_integral H
    (theorem_6_8 H.1 H.2.1 (p n).continuous.continuousOn)).1
noncomputable abbrev QuadraticPolynomialApproximation := @exercise_7_22
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
