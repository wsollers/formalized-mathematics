import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.NewtonConvergence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
noncomputable section

theorem helper_newton_all_bounds {z : ℕ → ℝ} {r A : ℝ} (ha : 0 ≤ A)
    (h : ∀ n, r ≤ z n) (k : ∀ n, z (n+1)-r ≤ A*(z n-r)^2) (n : ℕ) :
    0 ≤ z n-r ∧ z n-r ≤ A^(2^n-1)*(z 0-r)^(2^n) := by
  refine ⟨sub_nonneg.mpr (h n),?_⟩
  induction n with
  | zero => simp
  | succ i ih =>
    have p : 0 < 2^i := by positivity
    calc
      _ ≤ A * (A^(2^i-1)*(z 0-r)^(2^i))^2 :=
        (k i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr (h i)) ih 2) ha)
      _ = _ := by
        rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_succ',pow_succ (2:ℕ) i]
        rw [show (2^i-1)*2+1 = 2^i*2-1 by omega]
noncomputable abbrev NewtonErrorIncludingZeroCurvature := @helper_newton_all_bounds

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
