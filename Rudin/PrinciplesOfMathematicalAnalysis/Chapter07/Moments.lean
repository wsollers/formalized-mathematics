import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Integration
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Polynomials
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ExercisesZero

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Chapter06 Polynomial
variable {f : ℝ → ℝ}

theorem exercise_7_20_polynomial (C : ContinuousOn f (Icc 0 1))
    (Z : ∀ n : ℕ, RSIntegral (fun t => f t * t^n) id 0 1 = 0) (p : Polynomial ℝ) :
    RSIntegral (fun t => f t * p.eval t) id 0 1 = 0 := by
  have I (p : Polynomial ℝ) : RiemannIntegrable (fun t => f t * p.eval t) 0 1 :=
    theorem_6_8 zero_le_one (monotone_id.monotoneOn _) (C.mul p.continuous.continuousOn)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,mul_add]
    exact (theorem_6_12 (I p) (I q)).2.trans (by rw [hp,hq,add_zero])
  | monomial n r =>
    have J : RiemannIntegrable (fun t => f t * t^n) 0 1 :=
      theorem_6_8 zero_le_one (monotone_id.monotoneOn _) (C.mul (continuousOn_id.pow n))
    simp only [eval_monomial,mul_left_comm (f _) r]
    exact (theorem_6_12_scale J r).2.trans (by rw [Z n,mul_zero])
noncomputable abbrev VanishingPolynomialIntegrals := @exercise_7_20_polynomial

theorem exercise_7_20 (C : ContinuousOn f (Icc 0 1))
    (Z : ∀ n : ℕ, RSIntegral (fun t => f t * t^n) id 0 1 = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = 0 := by
  obtain ⟨p,T⟩ := theorem_7_26_real C
  obtain ⟨M,B⟩ := helper_compact_bound C
  have U : TendstoUniformlyOn (fun n t => f t * (p n).eval t)
      (fun t => f t * f t) atTop (Icc 0 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨δ,h,D⟩ := helper_budget M he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp T δ h] with n hn t ht
    rw [Real.dist_eq,← mul_sub,abs_mul,mul_comm]
    exact (mul_le_mul (show |f t - (p n).eval t| ≤ δ by simpa [Real.dist_eq] using (hn t ht).le)
      (B t ht) (abs_nonneg _) h.le).trans_lt D
  have L := (theorem_7_16_real (α := id) (fun n => theorem_6_8 zero_le_one
    (monotone_id.monotoneOn _) (C.mul (p n).continuous.continuousOn)) U).2
  have Q : RSIntegral (fun t => f t*f t) id 0 1 = 0 :=
    tendsto_nhds_unique L ((tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))).congr' (Eventually.of_forall
      (fun n => (exercise_7_20_polynomial C Z (p n)).symm)))
  intro t ht
  simpa using exercise_6_2 zero_lt_one (C.mul C) (fun _ _ => mul_self_nonneg _) Q t ht
noncomputable abbrev VanishingMoments := @exercise_7_20
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
