import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Oscillation
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.InitialValues

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem exercise_6_15 (h : a < b)
    (D : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (G : ContinuousOn g (Icc a b)) (A : f a = 0) (B : f b = 0)
    (N : RiemannIntegral (fun t => f t^2) a b = 1) :
    RiemannIntegral (fun t => t*f t*g t) a b = -1/2 ∧
    1/4 < RiemannIntegral (fun t => g t^2) a b *
      RiemannIntegral (fun t => t^2*f t^2) a b := by
  have C : ContinuousOn f (Icc a b) := fun t ht => (D t ht).continuousWithinAt
  have U : ContinuousOn (fun t => t*f t*g t) (Icc a b) := by fun_prop
  have H := theorem_6_8 h.le (monotone_id.monotoneOn _) U
  have T := helper_integrate_sum (F := fun t => t*f t^2) (f := fun t => f t^2)
    (g := fun t => 2*(t*f t*g t)) h.le (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t ht => by
      have R := (D t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      convert! (hasDerivAt_id' t).mul (R.pow 2) using 1
      simp only [Pi.pow_apply]; ring)
  rw [N,A,B] at T
  change 1 + RSIntegral _ id a b = _ at T
  rw [(theorem_6_12_scale H 2).2] at T
  have L : RSIntegral (fun t => t*f t*g t) id a b = -1/2 := by linarith
  refine ⟨L,?_⟩
  let I := RSIntegral (fun t => g t^2) id a b
  let J := RSIntegral (fun t => t^2*f t^2) id a b
  have K := theorem_6_8 (f := fun t => g t^2) h.le (monotone_id.monotoneOn _) (by fun_prop)
  have R := theorem_6_8 (f := fun t => t^2*f t^2) h.le (monotone_id.monotoneOn _) (by fun_prop)
  have i : 0 ≤ I := helper_integral_nonneg K (fun t _ => sq_nonneg _)
  let u := fun t => (g t+2*I*t*f t)^2
  have V : ContinuousOn u (Icc a b) := by unfold u; fun_prop
  have Z : 0 < RSIntegral u id a b := by
    have P (t) (_ : t ∈ Icc a b) : 0 ≤ u t := sq_nonneg _
    refine (helper_integral_nonneg (theorem_6_8 h.le (monotone_id.monotoneOn _) V) P).lt_of_ne ?_
    intro e
    have W := exercise_6_2 h V P e.symm
    have X := Chapter05.exercise_5_26 (m := |2*I| *(|a|+|b|)) D A (by
      intro t ht
      have q : g t = -(2*I*t*f t) := eq_neg_of_add_eq_zero_left
        (sq_eq_zero_iff.mp (W t ht))
      rw [Real.norm_eq_abs,Real.norm_eq_abs,q,abs_neg,abs_mul,abs_mul]
      have p : |t| ≤ |a|+|b| := abs_le.mpr (by
        constructor <;> linarith [ht.1,ht.2,le_abs_self b,neg_le_abs a,abs_nonneg a,abs_nonneg b])
      gcongr)
    have Y := helper_zero_samples (theorem_6_8 (f := fun t => f t^2)
      h.le (monotone_id.monotoneOn _) (by fun_prop))
      (fun x y hx l hy => ⟨x,left_mem_Icc.mpr l.le,by rw [X x ⟨hx,l.le.trans hy⟩]; norm_num⟩)
    exact zero_ne_one (Y.symm.trans N)
  have M := theorem_6_12_scale H (4*I)
  have Q := theorem_6_12_scale R (4*I^2)
  have S := theorem_6_12 K M.1
  have E : u = fun t => g t^2+4*I*(t*f t*g t)+4*I^2*(t^2*f t^2) := by
    ext t; unfold u; ring
  rw [E,(theorem_6_12 S.1 Q.1).2,S.2,M.2,Q.2,L] at Z
  change 0 < I + 4*I*(-1/2)+4*I^2*J at Z
  change 1/4 < I*J
  by_contra! e
  nlinarith [mul_nonneg i (sub_nonneg.mpr e)]
noncomputable abbrev StrictIntegralUncertaintyInequality := @exercise_6_15

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
