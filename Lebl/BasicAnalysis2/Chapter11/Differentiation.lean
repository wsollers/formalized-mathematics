import Lebl.BasicAnalysis2.Chapter11.Taylor

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter FormalMultilinearSeries
open scoped Topology ENNReal NNReal

def dc (c : ℕ → ℂ) (n : ℕ) := ((n+1 : ℕ) : ℂ)*c (n+1)
variable {a r : ℝ} {f : ℝ → ℂ} {c : ℕ → ℂ}

theorem p156_l18 (p : 0 < r)
    (h : ∀ x : ℝ, |x| < r → OrderedSum (fun n => c n*(x : ℂ)^n) (f (a+x))) (x : ℝ)
    (k : |x| < r) : HasSum (fun n => dc c n*(x : ℂ)^n) (deriv f (a+x)) := by
  have H := (realOnDisk p h).fderiv.hasSum (y := x) (by simpa [Metric.eball_ofReal,
    Metric.mem_ball,Real.dist_eq] using k)
  have v := H.map (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) (by fun_prop)
  simp only [ContinuousLinearMap.apply_apply, apply_eq_pow_smul_coeff, ContinuousLinearMap.smul_apply,
    Complex.real_smul,Complex.ofReal_pow] at v
  simp only [Function.comp_def,ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    derivSeries_coeff_one,realCoeff,Complex.real_smul,Complex.ofReal_pow,nsmul_eq_mul] at v
  simpa only [dc,mul_comm ((x:ℂ)^_)] using! v
abbrev DifferentiateRealSeries := @p156_l18 -- 156:18-36 Differentiate the series in its real argument and shift the coefficient index by one.

theorem p156_l36 (c : ℕ → ℂ) : Radius (dc c) = Radius c := by
  apply le_antisymm
  · apply le_of_forall_lt_imp_le_of_dense
    intro s hs
    obtain ⟨d,hd,k⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
    apply hd.le.trans
    apply (ofScalars ℂ c).le_radius_of_summable
    rw [← summable_nat_add_iff 1]
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ ((radial k).mul_right (d : ℝ))
    intro n
    rw [ofScalars_norm,dc,norm_mul,Complex.norm_natCast,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) (by simp)) (by positivity)) (by positivity)
  · apply le_of_forall_lt_imp_le_of_dense
    intro s hs
    obtain ⟨d,hd,k⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
    have b := (realSeries c).radius_le_radius_derivSeries
    have e : Radius c ≤ (realSeries c).radius := radius_le_of_le (fun n => by
      simp [norm_apply_eq_norm_coef,ofScalars_norm])
    apply (hd.trans k).le.trans
    apply (e.trans b).trans
    unfold Radius
    apply radius_le_of_le
    intro n
    ·
      rw [ofScalars_norm,norm_apply_eq_norm_coef]
      have t := ((realSeries c).derivSeries.coeff n).le_opNorm (1 : ℝ)
      simpa [dc,nsmul_eq_mul] using t
abbrev SameDerivativeRadius := p156_l36 -- 156:36-37 Differentiation neither shrinks nor enlarges the convergence radius.

theorem p156_l51 (p : 0 < r)
    (h : ∀ x : ℝ, |x| < r → OrderedSum (fun n => c n*(x : ℂ)^n) (f (a+x)))
    (m : ℕ) : (∀ x : ℝ, |x| < r →
      OrderedSum (fun n => (dc^[m] c) n*(x : ℂ)^n) (iteratedDeriv m f (a+x))) ∧
    ∀ n, (dc^[m] c) n = ((n+m).descFactorial m : ℂ)*c (n+m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply',iteratedDeriv_succ]
    refine ⟨fun x k => (p156_l18 p ih.1 x k).tendsto_sum_nat,fun n => ?_⟩
    rw [dc,ih.2,Nat.descFactorial_succ,show n+1+m = n+(m+1) by omega]
    simp [show n+(m+1)-m = n+1 by omega]; ring
abbrev HigherSeriesDerivatives := @p156_l51 -- 156:51-60 All orders exist, with the descending factorial after shifting by the order.

theorem p156_l64 (p : 0 < r)
    (h : ∀ x : ℝ, |x| < r → OrderedSum (fun n => c n*(x : ℂ)^n) (f (a+x))) (n : ℕ) :
    c n = iteratedDeriv n f a / (n.factorial : ℂ) := by
  rw [p156_l61 (realOnDisk p h),realCoeff,nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
abbrev UniqueTaylorData := @p156_l64 -- 156:61-64 Recover complex coefficients from real derivatives.

theorem p157_l03 {f : ℝ → ℂ} (h : ∀ n, iteratedDeriv n f 0 / (n.factorial : ℂ) = (n : ℂ)^n) :
    Radius (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)) = 0 := by
  rw [funext h]; exact example_11_3_2.2.2
abbrev DivergentPrescribedJet := @p157_l03 -- 156:65-157:5 The n-to-the-n Taylor data force zero radius if realized.

end Lebl.BasicAnalysis2.Chapter11
