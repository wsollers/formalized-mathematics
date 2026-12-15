import Bartle.RealAnalysis.Chapter09.Taylor
import Mathlib.Analysis.Analytic.Binomial

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Chapter06 Filter Topology Real Polynomial
open scoped ENNReal NNReal
variable {x : ℝ}

def fall (m : ℝ) (n : ℕ) := (n.factorial:ℝ)*Ring.choose m n
theorem fallStep (m : ℝ) (n : ℕ) : fall m (n+1) = fall m n*(m-n) := by
  have e (k) : fall m k = (descPochhammer ℤ k).smeval m := by
    rw [Ring.descPochhammer_eq_factorial_smul_choose,nsmul_eq_mul]; rfl
  rw [e,e,descPochhammer_succ_right,smeval_mul]
  simp [smeval_sub,smeval_X,smeval_natCast,nsmul_eq_mul]
def binJet (m : ℝ) : Jet := fun n t => fall m n*(1+t)^(m-n)
theorem binJetStep (m : ℝ) (n : ℕ) {t : ℝ} (h : 0 ≤ t) :
    HasDerivAt (binJet m n) (binJet m (n+1) t) t := by
  convert (((hasDerivAt_id' t).const_add 1).rpow_const
    (p := m-n) (Or.inl (by positivity))).const_mul (fall m n) using 1 <;> try rfl
  rw [binJet,fallStep,Nat.cast_add,Nat.cast_one,← sub_sub]; ring
theorem binCoeff (m : ℝ) (n) : binJet m n 0 / n.factorial = Ring.choose m n := by
  simp [binJet,fall,mul_div_cancel_left₀,Nat.factorial_ne_zero]
theorem binTerms (m : ℝ) (p : |x| < 1) : Summable (fun n => Ring.choose m n * x^n) := by
  apply (theorem_9_4_9 (Ring.choose m) x).1
  change ↑‖x‖₊ < rad _
  rw [p281_l24]
  apply lt_of_lt_of_le _ (binomialSeries_radius_ge_one (𝔸 := ℝ) (a := m))
  simpa [← ENNReal.coe_one,Real.norm_eq_abs] using (show ‖x‖₊ < 1 by
    change ‖x‖ < (1:ℝ); simpa [Real.norm_eq_abs] using p)

-- 285:32-38 LagrangeBinomialExpansion
theorem exercise_9_4_14 (m : ℝ) (p : 0 ≤ x) (q : x < 1) :
    seriesLimit (fun n => Ring.choose m n*x^n) ((1+x)^m) := by
  have z : binJet m 0 x = (1+x)^m := by simp [binJet,fall]
  have t := ((binTerms m (by rwa [abs_of_nonneg p] : |x| < 1)).tendsto_atTop_zero.norm.comp
    (tendsto_add_atTop_nat 1))
  rw [norm_zero] at t
  have u : Lim (fun n => p196_l30 (binJet m) n 0 x) 0 := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [t.eventually (gt_mem_nhds e),natTop.eventually (eventually_ge_atTop m)] with n hn l
    rw [Real.dist_eq,sub_zero]
    rcases p.eq_or_lt with h|h
    · subst x; simpa [(p196_l35 _ _ _).1] using e
    obtain ⟨c,w,g⟩ := localTaylor (D := binJet m) Set.ordConnected_Ici
      (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show x ∈ Set.Ici 0 from p)
      (fun i _ t ht => binJetStep m i ht) h.ne
    rw [Set.uIoo_of_lt h] at w
    have b := rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1+c by linarith [w.1])
      (show m-↑(n+1:ℕ) ≤ 0 by push_cast; linarith)
    have d : p196_l30 (binJet m) n 0 x =
        Ring.choose m (n+1)*x^(n+1)*(1+c)^(m-↑(n+1:ℕ)) := by
      rw [g,binJet,fall,sub_zero]; field_simp
    rw [d,abs_mul,abs_of_nonneg (rpow_nonneg (by linarith [w.1]) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) b).trans_lt hn
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa [p196_l30,p196_l21,binCoeff,z] using u.const_sub (binJet m 0 x)

def halfProduct (n : ℕ) := ∏ i ∈ Finset.range n, (2*(i:ℝ)+1)/(2*i+2)
theorem halfStep (n) : halfProduct (n+1) = halfProduct n*((2*n+1)/(2*n+2)) :=
  Finset.prod_range_succ _ _
theorem halfBound (n) : 0 < halfProduct n ∧ halfProduct n ≤ 1 := by
  induction n with
  | zero => simp [halfProduct]
  | succ n ih =>
    rw [halfStep]
    exact ⟨mul_pos ih.1 (by positivity), (mul_le_of_le_one_right ih.1.le
      ((div_le_one (by positivity)).mpr (by linarith))).trans ih.2⟩
theorem halfCoeff (n) : Ring.choose (-1/2:ℝ) n * (-1:ℝ)^n = halfProduct n := by
  induction n with
  | zero => simp [halfProduct]
  | succ n ih =>
    have e := fallStep (-1/2) n
    unfold fall at e
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (n.factorial:ℝ),
      mul_assoc,mul_assoc] at e
    have v := mul_left_cancel₀ (by positivity : (n.factorial:ℝ) ≠ 0) e
    rw [pow_succ,halfStep,← ih]
    rw [← mul_div_assoc, eq_div_iff (by positivity)]
    linear_combination -2*(-1:ℝ)^n*v

-- 387:49-51 NegativeHalfBinomial
theorem p387_l49 (p : 0 ≤ x) (q : x < 1) :
    HasSum (fun n => halfProduct n*x^n) ((1-x)^(-1/2:ℝ)) := by
  have w : -x ∈ Metric.eball (0:ℝ) 1 := by
    simpa [Metric.mem_eball,edist_dist,Real.dist_eq,abs_of_nonneg p] using
      (show ENNReal.ofReal x < 1 by simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr q)
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1/2:ℝ))).hasSum w
  simp only [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,
    ← sub_eq_add_neg] at h
  convert h using 1 <;> try rfl
  · ext i; rw [neg_eq_neg_one_mul x,mul_pow,← mul_assoc,halfCoeff]
  · simp [sub_eq_add_neg]

abbrev LagrangeBinomialExpansion := @exercise_9_4_14
abbrev NegativeHalfBinomial := @p387_l49

end
end Bartle.RealAnalysis.Chapter09
