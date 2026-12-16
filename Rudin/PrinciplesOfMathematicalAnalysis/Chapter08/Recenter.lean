import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Higher
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Abel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {c : ℕ → E} {r s x : ℝ}

open scoped NNReal ENNReal

def helper_formal (c : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
noncomputable abbrev FormalSeries := @helper_formal

theorem helper_ball (h : Summable fun n => r^n • c n) (p : 0 < r) :
    HasFPowerSeriesOnBall (PowerValue c) (FormalSeries c) 0 (ENNReal.ofReal r) := by
  obtain ⟨M,B⟩ := exists_norm_le_of_cauchySeq h.hasSum.tendsto_sum_nat.cauchySeq
  refine ⟨?_, ENNReal.ofReal_pos.mpr p,?_⟩
  · rw [ENNReal.ofReal_eq_coe_nnreal p.le]
    apply (FormalSeries c).le_radius_of_bound M
    intro n
    simpa [FormalSeries,helper_formal,ContinuousMultilinearMap.norm_mkPiRing,
      norm_smul,norm_pow,Real.norm_eq_abs,abs_of_pos p,mul_comm] using B n
  intro y hy
  rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_ofReal_iff p] at hy
  have S := (helper_interior h hy 0).hasSum
  simpa [PowerValue,helper_sum,HigherCoefficients,helper_iter,FormalSeries,helper_formal,
    ContinuousMultilinearMap.mkPiRing_apply] using S
noncomputable abbrev PowerSeriesOnBall := @helper_ball

theorem helper_translated (h : Summable fun n => r^n • c n) {a : ℝ} (ha : |a| < r) :
    PowerExpansion ((FormalSeries c).changeOrigin a).coeff a (PowerValue c) (r-|a|) := by
  have P := (abs_nonneg a).trans_lt ha
  have A : (‖a‖₊ : ℝ≥0∞) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal,coe_nnnorm,Real.norm_eq_abs,ENNReal.ofReal_lt_ofReal_iff P]
    exact ha
  have H := (helper_ball h P).changeOrigin A
  rw [zero_add] at H
  intro t ht
  have D : t ∈ Metric.eball a (ENNReal.ofReal r - ‖a‖₊) := by
    rw [Metric.mem_eball,edist_dist,Real.dist_eq,← ENNReal.ofReal_coe_nnreal,coe_nnnorm,Real.norm_eq_abs,
      ← ENNReal.ofReal_sub r (abs_nonneg a),ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr ha)]
    exact ht
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using H.hasSum_sub D
noncomputable abbrev TranslatedExpansion := @helper_translated

theorem coefficient_recovery {a : ℝ} {f : ℝ → E} (h : PowerExpansion c a f r)
    (p : 0 < r) (k : ℕ) : iteratedDeriv k f a = (k.factorial:ℝ) • c k := by
  have A (y : ℝ) (hy : |y| < r) : HasSum (fun n => y^n • c n) (f (a+y)) := by
    simpa using h (a+y) (by simpa)
  have Q : (fun t => f (a+t)) =ᶠ[𝓝 0] PowerValue c := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |(0:ℝ)| < r by simpa))] with t ht
    exact (A t ht).tsum_eq.symm
  have W := Q.iteratedDeriv_eq k
  rw [iteratedDeriv_comp_const_add] at W
  simpa using W.trans (theorem_8_1_center
    (A (r/2) (by rw [abs_of_pos (half_pos p)]; linarith)).summable (half_pos p) k)
noncomputable abbrev CoefficientRecovery := @coefficient_recovery

theorem theorem_8_4 (h : Summable fun n => r^n • c n) {a : ℝ} (ha : |a| < r) :
    PowerExpansion (fun k => (k.factorial:ℝ)⁻¹ • iteratedDeriv k (PowerValue c) a)
      a (PowerValue c) (r-|a|) := by
  have T := helper_translated h ha
  have Q (k : ℕ) := coefficient_recovery T (sub_pos.mpr ha) k
  convert T using 1
  funext k
  rw [Q,inv_smul_smul₀ (by positivity : (k.factorial:ℝ) ≠ 0)]
noncomputable abbrev TaylorReexpansion := @theorem_8_4

theorem theorem_8_5 {d : ℕ → E} (p : 0 < r)
    (C : ∀ t : ℝ, |t| < r → Summable fun n => t^n • c n)
    (D : ∀ t : ℝ, |t| < r → Summable fun n => t^n • d n)
    (hx : |x| < r) (H : ∃ᶠ t in 𝓝[≠] x, PowerValue c t = PowerValue d t) :
    c = d ∧ EqOn (PowerValue c) (PowerValue d) (Ioo (-r) r) := by
  have A {b : ℕ → E} (B : ∀ t : ℝ, |t| < r → Summable fun n => t^n • b n) :
      AnalyticOnNhd ℝ (PowerValue b) (Ioo (-r) r) := by
    intro t ht
    obtain ⟨s,l,u⟩ := exists_between (abs_lt.mpr ht)
    have P := (abs_nonneg _).trans_lt l
    apply (helper_ball (B s (by rwa [abs_of_pos P])) P).analyticAt_of_mem
    rwa [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_ofReal_iff P]
  have L := (A C).eqOn_of_preconnected_of_frequently_eq (A D) isPreconnected_Ioo (abs_lt.mp hx) H
  have R : PowerValue c =ᶠ[𝓝 0] PowerValue d :=
    by filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr p) p] with t ht using L ht
  refine ⟨?_,L⟩
  funext k
  have W := R.iteratedDeriv_eq k
  have U : |r/2| < r := by rw [abs_of_pos (half_pos p)]; linarith
  rw [theorem_8_1_center (C _ U) (half_pos p),theorem_8_1_center (D _ U) (half_pos p)] at W
  exact smul_right_injective E (by positivity : (k.factorial : ℝ) ≠ 0) W
noncomputable abbrev PowerSeriesIdentity := @theorem_8_5
theorem theorem_8_4_open {a : ℝ} (ha : |a| < r)
    (C : ∀ t : ℝ, |t| < r → Summable fun n => t^n • c n) :
    PowerExpansion (fun k => (k.factorial:ℝ)⁻¹ • iteratedDeriv k (PowerValue c) a)
      a (PowerValue c) (r-|a|) := by
  intro t ht
  obtain ⟨s,l,u⟩ := exists_between (show |t-a|+|a| < r by linarith)
  have P := (abs_nonneg a).trans_lt (show |a| < s by linarith [abs_nonneg (t-a)])
  exact theorem_8_4 (C s (by rwa [abs_of_pos P])) (a := a)
    (by linarith [abs_nonneg (t-a)]) t (by linarith)
noncomputable abbrev TaylorOnOpenInterval := @theorem_8_4_open

theorem theorem_8_1_open (C : ∀ t : ℝ, |t| < r → Summable fun n => t^n • c n)
    (hx : |x| < r) :
    ContinuousAt (PowerValue c) x ∧ HasDerivAt (PowerValue c)
      (PowerValue (DerivedCoefficients c) x) x := by
  obtain ⟨s,l,u⟩ := exists_between hx
  have D := theorem_8_1 (C s (by rwa [abs_of_pos ((abs_nonneg _).trans_lt l)])) l
  exact ⟨D.continuousAt,D⟩
noncomputable abbrev PowerSeriesOnOpenInterval := @theorem_8_1_open
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
