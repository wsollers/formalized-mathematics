import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperBounded
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! §10.4, Exercise 4 and Note 252. The original quotient is used only
away from the lower endpoint in the cutoff integral. Its continuous
extension, rather than the quotient evaluated by division by zero, is
the uniform sum of the integrand series on the closed interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open Chapter03 (OrderedSum)
open Chapter08 (HasCauchyLeftImproper HasRiemannIntegral)
open scoped Topology

def EinQuotient (x s : ℝ) : ℝ := (1 - Real.exp (-s * x)) / s

def EinKernel (x : ℝ) : ℝ → ℝ := Function.update (EinQuotient x) 0 x

private def einTerm (x : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1).factorial : ℝ) * s ^ k

private theorem einTermSum (x s : ℝ) :
    HasSum (fun k => einTerm x k s) (EinKernel x s) := by
  by_cases hs : s = 0
  · subst s
    have h : HasSum (fun k => einTerm x k 0) (einTerm x 0 0) :=
      hasSum_single 0 fun k hk => by simp [einTerm, zero_pow hk]
    simpa [EinKernel, einTerm] using h
  have h : HasSum (fun k : ℕ => (-s * x) ^ k / (k.factorial : ℝ))
      (Real.exp (-s * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ht : HasSum (fun k : ℕ => (-s * x) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (Real.exp (-s * x) - 1) := by
    simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      using (hasSum_nat_add_iff' 1).mpr h
  rw [EinKernel, Function.update_of_ne hs, EinQuotient, ← neg_sub (Real.exp (-s * x)) 1]
  apply (ht.neg.div_const s).congr_fun
  intro k
  change einTerm x k s = -((-s * x) ^ (k + 1) / ((k + 1).factorial : ℝ)) / s
  apply (eq_div_iff hs).mpr
  rw [einTerm, show -s * x = (-1 : ℝ) * s * x by ring, mul_pow, mul_pow,
    pow_succ (-1 : ℝ) k, pow_succ s k]
  ring

private theorem uniformEinTerms (x : ℝ) :
    Chapter09.UniformSeriesOn (einTerm x) (EinKernel x) (Icc 0 1) := by
  have hm : Summable (fun k : ℕ => |x| ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (NormedSpace.expSeries_div_summable |x|)
  have hu := tendstoUniformlyOn_tsum_nat (f := einTerm x) (s := Icc (0 : ℝ) 1) hm (by
    intro k s hs
    simp only [einTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Real.norm_natCast]
    rw [Real.norm_eq_abs x, Real.norm_eq_abs s, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1 hs.2))
  exact hu.congr_right fun s _ => (einTermSum x s).tsum_eq

theorem exercise_10_4_4 (x : ℝ) :
    Tendsto (EinQuotient x) (𝓝[>] 0) (𝓝 x) ∧
    ContinuousOn (EinKernel x) (Icc 0 1) ∧
    HasCauchyLeftImproper (EinQuotient x) 0 1 (∫ s in (0 : ℝ)..1, EinQuotient x s) ∧
    HasRiemannIntegral (EinQuotient x) 0 1 (∫ s in (0 : ℝ)..1, EinQuotient x s) ∧
    HasRiemannIntegral (EinKernel x) 0 1 (∫ s in (0 : ℝ)..1, EinQuotient x s) ∧
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / (((k : ℝ) + 1) * (k + 1).factorial) *
      x ^ (k + 1)) (∫ s in (0 : ℝ)..1, EinQuotient x s) := by
  have hc (k : ℕ) : ContinuousOn (einTerm x k) (Icc 0 1) :=
    (continuous_const.mul (continuous_id.pow k)).continuousOn
  obtain ⟨hf, hs⟩ := Chapter09.corollary_9_27 zero_lt_one hc (uniformEinTerms x)
  have he : EqOn (EinQuotient x) (EinKernel x) (Ioc 0 1) :=
    fun _ ht => (Function.update_of_ne ht.1.ne' _ _).symm
  have hl : Tendsto (EinQuotient x) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (EinKernel x) (𝓝[>] 0) (𝓝 (EinKernel x 0)) :=
      (hf 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
    rw [show EinKernel x 0 = x by simp [EinKernel]] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with s hₛ
    exact (he (Ioo_subset_Ioc_self hₛ)).symm
  obtain ⟨M, hM⟩ := Chapter08.p534_l04 (Chapter08.continuous_hasRiemannIntegral zero_lt_one hf)
  obtain ⟨I, hi, hr, ha⟩ := Chapter08.exercise_8_4_6 zero_lt_one
    ((hf.mono Ioc_subset_Icc_self).congr he)
    ⟨M, fun s hₛ => by rw [he hₛ]; exact hM s (Ioc_subset_Icc_self hₛ)⟩
  have hI := (Chapter08.theorem_8_17_value hr).2
  rw [hI] at hi hr ha
  have hx : HasRiemannIntegral (EinKernel x) 0 1 (∫ s in (0 : ℝ)..1, EinQuotient x s) :=
    (ha x).2
  refine ⟨hl, hf, hi, hr, hx, ?_⟩
  rw [(Chapter08.theorem_8_17_value hx).2]
  have hterm (k : ℕ) : (∫ s in (0 : ℝ)..1, einTerm x k s) =
      (-1 : ℝ) ^ k / (((k : ℝ) + 1) * (k + 1).factorial) * x ^ (k + 1) := by
    unfold einTerm
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero]
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev] <;> ring
  simpa only [hterm] using hs

abbrev ExponentialQuotientIntegralAndItsMaclaurinSeries := exercise_10_4_4

def EinCoefficients : ℕ → ℝ
  | 0 => 0
  | k + 1 => (-1 : ℝ) ^ k / (((k : ℝ) + 1) * (k + 1).factorial)

theorem note_252 :
    RepresentsOn EinCoefficients 0
      (fun x => ∫ s in (0 : ℝ)..1, (1 - Real.exp (-s * x)) / s) univ := by
  intro x _
  apply (Chapter03.p145_l26 (fun k => EinCoefficients k * (x - 0) ^ k) 1 _).mpr
  simpa only [Finset.sum_range_one, Nat.one_add, EinCoefficients, zero_mul, sub_zero,
    EinQuotient] using (exercise_10_4_4 x).2.2.2.2.2

abbrev EntirePowerSeriesForTheExponentialQuotientIntegral := note_252

end Bruckner.ElementaryRealAnalysis.Chapter10
