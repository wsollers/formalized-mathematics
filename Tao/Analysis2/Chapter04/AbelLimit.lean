import Tao.Analysis2.Chapter04.AbelEstimate

/-! Abel's theorem (PDF 87–89). At the normalized right endpoint
the series may converge conditionally. Keep its original order. -/

namespace Tao.Analysis2.Chapter04

open Set Filter Topology

variable {d : ℕ → ℝ} {D : ℝ}

theorem p087_l60 (hd : NumericalSeriesSumsTo d D) :
    Tendsto (PowerSeriesSum 0 d) (𝓝[Ioo (-1:ℝ) 1] 1) (𝓝 D) := by
  -- Near one the points of (-1,1) already belong to [0,1).
  have near : Ico (0:ℝ) 1 ∈ 𝓝[Ioo (-1:ℝ) 1] 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with y inside positive
    exact ⟨positive.le, inside.2⟩
  have restrict : 𝓝[Ioo (-1:ℝ) 1] 1 ≤ 𝓝[Ico (0:ℝ) 1] 1 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr near)
  -- Squeeze the distance to D between zero and the weighted error.
  have error := (p089_l20 hd).mono_left restrict
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [near, error.eventually (gt_mem_nhds positive)] with y inside small
  rw [Real.dist_eq]
  exact (p088_l32 hd inside).2.trans_lt small

abbrev NormalizedAbelLimit := @p087_l60

/-- On PDF 87 the right endpoint uses q = R. With q = −R the same
substitution incorporates the reflection of the coefficients. -/
theorem p087_l57 {q : ℝ} (hq : q ≠ 0) (a x : ℝ) (c : ℕ → ℝ) :
    terms 0 (fun n => c n * q^n) ((x-a)/q) = terms a c x := by
  funext n
  unfold terms PowerTerm definition_4_1_1
  rw [sub_zero, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hq]

abbrev RescalePowerSeriesTerms := @p087_l57

lemma reflectedAbelCoefficients (c : ℕ → ℝ) (R : ℝ) :
    (fun n => c n * (-R)^n) = fun n => ((-1)^n * c n) * R^n := by
  funext n
  rw [neg_pow]
  ring

/-- Equal term sequences have the same ordered sum. -/
lemma rescalePowerSeriesValue {q : ℝ} (hq : q ≠ 0) (a x : ℝ) (c : ℕ → ℝ) :
    PowerSeriesSum 0 (fun n => c n * q^n) ((x-a)/q) = PowerSeriesSum a c x := by
  classical
  exact congrArg (fun u => if h : Chapter03.NumericalSeriesConverges u then h.choose else 0)
    (p087_l57 hq a x c)

end Tao.Analysis2.Chapter04
