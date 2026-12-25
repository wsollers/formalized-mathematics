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

variable {c : ℕ → ℝ} {a R q L : ℝ}

/-- Rescale the interval and take the limit at one. The signed
displacement q has magnitude R, so the new variable lies in (−1,1)
and tends to one as x approaches a + q. -/
theorem abelEndpoint (hR : 0 < R) (hq : |q| = R)
    (endpointSum : NumericalSeriesSumsTo (fun n => c n*q^n) L) :
    Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a+q)) (𝓝 L) := by
  have nonzero := abs_pos.mp (hq.trans_gt hR)
  have substitution : Tendsto (fun x => (x-a)/q) (𝓝[centered a R] (a+q))
      (𝓝[Ioo (-1:ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have continuous : Continuous (fun x => (x-a)/q) := by fun_prop
      simpa only [add_sub_cancel_left, div_self nonzero] using
        (continuous.tendsto (a+q)).mono_left (nhdsWithin_le_nhds (s := centered a R))
    · filter_upwards [self_mem_nhdsWithin] with x inside
      rw [mem_Ioo, ← abs_lt, abs_div, hq, div_lt_one hR]
      exact memCentered.mp inside
  apply ((p087_l60 endpointSum).comp substitution).congr
  intro x
  exact rescalePowerSeriesValue nonzero a x c

/-- Theorem 4.3.1 at the right endpoint (PDF 86–87). Use dₙ = cₙRⁿ
and y = (x−a)/R with the given sum of the ordered endpoint series. -/
theorem theorem_4_3_1_right (hR : 0 < R)
    (h : NumericalSeriesSumsTo (fun n => c n*R^n) L) :
    Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a+R)) (𝓝 L) :=
  abelEndpoint hR (abs_of_pos hR) h

abbrev AbelRightEndpoint := @theorem_4_3_1_right

/-- Theorem 4.3.1 at the left endpoint (PDF 86–87). Replace each
coefficient by (−1)ⁿcₙ and approach the right endpoint by reflection. -/
theorem theorem_4_3_1_left (hR : 0 < R)
    (h : NumericalSeriesSumsTo (fun n => c n*(-R)^n) L) :
    Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a-R)) (𝓝 L) := by
  let reflected (n : ℕ) := (-1)^n * c n
  rw [reflectedAbelCoefficients] at h
  have right := theorem_4_3_1_right (a := a) (c := reflected) hR h
  have reflection : Tendsto (fun x => a + (a-x)) (𝓝[centered a R] (a-R))
      (𝓝[centered a R] (a+R)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have continuous : Continuous (fun x : ℝ => a + (a-x)) := by fun_prop
      simpa only [sub_sub_cancel] using
        (continuous.tendsto (a-R)).mono_left (nhdsWithin_le_nhds (s := centered a R))
    · filter_upwards [self_mem_nhdsWithin] with x inside
      rw [memCentered, add_sub_cancel_left, abs_sub_comm]
      exact memCentered.mp inside
  apply (right.comp reflection).congr
  intro x
  have sameTerms : terms a reflected (a + (a-x)) = terms a c x := by
    funext n
    unfold terms PowerTerm definition_4_1_1
    dsimp only [reflected]
    rw [add_sub_cancel_left, mul_comm ((-1:ℝ)^n), mul_assoc, ← mul_pow,
      neg_one_mul, neg_sub]
  classical
  exact congrArg (fun u => if t : Chapter03.NumericalSeriesConverges u then t.choose else 0)
    sameTerms

abbrev AbelLeftEndpoint := @theorem_4_3_1_left

end Tao.Analysis2.Chapter04
