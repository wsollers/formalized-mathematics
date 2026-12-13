import Abbott.UnderstandingAnalysis.Chapter05.Oscillating

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}
open Chapter04 Real
noncomputable def flatG (x : ℝ) := exp (-(1/x^2))
noncomputable def flatF (x : ℝ) := x*S (x^4)*flatG x
theorem flatPhase (x : ℝ) (hx : x ≠ 0) (hs : S (x^4) = 0) (hc : C (x^4) = 1) :
    x*(deriv flatF x/deriv flatG x) = -2 := by
  have g : HasDerivAt flatG (flatG x*(-(-1/(x^2)^2*(2*x)))) x := by
    apply (Real.hasDerivAt_exp _).comp x
    apply HasDerivAt.neg
    exact (exercise_5_2_3_a (pow_ne_zero 2 hx)).comp (h := fun y => y^2) (h' := 2*x) x (by simpa using hasDerivAt_pow 2 x)
  have k := (sinAway (pow_ne_zero 4 hx)).comp (h := fun y => y^4) x (hasDerivAt_pow 4 x)
  have h : 0 < flatG x := exp_pos _
  unfold flatF
  change x*(deriv (((fun y : ℝ => y)*(S ∘ (fun z : ℝ => z^4)))*flatG) x/deriv flatG x) = -2
  rw [(((hasDerivAt_id' x).mul k).mul g).deriv,g.deriv]
  simp [hs,hc]
  field_simp
  ring

theorem exercise_5_3_10 : Tendsto flatF (𝓝[≠] 0) (𝓝 0) ∧ Tendsto flatG (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x => flatF x/flatG x) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ ∃ l, Tendsto (fun x => deriv flatF x/deriv flatG x) (𝓝[≠] 0) (𝓝 l) := by
  have g : Tendsto flatG (𝓝[≠] 0) (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp exercise_4_2_9_a)
  have k : Tendsto (fun x => x*S (x^4)) (𝓝[≠] 0) (𝓝 0) :=
    damped (f := id) (tendsto_id.mono_left nhdsWithin_le_nhds) _ fun _ => abs_sin_le_one _
  refine ⟨by unfold flatF; simpa only [mul_zero] using k.mul g,g,k.congr fun x =>
    (mul_div_cancel_right₀ _ (exp_pos _).ne').symm,?_⟩
  rintro ⟨l,h⟩
  let u := phase 0 (2*π)
  let v := fun n => √(√(u n))
  have t : Tendsto v atTop (𝓝 0) := by
    simpa [v,u] using (tendsto_nhdsWithin_iff.mp (phaseRight 0)).1.sqrt.sqrt
  have p : ∀ᶠ n in atTop, 0 < u n := (tendsto_nhdsWithin_iff.mp (phaseRight 0)).2
  have q : Tendsto v atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨t,p.mono fun n hn => (Real.sqrt_pos.2 (Real.sqrt_pos.2 hn)).ne'⟩
  have z : (0:ℝ)*l = -2 := by
    refine tendsto_nhds_unique (t.mul (h.comp q)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [p] with n hn
    have e : v n ^ 4 = u n := by
      unfold v; rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (sqrt_nonneg _),Real.sq_sqrt hn.le]
    exact (flatPhase _ (Real.sqrt_pos.2 (Real.sqrt_pos.2 hn)).ne'
      (by rw [e]; exact (phaseSine 0 n).trans sin_zero)
      (by rw [e]; exact (phaseCos 0 n).trans cos_zero)).symm
  norm_num at z
abbrev ConverseHospitalFailure := @exercise_5_3_10

end Abbott.UnderstandingAnalysis.Chapter05
