import Tao.Analysis2.Chapter05.FejerGeometricSum

/-! Lemma 5.4.6 and Exercise 5.4.3 (PDF 117–118, 120).
Use sine monotonicity on the first quarter-turn and reflection on
the next. Keep the endpoints of the closed tail interval and choose
the cutoff with strict slack as required by Definition 5.4.5. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter04

theorem firstQuarterSine :
    StrictMonoOn Real.sin (Icc (0:ℝ) (firstSineZero/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) Real.continuous_sin.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(theorem_4_7_2_b x).1.deriv]
  exact positiveCosine ⟨by linarith [hx.1,p104_l06.1],hx.2⟩

theorem reflectSine (x : ℝ) : Real.sin (firstSineZero-x) = Real.sin x := by
  rw [sub_eq_add_neg,(theorem_4_7_2_d _ _).2,p104_l06.2,p104_l10,
    (theorem_4_7_2_c x).1,zero_mul,zero_add,neg_one_mul,neg_neg]

theorem p118_l62 : StrictAntiOn Real.sin (Icc (firstSineZero/2) firstSineZero) := by
  intro x hx y hy h
  rw [← reflectSine y,← reflectSine x]
  exact firstQuarterSine ⟨sub_nonneg.mpr hy.2,by linarith [hy.1]⟩
    ⟨sub_nonneg.mpr hx.2,by linarith [hx.1]⟩ (by linarith)

abbrev SecondQuarterSine := p118_l62

variable {δ ε x : ℝ} {N : ℕ}

theorem tailSine (hδ : 0 < δ) (hl : δ ≤ |x|) (hu : |x| ≤ 1-δ) :
    Real.sin (firstSineZero*δ)^2 ≤ Real.sin (firstSineZero*x)^2 := by
  have hp := p104_l06.1
  have hδ' : firstSineZero*δ ≤ firstSineZero/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hl.trans hu) hp.le]
  have hs : Real.sin (firstSineZero*δ) ≤ Real.sin (firstSineZero*|x|) := by
    have h₁ := mul_le_mul_of_nonneg_left hl hp.le
    have h₂ := mul_le_mul_of_nonneg_left hu hp.le
    have hd : firstSineZero*δ ∈ Icc (0:ℝ) (firstSineZero/2) := ⟨(mul_pos hp hδ).le,hδ'⟩
    rcases le_total (firstSineZero*|x|) (firstSineZero/2) with h|h
    · exact firstQuarterSine.monotoneOn hd ⟨hd.1.trans h₁,h⟩ h₁
    · rw [← reflectSine (firstSineZero*δ)]
      exact p118_l62.antitoneOn ⟨h,by nlinarith [mul_pos hp hδ]⟩
        ⟨by linarith,by linarith [hd.1]⟩ (by linarith)
  have ht := pow_le_pow_left₀ (p104_l07 (x := firstSineZero*δ)
    ⟨mul_pos hp hδ,by linarith⟩).le hs 2
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at ht
  · rwa [abs_of_nonpos hx,mul_neg,(theorem_4_7_2_c _).1,neg_sq] at ht

theorem p118_l56 (hN : 0 < N) (hδ : 0 < δ) (hs : δ < 1/2)
    (hl : δ ≤ |x|) (hu : |x| ≤ 1-δ) :
    (FejerKernel N x).re ≤ 1 / (N * Real.sin (firstSineZero*x)^2) ∧
    1 / (N * Real.sin (firstSineZero*x)^2) ≤ 1 / (N * Real.sin (firstSineZero*δ)^2) := by
  have hn : ¬∃ k : ℤ, x = k := by
    rintro ⟨k,rfl⟩
    have hv : |(k:ℝ)| < 1 := by linarith
    have ht : |k| < 1 := by exact_mod_cast hv
    rw [abs_lt] at ht
    rw [show k = 0 by omega,Int.cast_zero,abs_zero] at hl
    exact hδ.not_ge hl
  have hp := p104_l06.1
  have ht := p104_l07 (x := firstSineZero*δ) ⟨mul_pos hp hδ,by nlinarith⟩
  rw [p118_l30 hN hn]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [(theorem_4_7_2_a (firstSineZero*N*x)).1,
      sq_nonneg (Real.cos (firstSineZero*N*x))]
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (tailSine hδ hl hu) (Nat.cast_nonneg _))

abbrev FejerTailBounds := @p118_l56

theorem lemma_5_4_6 (hε : 0 < ε) (hδ : 0 < δ) (hs : δ < 1/2) :
    ∃ P, TrigPolynomial P ∧ PeriodicApproximateIdentity ε δ P := by
  have hp := p104_l06.1
  have ht := p104_l07 (x := firstSineZero*δ) ⟨mul_pos hp hδ,by nlinarith⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (ε * Real.sin (firstSineZero*δ)^2))
  have hpos : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have hn : 0 < N := by exact_mod_cast hpos
  have continuous := (p117_l58 N).1.2
  have mass := p118_l35 N
  rw [complexIntegralBridge zero_le_one continuous] at mass
  have area := continuousComplexArea zero_le_one continuous
  rw [mass] at area
  refine ⟨FejerKernel N,p117_l58 N,hε,hδ,hs,(p117_l58 N).1,p118_l34 hn,area,
    fun x hl hu => ?_⟩
  obtain ⟨h₁,h₂⟩ := p118_l56 hn hδ hs hl hu
  refine (h₁.trans h₂).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hN
  linarith

abbrev FejerApproximateIdentity := @lemma_5_4_6

abbrev exercise_5_4_3 := And.intro (@p118_l04)
  (And.intro (@p118_l21) (And.intro (@p118_l27)
    (And.intro (@p118_l30) (And.intro (@p118_l33) p118_l35))))
abbrev VerifyFejerIdentities := exercise_5_4_3

end

end Tao.Analysis2.Chapter05
