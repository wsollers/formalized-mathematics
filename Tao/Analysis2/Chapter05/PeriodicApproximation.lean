import Tao.Analysis2.Chapter05.WeightedConvolutionError

/-! Theorem 5.4.1 (PDF 116, 118–119). Control both ends of the
period by uniform continuity, translating the right end by one.
In the middle the kernel is small. Rescale the tolerance by the
fixed factor 2M+2 to get the requested uniform error. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter01 Chapter03

variable {f P : ℝ → ℂ} {ε δ M : ℝ}

theorem p119_l71 (hf : ContinuousPeriodic f)
    (hp : PeriodicApproximateIdentity ε δ P) (hM : 0 < M) (hb : ∀ t, ‖f t‖ ≤ M)
    (x : ℝ) : (∫ y in δ..(1-δ), weightedError f P x y) ≤ 2*M*ε := by
  have hd := hp.2.1
  have hs := hp.2.2.1
  calc
    _ ≤ ∫ _ in δ..(1-δ), 2*M*ε := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((weightedContinuous hf (kernelContinuous hp) x).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro y hy
      have hu := hp.2.2.2.2.2.2 y
      rw [abs_of_nonneg (hd.le.trans hy.1)] at hu
      exact mul_le_mul ((norm_sub_le _ _).trans (by linarith [hb x,hb (x-y)]))
        (hu hy.1 hy.2).le (kernelNonneg hp _) (by positivity)
    _ ≤ 2*M*ε := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg (by positivity) hp.1.le) (by linarith)

abbrev MiddleKernelEstimate := @p119_l71

theorem p119_l82 (hf : ContinuousPeriodic f)
    (hp : PeriodicApproximateIdentity ε δ P)
    (hu : ∀ x y : ℝ, |x-y| ≤ δ → ‖f x - f y‖ ≤ ε) (x : ℝ) :
    (∫ y in (0:ℝ)..δ, weightedError f P x y) ≤ ε ∧
    (∫ y in (1-δ)..1, weightedError f P x y) ≤ ε := by
  have hd := hp.2.1
  have hs := hp.2.2.1
  constructor
  · apply nearKernelEstimate hf hp le_rfl hd.le (by linarith)
    rintro y ⟨hl,hr⟩
    exact hu _ _ (by rw [sub_sub_cancel,abs_of_nonneg hl]; exact hr)
  · apply nearKernelEstimate hf hp (by linarith) (by linarith) le_rfl
    rintro y ⟨hl,hr⟩
    have he := hf.1.2 (x-1)
    rw [sub_add_cancel] at he
    rw [he]
    exact hu _ _ (abs_le.mpr ⟨by linarith,by linarith⟩)

abbrev EndKernelEstimates := @p119_l82

theorem p119_l95 (hf : ContinuousPeriodic f)
    (hp : PeriodicApproximateIdentity ε δ P) (hM : 0 < M) (hb : ∀ t, ‖f t‖ ≤ M)
    (hu : ∀ x y : ℝ, |x-y| ≤ δ → ‖f x - f y‖ ≤ ε) :
    PeriodicSup (f - PeriodicConvolution f P) ≤ (2*M+2)*ε := by
  apply periodicSupLe
  intro x
  apply (p119_l03 hf hp x).trans
  rw [p119_l60 hf (kernelContinuous hp) x δ]
  obtain ⟨hl,hr⟩ := p119_l82 hf hp hu x
  linarith [p119_l71 hf hp hM hb x]

abbrev UniformConvolutionBound := @p119_l95

theorem theorem_5_4_1 (hf : ContinuousPeriodic f) (hε : 0 < ε) :
    ∃ P, TrigPolynomial P ∧ PeriodicSup (f-P) ≤ ε := by
  obtain ⟨M,hM,hb⟩ := lemma_5_1_5_a hf
  let η := ε/(2*M+2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp (p118_l68 hf) η hη
  obtain ⟨δ,hδ,h⟩ := exists_between (show 0 < min r (1/2:ℝ) from lt_min hr (by norm_num))
  obtain ⟨P,hP,hp⟩ := lemma_5_4_6 hη hδ (lt_min_iff.mp h).2
  have ht (x y : ℝ) (hx : |x-y| ≤ δ) : ‖f x - f y‖ ≤ η := by
    rw [← dist_eq_norm]
    exact (hu (show dist x y < r by rw [Real.dist_eq]; exact hx.trans_lt (lt_min_iff.mp h).1)).le
  refine ⟨PeriodicConvolution f P,p117_l30 hf hP,(p119_l95 hf hp hM hb ht).trans_eq ?_⟩
  exact mul_div_cancel₀ _ (by positivity)

abbrev PeriodicWeierstrass := @theorem_5_4_1

def trigSubspace : Set PeriodicMap := {f | TrigPolynomial (values f)}

theorem p116_l14 : ClosureOf PeriodicDistance trigSubspace = univ := by
  apply eq_univ_of_forall
  intro f ε hε
  have hf : ContinuousPeriodic (values f) := f.property
  obtain ⟨P,hP,h⟩ := theorem_5_4_1 hf (half_pos hε)
  refine ⟨asPeriodic hP.1,?_,hP⟩
  change PeriodicDistance (asPeriodic hP.1) f < ε
  rw [exercise_5_1_3.1.symm,p109_l35]
  exact h.trans_lt (half_lt_self hε)

abbrev UniformDensityOfTrigPolynomials := p116_l14

end

end Tao.Analysis2.Chapter05
