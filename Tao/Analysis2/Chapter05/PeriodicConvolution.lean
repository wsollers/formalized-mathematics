import Tao.Analysis2.Chapter05.FiniteFourierInversion

/-! Definition 5.4.2, Remark 5.4.3 and the first part of Lemma 5.4.4
(PDF 116, 119–120). Transport a pair of nearby points into a common
compact interval. Apply uniform continuity of one factor and boundedness
of the other under the integral. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Filter Topology

variable {f g : ℝ → ℂ}

def definition_5_4_2 (f g : ℝ → ℂ) (x : ℝ) :=
  complexIntegral 0 1 (fun t => f t * g (x-t))

abbrev PeriodicConvolution := definition_5_4_2

theorem exercise_5_4_1 (hf : Periodic 1 f)
    (hs : ∃ a b : ℝ, ∀ x ∉ Icc a b, f x = 0) : f = 0 := by
  obtain ⟨a,b,hs⟩ := hs
  funext x
  obtain ⟨k,hk⟩ := exists_int_gt (b-x)
  rw [← p108_l29 hf k x,hs _ (fun hx => by linarith [hx.2])]
  rfl

abbrev CompactPeriodicVanishes := @exercise_5_4_1
abbrev remark_5_4_3 := @exercise_5_4_1
abbrev SeparateConvolutionDomains := @remark_5_4_3

theorem p118_l68 (hf : ContinuousPeriodic f) : UniformContinuous f := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.2.continuousOn : ContinuousOn f (Icc (-1:ℝ) 2))
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro x y h
  obtain ⟨hd,h₁⟩ := lt_min_iff.mp h
  have hl := Int.fract_nonneg x
  have hr := Int.fract_lt_one x
  rw [Int.fract] at hl hr
  rw [Real.dist_eq,abs_lt] at h₁
  have hx : x - ⌊x⌋ ∈ Icc (-1:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hy : y - ⌊x⌋ ∈ Icc (-1:ℝ) 2 := ⟨by linarith,by linarith⟩
  have ht := hh _ hx _ hy (by rw [dist_sub_right]; exact hd)
  rw [← p108_l29 hf.1 (-⌊x⌋) x,← p108_l29 hf.1 (-⌊x⌋) y,Int.cast_neg,← sub_eq_add_neg,
    ← sub_eq_add_neg]
  exact ht

abbrev UniformContinuityOfPeriodicFunctions := @p118_l68

theorem convolutionIntegrand (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    Continuous (fun t => f t * g (x-t)) :=
  hf.mul (hg.comp (continuous_const.sub continuous_id))

theorem periodicConvolutionBridge (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    PeriodicConvolution f g x = ∫ t in (0:ℝ)..1, f t * g (x-t) :=
  complexIntegralBridge zero_le_one (convolutionIntegrand hf hg x)

theorem exercise_5_4_2_hint (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    UniformContinuous (PeriodicConvolution f g) := by
  obtain ⟨M,hM,hm⟩ := lemma_5_1_5_a hf
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (p118_l68 hg)
    (ε/2/M) (div_pos (half_pos hε) hM)
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  rw [periodicConvolutionBridge hf.2 hg.2 x,periodicConvolutionBridge hf.2 hg.2 y,
    dist_eq_norm,← intervalIntegral.integral_sub
      ((convolutionIntegrand hf.2 hg.2 x).intervalIntegrable _ _)
      ((convolutionIntegrand hf.2 hg.2 y).intervalIntegrable _ _)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε/2) (fun t _ => ?_)) (by simpa using half_lt_self hε)
  rw [← mul_sub,norm_mul]
  have ht := h (show dist (x-t) (y-t) < δ by rwa [dist_sub_right])
  rw [dist_eq_norm] at ht
  exact (mul_le_mul_of_nonneg_right (hm t) (norm_nonneg _)).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hM).mp ht.le)

abbrev ConvolutionUniformEstimate := @exercise_5_4_2_hint

theorem lemma_5_4_4_a (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    ContinuousPeriodic (PeriodicConvolution f g) := by
  refine ⟨⟨zero_lt_one,fun x => ?_⟩,(exercise_5_4_2_hint hf hg).continuous⟩
  unfold PeriodicConvolution definition_5_4_2
  congr 1
  funext t
  rw [show x+1-t = x-t+1 by ring,hg.1.2]

abbrev ConvolutionClosed := @lemma_5_4_4_a

end

end Tao.Analysis2.Chapter05
