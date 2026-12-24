import Tao.Analysis2.Chapter05.ComplexIntegralExamples

/-! Lemma 5.2.5 and Exercise 5.2.1 (PDF 111–112).
Positivity is strict for a nonzero function because continuity keeps
the squared norm positive near a nonzero value in the unit interval. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

variable {f g h : ℝ → ℂ}

theorem lemma_5_2_5_a (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g) :
    PeriodicInner g f = conj (PeriodicInner f g) := by
  rw [periodicInnerBridge hf.2 hg.2,periodicInnerBridge hg.2 hf.2,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

abbrev PeriodicHermitian := @lemma_5_2_5_a

def squareIntegral (f : ℝ → ℂ) := ∫ t in (0:ℝ)..1, ‖f t‖^2

theorem innerSelfIntegral (hf : Continuous f) :
    PeriodicInner f f = (squareIntegral f : ℂ) := by
  have he (t : ℝ) : f t * conj (f t) = ((‖f t‖^2:ℝ):ℂ) := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
  rw [periodicInnerBridge hf hf,squareIntegral]
  simp_rw [he]
  exact intervalIntegral.integral_ofReal

theorem squareIntegralNonneg (f : ℝ → ℂ) : 0 ≤ squareIntegral f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t => sq_nonneg ‖f t‖)

theorem exercise_5_2_1_hint (hf : ContinuousPeriodic f) (hne : f ≠ 0) :
    0 < squareIntegral f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  obtain ⟨y,hy,he⟩ := p109_l09 0 hf.1 x
  rw [zero_add] at hy
  have hn : f y ≠ 0 := he ▸ (show f x ≠ 0 from hx)
  exact intervalIntegral.integral_pos zero_lt_one (hf.2.norm.pow 2).continuousOn
    (fun t _ => sq_nonneg _) ⟨y,⟨hy.1,hy.2.le⟩,pow_pos (norm_pos_iff.mpr hn) _⟩

abbrev NonzeroPeriodicSquareIntegralPositive := @exercise_5_2_1_hint

theorem lemma_5_2_5_b (hf : ContinuousPeriodic f) :
    (PeriodicInner f f).im = 0 ∧ 0 ≤ (PeriodicInner f f).re ∧
    (PeriodicInner f f = 0 ↔ f = 0) := by
  rw [innerSelfIntegral hf.2,Complex.ofReal_im,Complex.ofReal_re,Complex.ofReal_eq_zero]
  refine ⟨rfl,squareIntegralNonneg _,fun h => Classical.byContradiction fun hn => ?_,?_⟩
  · exact (exercise_5_2_1_hint hf hn).ne' h
  · rintro rfl
    simp [squareIntegral]

abbrev PeriodicPositiveDefinite := @lemma_5_2_5_b

theorem lemma_5_2_5_c (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) (c : ℂ) :
    PeriodicInner (f+g) h = PeriodicInner f h + PeriodicInner g h ∧
    PeriodicInner (fun t => c*f t) g = c * PeriodicInner f g := by
  constructor
  · rw [periodicInnerBridge (hf.2.add hg.2) hh.2,periodicInnerBridge hf.2 hh.2,
      periodicInnerBridge hg.2 hh.2]
    simp only [Pi.add_apply,add_mul]
    exact intervalIntegral.integral_add ((hf.2.mul hh.2.star).intervalIntegrable _ _)
      ((hg.2.mul hh.2.star).intervalIntegrable _ _)
  · rw [periodicInnerBridge (f := fun t => c * f t) (continuous_const.mul hf.2) hg.2,periodicInnerBridge hf.2 hg.2]
    simp only [mul_assoc,intervalIntegral.integral_const_mul]

abbrev PeriodicLinearFirst := @lemma_5_2_5_c

theorem lemma_5_2_5_d (hf : ContinuousPeriodic f) (hg : ContinuousPeriodic g)
    (hh : ContinuousPeriodic h) (c : ℂ) :
    PeriodicInner f (g+h) = PeriodicInner f g + PeriodicInner f h ∧
    PeriodicInner f (fun t => c*g t) = conj c * PeriodicInner f g := by
  constructor
  · rw [lemma_5_2_5_a (lemma_5_1_5_b hg hh 0).1 hf,
      (lemma_5_2_5_c hg hh hf c).1,map_add,← lemma_5_2_5_a hg hf,← lemma_5_2_5_a hh hf]
  · rw [lemma_5_2_5_a (lemma_5_1_5_b hg hg c).2.2.2 hf,
      (lemma_5_2_5_c hg hf hf c).2,map_mul,← lemma_5_2_5_a hg hf]

abbrev PeriodicAntilinearSecond := @lemma_5_2_5_d

abbrev exercise_5_2_1 := And.intro (@lemma_5_2_5_a)
  (And.intro (@lemma_5_2_5_b) (And.intro (@lemma_5_2_5_c) (@lemma_5_2_5_d)))
abbrev VerifyPeriodicInnerProduct := exercise_5_2_1

end

end Tao.Analysis2.Chapter05
