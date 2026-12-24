import Zorich.MathematicalAnalysis2.Chapter10.RiemannQuotient
import Zorich.MathematicalAnalysis2.Chapter10.HermitianForms

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate

variable {a b : ℝ} {K : Type} [RCLike K]

-- PDF 65:31–32. The pointwise product in (10.15) is bounded and
-- continuous off the union of the two exceptional null sets.
def timesConjugate (f g : RiemannScalar K a b) : RiemannScalar K a b := by
  refine ⟨fun t => f.val t * conj (g.val t), ?_⟩
  obtain ⟨outside,⟨C,left⟩,regularF⟩ := f.property
  obtain ⟨_,⟨D,right⟩,regularG⟩ := g.property
  refine ⟨fun t ht => by simp [outside t ht], ⟨C*D,fun t ht => ?_⟩,?_⟩
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (left t ht) (right t ht) (norm_nonneg _) ((norm_nonneg _).trans (left t ht))
  filter_upwards [regularF,regularG] with t hf hg ht
  exact (hf ht).mul (continuous_star.continuousAt.comp_continuousWithinAt (hg ht))

theorem productIntervalIntegrable (ab : a < b) (f g : RiemannScalar K a b) :
    IntervalIntegrable (fun t => f.val t * conj (g.val t)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab.le]
  unfold IntegrableOn
  rw [restrict_Ioc_eq_restrict_Icc]
  exact memLp_one_iff_integrable.mp (riemannMemLp 1 (timesConjugate f g))

def riemannProduct (f g : RiemannScalar K a b) :=
  ∫ t in a..b, f.val t * conj (g.val t)

-- The diagonal is real and nonnegative. Indeed it is the square
-- of the quantity from Problem 4 with p = 2.
theorem riemannDiagonal (ab : a < b) (f : RiemannScalar K a b) :
    riemannProduct f f = ((riemannNorm 2 f ^ 2 : ℝ) : K) := by
  unfold riemannProduct riemannNorm
  rw [one_div, ← Real.rpow_two, Real.rpow_inv_rpow
    (intervalIntegral.integral_nonneg ab.le fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (by norm_num), ← RCLike.intervalIntegral_ofReal]
  simp only [RCLike.mul_conj, Real.rpow_two, RCLike.ofReal_pow]

-- The endpoint function from Problem 4(b) pairs to zero with
-- every function, even though its value at a is one.
theorem spikeProductZero (ab : a < b) (g : RiemannScalar K a b) :
    riemannProduct (endpointSpike K ab) g = 0 := by
  have zero : (∫ t in a..b, (endpointSpike K ab).val t * conj (g.val t)) =
      ∫ _ in a..b, (0 : K) := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_of_ae (μ := volume) (Measure.ae_ne volume a)] with t ht
    simp [endpointSpike,ht]
  exact zero.trans intervalIntegral.integral_zero

theorem exercise_10_1_5_b (K : Type) [RCLike K] (ab : a < b) :
    ¬ definition_10_1_6 (riemannProduct (K := K) (a := a) (b := b)) := by
  intro inner
  have forcedZero := (inner.nondegenerate _).mp (spikeProductZero ab (endpointSpike K ab))
  exact spike_nonzero K ab forcedZero

abbrev FailureOfRiemannProduct := @exercise_10_1_5_b

end
end Zorich.MathematicalAnalysis2.Chapter10
