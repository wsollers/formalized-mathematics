import Zorich.MathematicalAnalysis2.Chapter10.PartialRemainder
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology Set
open scoped ENNReal

variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y} {x : PiLp p X}
  {D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y}

-- PDF 96:3–8. Given η > 0, continuity at x bounds the difference
-- on every point of each sufficiently small coordinate step by η.
private theorem partialVariationNear (neighborhood : U ∈ 𝓝 x)
    (continuous : ∀ i, letI := p093_l09 K (X i) Y; ContinuousWithinAt (D i) U x)
    {η : ℝ} (positive : 0 < η) :
    ∀ᶠ h in 𝓝 (0 : PiLp p X), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      coordinateStep K x h i t ∈ U ∧
      linearTransformationNorm (D i (coordinateStep K x h i t) - D i x).val ≤
        ENNReal.ofReal η := by
  apply eventually_all.mpr
  intro i
  letI := p093_l09 K (X i) Y
  have atPoint : ContinuousAt (D i) x := (continuous i).continuousAt neighborhood
  have near := inter_mem neighborhood (atPoint (Metric.ball_mem_nhds (D i x) positive))
  filter_upwards [stepsNearPoint (K := K) x i near] with h along
  intro t member
  let z := coordinateStep K x h i t
  obtain ⟨inside, small⟩ := along t member
  refine ⟨inside, ?_⟩
  change dist (D i z) (D i x) < η at small
  rw [dist_eq_norm] at small
  let A := D i z - D i x
  have finite := (finiteLinearNorm_iff_continuous A.val).mpr A.property
  have bound : (linearTransformationNorm A.val).toReal ≤ η := small.le
  simpa only [ENNReal.ofReal_toReal finite.ne] using ENNReal.ofReal_le_ofReal bound

-- The right side of (10.57) is bounded by m η ‖h‖. Choosing
-- η = ε/(m+1) also covers a product with no factors.
theorem p096_l03 (neighborhood : U ∈ 𝓝 x)
    (partials : hasPartialDerivativesOn U f D)
    (continuous : ∀ i, letI := p093_l09 K (X i) Y; ContinuousWithinAt (D i) U x) :
    (fun h => f (x + h) - f x - (p095_l32 D x).val h) =o[𝓝 0] (fun h => h) := by
  apply IsLittleO.of_bound
  intro ε positive
  let η := ε / (m + 1 : ℝ)
  have pos : 0 < η := div_pos positive (by positivity)
  filter_upwards [partialVariationNear neighborhood continuous pos] with h along
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg positive.le (norm_nonneg h))).mp
  apply (formula_10_57 partials x h (fun i t member => (along i t member).1)).trans
  refine le_trans (b := ∑ _i : Fin m, ENNReal.ofReal (η * ‖h‖)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul pos.le]
    apply mul_le_mul' _ (ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le h i))
    exact iSup₂_le fun t member => (along i t (Ioo_subset_Icc_self member)).2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg pos.le (norm_nonneg h))]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
  calc
    _ ≤ (m + 1 : ℝ) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pos.le
    _ = ε := mul_div_cancel₀ _ (by positivity : (m + 1 : ℝ) ≠ 0)

-- PDF 95:22–96:8. The sum of the partial linear maps is a total
-- differential. Only continuity of the partials at x is needed.
theorem theorem_10_4_2 (neighborhood : U ∈ 𝓝 x)
    (partials : hasPartialDerivativesOn U f D)
    (continuous : ∀ i, letI := p093_l09 K (X i) Y; ContinuousWithinAt (D i) U x) :
    definition_10_3_1 U f x K ∧ definition_10_3_2 U f x (p095_l32 D x) := by
  let α := fun h => f (x + h) - f x - (p095_l32 D x).val h
  have inside := mem_interior_iff_mem_nhds.mpr neighborhood
  have expansion : formula_10_31 U f x (p095_l32 D x) α :=
    ⟨fun _ _ => (add_sub_cancel _ _).symm,
      (p096_l03 neighborhood partials continuous).mono nhdsWithin_le_nhds⟩
  exact ⟨⟨inside, p095_l32 D x, α, expansion⟩, inside, α, expansion⟩

abbrev SmallRemainderFromContinuousPartials := @p096_l03
abbrev DifferentiabilityFromContinuousPartials := @theorem_10_4_2

end
end Zorich.MathematicalAnalysis2.Chapter10
