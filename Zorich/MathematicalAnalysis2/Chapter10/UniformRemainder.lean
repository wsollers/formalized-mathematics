import Zorich.MathematicalAnalysis2.Chapter10.CompactLipschitz
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {E : Set X} {f : X → Y} {D : X → continuousLinearSubspace K X Y}

-- PDF 95:14–18. Include zero so the bound is also defined when
-- there are no eligible pairs, in particular when E is empty.
def derivativeVariations (E : Set X) (D : X → continuousLinearSubspace K X Y) (δ : ℝ) : Set ℝ :=
  insert 0 {r | ∃ x ∈ E, ∃ y ∈ E, ‖y - x‖ < δ ∧ r = continuousLinearNorm K X Y (D y - D x)}

def p095_l14 (E : Set X) (D : X → continuousLinearSubspace K X Y) (δ : ℝ) : ℝ :=
  sSup (derivativeVariations E D δ)

-- As in Proposition 1, the norms of the derivatives are bounded.
private theorem boundedVariations (compact : IsCompact E)
    (d : continuouslyDifferentiableOnSet E f D) (δ : ℝ) :
    BddAbove (derivativeVariations E D δ) := by
  letI := p093_l09 K X Y
  have normContinuous : ContinuousOn (fun z => ‖D z‖) E := d.derivativeContinuous.norm
  obtain ⟨C, upper⟩ := compact.bddAbove_image normContinuous
  refine ⟨max 0 (C + C), ?_⟩
  rintro r (zero | ⟨x, first, y, second, _, rfl⟩)
  · exact zero.symm ▸ le_max_left _ _
  exact (norm_sub_le (D y) (D x)).trans ((add_le_add (upper (mem_image_of_mem _ second))
    (upper (mem_image_of_mem _ first))).trans (le_max_right _ _))

-- PDF 95:19–21. Uniform continuity gives a common radius for
-- all pairs. Use half the tolerance before taking the supremum.
theorem p095_l19 (compact : IsCompact E) (d : continuouslyDifferentiableOnSet E f D) :
    (∀ δ, 0 ≤ p095_l14 E D δ) ∧ Tendsto (p095_l14 E D) (𝓝[>] 0) (𝓝 0) := by
  letI := p093_l09 K X Y
  have nonnegative (δ : ℝ) : 0 ≤ p095_l14 E D δ :=
    le_csSup (boundedVariations compact d δ) (mem_insert _ _)
  refine ⟨nonnegative, Metric.tendsto_nhds.mpr ?_⟩
  intro ε positive
  have uniform := compact.uniformContinuousOn_of_continuous d.derivativeContinuous
  obtain ⟨ρ, radius, close⟩ := Metric.uniformContinuousOn_iff.mp uniform _ (half_pos positive)
  have tends : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [tends.eventually (Iio_mem_nhds radius)] with δ small
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonnegative δ)]
  apply lt_of_le_of_lt _ (half_lt_self positive)
  apply csSup_le (show (derivativeVariations E D δ).Nonempty from ⟨0, mem_insert _ _⟩)
  rintro r (zero | ⟨x, first, y, second, near, rfl⟩)
  · exact zero.symm ▸ (half_pos positive).le
  have estimate := close y second x first (by rw [dist_eq_norm]; exact near.trans small)
  rw [dist_eq_norm] at estimate
  exact estimate.le

-- PDF 95:3–21. Apply the restricted corollary with A = D x.
-- Each point on the segment lies at distance less than δ from x.
theorem proposition_10_4_2 (compact : IsCompact E)
    (convex : ∀ x ∈ E, ∀ y ∈ E, segmentDomain K x (y - x) ⊆ E)
    (d : continuouslyDifferentiableOnSet E f D) :
    ∃ ω : ℝ → ℝ, (∀ δ, 0 ≤ ω δ) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ, ∀ x ∈ E, ∀ h : X, ‖h‖ < δ → x + h ∈ E →
        ‖f (x + h) - f x - (D x).val h‖ ≤ ω δ * ‖h‖ := by
  obtain ⟨nonnegative, limit⟩ := p095_l19 compact d
  refine ⟨p095_l14 E D, nonnegative, limit, ?_⟩
  intro δ x point h small endpoint
  have contained := convex x point (x + h) endpoint
  rw [add_sub_cancel_left] at contained
  have estimate := p092_l43 (D x) _ (d.continuous.mono contained) (d.onSegment contained)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (nonnegative δ) (norm_nonneg _))).mp
  rw [ENNReal.ofReal_mul (nonnegative δ)]
  apply estimate.trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply iSup₂_le
  intro t member
  let y := segmentPoint K x h t
  have inside : y ∈ E := contained ⟨t, Ioo_subset_Icc_self member, rfl⟩
  have nearby : ‖y - x‖ < δ := by
    rw [show y = x + (t : K) • h from rfl, add_sub_cancel_left, norm_smul,
      RCLike.norm_ofReal, abs_of_pos member.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) member.2.le).trans_lt small
  have bound : continuousLinearNorm K X Y (D y - D x) ≤ p095_l14 E D δ :=
    le_csSup (boundedVariations compact d δ) (mem_insert_of_mem _ ⟨x, point, y, inside, nearby, rfl⟩)
  have finite := (finiteLinearNorm_iff_continuous (D y - D x).val).mpr (D y - D x).property
  simpa only [continuousLinearNorm, ENNReal.ofReal_toReal finite.ne] using
    ENNReal.ofReal_le_ofReal bound

abbrev formula_10_56 := @proposition_10_4_2
abbrev UniformRemainderOnCompactConvexSet := @proposition_10_4_2
abbrev UniformLinearApproximationBound := @formula_10_56
abbrev DerivativeModulusOfContinuity := @p095_l14
abbrev DerivativeModulusTendsToZero := @p095_l19

end
end Zorich.MathematicalAnalysis2.Chapter10
