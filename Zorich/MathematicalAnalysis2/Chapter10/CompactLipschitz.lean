import Zorich.MathematicalAnalysis2.Chapter10.RestrictedIncrement
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion
import Mathlib.Topology.Order.Compact

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {E : Set X} {f : X → Y} {D : X → continuousLinearSubspace K X Y}

-- PDF 94:32–34. The compact set need not be open. Specify the
-- continuous field D of linear parts in (10.31) on that set, using
-- only admissible increments, as in the remark on PDF 92.
structure continuouslyDifferentiableOnSet (E : Set X) (f : X → Y)
    (D : X → continuousLinearSubspace K X Y) : Prop where
  expansion : ∀ x ∈ E, ∃ α, formula_10_31 E f x (D x) α
  derivativeContinuous : letI := p093_l09 K X Y; ContinuousOn D E

-- In particular, the restriction of a C¹ mapping from any open
-- neighborhood supplies such a field, even at boundary points of E.
theorem continuouslyDifferentiableOnSet.ofOpenRestriction {U : Set X}
    (smooth : definition_10_4_1 K U f) (subset : E ⊆ U) :
    ∃ D : X → continuousLinearSubspace K X Y, continuouslyDifferentiableOnSet E f D := by
  classical
  letI := p093_l09 K X Y
  obtain ⟨d, continuous⟩ := smooth
  let D := fun x => if member : x ∈ U then formula_10_51 d ⟨x, member⟩ else 0
  refine ⟨D, ?_, ?_⟩
  · intro x member
    obtain ⟨_, α, equation, small⟩ := derivativeMapping_at d ⟨x, subset member⟩
    simp only [D, dif_pos (subset member)]
    refine ⟨α, fun k belongs => equation k (subset belongs), small.mono ?_⟩
    exact nhdsWithin_mono _ (fun _ admissible => ⟨admissible.1, subset admissible.2⟩)
  · apply ContinuousOn.mono (s := U) _ subset
    apply continuousOn_iff_continuous_restrict.mpr
    have agrees : U.restrict D = formula_10_51 d := by
      funext x
      simp only [Set.restrict_apply, D, dif_pos x.property]
    rwa [agrees]

-- As on PDF 79, the expansion implies continuity, here relative to E.
theorem continuouslyDifferentiableOnSet.continuous
    (d : continuouslyDifferentiableOnSet E f D) : ContinuousOn f E := by
  intro x point
  obtain ⟨α, equation, small⟩ := d.expansion x point
  have difference : Tendsto (fun y => y - x) (𝓝[E] x) (𝓝 0) := by
    have identity : Tendsto (fun y => y) (𝓝[E] x) (𝓝 x) := nhdsWithin_le_nhds
    simpa only [sub_self] using identity.sub_const x
  have linear : Tendsto (D x).val (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (show Continuous (D x).val from (D x).property).tendsto 0
  have majorant := (linear.comp difference).norm.add difference.norm
  simp only [norm_zero, zero_add] at majorant
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ majorant
  have remainder := eventually_nhdsWithin_iff.mp (small.bound zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, difference.eventually remainder] with y member estimate
  rw [dist_eq_norm]
  by_cases same : y = x
  · simp [same]
  have error := estimate ⟨sub_ne_zero.mpr same, by rwa [add_sub_cancel]⟩
  rw [one_mul] at error
  have increment := equation (y - x) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at increment
  rw [increment]
  exact (norm_add_le _ _).trans (add_le_add le_rfl error)

-- Every admissible increment on a contained segment is admissible in E.
theorem continuouslyDifferentiableOnSet.onSegment
    (d : continuouslyDifferentiableOnSet E f D) {x h : X}
    (contained : segmentDomain K x h ⊆ E) :
    segmentExpansion x h f (fun t => D (segmentPoint K x h t)) := by
  intro t member
  obtain ⟨α, equation, small⟩ :=
    d.expansion _ (contained ⟨t, Ioo_subset_Icc_self member, rfl⟩)
  refine ⟨α, fun k belongs => equation k (contained belongs), small.mono ?_⟩
  exact nhdsWithin_mono _ (fun _ admissible => ⟨admissible.1, contained admissible.2⟩)

-- PDF 94:30–49. Compactness bounds the continuous function x ↦ ‖D x‖.
-- Convexity puts the whole segment between any two points in E.
theorem proposition_10_4_1 (compact : IsCompact E)
    (convex : ∀ x ∈ E, ∀ y ∈ E, segmentDomain K x (y - x) ⊆ E)
    (d : continuouslyDifferentiableOnSet E f D) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ E, ∀ y ∈ E, ‖f y - f x‖ ≤ M * ‖y - x‖ := by
  letI := p093_l09 K X Y
  have normContinuous : ContinuousOn (fun z => ‖D z‖) E := d.derivativeContinuous.norm
  obtain ⟨C, upper⟩ := compact.bddAbove_image normContinuous
  let M := max 1 C
  have positive : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have bound (z : X) (member : z ∈ E) : linearTransformationNorm (D z).val ≤ ENNReal.ofReal M := by
    have finite := (finiteLinearNorm_iff_continuous (D z).val).mpr (D z).property
    have realBound : (linearTransformationNorm (D z).val).toReal ≤ M :=
      (upper (mem_image_of_mem _ member)).trans (le_max_right _ _)
    simpa only [ENNReal.ofReal_toReal finite.ne] using ENNReal.ofReal_le_ofReal realBound
  refine ⟨M, positive, fun x first y second => ?_⟩
  have contained := convex x first y second
  have estimate := p092_l38 _ (d.continuous.mono contained) (d.onSegment contained)
  rw [add_sub_cancel] at estimate
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg positive.le (norm_nonneg _))).mp
  rw [ENNReal.ofReal_mul positive.le]
  apply estimate.trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  exact iSup₂_le fun t member => bound _ (contained ⟨t, Ioo_subset_Icc_self member, rfl⟩)

abbrev formula_10_55 := @proposition_10_4_1
abbrev CompactConvexLipschitzEstimate := @formula_10_55
abbrev ContinuouslyDifferentiableImpliesLipschitzOnCompactConvexSet := @proposition_10_4_1

end
end Zorich.MathematicalAnalysis2.Chapter10
