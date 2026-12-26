import Zorich.MathematicalAnalysis2.Chapter10.HigherProductPartials
import Zorich.MathematicalAnalysis2.Chapter10.SufficientDifferentiability
import Zorich.MathematicalAnalysis2.Chapter10.LinearPostcomposition

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Asymptotics Filter Topology Set
open scoped ENNReal

variable {K E Y : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 102:40–45. Supplied detail for the induction. A tangent
-- depends only on the mapping on a neighborhood of the point.
theorem localTangent {U V : Set E} {f g : E → Y} {x : E}
    {L : continuousLinearSubspace K E Y} (tangent : definition_10_3_2 U f x L)
    (near : V ∈ 𝓝 x) (same : f =ᶠ[𝓝 x] g) : definition_10_3_2 V g x L := by
  obtain ⟨inside, α, expansion⟩ := tangent
  refine ⟨mem_interior_iff_mem_nhds.mpr near, fun h => g (x + h) - g x - L.val h,
    fun _ _ => (add_sub_cancel _ _).symm, ?_⟩
  refine IsLittleO.mono ?_ (show 𝓝[admissibleIncrements V x] 0 ≤ 𝓝 (0 : E) from nhdsWithin_le_nhds)
  apply (remainderLittleONhds inside expansion).congr' _ EventuallyEq.rfl
  have translated : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
      (show Tendsto (fun h : E => h) (𝓝 0) (𝓝 0) from tendsto_id)
  filter_upwards [translated.eventually same,
    translated.eventually (mem_interior_iff_mem_nhds.mp inside)] with h agrees member
  change f (x + h) = g (x + h) at agrees
  rw [← agrees, ← same.eq_of_nhds, expansion.1 h member, add_sub_cancel_left]

variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (PiLp p X)} {f : PiLp p X → Y}
  {x : PiLp p X} {D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y}

-- Continuity of the partials at x gives a neighborhood where
-- each varies from its value at x by less than one. At a nearby
-- point y the variation from its value at y is then at most two.
-- Estimate (10.57) proves continuity at y, even though the partials
-- need not themselves be continuous at y.
theorem continuousNearOfPartials (near : U ∈ 𝓝 x)
    (partials : hasPartialDerivativesOn U f D) (continuous : ∀ i, ContinuousAt (D i) x) :
    ∀ᶠ y in 𝓝 x, ContinuousAt f y := by
  let V := {z | z ∈ U ∧ ∀ i, dist (D i z) (D i x) < 1}
  have around : V ∈ 𝓝 x :=
    inter_mem near (eventually_all.mpr fun i => continuous i (Metric.ball_mem_nhds _ zero_lt_one))
  filter_upwards [eventually_eventually_nhds.mpr around] with y nearby
  have atY : y ∈ V := mem_of_mem_nhds nearby
  let L := p095_l32 D y
  have small : Tendsto (fun h => f (y + h) - f y - L.val h) (𝓝 0) (𝓝 0) := by
    have upper : Tendsto (fun h : PiLp p X => ∑ i, 2 * ‖h i‖) (𝓝 0) (𝓝 0) := by
      have tends := (continuous_finsetSum (Finset.univ : Finset (Fin m))
        (fun i _ => (continuous_const (y := (2 : ℝ))).mul
          (PiLp.continuous_apply p X i).norm)).tendsto 0
      simpa using tends
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ upper
    have contained : ∀ᶠ h in 𝓝 (0 : PiLp p X), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        coordinateStep K y h i t ∈ V :=
      eventually_all.mpr fun i => stepsNearPoint y i nearby
    filter_upwards [contained] with h along
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by norm_num) (norm_nonneg _))).mp
    apply (formula_10_57 partials y h (fun i t member => (along i t member).1)).trans
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (by norm_num) (norm_nonneg _)]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul' _ le_rfl
    apply iSup₂_le
    intro t member
    let z := coordinateStep K y h i t
    have bound : dist (D i z) (D i y) ≤ 2 := by
      have first := (along i t (Ioo_subset_Icc_self member)).2 i
      have second := atY.2 i
      rw [dist_comm] at second
      exact (dist_triangle _ (D i x) _).trans
        ((add_le_add first.le second.le).trans (by norm_num))
    rw [dist_eq_norm] at bound
    let A := D i z - D i y
    have finite := (finiteLinearNorm_iff_continuous A.val).mpr A.property
    have estimate : (linearTransformationNorm A.val).toReal ≤ 2 := bound
    simpa only [ENNReal.ofReal_toReal finite.ne] using ENNReal.ofReal_le_ofReal estimate
  have linear : Tendsto L.val (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (show Continuous L.val from L.property).tendsto 0
  have difference : Tendsto (fun z => z - y) (𝓝 y) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun z => z) (𝓝 y) (𝓝 y) from tendsto_id).sub_const y
  have limit := ((small.add linear).comp difference).add_const (f y)
  simpa only [ContinuousAt, Function.comp_def, add_sub_cancel, sub_add_cancel, zero_add] using limit

end
end Zorich.MathematicalAnalysis2.Chapter10
