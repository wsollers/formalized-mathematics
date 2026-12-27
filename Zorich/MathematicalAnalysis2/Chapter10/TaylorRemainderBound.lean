import Zorich.MathematicalAnalysis2.Chapter10.TaylorPolynomial
import Zorich.MathematicalAnalysis2.Chapter10.ClosedIncrementBound
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule

namespace Zorich.MathematicalAnalysis2.Chapter10
open DifferentialTarget Asymptotics Filter Topology Set
open scoped ENNReal

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 104:9–24. A bound by ε‖v‖ⁿ for the derivative near zero
-- is uniform on the segment v = θh, because ‖θh‖ ≤ ‖h‖.
-- Apply the closed-segment estimate (10.48) to gain one power.
theorem taylorRemainderBound {R : X → Y} {L : X → continuousLinearSubspace K X Y}
    {n : ℕ} (zero : R 0 = 0) (tangent : ∀ᶠ v in 𝓝 0, definition_10_3_2 U R v (L v))
    (small : L =o[𝓝 0] (fun v => ‖v‖ ^ n)) :
    R =o[𝓝 0] (fun h => ‖h‖ ^ (n + 1)) := by
  apply IsLittleO.of_bound
  intro ε positive
  obtain ⟨δ, radius, localBound⟩ := Metric.eventually_nhds_iff.mp
    (tangent.and (small.bound positive))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ, radius, fun h near => ?_⟩
  rw [dist_zero_right] at near
  let v := segmentPoint K (0 : X) h
  have shorter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ ≤ ‖h‖ := by
    rw [show v t = (t : K) • h by simp [v, segmentPoint], norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
  have along (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    localBound (y := v t) (by rw [dist_zero_right]; exact (shorter t ht).trans_lt near)
  have d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : definition_10_3_1 U R (v t) K :=
    ⟨(along t ht).1.1, _, (along t ht).1.2⟩
  have bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      linearTransformationNorm (differentialAt (d t ht)).val ≤ ENNReal.ofReal (ε * ‖h‖ ^ n) := by
    have value := (proposition_10_3_1 (d t ht)).unique (differentialAt_spec (d t ht))
      (along t ht).1
    rw [value]
    have finite := (finiteLinearNorm_iff_continuous (L (v t)).val).mpr (L (v t)).property
    rw [← ENNReal.ofReal_toReal finite.ne]
    apply ENNReal.ofReal_le_ofReal
    have estimate := (along t ht).2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (shorter t ht) n) positive.le)
  have estimate := formula_10_48 (x := (0 : X)) (h := h) zero_le_one d bound ENNReal.ofReal_ne_top
  rw [Real.norm_of_nonneg (by positivity), pow_succ, ← mul_assoc]
  simpa [segmentPoint, zero, ENNReal.toReal_ofReal (show 0 ≤ ε * ‖h‖ ^ n by positivity)] using
    estimate

-- Subtract the polynomial expansion at v from that of f at x+v.
-- Both expansions use the very same increment.
theorem translatedDifference {P : X → Y} {v : X}
    {A B : continuousLinearSubspace K X Y}
    (first : definition_10_3_2 U f (x + v) A)
    (second : definition_10_3_2 univ P v B) :
    definition_10_3_2 {w | x + w ∈ U} (fun w => f (x + w) - P w) v (A - B) := by
  obtain ⟨inside, α, expansion⟩ := first
  obtain ⟨all, β, polynomial⟩ := second
  have shift : ContinuousAt (fun w => x + w) v := continuousAt_const.add continuousAt_id
  refine ⟨mem_interior_iff_mem_nhds.mpr (shift.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp inside)), α - β, ?_,
    ((remainderLittleONhds inside expansion).sub
      (remainderLittleONhds all polynomial)).mono nhdsWithin_le_nhds⟩
  intro h member
  change x + (v + h) ∈ U at member
  rw [← add_assoc] at member
  dsimp only
  rw [← add_assoc, sub_sub_sub_comm, expansion.1 h member, polynomial.1 h (mem_univ _),
    add_sub_add_comm]
  rfl

end Zorich.MathematicalAnalysis2.Chapter10
