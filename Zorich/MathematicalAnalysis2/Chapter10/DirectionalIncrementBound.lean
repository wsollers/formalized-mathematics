import Zorich.MathematicalAnalysis2.Chapter10.ScaledVectorDerivative
import Zorich.MathematicalAnalysis2.Chapter10.RestrictedIncrement
import Zorich.MathematicalAnalysis2.Chapter10.FromProductNorm
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set
open scoped ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x h : X}

-- PDF 103:12–16. Restrict the mapping to a line through x.
-- Multiplication by the velocity is the tangent on the parameter line.
def velocityOperator (v : Y) : continuousLinearSubspace ℝ ℝ Y :=
  ⟨{ toFun := fun s => s • v
     map_add' := fun a b => add_smul a b v
     map_smul' := fun a b => mul_smul a b v },
   continuous_id.smul continuous_const⟩

theorem directionalLineTangent {s : ℝ} {v : Y}
    (derivative : definition_10_5_2 U f (x + s • h) h v) :
    definition_10_3_2 univ (fun r : ℝ => f (x + r • h)) s (velocityOperator v) := by
  let error := fun r : ℝ => f (x + (s + r) • h) - f (x + s • h) - r • v
  refine ⟨by simp, error, fun _ _ => (add_sub_cancel _ _).symm, (p078_l49 _ _ _).mpr ?_⟩
  have limit := (tendsto_iff_dist_tendsto_zero.mp derivative.2.2).mono_left
    (nhdsWithin_mono 0 (show admissibleIncrements univ s ⊆ {(0 : ℝ)}ᶜ from
      fun _ member => member.1))
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with r member
  have away : r ≠ 0 := member.1
  rw [dist_eq_norm, mul_comm, ← norm_inv, ← norm_smul]
  unfold error
  rw [add_smul, ← add_assoc, smul_sub _ _ (r • v), inv_smul_smul₀ away]

-- The restricted finite-increment estimate (p. 75) on the unit
-- parameter interval bounds the error by the largest velocity error.
theorem directionalIncrementBound (velocity : ℝ → Y) (v : Y) {δ : ℝ} (nonnegative : 0 ≤ δ)
    (derivatives : ∀ s ∈ Icc (0 : ℝ) 1,
      definition_10_5_2 U f (x + s • h) h (velocity s))
    (close : ∀ s ∈ Icc (0 : ℝ) 1, ‖velocity s - v‖ ≤ δ) :
    ‖f (x + h) - f x - v‖ ≤ δ := by
  let path := fun s : ℝ => f (x + s • h)
  have line : segmentPoint ℝ (0 : ℝ) 1 = id := by
    funext s
    simp [segmentPoint]
  have continuous : ContinuousOn path (segmentDomain ℝ (0 : ℝ) 1) := by
    rintro _ ⟨s, member, rfl⟩
    rw [line]
    have tangent := directionalLineTangent (derivatives s member)
    have d : definition_10_3_1 univ path s ℝ := ⟨tangent.1, _, tangent.2⟩
    exact (p079_l24 d).continuousWithinAt
  have expansion : segmentExpansion (0 : ℝ) 1 path (fun s => velocityOperator (velocity s)) := by
    intro s member
    rw [line]
    obtain ⟨_, α, equation, small⟩ := directionalLineTangent
      (derivatives s (Ioo_subset_Icc_self member))
    refine ⟨α, fun r _ => equation r (mem_univ _), small.mono ?_⟩
    exact nhdsWithin_mono _ fun _ admissible => ⟨admissible.1, mem_univ _⟩
  have estimate := p092_l43 (velocityOperator v) _ continuous expansion
  have endValue : (velocityOperator v).val 1 = v := one_smul ℝ v
  simp only [norm_one, ENNReal.ofReal_one, mul_one, zero_add, path, one_smul, zero_smul,
    add_zero, endValue] at estimate
  apply (ENNReal.ofReal_le_ofReal_iff nonnegative).mp
  apply estimate.trans
  apply iSup₂_le
  intro s member
  apply linearNormFromEstimate
  intro r
  change ENNReal.ofReal ‖r • velocity s - r • v‖ ≤ _
  rw [← smul_sub, norm_smul, ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (close s (Ioo_subset_Icc_self member))) le_rfl

end
end Zorich.MathematicalAnalysis2.Chapter10
