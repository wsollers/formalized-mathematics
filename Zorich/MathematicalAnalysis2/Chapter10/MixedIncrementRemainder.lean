import Zorich.MathematicalAnalysis2.Chapter10.MixedIncrementEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Asymptotics

universe u
variable (K : Type*) [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 100:36–41. Both displacements are bounded by |t| times
-- the same constant, independently of the segment parameter.
private theorem uniformSliceError (twice : x ∈ (definition_10_5_1 K U f 2).domain)
    (h₁ h₂ : X) {δ : ℝ} (positive : 0 < δ) :
    let B := (definition_10_5_1 K U f 2).representative x
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v : X, ‖v‖ ≤ ‖h₂‖ →
      ‖sliceLinearPart K U f x h₁ t v - (t : K) ^ 2 • B.val h₁‖ ≤
        δ * (2 * (‖h₁‖ + ‖h₂‖)) * t ^ 2 := by
  let first : DifferentialMapping X (continuousLinearSubspace K X Y) := definition_10_5_1 K U f 1
  let B : continuousLinearSubspace K X (continuousLinearSubspace K X Y) :=
    (definition_10_5_1 K U f 2).representative x
  have derivative : definition_10_3_2 first.domain first.representative x B :=
    (formula_10_60 K U f 1 twice).1
  obtain ⟨inside, α, expansion⟩ := derivative
  have small := (remainderLittleONhds inside expansion).bound positive
  have shift : Tendsto (fun z => x + z) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using
      (show Tendsto (fun z : X => z) (𝓝 0) (𝓝 0) from tendsto_id).const_add x
  have near : ∀ᶠ z in 𝓝 (0 : X), x + z ∈ first.domain ∧ ‖α z‖ ≤ δ * ‖z‖ :=
    (shift.eventually (mem_interior_iff_mem_nhds.mp inside)).and small
  filter_upwards [uniformScaledIncrements K h₁ h₂ near] with t both
  intro v short
  obtain ⟨⟨left, leftBound⟩, ⟨right, rightBound⟩⟩ := both v short
  let a := (t : K) • (h₁ + v)
  let b := (t : K) • v
  have cancel : sliceLinearPart K U f x h₁ t v - (t : K) ^ 2 • B.val h₁ =
      (t : K) • (α a - α b) := by
    change (t : K) • (first.representative (x + a) - first.representative (x + b)) -
      (t : K) ^ 2 • B.val h₁ = _
    have linear : B.val a - B.val b = (t : K) • B.val h₁ := by
      rw [← map_sub, ← map_smul]
      simp only [a, b, smul_add, add_sub_cancel_right]
    rw [← sub_sub_sub_cancel_right (first.representative (x + a))
      (first.representative (x + b)) (first.representative x), expansion.1 a left,
      expansion.1 b right, add_sub_add_comm, linear, smul_add, smul_smul, sq,
      add_sub_cancel_left]
  rw [cancel, norm_smul, RCLike.norm_ofReal]
  have bound : ‖a‖ + ‖b‖ ≤ |t| * (2 * (‖h₁‖ + ‖h₂‖)) := by
    simp only [a, b, norm_smul, RCLike.norm_ofReal, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
    linarith [norm_add_le h₁ v, norm_nonneg h₁]
  calc
    _ ≤ |t| * (δ * (‖a‖ + ‖b‖)) := by
      rw [mul_add δ]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add leftBound rightBound)) (abs_nonneg _)
    _ ≤ |t| * (δ * (|t| * (2 * (‖h₁‖ + ‖h₂‖)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound positive.le) (abs_nonneg _)
    _ = _ := by rw [← sq_abs t]; ring

-- PDF 100:40–43. Take the supremum only after bounding the
-- remainders uniformly. The extra 1 avoids division by zero.
theorem p100_l36 (twice : x ∈ (definition_10_5_1 K U f 2).domain) (h₁ h₂ : X) :
    let B := (definition_10_5_1 K U f 2).representative x
    (fun t : ℝ => mixedIncrement K f x h₁ h₂ t - (t : K) ^ 2 • (B.val h₁).val h₂)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
  let B := (definition_10_5_1 K U f 2).representative x
  let C := 2 * (‖h₁‖ + ‖h₂‖)
  have nonnegative : 0 ≤ C := by unfold C; positivity
  apply IsLittleO.of_bound
  intro ε positive
  let δ := ε / (C * ‖h₂‖ + 1)
  have pos : 0 < δ := by unfold δ; positivity
  have factor : δ * (C * ‖h₂‖) ≤ ε := by
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) pos.le).trans
    exact le_of_eq (div_mul_cancel₀ ε (by positivity))
  filter_upwards [p100_l21 K twice h₁ h₂, uniformSliceError K twice h₁ h₂ pos]
    with t estimate uniform
  have uniformBound : 0 ≤ δ * C * t ^ 2 := by positivity
  have result : ‖mixedIncrement K f x h₁ h₂ t - (t : K) ^ 2 • (B.val h₁).val h₂‖ ≤
      δ * C * t ^ 2 * ‖h₂‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg uniformBound (norm_nonneg _))).mp
    rw [ENNReal.ofReal_mul uniformBound]
    refine estimate.trans (mul_le_mul_of_nonneg_right (iSup₂_le ?_) bot_le)
    intro θ member
    let v := segmentPoint K 0 h₂ θ
    have short : ‖v‖ ≤ ‖h₂‖ := by
      rw [show v = 0 + (θ : K) • h₂ from rfl, zero_add, norm_smul,
        RCLike.norm_ofReal, abs_of_pos member.1]
      exact mul_le_of_le_one_left (norm_nonneg _) member.2.le
    let error := sliceLinearPart K U f x h₁ t v - (t : K) ^ 2 • B.val h₁
    have finite := (finiteLinearNorm_iff_continuous error.val).mpr error.property
    rw [← ENNReal.ofReal_toReal finite.ne]
    exact ENNReal.ofReal_le_ofReal (uniform v short)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  apply result.trans
  rw [mul_right_comm, mul_assoc δ C]
  exact mul_le_mul_of_nonneg_right factor (sq_nonneg _)

abbrev MixedIncrementQuadraticError := @p100_l36

end
end Zorich.MathematicalAnalysis2.Chapter10
