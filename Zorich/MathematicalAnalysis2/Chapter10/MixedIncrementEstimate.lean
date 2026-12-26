import Zorich.MathematicalAnalysis2.Chapter10.MixedIncrements
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Asymptotics

universe u
variable (K : Type*) [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 100:31–35. Each of the two arguments changes by tk
-- under a displacement k in the variable v of g.
def sliceLinearPart (U : Set X) (f : X → Y) (x h₁ : X) (t : ℝ) (v : X) :
    continuousLinearSubspace K X Y :=
  (t : K) • (tangentRepresentative K U f (x + (t : K) • (h₁ + v)) -
    tangentRepresentative K U f (x + (t : K) • v))

theorem sliceDifferential {V : Set X} (domain : IsOpen V) (subset : V ⊆ U)
    (derivatives : ∀ z ∈ V, definition_10_3_1 U f z K) (h₁ : X) (t : ℝ)
    (v : X) (inside : v ∈ sliceDomain K V x h₁ t) :
    ∃ d : definition_10_3_1 (sliceDomain K V x h₁ t) (sliceIncrement K f x h₁ t) v K,
      differentialAt d = sliceLinearPart K U f x h₁ t v := by
  obtain ⟨left, α, first⟩ := tangentRepresentativeAt (derivatives _ inside.1)
  obtain ⟨right, β, second⟩ := tangentRepresentativeAt (derivatives _ inside.2)
  have openSlice := sliceDomainOpen K domain x h₁ t
  have point : v ∈ interior (sliceDomain K V x h₁ t) := by rwa [openSlice.interior_eq]
  have scaled : Tendsto (fun k : X => (t : K) • k) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (show Tendsto (fun k : X => k) (𝓝 0) (𝓝 0) from tendsto_id).const_smul (t : K)
  have bound : (fun k : X => (t : K) • k) =O[𝓝 0] (fun k => k) :=
    (isBigO_refl (fun k : X => k) _).const_smul_left (t : K)
  have firstSmall := ((remainderLittleONhds left first).comp_tendsto scaled).trans_isBigO bound
  have secondSmall := ((remainderLittleONhds right second).comp_tendsto scaled).trans_isBigO bound
  apply differentialOfExpansion (α := fun k => α ((t : K) • k) - β ((t : K) • k)) point
  refine ⟨?_, (firstSmall.sub secondSmall).mono nhdsWithin_le_nhds⟩
  intro k member
  have shift₁ : x + (t : K) • (h₁ + (v + k)) = x + (t : K) • (h₁ + v) + (t : K) • k := by
    rw [← add_assoc h₁, smul_add, add_assoc x]
  have shift₂ : x + (t : K) • (v + k) = x + (t : K) • v + (t : K) • k := by
    rw [smul_add, add_assoc]
  have atLeft := first.1 ((t : K) • k) (by rw [← shift₁]; exact subset member.1)
  have atRight := second.1 ((t : K) • k) (by rw [← shift₂]; exact subset member.2)
  unfold sliceIncrement
  rw [shift₁, shift₂, sub_sub_sub_comm, atLeft, atRight, map_smul, map_smul, add_sub_add_comm]
  congr 1
  exact (smul_sub (t : K) _ _).symm

-- PDF 100:21–35. Compare g with the linear map t² f″(x)h₁
-- on the segment from 0 to h₂. Use the supremum on its interior.
theorem p100_l21 (twice : x ∈ (definition_10_5_1 K U f 2).domain) (h₁ h₂ : X) :
    let B := (definition_10_5_1 K U f 2).representative x
    ∀ᶠ t : ℝ in 𝓝 0, ENNReal.ofReal ‖mixedIncrement K f x h₁ h₂ t -
      (t : K) ^ 2 • (B.val h₁).val h₂‖ ≤
        (⨆ (θ : ℝ) (_ : θ ∈ Set.Ioo (0 : ℝ) 1),
          linearTransformationNorm (sliceLinearPart K U f x h₁ t (segmentPoint K 0 h₂ θ) -
            (t : K) ^ 2 • B.val h₁).val) * ENNReal.ofReal ‖h₂‖ := by
  let B := (definition_10_5_1 K U f 2).representative x
  obtain ⟨_, subset, derivatives, near⟩ := p100_l05 K twice h₁ h₂
  filter_upwards [near] with t valid
  obtain ⟨openSlice, _, segment⟩ := valid
  choose derivative value using sliceDifferential K (x := x) isOpen_interior subset derivatives h₁ t
  have continuous : ContinuousOn (sliceIncrement K f x h₁ t)
      (sliceDomain K (interior (definition_10_5_1 K U f 1).domain) x h₁ t) :=
    fun v inside => (p079_l24 (derivative v inside)).continuousWithinAt
  have estimate := corollary_10_4_1 ((t : K) ^ 2 • B.val h₁) openSlice continuous segment
    (fun θ member => derivative _ (segment θ (Set.Ioo_subset_Icc_self member)))
  rw [zero_add] at estimate
  rw [mixedIncrementAsSlice]
  refine estimate.trans (mul_le_mul_of_nonneg_right (iSup₂_le ?_) bot_le)
  intro θ member
  apply le_iSup₂_of_le θ member
  rw [value _ (segment θ (Set.Ioo_subset_Icc_self member))]

abbrev MixedDifferenceMeanValueEstimate := @p100_l21

end
end Zorich.MathematicalAnalysis2.Chapter10
