import Zorich.MathematicalAnalysis2.Chapter10.HigherDifferentials
import Zorich.MathematicalAnalysis2.Chapter10.LinearRemainderBound

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

universe u
variable (K : Type*) [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 100:5–11. Keep t real even when X is a complex space.
def mixedIncrement (f : X → Y) (x h₁ h₂ : X) (t : ℝ) : Y :=
  f (x + (t : K) • (h₁ + h₂)) - f (x + (t : K) • h₁) - f (x + (t : K) • h₂) + f x

def sliceIncrement (f : X → Y) (x h₁ : X) (t : ℝ) (v : X) : Y :=
  f (x + (t : K) • (h₁ + v)) - f (x + (t : K) • v)

-- PDF 100:14–15. The mixed difference is an ordinary increment of g.
omit [NormedSpace K Y] in
theorem mixedIncrementAsSlice (f : X → Y) (x h₁ h₂ : X) (t : ℝ) :
    mixedIncrement K f x h₁ h₂ t = sliceIncrement K f x h₁ t h₂ - sliceIncrement K f x h₁ t 0 := by
  simp only [mixedIncrement, sliceIncrement, add_zero, smul_zero]
  abel

-- For any neighborhood of zero a single choice of sufficiently
-- small t works for both increments throughout the ball ‖v‖ ≤ ‖h₂‖.
theorem uniformScaledIncrements (h₁ h₂ : X) {P : X → Prop}
    (near : ∀ᶠ z in 𝓝 (0 : X), P z) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v : X, ‖v‖ ≤ ‖h₂‖ →
      P ((t : K) • (h₁ + v)) ∧ P ((t : K) • v) := by
  obtain ⟨r, positive, ball⟩ := Metric.mem_nhds_iff.mp near
  have limit : Tendsto (fun t : ℝ => |t| * (‖h₁‖ + ‖h₂‖)) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs.mul_const (‖h₁‖ + ‖h₂‖)
  filter_upwards [limit.eventually (gt_mem_nhds positive)] with t small
  have scaled (z : X) (bound : ‖z‖ ≤ ‖h₁‖ + ‖h₂‖) : P ((t : K) • z) := by
    apply ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (abs_nonneg t)) small
  intro v short
  exact ⟨scaled _ ((norm_add_le h₁ v).trans (add_le_add_right short _)),
    scaled v (short.trans (le_add_of_nonneg_left (norm_nonneg _)))⟩

-- Take the open set on which both arguments remain in V.
def sliceDomain (V : Set X) (x h₁ : X) (t : ℝ) : Set X :=
  {v | x + (t : K) • (h₁ + v) ∈ V ∧ x + (t : K) • v ∈ V}

theorem sliceDomainOpen {V : Set X} (domain : IsOpen V) (x h₁ : X) (t : ℝ) :
    IsOpen (sliceDomain K V x h₁ t) :=
  (domain.preimage (continuous_const.add
    (continuous_const.smul (continuous_const.add continuous_id)))).inter
    (domain.preimage (continuous_const.add (continuous_const.smul continuous_id)))

-- PDF 100:12–20. Existence of the second differential places x
-- in an open neighborhood of differentiability of f. The whole
-- segment from zero to h₂ then belongs to the domain of g.
theorem p100_l05 {U : Set X} {f : X → Y} {x : X}
    (twice : x ∈ (definition_10_5_1 K U f 2).domain) (h₁ h₂ : X) :
    let V := interior (definition_10_5_1 K U f 1).domain
    x ∈ V ∧ V ⊆ U ∧ (∀ z ∈ V, definition_10_3_1 U f z K) ∧
    ∀ᶠ t : ℝ in 𝓝 0, IsOpen (sliceDomain K V x h₁ t) ∧
      (∀ v, ‖v‖ ≤ ‖h₂‖ → v ∈ sliceDomain K V x h₁ t) ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, segmentPoint K 0 h₂ θ ∈ sliceDomain K V x h₁ t := by
  let V := interior (definition_10_5_1 K U f 1).domain
  have inside : x ∈ V := derivativeDomainInterior K U f 1 twice
  refine ⟨inside, interior_subset.trans (derivativeDomainSubset K U f 1),
    fun _ member => interior_subset (s := (definition_10_5_1 K U f 1).domain) member, ?_⟩
  have shift : Tendsto (fun z => x + z) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using
      (show Tendsto (fun z : X => z) (𝓝 0) (𝓝 0) from tendsto_id).const_add x
  have near : ∀ᶠ z in 𝓝 (0 : X), x + z ∈ V := shift.eventually (isOpen_interior.mem_nhds inside)
  filter_upwards [uniformScaledIncrements K h₁ h₂ near] with t both
  refine ⟨sliceDomainOpen K isOpen_interior x h₁ t, both, ?_⟩
  intro θ member
  apply both
  rw [segmentPoint, zero_add, norm_smul, RCLike.norm_ofReal, abs_of_nonneg member.1]
  exact mul_le_of_le_one_left (norm_nonneg _) member.2

abbrev UniformNeighborhoodForMixedIncrements := @p100_l05

end
end Zorich.MathematicalAnalysis2.Chapter10
