import Zorich.MathematicalAnalysis2.Chapter10.PartialDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology
open scoped ENNReal

variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y} {a : PiLp p X}

-- Increments supported on axis i have the same norm as the original
-- increments in Xᵢ. Restricting the remainder to that axis preserves o(h).
omit [∀ i, NormedSpace K (X i)] [NormedSpace K Y] in
private theorem axisRemainder (i : Fin m) {α : PiLp p X → Y}
    (small : α =o[𝓝 0] (fun h => h)) :
    (fun u : X i => α (PiLp.single p i u)) =o[𝓝 0] (fun u => u) := by
  have isometry : Isometry (PiLp.single p i : X i → PiLp p X) :=
    Isometry.of_dist_eq (PiLp.dist_single_same p X i)
  have tends : Tendsto (PiLp.single p i : X i → PiLp p X) (𝓝 0) (𝓝 0) := by
    have zero : (PiLp.single p i 0 : PiLp p X) = 0 := by simp
    simpa only [zero] using isometry.continuous.tendsto 0
  apply IsLittleO.of_bound
  intro ε positive
  filter_upwards [tends.eventually (small.bound positive)] with u bound
  simpa only [PiLp.norm_single] using bound

-- PDF 88:17–26. With the other variables fixed, the differential
-- restricts to the linear map of (10.21). Use uniqueness to identify it.
theorem proposition_10_3_3 (d : definition_10_3_1 U f a K) (i : Fin m) :
    ∃ part : definition_10_3_1 (partialDomain U a i) (definition_10_3_3 f a i) (a i) K,
      (definition_10_3_4 part).val = axisRestriction (p088_l07 d).val i := by
  obtain ⟨inside, α, expansion⟩ := differentialAt_spec d
  have domain : a i ∈ interior (partialDomain U a i) := by
    apply mem_interior_iff_mem_nhds.mpr
    have nearby := (coordinateSliceIsometry a i).continuous.tendsto (a i)
    rw [coordinateSliceAtBase] at nearby
    exact nearby (mem_interior_iff_mem_nhds.mp inside)
  have continuous : Continuous (axisRestriction (p088_l07 d).val i) := by
    have isometry : Isometry (PiLp.single p i : X i → PiLp p X) :=
      Isometry.of_dist_eq (PiLp.dist_single_same p X i)
    exact (show Continuous (p088_l07 d).val from (p088_l07 d).property).comp isometry.continuous
  let restricted : continuousLinearSubspace K (X i) Y :=
    ⟨axisRestriction (p088_l07 d).val i, continuous⟩
  have alongAxis : formula_10_31 (partialDomain U a i) (definition_10_3_3 f a i) (a i)
      restricted (fun u => α (PiLp.single p i u)) := by
    refine ⟨?_, (axisRemainder i (remainderLittleONhds inside expansion)).mono
      nhdsWithin_le_nhds⟩
    intro u member
    have shifted : coordinateSlice a i (a i + u) = a + PiLp.single p i u := by
      rw [coordinateSlice, add_sub_cancel_left]
    change coordinateSlice a i (a i + u) ∈ U at member
    rw [shifted] at member
    rw [definition_10_3_3, definition_10_3_3, shifted, coordinateSliceAtBase]
    exact expansion.1 (PiLp.single p i u) member
  obtain ⟨part, value⟩ := differentialOfExpansion domain alongAxis
  exact ⟨part, congrArg Subtype.val value⟩

-- PDF 88:27–35. Apply the direct product formula (10.22) to df(a).
theorem formula_10_45 (d : definition_10_3_1 U f a K)
    (h : PiLp p X) :
    (p088_l07 d).val h =
      ∑ i, (definition_10_3_4 (proposition_10_3_3 d i).choose).val (h i) := by
  calc
    _ = ∑ i, axisRestriction (p088_l07 d).val i (h i) :=
      formula_10_22 ((p088_l07 d).val.comp
        (WithLp.linearEquiv p K (∀ i, X i)).symm.toLinearMap) h.ofLp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have value := (proposition_10_3_3 d i).choose_spec
      exact congrArg (fun L : X i →ₗ[K] Y => L (h i)) value.symm

abbrev PartialDifferentialFromTotal := @proposition_10_3_3
abbrev TotalDifferentialAsSum := @formula_10_45

end
end Zorich.MathematicalAnalysis2.Chapter10
