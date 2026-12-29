import Zorich.MathematicalAnalysis2.Chapter10.VerticalLineDistance

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

-- PDF 113:23–24. Keep the horizontal separation B fixed.
-- The endpoint parameter T is uniquely determined on the
-- first arch. The arbitrary value at X ≤ 0 is never used.
def risingEndpointAngle {B : ℝ} (across : 0 < B) (X : ℝ) :=
  if down : 0 < X then (firstArchCandidate down across).choose else 0

variable {g B X : ℝ}

theorem risingAngleSpec (across : 0 < B) (down : 0 < X) :
    let T := risingEndpointAngle across X
    T ∈ Ioo 0 (2 * π) ∧ ∃ r : ℝ, 0 < r ∧ descentCycloid r T = (X,B) := by
  simp only [risingEndpointAngle, dif_pos down]
  exact (firstArchCandidate down across).choose_spec

-- The ratio B/X eventually exceeds the ratio at every fixed
-- interior parameter. Thus the last parameter tends to 2π.
theorem risingAngleLimit (across : 0 < B) :
    Tendsto (risingEndpointAngle across) (𝓝[>] 0) (𝓝[≠] (2 * π)) := by
  have positive : ∀ᶠ X : ℝ in 𝓝[>] 0, 0 < X := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro t before
    obtain ⟨u, later, early⟩ := exists_between (max_lt before (by positivity : 0 < 2 * π))
    have inside : u ∈ Ioo 0 (2 * π) := ⟨(max_lt_iff.mp later).2, early⟩
    have small : ∀ᶠ X : ℝ in 𝓝[>] 0, cycloidRatio u * X < B := by
      have limit : Tendsto (fun X : ℝ => cycloidRatio u * X) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := cycloidRatio u)).mul
          ((tendsto_id.mono_left nhdsWithin_le_nhds) : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
      exact limit.eventually (gt_mem_nhds across)
    filter_upwards [positive, small] with X down bound
    obtain ⟨angle, _, _, endpoint⟩ := risingAngleSpec across down
    have larger : cycloidRatio u < cycloidRatio (risingEndpointAngle across X) := by
      rw [cycloidEndpointRatio down endpoint]
      exact (lt_div_iff₀ down).mpr bound
    exact (max_lt_iff.mp later).1.trans
      ((cycloidRatioIncreasing.lt_iff_lt inside angle).mp larger)
  · intro t after
    exact positive.mono fun _ down => (risingAngleSpec across down).1.2.trans after
  exact positive.mono fun _ down => (risingAngleSpec across down).1.2.ne

end
end Zorich.MathematicalAnalysis2.Chapter10
