import Tao.Analysis2.Chapter04.Tangent

/-! Exercise 4.7.8, PDF 105. Invert tangent on its principal interval.
Continuity follows by bracketing the inverse value strictly between
two points of this interval, as for the logarithm in §4.5. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

def exercise_4_7_8_inverse := Function.invFunOn tangent tangentInterval

abbrev arctangent := exercise_4_7_8_inverse

theorem arctangentInvOn : InvOn arctangent tangent tangentInterval univ :=
  exercise_4_7_8_bij.invOn_invFunOn

theorem arctangentMapsTo : MapsTo arctangent univ tangentInterval :=
  (Set.BijOn.symm arctangentInvOn.symm exercise_4_7_8_bij).mapsTo

theorem tangentArctangent (y : ℝ) : tangent (arctangent y) = y :=
  arctangentInvOn.2 (mem_univ _)

theorem arctangentContinuous : Continuous arctangent := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have inside := arctangentMapsTo (mem_univ y)
  refine tendsto_order.2 ⟨fun a lower => ?_, fun b upper => ?_⟩
  · obtain ⟨t, above, below⟩ := exists_between (max_lt lower inside.1)
    obtain ⟨aboveA, abovePole⟩ := max_lt_iff.mp above
    have principal : t ∈ tangentInterval := ⟨abovePole, below.trans inside.2⟩
    have left := exercise_4_7_8_mono principal inside below
    rw [tangentArctangent] at left
    filter_upwards [lt_mem_nhds left] with z larger
    apply aboveA.trans
    apply (exercise_4_7_8_mono.lt_iff_lt principal (arctangentMapsTo (mem_univ z))).mp
    rwa [tangentArctangent]
  · obtain ⟨t, above, below⟩ := exists_between (lt_min upper inside.2)
    obtain ⟨belowB, belowPole⟩ := lt_min_iff.mp below
    have principal : t ∈ tangentInterval := ⟨inside.1.trans above, belowPole⟩
    have right := exercise_4_7_8_mono inside principal above
    rw [tangentArctangent] at right
    filter_upwards [gt_mem_nhds right] with z smaller
    apply lt_trans _ belowB
    apply (exercise_4_7_8_mono.lt_iff_lt (arctangentMapsTo (mem_univ z)) principal).mp
    rwa [tangentArctangent]

end

end Tao.Analysis2.Chapter04
