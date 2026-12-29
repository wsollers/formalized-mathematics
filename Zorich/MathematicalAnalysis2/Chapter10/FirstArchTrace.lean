import Zorich.MathematicalAnalysis2.Chapter10.FirstArchEquality

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

variable {g r a b t : ℝ} {p : descentTrack}

-- PDF 112:53–113:5. At equality the quotient x/sin² θ is the
-- same at both ends of the remaining arc. Neither the tangent
-- nor the path is required to be a graph over the vertical axis.
theorem depthAlongFirstArch (gravity : 0 < g) (radius : 0 < r)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (member : t ∈ Ioc a b) (last : descentPhase g r a p b < π)
    (zero : cycloidDifference r (descentPhase g r a p b) (p b) = 0) :
    (p t).1 / sin (descentPhase g r a p t) ^ 2 =
      (p b).1 / sin (descentPhase g r a p b) ^ 2 := by
  let s := descentPhase g r a p
  have mid := Ioc_subset_Icc_self member
  have right := right_mem_Icc.mpr (mid.1.trans mid.2)
  have positive : 0 < s t := phasePositive gravity radius path origin member
  have increasing : s t ≤ s b := phaseMonotone path r mid right mid.2
  have firstZero : cycloidDifference r (s t) (p t) = 0 :=
    differenceVanishes gravity radius path origin member last zero
  let D := fun δ => cycloidDifference r (s b + δ) (p b) - cycloidDifference r (s t + δ) (p t)
  have minimum : IsLocalMin D 0 := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos positive) (sub_pos.mpr last)] with δ inside
    have beginPhase : 0 < s t + δ := by linarith [inside.1]
    have endPhase : s b + δ < π := by
      have upper : δ < π - s b := inside.2
      linarith
    have compare := cycloidComparison gravity radius path mid right mid.2 beginPhase endPhase
    change D 0 ≤ D δ
    unfold D
    rw [add_zero, add_zero, firstZero, show cycloidDifference r (s b) (p b) = 0 from zero,
      sub_zero]
    exact sub_nonneg.mpr compare
  have derivative := (differenceOffsetDerivative r (s b) (p b)
    ⟨positive.trans_le increasing, last⟩).sub (differenceOffsetDerivative r (s t) (p t)
      ⟨positive, increasing.trans_lt last⟩)
  have result := minimum.hasDerivAt_eq_zero derivative
  exact (add_left_cancel (sub_eq_zero.mp result)).symm

theorem firstArchTrace (gravity : 0 < g) (radius : 0 < r)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (last : descentPhase g r a p b ∈ Ioo 0 π)
    (finish : descentCycloid r (2 * descentPhase g r a p b) = p b)
    (member : t ∈ Icc a b) :
    p t = descentCycloid r (2 * descentPhase g r a p t) := by
  rcases member.1.eq_or_lt with rfl | after
  · rw [phaseStart, origin]
    simp [descentCycloid]
  have inside : t ∈ Ioc a b := ⟨after, member.2⟩
  have zero := differenceOnFirstArch r last
  rw [finish] at zero
  have difference := differenceVanishes gravity radius path origin inside last.2 zero
  have positive := phasePositive gravity radius path origin inside
  have upper := (phaseMonotone path r member
    (right_mem_Icc.mpr (member.1.trans member.2)) member.2).trans_lt last.2
  have sine := sin_pos_of_pos_of_lt_pi positive upper
  have finalSine := sin_pos_of_pos_of_lt_pi last.1 last.2
  have depth := depthAlongFirstArch gravity radius path origin inside last.2 zero
  rw [← finish, firstArchCoordinates] at depth
  change _ = 2 * r * sin (descentPhase g r a p b) ^ 2 /
    sin (descentPhase g r a p b) ^ 2 at depth
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 finalSine.ne'),
    div_eq_iff (pow_ne_zero 2 sine.ne')] at depth
  rw [firstArchCoordinates]
  refine Prod.ext depth ?_
  rw [cycloidDifference, phaseCotangent, depth] at difference
  have horizontal := sub_eq_zero.mp difference
  apply Eq.trans horizontal.symm
  dsimp
  field_simp

end
end Zorich.MathematicalAnalysis2.Chapter10
