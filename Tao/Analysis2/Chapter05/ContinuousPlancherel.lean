import Tao.Analysis2.Chapter05.FourierProjection
import Tao.Analysis2.Chapter05.SymmetricFrequencySums

/-! Theorem 5.5.4, PDF 122. Compare the norm of a partial sum
with the norm of f by applying the triangle inequality twice. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Filter Topology

private theorem normByDifference (f g : ContinuousPeriodicFunction) :
    ContinuousPeriodicNorm f ≤
      ContinuousPeriodicNorm (periodicDifference f g) + ContinuousPeriodicNorm g := by
  let difference := periodicDifference f g
  have addBack : f = ⟨difference.val + g.val, sumPeriodic difference.property g.property⟩ :=
    Subtype.ext (sub_add_cancel f.val g.val).symm
  exact (congrArg ContinuousPeriodicNorm addBack).le.trans
    (lemma_5_2_7_c difference.property g.property)

/-- PDF 122, lines 11–30. For each sufficiently large N the norm
of the residual is less than ε. Reversing its sign preserves the
norm, so the same bound works for both triangle inequalities. -/
theorem p122_l20 (f : ContinuousPeriodicFunction) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ N in atTop, ContinuousPeriodicNorm f - ε ≤ ContinuousPeriodicNorm (continuousProjection N f) ∧
      ContinuousPeriodicNorm (continuousProjection N f) ≤ ContinuousPeriodicNorm f + ε := by
  filter_upwards [(p120_l17 f).eventually (gt_mem_nhds positive)] with N small
  let partialSum := continuousProjection N f
  have lower := normByDifference f partialSum
  have upper := normByDifference partialSum f
  have symmetry : ContinuousPeriodicNorm (periodicDifference partialSum f) =
      ContinuousPeriodicNorm (periodicDifference f partialSum) :=
    exercise_5_2_4.symm (asPeriodic partialSum.property) (asPeriodic f.property)
  rw [symmetry] at upper
  change ContinuousPeriodicNorm (periodicDifference f partialSum) < ε at small
  refine ⟨sub_le_iff_le_add.mpr ?_, ?_⟩
  · exact lower.trans ((add_le_add small.le le_rfl).trans_eq (add_comm _ _))
  · exact upper.trans ((add_le_add small.le le_rfl).trans_eq (add_comm _ _))

abbrev FourierNormSqueeze := @p122_l20

end

end Tao.Analysis2.Chapter05
