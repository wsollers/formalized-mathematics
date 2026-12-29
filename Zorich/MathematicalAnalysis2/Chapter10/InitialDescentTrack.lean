import Zorich.MathematicalAnalysis2.Chapter10.DescentTrackSplice

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology MeasureTheory

variable {a b z g : ℝ} {p q : descentTrack}

theorem descentElementLocal {t : ℝ} (same : p =ᶠ[𝓝 t] q) :
    descentTimeElement g p t = descentTimeElement g q t := by
  rw [descentTimeElement, descentTimeElement, same.deriv_eq, same.eq_of_nhds]

-- PDF 112:50–52. Joining at z changes no density strictly
-- before or after z. A corner there has no effect on the time.
theorem joinDescentTime (member : z ∈ Icc a b) (first : AdmissibleDescent g a z q)
    (last : AdmissibleDescent g z b p) (seam : q z = p z) :
    AdmissibleDescent g a b (joinDescentTracks z q p) ∧
    descentTrackTime g a b (joinDescentTracks z q p) =
      descentTrackTime g a z q + descentTrackTime g z b p := by
  let joined := joinDescentTracks z q p
  have left : EqOn (descentTimeElement g joined) (descentTimeElement g q) (uIoo a z) := by
    rw [uIoo_of_le member.1]
    exact fun _ ht => descentElementLocal (joinBefore ht.2)
  have right : EqOn (descentTimeElement g joined) (descentTimeElement g p) (uIoo z b) := by
    rw [uIoo_of_le member.2]
    exact fun _ ht => descentElementLocal (joinAfter ht.1)
  have incoming := first.finiteTime.congr_uIoo left.symm
  have outgoing := last.finiteTime.congr_uIoo right.symm
  obtain ⟨continuous, depth, smooth⟩ := joinDescentRegularity member first last seam
  refine ⟨⟨continuous, depth, smooth, incoming.trans outgoing⟩, ?_⟩
  unfold descentTrackTime
  rw [← intervalIntegral.integral_add_adjacent_intervals incoming outgoing,
    intervalIntegral.integral_congr_uIoo left, intervalIntegral.integral_congr_uIoo right]

def descendingTracks (g a b : ℝ) (start finish : ℝ × ℝ) : Set descentTrack :=
  {p | AdmissibleDescent g a b p ∧ p a = start ∧ p b = finish}

-- The objective is evaluated only on the displayed interval.
-- Reusing p with a new right endpoint represents its restriction.
-- This comparison works at a corner, a turning point, or either
-- endpoint. It uses no monotonicity of the depth coordinate.
theorem initialTrackMinimum (path : AdmissibleDescent g a b p)
    (minimum : IsMinOn (descentTrackTime g a b) (descendingTracks g a b (p a) (p b)) p)
    (member : z ∈ Icc a b) :
    p ∈ descendingTracks g a z (p a) (p z) ∧
    IsMinOn (descentTrackTime g a z) (descendingTracks g a z (p a) (p z)) p := by
  obtain ⟨first, last⟩ := path.split member
  refine ⟨⟨first, rfl, rfl⟩, ?_⟩
  intro q candidate
  obtain ⟨incoming, start, seam⟩ := candidate
  obtain ⟨admissible, total⟩ := joinDescentTime member incoming last seam
  have finish : joinDescentTracks z q p b = p b := by
    rcases member.2.eq_or_lt with equal | before
    · subst z
      exact (if_pos le_rfl).trans seam
    exact if_neg before.not_ge
  have replacement : joinDescentTracks z q p ∈ descendingTracks g a b (p a) (p b) :=
    ⟨admissible, (if_pos member.1).trans start, finish⟩
  have compare : descentTrackTime g a b p ≤ descentTrackTime g a b (joinDescentTracks z q p) :=
    minimum replacement
  have original : descentTrackTime g a b p = descentTrackTime g a z p + descentTrackTime g z b p :=
    (intervalIntegral.integral_add_adjacent_intervals first.finiteTime last.finiteTime).symm
  rw [original, total] at compare
  exact le_of_add_le_add_right compare

end
end Zorich.MathematicalAnalysis2.Chapter10
