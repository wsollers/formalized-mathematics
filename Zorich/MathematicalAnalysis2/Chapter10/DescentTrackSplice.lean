import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology MeasureTheory

-- PDF 112:50–52. In the parametrized problem depth need not
-- increase. Use the arc element divided by the speed in (10.83).
-- The vertical origin stays fixed when evaluating the last arc.
abbrev descentTrack := ℝ → ℝ × ℝ

def descentTimeElement (g : ℝ) (p : descentTrack) (t : ℝ) :=
  Real.sqrt ((deriv p t).1 ^ 2 + (deriv p t).2 ^ 2) / Real.sqrt (2 * g * (p t).1)

def descentTrackTime (g a b : ℝ) (p : descentTrack) :=
  ∫ t in a..b, descentTimeElement g p t

-- Piecewise C¹ paths with finite travel time. Allow a finite
-- set of corners or instants at the zero-speed level. The time
-- integral ignores the chosen density at those instants.
structure AdmissibleDescent (g a b : ℝ) (p : descentTrack) : Prop where
  continuous : ContinuousOn p (Icc a b)
  depth : ∀ t ∈ Icc a b, 0 ≤ (p t).1
  smooth : ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ Ioo a b, t ∉ E →
    0 < (p t).1 ∧ ContDiffAt ℝ 1 p t
  finiteTime : IntervalIntegrable (descentTimeElement g p) volume a b

variable {a b z g : ℝ} {p q : descentTrack}

theorem AdmissibleDescent.split (path : AdmissibleDescent g a b p) (member : z ∈ Icc a b) :
    AdmissibleDescent g a z p ∧ AdmissibleDescent g z b p := by
  have left : Icc a z ⊆ Icc a b := Icc_subset_Icc_right member.2
  have right : Icc z b ⊆ Icc a b := Icc_subset_Icc_left member.1
  obtain ⟨E, exceptions, smooth⟩ := path.smooth
  have cut : z ∈ uIcc a b := by rwa [uIcc_of_le (member.1.trans member.2)]
  obtain ⟨before, after⟩ := (IntervalIntegrable.trans_iff cut).mp path.finiteTime
  exact ⟨⟨path.continuous.mono left, fun t ht => path.depth t (left ht),
      ⟨E, exceptions, fun t ht => smooth t ⟨ht.1, ht.2.trans_le member.2⟩⟩, before⟩,
    ⟨path.continuous.mono right, fun t ht => path.depth t (right ht),
      ⟨E, exceptions, fun t ht => smooth t ⟨member.1.trans_lt ht.1, ht.2⟩⟩, after⟩⟩

def joinDescentTracks (z : ℝ) (q p : descentTrack) : descentTrack :=
  fun t => if t ≤ z then q t else p t

theorem joinBefore {t : ℝ} (before : t < z) :
    joinDescentTracks z q p =ᶠ[𝓝 t] q := by
  filter_upwards [gt_mem_nhds before] with s hs
  exact if_pos (le_of_lt hs)

theorem joinAfter {t : ℝ} (after : z < t) :
    joinDescentTracks z q p =ᶠ[𝓝 t] p := by
  filter_upwards [lt_mem_nhds after] with s hs
  exact if_neg (not_le_of_gt hs)

theorem joinDescentRegularity (member : z ∈ Icc a b) (first : AdmissibleDescent g a z q)
    (last : AdmissibleDescent g z b p) (seam : q z = p z) :
    ContinuousOn (joinDescentTracks z q p) (Icc a b) ∧
    (∀ t ∈ Icc a b, 0 ≤ (joinDescentTracks z q p t).1) ∧
    ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ Ioo a b, t ∉ E →
      0 < (joinDescentTracks z q p t).1 ∧ ContDiffAt ℝ 1 (joinDescentTracks z q p) t := by
  have left : EqOn (joinDescentTracks z q p) q (Icc a z) := fun _ ht => if_pos ht.2
  have right : EqOn (joinDescentTracks z q p) p (Icc z b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | after
    · exact (if_pos le_rfl).trans seam
    exact if_neg after.not_ge
  refine ⟨?_, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc member.1 member.2]
    exact (first.continuous.congr left).union_of_isClosed
      (last.continuous.congr right) isClosed_Icc isClosed_Icc
  · intro t ht
    rcases le_total t z with before | after
    · rw [left ⟨ht.1, before⟩]
      exact first.depth t ⟨ht.1, before⟩
    rw [right ⟨after, ht.2⟩]
    exact last.depth t ⟨after, ht.2⟩
  obtain ⟨E, few, incoming⟩ := first.smooth
  obtain ⟨F, finite, outgoing⟩ := last.smooth
  refine ⟨insert z (E ∪ F), (few.union finite).insert z, ?_⟩
  intro t ht regular
  have different : t ≠ z := fun equal => regular (Or.inl equal)
  rcases different.lt_or_gt with before | after
  · obtain ⟨positive, smooth⟩ := incoming t ⟨ht.1, before⟩
      (fun bad => regular (mem_insert_of_mem _ (Or.inl bad)))
    exact ⟨(joinBefore (p := p) (q := q) before).eq_of_nhds.symm ▸ positive,
      smooth.congr_of_eventuallyEq (joinBefore before)⟩
  obtain ⟨positive, smooth⟩ := outgoing t ⟨after, ht.2⟩
    (fun bad => regular (mem_insert_of_mem _ (Or.inr bad)))
  exact ⟨(joinAfter (q := q) (p := p) after).eq_of_nhds.symm ▸ positive,
    smooth.congr_of_eventuallyEq (joinAfter after)⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
