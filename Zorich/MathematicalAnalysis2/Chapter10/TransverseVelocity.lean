import Zorich.MathematicalAnalysis2.Chapter10.SpatialDescent

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real MeasureTheory Topology Filter

variable {g a b : ℝ} {p : descentTrack} {z : ℝ → ℝ} {P : ℝ × ℝ}

-- PDF 113:15–16. Equality in the projected time comparison
-- forces zero transverse velocity away from the finite set of
-- exceptional parameters.
theorem transverseRateZero (gravity : 0 < g) (track : SpatialDescent g a b P p z)
    (optimal : spatialDescentTime g a b p z ≤ descentTrackTime g a b p)
    {t : ℝ} (inside : t ∈ Ioo a b) (depth : 0 < (p t).1)
    (plane : ContDiffAt ℝ 1 p t) (side : ContDiffAt ℝ 1 z t) : HasDerivAt z 0 t := by
  let D := fun u => spatialTimeElement g p z u - descentTimeElement g p u
  have finite : IntervalIntegrable D volume a b :=
    track.finiteTime.sub track.projected.1.finiteTime
  have cut : t ∈ uIcc a b := Icc_subset_uIcc (Ioo_subset_Icc_self inside)
  have before := ((IntervalIntegrable.trans_iff cut).mp finite).1
  have measurable : StronglyMeasurableAtFilter D (𝓝 t) volume :=
    ⟨Icc a b, Icc_mem_nhds inside.1 inside.2, ((intervalIntegrable_iff_integrableOn_Icc_of_le
      (inside.1.trans inside.2).le).mp finite).1⟩
  have velocity : ContinuousAt (deriv p) t :=
    (plane.derivWithin (m := 0) (by simp)).continuousAt
  have transverse : ContinuousAt (deriv z) t :=
    (side.derivWithin (m := 0) (by simp)).continuousAt
  have squared := (velocity.fst.pow 2).add (velocity.snd.pow 2)
  have speed : ContinuousAt (fun u => √(2 * g * (p u).1)) t :=
    (continuousAt_const.mul plane.continuousAt.fst).sqrt
  have nonzero : √(2 * g * (p t).1) ≠ 0 := by positivity
  have continuous : ContinuousAt D t :=
    (((squared.add (transverse.pow 2)).sqrt).div speed nonzero).sub
      (squared.sqrt.div speed nonzero)
  have rate := intervalIntegral.integral_hasDerivAt_right before measurable continuous
  have flat : HasDerivAt (fun u => ∫ s in a..u, D s) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds inside.1 inside.2)
        fun _ ht => noProjectionLoss track optimal ht)
  have equal := rate.unique flat
  unfold D spatialTimeElement descentTimeElement at equal
  have lengths := (div_left_inj' nonzero).mp (sub_eq_zero.mp equal)
  have squares := congrArg (fun x : ℝ => x ^ 2) lengths
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)] at squares
  have zero : deriv z t = 0 := by nlinarith
  rw [← zero]
  exact (side.differentiableAt one_ne_zero).hasDerivAt

theorem transverseDisplacementZero (gravity : 0 < g) (track : SpatialDescent g a b P p z)
    (optimal : spatialDescentTime g a b p z ≤ descentTrackTime g a b p) :
    ∀ t ∈ Icc a b, z t = 0 := by
  obtain ⟨E, corners, regular⟩ := track.projected.1.smooth
  obtain ⟨F, others, smooth⟩ := track.smooth
  intro t ht
  have subset : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have rate (u : ℝ) (hu : u ∈ Ioo a t) (good : u ∉ E ∪ F) : HasDerivAt z 0 u := by
    have inside : u ∈ Ioo a b := ⟨hu.1, hu.2.trans_le ht.2⟩
    obtain ⟨depth, plane⟩ := regular u inside (fun h => good (Or.inl h))
    exact transverseRateZero gravity track optimal inside depth plane
      (smooth u inside (fun h => good (Or.inr h)))
  have lower := descentIncrementNonnegative (corners.union others) ht.1
    (track.continuous.mono subset) (fun u hu good => ⟨0, rate u hu good, le_rfl⟩)
  have upper := descentIncrementNonnegative (corners.union others) ht.1
    (track.continuous.neg.mono subset) (fun u hu good =>
      ⟨-0, (rate u hu good).neg, by simp⟩)
  exact (le_antisymm (neg_le_neg_iff.mp upper) lower).trans track.start

end
end Zorich.MathematicalAnalysis2.Chapter10
