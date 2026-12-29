import Zorich.MathematicalAnalysis2.Chapter10.CycloidArcParameter
import Zorich.MathematicalAnalysis2.Chapter10.FastestSpaceTrack

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real
open scoped ContDiff

-- PDF 113:15–16. Supplied solution of §10.6.4 Problem 5(g).
-- Use the frame of Example 3, including the perpendicular to
-- its plane as the third axis. A minimizing path has a regular,
-- simple C¹ parametrization, also at the point of release.
-- The original clock may pause, so we exhibit the new parameter.
theorem exercise_10_6_5_g {g a b : ℝ} {P : ℝ × ℝ} {p : descentTrack} {z : ℝ → ℝ}
    (gravity : 0 < g) (ordered : a < b) (down : 0 < P.1) (across : 0 < P.2)
    (fastest : FastestSpaceTrack g a b P p z) :
    ∃ L : ℝ, 0 < L ∧ ∃ curve : ℝ → (ℝ × ℝ) × ℝ,
      ContDiff ℝ 1 curve ∧ (∀ s ∈ Icc 0 L, deriv curve s ≠ 0) ∧
      InjOn curve (Icc 0 L) ∧ curve 0 = ((0,0),0) ∧ curve L = (P,0) ∧
      (∃ T : ℝ, 0 < T ∧ ∃ smooth : ℝ → (ℝ × ℝ) × ℝ,
        ContDiff ℝ ∞ smooth ∧ smooth '' Icc 0 T = curve '' Icc 0 L) ∧
      ∃ parameter : ℝ → ℝ, ContinuousOn parameter (Icc a b) ∧ MonotoneOn parameter (Icc a b) ∧
        parameter '' Icc a b = Icc 0 L ∧ ∀ t ∈ Icc a b, (p t, z t) = curve (parameter t) := by
  obtain ⟨minimum, planar⟩ := fastestProjection gravity ordered fastest
  obtain ⟨member, origin, finish⟩ := fastest.1.projected
  obtain ⟨T, early, r, radius, endpoint⟩ := firstArchCandidate down across
  change descentCycloid r T = P at endpoint
  let angle := fun t => 2 * descentPhase g r a p t
  obtain ⟨continuous, increasing, covers, trace⟩ :=
    minimizingInitialTrace gravity member origin (by rw [origin, finish]; exact minimum)
      (right_mem_Icc.mpr ordered.le) radius early (endpoint.trans finish.symm)
  change angle '' Icc a b = Icc 0 T at covers
  have range : MapsTo angle (Icc a b) (Icc 0 (2 * π)) := by
    intro t ht
    have inside : angle t ∈ Icc 0 T := covers ▸ mem_image_of_mem _ ht
    exact ⟨inside.1, inside.2.trans early.2.le⟩
  obtain ⟨positive, interval⟩ := cycloidArcParameterImage early
  let curve := fun s => (regularCycloidArc r s, (0 : ℝ))
  refine ⟨cycloidArcParameter T, positive, curve, (regularCycloidSmooth r).prodMk
    contDiff_const, ?_, ?_, ?_, ?_, ?_, cycloidArcParameter ∘ angle, ?_, ?_, ?_, ?_⟩
  · intro s _
    have derivative : HasDerivAt curve (cycloidArcVelocity r s, 0) s :=
      (regularCycloidDerivative r s).prodMk (hasDerivAt_const s (0 : ℝ))
    rw [derivative.deriv]
    intro zero
    apply regularCycloidNonzero radius s
    rw [(regularCycloidDerivative r s).deriv]
    exact congrArg Prod.fst zero
  · exact fun _ hu _ hv same => regularCycloidInjective radius early hu hv (congrArg Prod.fst same)
  · simp [curve, regularCycloidArc]
    rfl
  · exact Prod.ext ((cycloidArcAgreement r ⟨early.1.le, early.2.le⟩).trans endpoint) rfl
  · -- The angle parameter gives a C∞ formula on the same arc.
    refine ⟨T, early.1, fun t => (descentCycloid r t, (0 : ℝ)), ?_, ?_⟩
    · unfold descentCycloid
      fun_prop
    rw [← interval, image_image]
    exact image_congr (fun t ht =>
      Prod.ext (cycloidArcAgreement r ⟨ht.1, ht.2.trans early.2.le⟩).symm rfl)
  · have regular : Continuous cycloidArcParameter := by unfold cycloidArcParameter; fun_prop
    exact regular.comp_continuousOn continuous
  · exact fun _ hu _ hv earlier => cycloidArcParameterStrict.monotoneOn
      (range hu) (range hv) (increasing hu hv earlier)
  · rw [image_comp, covers, interval]
  · intro t ht
    exact Prod.ext ((trace t ht).trans (cycloidArcAgreement r (range ht)).symm) (planar t ht)

abbrev SmoothSpatialBrachistochrone := @exercise_10_6_5_g

end
end Zorich.MathematicalAnalysis2.Chapter10
