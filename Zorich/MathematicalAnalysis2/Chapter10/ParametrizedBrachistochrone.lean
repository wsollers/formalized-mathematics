import Zorich.MathematicalAnalysis2.Chapter10.FirstArchTrace
import Zorich.MathematicalAnalysis2.Chapter10.FirstArchTrack

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

variable {g r T a b z : ℝ} {p : descentTrack}

-- PDF 112:53–113:5. The first arch from (10.92) minimizes
-- against arbitrary parametrized competitors, including ones
-- that pass their deepest point before the prescribed endpoint.
theorem firstArchMinimizes (gravity : 0 < g) (radius : 0 < r)
    (early : T ∈ Ioo 0 (2 * π)) :
    let family := descendingTracks g 0 T (0,0) (descentCycloid r T)
    descentCycloid r ∈ family ∧
    IsMinOn (descentTrackTime g 0 T) family (descentCycloid r) := by
  intro family
  obtain ⟨path, time⟩ := firstArchTrack gravity radius early
  refine ⟨⟨path, by simp [descentCycloid], rfl⟩, ?_⟩
  intro q member
  obtain ⟨regular, origin, finish⟩ := member
  have half : T / 2 ∈ Ioo 0 π := ⟨by linarith [early.1], by linarith [early.2]⟩
  have lower := noEarlierArrival gravity radius regular origin early.1.le half
    (by rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact finish.symm)
  rw [descentPhase, le_div_iff₀ (by positivity : 0 < 2 * √(r / g))] at lower
  change descentTrackTime g 0 T (descentCycloid r) ≤ descentTrackTime g 0 T q
  rw [time]
  linarith

-- For any initial arc ending at a point on this first arch,
-- part (c) supplies the reverse time inequality. Its equality
-- case determines all points of the initial arc, with one scale.
theorem minimizingInitialTrace (gravity : 0 < g)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (minimum : IsMinOn (descentTrackTime g a b) (descendingTracks g a b (p a) (p b)) p)
    (member : z ∈ Icc a b) (radius : 0 < r) (early : T ∈ Ioo 0 (2 * π))
    (finish : descentCycloid r T = p z) :
    let parameter := fun t => 2 * descentPhase g r a p t
    ContinuousOn parameter (Icc a z) ∧ MonotoneOn parameter (Icc a z) ∧
    parameter '' Icc a z = Icc 0 T ∧
    ∀ t ∈ Icc a z, p t = descentCycloid r (parameter t) := by
  intro parameter
  have arc := (path.split member).1
  have half : T / 2 ∈ Ioo 0 π := ⟨by linarith [early.1], by linarith [early.2]⟩
  have lower := noEarlierArrival gravity radius arc origin member.1 half
    (by rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact finish)
  have upper := initialPhaseBound gravity path origin minimum member radius early finish
  have equal := le_antisymm upper lower
  have last : 2 * descentPhase g r a p z = T := by rw [equal]; ring
  have terminal : descentCycloid r (2 * descentPhase g r a p z) = p z := by
    rwa [last]
  have continuous : ContinuousOn parameter (Icc a z) :=
    continuousOn_const.mul (phaseContinuous arc member.1 r)
  have increasing : MonotoneOn parameter (Icc a z) := fun _ hx _ hy ordered =>
    mul_le_mul_of_nonneg_left (phaseMonotone arc r hx hy ordered) (by norm_num)
  have start : parameter a = 0 := by simp [parameter, phaseStart]
  refine ⟨continuous, increasing, ?_, fun _ ht =>
    firstArchTrace gravity radius arc origin (equal.symm ▸ half) terminal ht⟩
  rw [continuous.image_Icc_of_monotoneOn member.1 increasing, start, show parameter z = T from last]

-- PDF 112:53–113:5. Supplied solution of §10.6.4 Problem 5(d).
-- In the coordinates of Example 3 both endpoint coordinates
-- are positive. No assumption of monotonicity of x is made.
theorem exercise_10_6_5_d (gravity : 0 < g) (ordered : a < b)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (down : 0 < (p b).1) (across : 0 < (p b).2)
    (minimum : IsMinOn (descentTrackTime g a b) (descendingTracks g a b (p a) (p b)) p) :
    ∃ r : ℝ, 0 < r ∧ ∃ T ∈ Ioo 0 (2 * π),
      let parameter := fun t => 2 * descentPhase g r a p t
      ContinuousOn parameter (Icc a b) ∧ MonotoneOn parameter (Icc a b) ∧
      parameter '' Icc a b = Icc 0 T ∧
      ∀ t ∈ Icc a b, p t =
        (r * (1 - cos (parameter t)), r * (parameter t - sin (parameter t))) := by
  obtain ⟨T, early, r, radius, finish⟩ := firstArchCandidate down across
  exact ⟨r, radius, T, early, minimizingInitialTrace gravity path origin minimum
    (right_mem_Icc.mpr ordered.le) radius early finish⟩

abbrev BrachistochroneWithoutGraphAssumption := @exercise_10_6_5_d

end
end Zorich.MathematicalAnalysis2.Chapter10
