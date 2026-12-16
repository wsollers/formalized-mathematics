import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real intervalIntegral MeasureTheory

def exercise_9_28_tent (r x : ℝ) := max 0 (min x (2*r-x))
noncomputable abbrev TriangularPulse := @exercise_9_28_tent
local notation "T" => exercise_9_28_tent

def exercise_9_28_map (p : ℝ × ℝ) := T (√p.2) p.1 - T (√(-p.2)) p.1
noncomputable abbrev OddPulse := @exercise_9_28_map
local notation "F" => exercise_9_28_map

theorem helper_zero_tent (r x : ℝ) (h : x ≤ 0 ∨ 2*r ≤ x) : T r x = 0 := by
  apply max_eq_left
  rcases h with h|h
  · exact (min_le_left _ _).trans h
  exact (min_le_right _ _).trans (sub_nonpos.mpr h)
noncomputable abbrev PulseSupport := @helper_zero_tent

theorem exercise_9_28_pieces {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    F (x,t) = (if x < 0 then 0 else if x ≤ √t then x else
      if x ≤ 2*√t then -x+2*√t else 0) ∧ F (x,-t) = -F (x,t) := by
  simp only [exercise_9_28_map,neg_neg,neg_sub]
  rw [sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht),helper_zero_tent 0 x (by
    rw [mul_zero]; exact le_total _ _),sub_zero]
  refine ⟨?_,by simp⟩
  split_ifs with h k l
  · exact helper_zero_tent _ _ (.inl h.le)
  · rw [exercise_9_28_tent,min_eq_left (by linarith),max_eq_right (by linarith)]
  · rw [exercise_9_28_tent,min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  exact helper_zero_tent _ _ (.inr (le_of_not_ge l))
noncomputable abbrev PulseBranches := @exercise_9_28_pieces

theorem exercise_9_28_continuous : Continuous F := by
  unfold exercise_9_28_map exercise_9_28_tent
  fun_prop
noncomputable abbrev MovingPulseContinuity := @exercise_9_28_continuous

theorem exercise_9_28_partial (x : ℝ) : HasDerivAt (fun t => F (x,t)) 0 0 := by
  apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
  by_cases h : x ≤ 0
  · exact Eventually.of_forall fun t => by
      simp [exercise_9_28_map,helper_zero_tent _ x (.inl h)]
  have C : Continuous (fun t : ℝ => 2*√|t|) := by fun_prop
  filter_upwards [(C.tendsto 0).eventually (gt_mem_nhds (show 2*√|(0:ℝ)| < x by
    simpa using lt_of_not_ge h))] with t ht
  simp only [exercise_9_28_map]
  rw [helper_zero_tent _ _ (.inr (by linarith [sqrt_le_sqrt (le_abs_self t)])),
    helper_zero_tent _ _ (.inr (by linarith [sqrt_le_sqrt (neg_le_abs t)])),sub_self]
noncomputable abbrev PulseZeroPartial := @exercise_9_28_partial

theorem exercise_9_28_area {r : ℝ} (hr : 0 ≤ r) (h : 2*r ≤ 1) :
    (∫ x in (-1:ℝ)..1, T r x) = r^2 := by
  have C : Continuous (T r) := by unfold exercise_9_28_tent; fun_prop
  have I (a b : ℝ) := C.intervalIntegrable a b (μ := volume)
  have z : (∫ x in (-1:ℝ)..0, T r x) = 0 := by
    rw [integral_congr (g := fun _ => 0) (by
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
      exact fun x hx => helper_zero_tent _ _ (.inl hx.2))]
    simp
  have w : (∫ x in 2*r..1, T r x) = 0 := by
    rw [integral_congr (g := fun _ => 0) (by
      rw [uIcc_of_le h]
      exact fun x hx => helper_zero_tent _ _ (.inr hx.1))]
    simp
  have a : (∫ x in 0..r, T r x) = (∫ x in 0..r, x) := by
    apply integral_congr
    rw [uIcc_of_le hr]
    intro x hx
    exact (congrArg (max 0) (min_eq_left (by linarith [hx.2] : x ≤ 2*r-x))).trans
      (max_eq_right hx.1)
  have b : (∫ x in r..2*r, T r x) = (∫ x in r..2*r, 2*r-x) := by
    apply integral_congr
    rw [uIcc_of_le (by linarith : r ≤ 2*r)]
    intro x hx
    exact (congrArg (max 0) (min_eq_right (by linarith [hx.1] : 2*r-x ≤ x))).trans
      (max_eq_right (by linarith [hx.2]))
  rw [← integral_add_adjacent_intervals (I _ 0) (I _ _), z,
    ← integral_add_adjacent_intervals (I _ r) (I _ _), a,
    ← integral_add_adjacent_intervals (I _ (2*r)) (I _ _), b,w,
    integral_sub (f := fun _ => 2*r) (g := fun x => x) (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,integral_id,smul_eq_mul]
  ring
noncomputable abbrev TentArea := @exercise_9_28_area

theorem exercise_9_28_integral {t : ℝ} (ht : |t| < 1/4) :
    (∫ x in (-1:ℝ)..1, F (x,t)) = t := by
  have H (s : ℝ) (hs : s ≤ 1/4) : (∫ x in (-1:ℝ)..1, T (√s) x) = max s 0 := by
    have b : 2*√s ≤ 1 := by
      have L := sqrt_le_sqrt hs
      rw [Real.sqrt_div (by norm_num),Real.sqrt_one,show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]] at L
      linarith
    rw [exercise_9_28_area (sqrt_nonneg _) b]
    rcases le_total s 0 with e|e
    · simp [max_eq_right e,sqrt_eq_zero_of_nonpos e]
    rw [sq_sqrt e,max_eq_left e]
  have C (s : ℝ) : Continuous (T (√s)) := by unfold exercise_9_28_tent; fun_prop
  simp only [exercise_9_28_map]
  rw [integral_sub ((C t).intervalIntegrable _ _) ((C (-t)).intervalIntegrable _ _),
    H t ((le_abs_self t).trans ht.le),H (-t) ((neg_le_abs t).trans ht.le)]
  grind
noncomputable abbrev PulseIntegral := @exercise_9_28_integral

theorem exercise_9_28 :
    let f := fun t => ∫ x in (-1:ℝ)..1, F (x,t)
    HasDerivAt f 1 0 ∧ deriv f 0 ≠ ∫ x in (-1:ℝ)..1, deriv (fun t => F (x,t)) 0 := by
  intro f
  have d : HasDerivAt f 1 0 := by
    apply (hasDerivAt_id' _).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/4)] with t ht
    exact exercise_9_28_integral (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  exact ⟨d, by simp [d.deriv,fun x => (exercise_9_28_partial x).deriv]⟩
noncomputable abbrev MovingTriangle := @exercise_9_28

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
