import Abbott.UnderstandingAnalysis.Chapter07.Jumps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

noncomputable def introStep (x : ℝ) : ℝ := if x < 1 then 1 else 2

theorem theorem_P225L014 : (¬ ∃ F : ℝ → ℝ, ∀ z ∈ Icc (0:ℝ) 2, HasDerivWithinAt F (introStep z) (Icc 0 2) z) ∧
    HasRiemannIntegral introStep 0 2 3 := by
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨z,_,hz⟩ := Chapter05.theorem_5_2_7 (by norm_num : (0:ℝ) ≤ 2) h
      (L := 3/2) (Or.inl (by norm_num [introStep]))
    unfold introStep at hz; split at hz <;> norm_num at hz
  have m : Monotone introStep := by
    intro x y h; unfold introStep; split <;> split <;> linarith
  apply (riemannIntegral_iff (exercise_7_2_7 (by norm_num) (m.monotoneOn _))).mpr
  have l : (∫ z in (0:ℝ)..1, introStep z) = ∫ _z in (0:ℝ)..1, (1:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun z hz => if_pos hz.2)
  have r : (∫ z in (1:ℝ)..2, introStep z) = ∫ _z in (1:ℝ)..2, (2:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun z hz => if_neg hz.1.not_gt)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1:ℝ)) m.intervalIntegrable m.intervalIntegrable,l,r]
  norm_num
abbrev StepWithoutPrimitive := @theorem_P225L014

theorem exercise_7_5_1_a : (∀ x : ℝ, (∫ z in (-1:ℝ)..x, |z|) = if x ≤ 0 then (1-x^2)/2 else (1+x^2)/2) ∧
    Continuous (fun x => ∫ z in (-1:ℝ)..x, |z|) ∧
    ∀ x : ℝ, HasDerivAt (fun y => ∫ z in (-1:ℝ)..y, |z|) |x| x := by
  have h : Continuous (fun z : ℝ => |z|) := continuous_abs
  have d (x : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable (-1) x) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine ⟨?_,continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt),d⟩
  have l (x : ℝ) (k : x ≤ 0) : (∫ z in (-1:ℝ)..x, |z|) = (1-x^2)/2 := by
    have e : (∫ z in (-1:ℝ)..x, |z|) = ∫ z in (-1:ℝ)..x, -z :=
      intervalIntegral.integral_congr_uIoo fun z hz => abs_of_neg (hz.2.trans_le (max_le (by norm_num) k))
    rw [e,intervalIntegral.integral_neg,integral_id]; ring
  intro x; split
  · exact l _ ‹_›
  rename_i k
  have e : (∫ z in (0:ℝ)..x, |z|) = ∫ z in (0:ℝ)..x, z :=
    intervalIntegral.integral_congr_Ioo_of_le (le_of_not_ge k) fun z hz => abs_of_pos hz.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (-1) 0)
    (h.intervalIntegrable 0 x), l 0 le_rfl,e,integral_id]; ring
abbrev AbsolutePrimitive := @exercise_7_5_1_a

theorem exercise_7_5_1_b_slope (k : x ≠ 0) : HasDerivAt (fun y => ∫ z in (-1:ℝ)..y, jumpStep z) (jumpStep x) x := by
  apply intervalIntegral.integral_hasDerivAt_right stepMono.intervalIntegrable
    stepMono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  rcases lt_or_gt_of_ne k with h|h
  · exact continuousAt_const.congr (show (fun _ => (1:ℝ)) =ᶠ[𝓝 x] jumpStep from
      (gt_mem_nhds h).mono fun z hz => (if_pos hz).symm)
  · exact continuousAt_const.congr (show (fun _ => (2:ℝ)) =ᶠ[𝓝 x] jumpStep from
      (lt_mem_nhds h).mono fun z hz => (if_neg (not_lt.mpr (le_of_lt hz))).symm)
abbrev StepSlope := @exercise_7_5_1_b_slope

end Abbott.UnderstandingAnalysis.Chapter07
