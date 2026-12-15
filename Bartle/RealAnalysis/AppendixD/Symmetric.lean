import Bartle.RealAnalysis.AppendixD.Trapezoid

namespace Bartle.RealAnalysis.AppendixD
noncomputable section
open Chapter06 Chapter07 Set

variable {a b c r t : ℝ} {f g : ℝ → ℝ} {D : Jet}

abbrev Fits (a b c r : ℝ) := a ≤ c - r ∧ c + r ≤ b

theorem smallerRadius (U : Fits a b c r) (i : t ∈ Icc 0 r) :
    Icc (c - t) (c + t) ⊆ Icc a b :=
  Icc_subset_Icc (by linarith [U.1, i.2]) (by linarith [U.2, i.2])

theorem paired (d : Relative f g (Icc a b)) (p : 0 ≤ r) (U : Fits a b c r) :
    Relative (fun x => f (c + x)) (fun x => g (c + x)) (Icc 0 r) ∧
    Relative (fun x => f (c - x)) (fun x => -g (c - x)) (Icc 0 r) := by
  refine ⟨movingRight d (by linarith [U.1]) U.2, ?_⟩
  have M : MapsTo (fun x => c - x) (Icc 0 r) (Icc a b) :=
    fun x i => ⟨by linarith [U.1, i.2], by linarith [U.2, i.1]⟩
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 r)
  exact (theorem_6_1_6 M (X.const_sub c) (d _ (M i))).congr_deriv (by ring)

abbrev halfCenter (a b : ℝ) (n i : ℕ) := a + (i + 1/2 : ℝ) * pitch a b n

theorem p364_l03 (a b : ℝ) (n i : ℕ) :
    halfCenter a b n i - pitch a b n / 2 = node a b n i ∧
    halfCenter a b n i + pitch a b n / 2 = node a b n (i+1) := by
  unfold halfCenter node
  push_cast
  constructor <;> ring

abbrev p364_l08 (f : ℝ → ℝ) (c t : ℝ) := J f (c - t) (c + t) - 2 * f c * t

theorem p364_l11 (l : a < b) (R₀ : R f a b) (U : Fits a b c r) (i : t ∈ Icc 0 r) :
    p364_l08 f c 0 = 0 ∧
    p364_l08 f c t = J f c (c + t) - J f c (c - t) - 2 * f c * t := by
  have S := smallerRadius U i
  have u : c - t ∈ Icc a b := S (left_mem_Icc.mpr (by linarith [i.1]))
  have v : c + t ∈ Icc a b := S (right_mem_Icc.mpr (by linarith [i.1]))
  have w : c ∈ Icc a b := S ⟨by linarith [i.1], by linarith [i.1]⟩
  refine ⟨by simp [p364_l08, J], ?_⟩
  rw [p364_l08, exercise_7_3_6 l R₀ u v, exercise_7_3_6 l R₀ w v, exercise_7_3_6 l R₀ w u]
  ring

theorem symmetricArea (l : a < b) (C : ContinuousOn f (Icc a b)) (p : 0 ≤ r)
    (U : Fits a b c r) :
    Relative (fun x => J f (c - x) (c + x)) (fun x => f (c + x) + f (c - x)) (Icc 0 r) := by
  have w : c ∈ Icc a b := ⟨by linarith [U.1], by linarith [U.2]⟩
  have R₀ := theorem_7_2_6 l C
  have F : Relative (J f c) f (Icc a b) := by
    intro x i
    exact ((theorem_7_3_6 l C x i).sub_const (J f a c)).congr_of_mem
      (fun y j => exercise_7_3_6 l R₀ w j) i
  obtain ⟨A, B⟩ := paired F p U
  intro x i
  have T := (A x i).sub (B x i)
  refine (T.congr_of_mem (f₁ := fun y => J f (c - y) (c + y)) (fun y j => ?_) i).congr_deriv ?_
  · have H := (p364_l11 l R₀ U j).2
    unfold p364_l08 at H
    exact sub_left_inj.mp H
  ring

abbrev midSlope (f : ℝ → ℝ) (c t : ℝ) := f (c + t) + f (c - t) - 2 * f c
abbrev midCurve (D : Jet) (c t : ℝ) := D 1 (c + t) - D 1 (c - t)

theorem p364_l19 (l : a < b) (C : ContinuousOn f (Icc a b)) (p : 0 ≤ r) (U : Fits a b c r) :
    Relative (p364_l08 f c) (midSlope f c) (Icc 0 r) := by
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 r)
  exact ((symmetricArea l C p U x i).sub (X.const_mul (2 * f c))).congr_deriv
    (by unfold midSlope; ring)

theorem p364_l21 (S : Smooth D 2 a b) (p : 0 ≤ r) (U : Fits a b c r) :
    midSlope (D 0) c 0 = 0 ∧ Relative (midSlope (D 0) c) (midCurve D c) (Icc 0 r) := by
  obtain ⟨A, B⟩ := paired (S.1 0 (by decide)) p U
  refine ⟨by simp only [midSlope, add_zero, sub_zero]; ring, ?_⟩
  intro x i
  exact (((A x i).add (B x i)).sub_const (2 * D 0 c)).congr_deriv
    (by unfold midCurve; ring)

theorem p364_l25_counterexample :
    Smooth squareJet 2 0 2 ∧ halfCenter 0 2 1 0 = 1 ∧ Fits 0 2 1 (pitch 0 2 1 / 2) ∧
    (0 : ℝ) ∈ Icc 0 (pitch 0 2 1 / 2) ∧ midCurve squareJet 1 0 = 0 ∧
    ¬ ∃ y ∈ Icc (0 : ℝ) 2, |1 - y| < 0 ∧ midCurve squareJet 1 0 = 2 * 0 * squareJet 2 y := by
  refine ⟨squareSmooth _ _, by norm_num [halfCenter, pitch], by norm_num [Fits, pitch],
    by norm_num [pitch], by simp [midCurve], ?_⟩
  rintro ⟨y, _, h, _⟩
  exact (abs_nonneg _).not_gt h

-- The positive-radius case gives a strict interior point. This version
-- also supplies the closed-distance witness needed for the Simpson pair.
theorem p364_l25_corrected (d : Relative f g (Icc a b)) (U : Fits a b c r) (i : t ∈ Icc 0 r) :
    ∃ y ∈ Icc a b, |c - y| ≤ t ∧ (0 < t → |c - y| < t) ∧
      f (c + t) - f (c - t) = 2 * t * g y := by
  have S := smallerRadius U i
  rcases i.1.eq_or_lt with e | p
  · subst t
    exact ⟨c, S (by simp), by simp⟩
  obtain ⟨y, j, E⟩ := theorem_6_2_4 (show c - t < c + t by linarith)
    ((relativeContinuous d).mono S) (D := g)
    (fun x u => ((d x (S (Ioo_subset_Icc_self u))).mono S).hasDerivAt
      (Icc_mem_nhds u.1 u.2))
  have H : |c - y| < t := abs_lt.mpr ⟨by linarith [j.2], by linarith [j.1]⟩
  exact ⟨y, S (Ioo_subset_Icc_self j), H.le, fun _ => H, by rw [E]; ring⟩

abbrev HalfOffsetEndpoints := @p364_l03
abbrev GrowingMidpointDefect := @p364_l08
abbrev MidpointSplitAtCenter := @p364_l11
abbrev GrowingMidpointFirstDerivative := @p364_l19
abbrev GrowingMidpointSecondDerivative := @p364_l21
abbrev EmptyStrictRadius := @p364_l25_counterexample
abbrev SymmetricMeanValueIncludingZero := @p364_l25_corrected

end
end Bartle.RealAnalysis.AppendixD
