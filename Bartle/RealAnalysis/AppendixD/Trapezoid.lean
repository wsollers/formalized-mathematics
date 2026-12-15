import Bartle.RealAnalysis.AppendixD.Comparison

namespace Bartle.RealAnalysis.AppendixD
noncomputable section
open Chapter06 Chapter07 Set

variable {a b u h t L K : ℝ} {D : Jet} {f : ℝ → ℝ} {n : ℕ}

abbrev p363_l18 (f : ℝ → ℝ) (u t : ℝ) := trapezoidal_error f 1 u (u + t)

theorem p363_l21 (f : ℝ → ℝ) (u t : ℝ) :
    p363_l18 f u t = t / 2 * (f u + f (u + t)) - J f u (u + t) := by
  simp only [p363_l18, trapezoidal_error, trapezoidal_integral_one, add_sub_cancel_left, J]

abbrev trapSlope (D : Jet) (u t : ℝ) :=
  (D 0 u - D 0 (u + t)) / 2 + t / 2 * D 1 (u + t)
abbrev trapCurvature (D : Jet) (u t : ℝ) := t / 2 * D 2 (u + t)

theorem p363_l25 (S : Smooth D 2 a b) (p : 0 < h) (U : a ≤ u) (V : u + h ≤ b) :
    p363_l18 (D 0) u 0 = 0 ∧ Relative (p363_l18 (D 0) u) (trapSlope D u) (Icc 0 h) := by
  refine ⟨by simp [p363_l21, J], ?_⟩
  have A := movingRight (S.1 0 (by decide)) U V
  have F := theorem_7_3_6 (show u < u + h by linarith)
    ((smoothZero S).mono (Icc_subset_Icc U V))
  have B := movingRight F (le_refl u) (le_refl (u + h))
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 h)
  have T := ((X.div_const 2).mul ((A x i).const_add (D 0 u))).sub (B x i)
  refine (T.congr_of_mem (f₁ := p363_l18 (D 0) u) (fun y _ => p363_l21 _ _ y) i).congr_deriv ?_
  simp only [trapSlope, Pi.add_apply, Pi.mul_apply]
  ring

theorem p363_l28 (S : Smooth D 2 a b) (U : a ≤ u) (V : u + h ≤ b) :
    trapSlope D u 0 = 0 ∧ Relative (trapSlope D u) (trapCurvature D u) (Icc 0 h) := by
  refine ⟨by simp [trapSlope], ?_⟩
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 h)
  have A := movingRight (S.1 0 (by decide)) U V x i
  have B := movingRight (S.1 1 (by decide)) U V x i
  refine (((A.const_sub (D 0 u)).div_const 2).add ((X.div_const 2).mul B)).congr_deriv ?_
  unfold trapCurvature
  ring

theorem p363_l35 (B : Band L K (D 2) a b) (U : a ≤ u) (V : u + h ≤ b) (i : t ∈ Icc 0 h) :
    Encloses L K (trapCurvature D u t) (1/2 * t) := by
  have v := B (u + t) ⟨by linarith [i.1], by linarith [i.2]⟩
  rw [trapCurvature, show t / 2 = 1/2 * t by ring, mul_comm (1/2 * t)]
  have p : 0 ≤ 1/2 * t := mul_nonneg (by norm_num) i.1
  exact ⟨mul_le_mul_of_nonneg_right v.1 p, mul_le_mul_of_nonneg_right v.2 p⟩

theorem p363_l36 (S : Smooth D 2 a b) (B : Band L K (D 2) a b)
    (U : a ≤ u) (V : u + h ≤ b) (i : t ∈ Icc 0 h) :
    Encloses L K (trapSlope D u t) (t^2 / 4) := by
  obtain ⟨z, d⟩ := p363_l28 S U V
  have C : ContinuousOn (trapCurvature D u) (Icc 0 h) := by
    have T := S.2.comp (show ContinuousOn (fun x => u + x) (Icc 0 h) by fun_prop)
      (show MapsTo (fun x => u + x) (Icc 0 h) (Icc a b) from
        fun x j => ⟨by linarith [j.1], by linarith [j.2]⟩)
    exact (continuousOn_id.div_const 2).mul T
  have H := integrateBand (L := L) (K := K) (m := 1) (q := 1/2) d C z
    (fun x j => by rw [pow_one]; exact p363_l35 B U V j) i
  convert H using 1 <;> norm_num <;> ring

theorem p363_l39 (S : Smooth D 2 a b) (B : Band L K (D 2) a b)
    (p : 0 < h) (U : a ≤ u) (V : u + h ≤ b) :
    Encloses L K (p363_l18 (D 0) u h) (h^3 / 12) := by
  obtain ⟨z, d⟩ := p363_l25 S p U V
  have C := relativeContinuous (p363_l28 S U V).2
  have H := integrateBand (L := L) (K := K) (m := 2) (q := 1/4) d C z (fun x j => by
    rw [show (1:ℝ)/4 * x^2 = x^2/4 by ring]
    exact p363_l36 S B U V j) (right_mem_Icc.mpr p.le)
  convert H using 1 <;> norm_num <;> ring

theorem p363_l43_corrected (l : a < b) (p : 0 < n) (r : R f a b) :
    (∑ i ∈ Finset.range n, p363_l18 f (node a b n i) (pitch a b n)) =
      trap f a b n - J f a b := by
  have e : a + n * pitch a b n = b := finalNode a b p
  have H := sum_trapezoidal_error_adjacent_intervals (a := a) (f := f) (h := pitch a b n) p
    (by rw [e]; exact ii l r)
  rw [e] at H
  refine Eq.trans (Finset.sum_congr rfl ?_) H
  intro i _
  rw [p363_l18, node, show a + i * pitch a b n + pitch a b n =
    a + (i + 1 : ℝ) * pitch a b n by ring]

abbrev squareJet : Jet
  | 0 => fun x => x^2
  | 1 => fun x => 2*x
  | _ => fun _ => 2

theorem squareSmooth (a b : ℝ) : Smooth squareJet 2 a b := by
  refine ⟨fun k j x _ => ?_, continuousOn_const⟩
  apply HasDerivAt.hasDerivWithinAt
  interval_cases k
  · exact p170_l55 x
  simpa [squareJet] using (hasDerivAt_id' x).const_mul 2

theorem p363_l43_counterexample :
    Smooth squareJet 2 0 2 ∧ (1 : ℕ) ∈ Finset.Icc 1 2 ∧
    (∑ i ∈ Finset.range 2, p363_l18 (squareJet 0) (node 0 2 2 i) (pitch 0 2 2)) ≠
      trap (squareJet 0) 0 2 1 - J (squareJet 0) 0 2 := by
  have l : (0 : ℝ) < 2 := by norm_num
  refine ⟨squareSmooth _ _, by decide, ?_⟩
  rw [p363_l43_corrected l (by decide : 0 < 2) (theorem_7_2_6 l (smoothZero (squareSmooth 0 2)))]
  intro e
  have h := sub_left_inj.mp e
  norm_num [trap, trapezoidal_integral, squareJet, Finset.sum_range_succ] at h

theorem p363_l46 (l : a < b) (p : 0 < n) (S : Smooth D 2 a b) (B : Band L K (D 2) a b) :
    Encloses L K (trap (D 0) a b n - J (D 0) a b) (n * (pitch a b n ^ 3 / 12)) := by
  rw [← p363_l43_corrected l p (theorem_7_2_6 l (smoothZero S))]
  apply sumBand
  intro i j
  obtain ⟨u, _, v⟩ := grid l p j
  apply p363_l39 S B (pitchPositive l p) u
  linarith [nodeWidth a b n i]

theorem p363_l50 (l : a < b) (p : 0 < n) (S : Smooth D 2 a b) :
    Encloses (lowerTrace (D 2) a b) (upperTrace (D 2) a b)
      (trap (D 0) a b n - J (D 0) a b) ((b-a) * pitch a b n ^ 2 / 12) ∧
    ∃ c ∈ Icc a b, trap (D 0) a b n - J (D 0) a b = (b-a) * pitch a b n ^ 2 / 12 * D 2 c := by
  have q : 0 < (b-a) * pitch a b n ^ 2 / 12 := by
    have := sub_pos.mpr l
    have := pitchPositive l p
    positivity
  apply extremalWitness l S.2 q
  intro L K B
  rw [show (b-a) * pitch a b n ^ 2 / 12 = n * (pitch a b n ^ 3 / 12) from calc
    _ = (n * pitch a b n) * pitch a b n ^ 2 / 12 := by rw [pitchLength a b p]
    _ = _ := by ring]
  exact p363_l46 l p S B

abbrev GrowingTrapezoid := @p363_l18
abbrev TrapezoidDefectFormula := @p363_l21
abbrev GrowingTrapezoidFirstDerivative := @p363_l25
abbrev GrowingTrapezoidSecondDerivative := @p363_l28
abbrev TrapezoidCurvatureBand := @p363_l35
abbrev TrapezoidSlopeBand := @p363_l36
abbrev TrapezoidPanelBand := @p363_l39
abbrev FreeTrapezoidIndexFailure := @p363_l43_counterexample
abbrev TrapezoidDefectsSum := @p363_l43_corrected
abbrev TrapezoidCubicTotal := @p363_l46
abbrev TrapezoidExtremaAndWitness := @p363_l50

end
end Bartle.RealAnalysis.AppendixD
