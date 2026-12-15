import Bartle.RealAnalysis.AppendixD.Symmetric

namespace Bartle.RealAnalysis.AppendixD
noncomputable section
open Chapter06 Chapter07 Set

variable {a b c r t h L K : ℝ} {D : Jet} {f : ℝ → ℝ} {n : ℕ}

theorem p364_l27 (S : Smooth D 2 a b) (B : Band L K (D 2) a b)
    (U : Fits a b c r) (i : t ∈ Icc 0 r) :
    Encloses L K (midCurve D c t) (2 * t) := by
  obtain ⟨y, j, _, _, E⟩ := p364_l25_corrected (S.1 1 (by decide)) U i
  rw [midCurve, E, mul_comm (2 * t)]
  have p : 0 ≤ 2 * t := mul_nonneg (by norm_num) i.1
  exact ⟨mul_le_mul_of_nonneg_right (B y j).1 p, mul_le_mul_of_nonneg_right (B y j).2 p⟩

theorem p364_l29 (l : a < b) (S : Smooth D 2 a b) (B : Band L K (D 2) a b)
    (U : Fits a b c r) (i : t ∈ Icc 0 r) :
    Encloses L K (p364_l08 (D 0) c t) (t^3 / 3) := by
  have p := i.1.trans i.2
  have C := smoothZero S
  obtain ⟨z, d⟩ := p364_l21 S p U
  obtain ⟨A, E⟩ := paired (S.1 1 (by decide)) p U
  have W : ContinuousOn (midCurve D c) (Icc 0 r) :=
    (relativeContinuous A).sub (relativeContinuous E)
  have H (x) (j : x ∈ Icc 0 r) : Encloses L K (midSlope (D 0) c x) (1 * x^2) := by
    have M := integrateBand (L := L) (K := K) (m := 1) (q := 2) d W z
      (fun y k => by rw [pow_one]; exact p364_l27 S B U k) j
    convert M using 1 <;> norm_num <;> ring
  have Z := (p364_l11 l (theorem_7_2_6 l C) U i).1
  have T := integrateBand (m := 2) (q := 1) (p364_l19 l C p U) (relativeContinuous d) Z H i
  convert T using 1 <;> norm_num <;> ring

theorem p364_l33 (l : a < b) (S : Smooth D 2 a b) (B : Band L K (D 2) a b)
    (p : 0 < h) (U : Fits a b c (h/2)) :
    Encloses L K (p364_l08 (D 0) c (h/2)) (h^3 / 24) := by
  have H := p364_l29 l S B U (right_mem_Icc.mpr (half_pos p).le)
  convert H using 1 <;> ring

theorem p364_l38 (l : a < b) (p : 0 < n) (R₀ : R f a b) :
    (∑ i ∈ Finset.range n, p364_l08 f (halfCenter a b n i) (pitch a b n / 2)) =
      J f a b - midpointRule f a b n := by
  rw [← gridIntegral l p R₀, combine, midpointRule, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨u, v⟩ := p364_l03 a b n i
  rw [p364_l08, u, v]
  unfold halfCenter
  ring

theorem p364_l43 (l : a < b) (p : 0 < n) (S : Smooth D 2 a b) (B : Band L K (D 2) a b) :
    Encloses L K (J (D 0) a b - midpointRule (D 0) a b n) (n * (pitch a b n ^ 3 / 24)) := by
  rw [← p364_l38 l p (theorem_7_2_6 l (smoothZero S))]
  apply sumBand
  intro i j
  obtain ⟨u, _, v⟩ := grid l p j
  obtain ⟨x, y⟩ := p364_l03 a b n i
  apply p364_l33 l S B (pitchPositive l p)
  rw [Fits, x, y]
  exact ⟨u, v⟩

theorem p364_l45 (l : a < b) (p : 0 < n) (S : Smooth D 2 a b) :
    Encloses (lowerTrace (D 2) a b) (upperTrace (D 2) a b)
      (J (D 0) a b - midpointRule (D 0) a b n) ((b-a) * pitch a b n ^ 2 / 24) ∧
    ∃ y ∈ Icc a b, J (D 0) a b - midpointRule (D 0) a b n = (b-a) * pitch a b n ^ 2 / 24 * D 2 y := by
  have q : 0 < (b-a) * pitch a b n ^ 2 / 24 := by
    have := sub_pos.mpr l
    have := pitchPositive l p
    positivity
  apply extremalWitness l S.2 q
  intro L K B
  rw [show (b-a) * pitch a b n ^ 2 / 24 = n * (pitch a b n ^ 3 / 24) from calc
    _ = (n * pitch a b n) * pitch a b n ^ 2 / 24 := by rw [pitchLength a b p]
    _ = _ := by ring]
  exact p364_l43 l p S B

abbrev MidpointCurvatureBand := @p364_l27
abbrev MidpointVariableRadiusBand := @p364_l29
abbrev MidpointPanelBand := @p364_l33
abbrev MidpointDefectsSum := @p364_l38
abbrev MidpointCubicTotal := @p364_l43
abbrev MidpointExtremaAndWitness := @p364_l45

end
end Bartle.RealAnalysis.AppendixD
