import Bartle.RealAnalysis.AppendixD.Symmetric

namespace Bartle.RealAnalysis.AppendixD
noncomputable section
open Chapter06 Chapter07 Set

variable {a b c h t L K : ℝ} {D : Jet} {f : ℝ → ℝ} {n : ℕ}

abbrev oddCenter (a b : ℝ) (n k : ℕ) := node a b n (2*k+1)

theorem p364_l49 (a b : ℝ) (p : 0 < n) (e : Even n) (k : ℕ) :
    oddCenter a b n k - pitch a b n = node a b (n/2) k ∧
    oddCenter a b n k + pitch a b n = node a b (n/2) (k+1) := by
  have w : pitch a b (n/2) = 2 * pitch a b n := by
    obtain ⟨m, rfl⟩ := e
    have hm : 0 < m := by omega
    rw [show (m+m)/2 = m by omega]
    unfold pitch
    push_cast
    field_simp <;> ring
  unfold oddCenter node
  rw [w]
  push_cast
  constructor <;> ring

abbrev p364_l54 (f : ℝ → ℝ) (c t : ℝ) :=
  t / 3 * (f (c - t) + 4 * f c + f (c + t)) - J f (c - t) (c + t)

abbrev simSlope (D : Jet) (c t : ℝ) :=
  t / 3 * (-D 1 (c - t) + D 1 (c + t)) - 2/3 * (D 0 (c - t) - 2 * D 0 c + D 0 (c + t))
abbrev simCurve (D : Jet) (c t : ℝ) :=
  t / 3 * (D 2 (c - t) + D 2 (c + t)) - (-D 1 (c - t) + D 1 (c + t)) / 3
abbrev simThird (D : Jet) (c t : ℝ) := t / 3 * (D 3 (c + t) - D 3 (c - t))

theorem p364_l58 (l : a < b) (S : Smooth D 4 a b) (p : 0 ≤ h) (U : Fits a b c h) :
    p364_l54 (D 0) c 0 = 0 ∧ Relative (p364_l54 (D 0) c) (simSlope D c) (Icc 0 h) := by
  refine ⟨by simp [p364_l54, J], ?_⟩
  obtain ⟨A, B⟩ := paired (S.1 0 (by decide)) p U
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 h)
  have Y := ((B x i).add_const (4 * D 0 c)).add (A x i)
  have Z := symmetricArea l (smoothZero S) p U x i
  refine (((X.div_const 3).mul Y).sub Z).congr_deriv ?_
  simp only [simSlope, Pi.add_apply]
  ring

theorem p364_l60 (S : Smooth D 4 a b) (p : 0 ≤ h) (U : Fits a b c h) :
    simSlope D c 0 = 0 ∧ Relative (simSlope D c) (simCurve D c) (Icc 0 h) := by
  refine ⟨by simp only [simSlope, add_zero, sub_zero]; ring, ?_⟩
  obtain ⟨A, B⟩ := paired (S.1 0 (by decide)) p U
  obtain ⟨E, F⟩ := paired (S.1 1 (by decide)) p U
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 h)
  have Y := (F x i).neg.add (E x i)
  have Z := ((B x i).sub_const (2 * D 0 c)).add (A x i)
  refine (((X.div_const 3).mul Y).sub (Z.const_mul (2/3))).congr_deriv ?_
  simp only [simCurve, Pi.add_apply, Pi.neg_apply]
  ring

theorem p365_l01 (S : Smooth D 4 a b) (p : 0 ≤ h) (U : Fits a b c h) :
    simCurve D c 0 = 0 ∧ Relative (simCurve D c) (simThird D c) (Icc 0 h) := by
  refine ⟨by simp [simCurve], ?_⟩
  obtain ⟨A, B⟩ := paired (S.1 1 (by decide)) p U
  obtain ⟨E, F⟩ := paired (S.1 2 (by decide)) p U
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 h)
  have Y := (F x i).add (E x i)
  have Z := (B x i).neg.add (A x i)
  refine (((X.div_const 3).mul Y).sub (Z.div_const 3)).congr_deriv ?_
  simp only [simThird, Pi.add_apply]
  ring

theorem p365_l04 (S : Smooth D 4 a b) (U : Fits a b c h) (i : t ∈ Icc 0 h) :
    ∃ y ∈ Icc a b, |c - y| ≤ t ∧ simThird D c t = 2/3 * t^2 * D 4 y := by
  obtain ⟨y, j, w, _, E⟩ := p364_l25_corrected (S.1 3 (by decide)) U i
  refine ⟨y, j, w, ?_⟩
  rw [simThird, E]
  ring

theorem p365_l14 (S : Smooth D 4 a b) (B : Band L K (D 4) a b)
    (U : Fits a b c h) (i : t ∈ Icc 0 h) :
    Encloses L K (simThird D c t) (2/3 * t^2) := by
  obtain ⟨y, j, _, E⟩ := p365_l04 S U i
  rw [E, mul_comm (2/3 * t^2)]
  exact ⟨mul_le_mul_of_nonneg_right (B y j).1 (by positivity),
    mul_le_mul_of_nonneg_right (B y j).2 (by positivity)⟩

theorem p365_l16 (l : a < b) (S : Smooth D 4 a b) (B : Band L K (D 4) a b)
    (U : Fits a b c h) (i : t ∈ Icc 0 h) :
    Encloses L K (p364_l54 (D 0) c t) (t^5 / 90) := by
  have p := i.1.trans i.2
  obtain ⟨z₀, d₀⟩ := p364_l58 l S p U
  obtain ⟨z₁, d₁⟩ := p364_l60 S p U
  obtain ⟨z₂, d₂⟩ := p365_l01 S p U
  obtain ⟨A, E⟩ := paired (S.1 3 (by decide)) p U
  have C : ContinuousOn (simThird D c) (Icc 0 h) :=
    (continuousOn_id.div_const 3).mul ((relativeContinuous A).sub (relativeContinuous E))
  have H₂ (x) (j : x ∈ Icc 0 h) : Encloses L K (simCurve D c x) (2/9 * x^3) := by
    have T := integrateBand (m := 2) (q := 2/3) d₂ C z₂ (fun _ k => p365_l14 S B U k) j
    convert T using 1 <;> norm_num <;> ring
  have H₁ (x) (j : x ∈ Icc 0 h) : Encloses L K (simSlope D c x) (1/18 * x^4) := by
    have T := integrateBand (m := 3) (q := 2/9) d₁ (relativeContinuous d₂) z₁ H₂ j
    convert T using 1 <;> norm_num <;> ring
  have T := integrateBand (m := 4) (q := 1/18) d₀ (relativeContinuous d₁) z₀ H₁ i
  convert T using 1 <;> norm_num <;> ring

theorem p365_l23 (l : a < b) (S : Smooth D 4 a b) (B : Band L K (D 4) a b)
    (p : 0 < h) (U : Fits a b c h) :
    Encloses L K (p364_l54 (D 0) c h) (h^5 / 90) :=
  p365_l16 l S B U (right_mem_Icc.mpr p.le)

theorem pairCount (p : 0 < n) (e : Even n) : 0 < n / 2 := by
  obtain ⟨m, rfl⟩ := e
  omega

theorem p365_l36 (l : a < b) (p : 0 < n) (e : Even n) (R₀ : R f a b) :
    (∑ k ∈ Finset.range (n/2), p364_l54 f (oddCenter a b n k) (pitch a b n)) =
      simpson f a b n - J f a b := by
  rw [← gridIntegral l (pairCount p e) R₀, simpson, combine, combine, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨u, v⟩ := p364_l49 a b p e k
  rw [p364_l54, spanel, ← u, ← v]
  rw [show (oddCenter a b n k - pitch a b n + (oddCenter a b n k + pitch a b n)) / 2 =
    oddCenter a b n k by ring]
  ring

theorem p365_l43 (l : a < b) (p : 0 < n) (e : Even n) (S : Smooth D 4 a b)
    (B : Band L K (D 4) a b) :
    Encloses L K (simpson (D 0) a b n - J (D 0) a b)
      (((n/2 : ℕ) : ℝ) * (pitch a b n ^ 5 / 90)) := by
  rw [← p365_l36 l p e (theorem_7_2_6 l (smoothZero S))]
  apply sumBand
  intro k j
  obtain ⟨u, _, v⟩ := grid l (pairCount p e) j
  obtain ⟨x, y⟩ := p364_l49 a b p e k
  apply p365_l23 l S B (pitchPositive l p)
  rw [Fits, x, y]
  exact ⟨u, v⟩

theorem p365_l47 (l : a < b) (p : 0 < n) (e : Even n) (S : Smooth D 4 a b) :
    Encloses (lowerTrace (D 4) a b) (upperTrace (D 4) a b)
      (simpson (D 0) a b n - J (D 0) a b) ((b-a) * pitch a b n ^ 4 / 180) ∧
    ∃ c ∈ Icc a b, simpson (D 0) a b n - J (D 0) a b = (b-a) * pitch a b n ^ 4 / 180 * D 4 c := by
  have q : 0 < (b-a) * pitch a b n ^ 4 / 180 := by
    have := sub_pos.mpr l
    have := pitchPositive l p
    positivity
  apply extremalWitness l S.2 q
  intro L K B
  have count : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) := by
    exact_mod_cast (show n = 2 * (n/2) by obtain ⟨m, rfl⟩ := e; omega)
  rw [show (b-a) * pitch a b n ^ 4 / 180 = ((n/2 : ℕ) : ℝ) * (pitch a b n ^ 5 / 90) from calc
    _ = (n * pitch a b n) * pitch a b n ^ 4 / 180 := by rw [pitchLength a b p]
    _ = _ := by rw [count]; ring]
  exact p365_l43 l p e S B

abbrev OddCenterDoubleCell := @p364_l49
abbrev GrowingSimpsonDefect := @p364_l54
abbrev GrowingSimpsonFirstDerivative := @p364_l58
abbrev GrowingSimpsonSecondDerivative := @p364_l60
abbrev GrowingSimpsonThirdDerivative := @p365_l01
abbrev LocalFourthDerivativeWitness := @p365_l04
abbrev SimpsonThirdDerivativeBand := @p365_l14
abbrev SimpsonVariableRadiusBand := @p365_l16
abbrev SimpsonDoubleCellBand := @p365_l23
abbrev SimpsonDefectsSum := @p365_l36
abbrev SimpsonQuinticTotal := @p365_l43
abbrev SimpsonExtremaAndWitness := @p365_l47

end
end Bartle.RealAnalysis.AppendixD
