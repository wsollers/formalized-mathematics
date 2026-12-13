import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Bruckner.ElementaryRealAnalysis.Chapter12.Curves
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! §12.7, Example 12.52 and Exercise 12.7.2. A tangent to a trace
depends on the point set rather than the choice of parameter. We test a
candidate line by its normal, so a vertical tangent is not excluded by
the definition. Both images below are taken on exactly `[-1,1]`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

def p791_l15 (S : Set (Rn 2)) (p : Rn 2) : Prop :=
  p ∈ S ∧ (𝓝[S \ {p}] p).NeBot ∧ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    Tendsto (fun z : Rn 2 => (a * (z - p) 0 + b * (z - p) 1) / oneNorm (z - p))
      (𝓝[S \ {p}] p) (𝓝 0)

abbrev HasPlaneTraceTangent := p791_l15

def example_12_52_x (t : ℝ) : ℝ := if 0 ≤ t then t ^ 2 else -(t ^ 2)

abbrev SignedSquareAbscissa := example_12_52_x

abbrev example_12_52_curve : ℝ → Rn 2 :=
  PlanarParametrization SignedSquareAbscissa (fun t => t ^ 2)

abbrev SignedSquareCurve := example_12_52_curve

abbrev p795_l05_graph : Set (Rn 2) :=
  {z | z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 = |z 0|}

abbrev AbsoluteValueArc := p795_l05_graph

private theorem signedSquareProduct (t : ℝ) : SignedSquareAbscissa t = t * |t| := by
  unfold SignedSquareAbscissa example_12_52_x
  split
  · rename_i ht
    rw [abs_of_nonneg ht, sq]
  · rename_i ht
    rw [abs_of_neg (lt_of_not_ge ht), sq, mul_neg]

private theorem absSignedSquare (t : ℝ) : |SignedSquareAbscissa t| = t ^ 2 := by
  rw [signedSquareProduct, abs_mul, abs_abs, ← sq, sq_abs]

private theorem signedSquareOnto {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ t ∈ Icc (-1 : ℝ) 1, SignedSquareAbscissa t = u := by
  rcases le_or_gt 0 u with h | h
  · refine ⟨√u, ⟨by linarith [Real.sqrt_nonneg u], Real.sqrt_le_one.mpr hu.2⟩, ?_⟩
    rw [SignedSquareAbscissa, example_12_52_x, if_pos (Real.sqrt_nonneg u), Real.sq_sqrt h]
  · have hp := Real.sqrt_pos.mpr (neg_pos.mpr h)
    have hb : √(-u) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hu.1])
    refine ⟨-√(-u), ⟨neg_le_neg hb, by linarith⟩, ?_⟩
    rw [SignedSquareAbscissa, example_12_52_x, if_neg (not_le.mpr (neg_neg_of_pos hp)),
      neg_sq, Real.sq_sqrt (neg_pos.mpr h).le, neg_neg]

theorem example_12_52_image :
    SignedSquareCurve '' Icc (-1 : ℝ) 1 = AbsoluteValueArc := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    change SignedSquareAbscissa t ∈ Icc (-1 : ℝ) 1 ∧ t ^ 2 = |SignedSquareAbscissa t|
    refine ⟨abs_le.mp ?_, (absSignedSquare t).symm⟩
    rw [absSignedSquare, sq_le_one_iff_abs_le_one]
    exact abs_le.mpr ht
  · intro z hz
    obtain ⟨t, ht, he⟩ := signedSquareOnto hz.1
    refine ⟨t, ht, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact he
    · change t ^ 2 = z 1
      rw [← absSignedSquare, he, hz.2]

abbrev SignedSquareCurveTracesTheWholeAbsoluteValueArc := example_12_52_image

private theorem normalOnRay {a b c : ℝ} (hc : |c| = 1)
    (hn : Tendsto (fun z : Rn 2 => (a * z 0 + b * z 1) / oneNorm z)
      (𝓝[AbsoluteValueArc \ {0}] 0) (𝓝 0)) : a * c + b = 0 := by
  let w : Rn 2 := !₂[c, 1]
  have hr : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝[AbsoluteValueArc \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_smul] using ht.smul (tendsto_const_nhds (x := w))
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht h1
      have hp : 0 < t := ht
      have habs : |t * c| = t := by rw [abs_mul, hc, abs_of_pos hp, mul_one]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change t * c ∈ Icc (-1 : ℝ) 1
        exact abs_le.mp (habs.trans_le (show t < 1 from h1).le)
      · change t * 1 = |t * c|
        rw [habs, mul_one]
      · intro he
        have hz : t * 1 = 0 :=
          congrArg (fun z : Rn 2 => z 1) (show t • w = 0 from he)
        exact hp.ne' (by simpa only [mul_one] using hz)
  have hlim : Tendsto (fun t : ℝ => (a * (t • w) 0 + b * (t • w) 1) / oneNorm (t • w))
      (𝓝[>] 0) (𝓝 ((a * c + b) / 2)) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro t ht
    have hp : 0 < t := ht
    dsimp only
    simp only [oneNorm, Fin.sum_univ_two]
    change (a * c + b) / 2 = (a * (t * c) + b * (t * 1)) / (|t * c| + |t * 1|)
    rw [mul_one, abs_mul, hc, abs_of_pos hp, mul_one,
      show a * (t * c) + b * t = t * (a * c + b) by ring, ← mul_two,
      mul_div_mul_left _ _ hp.ne']
  have hzero : (a * c + b) / 2 = 0 := tendsto_nhds_unique hlim (hn.comp hr)
  linarith

theorem p795_l05 : ¬ HasPlaneTraceTangent AbsoluteValueArc 0 := by
  rintro ⟨_, _, a, b, hab, hn⟩
  simp only [sub_zero] at hn
  have hr := normalOnRay (c := 1) (by norm_num) hn
  have hl := normalOnRay (c := -1) (by norm_num) hn
  rcases hab with ha | hb
  · exact ha (by linarith)
  · exact hb (by linarith)

abbrev OppositeBranchesExcludeEveryTangentLine := p795_l05

theorem example_12_52 :
    SignedSquareCurve 0 = 0 ∧ HasDerivAt SignedSquareAbscissa 0 0 ∧
    HasDerivAt (fun t : ℝ => t ^ 2) 0 0 ∧ HasDerivAt SignedSquareCurve 0 0 ∧
    SignedSquareCurve '' Icc (-1 : ℝ) 1 = AbsoluteValueArc ∧
    ¬ HasPlaneTraceTangent (SignedSquareCurve '' Icc (-1 : ℝ) 1) (SignedSquareCurve 0) := by
  have hx := Chapter07.example_7_5 (f := SignedSquareAbscissa)
    (Eventually.of_forall fun t => (absSignedSquare t).le)
  have hy := Chapter07.example_7_5 (f := fun t => t ^ 2)
    (Eventually.of_forall fun t => (abs_of_nonneg (sq_nonneg t)).le)
  have he : SignedSquareCurve 0 = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx.1
    · exact hy.1
  refine ⟨he, hx.2, hy.2, ?_, example_12_52_image, ?_⟩
  · rw [hasDerivAt_iff_hasFDerivAt, p793_l26]
    intro i
    rw [ContinuousLinearMap.toSpanSingleton_apply_one]
    fin_cases i
    · exact hx.2
    · exact hy.2
  · rw [example_12_52_image, he]
    exact p795_l05

abbrev DifferentiableParametrizationOfACornerWithZeroVelocity := example_12_52

theorem p794_l19 :
    ∃ f : ℝ → Rn 2, ContinuousOn f (Icc (-1 : ℝ) 1) ∧
      (∀ i, DifferentiableAt ℝ (fun t => f t i) 0) ∧
      ¬ HasPlaneTraceTangent (f '' Icc (-1 : ℝ) 1) (f 0) := by
  obtain ⟨_, _, _, hd, _, hn⟩ := example_12_52
  refine ⟨SignedSquareCurve, ?_, p794_l08.mp hd.differentiableAt, hn⟩
  have hx : Continuous SignedSquareAbscissa := by
    rw [show SignedSquareAbscissa = fun t : ℝ => t * |t| from funext signedSquareProduct]
    exact continuous_id.mul continuous_abs
  exact p791_l37 hx.continuousOn (continuous_id.pow 2).continuousOn

abbrev CoordinateDifferentiabilityDoesNotGuaranteeAGeometricTangent := p794_l19

abbrev exercise_12_7_2_curve : ℝ → Rn 2 := PlanarParametrization id abs

abbrev DirectAbsoluteValueCurve := exercise_12_7_2_curve

theorem exercise_12_7_2 :
    DirectAbsoluteValueCurve '' Icc (-1 : ℝ) 1 = SignedSquareCurve '' Icc (-1 : ℝ) 1 ∧
    ¬ DifferentiableAt ℝ DirectAbsoluteValueCurve 0 ∧
    ¬ DifferentiableWithinAt ℝ DirectAbsoluteValueCurve (Icc (-1 : ℝ) 1) 0 ∧
    ¬ ∃ A : ℝ →ₗ[ℝ] Rn 2,
      Tendsto (fun h => oneNorm (DirectAbsoluteValueCurve (0 + h) -
        DirectAbsoluteValueCurve 0 - A h) / h) (𝓝[≠] 0) (𝓝 0) := by
  have hd : ¬ DifferentiableAt ℝ DirectAbsoluteValueCurve 0 :=
    fun h => Chapter07.example_7_4.2.2 (p794_l08.mp h 1)
  refine ⟨?_, hd, fun h => hd (h.differentiableAt (Icc_mem_nhds (by norm_num) zero_lt_one)), ?_⟩
  · rw [example_12_52_image]
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨ht, rfl⟩
    · intro z hz
      refine ⟨z 0, hz.1, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · rfl
      · exact hz.2.symm
  · rintro ⟨A, hA⟩
    have h : HasFDerivAt DirectAbsoluteValueCurve A.toContinuousLinearMap 0 := p791_l23.mpr hA
    exact hd h.differentiableAt

abbrev SameTraceWithoutADerivativeOrLinearApproximation := exercise_12_7_2

end Bruckner.ElementaryRealAnalysis.Chapter12
