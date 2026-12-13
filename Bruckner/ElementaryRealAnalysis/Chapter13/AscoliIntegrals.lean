import Bruckner.ElementaryRealAnalysis.Chapter13.Ascoli
import Bruckner.ElementaryRealAnalysis.Chapter13.FixedIntegral

/-! Exercises 13.12.52–53. The primitive uses Chapter 8's oriented
integral, and the fixed-endpoint operator is that of Example 13.81. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Chapter08

variable {a b : ℝ} (hab : a ≤ b)

def p922_l05 (f : C(Icc a b, ℝ)) (x : Icc a b) : ℝ :=
  ∫ t in a..x.val, IccExtend hab f t

abbrev AscoliPrimitive := @p922_l05

theorem p922_l05_riemann (f : C(Icc a b, ℝ)) (x : Icc a b) :
    OrientedRiemannIntegral (IccExtend hab f) a x.val (p922_l05 hab f x) := by
  have hf : Continuous (IccExtend hab f) := continuous_IccExtend_iff.mpr f.continuous
  unfold OrientedRiemannIntegral p492_l15 p922_l05
  rcases x.property.1.lt_or_eq with h | h
  · rw [if_pos h]
    exact continuous_hasRiemannIntegral h hf.continuousOn
  · simp [← h]

abbrev PrimitiveEqualsOrientedTaggedIntegral := @p922_l05_riemann

theorem exercise_13_12_52 {A : Set C(Icc a b, ℝ)} (hA : Bornology.IsBounded A) :
    UniformEquicontinuous (fun f : A => p922_l05 hab f.val) := by
  obtain ⟨M, hM, h⟩ := (lemma_13_99 A).mpr hA
  refine p918_l19 hM ?_
  intro f x y
  let g := IccExtend hab f.val
  have hg : Continuous g := continuous_IccExtend_iff.mpr f.val.continuous
  have hxy := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable a y.val) (hg.intervalIntegrable y.val x.val)
  change |(∫ t in a..x.val, g t) - (∫ t in a..y.val, g t)| ≤ M * dist x y
  rw [← hxy, add_sub_cancel_left, Subtype.dist_eq, Real.dist_eq, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [Real.norm_eq_abs]
  exact h f (projIcc a b hab t)

abbrev BoundedContinuousFamiliesHaveEquicontinuousPrimitives := @exercise_13_12_52

theorem exercise_13_12_53 (c : ℝ) (K : C(Icc a b × Icc a b, ℝ)) (φ : C(Icc a b, ℝ))
    {A : Set C(Icc a b, ℝ)} (hA : Bornology.IsBounded A) :
    UniformEquicontinuous (ascoliFamily (FredholmOperator hab c K φ '' A)) := by
  obtain ⟨M, hM, hm⟩ := (lemma_13_99 A).mpr hA
  let L := |c| * M * |b - a|
  have hL : 0 ≤ L := by unfold L; positivity
  refine (definition_13_100 _).mpr fun ε hε => ?_
  let η := ε / (L + 1)
  have hden : 0 < L + 1 := by linarith
  have hη : 0 < η := div_pos hε hden
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous K.curry.continuous) η hη
  obtain ⟨δ', hd', hu'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) η hη
  refine ⟨min δ δ', lt_min hd hd', fun x y hxy => ?_⟩
  rintro ⟨_, f, hf, rfl⟩
  have hk := hu (lt_min_iff.mp hxy).1
  have hp := hu' (lt_min_iff.mp hxy).2
  rw [Real.dist_eq] at hp
  have hg (z : Icc a b) : Continuous (kernelProduct hab K f z) :=
    (K.continuous.comp (continuous_const.prodMk continuous_projIcc)).mul
      (f.continuous.comp continuous_projIcc)
  let I (z : Icc a b) := ∫ t in a..b, kernelProduct hab K f z t
  have hi : |I x - I y| ≤ η * M * |b - a| := by
    unfold I
    rw [← intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      ((hg x).intervalIntegrable a b) ((hg y).intervalIntegrable a b), ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    let z := projIcc a b hab t
    have h : |K (x, z) - K (y, z)| < η := by
      rw [← Real.dist_eq]
      exact (ContinuousMap.dist_lt_iff hη).mp hk z
    simp only [kernelProduct, Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul h.le (hm ⟨f, hf⟩ z) (abs_nonneg _) hη.le
  change |c * I x + φ x - (c * I y + φ y)| < ε
  calc
    _ = |c * (I x - I y) + (φ x - φ y)| := by congr 1; ring
    _ ≤ |c| * |I x - I y| + |φ x - φ y| := by rw [← abs_mul]; exact abs_add_le _ _
    _ < |c| * (η * M * |b - a|) + η := add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hp
    _ = (L + 1) * η := by unfold L; ring
    _ = ε := mul_div_cancel₀ _ hden.ne'

abbrev FredholmOperatorMapsBoundedSetsToEquicontinuousFamilies := @exercise_13_12_53

end Bruckner.ElementaryRealAnalysis.Chapter13
