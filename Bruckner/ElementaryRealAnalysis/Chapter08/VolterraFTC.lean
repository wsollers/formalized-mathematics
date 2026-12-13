import Bruckner.ElementaryRealAnalysis.Chapter06.CantorFunctionDerivatives
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! §8.7, Exercise 8.7.9(a–c), PDF 549 (printed 527).
The exceptional sets use relative continuity and derivatives on the original
closed interval. Only the passage to the a.e. ordinary derivative discards
the endpoints. The conclusion uses §8.6 tagged sums when `a < x`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter06 Filter MeasureTheory Set
open scoped NNReal Topology

abbrev p549_l32 (f F : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
  IsNullSet {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} ∧
  IsNullSet {x ∈ Icc a b | ¬ HasDerivWithinAt F (f x) (Icc a b) x}

abbrev AEPrimitiveData := p549_l32

private theorem zeroIntegralFailure {F : ℝ → ℝ}
    (hd : IsNullSet {x ∈ Icc (0 : ℝ) 1 | ¬ HasDerivWithinAt F 0 (Icc 0 1) x})
    (h : F 1 - F 0 = 1) :
    AEPrimitiveData (fun _ => 0) F 0 1 ∧ HasRiemannIntegral (fun _ => 0) 0 1 0 ∧
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, OrientedRiemannIntegral (fun _ => 0) 0 x (F x - F 0) := by
  have hz : HasRiemannIntegral (fun _ => 0) 0 1 0 := by
    simpa only [zero_mul] using (exercise_8_2_3 (a := 0) (b := 1) zero_lt_one 0).2
  refine ⟨⟨⟨0, fun _ _ => by simp⟩, ?_, hd⟩, hz, ?_⟩
  · rw [p408_l15, measure_eq_zero_iff_ae_notMem]
    exact Eventually.of_forall fun _ hx => hx.2 continuousWithinAt_const
  · intro hF
    have h₁ := hF 1 (right_mem_Icc.mpr zero_le_one)
    rw [OrientedRiemannIntegral, p492_l15, if_pos (show (0 : ℝ) < 1 from zero_lt_one), h] at h₁
    exact zero_ne_one (exercise_8_2_2 hz h₁)

theorem exercise_8_7_9_a :
    ∃ F : ℝ → ℝ, ¬ ContinuousWithinAt F (Icc 0 1) 0 ∧ F 1 - F 0 = 1 ∧
      AEPrimitiveData (fun _ => 0) F 0 1 ∧ HasRiemannIntegral (fun _ => 0) 0 1 0 ∧
      ¬ ∀ x ∈ Icc (0 : ℝ) 1, OrientedRiemannIntegral (fun _ => 0) 0 x (F x - F 0) := by
  let F : ℝ → ℝ := fun x => if x = 0 then -1 else 0
  have h : F 1 - F 0 = 1 := by norm_num [F]
  refine ⟨F, ?_, h, zeroIntegralFailure ?_ h⟩
  · intro hc
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hδ zero_lt_one)
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hx'
    have he := hb (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.le, h₂.le⟩)
      (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hx] using h₁)
    norm_num [F, hx.ne', Real.dist_eq] at he
  · rw [p408_l15, measure_eq_zero_iff_ae_notMem]
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    rintro ⟨_, hn⟩
    have hd : HasDerivAt F 0 x := by
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      exact (eventually_ne_nhds hx).mono fun _ hy => if_neg hy
    exact hn hd.hasDerivWithinAt

abbrev EndpointJumpDefeatsTheAlmostEverywhereFTC := exercise_8_7_9_a

theorem exercise_8_7_9_b :
    ContinuousOn CantorFunction (Icc 0 1) ∧ CantorFunction 1 - CantorFunction 0 = 1 ∧
    AEPrimitiveData (fun _ => 0) CantorFunction 0 1 ∧ HasRiemannIntegral (fun _ => 0) 0 1 0 ∧
    ¬ ∀ x ∈ Icc (0 : ℝ) 1,
      OrientedRiemannIntegral (fun _ => 0) 0 x (CantorFunction x - CantorFunction 0) := by
  obtain ⟨hc, _, h₀, h₁, _⟩ := p391_l26
  have h : CantorFunction 1 - CantorFunction 0 = 1 := by rw [h₁, h₀, sub_zero]
  refine ⟨hc, h, zeroIntegralFailure ?_ h⟩
  rw [p408_l15, measure_eq_zero_iff_ae_notMem]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp p408_l04.2,
    volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with x hC h₀' h₁'
  rintro ⟨hx, hn⟩
  have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.lt_of_ne h₀'.symm, hx.2.lt_of_ne h₁'⟩
  exact hn (p392_l24.2.2.2.1 x ⟨hi, hC⟩).hasDerivWithinAt

abbrev ContinuousCantorStaircaseDefeatsTheAlmostEverywhereFTC := exercise_8_7_9_b

variable {a b : ℝ} {f F : ℝ → ℝ} {K : ℝ≥0}

private theorem ordinaryDerivativeAE
    (hd : IsNullSet {x ∈ Icc a b | ¬ HasDerivWithinAt F (f x) (Icc a b) x}) :
    ∀ᵐ x ∂volume, x ∈ Icc a b → HasDerivAt F (f x) x := by
  rw [p408_l15, measure_eq_zero_iff_ae_notMem] at hd
  filter_upwards [hd, volume.ae_ne a, volume.ae_ne b] with x hn ha hb
  intro hx
  have h : HasDerivWithinAt F (f x) (Icc a b) x := by
    by_contra h'
    exact hn ⟨hx, h'⟩
  exact h.hasDerivAt (Icc_mem_nhds (hx.1.lt_of_ne ha.symm) (hx.2.lt_of_ne hb))

/-- The auxiliary fact allowed in part (c), with no differentiability assumption
on the null set. -/
theorem p549_l40 (hab : a ≤ b) (hL : LipschitzOnWith K F (Icc a b))
    (hd : IsNullSet {x ∈ Icc a b | ¬ HasDerivWithinAt F 0 (Icc a b) x}) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, F x = c := by
  have hl : LipschitzOnWith K F (uIcc a b) := by rwa [uIcc_of_le hab]
  have hz : ∀ᵐ x ∂volume, x ∈ uIcc a b → HasDerivAt F 0 x := by
    rw [uIcc_of_le hab]
    exact ordinaryDerivativeAE (f := fun _ => 0) hd
  simpa only [uIcc_of_le hab] using
    hl.absolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero hz

abbrev LipschitzWithAlmostEverywhereZeroDerivativeIsConstant := @p549_l40

theorem exercise_8_7_9_c (h : AEPrimitiveData f F a b) (hL : LipschitzOnWith K F (Icc a b)) :
    ∀ x ∈ Icc a b, OrientedRiemannIntegral f a x (F x - F a) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hax
  · subst x
    simp [OrientedRiemannIntegral, p492_l15]
  rw [OrientedRiemannIntegral, p492_l15, if_pos hax]
  obtain ⟨⟨M, hb⟩, hn, hd⟩ := h
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hn' : IsNullSet {y ∈ Icc a x | ¬ ContinuousWithinAt f (Icc a x) y} := by
    rw [p408_l15] at hn ⊢
    refine measure_mono_null ?_ hn
    exact fun _ hy => ⟨hs hy.1, fun hc => hy.2 (hc.mono hs)⟩
  have hi := (bounded_ae_hasRiemannIntegral (f := f) hax ⟨M, fun y hy => hb y (hs hy)⟩ hn').2
  have hu : uIcc a x ⊆ Icc a b := by rwa [uIcc_of_le hax.le]
  have he : (∫ y in a..x, f y) = F x - F a := by
    rw [← (hL.mono hu).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ordinaryDerivativeAE (f := f) hd] with y hy
    intro hy'
    exact (hy (hu (uIoc_subset_uIcc hy'))).deriv.symm
  rwa [he] at hi

abbrev LipschitzPrimitiveRecoversEveryTaggedIntegral := @exercise_8_7_9_c

end Bruckner.ElementaryRealAnalysis.Chapter08
