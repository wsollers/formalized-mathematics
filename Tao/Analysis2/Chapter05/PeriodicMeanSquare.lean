import Tao.Analysis2.Chapter05.ContinuousNormLaws

/-! PDF 112. The L² and uniform distances use the same periodic
subspace. Take the root mean square of the pointwise difference. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

abbrev PeriodicMap := ↥periodicSubspace
abbrev values (f : PeriodicMap) : ℝ → ℂ := f.val.val

theorem differenceContinuous (f g : PeriodicMap) :
    ContinuousPeriodic (values f - values g) :=
  (lemma_5_1_5_b f.property g.property 0).2.1

def p112_l13 (f g : PeriodicMap) : ℝ :=
  ContinuousPeriodicNorm ⟨values f - values g, differenceContinuous f g⟩

abbrev MeanSquareDistance := p112_l13

/-- PDF 112. Apply the root mean square formula to the difference. -/
theorem p112_l14 (f g : PeriodicMap) :
    MeanSquareDistance f g =
      Real.sqrt (∫ t in (0 : ℝ)..1, ‖values f t - values g t‖ ^ 2) :=
  (p111_l33 (differenceContinuous f g)).1

abbrev DistanceByIntegratedSquare := p112_l14

theorem meanSquareDistanceSquared (f g : PeriodicMap) :
    MeanSquareDistance f g ^ 2 = squareIntegral (values f - values g) :=
  (p111_l33 (differenceContinuous f g)).2.1

theorem meanSquareDistanceArea (f g : PeriodicMap) :
    Chapter03.RiemannArea (fun x => ‖values f x - values g x‖ ^ 2)
      0 1 (MeanSquareDistance f g ^ 2) := by
  rw [meanSquareDistanceSquared]
  exact squareIntegralArea (differenceContinuous f g).2

theorem meanSquareZero (f g : PeriodicMap) : MeanSquareDistance f g = 0 ↔ f = g := by
  rw [MeanSquareDistance, p112_l13, lemma_5_2_7_a (differenceContinuous f g), sub_eq_zero]
  exact ⟨fun equal => Subtype.ext (Subtype.ext equal), fun equal => congrArg values equal⟩

/-- Exercise 5.2.4, PDF 113. As in Exercise 1.1.6 apply the norm
triangle inequality to the two successive differences. -/
theorem exercise_5_2_4 : Chapter01.MetricLaws MeanSquareDistance := by
  have nonnegative (f g : PeriodicMap) : 0 ≤ MeanSquareDistance f g := p111_l43 _
  obtain ⟨self, positive⟩ := (Chapter01.remark_1_1_3 nonnegative).mpr meanSquareZero
  refine ⟨nonnegative, self, positive, ?_, ?_⟩
  · intro f g
    rw [p112_l14, p112_l14]
    simp_rw [norm_sub_rev (values f _) (values g _)]
  · intro f g h
    have first := differenceContinuous f g
    have second := differenceContinuous g h
    have telescope :
        (⟨values f - values h, differenceContinuous f h⟩ : ContinuousPeriodicFunction) =
        ⟨(values f - values g) + (values g - values h), sumPeriodic first second⟩ :=
      Subtype.ext (sub_add_sub_cancel _ _ _).symm
    exact (congrArg ContinuousPeriodicNorm telescope).le.trans (lemma_5_2_7_c first second)

abbrev MeanSquareMetricLaws := exercise_5_2_4

end

end Tao.Analysis2.Chapter05
