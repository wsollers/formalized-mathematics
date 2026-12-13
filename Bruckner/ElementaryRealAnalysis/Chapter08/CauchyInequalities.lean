import Bruckner.ElementaryRealAnalysis.Chapter08.EqualSums
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanValue

/-! §8.3, Exercises 1–10 and Note 228. On a proper interval the integral of
a continuous function denotes the value in `definition_8_2_iff`. Only the
transformed limits in the substitution formulas need an orientation convention. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open MeasureTheory Set

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem exercise_8_3_1 (hab : a < b) (hf : ContinuousOn f (Icc a b)) {M : ℝ}
    (hM : IsGreatest ((fun x => |f x|) '' Icc a b) M) :
    |∫ x in a..b, f x| ≤ M * (b - a) := by
  have hi : HasCauchyIntegral f a b (∫ x in a..b, f x) :=
    (definition_8_2_iff hab hf).mpr rfl
  rw [abs_le, ← neg_mul]
  apply exercise_8_2_5 hi
  intro x hx
  exact abs_le.mp (hM.2 (mem_image_of_mem (fun z => |f z|) hx))

abbrev ContinuousIntegralMaximumBound := @exercise_8_3_1

theorem exercise_8_3_3 (hab : a < b) (hf : ContinuousOn f (Icc a b)) {m M : ℝ}
    (hb : ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M)
    (hg : ContinuousOn g (Icc a b)) (h₀ : ∀ x ∈ Icc a b, 0 ≤ g x) :
    m * (∫ x in a..b, g x) ≤ (∫ x in a..b, f x * g x) ∧
      (∫ x in a..b, f x * g x) ≤ M * (∫ x in a..b, g x) := by
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hj := (hf.mul hg).intervalIntegrable_of_Icc (μ := volume) hab.le
  rw [← intervalIntegral.integral_const_mul m g, ← intervalIntegral.integral_const_mul M g]
  exact ⟨intervalIntegral.integral_mono_on hab.le (hi.const_mul m) hj
      (fun x hx => mul_le_mul_of_nonneg_right (hb x hx).1 (h₀ x hx)),
    intervalIntegral.integral_mono_on hab.le hj (hi.const_mul M)
      (fun x hx => mul_le_mul_of_nonneg_right (hb x hx).2 (h₀ x hx))⟩

abbrev IntegralBetweenWeightedBounds := @exercise_8_3_3

theorem exercise_8_3_4 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h₀ : ∀ x ∈ Icc a b, 0 ≤ f x) (hi : (∫ x in a..b, f x) = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra hne
  have hp := intervalIntegral.integral_pos hab hf (fun y hy => h₀ y (Ioc_subset_Icc_self hy))
    ⟨x, hx, lt_of_le_of_ne (h₀ x hx) (Ne.symm hne)⟩
  exact hp.ne' hi

abbrev NonnegativeContinuousFunctionWithZeroIntegralVanishes := @exercise_8_3_4

-- Use the connected open interval itself: a closed-interval witness would not suffice.
theorem exercise_8_3_5 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h₀ : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ ξ ∈ Ioo a b, (∫ x in a..b, f x * g x) = f ξ * (∫ x in a..b, g x) := by
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact exists_eq_const_mul_setIntegral_of_nonneg (μ := volume) (f := f) (g := g)
    (isConnected_Ioo hab) measurableSet_Ioo (hf.mono Ioo_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((hf.mul hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (fun x hx => h₀ x (Ioo_subset_Icc_self hx))

abbrev SecondMeanValueTheoremForIntegrals := @exercise_8_3_5

theorem exercise_8_3_2 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x in a..b, f x) = f ξ * (b - a) := by
  obtain ⟨ξ, hξ, he⟩ := exercise_8_3_5 (g := fun _ => 1) hab hf continuousOn_const
    (fun _ _ => zero_le_one)
  exact ⟨ξ, hξ, by simpa only [mul_one, intervalIntegral.integral_const, smul_eq_mul] using he⟩

abbrev MeanValueTheoremForIntegrals := @exercise_8_3_2

theorem exercise_8_3_6 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hi : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → (∫ x in a..b, f x * g x) = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  have hz := exercise_8_3_4 hab (hf.mul hf) (fun x _ => mul_self_nonneg (f x)) (hi f hf)
  exact fun x hx => mul_self_eq_zero.mp (hz x hx)

abbrev ContinuousTestFunctionsDetectVanishing := @exercise_8_3_6

variable {f' g' h h' : ℝ → ℝ}

-- The within-derivatives include one-sided endpoint derivatives and imply
-- continuity of the original functions on the closed interval.
theorem exercise_8_3_7 (hab : a < b)
    (df : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) (hg' : ContinuousOn g' (Icc a b)) :
    (∫ x in a..b, f x * g' x) =
      f b * g b - f a * g a - (∫ x in a..b, f' x * g x) := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := a) (b := b) (u := f) (v := g) (u' := f') (v' := g')
    (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le])
    (hf'.intervalIntegrable_of_Icc hab.le) (hg'.intervalIntegrable_of_Icc hab.le)

abbrev IntegrationByPartsOnAClosedInterval := @exercise_8_3_7

-- Apply this also with g ∘ h. Equal limits mean zero, not a tagged
-- integral on a singleton; reversed limits negate the proper integral.
theorem substitutionImageLimits (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hf : ContinuousOn f (g '' Icc a b)) :
    (g a < g b ∧ HasCauchyIntegral f (g a) (g b) (∫ s in g a..g b, f s)) ∨
    (g a = g b ∧ (∫ s in g a..g b, f s) = 0) ∨
    (g b < g a ∧ HasCauchyIntegral f (g b) (g a) (-(∫ s in g a..g b, f s))) := by
  rcases lt_trichotomy (g a) (g b) with hlt | heq | hgt
  · exact Or.inl ⟨hlt, (definition_8_2_iff hlt
      (hf.mono (intermediate_value_Icc hab.le hg))).mpr rfl⟩
  · exact Or.inr (Or.inl ⟨heq, by rw [heq, intervalIntegral.integral_same]⟩)
  · refine Or.inr (Or.inr ⟨hgt, (definition_8_2_iff hgt
      (hf.mono (intermediate_value_Icc' hab.le hg))).mpr ?_⟩)
    exact (intervalIntegral.integral_symm (f := f) (μ := volume) (g a) (g b)).symm

abbrev OrientationOfSubstitutionLimits := @substitutionImageLimits

theorem exercise_8_3_8 (hab : a < b)
    (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hg' : ContinuousOn g' (Icc a b)) (hf : ContinuousOn f (g '' Icc a b)) :
    (∫ x in a..b, f (g x) * g' x) = ∫ s in g a..g b, f s := by
  have hg : ContinuousOn g (Icc a b) := fun x hx => (dg x hx).continuousWithinAt
  have dr : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x := fun x hx =>
    ((dg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  exact intervalIntegral.integral_comp_mul_deriv'' (a := a) (b := b) (f := g) (f' := g') (g := f)
    (by rwa [uIcc_of_le hab.le]) (by rwa [min_eq_left hab.le, max_eq_right hab.le])
    (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le])

abbrev IntegrationBySubstitutionOnTheImage := @exercise_8_3_8

theorem exercise_8_3_9 (hab : a < b)
    (dh : ∀ x ∈ Icc a b, HasDerivWithinAt h (h' x) (Icc a b) x)
    (hh' : ContinuousOn h' (Icc a b))
    (dg : ∀ y ∈ h '' Icc a b, HasDerivWithinAt g (g' y) (h '' Icc a b) y)
    (hg' : ContinuousOn g' (h '' Icc a b)) (hf : ContinuousOn f ((g ∘ h) '' Icc a b)) :
    (∫ x in a..b, f (g (h x)) * g' (h x) * h' x) =
      ∫ s in g (h a)..g (h b), f s := by
  have hh : ContinuousOn h (Icc a b) := fun x hx => (dh x hx).continuousWithinAt
  have dc : ∀ x ∈ Icc a b, HasDerivWithinAt (g ∘ h) (g' (h x) * h' x) (Icc a b) x :=
    fun x hx => (dg (h x) (mem_image_of_mem h hx)).comp x (dh x hx) (mapsTo_image h _)
  have hc := (hg'.comp' hh (mapsTo_image h _)).mul hh'
  simpa only [Function.comp_apply, mul_assoc] using
    exercise_8_3_8 (g := g ∘ h) (g' := fun x => g' (h x) * h' x) hab dc hc hf

abbrev IntegrationByTwoSuccessiveSubstitutions := @exercise_8_3_9

-- Note 228: apply finite Cauchy–Schwarz to samples on a common grid.
-- Multiplying each sum by the cell width introduces the same square on both sides.
theorem note_228 (u v : ℕ → ℝ) (n : ℕ) (d : ℝ) :
    (d * ∑ k ∈ Finset.range n, u k * v k) ^ 2 ≤
      (d * ∑ k ∈ Finset.range n, u k ^ 2) * (d * ∑ k ∈ Finset.range n, v k ^ 2) := by
  rw [mul_pow, mul_mul_mul_comm d _ d, ← sq d]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ u v) (sq_nonneg d)

abbrev CauchySchwarzForEqualWidthSums := note_228

theorem exercise_8_3_10 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  refine le_of_tendsto_of_tendsto' ((corollary_8_3 hab (hf.mul hg)).pow 2)
    ((corollary_8_3 hab (hf.pow 2)).mul (corollary_8_3 hab (hg.pow 2))) ?_
  intro n
  let x (k : ℕ) := a + (k : ℝ) / n * (b - a)
  exact note_228 (f ∘ x) (g ∘ x) n ((b - a) / n)

abbrev CauchySchwarzForContinuousIntegrals := @exercise_8_3_10

end Bruckner.ElementaryRealAnalysis.Chapter08
