import Bruckner.ElementaryRealAnalysis.Chapter08.TaggedSums
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! §8.2. Compare the integral on each cell with its tagged rectangle.
The bound is independent of the number of cells and of every tag. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04 MeasureTheory

variable {a b I : ℝ} {f : ℝ → ℝ} {n : ℕ} {x t : ℕ → ℝ}

private theorem rectangleError {u v c K : ℝ} (huv : u ≤ v)
    (hi : IntervalIntegrable f volume u v)
    (h : ∀ z ∈ Icc u v, |c - f z| ≤ K) :
    |(v - u) * c - (∫ z in u..v, f z)| ≤ K * (v - u) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (C := K) (f := fun z => c - f z) (by
      rw [uIoc_of_le huv]
      intro z hz
      rw [Real.norm_eq_abs]
      exact h z (Ioc_subset_Icc_self hz))
  rwa [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr huv)] at he

theorem taggedIntegralError (hp : IntervalPartition a b n x)
    (hi : ∀ i < n, IntervalIntegrable f volume (x i) (x (i + 1)))
    {K : ℕ → ℝ} (h : ∀ i < n, ∀ z ∈ Icc (x i) (x (i + 1)), |f (t i) - f z| ≤ K i) :
    |TaggedSum f n x t - (∫ z in a..b, f z)| ≤
      ∑ i ∈ Finset.range n, K i * (x (i + 1) - x i) := by
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [hp.2.1, hp.2.2.1] at he
  rw [TaggedSum, p510_l19, ← he, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i hi' =>
    rectangleError (hp.2.2.2 i (Finset.mem_range.mp hi')).le
      (hi i (Finset.mem_range.mp hi')) (h i (Finset.mem_range.mp hi'))

theorem continuous_hasRiemannIntegral (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    HasRiemannIntegral f a b (∫ z in a..b, f z) := by
  refine ⟨hab, ?_⟩
  intro ε hε
  have hw := sub_pos.mpr hab
  let K := ε / 2 / (b - a)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp (Chapter05.theorem_5_48 hf)
    K (div_pos (half_pos hε) hw)
  refine ⟨δ, hδ, ?_⟩
  intro n x t hp hm ht
  have hi (i : ℕ) (hᵢ : i < n) : IntervalIntegrable f volume (x i) (x (i + 1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hp.2.2.2 i hᵢ).le (hf.mono (cellSubset hp hᵢ))
  have herr (i : ℕ) (hᵢ : i < n) (z : ℝ) (hz : z ∈ Icc (x i) (x (i + 1))) :
      |f (t i) - f z| ≤ K := by
    have ht' := ht i hᵢ
    have hd : dist (t i) z < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2, ht'.1, ht'.2, hm i hᵢ]
    rw [← Real.dist_eq]
    exact (h _ (cellSubset hp hᵢ ht') _ (cellSubset hp hᵢ hz) hd).le
  refine (taggedIntegralError hp hi (K := fun _ => K) herr).trans_lt ?_
  rw [← Finset.mul_sum, sumWidths hp, show K * (b - a) = ε / 2 from div_mul_cancel₀ _ hw.ne']
  exact half_lt_self hε

abbrev ContinuousIntegralAsLimitOfAllTaggedSums := @continuous_hasRiemannIntegral

theorem theorem_8_1 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ I, HasRiemannIntegral f a b I :=
  ⟨_, continuous_hasRiemannIntegral hab hf⟩

abbrev CauchyExistenceOfTheDefiniteIntegral := @theorem_8_1

theorem definition_8_2_iff (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    HasCauchyIntegral f a b I ↔ I = ∫ z in a..b, f z := by
  have hi := continuous_hasRiemannIntegral hab hf
  refine ⟨fun h => exercise_8_2_2 h.2 hi, ?_⟩
  rintro rfl
  exact ⟨hf, hi⟩

abbrev CauchyIntegralEqualsIntervalIntegral := @definition_8_2_iff

theorem exercise_8_2_5 (h : HasCauchyIntegral f a b I) {m M : ℝ}
    (hb : ∀ z ∈ Icc a b, m ≤ f z ∧ f z ≤ M) :
    m * (b - a) ≤ I ∧ I ≤ M * (b - a) := by
  have hab := h.2.1
  have hi := (definition_8_2_iff hab h.1).mp h
  have hf := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le h.1
  have h₁ := intervalIntegral.integral_mono_on hab.le
    (intervalIntegrable_const (c := m)) hf (fun z hz => (hb z hz).1)
  have h₂ := intervalIntegral.integral_mono_on hab.le
    hf (intervalIntegrable_const (c := M)) (fun z hz => (hb z hz).2)
  rw [hi, mul_comm m, mul_comm M]
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro h₁ h₂

abbrev IntegralBetweenConstantBounds := @exercise_8_2_5

theorem exercise_8_2_4 (h : HasCauchyIntegral f a b I) (hp : ∀ z ∈ Icc a b, 0 ≤ f z) :
    0 ≤ I := by
  rw [(definition_8_2_iff h.2.1 h.1).mp h]
  exact intervalIntegral.integral_nonneg h.2.1.le hp

abbrev NonnegativeContinuousIntegral := @exercise_8_2_4

theorem p533_l42 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    RiemannIntegrable f a b :=
  theorem_8_1 hab hf

abbrev ContinuousFunctionsAreRiemannIntegrable := @p533_l42

end Bruckner.ElementaryRealAnalysis.Chapter08
