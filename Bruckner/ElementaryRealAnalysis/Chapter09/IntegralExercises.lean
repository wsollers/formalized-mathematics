import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity

/-! §9.5, exercises on compact intervals. Index zero in the sine sequence
represents frequency one. The continuity sets in 9.5.7 are relative to [a,b]. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter MeasureTheory
open scoped Topology Real

variable {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}

theorem exercise_9_5_1 :
    Tendsto (fun n : ℕ => ∫ x in π / 2..π,
      Real.sin (((n : ℝ) + 1) * x) / (((n : ℝ) + 1) * x)) atTop (𝓝 0) := by
  let S : ℕ → ℝ → ℝ := fun n x =>
    Real.sin (((n : ℝ) + 1) * x) / (((n : ℝ) + 1) * x)
  have hp := half_pos Real.pi_pos
  have hc (n : ℕ) : ContinuousOn (S n) (Icc (π / 2) π) := by
    have hm : Continuous (fun x : ℝ => ((n : ℝ) + 1) * x) :=
      continuous_const.mul continuous_id
    exact (Real.continuous_sin.comp hm).continuousOn.div hm.continuousOn (fun _ hx =>
      (mul_pos (by positivity) (hp.trans_le hx.1)).ne')
  have hu : UniformLimitOn S (fun _ => 0) (Icc (π / 2) π) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / (π / 2)) atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (π / 2)
    refine (definition_9_9_iff ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn x hx => ?_⟩
    have hn' : 0 < (n : ℝ) + 1 := by positivity
    have hx' := hp.trans_le hx.1
    dsimp only [S]
    rw [sub_zero, abs_div, abs_of_pos (mul_pos hn' hx')]
    apply lt_of_le_of_lt _ (hN n hn)
    rw [div_div]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_pos hn' hx').le).trans
      (one_div_le_one_div_of_le (mul_pos hn' hp) (mul_le_mul_of_nonneg_left hx.1 hn'.le))
  simpa only [S, intervalIntegral.integral_zero] using
    (theorem_9_26 (half_lt_self Real.pi_pos) hc hu).2

abbrev SineOverFrequencyIntegralVanishes := exercise_9_5_1

theorem exercise_9_5_3 (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hu : UniformLimitOn F f (Icc a b)) :
    UniformLimitOn (fun n => Chapter08.IndefiniteIntegral (F n) a)
      (Chapter08.IndefiniteIntegral f a) (Icc a b) := by
  have hf := theorem_9_22_on hu hc
  refine (definition_9_9_iff ..).mpr fun ε hε => ?_
  have hd : 0 < |b - a| + 1 := by positivity
  have he := div_pos hε hd
  obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp hu _ he
  refine ⟨N, fun n hn x hx => ?_⟩
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := x) (C := ε / (|b - a| + 1)) (f := fun t => F n t - f t) (by
      rw [uIoc_of_le hx.1]
      intro t ht
      rw [Real.norm_eq_abs]
      exact (hN n hn t (hs (Ioc_subset_Icc_self ht))).le)
  rw [intervalIntegral.integral_sub (((hc n).mono hs).intervalIntegrable_of_Icc hx.1)
    ((hf.mono hs).intervalIntegrable_of_Icc hx.1), Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
  have hx' : x - a < |b - a| + 1 :=
    ((sub_le_sub_right hx.2 a).trans (le_abs_self _)).trans_lt (lt_add_one _)
  exact h.trans_lt ((mul_lt_mul_of_pos_left hx' he).trans_eq (div_mul_cancel₀ _ hd.ne'))

abbrev UniformConvergenceOfIndefiniteIntegrals := @exercise_9_5_3

theorem exercise_9_5_4 (hab : a ≤ b) (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hu : UniformLimitOn F f (Icc a b)) :
    Tendsto (fun n => ∫ x in a..b, ∫ t in a..x, F n t) atTop
      (𝓝 (∫ x in a..b, ∫ t in a..x, f t)) := by
  rcases hab.eq_or_lt with rfl | h
  · simp only [intervalIntegral.integral_same]
    exact tendsto_const_nhds
  have hp (n : ℕ) : ContinuousOn (Chapter08.IndefiniteIntegral (F n) a) (Icc a b) :=
    (Chapter08.theorem_8_26 (Chapter08.p533_l42 h (hc n))).1
  exact (theorem_9_26 h hp (exercise_9_5_3 hc hu)).2

abbrev LimitOfTwiceIntegratedSequence := @exercise_9_5_4

/-- Riemann integrability of the weight suffices; it need not be continuous. -/
theorem exercise_9_5_6 (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hu : UniformLimitOn F f (Icc a b)) (hg : Chapter08.RiemannIntegrable g a b) :
    Chapter08.RiemannIntegrable (fun x => f x * g x) a b ∧
      Tendsto (fun n => ∫ x in a..b, F n x * g x) atTop (𝓝 (∫ x in a..b, f x * g x)) := by
  obtain ⟨J, hJ⟩ := hg
  have hab := hJ.1
  obtain ⟨M, hM⟩ := Chapter08.p534_l04 hJ
  have hM₀ := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  have hp (n : ℕ) : Chapter08.RiemannIntegrable (fun x => F n x * g x) a b :=
    Chapter08.exercise_8_6_2 (Chapter08.p533_l42 hab (hc n)) ⟨J, hJ⟩
  apply theorem_9_29 hab hp
  refine (definition_9_9_iff ..).mpr fun ε hε => ?_
  have hd : 0 < M + 1 := by positivity
  have he := div_pos hε hd
  obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp hu _ he
  refine ⟨N, fun n hn x hx => ?_⟩
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul (hN n hn x hx).le (hM x hx) (abs_nonneg _) he.le).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one M) he).trans_eq (div_mul_cancel₀ _ hd.ne'))

abbrev RiemannIntegrableWeightPermitsPassingToTheLimit := @exercise_9_5_6

theorem exercise_9_5_7_bounded_ae
    (hb : ∀ n, ∃ M : ℝ, ∀ x ∈ Icc a b, |F n x| ≤ M)
    (hc : ∀ n, ∀ᵐ x ∂volume, x ∈ Icc a b → ContinuousWithinAt (F n) (Icc a b) x)
    (hu : UniformLimitOn F f (Icc a b)) :
    (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
      ∀ᵐ x ∂volume, x ∈ Icc a b → ContinuousWithinAt f (Icc a b) x := by
  constructor
  · obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp hu 1 one_pos
    obtain ⟨M, hM⟩ := hb N
    refine ⟨M + 1, fun x hx => ?_⟩
    calc
      |f x| = |F N x - (F N x - f x)| := by rw [sub_sub_cancel]
      _ ≤ |F N x| + |F N x - f x| := abs_sub _ _
      _ ≤ M + 1 := add_le_add (hM x hx) (hN N le_rfl x hx).le
  · filter_upwards [ae_all_iff.mpr hc] with x hx
    intro hx'
    exact theorem_9_22 hu hx' fun n => hx n hx'

abbrev UniformLimitBoundedAndContinuousAlmostEverywhere := @exercise_9_5_7_bounded_ae

theorem exercise_9_5_7 (hr : ∀ n, Chapter08.RiemannIntegrable (F n) a b)
    (hu : UniformLimitOn F f (Icc a b)) : Chapter08.RiemannIntegrable f a b := by
  obtain ⟨_, h₀⟩ := hr 0
  have h n := (Chapter08.theorem_8_17 h₀.1).mp (hr n)
  obtain ⟨hb, hc⟩ := exercise_9_5_7_bounded_ae (fun n => (h n).1)
    (fun n => (Chapter08.p540_l04 ..).mp (h n).2) hu
  exact (Chapter08.theorem_8_17 h₀.1).mpr ⟨hb, (Chapter08.p540_l04 ..).mpr hc⟩

abbrev UniformLimitRiemannIntegrableByNullDiscontinuities := @exercise_9_5_7

end Bruckner.ElementaryRealAnalysis.Chapter09
