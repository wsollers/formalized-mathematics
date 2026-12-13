import Bruckner.ElementaryRealAnalysis.Chapter07.QuotientExercises
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRight

/-! §7.2.2. A finite derivative entails continuity. Infinite and symmetric
derivatives behave differently, even at an interior point. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

noncomputable section

theorem p425_l26 :
    (∃ f : ℝ → ℝ, Continuous f ∧ ¬ DifferentiableAt ℝ f 0) ∧
    ∀ f : ℝ → ℝ, Differentiable ℝ f → Continuous f :=
  ⟨⟨abs, continuous_id.abs, example_7_4.2.2⟩, fun _ hf => hf.continuous⟩

abbrev ContinuityIsStrictlyWeakerThanDifferentiability := p425_l26

theorem theorem_7_6 {f : ℝ → ℝ} {x d : ℝ} {I : Set ℝ}
    (hI : I ∈ 𝓝 x) (hf : HasDerivWithinAt f d I x) : ContinuousAt f x :=
  (hf.hasDerivAt hI).continuousAt

abbrev DifferentiabilityImpliesContinuityInANeighborhood := @theorem_7_6

theorem p426_l24 {f : ℝ → ℝ} {x : ℝ} :
    (¬ ContinuousAt f x → ¬ DifferentiableAt ℝ f x) ∧
    (DifferentiableAt ℝ f x → ContinuousAt f x) := by
  have h : DifferentiableAt ℝ f x → ContinuousAt f x :=
    fun hf => theorem_7_6 univ_mem hf.hasDerivAt.hasDerivWithinAt
  exact ⟨mt h, h⟩

abbrev DiscontinuityExcludesDifferentiability := @p426_l24

theorem exercise_7_2_17 {f : ℝ → ℝ} {x l r : ℝ}
    (hl : HasDerivWithinAt f l (Iio x) x) (hr : HasDerivWithinAt f r (Ioi x) x) :
    ContinuousAt f x :=
  continuousAt_iff_continuous_left'_right'.mpr
    ⟨hl.continuousWithinAt, hr.continuousWithinAt⟩

abbrev TwoFiniteOneSidedDerivativesGiveContinuity := @exercise_7_2_17

private theorem inverseAtOrigin :
    Tendsto (fun x : ℝ => (x⁻¹ - (0 : ℝ)⁻¹) / (x - 0)) (𝓝[≠] 0) atTop ∧
    ¬ ContinuousWithinAt (fun x : ℝ => x⁻¹) (Iio 0) 0 ∧
    ¬ ContinuousWithinAt (fun x : ℝ => x⁻¹) (Ioi 0) 0 := by
  have hs : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have ht : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ht.pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_ne_zero (show x ≠ 0 from hx)
  refine ⟨?_, not_tendsto_nhds_of_tendsto_atBot tendsto_inv_nhdsLT_zero _,
    not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero _⟩
  simpa [Function.comp_def, div_eq_mul_inv, sq] using tendsto_inv_nhdsGT_zero.comp hs

-- Definition 7.3 also allows infinite one-sided slopes.
theorem exercise_7_2_17_infinite :
    ∃ f : ℝ → ℝ, Tendsto (fun x => (f x - f 0) / (x - 0)) (𝓝[<] 0) atTop ∧
      Tendsto (fun x => (f x - f 0) / (x - 0)) (𝓝[>] 0) atTop ∧ ¬ ContinuousAt f 0 :=
  ⟨fun x => x⁻¹, inverseAtOrigin.1.mono_left (nhdsLT_le_nhdsNE 0),
    inverseAtOrigin.1.mono_left (nhdsGT_le_nhdsNE 0),
    fun hc => inverseAtOrigin.2.1 hc.continuousWithinAt⟩

abbrev TwoInfiniteOneSidedDerivativesDoNotForceContinuity := exercise_7_2_17_infinite

theorem exercise_7_2_18 :
    (∃ f : ℝ → ℝ, ContinuousAt f 0 ∧
      Tendsto (fun x => (f x - f 0) / (x - 0)) (𝓝[≠] 0) atTop) ∧
    (∃ g : ℝ → ℝ, ¬ ContinuousAt g 0 ∧
      Tendsto (fun x => (g x - g 0) / (x - 0)) (𝓝[≠] 0) atTop) := by
  refine ⟨⟨fun x => x / Real.sqrt |x|, ?_, ?_⟩,
    fun x => x⁻¹, fun hc => inverseAtOrigin.2.1 hc.continuousWithinAt, inverseAtOrigin.1⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Tendsto (fun x : ℝ => Real.sqrt |x|) (𝓝 0) (𝓝 0) := by
      have hi : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
      simpa using hi.abs.sqrt
    simpa only [Real.dist_eq, zero_div, sub_zero, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt] using ht
  · have hs : Tendsto (fun x : ℝ => Real.sqrt |x|) (𝓝[≠] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have ht : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using ht.abs.sqrt
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.sqrt_pos.2 (abs_pos.mpr (show x ≠ 0 from hx))
    refine (tendsto_inv_nhdsGT_zero.comp hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : x ≠ 0 := hx
    simp only [Function.comp_apply, zero_div, sub_zero]
    simp only [div_eq_mul_inv]
    rw [mul_right_comm, mul_inv_cancel₀ h, one_mul]

abbrev InfiniteDerivativeAllowsEitherContinuityBehavior := exercise_7_2_18

abbrev note_169 := exercise_7_2_18
abbrev ContinuousAndDiscontinuousVerticalTangentsAtZero := note_169

theorem exercise_7_2_19 {f : ℝ → ℝ} {x d : ℝ} (hf : HasSymmetricDerivative f d x) :
    Tendsto (fun h : ℝ => f (x + h) - f (x - h)) (𝓝[≠] 0) (𝓝 0) := by
  change Tendsto (fun h : ℝ => (f (x + h) - f (x - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 d) at hf
  have ht : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hprod := hf.mul (ht.const_mul 2)
  rw [mul_zero, mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (show h ≠ 0 from hh))

abbrev SymmetricDerivativeImpliesSymmetricContinuity := @exercise_7_2_19

theorem exercise_7_2_19_counterexample :
    ∃ f : ℝ → ℝ, HasSymmetricDerivative f 0 0 ∧ ¬ ContinuousAt f 0 := by
  let f (x : ℝ) : ℝ := if x = 0 then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · change Tendsto (fun h : ℝ => (f (0 + h) - f (0 - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 0)
    simpa [f] using (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[≠] (0 : ℝ)))
  · have h : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [f, show x ≠ 0 from hx]
    intro hc
    have he := tendsto_nhds_unique h (continuousAt_iff_punctured_nhds.mp hc)
    norm_num [f] at he

abbrev SymmetricDerivativeDoesNotImplyContinuity := exercise_7_2_19_counterexample

abbrev note_170 := exercise_7_2_19_counterexample
abbrev CenterSpikeForTheSymmetricDerivative := note_170

theorem exercise_7_2_20 :
    ∃ f : ℝ → ℝ, Tendsto (fun x => (f x - f 0) / (x - 0)) (𝓝[≠] 0) atTop ∧
      ¬ ContinuousWithinAt f (Iio 0) 0 ∧ ¬ ContinuousWithinAt f (Ioi 0) 0 :=
  ⟨fun x => x⁻¹, inverseAtOrigin⟩

abbrev PositiveInfiniteDerivativeWithoutEitherSideContinuous := exercise_7_2_20

theorem exercise_7_2_22 {f : ℝ → ℝ} {M : ℝ}
    (h : ∀ x y : ℝ, |f x - f y| ≤ M * Real.sqrt |x - y|) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun y => M * Real.sqrt |y - x|) (fun y => by rw [Real.dist_eq]; exact h y x) ?_
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 (x - x)) :=
    tendsto_id.sub tendsto_const_nhds
  simpa using ht.abs.sqrt.const_mul M

abbrev SquareRootModulusImpliesContinuity := @exercise_7_2_22

theorem exercise_7_2_22_counterexample :
    ∃ f : ℝ → ℝ, (∀ x y : ℝ, |f x - f y| ≤ 1 * Real.sqrt |x - y|) ∧
      ¬ DifferentiableAt ℝ f 0 := by
  refine ⟨fun x => Real.sqrt |x|, ?_, ?_⟩
  · intro x y
    rw [one_mul]
    apply Real.abs_le_sqrt
    have h := abs_abs_sub_abs_le_abs_sub x y
    have hx := Real.sq_sqrt (abs_nonneg x)
    have hy := Real.sq_sqrt (abs_nonneg y)
    rcases le_total (Real.sqrt |x|) (Real.sqrt |y|) with hle | hle
    · nlinarith [neg_le_abs (|x| - |y|),
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg |x|)]
    · nlinarith [le_abs_self (|x| - |y|),
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg |y|)]
  · intro hd
    apply example_7_4.2.2
    simpa only [Real.sq_sqrt (abs_nonneg _)] using hd.fun_pow 2

abbrev SquareRootModulusDoesNotImplyDifferentiability := exercise_7_2_22_counterexample

end
end Bruckner.ElementaryRealAnalysis.Chapter07
