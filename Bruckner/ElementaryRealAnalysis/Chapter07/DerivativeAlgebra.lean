import Bruckner.ElementaryRealAnalysis.Chapter05.LimitAlgebra
import Bruckner.ElementaryRealAnalysis.Chapter07.QuotientExercises
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §§7.3–7.3.1. The difference quotients use the original domain with its
center deleted. This includes the one-sided limits at interval endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {I : Set ℝ} {f g : ℝ → ℝ} {x a b : ℝ}

theorem p429_l06 (x : ℝ) :
    Tendsto (fun y => (y ^ 2 - x ^ 2) / (y - x)) (𝓝[≠] x) (𝓝 (2 * x)) ∧
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  have hd := (example_7_2 x).2
  exact ⟨(Chapter05.p287_l14 _ _ _).mp hd, hd⟩

abbrev SquareByDeletedDifferenceQuotients := p429_l06

-- These are the factors in 7.2.3(a), (b)–(c), and (d), respectively.
theorem p429_l16 :
    (HasDerivAt (fun y : ℝ => y * |y|) 0 0 ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0) ∧
    (¬ DifferentiableAt ℝ (fun y : ℝ => y * Real.sin y⁻¹) 0 ∧
      HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin y⁻¹) 0 0 ∧
      ¬ DifferentiableAt ℝ (fun y : ℝ => Real.sin y⁻¹) 0) ∧
    (HasDerivAt (Chapter04.RationalPoints.indicator (fun y : ℝ => y ^ 2)) 0 0 ∧
      ¬ DifferentiableAt ℝ (Chapter04.RationalPoints.indicator (fun _ => (1 : ℝ))) 0) := by
  refine ⟨⟨exercise_7_2_3_a, not_differentiableAt_abs_zero⟩,
    ⟨exercise_7_2_3_b, exercise_7_2_3_c, ?_⟩, ⟨exercise_7_2_3_d, ?_⟩⟩
  · intro hs
    have ht := Chapter05.exercise_5_1_18
    simp only [one_div] at ht
    exact ht ⟨_, tendsto_nhdsWithin_of_tendsto_nhds hs.continuousAt.tendsto⟩
  · intro hr
    exact Chapter05.exercise_5_1_20 0
      ⟨_, tendsto_nhdsWithin_of_tendsto_nhds hr.continuousAt.tendsto⟩

abbrev MissingProductRuleHypothesesAtZero := p429_l16

theorem p429_l21 (hx : x ∈ I) (he : EqOn f g I) (hg : HasDerivWithinAt g a I x) :
    HasDerivWithinAt f a I x :=
  hg.congr_of_mem (fun _ hy => he hy) hx

abbrev ComputeDerivativeUsingAnEqualExpression := @p429_l21

theorem p429_l28 {E F : Set ℝ} (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 a)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 b)) :
    Tendsto (f + g) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (a + b)) ∧
    Tendsto (f - g) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (a - b)) ∧
    Tendsto (f * g) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (a * b)) ∧
    (b ≠ 0 → Tendsto (f / g) (𝓝[((E ∩ F) ∩ {y | g y ≠ 0}) \ {x}] x) (𝓝 (a / b))) := by
  obtain ⟨hs, hd⟩ := Chapter05.theorem_5_16 hx hf hg
  exact ⟨hs, hd, Chapter05.theorem_5_17 hx hf hg,
    fun hb => (Chapter05.theorem_5_18 hx hf hg hb).2⟩

abbrev ArithmeticLimitsRecalledForDerivatives := @p429_l28

theorem p429_l26 (hf : HasDerivWithinAt f a I x) (hg : HasDerivWithinAt g b I x) :
    HasDerivWithinAt (f - g) (a - b) I x :=
  hf.sub hg

abbrev DerivativeOfDifferenceOnDomain := @p429_l26

private theorem deletedQuotient :
    HasDerivWithinAt f a I x ↔
      Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[I \ {x}] x) (𝓝 a) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  exact tendsto_congr (fun y => slope_def_field f x y)

private theorem deletedValues (hf : HasDerivWithinAt f a I x) :
    Tendsto f (𝓝[I \ {x}] x) (𝓝 (f x)) :=
  tendsto_nhdsWithin_mono_left (fun _ hy => hy.1) hf.continuousWithinAt

theorem theorem_7_7_i (hf : HasDerivWithinAt f a I x) (c : ℝ) :
    HasDerivWithinAt (fun y => c * f y) (c * a) I x := by
  apply deletedQuotient.mpr
  exact ((deletedQuotient.mp hf).const_mul c).congr fun y => by ring

abbrev DerivativeOfScalarMultipleOnDomain := @theorem_7_7_i

theorem exercise_7_3_1 (hf : HasDerivWithinAt f a I x) (hg : HasDerivWithinAt g b I x) :
    Tendsto (fun y => ((f y + g y) - (f x + g x)) / (y - x))
      (𝓝[I \ {x}] x) (𝓝 (a + b)) ∧ HasDerivWithinAt (f + g) (a + b) I x := by
  have ht : Tendsto (fun y => ((f y + g y) - (f x + g x)) / (y - x))
      (𝓝[I \ {x}] x) (𝓝 (a + b)) := by
    refine ((deletedQuotient.mp hf).add (deletedQuotient.mp hg)).congr fun y => ?_
    rw [← add_div]
    ring
  exact ⟨ht, deletedQuotient.mpr ht⟩

abbrev SumRuleByAddingDifferenceQuotients := @exercise_7_3_1

theorem theorem_7_7_ii (hf : HasDerivWithinAt f a I x) (hg : HasDerivWithinAt g b I x) :
    HasDerivWithinAt (f + g) (a + b) I x :=
  (exercise_7_3_1 hf hg).2

abbrev DerivativeOfSumOnDomain := @theorem_7_7_ii

theorem p430_l22 (f g : ℝ → ℝ) (x y : ℝ) :
    f y * g y - f x * g x = f y * (g y - g x) + g x * (f y - f x) ∧
    (f y * g y - f x * g x) / (y - x) =
      f y * ((g y - g x) / (y - x)) + g x * ((f y - f x) / (y - x)) := by
  constructor <;> ring

abbrev ProductIncrementAndDifferenceQuotient := p430_l22

theorem theorem_7_7_iii (hf : HasDerivWithinAt f a I x) (hg : HasDerivWithinAt g b I x) :
    HasDerivWithinAt (f * g) (f x * b + g x * a) I x := by
  apply deletedQuotient.mpr
  have ht := ((deletedValues hf).mul (deletedQuotient.mp hg)).add
    ((deletedQuotient.mp hf).const_mul (g x))
  exact ht.congr fun y => (p430_l22 f g x y).2.symm

abbrev DerivativeOfProductOnDomain := @theorem_7_7_iii

-- Equation (4) as printed uses f(y) with g(x), where x is the center.
theorem p431_l11_counterexample :
    ∃ (f g : ℝ → ℝ) (x y : ℝ), HasDerivAt f 1 x ∧ HasDerivAt g 1 x ∧
      y ≠ x ∧ g x ≠ 0 ∧ g y ≠ 0 ∧
      (f y / g y - f x / g x) / (y - x) ≠ 1 / (g y * g x) *
        (g x * ((f y - f x) / (y - x)) - f y * ((g y - g x) / (y - x))) := by
  refine ⟨id, id, 1, 2, hasDerivAt_id _, hasDerivAt_id _, ?_⟩
  norm_num

abbrev QuotientIncrementMisprintAtIdentityFunctions := p431_l11_counterexample

theorem p431_l11_corrected (f g : ℝ → ℝ) (x y : ℝ) (hx : g x ≠ 0) (hy : g y ≠ 0) :
    (f y / g y - f x / g x) / (y - x) = 1 / (g y * g x) *
      (g x * ((f y - f x) / (y - x)) - f x * ((g y - g x) / (y - x))) := by
  by_cases he : y = x
  · simp [he]
  have hne := sub_ne_zero.mpr he
  field_simp <;> ring

abbrev QuotientIncrementWithBothCoefficientsAtCenter := p431_l11_corrected

theorem theorem_7_7_iv (hf : HasDerivWithinAt f a I x) (hg : HasDerivWithinAt g b I x)
    (hne : g x ≠ 0) :
    HasDerivWithinAt (f / g) ((g x * a - f x * b) / (g x) ^ 2) I x := by
  apply deletedQuotient.mpr
  have hd : Tendsto (fun y => 1 / (g y * g x)) (𝓝[I \ {x}] x) (𝓝 (1 / (g x * g x))) :=
    tendsto_const_nhds.div ((deletedValues hg).mul_const (g x)) (mul_ne_zero hne hne)
  have hn := ((deletedQuotient.mp hf).const_mul (g x)).sub
    ((deletedQuotient.mp hg).const_mul (f x))
  rw [show (g x * a - f x * b) / (g x) ^ 2 =
    1 / (g x * g x) * (g x * a - f x * b) by rw [sq]; ring]
  refine (hd.mul hn).congr' ?_
  filter_upwards [(deletedValues hg).eventually_ne hne] with y hy
  exact (p431_l11_corrected f g x y hne hy).symm

abbrev DerivativeOfQuotientOnDomain := @theorem_7_7_iv

theorem theorem_7_7 (_hx : x ∈ I) (hacc : x ∈ derivedSet I)
    (hf : DifferentiableWithinAt ℝ f I x) (hg : DifferentiableWithinAt ℝ g I x) :
    DifferentiableWithinAt ℝ (f + g) I x ∧
    DifferentiableWithinAt ℝ (f * g) I x ∧
    (∀ c : ℝ, derivWithin (fun y => c * f y) I x = c * derivWithin f I x) ∧
    derivWithin (f + g) I x = derivWithin f I x + derivWithin g I x ∧
    derivWithin (f * g) I x = f x * derivWithin g I x + g x * derivWithin f I x ∧
    (g x ≠ 0 → DifferentiableWithinAt ℝ (f / g) I x ∧
      derivWithin (f / g) I x =
        (g x * derivWithin f I x - f x * derivWithin g I x) / (g x) ^ 2) := by
  have hu : UniqueDiffWithinAt ℝ I x := uniqueDiffWithinAt_iff_accPt.mpr hacc
  have ha := hf.hasDerivWithinAt
  have hb := hg.hasDerivWithinAt
  have hs := theorem_7_7_ii ha hb
  have hp := theorem_7_7_iii ha hb
  refine ⟨hs.differentiableWithinAt, hp.differentiableWithinAt,
    fun c => (theorem_7_7_i ha c).derivWithin hu, hs.derivWithin hu, hp.derivWithin hu, ?_⟩
  intro hn
  have hq := theorem_7_7_iv ha hb hn
  exact ⟨hq.differentiableWithinAt, hq.derivWithin hu⟩

abbrev DifferentiabilityUnderArithmeticOnDomain := @theorem_7_7

theorem p429_l30 :
    ∃ (f g : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
      g x ≠ 0 ∧ deriv g x ≠ 0 ∧
      deriv (f * g) x ≠ deriv f x * deriv g x ∧ deriv (f / g) x ≠ deriv f x / deriv g x := by
  have h := hasDerivAt_id (1 : ℝ)
  have hu := hasDerivWithinAt_univ.mpr h
  have hp := (hasDerivWithinAt_univ.mp (theorem_7_7_iii hu hu)).deriv
  have hq := (hasDerivWithinAt_univ.mp (theorem_7_7_iv hu hu one_ne_zero)).deriv
  refine ⟨id, id, 1, h.differentiableAt, h.differentiableAt, one_ne_zero, ?_⟩
  rw [hp, hq, h.deriv]
  norm_num

abbrev DerivativesDoNotPreserveProductsOrQuotients := p429_l30

theorem exercise_7_3_3 (hf : HasDerivWithinAt f a I x) (hne : f x ≠ 0) :
    HasDerivWithinAt (fun y => 1 / f y) (-a / (f x) ^ 2) I x := by
  have hd := theorem_7_7_iv (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt hf hne
  simpa only [Pi.div_def, mul_zero, one_mul, zero_sub] using hd

abbrev ReciprocalDerivativeByQuotientRule := @exercise_7_3_3

theorem exercise_7_3_3_direct (hf : HasDerivWithinAt f a I x) (hne : f x ≠ 0) :
    HasDerivWithinAt (fun y => 1 / f y) (-a / (f x) ^ 2) I x := by
  apply deletedQuotient.mpr
  rw [sq]
  have hv := deletedValues hf
  refine ((deletedQuotient.mp hf).neg.div (hv.mul_const (f x)) (mul_ne_zero hne hne)).congr' ?_
  filter_upwards [hv.eventually_ne hne, self_mem_nhdsWithin] with y hy hI
  have hxy := sub_ne_zero.mpr (show y ≠ x from hI.2)
  simp only [Pi.div_apply, Pi.neg_apply]
  field_simp <;> ring

abbrev ReciprocalDerivativeFromDefinition := @exercise_7_3_3_direct

theorem exercise_7_3_4 (hf : HasDerivWithinAt f a I x) :
    HasDerivWithinAt (fun y => (f y) ^ 2) (2 * f x * a) I x := by
  rw [show (fun y => (f y) ^ 2) = f * f from funext fun y => sq (f y),
    show 2 * f x * a = f x * a + f x * a by ring]
  exact theorem_7_7_iii hf hf

abbrev SquareDerivativeByProductRule := @exercise_7_3_4

theorem exercise_7_3_4_direct (hf : HasDerivWithinAt f a I x) :
    HasDerivWithinAt (fun y => (f y) ^ 2) (2 * f x * a) I x := by
  apply deletedQuotient.mpr
  rw [two_mul]
  refine (((deletedValues hf).add_const (f x)).mul (deletedQuotient.mp hf)).congr fun y => ?_
  ring

abbrev SquareDerivativeFromDefinition := @exercise_7_3_4_direct

end Bruckner.ElementaryRealAnalysis.Chapter07
