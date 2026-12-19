import Hunter.AnIntroductionToRealAnalysis.Chapter03.Discontinuities
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter02

variable {A B : Set ℝ} {c : ℝ} {f g : ℝ → ℝ}

theorem theorem_3_15 (_hc : c ∈ A) (hf : ContinuousWithinAt f A c)
    (hg : ContinuousWithinAt g A c) (k : ℝ) :
    ContinuousWithinAt (fun x => k * f x) A c ∧
    ContinuousWithinAt (f + g) A c ∧ ContinuousWithinAt (f * g) A c ∧
    (g c ≠ 0 → ContinuousWithinAt (f / g) A c ∧
      ContinuousWithinAt (f / g) (A ∩ {x | g x ≠ 0}) c) :=
  ⟨continuousWithinAt_const.mul hf, hf.add hg, hf.mul hg,
    fun h => ⟨hf.div hg h, (hf.div hg h).mono inter_subset_left⟩⟩

abbrev AlgebraOfRelativeContinuity := @theorem_3_15

theorem p029_l13 (p : Polynomial ℝ) (x : ℝ) :
    p.eval x = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
  Polynomial.eval_eq_sum_range x

abbrev PolynomialExpansion := p029_l13

abbrev p029_l16 (p q : Polynomial ℝ) :=
  ({x : ℝ | q.eval x ≠ 0}, fun x : ℝ => p.eval x / q.eval x)

abbrev RationalFunctionWithDomain := p029_l16

theorem corollary_3_16 (p q : Polynomial ℝ) :
    Continuous (fun x => p.eval x) ∧
    ContinuousOn (RationalFunctionWithDomain p q).2 (RationalFunctionWithDomain p q).1 ∧
    ∀ x : ℝ, q.eval x ≠ 0 → ContinuousAt (fun y => p.eval y / q.eval y) x :=
  ⟨p.continuous, fun _ hx => p.continuousWithinAt.div q.continuousWithinAt hx,
    fun _ hx => p.continuousAt.div q.continuousAt hx⟩

abbrev PolynomialAndRationalContinuity := corollary_3_16

theorem p029_l23 : Continuous (fun _ : ℝ => (1 : ℝ)) ∧ Continuous (fun x : ℝ => x) :=
  ⟨continuous_const, continuous_id⟩

abbrev ConstantAndIdentityContinuity := p029_l23

theorem example_3_17 :
    (∀ x : ℝ, 0 < 1 + x ^ 2 + x ^ 4) ∧
    Continuous (fun x : ℝ => (x + 3 * x ^ 3 + 5 * x ^ 5) / (1 + x ^ 2 + x ^ 4)) := by
  have h (x : ℝ) : 0 < 1 + x ^ 2 + x ^ 4 := by positivity
  refine ⟨h, Continuous.div₀ ?_ ?_ (fun x => (h x).ne')⟩
  · exact (continuous_id.add (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 5))
  · exact (continuous_const.add (continuous_id.pow 2)).add (continuous_id.pow 4)

abbrev PositiveQuarticDenominator := example_3_17

theorem p030_l09 (h : f '' A ⊆ B) (g : ℝ → ℝ) (hc : c ∈ A) :
    f c ∈ B ∧ (g ∘ f) c = g (f c) := ⟨h (mem_image_of_mem _ hc), rfl⟩

abbrev CompositionOnDomain := @p030_l09

theorem theorem_3_18 (h : f '' A ⊆ B) (_hc : c ∈ A)
    (hf : ContinuousWithinAt f A c) (hg : ContinuousWithinAt g B (f c)) :
    ContinuousWithinAt (g ∘ f) A c :=
  hg.comp hf (fun _ hx => h (mem_image_of_mem _ hx))

abbrev CompositionAtPoint := @theorem_3_18

theorem corollary_3_19 (hf : ContinuousOn f A) (hg : ContinuousAtPointsOf g B (f '' A)) :
    ContinuousOn (g ∘ f) A :=
  fun _ hx => theorem_3_18 hg.1 hx (hf _ hx) (hg.2 _ (mem_image_of_mem _ hx))

abbrev CompositionOnImage := @corollary_3_19

theorem example_3_20 :
    ContinuousOn (fun x : ℝ => 1 / x) nonzeroLine ∧ ContinuousOn wave nonzeroLine := by
  have hi : ContinuousOn (fun x : ℝ => 1 / x) nonzeroLine :=
    continuousOn_const.div continuousOn_id (fun _ hx => hx)
  exact ⟨hi, Real.continuous_sin.comp_continuousOn hi⟩

abbrev ReciprocalSineComposition := example_3_20

theorem example_3_21 : ContinuousOn dampedWave nonzeroLine ∧ Continuous dampedWave :=
  ⟨continuousOn_id.mul example_3_20.2, example_3_12.2.2⟩

abbrev ContinuousDampedProduct := example_3_21

end Hunter.AnIntroductionToRealAnalysis.Chapter03
