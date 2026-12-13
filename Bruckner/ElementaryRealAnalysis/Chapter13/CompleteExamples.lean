import Bruckner.ElementaryRealAnalysis.Chapter01.RealNumbers
import Bruckner.ElementaryRealAnalysis.Chapter02.LimitExamplesExp
import Bruckner.ElementaryRealAnalysis.Chapter13.CompleteFunctions
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.Rat

/-! §§13.8, 13.8.4. Two missing limits and the universal dense completion.
Polynomial functions are a subspace of continuous maps, so equality is
equality on the interval, not equality of formal coefficient lists. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter UniformSpace
open scoped Topology

def eRational13 (k : ℕ) : ℚ := (1 + 1 / ((k + 1 : ℕ) : ℚ)) ^ (k + 1)

theorem p874_l05 :
    Tendsto (fun n => (eRational13 n : ℝ)) atTop (𝓝 (Real.exp 1)) ∧
      Real.exp 1 ∉ range ((↑) : ℚ → ℝ) := by
  refine ⟨?_, Chapter01.p027_l10.2.1⟩
  simpa [eRational13] using Chapter02.exercise_2_10_3.1

abbrev EulerCandidateMissingFromRationals := p874_l05

theorem example_13_61 :
    (∀ u : ℕ → ℚ, CauchySeq u → ∃ x : ℝ, Tendsto (fun k => (u k : ℝ)) atTop (𝓝 x)) ∧
      CauchySeq eRational13 ∧ (¬ ∃ q, Tendsto eRational13 atTop (𝓝 q)) ∧
      ¬ CompleteSpace ℚ := by
  have hc : CauchySeq eRational13 := by
    rw [Metric.cauchySeq_iff]
    simpa only [Rat.dist_cast] using Metric.cauchySeq_iff.mp p874_l05.1.cauchySeq
  have hn : ¬ ∃ q, Tendsto eRational13 atTop (𝓝 q) := by
    rintro ⟨q, hq⟩
    exact p874_l05.2 ⟨q, tendsto_nhds_unique
      ((Rat.continuous_coe_real.tendsto q).comp hq) p874_l05.1⟩
  exact ⟨fun _ h => cauchySeq_tendsto_of_complete
    (Rat.uniformContinuous_coe_real.comp_cauchySeq h), hc, hn,
    fun h => hn ((definition_13_60_iff ℚ).mp h _ hc)⟩

abbrev RationalsMissTheEulerLimit := example_13_61

abbrev polynomialInterval13 (a b : ℝ) : Set C(Icc a b, ℝ) :=
  polynomialFunctions (Icc a b)

def expOnInterval13 (a b : ℝ) : C(Icc a b, ℝ) :=
  ⟨fun t => Real.exp t.val, Real.continuous_exp.comp continuous_subtype_val⟩

theorem expNotPolynomial13 {a b : ℝ} (hab : a < b) :
    expOnInterval13 a b ∉ polynomialInterval13 a b := by
  unfold polynomialInterval13
  rw [polynomialFunctions_coe]
  rintro ⟨p, hp⟩
  have he (t : ℝ) (ht : t ∈ Icc a b) : p.eval t = Real.exp t :=
    congrArg (fun f : C(Icc a b, ℝ) => f ⟨t, ht⟩) hp
  have hne : p ≠ 0 := by
    intro hz
    have h := he a (left_mem_Icc.mpr hab.le)
    rw [hz, Polynomial.eval_zero] at h
    exact (Real.exp_pos a).ne h
  have hd : p.derivative = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite hab).mono
    intro x hx
    have heq : (fun t => p.eval t) =ᶠ[𝓝 x] Real.exp := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact he t (Ioo_subset_Icc_self ht)
    have hder : HasDerivAt Real.exp (p.derivative.eval x) x :=
      (p.hasDerivAt x).congr_of_eventuallyEq heq.symm
    exact (hder.unique (Real.hasDerivAt_exp x)).trans (he x (Ioo_subset_Icc_self hx)).symm
  exact (Polynomial.degree_derivative_lt hne).ne (congrArg Polynomial.degree hd)

/-- Sequence index `k` represents the book's degree `k + 1`; the sum starts at `j = 0`. -/
def expTaylor13 (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 2),
    Polynomial.X ^ j * Polynomial.C ((j.factorial : ℝ)⁻¹)

def expPolynomialMap13 (k : ℕ) : ↥(polynomialInterval13 0 1) :=
  ⟨(expTaylor13 k).toContinuousMapOn _, by
    unfold polynomialInterval13
    rw [polynomialFunctions_coe]
    exact ⟨expTaylor13 k, rfl⟩⟩

theorem p873_l13 (k : ℕ) (t : Icc (0 : ℝ) 1) :
    (expPolynomialMap13 k).val t =
      ∑ j ∈ Finset.range (k + 2), t.val ^ j / (j.factorial : ℝ) := by
  change (expTaylor13 k).eval t.val = _
  simp only [expTaylor13, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]

abbrev ExponentialPolynomialPartialSum := p873_l13

theorem p873_l17 :
    TendstoUniformlyOn (fun k t => (expTaylor13 k).eval t) Real.exp atTop (Icc 0 1) ∧
      expOnInterval13 0 1 ∉ polynomialInterval13 0 1 := by
  refine ⟨?_, expNotPolynomial13 zero_lt_one⟩
  let f (j : ℕ) (t : ℝ) := t ^ j / (j.factorial : ℝ)
  have hb (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖f j t‖ ≤ (1 : ℝ) ^ j / (j.factorial : ℝ) := by
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg ht.1 _) (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (Nat.cast_nonneg _)
  have hs := tendstoUniformlyOn_tsum_nat (f := f) (NormedSpace.expSeries_div_summable (1 : ℝ)) hb
  have h : TendstoUniformlyOn (fun k t => ∑ j ∈ Finset.range k, f j t) Real.exp atTop
      (Icc 0 1) := by
    refine hs.congr_right fun t _ => ?_
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp t).tsum_eq
  intro V hV
  filter_upwards [(tendsto_add_atTop_nat 2).eventually (h V hV)] with k hk t ht
  change (Real.exp t, (expTaylor13 k).eval t) ∈ V
  rw [show (expTaylor13 k).eval t = ∑ j ∈ Finset.range (k + 2), f j t from
    p873_l13 k ⟨t, ht⟩]
  exact hk t ht

abbrev ExponentialUniformlyApproximatedButNotPolynomial := p873_l17

private theorem expPolynomialLimit13 :
    Tendsto (fun k => (expPolynomialMap13 k).val) atTop (𝓝 (expOnInterval13 0 1)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp p873_l17.1)

theorem exercise_13_8_11_a : ¬ CompleteSpace ↥(polynomialInterval13 0 1) := by
  intro h
  exact p873_l17.2 (((theorem_13_64 _).mp h).mem_of_tendsto expPolynomialLimit13
    (Eventually.of_forall fun k => (expPolynomialMap13 k).property))

abbrev PolynomialsNotCompleteByNonclosedness := exercise_13_8_11_a

theorem example_13_62 :
    TendstoUniformlyOn (fun k t => (expTaylor13 k).eval t) Real.exp atTop (Icc 0 1) ∧
      CauchySeq (fun k => continuousSup13 (expPolynomialMap13 k).val) ∧
      CauchySeq expPolynomialMap13 ∧
      (¬ ∃ f, Tendsto expPolynomialMap13 atTop (𝓝 f)) ∧
      ¬ CompleteSpace ↥(polynomialInterval13 0 1) := by
  refine ⟨p873_l17.1, (p875_l30 zero_le_one).1.uniformContinuous.comp_cauchySeq
    expPolynomialLimit13.cauchySeq, ?_, ?_, exercise_13_8_11_a⟩
  · exact Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := fun k => (expPolynomialMap13 k).val)).mp expPolynomialLimit13.cauchySeq)
  · rintro ⟨f, hf⟩
    have he : f.val = expOnInterval13 0 1 :=
      tendsto_nhds_unique (tendsto_subtype_rng.mp hf) expPolynomialLimit13
    exact p873_l17.2 (he ▸ f.property)

abbrev ExponentialPolynomialsHaveNoPolynomialLimit := example_13_62

theorem exercise_13_8_11_b : ¬ CompleteSpace ↥(range unitFraction13) := by
  intro h
  have hm := ((theorem_13_64 _).mp h).mem_of_tendsto unitFraction13_tendsto
    (Eventually.of_forall fun k => mem_range_self k)
  obtain ⟨k, hk⟩ := hm
  exact (show 0 < unitFraction13 k by unfold unitFraction13; positivity).ne' hk

abbrev PositiveReciprocalRangeIsIncomplete := exercise_13_8_11_b

theorem incompleteOpenInterval13 {a b : ℝ} (hab : a < b) : ¬ CompleteSpace ↥(Ioo a b) := by
  intro h
  have hc := ((theorem_13_64 _).mp h).closure_eq
  rw [closure_Ioo hab.ne] at hc
  exact left_notMem_Ioo (hc ▸ (left_mem_Icc.mpr hab.le : a ∈ Icc a b))

theorem exercise_13_8_11_c : ¬ CompleteSpace ↥(Ioo (0 : ℝ) 1) :=
  incompleteOpenInterval13 zero_lt_one

abbrev OpenUnitIntervalIsIncomplete := exercise_13_8_11_c

section Completion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

abbrev p877_l10 (h : X → Y) := CompleteSpace Y ∧ Isometry h ∧ DenseRange h
abbrev IsMetricCompletion := @p877_l10

theorem theorem_13_66 (A : Type*) [MetricSpace A] :
    IsMetricCompletion ((↑) : A → Completion A) ∧
      ∀ {B : Type*} [MetricSpace B] (h : A → B), IsMetricCompletion h →
        ∃ e : Completion A ≃ᵢ B, ∀ a : A, e a = h a := by
  refine ⟨⟨inferInstance, Completion.coe_isometry, Completion.denseRange_coe⟩, ?_⟩
  intro B _ h hh
  obtain ⟨hc, hi, hd⟩ := hh
  have he := hi.completion_extension
  have hs : Function.Surjective (Completion.extension h) := by
    intro y
    refine (closure_minimal ?_ he.isClosedEmbedding.isClosed_range) (hd y)
    rintro _ ⟨x, rfl⟩
    exact ⟨↑x, Completion.extension_coe hi.uniformContinuous x⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨he.injective, hs⟩, he⟩, Completion.extension_coe hi.uniformContinuous⟩

abbrev DenseIsometricCompletionUniqueUpToIsometry := theorem_13_66

theorem p877_l13 {Z : Type*} [MetricSpace Z] {f : X → Y} {g : X → Z}
    (hf : IsMetricCompletion f) (hg : IsMetricCompletion g) :
    ∃ e : Y ≃ᵢ Z, ∀ x, e (f x) = g x := by
  obtain ⟨i, hi⟩ := (theorem_13_66 X).2 f hf
  obtain ⟨j, hj⟩ := (theorem_13_66 X).2 g hg
  refine ⟨i.symm.trans j, fun x => ?_⟩
  change j (i.symm (f x)) = g x
  rw [← hi, i.symm_apply_apply, hj]

abbrev AnyTwoCompletionsAreIsometricOverTheSource := @p877_l13

theorem p877_l04 {u : ℕ → X} (hu : CauchySeq u) :
    ∃ y : Completion X, Tendsto (fun n => (u n : Completion X)) atTop (𝓝 y) ∧
      (y ∈ range ((↑) : X → Completion X) ↔ ∃ x, Tendsto u atTop (𝓝 x)) := by
  have hi : Isometry ((↑) : X → Completion X) := Completion.coe_isometry
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hi.uniformContinuous.comp_cauchySeq hu)
  refine ⟨y, hy, ?_⟩
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, hi.isEmbedding.tendsto_nhds_iff.mpr hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, tendsto_nhds_unique ((hi.continuous.tendsto x).comp hx) hy⟩

abbrev MissingLimitsLieOutsideTheEmbeddedRange := @p877_l04

theorem p877_l07 (h : ¬ CompleteSpace X) :
    ¬ IsClosed (range ((↑) : X → Completion X)) ∧
      ∃ (u : ℕ → X) (y : Completion X), CauchySeq u ∧
        Tendsto (fun n => (u n : Completion X)) atTop (𝓝 y) ∧
        y ∉ range ((↑) : X → Completion X) := by
  have hi : Isometry ((↑) : X → Completion X) := Completion.coe_isometry
  refine ⟨fun hc => h (hi.isometryEquivOnRange.completeSpace_iff.mpr
    ((theorem_13_64 _).mpr hc)), ?_⟩
  have hn : ¬ ∀ u : ℕ → X, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) :=
    fun hall => h ((definition_13_60_iff X).mpr hall)
  obtain ⟨u, hu⟩ := not_forall.mp hn
  obtain ⟨hc, hnc⟩ := Classical.not_imp.mp hu
  obtain ⟨y, hy, hmem⟩ := p877_l04 hc
  exact ⟨u, y, hc, hy, fun h' => hnc (hmem.mp h')⟩

abbrev IncompleteSpacesOmitSomeCompletionLimit := @p877_l07

theorem p877_l21 :
    IsMetricCompletion ((↑) : ℚ → ℝ) ∧ StrictMono ((↑) : ℚ → ℝ) ∧
      ((0 : ℚ) : ℝ) = 0 ∧ ((1 : ℚ) : ℝ) = 1 ∧
      ∀ p q : ℚ, ((p + q : ℚ) : ℝ) = (p : ℝ) + q ∧
        ((p * q : ℚ) : ℝ) = (p : ℝ) * q :=
  ⟨⟨inferInstance, Isometry.of_dist_eq Rat.dist_cast, Rat.denseRange_cast⟩,
    fun _ _ h => Rat.cast_lt.mpr h, Rat.cast_zero, Rat.cast_one,
    fun _ _ => ⟨Rat.cast_add .., Rat.cast_mul ..⟩⟩

abbrev RealsCompleteRationalsPreservingFieldAndOrder := p877_l21

theorem example_13_67 (a b : ℝ) :
    IsMetricCompletion ((↑) : ↥(polynomialInterval13 a b) → C(Icc a b, ℝ)) ∧
      (a < b → ¬ CompleteSpace ↥(polynomialInterval13 a b)) := by
  have hd : DenseRange ((↑) : ↥(polynomialInterval13 a b) → C(Icc a b, ℝ)) := by
    intro f
    rw [Subtype.range_coe]
    exact continuousMap_mem_polynomialFunctions_closure a b f
  refine ⟨⟨inferInstance, isometry_subtype_coe, hd⟩, fun hab hc => ?_⟩
  have hm := hd (expOnInterval13 a b)
  rw [Subtype.range_coe, ((theorem_13_64 _).mp hc).closure_eq] at hm
  exact expNotPolynomial13 hab hm

abbrev ContinuousMapsCompleteIntervalPolynomials := example_13_67

end Completion
end Bruckner.ElementaryRealAnalysis.Chapter13
