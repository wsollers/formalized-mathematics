import Bruckner.ElementaryRealAnalysis.Chapter13.Contractions
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricContinuityIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! §13.9. The primitive is Example 13.23, with the Chapter 8 tagged-sum
interpretation, including the degenerate integral at the origin. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Function Set MeasureTheory
open scoped NNReal Topology

variable {b : ℝ}

abbrev p886_l14 := ContinuousIntervalMaps 0 (1 / 2)

abbrev HalfIntervalContinuousFunctions := p886_l14

abbrev p886_l19 : p886_l14 → p886_l14 :=
  example_13_23 (show (0 : ℝ) ≤ 1 / 2 by norm_num)

abbrev HalfIntervalPrimitive := p886_l19

theorem p886_l26 (f : p886_l14) :
    Continuous (p886_l19 f) ∧
    ∀ x : Icc (0 : ℝ) (1 / 2), Chapter08.OrientedRiemannIntegral
      (IccExtend (show (0 : ℝ) ≤ 1 / 2 by norm_num) f) 0 x.val (p886_l19 f x) :=
  ⟨(p886_l19 f).continuous, example_13_23_value (by norm_num) f⟩

abbrev HalfIntervalPrimitiveIsContinuousTaggedIntegral := p886_l26

theorem p887_l40 : ContractingWith (1 / 2) p886_l19 := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  simpa using p852_l17 (show (0 : ℝ) ≤ 1 / 2 by norm_num) f g

abbrev HalfIntervalIntegrationContractsByHalf := p887_l40

private theorem primitiveZero (hb : 0 ≤ b) :
    IsFixedPt (example_13_23 hb) 0 := by
  unfold IsFixedPt
  apply ContinuousMap.ext
  intro x
  change (∫ _ in (0 : ℝ)..x.val, (0 : ℝ)) = 0
  exact intervalIntegral.integral_zero

theorem example_13_77 (f : p886_l14) :
    IsFixedPt p886_l19 f ↔ f = 0 := by
  have hz : IsFixedPt p886_l19 0 := primitiveZero (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  exact ⟨fun hf => p887_l40.fixedPoint_unique' hf hz, by rintro rfl; exact hz⟩

abbrev ZeroAloneSolvesHalfIntervalIntegralEquation := example_13_77

theorem p887_l50 (hb : 0 ≤ b) (n : ℕ) (x : Icc (0 : ℝ) b) :
    ((example_13_23 hb)^[n] 1) x = x.val ^ n / (Nat.factorial n : ℝ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (∫ t in (0 : ℝ)..x.val, IccExtend hb ((example_13_23 hb)^[n] 1) t) = _
    calc
      _ = ∫ t in (0 : ℝ)..x.val, t ^ n / (Nat.factorial n : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le x.property.1] at ht
        have ht' : t ∈ Icc 0 b := ⟨ht.1, ht.2.trans x.property.2⟩
        rw [IccExtend_of_mem hb _ ht']
        exact ih ⟨t, ht'⟩
      _ = _ := by
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

abbrev IteratedPrimitiveOfOneIsDividedPower := @p887_l50

theorem p887_l55 (f : p886_l14) :
    Tendsto (fun n => p886_l19^[n] f) atTop (𝓝 0) ∧
    TendstoUniformly (fun n x => (p886_l19^[n] f) x) (fun _ => 0) atTop := by
  have h := (lemma_13_73 p887_l40 f 0).mp ((example_13_77 0).mpr rfl)
  exact ⟨h, (continuousUniform13 _ _).mp h⟩

abbrev AllHalfIntervalPrimitiveOrbitsVanishUniformly := p887_l55

theorem p887_l55_powers :
    TendstoUniformly (fun n : ℕ => fun x : Icc (0 : ℝ) (1 / 2) =>
      x.val ^ n / (Nat.factorial n : ℝ)) (fun _ => 0) atTop := by
  simpa only [p886_l19, p887_l50] using (p887_l55 1).2

abbrev DividedPowersVanishUniformlyOnHalfInterval := p887_l55_powers

private theorem primitiveDiff (hb : 0 ≤ b) (f g : ContinuousIntervalMaps 0 b)
    (x : Icc (0 : ℝ) b) :
    example_13_23 hb f x - example_13_23 hb g x =
      ∫ t in (0 : ℝ)..x.val, IccExtend hb f t - IccExtend hb g t := by
  have hf : Continuous (IccExtend hb f) := continuous_IccExtend_iff.mpr f.continuous
  have hg : Continuous (IccExtend hb g) := continuous_IccExtend_iff.mpr g.continuous
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rfl

private theorem iterateDiff (n : ℕ) (f g : p886_l14) :
    p886_l19^[n] (f - g) = p886_l19^[n] f - p886_l19^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, iterate_succ_apply]
    have h : p886_l19 (f - g) = p886_l19 f - p886_l19 g := by
      apply ContinuousMap.ext
      intro x
      exact (primitiveDiff (by norm_num) f g x).symm
    rw [h]
    exact ih (p886_l19 f) (p886_l19 g)

abbrev p888_l24 : p886_l14 :=
  ⟨fun x => Real.exp x.val, Real.continuous_exp.comp continuous_subtype_val⟩

abbrev ExponentialInitialApproximation := p888_l24

abbrev p888_l26 : p886_l14 :=
  ⟨fun x => Real.sin x.val, Real.continuous_sin.comp continuous_subtype_val⟩

abbrev SineInitialApproximation := p888_l26

private def cosStart : p886_l14 :=
  ⟨fun x => Real.cos x.val, Real.continuous_cos.comp continuous_subtype_val⟩

private theorem restrictPrimitive (f : p886_l14) (g : ℝ → ℝ)
    (he : ∀ x : Icc (0 : ℝ) (1 / 2), f x = g x.val) (x : Icc (0 : ℝ) (1 / 2)) :
    p886_l19 f x = ∫ t in (0 : ℝ)..x.val, g t := by
  change (∫ t in (0 : ℝ)..x.val, IccExtend (show (0 : ℝ) ≤ 1 / 2 by norm_num) f t) = _
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le x.property.1] at ht
  have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans x.property.2⟩
  rw [IccExtend_of_mem (by norm_num) f ht']
  exact he ⟨t, ht'⟩

private theorem expStep : p886_l19 p888_l24 = p888_l24 - 1 := by
  apply ContinuousMap.ext
  intro x
  rw [restrictPrimitive p888_l24 Real.exp (fun _ => rfl), integral_exp, Real.exp_zero] <;> rfl

theorem exercise_13_9_7_exp :
    ¬ IsFixedPt p886_l19 p888_l24 ∧
    (∀ n : ℕ, ∀ x : Icc (0 : ℝ) (1 / 2), (p886_l19^[n] p888_l24) x =
      Real.exp x.val - ∑ k ∈ Finset.range n, x.val ^ k / (Nat.factorial k : ℝ)) ∧
    TendstoUniformly (fun n x => (p886_l19^[n] p888_l24) x) (fun _ => 0) atTop := by
  refine ⟨?_, ?_, (p887_l55 _).2⟩
  · intro h
    have hx := congrArg (fun f : p886_l14 => f ⟨0, le_rfl, by norm_num⟩)
      ((example_13_77 _).mp h)
    change Real.exp 0 = 0 at hx
    simp at hx
  · intro n x
    induction n with
    | zero => simp [p888_l24]
    | succ n ih =>
      rw [iterate_succ_apply, expStep, iterateDiff, Finset.sum_range_succ]
      change (p886_l19^[n] p888_l24) x - (p886_l19^[n] 1) x = _
      rw [ih, show (p886_l19^[n] 1) x = x.val ^ n / (Nat.factorial n : ℝ)
        from p887_l50 (by norm_num) n x]
      ring

abbrev ExponentialIteratesAreTaylorRemainders := exercise_13_9_7_exp

/-- The pair stores the sine and cosine iterates. Its update is purely
algebraic: the first component after two steps is `x^(n+1)/(n+1)! - sₙ`. -/
def p888_l26_pair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Real.sin x, Real.cos x)
  | n + 1 => (x ^ n / (Nat.factorial n : ℝ) - (p888_l26_pair x n).2, (p888_l26_pair x n).1)

abbrev SineCosineApproximationRecursion := p888_l26_pair

theorem exercise_13_9_7_sin :
    (∀ n : ℕ, ∀ x : Icc (0 : ℝ) (1 / 2),
      (p886_l19^[n] p888_l26) x = (p888_l26_pair x.val n).1) ∧
    TendstoUniformly (fun n x => (p886_l19^[n] p888_l26) x) (fun _ => 0) atTop := by
  have hs : p886_l19 p888_l26 = 1 - cosStart := by
    apply ContinuousMap.ext
    intro x
    rw [restrictPrimitive p888_l26 Real.sin (fun _ => rfl), integral_sin, Real.cos_zero] <;> rfl
  have hc : p886_l19 cosStart = p888_l26 := by
    apply ContinuousMap.ext
    intro x
    rw [restrictPrimitive cosStart Real.cos (fun _ => rfl), integral_cos, Real.sin_zero, sub_zero]
    <;> rfl
  have hp (n : ℕ) (x : Icc (0 : ℝ) (1 / 2)) :
      (p886_l19^[n] p888_l26) x = (p888_l26_pair x.val n).1 ∧
      (p886_l19^[n] cosStart) x = (p888_l26_pair x.val n).2 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply, iterate_succ_apply, hs, hc, iterateDiff, p888_l26_pair]
      refine ⟨?_, ih.1⟩
      change (p886_l19^[n] 1) x - (p886_l19^[n] cosStart) x =
        x.val ^ n / (Nat.factorial n : ℝ) - (p888_l26_pair x.val n).2
      exact congrArg₂ (· - ·) (p887_l50 (by norm_num) n x) ih.2
  exact ⟨fun n x => (hp n x).1, (p887_l55 _).2⟩

abbrev SineIteratesByAlternatingDividedPowers := exercise_13_9_7_sin

abbrev p888_l28 : ContinuousIntervalMaps 0 1 → ContinuousIntervalMaps 0 1 :=
  example_13_23 zero_le_one

abbrev UnitIntervalPrimitive := p888_l28

theorem exercise_13_9_8_a : ¬ ∃ K, ContractingWith K p888_l28 := by
  rintro ⟨K, hk⟩
  let x : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hz : p888_l28 0 = 0 := primitiveZero zero_le_one
  have ho : p888_l28 1 x = 1 := by
    simpa only [x, p888_l28, iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      using p887_l50 zero_le_one 1 x
  have h := (ContinuousMap.dist_apply_le_dist (f := p888_l28 1) (g := p888_l28 0) x).trans
    (hk.dist_le_mul 1 0)
  rw [hz, ho] at h
  letI : Nonempty (Icc (0 : ℝ) 1) := ⟨x⟩
  exact (not_le.mpr (NNReal.coe_lt_one.mpr hk.1)) (by simpa using h)

abbrev IntegrationOnUnitIntervalIsNotContracting := exercise_13_9_8_a

private theorem pointwiseBound (f g : ContinuousIntervalMaps 0 1) (x : Icc (0 : ℝ) 1) :
    dist (p888_l28 f x) (p888_l28 g x) ≤ x.val * dist f g := by
  rw [dist_eq_norm, p888_l28, primitiveDiff]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := x.val) (C := dist f g)
    (f := fun t => IccExtend zero_le_one f t - IccExtend zero_le_one g t)
    (fun t _ => by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (projIcc 0 1 zero_le_one t))
  rwa [sub_zero, abs_of_nonneg x.property.1, mul_comm] at h

theorem exercise_13_9_8_b : ContractingWith (1 / 2) p888_l28^[2] := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  apply (ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro x
  change dist (example_13_23 zero_le_one (p888_l28 f) x)
    (example_13_23 zero_le_one (p888_l28 g) x) ≤ _
  rw [dist_eq_norm, primitiveDiff]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => t * dist f g)
    x.property.1 ?_ ((continuous_id.mul continuous_const).intervalIntegrable _ _)).trans ?_
  · refine Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans x.property.2⟩
    rw [IccExtend_of_mem zero_le_one _ ht', IccExtend_of_mem zero_le_one _ ht', ← dist_eq_norm]
    exact pointwiseBound f g ⟨t, ht'⟩
  · rw [intervalIntegral.integral_mul_const, integral_id]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    push_cast
    nlinarith [x.property.1, x.property.2]

abbrev TwiceIntegratingContractsOnTheUnitInterval := exercise_13_9_8_b

theorem exercise_13_9_8_c (f : ContinuousIntervalMaps 0 1) :
    IsFixedPt p888_l28 f ↔ f = 0 := by
  have hz : IsFixedPt p888_l28 0 := primitiveZero zero_le_one
  exact ⟨fun hf => exercise_13_9_8_b.fixedPoint_unique' (hf.iterate 2) (hz.iterate 2),
    by rintro rfl; exact hz⟩

abbrev UnitIntervalPrimitiveFixesOnlyZero := exercise_13_9_8_c

theorem note_348 :
    (¬ ∃ K, ContractingWith K p888_l28) ∧ ContractingWith (1 / 2) p888_l28^[2] ∧
    ∃! f, IsFixedPt p888_l28 f :=
  ⟨exercise_13_9_8_a, exercise_13_9_8_b, 0, primitiveZero zero_le_one,
    fun f => (exercise_13_9_8_c f).mp⟩

abbrev PrimitiveAndItsSquareHaveDifferentContractionBehavior := note_348

end Bruckner.ElementaryRealAnalysis.Chapter13
