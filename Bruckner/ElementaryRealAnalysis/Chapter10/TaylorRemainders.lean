import Bruckner.ElementaryRealAnalysis.Chapter07.TaylorExamples
import Bruckner.ElementaryRealAnalysis.Chapter07.TaylorFlat
import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Bruckner.ElementaryRealAnalysis.Chapter10.PowerIntegrals
import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExamples
import Bruckner.ElementaryRealAnalysis.Chapter10.TaylorGerms

/-! §10.5.1, PDF 639–641. The prefixes in `OrderedSum` have length `n`;
the Taylor polynomial of degree at most `n` includes the term of degree `n`.
In particular no absolute convergence is implicit at the logarithmic endpoint. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open Chapter03 (OrderedSum PowerSeriesTerms)
open Chapter07 (FlatExponential TaylorPolynomial TaylorRemainder)
open scoped Topology

variable {x : ℝ}

theorem example_10_23 :
    (∀ k : ℕ, (∀ t, HasDerivAt (iteratedDeriv k FlatExponential)
      (iteratedDeriv (k + 1) FlatExponential t) t) ∧
      iteratedDeriv k FlatExponential 0 = 0) ∧
    (∀ k : ℕ, iteratedDeriv k FlatExponential 0 / (k.factorial : ℝ) = 0) ∧
    ∀ x : ℝ, OrderedSum (fun k => iteratedDeriv k FlatExponential 0 /
      (k.factorial : ℝ) * x ^ k) 0 ∧
      (OrderedSum (fun k => iteratedDeriv k FlatExponential 0 /
        (k.factorial : ℝ) * x ^ k) (FlatExponential x) ↔ x = 0) := by
  have h (k : ℕ) : iteratedDeriv k FlatExponential 0 / (k.factorial : ℝ) = 0 := by
    rw [(Chapter07.exercise_7_12_6_a k).2, zero_div]
  refine ⟨Chapter07.exercise_7_12_6_a, h, fun x => ?_⟩
  have hs : OrderedSum (fun k => iteratedDeriv k FlatExponential 0 /
      (k.factorial : ℝ) * x ^ k) 0 := by
    simp only [OrderedSum, Chapter03.definition_3_6, h, zero_mul, Finset.sum_const_zero]
    exact tendsto_const_nhds
  refine ⟨hs, fun hx => ?_, fun hx => ?_⟩
  · by_contra hn
    have he := Chapter03.theorem_3_7 hx hs
    rw [FlatExponential, Chapter07.p493_l19, if_pos hn] at he
    exact (Real.exp_pos _).ne' he
  · rw [show FlatExponential x = 0 by simp [FlatExponential, Chapter07.p493_l19, hx]]
    exact hs

abbrev FlatTaylorSeriesSumsToZeroAndAgreesOnlyAtZero := example_10_23

theorem p639_l22 {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) :
    ¬ RepresentsOn (TaylorCoefficients FlatExponential 0) 0 FlatExponential I := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hI
  obtain ⟨x, hx, hxr⟩ := exists_between hr
  have hi : x ∈ I := hs (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx])
  intro h
  apply hx.ne'
  apply (example_10_23.2.2 x).2.mp
  have ht : OrderedSum (fun k => iteratedDeriv k FlatExponential 0 /
      (k.factorial : ℝ) * (x - 0) ^ k) (FlatExponential x) := h x hi
  simpa only [sub_zero] using ht

abbrev SmoothnessAndConvergenceDoNotGuaranteeRepresentation := @p639_l22

theorem example_10_24_geometric (x : ℝ) :
    OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ k) (1 / (1 + x)) ↔ |x| < 1 := by
  simp only [← mul_pow, neg_one_mul, Chapter03.p146_l47, abs_neg, sub_neg_eq_add,
    eq_self_iff_true, and_true]

abbrev AlternatingGeometricRepresentation := example_10_24_geometric

/-- The lower limit on the first integral is zero, just as on each term. -/
theorem example_10_24_integral_corrected (hx : |x| < 1) :
    Chapter08.OrientedRiemannIntegral (fun t => 1 / (1 + t)) 0 x (Real.log (1 + x)) ∧
    (∫ t in (0 : ℝ)..x, 1 / (1 + t)) = Real.log (1 + x) ∧
    OrderedSum (fun k : ℕ => ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ k * t ^ k)
      (Real.log (1 + x)) ∧
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / (k + 1) * x ^ (k + 1))
      (Real.log (1 + x)) := by
  let a (k : ℕ) := (-1 : ℝ) ^ k
  have hr : RepresentsOn a 0 (fun t => 1 / (1 + t)) (ConvergenceSet a 0) := by
    intro t ht
    obtain ⟨L, hL⟩ := ht
    change OrderedSum (fun k => (-1 : ℝ) ^ k * (t - 0) ^ k) L at hL
    simp only [sub_zero, ← mul_pow, neg_one_mul] at hL
    have hb := ((Chapter03.p146_l47 _ _).mp hL).1
    rw [abs_neg] at hb
    change OrderedSum (fun k => (-1 : ℝ) ^ k * (t - 0) ^ k) _
    simpa only [sub_zero] using (example_10_24_geometric t).mpr hb
  have hm : x ∈ ConvergenceSet a 0 := by
    refine ⟨1 / (1 + x), ?_⟩
    change OrderedSum (fun k => (-1 : ℝ) ^ k * (x - 0) ^ k) _
    simpa only [sub_zero] using (example_10_24_geometric x).mpr hx
  have hi : (∫ t in (0 : ℝ)..x, 1 / (1 + t)) = Real.log (1 + x) := by
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => 1 / t) 1, add_zero,
      integral_one_div_of_pos zero_lt_one (by linarith [(abs_lt.mp hx).1] : 0 < 1 + x),
      div_one]
  obtain ⟨ho, hs⟩ := theorem_10_13 hr hm
  rw [hi] at ho hs
  simp only [sub_zero] at hs
  refine ⟨ho, hi, ?_, hs⟩
  have he (k : ℕ) : (∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ k * t ^ k) =
      a k / (k + 1) * x ^ (k + 1) := by
    simpa only [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
      a, sub_zero] using p629_l23 a 0 x k
  simp_rw [he]
  exact hs

abbrev IntegratingAlternatingGeometricFromZeroGivesLog := @example_10_24_integral_corrected

theorem example_10_24_obstruction :
    (∫ t in (1 : ℝ)..0, 1 / (1 + t)) ≠ Real.log (1 + 0) := by
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_comp_add_left
    (fun t : ℝ => 1 / t) 1, add_zero, one_add_one_eq_two,
    integral_one_div_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 2), div_one, Real.log_one]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

abbrev LowerLimitOneFailsEvenAtZero := example_10_24_obstruction

theorem example_10_24_endpoint :
    OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / (k + 1) * (1 : ℝ) ^ (k + 1))
      (Real.log (1 + 1)) := by
  simpa only [one_pow, mul_one, one_add_one_eq_two] using Chapter03.exercise_3_8_3_premise

abbrev IntegratedAlternatingSeriesAtOne := example_10_24_endpoint

private theorem logSeriesDomain {s : ℝ}
    (h : OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / (k + 1) * x ^ (k + 1)) s) :
    x ∈ Ioc (-1 : ℝ) 1 := by
  have hm : -x ∈ ConvergenceSet (RadiusExamples.InversePower 1) 0 := by
    refine ⟨-s, ?_⟩
    change OrderedSum (PowerSeriesTerms (RadiusExamples.InversePower 1) (-x - 0)) (-s)
    rw [sub_zero, Chapter03.p145_l26 _ 1, Finset.sum_range_one]
    have hz : PowerSeriesTerms (RadiusExamples.InversePower 1) (-x) 0 = 0 := by
      simp [PowerSeriesTerms, Chapter03.p193_l22, RadiusExamples.InversePower]
    rw [hz, sub_zero]
    have he (k : ℕ) : PowerSeriesTerms (RadiusExamples.InversePower 1) (-x) (1 + k) =
        (-1 : ℝ) * ((-1 : ℝ) ^ k / (k + 1) * x ^ (k + 1)) := by
      simp only [PowerSeriesTerms, Chapter03.p193_l22, RadiusExamples.InversePower,
        Nat.add_comm 1 k, if_neg (show k + 1 ≠ 0 by omega), pow_one, Nat.cast_add, Nat.cast_one,
        show -x = (-1 : ℝ) * x by ring, mul_pow, pow_succ]
      ring
    simp_rw [he]
    simpa only [neg_one_mul] using Chapter03.theorem_3_9 h (-1)
  rw [example_10_4.1, mem_Ico] at hm
  constructor <;> linarith [hm.1, hm.2]

theorem example_10_24_corrected (x : ℝ) :
    ((∃ s, OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / (k + 1) * x ^ (k + 1)) s) ↔
      x ∈ Ioc (-1 : ℝ) 1) ∧
    (OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / (k + 1) * x ^ (k + 1))
      (Real.log (1 + x)) ↔ x ∈ Ioc (-1 : ℝ) 1) ∧
    (Tendsto (fun n => TaylorPolynomial (fun t => Real.log (1 + t)) n 0 x)
      atTop (𝓝 (Real.log (1 + x))) ↔ x ∈ Ioc (-1 : ℝ) 1) := by
  have hs (hx : x ∈ Ioc (-1 : ℝ) 1) :
      OrderedSum (fun k : ℕ => (-1 : ℝ) ^ k / (k + 1) * x ^ (k + 1)) (Real.log (1 + x)) := by
    rcases hx.2.lt_or_eq with h | h
    · exact (example_10_24_integral_corrected (abs_lt.mpr ⟨hx.1, h⟩)).2.2.2
    · subst x
      exact example_10_24_endpoint
  refine ⟨⟨fun ⟨_, h⟩ => logSeriesDomain h, fun hx => ⟨_, hs hx⟩⟩,
    ⟨logSeriesDomain, hs⟩, ?_⟩
  simp_rw [Chapter07.exercise_7_12_5_polynomial, ← div_mul_eq_mul_div]
  exact ⟨logSeriesDomain, hs⟩

abbrev ExactConvergenceAndTaylorDomainOfLogOnePlus := example_10_24_corrected

theorem example_10_24_uniform :
    Chapter09.UniformSeriesOn (fun k x => (-1 : ℝ) ^ k / (k + 1) * x ^ (k + 1))
      (fun x => Real.log (1 + x)) (Icc 0 1) := by
  have hu : Chapter09.UniformSeriesOn (fun k _ => (-1 : ℝ) ^ k / (k + 1))
      (fun _ => Real.log 2) (Icc 0 1) := by
    refine (Chapter09.definition_9_9_iff ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp Chapter03.exercise_3_8_3_premise ε hε)
    exact ⟨N, fun n hn _ _ => by simpa only [Real.dist_eq] using hN n hn⟩
  obtain ⟨g, hg⟩ := Chapter09.exercise_9_3_26 (B := fun k y => y ^ (k + 1)) (M := 1) hu
    (fun _ hy => Or.inr fun _ _ h => (p626_l33 hy).1 (Nat.succ_le_succ h))
    (fun k _ hy => (p626_l33 hy).2.1 (k + 1))
  exact hg.congr_right fun y hy => tendsto_nhds_unique (hg.tendsto_at hy)
    ((example_10_24_corrected y).2.1.mpr ⟨by linarith [hy.1], hy.2⟩)

abbrev LogOnePlusExpansionUniformOnClosedUnitSegment := example_10_24_uniform

abbrev p640_l30 := TaylorPolynomial
abbrev TaylorPolynomialThroughDegree := p640_l30

abbrev p640_l37 := TaylorRemainder
abbrev TaylorRemainderAfterDegree := p640_l37

theorem p640_l30_formula (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    TaylorPolynomial f n c x = Chapter09.FunctionPartialSum
      (CenteredTerms (TaylorCoefficients f c) c) (n + 1) x ∧
    f x = TaylorPolynomial f n c x + TaylorRemainder f n c x :=
  ⟨Chapter07.p489_l19 f n c x, Chapter07.p489_l11 f n c x⟩

abbrev DegreeNTaylorPolynomialIsTheFirstNSuccessorTerms := p640_l30_formula

theorem p640_l38_point (f : ℝ → ℝ) (c x : ℝ) :
    OrderedSum (fun k => iteratedDeriv k f c / (k.factorial : ℝ) * (x - c) ^ k) (f x) ↔
      Tendsto (fun n => TaylorRemainder f n c x) atTop (𝓝 0) := by
  rw [Chapter03.p143_l06]
  simp_rw [← Chapter07.p489_l19]
  have hc : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
  constructor
  · intro h
    simpa only [TaylorRemainder, Chapter07.p490_l29, sub_self] using hc.sub h
  · intro h
    simpa only [TaylorRemainder, Chapter07.p490_l29, sub_sub_cancel, sub_zero] using hc.sub h

abbrev TaylorSumAtPointIffRemainderVanishes := p640_l38_point

theorem p640_l38 (f : ℝ → ℝ) (c : ℝ) (I : Set ℝ) :
    RepresentsOn (TaylorCoefficients f c) c f I ↔
      Chapter09.PointwiseLimitOn (fun n => TaylorRemainder f n c) (fun _ => 0) I :=
  ⟨fun h x hx => (p640_l38_point f c x).mp (h x hx),
    fun h x hx => (p640_l38_point f c x).mpr (h x hx)⟩

abbrev TaylorRepresentationIffPointwiseRemainderVanishes := p640_l38

theorem example_10_25_polynomial_corrected (n : ℕ) (x : ℝ) :
    TaylorPolynomial (fun t => (1 - t)⁻¹) n 0 x = ∑ k ∈ Finset.range (n + 1), x ^ k := by
  rw [Chapter07.p489_l19]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_comp_const_sub k (Inv.inv : ℝ → ℝ) 1]
  dsimp only
  rw [sub_zero, smul_eq_mul,
    iteratedDeriv_eq_iterate, iter_deriv_inv, one_zpow, mul_one, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul, div_self (by positivity : (k.factorial : ℝ) ≠ 0),
    one_mul, sub_zero]

abbrev GeometricTaylorPolynomialCountsTheLinearTermOnce := example_10_25_polynomial_corrected

theorem example_10_25_obstruction :
    TaylorPolynomial (fun t => (1 - t)⁻¹) 2 0 (1 / 2) ≠
      1 + 1 / 2 + 1 / 2 + (1 / 2 : ℝ) ^ 2 := by
  rw [example_10_25_polynomial_corrected]
  norm_num [Finset.sum_range_succ]

abbrev DuplicatingTheLinearTermChangesTheGeometricPolynomial := example_10_25_obstruction

theorem example_10_25_remainder (n : ℕ) (hx : x ≠ 1) :
    TaylorRemainder (fun t => (1 - t)⁻¹) n 0 x = x ^ (n + 1) / (1 - x) ∧
    1 / (1 - x) = (∑ k ∈ Finset.range (n + 1), x ^ k) + x ^ (n + 1) / (1 - x) := by
  rw [TaylorRemainder, Chapter07.p490_l29, example_10_25_polynomial_corrected,
    Chapter03.p146_l35 hx, ← one_div (1 - x)]
  constructor <;> ring

abbrev ExactGeometricTaylorRemainderOffThePole := @example_10_25_remainder

theorem example_10_25_corrected (x : ℝ) :
    (Tendsto (fun n => TaylorRemainder (fun t => (1 - t)⁻¹) n 0 x) atTop (𝓝 0) ↔
      |x| < 1) ∧
    (OrderedSum (fun k => iteratedDeriv k (fun t => (1 - t)⁻¹) 0 /
      (k.factorial : ℝ) * x ^ k) ((1 - x)⁻¹) ↔ x ∈ Ioo (-1 : ℝ) 1) := by
  have h : Tendsto (fun n => TaylorRemainder (fun t => (1 - t)⁻¹) n 0 x)
      atTop (𝓝 0) ↔ |x| < 1 := by
    constructor
    · intro ht
      have hs := (p640_l38_point _ _ _).mpr ht
      rw [Chapter03.p143_l06] at hs
      simp_rw [← Chapter07.p489_l19, example_10_25_polynomial_corrected] at hs
      exact ((Chapter03.p146_l47 x _).mp ((Chapter03.p143_l06 _ _).mpr hs)).1
    · intro hx
      have hn := (abs_lt.mp hx).2.ne
      have he (n : ℕ) := (example_10_25_remainder n hn).1
      simp_rw [he]
      simpa only [zero_div, Function.comp_apply] using
        ((tendsto_pow_atTop_nhds_zero_iff.mpr hx).comp (tendsto_add_atTop_nat 1)).div_const
          (1 - x)
  refine ⟨h, ?_⟩
  simpa only [sub_zero, mem_Ioo, abs_lt] using
    (p640_l38_point (fun t => (1 - t)⁻¹) 0 x).trans h

abbrev GeometricRemainderVanishesExactlyInOpenUnitInterval := example_10_25_corrected

end Bruckner.ElementaryRealAnalysis.Chapter10
