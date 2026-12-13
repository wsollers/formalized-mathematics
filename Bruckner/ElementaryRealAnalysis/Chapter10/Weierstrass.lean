import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Bruckner.ElementaryRealAnalysis.Chapter10.Fejer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §10.8.4. From Fejér means of the even lift to ordinary polynomials.
The zero-frequency cosine term includes the Fourier normalization factor `1/2`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Real Set
open Polynomial (C X)

private theorem prefixMultiplicity (u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), u j) =
      ∑ j ∈ Finset.range (n + 1), ((n : ℝ) + 1 - j) * u j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ih, Finset.sum_range_succ u (n + 1),
      ← add_assoc, ← Finset.sum_add_distrib]
    conv => rhs; rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_succ]
      ring
    · simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]; ring

private theorem fejerExpansion (f : ℝ → ℝ) (n : ℕ) :
    ∃ a b : ℕ → ℝ, (∀ j, SineCoeff f j = 0 → b j = 0) ∧
      ∀ t : ℝ, FejerMean f n t = ∑ j ∈ Finset.range (n + 1),
        (a j * cos (j * t) + b j * sin (j * t)) := by
  let A (j : ℕ) := if j = 0 then CosineCoeff f 0 / 2 else CosineCoeff f j
  let w (j : ℕ) := ((n : ℝ) + 1 - j) / ((n : ℝ) + 1)
  refine ⟨fun j => w j * A j, fun j => w j * SineCoeff f j, ?_, ?_⟩
  · intro j hj
    dsimp only
    rw [hj, mul_zero]
  · intro t
    let u (j : ℕ) := A j * cos (j * t) + SineCoeff f j * sin (j * t)
    have h (k : ℕ) : FourierPartial f k t = ∑ j ∈ Finset.range (k + 1), u j := by
      conv => rhs; rw [Finset.sum_range_succ', add_comm]
      simp [u, A, FourierPartial, definition_10_35, TrigPartial, p652_l07]
    change (∑ k ∈ Finset.range (n + 1), FourierPartial f k t) / ((n : ℝ) + 1) = _
    simp only [h]
    rw [prefixMultiplicity u n, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u, w]
    ring

theorem p660_l32 {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, |f t - FejerMean f n t| < ε := by
  obtain ⟨N, hN⟩ := (Chapter09.definition_9_9_iff ..).mp (fejerPeriodic hc hp) ε hε
  refine ⟨N, fun n hn t => ?_⟩
  rw [abs_sub_comm]
  exact hN n hn t (mem_univ _)

abbrev PeriodicFejerMeansEventuallyApproximateEverywhere := @p660_l32

theorem p660_l17 {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a b : ℕ → ℝ, ∀ t : ℝ,
      |f t - ∑ j ∈ Finset.range (n + 1), (a j * cos (j * t) + b j * sin (j * t))| < ε := by
  obtain ⟨n, hn⟩ := p660_l32 hc hp hε
  obtain ⟨a, b, _, h⟩ := fejerExpansion f n
  refine ⟨n, a, b, fun t => ?_⟩
  rw [← h t]
  exact hn n le_rfl t

abbrev ContinuousPeriodicFunctionsAdmitTrigonometricApproximation := @p660_l17

theorem p660_l30 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (fun t => f (|cos t|)) ∧
      Function.Periodic (fun t => f (|cos t|)) (2 * π) ∧
      Function.Even (fun t => f (|cos t|)) := by
  refine ⟨hf.comp_continuous (continuous_abs.comp continuous_cos)
      (fun t => ⟨abs_nonneg _, abs_cos_le_one t⟩),
    fun t => ?_, fun t => ?_⟩
  · dsimp only
    rw [cos_add_two_pi]
  · dsimp only
    rw [cos_neg]

abbrev AbsoluteCosineLiftIsContinuousPeriodicAndEven := @p660_l30

theorem p661_l04 {f : ℝ → ℝ} (he : Function.Even f) (j : ℕ) : SineCoeff f j = 0 := by
  let g (t : ℝ) := f t * sin (j * t)
  have hg : (fun t => g (-t)) = fun t => -g t := by
    funext t
    simp only [g, he t, mul_neg, sin_neg]
  have hi := intervalIntegral.integral_comp_neg (a := -π) (b := π) g
  rw [hg, intervalIntegral.integral_neg, neg_neg] at hi
  have hz : (∫ t in -π..π, g t) = 0 := by linarith
  change (1 / π) * (∫ t in -π..π, g t) = 0
  rw [hz, mul_zero]

abbrev EvenFunctionsHaveZeroFourierSineCoefficients := @p661_l04

theorem p661_l06 {f : ℝ → ℝ} (he : Function.Even f) (n : ℕ) :
    ∃ c : ℕ → ℝ, ∀ t : ℝ,
      FejerMean f n t = ∑ j ∈ Finset.range (n + 1), c j * cos (j * t) := by
  obtain ⟨a, b, hb, h⟩ := fejerExpansion f n
  have hz (j : ℕ) : b j = 0 := hb j (p661_l04 he j)
  exact ⟨a, fun t => by simpa only [hz, zero_mul, add_zero] using h t⟩

abbrev EvenFejerMeansAreCosinePolynomials := @p661_l06

/-- Equation (13) holds on the entire real line, not just one period. -/
theorem p661_l13 {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    (he : Function.Even f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ c : ℕ → ℝ, ∀ t : ℝ,
      |f t - ∑ j ∈ Finset.range (n + 1), c j * cos (j * t)| < ε := by
  obtain ⟨n, hn⟩ := p660_l32 hc hp hε
  obtain ⟨c, h⟩ := p661_l06 he n
  refine ⟨n, c, fun t => ?_⟩
  rw [← h t]
  exact hn n le_rfl t

abbrev UniformCosineApproximationOfEvenPeriodicFunctions := @p661_l13

abbrev p661_l45 (j : ℕ) : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (j : ℤ)

abbrev ChebyshevPolynomial := p661_l45

theorem p661_l25 (j : ℕ) :
    (ChebyshevPolynomial j).natDegree = j ∧
      ∀ t : ℝ, (ChebyshevPolynomial j).eval (cos t) = cos (j * t) := by
  constructor
  · simp only [ChebyshevPolynomial, p661_l45, Polynomial.Chebyshev.natDegree_T,
      Int.natAbs_natCast]
  · intro t
    simpa only [ChebyshevPolynomial, p661_l45, Int.cast_natCast] using
      Polynomial.Chebyshev.T_real_cos t (j : ℤ)

abbrev DegreeAndMultipleAngleIdentityOfChebyshevPolynomials := p661_l25

theorem exercise_10_8_9 :
    (∀ (j : ℕ) (p : Polynomial ℝ),
      (∀ t : ℝ, p.eval (cos t) = cos (j * t)) ↔ p = ChebyshevPolynomial j) ∧
    ChebyshevPolynomial 0 = 1 ∧ ChebyshevPolynomial 1 = X ∧
    (∀ n : ℕ, ChebyshevPolynomial (n + 2) =
      2 * X * ChebyshevPolynomial (n + 1) - ChebyshevPolynomial n) ∧
    ChebyshevPolynomial 2 = 2 * X ^ 2 - 1 ∧
    ChebyshevPolynomial 3 = 4 * X ^ 3 - 3 * X ∧
    ChebyshevPolynomial 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 ∧
    ChebyshevPolynomial 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X := by
  have h₀ : ChebyshevPolynomial 0 = 1 := by simp [ChebyshevPolynomial, p661_l45]
  have h₁ : ChebyshevPolynomial 1 = X := by simp [ChebyshevPolynomial, p661_l45]
  have hr (n : ℕ) : ChebyshevPolynomial (n + 2) =
      2 * X * ChebyshevPolynomial (n + 1) - ChebyshevPolynomial n := by
    simpa only [ChebyshevPolynomial, p661_l45, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
  have h₂ : ChebyshevPolynomial 2 = 2 * X ^ 2 - 1 := by
    calc
      _ = 2 * X * ChebyshevPolynomial 1 - ChebyshevPolynomial 0 := hr 0
      _ = _ := by rw [h₀, h₁]; ring
  have h₃ : ChebyshevPolynomial 3 = 4 * X ^ 3 - 3 * X := by
    calc
      _ = 2 * X * ChebyshevPolynomial 2 - ChebyshevPolynomial 1 := hr 1
      _ = _ := by rw [h₁, h₂]; ring
  have h₄ : ChebyshevPolynomial 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
    calc
      _ = 2 * X * ChebyshevPolynomial 3 - ChebyshevPolynomial 2 := hr 2
      _ = _ := by rw [h₂, h₃]; ring
  refine ⟨?_, h₀, h₁, hr, h₂, h₃, h₄, ?_⟩
  · intro j p
    constructor
    · intro h
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Icc_infinite (neg_lt_self (one_pos : (0 : ℝ) < 1))).mono ?_
      intro x hx
      have hx' := cos_arccos hx.1 hx.2
      simpa only [Set.mem_setOf_eq, hx'] using
        (h (arccos x)).trans ((p661_l25 j).2 (arccos x)).symm
    · rintro rfl
      exact (p661_l25 j).2
  · calc
      _ = 2 * X * ChebyshevPolynomial 4 - ChebyshevPolynomial 3 := hr 3
      _ = _ := by rw [h₃, h₄]; ring

abbrev ChebyshevCharacterizationRecurrenceAndFirstSix := exercise_10_8_9

theorem p661_l26 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |f x - p.eval x| < ε := by
  obtain ⟨hc, hp, he⟩ := p660_l30 hf
  obtain ⟨n, c, h⟩ := p661_l13 hc hp he hε
  refine ⟨∑ j ∈ Finset.range (n + 1), C (c j) * ChebyshevPolynomial j, fun x hx => ?_⟩
  have hx' := cos_arccos (show -1 ≤ x by linarith [hx.1]) hx.2
  have hT (j : ℕ) : (ChebyshevPolynomial j).eval x = cos (j * arccos x) := by
    simpa only [hx'] using (p661_l25 j).2 (arccos x)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hT,
    hx', abs_of_nonneg hx.1] using h (arccos x)

abbrev WeierstrassApproximationOnUnitInterval := @p661_l26

theorem exercise_10_8_8
    (hunit : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ∀ δ : ℝ, 0 < δ → ∃ p : Polynomial ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |g t - p.eval t| < δ)
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc a b, |f x - p.eval x| < ε := by
  by_cases hab : a < b
  · have hd : 0 < b - a := sub_pos.mpr hab
    let g (t : ℝ) := a + t * (b - a)
    have hg : Continuous g := continuous_const.add (continuous_id.mul continuous_const)
    have hm : MapsTo g (Icc 0 1) (Icc a b) := by
      intro t ht
      change a ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ b
      exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hd.le),
        by linarith [mul_le_of_le_one_left hd.le ht.2]⟩
    obtain ⟨p, hp⟩ := hunit (fun t => f (g t)) (hf.comp' hg.continuousOn hm) ε hε
    refine ⟨p.comp ((X - C a) * C ((b - a)⁻¹)), fun x hx => ?_⟩
    have ht : (x - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le, (div_le_one hd).mpr (sub_le_sub_right hx.2 a)⟩
    have hback : g ((x - a) / (b - a)) = x := by
      unfold g
      rw [div_mul_cancel₀ _ hd.ne']
      ring
    have hpx : |f (g ((x - a) / (b - a))) - p.eval ((x - a) / (b - a))| < ε := hp _ ht
    rw [hback] at hpx
    simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv] using hpx
  · refine ⟨C (f a), fun x hx => ?_⟩
    have hx' : x = a := le_antisymm (hx.2.trans (le_of_not_gt hab)) hx.1
    rwa [hx', Polynomial.eval_C, sub_self, abs_zero]

abbrev AffineReductionOfPolynomialApproximationToUnitInterval := @exercise_10_8_8

theorem theorem_10_37 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc a b, |f x - p.eval x| < ε :=
  exercise_10_8_8 (fun _ hg _ hδ => p661_l26 hg hδ) hf hε

abbrev WeierstrassApproximationTheorem := @theorem_10_37

private theorem uniformPolynomialLimit_iff (f : ℝ → ℝ) (D : Set ℝ) :
    (∃ p : ℕ → Polynomial ℝ, Chapter09.UniformLimitOn (fun n x => (p n).eval x) f D) ↔
      ∀ ε : ℝ, 0 < ε → ∃ q : Polynomial ℝ, ∀ x ∈ D, |f x - q.eval x| < ε := by
  constructor
  · rintro ⟨p, hp⟩ ε hε
    obtain ⟨N, hN⟩ := (Chapter09.definition_9_9_iff ..).mp hp ε hε
    refine ⟨p N, fun x hx => ?_⟩
    rw [abs_sub_comm]
    exact hN N le_rfl x hx
  · intro h
    have hh (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
    choose p hp using hh
    refine ⟨p, (Chapter09.definition_9_9_iff ..).mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [abs_sub_comm]
    exact (hp n x hx).trans (hN n hn)

theorem exercise_10_8_10 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ p : ℕ → Polynomial ℝ,
      Chapter09.UniformLimitOn (fun n x => (p n).eval x) f (Icc a b) :=
  (uniformPolynomialLimit_iff f (Icc a b)).mpr fun _ hε => theorem_10_37 hf hε

abbrev ContinuousFunctionsOnCompactIntervalsAreUniformPolynomialLimits := @exercise_10_8_10

end Bruckner.ElementaryRealAnalysis.Chapter10
