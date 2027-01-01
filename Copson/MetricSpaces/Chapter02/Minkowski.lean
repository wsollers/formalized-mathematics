import Copson.MetricSpaces.Chapter02.Holder

noncomputable section
open Finset
namespace Copson.MetricSpaces.Chapter02

variable {n : ℕ} {x y : Fin n → ℝ} {p q : ℝ}

theorem p031_l21 (exponent : 1 < p) (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i) :
    ∑ i, (x i + y i) ^ p =
      (∑ i, x i * (x i + y i) ^ (p - 1)) + ∑ i, y i * (x i + y i) ^ (p - 1) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_mul, mul_comm, ← Real.rpow_add_one' (add_nonneg (first i) (second i))
    (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
abbrev SplitPowerSum := @p031_l21

theorem p031_l22 (conjugate : p.HolderConjugate q)
    (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i) :
    ∑ i, (x i + y i) ^ p ≤
      ((∑ i, x i ^ p) ^ (1 / p) + (∑ i, y i ^ p) ^ (1 / p)) *
        (∑ i, (x i + y i) ^ (q * (p - 1))) ^ (1 / q) := by
  have nonnegative (i) := add_nonneg (first i) (second i)
  have weights (i) := Real.rpow_nonneg (nonnegative i) (p - 1)
  rw [p031_l21 conjugate.lt first second, add_mul, mul_comm q (p - 1)]
  simp_rw [Real.rpow_mul (nonnegative _) (p - 1) q]
  exact add_le_add (p031_l12 conjugate first weights) (p031_l12 conjugate second weights)
abbrev TwoHolderBounds := @p031_l22

theorem p032_l02 (conjugate : p.HolderConjugate q) :
    q * (p - 1) = p ∧ 1 - q⁻¹ = p⁻¹ :=
  ⟨(mul_comm _ _).trans conjugate.sub_one_mul_conj, conjugate.symm.one_sub_inv⟩
abbrev ConjugateIdentities := @p032_l02

theorem p032_l03 (exponent : 1 < p) (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i) :
    (∑ i, (x i + y i) ^ p) ^ (1 / p) ≤
      (∑ i, x i ^ p) ^ (1 / p) + (∑ i, y i ^ p) ^ (1 / p) :=
  Real.Lp_add_le_of_nonneg univ exponent.le (fun i _ => first i) (fun i _ => second i)
abbrev FiniteMinkowski := @p032_l03

theorem p032_l04_counterexample :
    ∃ x y : Fin 1 → ℝ, (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
      (∑ i, (x i + y i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        (∑ i, x i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) + (∑ i, y i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ∧
      ¬ ∃ factor : ℝ, ∀ i, x i = factor * y i := by
  refine ⟨fun _ => 1, fun _ => 0, by simp, ?_, ?_⟩
  · norm_num [Real.zero_rpow]
  · rintro ⟨factor, relation⟩
    have impossible := relation 0
    norm_num at impossible
abbrev MinkowskiZeroSecondCounterexample := p032_l04_counterexample

private def magnitude (p : ℝ) (x : Fin n → ℝ) := (∑ i, x i ^ p) ^ (1 / p)

private lemma normalizedPowers (positive : 0 < p) (nonnegative : ∀ i, 0 ≤ x i)
    (active : ∃ i, 0 < x i) : ∑ i, (x i / magnitude p x) ^ p = 1 := by
  have total := positivePowerSum nonnegative active p
  have scale : 0 < magnitude p x := Real.rpow_pos_of_pos total _
  simp_rw [Real.div_rpow (nonnegative _) scale.le, ← sum_div]
  unfold magnitude
  rw [one_div, Real.rpow_inv_rpow total.le positive.ne', div_self total.ne']

private lemma scaleMagnitude (positive : 0 < p) (nonnegative : ∀ i, 0 ≤ x i)
    {factor : ℝ} (scale : 0 ≤ factor) :
    magnitude p (fun i => factor * x i) = factor * magnitude p x := by
  unfold magnitude
  simp_rw [Real.mul_rpow scale (nonnegative _), ← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg scale _)
      (sum_nonneg fun i _ => Real.rpow_nonneg (nonnegative i) p),
    one_div, Real.rpow_rpow_inv scale positive.ne']

private lemma equalityForcesShares (exponent : 1 < p)
    (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i)
    (activeX : ∃ i, 0 < x i) (activeY : ∃ i, 0 < y i)
    (equal : magnitude p (x + y) = magnitude p x + magnitude p y) :
    ∀ i, x i / magnitude p x = y i / magnitude p y := by
  have positive := zero_lt_one.trans exponent
  have leftPos : 0 < magnitude p x := Real.rpow_pos_of_pos (positivePowerSum first activeX p) _
  have rightPos : 0 < magnitude p y := Real.rpow_pos_of_pos (positivePowerSum second activeY p) _
  have totalPos := add_pos leftPos rightPos
  let leftWeight := magnitude p x / (magnitude p x + magnitude p y)
  let rightWeight := magnitude p y / (magnitude p x + magnitude p y)
  have weights : leftWeight + rightWeight = 1 := by
    unfold leftWeight rightWeight
    rw [← add_div, div_self totalPos.ne']
  let normalizedX i := x i / magnitude p x
  let normalizedY i := y i / magnitude p y
  let mixture i := leftWeight * normalizedX i + rightWeight * normalizedY i
  have mixtureEq (i) : mixture i = (x + y) i / magnitude p (x + y) := by
    unfold mixture leftWeight rightWeight normalizedX normalizedY
    rw [equal, Pi.add_apply]
    field_simp <;> ring
  have positiveMixture : ∃ i, 0 < (x + y) i := by
    obtain ⟨i, larger⟩ := activeX
    exact ⟨i, add_pos_of_pos_of_nonneg larger (second i)⟩
  have total : (∑ i, mixture i ^ p) = 1 := by
    simp_rw [mixtureEq]
    exact normalizedPowers positive (x := x + y) (fun i => add_nonneg (first i) (second i))
      positiveMixture
  let average i := leftWeight * normalizedX i ^ p + rightWeight * normalizedY i ^ p
  have averageTotal : (∑ i, average i) = 1 := by
    unfold average normalizedX normalizedY
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, normalizedPowers positive first activeX,
      normalizedPowers positive second activeY, mul_one, mul_one, weights]
  have strict (i) (different : normalizedX i ≠ normalizedY i) : mixture i ^ p < average i :=
    (strictConvexOn_rpow exponent).2
      (show normalizedX i ∈ Set.Ici 0 from div_nonneg (first i) leftPos.le)
      (show normalizedY i ∈ Set.Ici 0 from div_nonneg (second i) rightPos.le)
      different (div_pos leftPos totalPos) (div_pos rightPos totalPos) weights
  have comparison (i) : mixture i ^ p ≤ average i := by
    by_cases same : normalizedX i = normalizedY i
    · unfold mixture average
      rw [same, ← add_mul, ← add_mul, weights, one_mul, one_mul]
    · exact (strict i same).le
  intro i
  by_contra different
  exact (strict i different).ne ((sum_eq_sum_iff_of_le fun j _ => comparison j).mp
    (total.trans averageTotal.symm) i (mem_univ _))

-- `active` (a nonzero second sequence) added because of Errata Copson-011.
theorem p032_l04_corrected (exponent : 1 < p)
    (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i) (active : ∃ i, 0 < y i) :
    (∑ i, (x i + y i) ^ p) ^ (1 / p) =
      (∑ i, x i ^ p) ^ (1 / p) + (∑ i, y i ^ p) ^ (1 / p) ↔
        ∃ factor : ℝ, ∀ i, x i = factor * y i := by
  have positive := zero_lt_one.trans exponent
  change magnitude p (x + y) = magnitude p x + magnitude p y ↔ _
  constructor
  · intro equal
    by_cases activeX : ∃ i, 0 < x i
    · have leftPos : 0 < magnitude p x := Real.rpow_pos_of_pos (positivePowerSum first activeX p) _
      have rightPos : 0 < magnitude p y := Real.rpow_pos_of_pos (positivePowerSum second active p) _
      refine ⟨magnitude p x / magnitude p y, fun i => ?_⟩
      have same := equalityForcesShares exponent first second activeX active equal i
      rw [div_mul_eq_mul_div, eq_div_iff rightPos.ne', mul_comm (magnitude p x)]
      exact (div_eq_div_iff leftPos.ne' rightPos.ne').mp same
    · push_neg at activeX
      exact ⟨0, fun i => by rw [zero_mul]; exact le_antisymm (activeX i) (first i)⟩
  · rintro ⟨factor, relation⟩
    obtain ⟨i, positiveY⟩ := active
    have scale : 0 ≤ factor := by
      by_contra! negative
      exact (first i).not_gt ((relation i).trans_lt (mul_neg_of_neg_of_pos negative positiveY))
    have sumEq : x + y = fun j => (factor + 1) * y j := by
      funext j
      rw [Pi.add_apply, relation, add_mul, one_mul]
    rw [sumEq, funext relation, scaleMagnitude positive second (add_nonneg scale zero_le_one),
      scaleMagnitude positive second scale]
    ring
abbrev MinkowskiEqualityWithActiveSecond := @p032_l04_corrected

theorem p032_l06 (x y : Fin n → ℝ) :
    (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 :=
  sum_mul_sq_le_sq_mul_sq univ x y
abbrev SquaredCauchy := @p032_l06

theorem p032_l08 (x y : Fin n → ℝ) :
    Real.sqrt (∑ i, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i, x i ^ 2) + Real.sqrt (∑ i, y i ^ 2) := by
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using
    Real.Lp_add_le univ x y (by norm_num : (1 : ℝ) ≤ 2)
abbrev QuadraticMinkowski := @p032_l08

end Copson.MetricSpaces.Chapter02
