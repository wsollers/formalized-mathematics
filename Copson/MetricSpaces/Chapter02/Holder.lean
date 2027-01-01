import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace Copson.MetricSpaces.Chapter02

theorem p030_l12 : StrictConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi
abbrev LogStrictConcavity := p030_l12

variable {θ a b : ℝ}

theorem p030_l13 (first : 0 < a) (second : 0 < b) (weight : 0 < θ) (below : θ < 1) :
    θ * Real.log a + (1 - θ) * Real.log b ≤ Real.log (θ * a + (1 - θ) * b) ∧
    (θ * Real.log a + (1 - θ) * Real.log b = Real.log (θ * a + (1 - θ) * b) ↔ a = b) := by
  by_cases same : a = b
  · subst b
    rw [show θ * a + (1 - θ) * a = a by ring,
      show θ * Real.log a + (1 - θ) * Real.log a = Real.log a by ring]
    simp
  · have strict : θ * Real.log a + (1 - θ) * Real.log b < Real.log (θ * a + (1 - θ) * b) :=
      p030_l12.2 first second same weight (sub_pos.mpr below) (by ring)
    exact ⟨strict.le, iff_of_false strict.ne same⟩
abbrev LogChordAndEquality := @p030_l13

theorem p030_l16 (first : 0 ≤ a) (second : 0 ≤ b) (weight : 0 < θ) (below : θ < 1) :
    a ^ θ * b ^ (1 - θ) ≤ θ * a + (1 - θ) * b ∧
    (a ^ θ * b ^ (1 - θ) = θ * a + (1 - θ) * b ↔ a = b) :=
  ⟨Real.geom_mean_le_arith_mean2_weighted weight.le (sub_nonneg.mpr below.le) first second
      (by ring),
    Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos weight (sub_pos.mpr below) first second
      (by ring)⟩
abbrev WeightedMeans := @p030_l16

variable {n : ℕ} {x y : Fin n → ℝ}

theorem p030_l20 (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i)
    (positiveX : 0 < ∑ i, x i) (positiveY : 0 < ∑ i, y i)
    (weight : 0 < θ) (below : θ < 1) :
    (∑ i, x i ^ θ * y i ^ (1 - θ)) / ((∑ i, x i) ^ θ * (∑ i, y i) ^ (1 - θ)) ≤ 1 ∧
    ((∑ i, x i ^ θ * y i ^ (1 - θ)) / ((∑ i, x i) ^ θ * (∑ i, y i) ^ (1 - θ)) = 1 ↔
      ∀ i, x i / (∑ j, x j) = y i / (∑ j, y j)) := by
  let leftShare i := x i / ∑ j, x j
  let rightShare i := y i / ∑ j, y j
  let geometric i := leftShare i ^ θ * rightShare i ^ (1 - θ)
  let arithmetic i := θ * leftShare i + (1 - θ) * rightShare i
  have comparison (i) : geometric i ≤ arithmetic i ∧
      (geometric i = arithmetic i ↔ leftShare i = rightShare i) :=
    p030_l16 (div_nonneg (first i) positiveX.le) (div_nonneg (second i) positiveY.le)
      weight below
  have total : ∑ i, arithmetic i = 1 := by
    unfold arithmetic leftShare rightShare
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div,
      div_self positiveX.ne', div_self positiveY.ne']
    ring
  have ratio : (∑ i, x i ^ θ * y i ^ (1 - θ)) /
      ((∑ i, x i) ^ θ * (∑ i, y i) ^ (1 - θ)) = ∑ i, geometric i := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    unfold geometric leftShare rightShare
    rw [Real.div_rpow (first i) positiveX.le, Real.div_rpow (second i) positiveY.le,
      div_mul_div_comm]
  rw [ratio]
  refine ⟨(sum_le_sum fun i _ => (comparison i).1).trans_eq total, ?_⟩
  constructor
  · intro equal i
    exact (comparison i).2.mp ((sum_eq_sum_iff_of_le fun j _ => (comparison j).1).mp
      (equal.trans total.symm) i (mem_univ _))
  · intro same
    exact (sum_congr rfl fun i _ => (comparison i).2.mpr (same i)).trans total
abbrev NormalizedMeanComparison := @p030_l20

theorem p030_l26 [NeZero n] (first : ∀ i, 0 < x i) (second : ∀ i, 0 < y i)
    (weight : 0 < θ) (below : θ < 1) :
    (∑ i, x i ^ θ * y i ^ (1 - θ)) ≤ (∑ i, x i) ^ θ * (∑ i, y i) ^ (1 - θ) := by
  have positiveX : 0 < ∑ i, x i := sum_pos (fun i _ => first i) univ_nonempty
  have positiveY : 0 < ∑ i, y i := sum_pos (fun i _ => second i) univ_nonempty
  have comparison := p030_l20 (fun i => (first i).le) (fun i => (second i).le)
    positiveX positiveY weight below
  exact (div_le_one (by positivity)).mp comparison.1
abbrev WeightedSumComparison := @p030_l26

theorem p031_l02 (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i)
    (positiveX : 0 < ∑ i, x i) (positiveY : 0 < ∑ i, y i)
    (weight : 0 < θ) (below : θ < 1) :
    (∑ i, x i ^ θ * y i ^ (1 - θ)) = (∑ i, x i) ^ θ * (∑ i, y i) ^ (1 - θ) ↔
      ∀ i, x i / (∑ j, x j) = y i / (∑ j, y j) := by
  have comparison := p030_l20 first second positiveX positiveY weight below
  exact (div_eq_one_iff_eq (by positivity)).symm.trans comparison.2
abbrev EqualityOfNormalizedShares := @p031_l02

theorem p031_l04 (positiveX : 0 < ∑ i, x i) (positiveY : 0 < ∑ i, y i) :
    (∀ i, x i / (∑ j, x j) = y i / (∑ j, y j)) ↔ ∃ factor : ℝ, ∀ i, x i = factor * y i := by
  constructor
  · intro same
    refine ⟨(∑ j, x j) / (∑ j, y j), fun i => ?_⟩
    have equality := (div_eq_div_iff positiveX.ne' positiveY.ne').mp (same i)
    rw [div_mul_eq_mul_div, eq_div_iff positiveY.ne', mul_comm (∑ j, x j)]
    exact equality
  · rintro ⟨factor, relation⟩ i
    apply (div_eq_div_iff positiveX.ne' positiveY.ne').mpr
    simp_rw [relation, ← mul_sum]
    ring
abbrev EqualSharesIffProportional := @p031_l04

variable {p q : ℝ}

theorem p031_l06 (conjugate : p.HolderConjugate q) (first : 0 ≤ a) (second : 0 ≤ b) :
    p⁻¹ ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 - p⁻¹ = q⁻¹ ∧
      (a ^ p) ^ p⁻¹ = a ∧ (b ^ q) ^ q⁻¹ = b :=
  ⟨⟨inv_pos.mpr conjugate.pos, inv_lt_one_of_one_lt₀ conjugate.lt⟩, conjugate.one_sub_inv,
    Real.rpow_rpow_inv first conjugate.ne_zero, Real.rpow_rpow_inv second conjugate.symm.ne_zero⟩
abbrev ConjugatePowerSubstitution := @p031_l06

theorem p031_l12 (conjugate : p.HolderConjugate q)
    (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i) :
    ∑ i, x i * y i ≤ (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q) :=
  Real.inner_le_Lp_mul_Lq_of_nonneg univ conjugate (fun i _ => first i) (fun i _ => second i)
abbrev FiniteHolder := @p031_l12

theorem p031_l14_counterexample :
    ∃ x y : Fin 1 → ℝ, (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
      (∑ i, x i * y i) = (∑ i, x i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∑ i, y i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ∧
      ¬ ∃ factor : ℝ, ∀ i, x i ^ (2 : ℝ) = factor * y i ^ (2 : ℝ) := by
  refine ⟨fun _ => 1, fun _ => 0, by simp, ?_, ?_⟩
  · norm_num [Real.zero_rpow]
  · rintro ⟨factor, relation⟩
    have impossible := relation 0
    norm_num [Real.zero_rpow] at impossible
abbrev HolderZeroSecondCounterexample := p031_l14_counterexample

lemma positivePowerSum (nonnegative : ∀ i, 0 ≤ x i) (witness : ∃ i, 0 < x i) (p : ℝ) :
    0 < ∑ i, x i ^ p := by
  obtain ⟨index, positive⟩ := witness
  exact sum_pos' (fun i _ => Real.rpow_nonneg (nonnegative i) _)
    ⟨index, mem_univ _, Real.rpow_pos_of_pos positive _⟩

-- `active` (a nonzero second sequence) added because of Errata Copson-011.
theorem p031_l14_corrected (conjugate : p.HolderConjugate q)
    (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i) (active : ∃ i, 0 < y i) :
    (∑ i, x i * y i) = (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q) ↔
      ∃ factor : ℝ, ∀ i, x i ^ p = factor * y i ^ q := by
  by_cases activeX : ∃ i, 0 < x i
  · have positiveX := positivePowerSum first activeX p
    have positiveY := positivePowerSum second active q
    have comparison :=
      (p031_l02 (fun i => Real.rpow_nonneg (first i) p)
        (fun i => Real.rpow_nonneg (second i) q) positiveX positiveY
        (inv_pos.mpr conjugate.pos) (inv_lt_one_of_one_lt₀ conjugate.lt)).trans
          (p031_l04 positiveX positiveY)
    simpa only [one_div, conjugate.one_sub_inv, Real.rpow_rpow_inv (first _) conjugate.ne_zero,
      Real.rpow_rpow_inv (second _) conjugate.symm.ne_zero] using comparison
  · push_neg at activeX
    have zero (i) : x i = 0 := le_antisymm (activeX i) (first i)
    constructor
    · exact fun _ => ⟨0, fun i => by rw [zero, Real.zero_rpow conjugate.ne_zero, zero_mul]⟩
    · intro _
      simp [zero, Real.zero_rpow conjugate.ne_zero, one_div,
        Real.zero_rpow (inv_ne_zero conjugate.ne_zero)]
abbrev HolderEqualityWithActiveSecond := @p031_l14_corrected

theorem p031_l16 (first : ∀ i, 0 ≤ x i) (second : ∀ i, 0 ≤ y i) :
    ∑ i, x i * y i ≤ (∑ i, x i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
      (∑ i, y i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
  p031_l12 Real.HolderConjugate.two_two first second
abbrev CauchyAtTwo := @p031_l16

end Copson.MetricSpaces.Chapter02
