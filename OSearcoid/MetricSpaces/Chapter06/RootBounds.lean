import OSearcoid.MetricSpaces.Chapter06.ExtendedLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter06

open Filter Chapter02
open scoped Topology

def roots (x : ℕ → ℝ) (n : ℕ) := x n ^ reciprocal n
def ratios (x : ℕ → ℝ) (n : ℕ) := x (n+1) / x n

variable {x : ℕ → ℝ} {s : ℝ}

theorem eventuallyBelow (bound : UpperLimit x < (s : EReal)) : ∀ᶠ n in atTop, x n < s :=
  (eventually_lt_of_limsup_lt bound).mono fun _ near => EReal.coe_lt_coe_iff.mp near

theorem eventuallyAbove (bound : (s : EReal) < LowerLimit x) : ∀ᶠ n in atTop, s < x n :=
  (eventually_lt_of_lt_liminf bound).mono fun _ near => EReal.coe_lt_coe_iff.mp near

theorem lowerNonnegative (positive : ∀ n, 0 < x n) : 0 ≤ LowerLimit x := by
  apply le_liminf_of_le (h := ?_)
  exact Eventually.of_forall fun n => by simpa [extended] using EReal.coe_le_coe_iff.mpr (positive n).le

theorem rootsPositive (positive : ∀ n, 0 < x n) (n : ℕ) : 0 < roots x n :=
  Real.rpow_pos_of_pos (positive n) _

theorem ratiosPositive (positive : ∀ n, 0 < x n) (n : ℕ) : 0 < ratios x n :=
  div_pos (positive _) (positive _)

theorem p300_l12 (positive : ∀ n, 0 < x n) :
    UpperLimit (ratios x) = ⊤ ∨ ∃ s : ℝ, 0 < s ∧ UpperLimit (ratios x) < s := by
  by_cases infinite : UpperLimit (ratios x) = ⊤
  · exact Or.inl infinite
  obtain ⟨s, larger, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr infinite)
  have above := ((lowerNonnegative (ratiosPositive positive)).trans
    (exercise_6_3_iii _)).trans_lt larger
  exact Or.inr ⟨s, by exact_mod_cast above, larger⟩
abbrev RatioUpperLimitIsInfiniteOrHasAPositiveMajorant := @p300_l12

theorem p300_l19 (positive : ∀ n, 0 < x n) (scale : 0 < s)
    (bound : UpperLimit (ratios x) < (s : EReal)) :
    ∃ k, (∀ n ≥ k, x (n+1) < s*x n) ∧ ∀ j : ℕ, 0 < j → x (k+j) < s^j*x k := by
  obtain ⟨k, small⟩ := eventually_atTop.mp (eventuallyBelow bound)
  have step (n) (later : k ≤ n) := (div_lt_iff₀ (positive n)).mp (small n later)
  refine ⟨k, step, ?_⟩
  intro j
  induction j with
  | zero => simp
  | succ j previous =>
    intro _
    have weak : x (k+j) ≤ s^j*x k := by
      rcases Nat.eq_zero_or_pos j with rfl | pos
      · simp
      exact (previous pos).le
    calc
      x (k+j.succ) < s*x (k+j) := step (k+j) (by omega)
      _ ≤ s*(s^j*x k) := mul_le_mul_of_nonneg_left weak scale.le
      _ = s^j.succ*x k := by rw [pow_succ]; ring
abbrev StrictRatioCeilingYieldsGeometricTailBound := @p300_l19

theorem constantRoot {c : ℝ} (positive : 0 < c) :
    Tendsto (fun n => c ^ reciprocal n) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := c)).rpow example_6_1_7 (Or.inl positive.ne')

theorem p300_l25 (positive : ∀ n, 0 < x n) (scale : 0 < s) (k : ℕ) :
    Tendsto (fun j => x k ^ reciprocal (j+k)) atTop (𝓝 1) ∧
    Tendsto (fun j => s ^ (((k : ℝ)+1) * reciprocal (j+k))) atTop (𝓝 1) := by
  refine ⟨(tendsto_add_atTop_iff_nat k).mpr (constantRoot (positive k)), ?_⟩
  have decay : Tendsto (fun j => reciprocal (j+k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat k).mpr example_6_1_7
  simpa using (tendsto_const_nhds (x := s)).rpow (decay.const_mul ((k : ℝ)+1))
    (Or.inl scale.ne')
abbrev BothFixedFactorsInTheRootEstimateTendToOne := @p300_l25

private def comparison (x : ℕ → ℝ) (s : ℝ) (k n : ℕ) :=
  s * x k ^ reciprocal n / s ^ (((k : ℝ)+1)*reciprocal n)

private theorem geometricRoot (positive : ∀ n, 0 < x n) (scale : 0 < s) (k j : ℕ) :
    (s^j*x k) ^ reciprocal (j+k) = comparison x s k (j+k) := by
  rw [Real.mul_rpow (by positivity) (positive k).le, ← Real.rpow_natCast_mul scale.le]
  have exponents : (j : ℝ)*reciprocal (j+k) = 1 - ((k : ℝ)+1)*reciprocal (j+k) := by
    unfold reciprocal
    push_cast
    field_simp
    ring
  rw [exponents, Real.rpow_sub scale, Real.rpow_one, comparison]
  ring

theorem p300_l20 (positive : ∀ n, 0 < x n) (scale : 0 < s) (k j : ℕ)
    (bound : x (j+k) < s^j*x k) :
    roots x (j+k) < s * x k ^ reciprocal (j+k) / s ^ (((k : ℝ)+1)*reciprocal (j+k)) := by
  exact (Real.rpow_lt_rpow (positive _).le bound
    (show 0 < reciprocal (j+k) by unfold reciprocal; positivity)).trans_eq
      (geometricRoot positive scale k j)
abbrev TakingRootsOfTheShiftedGeometricBound := @p300_l20

private theorem comparisonLimit (positive : ∀ n, 0 < x n) (scale : 0 < s) (k : ℕ) :
    Tendsto (extended (comparison x s k)) atTop (𝓝 (s : EReal)) := by
  obtain ⟨numerator, denominator⟩ := p300_l25 positive scale k
  apply EReal.tendsto_coe.mpr
  apply (tendsto_add_atTop_iff_nat k).mp
  have quotient := (numerator.const_mul s).div denominator one_ne_zero
  rw [mul_one, div_one] at quotient
  exact quotient

theorem p300_l27 (positive : ∀ n, 0 < x n) (scale : 0 < s)
    (bound : UpperLimit (ratios x) < (s : EReal)) : UpperLimit (roots x) ≤ s := by
  obtain ⟨k, _, geometric⟩ := p300_l19 positive scale bound
  rw [← (comparisonLimit positive scale k).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop k] with n later
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le later.le
  rw [add_comm k j]
  apply EReal.coe_le_coe_iff.mpr
  exact (p300_l20 positive scale k j (by rw [add_comm j k]; exact geometric j (by omega))).le
abbrev EveryPositiveStrictRatioCeilingBoundsRootUpperLimit := @p300_l27

theorem exercise_6_4_upper (positive : ∀ n, 0 < x n) :
    UpperLimit (roots x) ≤ UpperLimit (ratios x) := by
  by_contra! larger
  obtain ⟨s, above, below⟩ := EReal.exists_between_coe_real larger
  have positiveScale := ((lowerNonnegative (ratiosPositive positive)).trans
    (exercise_6_3_iii _)).trans_lt above
  exact below.not_ge (p300_l27 positive (by exact_mod_cast positiveScale) above)
abbrev RootUpperLimitDoesNotExceedRatioUpperLimit := @exercise_6_4_upper

theorem exercise_6_4_lower (positive : ∀ n, 0 < x n) :
    LowerLimit (ratios x) ≤ LowerLimit (roots x) := by
  by_contra! smaller
  obtain ⟨s, above, below⟩ := EReal.exists_between_coe_real smaller
  have scale : 0 < s := by
    exact_mod_cast (lowerNonnegative (rootsPositive positive)).trans_lt above
  obtain ⟨k, large⟩ := eventually_atTop.mp (eventuallyAbove below)
  have geometric (j : ℕ) : s^j*x k ≤ x (j+k) := by
    induction j with
    | zero => simp
    | succ j previous =>
      have step := (lt_div_iff₀ (positive (j+k))).mp (large (j+k) (by omega))
      rw [show j.succ+k = j+k+1 by omega, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left previous scale.le).trans step.le
  apply above.not_ge
  rw [← (comparisonLimit positive scale k).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop k] with n later
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le later
  rw [add_comm k j]
  apply EReal.coe_le_coe_iff.mpr
  change comparison x s k (j+k) ≤ roots x (j+k)
  rw [← geometricRoot positive scale]
  exact Real.rpow_le_rpow (mul_nonneg (by positivity) (positive k).le)
    (geometric j) (by unfold reciprocal; positivity)
abbrev RatioLowerLimitDoesNotExceedRootLowerLimit := @exercise_6_4_lower

theorem exercise_6_4 (positive : ∀ n, 0 < x n) :
    LowerLimit (ratios x) ≤ LowerLimit (roots x) ∧ LowerLimit (roots x) ≤ UpperLimit (roots x) ∧
      UpperLimit (roots x) ≤ UpperLimit (ratios x) :=
  ⟨exercise_6_4_lower positive, exercise_6_3_iii _, exercise_6_4_upper positive⟩
abbrev SuccessiveRatioBoundsEncloseRootBounds := @exercise_6_4

end OSearcoid.MetricSpaces.Chapter06
