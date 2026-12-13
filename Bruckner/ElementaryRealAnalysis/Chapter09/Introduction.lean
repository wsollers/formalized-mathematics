import Bruckner.ElementaryRealAnalysis.Chapter03.SeriesProductExercises
import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeries
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! §9.1. Finite prefixes pose no interchange problem. In Example 9.1
the power-series identities are established on the open interval first;
the alternating harmonic endpoint uses the separate Abel argument of §3.8. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter08
open Chapter03 (OrderedSum)
open scoped Topology

variable {a b x : ℝ} {F G : ℕ → ℝ → ℝ} {n : ℕ}

theorem p559_l13 (h : ∀ k < n, ContinuousOn (F k) (Icc a b)) :
    ContinuousOn (FunctionPartialSum F n) (Icc a b) :=
  continuousOn_finsetSum (Finset.range n) fun k hk => h k (Finset.mem_range.mp hk)

abbrev FiniteFunctionSumsPreserveContinuity := @p559_l13

theorem p559_l14 (h : ∀ k < n, ∀ y ∈ Icc a b, HasDerivWithinAt (F k) (G k y) (Icc a b) y) :
    ∀ y ∈ Icc a b, HasDerivWithinAt (FunctionPartialSum F n) (FunctionPartialSum G n y)
      (Icc a b) y := by
  intro y hy
  exact HasDerivWithinAt.fun_sum (u := Finset.range n) (A := F) (A' := fun k => G k y)
    fun k hk => h k (Finset.mem_range.mp hk) y hy

abbrev FiniteFunctionSumsDifferentiateTermwise := @p559_l14

theorem p560_l04 (hab : a < b) {F : ℕ → ℝ → ℝ} {n : ℕ}
    (h : ∀ k < n, RiemannIntegrable (F k) a b) :
    HasRiemannIntegral (FunctionPartialSum F n) a b
      (∑ k ∈ Finset.range n, ∫ x in a..b, F k x) := by
  have hi : RiemannIntegrable (FunctionPartialSum F n) a b := by
    induction n with
    | zero =>
      change RiemannIntegrable (fun x => ∑ k ∈ Finset.range 0, F k x) a b
      simpa only [Finset.range_zero, Finset.sum_empty] using
        p533_l42 (f := fun _ => 0) hab continuousOn_const
    | succ n ih =>
      have hs := theorem_8_23 (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n)) 1 1
      change RiemannIntegrable (fun x => ∑ k ∈ Finset.range (n + 1), F k x) a b
      simpa only [FunctionPartialSum, p562_l05, Finset.sum_range_succ, one_mul] using hs.1
  apply (riemannIntegral_iff hi).mpr
  exact (intervalIntegral.integral_finsetSum (f := F) (s := Finset.range n)
    (fun k hk => (theorem_8_17_value (h k (Finset.mem_range.mp hk)).choose_spec).1)).symm

abbrev FiniteFunctionSumsIntegrateTermwise := @p560_l04

theorem example_9_1 (hx : x ∈ Ioo (-1 : ℝ) 1) :
    OrderedSum (fun k => (-x) ^ k) (1 / (1 + x)) :=
  (Chapter03.p146_l47 _ _).mpr ⟨by rw [abs_neg, abs_lt]; exact hx, by rw [sub_neg_eq_add]⟩

abbrev AlternatingGeometricSeriesOnOpenUnitInterval := @example_9_1

theorem p560_l36 (k : ℕ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    OrderedSum (fun n => ((n + k).choose k : ℝ) * (-x) ^ n) (1 / (1 + x) ^ (k + 1)) := by
  have h : ‖-x‖ < 1 := by rw [Real.norm_eq_abs, abs_neg, abs_lt]; exact hx
  simpa only [sub_neg_eq_add] using (hasSum_choose_mul_geometric_of_norm_lt_one k h).tendsto_sum_nat

abbrev AllNegativeIntegralPowersOfOnePlusX := @p560_l36

theorem p560_l33 (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => 1 / (1 + y)) (-1 / (1 + x) ^ 2) x ∧
    OrderedSum (fun n => -((n : ℝ) + 1) * (-x) ^ n) (-1 / (1 + x) ^ 2) := by
  constructor
  · have hd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
    simp only [one_div]
    exact hd.inv (by dsimp; linarith [hx.1])
  · have ht := Chapter03.theorem_3_9 (p560_l36 1 hx) (-1)
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, neg_one_mul, one_mul,
      neg_mul, neg_div, one_add_one_eq_two] using ht

abbrev DerivativeOfAlternatingGeometricSeries := @p560_l33

theorem p560_l37 (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∫ t in (0 : ℝ)..x, 1 / (1 + t)) = Real.log (1 + x) ∧
    (∀ k : ℕ, (∫ t in (0 : ℝ)..x, (-t) ^ k) = (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1)) ∧
    OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1)) (Real.log (1 + x)) := by
  have hn (t : ℝ) (ht : t ∈ uIcc 0 x) : 1 + t ≠ 0 := by
    have hl := (lt_min (by norm_num : (-1 : ℝ) < 0) hx.1).trans_le ht.1
    linarith
  have hc : ContinuousOn (fun t : ℝ => 1 / (1 + t)) (uIcc 0 x) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) hn
  refine ⟨?_, ?_, ?_⟩
  · have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
        HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t :=
      ((hasDerivAt_id' t).const_add 1).log (hn t ht)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    simp
  · intro k
    rw [show (fun t : ℝ => (-t) ^ k) = (fun t => (-1 : ℝ) ^ k * t ^ k) from
        funext (fun t => neg_pow t k),
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, mul_div_assoc]
  · have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one
      (x := -x) (by rw [abs_neg, abs_lt]; exact hx)).neg
    rw [neg_neg, sub_neg_eq_add] at hlog
    have he : (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (k + 1) / (k + 1)) =
        fun k : ℕ => -((-x) ^ (k + 1) / (k + 1)) := by
      funext k
      rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ)]
      ring
    rw [he]
    exact hlog.tendsto_sum_nat

abbrev IntegratingTheAlternatingGeometricSeriesGivesLog := @p560_l37

theorem p560_l43 :
    Tendsto (fun t : ℝ => Real.log (1 + t)) (𝓝[<] 1) (𝓝 (Real.log 2)) ∧
    OrderedSum (fun n => (-1 : ℝ) ^ n / ((n : ℝ) + 1)) (Real.log 2) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨by simpa only [one_add_one_eq_two] using (ht.const_add 1).log (by norm_num),
    Chapter03.exercise_3_8_3_premise⟩

abbrev LogarithmEndpointAndAlternatingHarmonicValue := p560_l43

end Bruckner.ElementaryRealAnalysis.Chapter09
