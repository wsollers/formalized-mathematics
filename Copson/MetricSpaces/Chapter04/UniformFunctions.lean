import Copson.MetricSpaces.Chapter04.WeightedProducts
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Sequences

noncomputable section
open Filter Set Topology
namespace Copson.MetricSpaces.Chapter04

variable {a b : ℝ}

abbrev p063_l11 := @Chapter01.p007_l14
abbrev IntervalUniformDistance := @p063_l11

theorem p063_l14 (functions : ℕ → C(Icc a b, ℝ)) :
    CauchySeq functions ↔ ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ m > n,
      ∀ t, |functions m t - functions n t| < ε := by
  rw [p054_l02]
  constructor
  · intro cauchy ε positive
    obtain ⟨start, bound⟩ := cauchy ε positive
    refine ⟨start, fun n late m later t => ?_⟩
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt (bound n late m later)
  · intro uniform ε positive
    obtain ⟨start, bound⟩ := uniform (ε / 2) (half_pos positive)
    refine ⟨start, fun n late m later => lt_of_le_of_lt ?_ (half_lt_self positive)⟩
    apply (ContinuousMap.dist_le (half_pos positive).le).mpr
    intro t
    rw [Real.dist_eq]
    exact (bound n late m later t).le
abbrev UniformCauchyCriterion := @p063_l14

abbrev p063_l19 := @Chapter01.p007_l02
abbrev ContinuousLimitOfContinuousFunctions := @p063_l19

theorem p063_l21 (a b : ℝ) : CompleteSpace C(Icc a b, ℝ) ∧
    ∀ functions : ℕ → C(Icc a b, ℝ), CauchySeq functions →
      ∃ limit : C(Icc a b, ℝ), TendstoUniformly (fun n t => functions n t) limit atTop := by
  refine ⟨inferInstance, fun functions cauchy => ?_⟩
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨limit, ContinuousMap.tendsto_iff_tendstoUniformly.mp converges⟩
abbrev CompleteContinuousInterval := p063_l21

def polynomialTraces (a b : ℝ) : Set C(Icc a b, ℝ) := polynomialFunctions (Icc a b)

theorem p063_l23 (ordered : a < b) :
    ∃ limit : C(Icc a b, ℝ), limit ∉ polynomialTraces a b ∧
      ∃ approximants : ℕ → C(Icc a b, ℝ), (∀ n, approximants n ∈ polynomialTraces a b) ∧
        TendstoUniformly (fun n t => approximants n t) limit atTop := by
  obtain ⟨middle, left, right⟩ := exists_between ordered
  let limit : C(Icc a b, ℝ) := ⟨fun t => max 0 (t.val - middle), by fun_prop⟩
  refine ⟨limit, ?_, ?_⟩
  · intro polynomial
    rw [polynomialTraces, polynomialFunctions_coe] at polynomial
    obtain ⟨p, agrees⟩ := polynomial
    have values (t : Icc a b) : p.eval t.val = max 0 (t.val - middle) :=
      DFunLike.congr_fun agrees t
    have vanishes : p = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Icc_infinite left).mono
      intro t member
      change p.eval t = Polynomial.eval t 0
      rw [Polynomial.eval_zero]
      exact (values ⟨t, member.1, member.2.trans right.le⟩).trans
        (max_eq_left (sub_nonpos.mpr member.2))
    have endpoint := values ⟨b, ordered.le, le_rfl⟩
    simp only [vanishes, Polynomial.eval_zero, max_eq_right (sub_nonneg.mpr right.le)] at endpoint
    exact (sub_pos.mpr right).ne' endpoint
  · have dense : limit ∈ closure (polynomialTraces a b) :=
      continuousMap_mem_polynomialFunctions_closure a b limit
    obtain ⟨approximants, polynomial, converges⟩ := mem_closure_iff_seq_limit.mp dense
    exact ⟨approximants, polynomial, ContinuousMap.tendsto_iff_tendstoUniformly.mp converges⟩
abbrev UniformPolynomialLimitOutsideSubspace := @p063_l23

theorem p063_l24 (ordered : a < b) : ¬CompleteSpace (polynomialTraces a b) := by
  intro complete
  obtain ⟨limit, outside, sequence, inside, uniform⟩ := p063_l23 ordered
  have closed : IsClosed (polynomialTraces a b) :=
    (completeSpace_coe_iff_isComplete.mp complete).isClosed
  have converges : Tendsto sequence atTop (𝓝 limit) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr uniform
  exact outside (closed.mem_of_tendsto converges (Eventually.of_forall inside))
abbrev IncompletePolynomialTraces := @p063_l24

end Copson.MetricSpaces.Chapter04
