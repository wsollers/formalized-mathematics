import Bruckner.ElementaryRealAnalysis.Chapter13.Category
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! §13.13. Exercises 9 and 16, with the uniform metric on continuous
maps. Restriction to a nondegenerate interval preserves polynomial identity. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Metric
open scoped Topology Polynomial

variable {a b : ℝ}

private theorem infiniteDimensionalInterval13 (hab : a < b) :
    ¬ FiniteDimensional ℝ C(Icc a b, ℝ) := by
  let P := (Polynomial.toContinuousMapOnAlgHom (Icc a b)).toLinearMap
  have hinj : Function.Injective P := by
    intro p q h
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Icc_infinite hab).mono fun x hx => ?_
    exact congrArg (fun f : C(Icc a b, ℝ) => f ⟨x, hx⟩) h
  intro hf
  letI := hf
  exact Polynomial.not_finite (FiniteDimensional.of_injective P hinj)

private theorem compactIntervalFunctionsNowhere13 (hab : a < b)
    {K : Set C(Icc a b, ℝ)} (hK : IsCompact K) : IsNowhereDense K := by
  rw [hK.isClosed.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hf)
  exact infiniteDimensionalInterval13 hab (FiniteDimensional.of_isCompact_closedBall ℝ hr
    (hK.of_isClosed_subset isClosed_closedBall hs))

theorem exercise_13_13_9 (K : ℕ → Set C(Icc (0 : ℝ) 1, ℝ)) (hK : ∀ n, IsCompact (K n)) :
    ¬ {f : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, |f t| ≤ 1} ⊆ ⋃ n, K n := by
  have hd := theorem_13_108 (s := K) fun n =>
    compactIntervalFunctionsNowhere13 zero_lt_one (hK n)
  obtain ⟨f, hf, hn⟩ := hd.inter_open_nonempty (ball 0 1) isOpen_ball
    ⟨0, mem_ball_self zero_lt_one⟩
  rw [mem_ball, dist_zero_right] at hf
  intro h
  apply hn
  apply h
  intro t
  rw [← Real.norm_eq_abs]
  exact (f.norm_coe_le_norm t).trans hf.le

abbrev NoCountableCompactCoverOfTheContinuousUnitBall := exercise_13_13_9

abbrev p936_l04_P (a b : ℝ) : Set C(Icc a b, ℝ) :=
  (polynomialFunctions (Icc a b) : Set C(Icc a b, ℝ))

abbrev IntervalPolynomialMaps := p936_l04_P

def p936_l04 (a b : ℝ) (n : ℕ) : Set C(Icc a b, ℝ) :=
  {f | ∃ p : ℝ[X], p.degree ≤ n ∧ p.toContinuousMapOn (Icc a b) = f}

abbrev IntervalPolynomialMapsOfDegreeAtMost := p936_l04

theorem exercise_13_13_16 (hab : a < b) :
    (∀ n, IsNowhereDense (IntervalPolynomialMapsOfDegreeAtMost a b n)) ∧
      IsMeagre (IntervalPolynomialMaps a b) := by
  classical
  have hn (n : ℕ) : IsNowhereDense (IntervalPolynomialMapsOfDegreeAtMost a b n) := by
    let P := (Polynomial.toContinuousMapOnAlgHom (Icc a b)).toLinearMap
    let V := (Polynomial.degreeLE ℝ (n : WithBot ℕ)).map P
    letI : FiniteDimensional ℝ (Polynomial.degreeLE ℝ (n : WithBot ℕ)) := by
      rw [Polynomial.degreeLE_eq_span_X_pow]
      exact FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
    have he : IntervalPolynomialMapsOfDegreeAtMost a b n = (V : Set C(Icc a b, ℝ)) := by
      ext f
      change (∃ p : ℝ[X], p.degree ≤ n ∧ P p = f) ↔
        f ∈ (Polynomial.degreeLE ℝ (n : WithBot ℕ)).map P
      simp only [Submodule.mem_map, Polynomial.mem_degreeLE]
    rw [he, V.closed_of_finiteDimensional.isNowhereDense_iff, ← not_nonempty_iff_eq_empty]
    intro h
    haveI : Filter.NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
      rw [show {x : ℝ | IsUnit x} = ({0} : Set ℝ)ᶜ by ext; simp [isUnit_iff_ne_zero]]
      infer_instance
    have hV := V.eq_top_of_nonempty_interior' h
    apply infiniteDimensionalInterval13 hab
    apply FiniteDimensional.of_surjective V.subtype
    intro f
    exact ⟨⟨f, by rw [hV]; exact Submodule.mem_top⟩, rfl⟩
  refine ⟨hn, IsMeagre.mono ?_ (isMeagre_iUnion fun n => (hn n).isMeagre)⟩
  rw [IntervalPolynomialMaps, p936_l04_P, polynomialFunctions_coe]
  rintro _ ⟨p, rfl⟩
  exact mem_iUnion.mpr ⟨p.natDegree, p, Polynomial.degree_le_natDegree, rfl⟩

abbrev BoundedDegreesAreNowhereDenseAndPolynomialsMeagre := @exercise_13_13_16

end Bruckner.ElementaryRealAnalysis.Chapter13
