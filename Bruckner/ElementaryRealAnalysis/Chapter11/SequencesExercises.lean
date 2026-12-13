import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Bruckner.ElementaryRealAnalysis.Chapter11.SequencesSubsequences
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Cauchy

/-! §11.4, PDF 682–683. Exercises 1–6 and 9–10. The sum in Exercise 1
ends at an unbound `m` in print. We use all `n` coordinates as in §11.2;
the truncated reading has a counterexample already in the plane. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {u : ℕ → Rn n} {x : Rn n}

abbrev p682_l19 := @definition_11_3

abbrev EuclideanLengthForSequenceComparison := @p682_l19

abbrev p682_l23_corrected := @oneNorm

abbrev SequenceComparisonSumOverAllCoordinates := @p682_l23_corrected

theorem p682_l24 [NeZero n] (x : Rn n) :
    IsGreatest (range fun i => |x i|) (maxNorm x) :=
  p673_l27 x

abbrev MaximumAbsoluteCoordinateIsSupNorm := @p682_l24

theorem exercise_11_4_1_counterexample :
    ∃ u : ℕ → Rn 2, Tendsto (fun k => |(u k - 0) 0|) atTop (𝓝 0) ∧
      ¬ Tendsto u atTop (𝓝 0) := by
  let z : Rn 2 := !₂[0, 1]
  refine ⟨fun _ => z, ?_, ?_⟩
  · simp only [sub_zero]
    change Tendsto (fun _ : ℕ => |(0 : ℝ)|) atTop (𝓝 0)
    rw [abs_zero]
    exact tendsto_const_nhds
  · intro h
    have he : z = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := z)) h
    exact one_ne_zero (α := ℝ) (congrArg (fun v : Rn 2 => v 1) he)

abbrev OmittingTheLastCoordinateMissesAConstantError := exercise_11_4_1_counterexample

theorem exercise_11_4_1_a (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => ‖u k - x‖) atTop (𝓝 0) :=
  p679_l04 u x

abbrev SequenceComparisonEuclideanNorm := @exercise_11_4_1_a

theorem exercise_11_4_1_b_corrected (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => oneNorm (u k - x)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact p679_l45 (u := u) (x := x) (p679_l41 h)
  · intro h
    exact (p679_l04 u x).mpr (p680_l04 (u := u) (x := x) h)

abbrev SequenceComparisonFullOneNorm := @exercise_11_4_1_b_corrected

theorem exercise_11_4_1_c (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => maxNorm (u k - x)) atTop (𝓝 0) := by
  have hc : Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun k i => u k i) atTop (𝓝 (fun i => x i)) :=
    theorem_11_15.trans tendsto_pi_nhds.symm
  exact hc.trans tendsto_iff_norm_sub_tendsto_zero

abbrev SequenceComparisonMaximumNorm := @exercise_11_4_1_c

theorem exercise_11_4_1_corrected (u : ℕ → Rn n) (x : Rn n) :
    (Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => oneNorm (u k - x)) atTop (𝓝 0)) ∧
    (Tendsto (fun k => oneNorm (u k - x)) atTop (𝓝 0) ↔
      Tendsto (fun k => maxNorm (u k - x)) atTop (𝓝 0)) :=
  ⟨exercise_11_4_1_b_corrected u x,
    (exercise_11_4_1_b_corrected u x).symm.trans (exercise_11_4_1_c u x)⟩

abbrev ThreeCoordinateNormsGiveTheSameConvergence := @exercise_11_4_1_corrected

theorem exercise_11_4_2 {v : ℕ → Rn n} {y : Rn n} (a : ℝ)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun k => a • u k) atTop (𝓝 (a • x)) ∧
    Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) ∧
    Tendsto (fun k => ⟪u k, v k⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) :=
  theorem_11_16 a hu hv

abbrev ProveEuclideanLimitAlgebra := @exercise_11_4_2

theorem exercise_11_4_3 (E : Set (Rn n)) :
    IsClosed E ↔ ∀ x, AccPt x (Filter.principal E) → x ∈ E :=
  theorem_11_18 E

abbrev ProveClosednessByAmbientLimitPoints := @exercise_11_4_3

theorem exercise_11_4_4 (h : Tendsto u atTop (𝓝 x)) :
    Bornology.IsBounded (range u) :=
  Metric.isBounded_range_of_tendsto u h

abbrev ConvergentEuclideanSequencesAreBounded := @exercise_11_4_4

theorem exercise_11_4_5 (E : Set (Rn n)) :
    IsClosed E ∧ Bornology.IsBounded E ↔
      ∀ ⦃v : ℕ → Rn n⦄, (∀ k, v k ∈ E) →
        ∃ y ∈ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 y) :=
  Metric.isCompact_iff_isClosed_bounded.symm.trans isCompact_iff_isSeqCompact

abbrev ClosedAndBoundedIffSubsequenceLimitsInSet := @exercise_11_4_5

theorem exercise_11_4_6 (u : ℕ → Rn n) :
    (∃ x, Tendsto u atTop (𝓝 x)) ↔ CauchySeq u := by
  exact ⟨fun ⟨_, h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

abbrev EuclideanCauchyCriterion := @exercise_11_4_6

theorem exercise_11_4_6_tails (u : ℕ → Rn n) :
    CauchySeq u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ‖u j - u k‖ < ε := by
  simp only [Metric.cauchySeq_iff, dist_eq_norm]

abbrev EuclideanCauchyCriterionByTailErrors := @exercise_11_4_6_tails

theorem exercise_11_4_9_euclidean (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => ‖u k‖) atTop (𝓝 ‖x‖) :=
  h.norm

abbrev LimitOfEuclideanLengths := @exercise_11_4_9_euclidean

theorem exercise_11_4_9_one (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => oneNorm (u k)) atTop (𝓝 (oneNorm x)) :=
  tendsto_finsetSum (f := fun i k => |u k i|) (a := fun i => |x i|) Finset.univ
    (fun i _ => (theorem_11_15.mp h i).abs)

abbrev LimitOfOneNorms := @exercise_11_4_9_one

theorem exercise_11_4_9_max (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => maxNorm (u k)) atTop (𝓝 (maxNorm x)) := by
  have hc : Tendsto (fun k i => u k i) atTop (𝓝 (fun i => x i)) :=
    tendsto_pi_nhds.mpr (theorem_11_15.mp h)
  exact hc.norm

abbrev LimitOfMaximumNorms := @exercise_11_4_9_max

theorem exercise_11_4_9 (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => ‖u k‖) atTop (𝓝 ‖x‖) ∧
    Tendsto (fun k => oneNorm (u k)) atTop (𝓝 (oneNorm x)) ∧
    Tendsto (fun k => maxNorm (u k)) atTop (𝓝 (maxNorm x)) :=
  ⟨exercise_11_4_9_euclidean h, exercise_11_4_9_one h, exercise_11_4_9_max h⟩

abbrev LimitsCommuteWithAllThreeLengths := @exercise_11_4_9

theorem exercise_11_4_10 {E : Set (Rn n)} (hi : E.Infinite) (hb : Bornology.IsBounded E) :
    ∃ x : Rn n, AccPt x (Filter.principal E) := by
  obtain ⟨x, _, hx⟩ := hi.exists_accPt_of_subset_isCompact hb.isCompact_closure subset_closure
  exact ⟨x, hx⟩

abbrev InfiniteBoundedEuclideanSetHasAccumulationPoint := @exercise_11_4_10

end Bruckner.ElementaryRealAnalysis.Chapter11
