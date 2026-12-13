import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! §11.4, PDF 678–680. Index `k : ℕ` denotes term number `k + 1`;
the tail `k ≥ N` starts at position `N + 1`. The coordinate `i : Fin n`
has book number `i.val + 1`. All vector norms here are Euclidean. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology
open scoped RealInnerProductSpace

abbrev definition_11_12 (n : ℕ) := ℕ → Rn n

abbrev EuclideanSequence := definition_11_12

variable {n : ℕ} {u v : ℕ → Rn n} {x y : Rn n}

theorem p678_l14 (u : ℕ → Rn n) (k : ℕ) :
    u k = WithLp.toLp 2 (fun i : Fin n => u k i) := rfl

abbrev SequenceTermAsCoordinateTuple := @p678_l14

theorem definition_11_13 (u : ℕ → Rn n) :
    Bornology.IsBounded (range u) ↔ ∃ M : ℕ, 0 < M ∧ ∀ k, ‖u k‖ ≤ (M : ℝ) := by
  constructor
  · intro hb
    obtain ⟨C, hC, h⟩ := hb.exists_pos_norm_le
    obtain ⟨M, hM⟩ := exists_nat_gt C
    have hpos : (0 : ℝ) < M := hC.trans hM
    exact ⟨M, by exact_mod_cast hpos, fun k => (h _ (mem_range_self k)).trans hM.le⟩
  · rintro ⟨M, _, hM⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨(M : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM k

abbrev BoundedByAPositiveCountingNumber := @definition_11_13

theorem definition_11_14 (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ‖u k - x‖ < ε := by
  simp only [Metric.tendsto_atTop, dist_eq_norm]

abbrev EuclideanSequenceConvergenceByNorm := @definition_11_14

theorem p678_l26 (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, u k ∈ Metric.ball x ε := by
  simp only [Metric.tendsto_atTop, Metric.mem_ball]

abbrev EventuallyInEveryCenteredBall := @p678_l26

theorem p678_l27 (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, {k | u k ∉ Metric.ball x ε}.Finite := by
  rw [p678_l26]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  have ht := (eventually_atTop (p := fun k => u k ∈ Metric.ball x ε)).symm
  rw [← Nat.cofinite_eq_atTop] at ht
  exact ht.trans eventually_cofinite

abbrev FinitelyManyTermsOutsideEachBall := @p678_l27

theorem p679_l04 (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => ‖u k - x‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero

abbrev ConvergenceByVanishingNormOfError := @p679_l04

theorem p679_l07 (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k => dist (u k) x) atTop (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

abbrev ConvergenceByVanishingEuclideanDistance := @p679_l07

private theorem squareNormBound (x : Rn n) : ‖x‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

theorem p679_l12 (x : Rn n) (j : Fin n) :
    (x j) ^ 2 ≤ (∑ i, (x i) ^ 2) ∧
    (∑ i, (x i) ^ 2) = ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
  exact ⟨Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j), (EuclideanSpace.real_norm_sq_eq x).symm, squareNormBound x⟩

abbrev SquaredCoordinateAndNormEstimates := @p679_l12

theorem p679_l25 (x : Rn n) (j : Fin n) :
    |x j| ≤ ‖x‖ ∧ ‖x‖ ≤ ∑ i, |x i| := by
  have h := p679_l12 x j
  exact ⟨by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j,
    le_of_sq_le_sq h.2.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩

abbrev CoordinateAndNormEstimatesSeven := @p679_l25

theorem p679_l32 (u : ℕ → Rn n) (x : Rn n) (k : ℕ) (j : Fin n) :
    |u k j - x j| ≤ ‖u k - x‖ ∧ ‖u k - x‖ ≤ ∑ i, |u k i - x i| :=
  p679_l25 (u k - x) j

abbrev CoordinateErrorEstimatesEight := @p679_l32

theorem p679_l41 (hu : Tendsto u atTop (𝓝 x)) (j : Fin n) :
    Tendsto (fun k => |u k j - x j|) atTop (𝓝 0) :=
  squeeze_zero (fun _ => abs_nonneg _) (fun k => (p679_l32 u x k j).1)
    ((p679_l04 u x).mp hu)

abbrev EachCoordinateErrorVanishes := @p679_l41

theorem p679_l45 (h : ∀ i, Tendsto (fun k => |u k i - x i|) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i, |u k i - x i|) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := fun i k => |u k i - x i|) (a := fun _ => (0 : ℝ))
      Finset.univ (fun i _ => h i))

abbrev SumOfVanishingCoordinateErrors := @p679_l45

theorem p680_l04 (h : Tendsto (fun k => ∑ i, |u k i - x i|) atTop (𝓝 0)) :
    Tendsto (fun k => ‖u k - x‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h
  -- The upper bound also holds for the empty coordinate family.
  exact le_of_sq_le_sq (squareNormBound (u k - x)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

abbrev VanishingTotalErrorForcesVanishingEuclideanError := @p680_l04

theorem theorem_11_15 {n : ℕ} {u : ℕ → Rn n} {x : Rn n} :
    Tendsto u atTop (𝓝 x) ↔ ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)) := by
  constructor
  · intro h i
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq] using p679_l41 h i
  · intro h
    apply (p679_l04 u x).mpr
    apply p680_l04
    apply p679_l45
    intro i
    simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp (h i)

abbrev EuclideanConvergenceIffCoordinatewise := @theorem_11_15

theorem theorem_11_16_i (a : ℝ) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => a • u k) atTop (𝓝 (a • x)) :=
  hu.const_smul a

abbrev LimitOfScaledVectors := @theorem_11_16_i

theorem theorem_11_16_ii (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) :=
  hu.add hv

abbrev LimitOfVectorSums := @theorem_11_16_ii

theorem theorem_11_16_iii (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun k => ⟪u k, v k⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) :=
  hu.inner hv

abbrev LimitOfDotProducts := @theorem_11_16_iii

theorem theorem_11_16 (a : ℝ) (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun k => a • u k) atTop (𝓝 (a • x)) ∧
    Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) ∧
    Tendsto (fun k => ⟪u k, v k⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) :=
  ⟨theorem_11_16_i a hu, theorem_11_16_ii hu hv, theorem_11_16_iii hu hv⟩

abbrev EuclideanLimitAlgebra := @theorem_11_16

end Bruckner.ElementaryRealAnalysis.Chapter11
