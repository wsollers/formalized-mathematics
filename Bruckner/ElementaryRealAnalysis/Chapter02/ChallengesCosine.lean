import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! §2.14.12 (PDF 119) and Note 29 (PDF 123). -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Real Set Filter
open scoped Topology

theorem note_2_14_12_angle (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ y : ℝ, cos y = x := by
  exact ⟨arccos x, cos_arccos hx.1 hx.2⟩

abbrev UnitIntervalCosinePreimage := note_2_14_12_angle

theorem note_2_14_12_dense :
    Dense {z : ℝ | ∃ n m : ℤ, z = n + m * (2 * π)} := by
  have hi : Irrational (2 * π / 1) := by
    simpa using irrational_pi.natCast_mul (show (2 : ℕ) ≠ 0 by decide)
  refine (dense_addSubgroupClosure_pair_iff.mpr hi).mono ?_
  intro z hz
  obtain ⟨m, n, he⟩ := AddSubgroup.mem_closure_pair.mp hz
  refine ⟨n, m, ?_⟩
  simpa only [zsmul_eq_mul, mul_one, add_comm] using he.symm

abbrev IntegersAndFullTurnsAreDense := note_2_14_12_dense

theorem note_2_14_12_approx (y ε : ℝ) (hε : 0 < ε) :
    ∃ n m : ℤ, |y - n + m * (2 * π)| < ε ∧
      |cos y - cos (n + m * (2 * π))| < ε ∧ |cos y - cos n| < ε := by
  obtain ⟨z, ⟨n, m, rfl⟩, hz⟩ := note_2_14_12_dense.exists_dist_lt y hε
  rw [Real.dist_eq] at hz
  have hc := (abs_cos_sub_cos_le y (n + m * (2 * π))).trans_lt hz
  rw [cos_add_int_mul_two_pi] at hc
  refine ⟨n, -m, ?_, ?_, hc⟩
  · rw [Int.cast_neg, show y - n + -(m : ℝ) * (2 * π) = y - (n + m * (2 * π)) by ring]
    exact hz
  · rw [cos_add_int_mul_two_pi]
    exact hc

abbrev ApproximationByIntegerCosines := note_2_14_12_approx

theorem exercise_2_14_12 :
    {x : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => cos (↑(φ n + 1) : ℝ)) atTop (𝓝 x)} = Icc (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨φ, -, ht⟩
    exact isClosed_Icc.mem_of_tendsto ht
      (Eventually.of_forall fun n => ⟨neg_one_le_cos _, cos_le_one _⟩)
  · intro hx
    let u : ℕ → ℝ := fun n => cos (↑(n + 1) : ℝ)
    suffices h : MapClusterPt x atTop u from h.tendsto_subseq
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro ε hε
    rw [frequently_atTop]
    intro N
    -- Avoid all values of the finite prefix, not merely its last index.
    let S := (fun j : ℕ => cos (j : ℝ)) '' (Finset.range (N + 1) : Set ℕ)
    have hs : S.Finite := (Finset.range (N + 1)).finite_toSet.image _
    have hab : max (-1) (x - ε) < min 1 (x + ε) :=
      max_lt (lt_min (by norm_num) (by linarith [hx.1]))
        (lt_min (by linarith [hx.2]) (by linarith))
    obtain ⟨t, ht, hts⟩ := (Ioo_infinite hab).exists_notMem_finite hs
    obtain ⟨hl, hl'⟩ := max_lt_iff.mp ht.1
    obtain ⟨hu, hu'⟩ := lt_min_iff.mp ht.2
    have htx : t ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      ((Metric.isOpen_ball.sdiff hs.isClosed).mem_nhds (show t ∈ Metric.ball x ε \ S from ⟨htx, hts⟩))
    obtain ⟨y, hy⟩ := note_2_14_12_angle t ⟨hl.le, hu.le⟩
    obtain ⟨n, m, -, -, hn⟩ := note_2_14_12_approx y δ hδ
    rw [hy] at hn
    have hcos : cos (n.natAbs : ℝ) = cos n := by
      rw [Nat.cast_natAbs, Int.cast_abs, cos_abs]
    have hmem := hsub (show cos (n.natAbs : ℝ) ∈ Metric.ball t δ by
      rw [Metric.mem_ball, dist_comm, Real.dist_eq, hcos]
      exact hn)
    have hN : N < n.natAbs := by
      by_contra! hn'
      exact hmem.2 ⟨n.natAbs, Finset.mem_range.mpr (by omega), rfl⟩
    refine ⟨n.natAbs - 1, by omega, ?_⟩
    unfold u
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n.natAbs)]
    exact hmem.1

abbrev IntegerCosineSubsequentialLimits := exercise_2_14_12

end Bruckner.ElementaryRealAnalysis.Chapter02
