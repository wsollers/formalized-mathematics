import Tao.Analysis2.Chapter01.TotalBoundedness
import Tao.Analysis2.Chapter01.SummableSequences
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Exercise 1.5.8 (PDF 36). The coordinate vectors in the space of
absolutely summable sequences form a closed bounded noncompact set. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology Set

def unitVector (n : ℕ) : AbsolutelySummable :=
  ⟨fun j => if j = n then 1 else 0, by
    apply summable_of_ne_finset_zero (s := {n})
    intro j hj
    simp at hj
    simp [hj]⟩

lemma unitVectorMass (n : ℕ) : seriesDistance (unitVector n) zeroSeries = 1 := by
  unfold seriesDistance
  rw [tsum_eq_single n]
  · simp [unitVector, zeroSeries]
  · intro i hi
    simp [unitVector, zeroSeries, hi]

lemma unitVectorSeparation {i j : ℕ} (h : i ≠ j) :
    1 ≤ seriesDistance (unitVector i) (unitVector j) := by
  have hb := seriesCoordinateBound (unitVector i) (unitVector j) i
  simpa [unitVector, h] using hb

theorem exercise_1_5_8 :
    ClosedIn seriesDistance (range unitVector) ∧ BoundedIn seriesDistance (range unitVector) ∧
      ¬ CompactSubset seriesDistance (range unitVector) := by
  have hd := exercise_1_1_15_metrics.1
  refine ⟨proposition_1_4_12_a hd _ ?_, fun x => ?_, fun hc => ?_⟩
  · intro u hu
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    refine ⟨u N, fun ε hε => ⟨N, by omega, fun n hn => ?_⟩⟩
    have h := hN n hn N le_rfl
    change seriesDistance (u n).val (u N).val < 1 at h
    change seriesDistance (u n).val (u N).val ≤ ε
    obtain ⟨i, hi⟩ := (u n).property
    obtain ⟨j, hj⟩ := (u N).property
    rw [← hi, ← hj] at h ⊢
    have he : i = j := by_contra fun hne => h.not_ge (unitVectorSeparation hne)
    rw [he, hd.self]
    exact hε.le
  · refine ⟨2 + seriesDistance zeroSeries x, add_pos_of_pos_of_nonneg (by norm_num)
      (hd.nonneg ..), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hd.triangle _ zeroSeries _).trans_lt
      (add_lt_add_left (by rw [unitVectorMass]; norm_num) _)
  · obtain ⟨x, _, φ, hφ, hlim⟩ := (compactSubsetCriterion _ _).mp hc unitVector
      (fun n => mem_range_self n)
    obtain ⟨N, hN⟩ := lemma_1_4_7 hd hlim 1 zero_lt_one
    exact (hN N le_rfl (N+1) (Nat.le_succ N)).not_ge
      (unitVectorSeparation (hφ (Nat.lt_succ_self N)).ne)

abbrev UnitVectorsNotCompact := exercise_1_5_8

theorem p036_l39 : CompleteIn seriesDistance := by
  intro u hu
  have hcoord (i : ℕ) : CauchySeq (fun n => (u n).val i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (seriesCoordinateBound _ _ i).trans_lt (hN m hm n hn)
  choose x hx using fun i => cauchySeq_tendsto_of_complete (hcoord i)
  have hfinite (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ S : Finset ℕ, ∑ i ∈ S, |(u m).val i - x i| ≤ ε := by
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm S => ?_⟩
    have ht : Tendsto (fun n => ∑ i ∈ S, |(u m).val i - (u n).val i|) atTop
        (𝓝 (∑ i ∈ S, |(u m).val i - x i|)) := by
      apply tendsto_finsetSum
      exact fun i _ => (tendsto_const_nhds.sub (hx i)).abs
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ((summableDifferences (u m) (u n)).sum_le_tsum S
      (fun _ _ => abs_nonneg _)).trans (hN m hm n hn).le
  obtain ⟨N, hN⟩ := hfinite 1 zero_lt_one
  have hs : Summable (fun i => |(u N).val i - x i|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) (hN N le_rfl)
  have hsum : Summable (fun i => |x i|) := by
    simpa using ((u N).property.of_abs.sub hs.of_abs).abs
  refine ⟨⟨x, hsum⟩, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := hfinite ε hε
  exact ⟨M, by omega, fun m hm => Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (hM m hm)⟩

abbrev AbsoluteSeriesComplete := p036_l39

def summableSubspace : Submodule ℝ (ℕ → ℝ) where
  carrier := {a | Summable (fun i => |a i|)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change Summable (fun i => |a i|) at ha
    change Summable (fun i => |b i|) at hb
    exact (ha.of_abs.add hb.of_abs).abs
  smul_mem' := by
    intro r a ha
    change Summable (fun i => |a i|) at ha
    exact (ha.of_abs.mul_left r).abs

theorem p036_l41 : ¬ Module.Finite ℝ summableSubspace := by
  let e : ℕ → summableSubspace := fun i => ⟨(unitVector i).val, (unitVector i).property⟩
  have hi : LinearIndependent ℝ e := by
    apply linearIndependent_iff'.mpr
    intro S f h i hi
    have h' := congrArg (fun y : summableSubspace => y.val i) h
    simpa [e, unitVector, Finset.sum_apply, hi] using h'
  intro h
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)) hi.finite

abbrev InfiniteDimensionalSeriesSpace := p036_l41

end
end Tao.Analysis2.Chapter01
