import Bruckner.ElementaryRealAnalysis.Chapter08.DarbouxSumsRefinement
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.ProjIcc

/-! §8.6.2, PDF 538–539. The partitions need not refine one another.
Only a node strictly inside a new cell makes that cell a crossing cell. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04
open Chapter06 (OscillationOn)
open scoped ENNReal

variable {a b M δ : ℝ} {f : ℝ → ℝ} {n m : ℕ} {x y : ℕ → ℝ} {S : Finset ℕ}

theorem p538_l17 (hb : ∀ z ∈ Icc a b, |f z| ≤ M) {c d : ℝ}
    (hs : Icc c d ⊆ Icc a b) :
    OscillationOn f (Icc c d) ≤ ENNReal.ofReal (2 * M) := by
  apply Metric.ediam_image_le_iff.mpr
  intro u hu v hv
  rw [edist_dist, Real.dist_eq, two_mul]
  exact ENNReal.ofReal_le_ofReal
    ((abs_sub _ _).trans (add_le_add (hb u (hs hu)) (hb v (hs hv))))

abbrev OscillationAtMostTwiceAbsoluteBound := @p538_l17

theorem p538_l26 (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y)
    {j : ℕ} (hj : j < m) :
    (∃ i < n, Icc (y j) (y (j + 1)) ⊆ Icc (x i) (x (i + 1))) ↔
      ¬ ∃ k ∈ Finset.Ioo 0 n, x k ∈ Ioo (y j) (y (j + 1)) := by
  constructor
  · rintro ⟨i, hi, hs⟩ ⟨k, hk, hcross⟩
    have hkn := (Finset.mem_Ioo.mp hk).2
    have hx : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hp.2.2.2
    rcases le_or_gt k i with hki | hik
    · exact hcross.1.not_ge ((hx.monotoneOn hkn.le hi.le hki).trans
        (hs (leftTags hq j hj)).1)
    · exact hcross.2.not_ge ((hs (rightTags hq j hj)).2.trans
        (hx.monotoneOn (Nat.succ_le_of_lt hi) hkn.le (Nat.succ_le_of_lt hik)))
  · intro hnone
    have hl := (cellSubset hq hj (leftTags hq j hj)).1
    have hr := (cellSubset hq hj (rightTags hq j hj)).2
    by_contra hbad
    -- If no old cell contains this one, the first old node past its
    -- left endpoint would have to lie strictly inside it.
    have hle (i : ℕ) (hi : i ≤ n) : x i ≤ y j := by
      induction i with
      | zero => exact hp.2.1.trans_le hl
      | succ i ih =>
        have hi' := Nat.lt_of_succ_le hi
        have hlt : x (i + 1) < y (j + 1) := lt_of_not_ge fun h =>
          hbad ⟨i, hi', Icc_subset_Icc (ih hi'.le) h⟩
        have hk : i + 1 < n := by
          refine lt_of_le_of_ne hi ?_
          intro he
          rw [he, hp.2.2.1] at hlt
          exact hlt.not_ge hr
        exact le_of_not_gt fun h => hnone
          ⟨i + 1, Finset.mem_Ioo.mpr ⟨Nat.succ_pos i, hk⟩, h, hlt⟩
    exact (hq.2.2.2 j hj).not_ge (hr.trans (hp.2.2.1.symm.trans_le (hle n le_rfl)))

abbrev CellContainedIffNoInteriorNodeCrossed := @p538_l26

theorem p538_l28 (hq : IntervalPartition a b m y) (hS : S ⊆ Finset.range m)
    (hc : ∀ j ∈ S, ∃ k ∈ Finset.Ioo 0 n, x k ∈ Ioo (y j) (y (j + 1))) :
    S.card ≤ n - 1 := by
  classical
  choose! k hk hmem using hc
  have hle : S.card ≤ (Finset.Ioo 0 n).card := by
    refine Finset.card_le_card_of_injOn k (fun j hj => hk j hj) ?_
    intro i hi j hj he
    have hj' := hmem j hj
    rw [← he] at hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_left.mp ((p268_l06 hq).2 i j h (Finset.mem_range.mp (hS hj)))
        (hmem i hi) hj'
    · exact disjoint_left.mp ((p268_l06 hq).2 j i h (Finset.mem_range.mp (hS hi)))
        hj' (hmem i hi)
  simpa only [Nat.card_Ioo, Nat.sub_zero] using hle

abbrev CrossingCellsInjectIntoInteriorNodes := @p538_l28

private theorem sumOnCells_le (hq : IntervalPartition a b m y) (hS : S ⊆ Finset.range m)
    {w : ℝ} {ω : ℝ≥0∞} (hw : (∑ j ∈ S, (y (j + 1) - y j)) ≤ w)
    (ho : ∀ j ∈ S, OscillationOn f (Icc (y j) (y (j + 1))) ≤ ω) :
    (∑ j ∈ S, ENNReal.ofReal (y (j + 1) - y j) * OscillationOn f (Icc (y j) (y (j + 1)))) ≤
      ENNReal.ofReal w * ω := by
  have hn (j : ℕ) (hj : j ∈ S) : 0 ≤ y (j + 1) - y j :=
    sub_nonneg.mpr (hq.2.2.2 j (Finset.mem_range.mp (hS hj))).le
  calc
    _ ≤ ∑ j ∈ S, ENNReal.ofReal (y (j + 1) - y j) * ω :=
      Finset.sum_le_sum fun j hj => mul_le_mul_right (ho j hj) _
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hn]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _

theorem p539_l04 (hq : IntervalPartition a b m y) (hm : MeshBelow m y δ)
    (hδ : 0 < δ) (hb : ∀ z ∈ Icc a b, |f z| ≤ M) (hS : S ⊆ Finset.range m)
    (hc : ∀ j ∈ S, ∃ k ∈ Finset.Ioo 0 n, x k ∈ Ioo (y j) (y (j + 1))) :
    (∑ j ∈ S, ENNReal.ofReal (y (j + 1) - y j) * OscillationOn f (Icc (y j) (y (j + 1)))) ≤
      ENNReal.ofReal (2 * M * n * δ) := by
  have hc' : S.card ≤ n := (p538_l28 hq hS hc).trans (Nat.sub_le n 1)
  have hw : (∑ j ∈ S, (y (j + 1) - y j)) ≤ (n : ℝ) * δ := by
    calc
      _ ≤ ∑ _j ∈ S, δ := Finset.sum_le_sum fun j hj =>
        (hm j (Finset.mem_range.mp (hS hj))).le
      _ = (S.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hδ.le
  rw [mul_assoc (2 * M), mul_comm (2 * M),
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) hδ.le)]
  exact sumOnCells_le hq hS hw fun j hj =>
    p538_l17 hb (cellSubset hq (Finset.mem_range.mp (hS hj)))

abbrev CrossingCellsCostAtMostTwiceBoundTimesCountTimesMesh := @p539_l04

/-- Project the entire new partition onto one old cell. The selected
widths survive unchanged and the other projected widths are nonnegative. -/
private theorem containedWidths_le (hq : IntervalPartition a b m y) (hS : S ⊆ Finset.range m)
    {c d : ℝ} (hcd : c ≤ d) (hs : ∀ j ∈ S, Icc (y j) (y (j + 1)) ⊆ Icc c d) :
    (∑ j ∈ S, (y (j + 1) - y j)) ≤ d - c := by
  let z (j : ℕ) : ℝ := projIcc c d hcd (y j)
  have he (j : ℕ) (hj : y j ∈ Icc c d) : z j = y j := by
    unfold z
    rw [projIcc_of_mem hcd hj]
  calc
    _ = ∑ j ∈ S, (z (j + 1) - z j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp (hS hj)
      rw [he _ (hs j hj (rightTags hq j hj')), he _ (hs j hj (leftTags hq j hj'))]
    _ ≤ ∑ j ∈ Finset.range m, (z (j + 1) - z j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hS fun j hj _ => sub_nonneg.mpr ?_
      exact monotone_projIcc hcd (hq.2.2.2 j (Finset.mem_range.mp hj)).le
    _ = z m - z 0 := Finset.sum_range_sub z m
    _ ≤ d - c := sub_le_sub (projIcc c d hcd (y m)).property.2
      (projIcc c d hcd (y 0)).property.1

/-- PDF 539:9–13: the old sum has `n` terms, and the comparison with
it is weak. Strictness comes from the old sum being below ε. -/
theorem p539_l09_corrected (f : ℝ → ℝ) (hp : IntervalPartition a b n x)
    (hq : IntervalPartition a b m y) (hS : S ⊆ Finset.range m)
    (hs : ∀ j ∈ S, ∃ i < n, Icc (y j) (y (j + 1)) ⊆ Icc (x i) (x (i + 1))) :
    (∑ j ∈ S, ENNReal.ofReal (y (j + 1) - y j) * OscillationOn f (Icc (y j) (y (j + 1)))) ≤
      OscillationSum f n x := by
  classical
  choose! k hk hsub using hs
  have hmaps : ∀ j ∈ S, k j ∈ Finset.range n := fun j hj => Finset.mem_range.mpr (hk j hj)
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) hmaps, OscillationSum, p537_l04]
  refine Finset.sum_le_sum fun i hi => ?_
  let T := S.filter fun j => k j = i
  have hT : T ⊆ Finset.range m := (Finset.filter_subset _ _).trans hS
  have hinside (j : ℕ) (hj : j ∈ T) : Icc (y j) (y (j + 1)) ⊆ Icc (x i) (x (i + 1)) := by
    obtain ⟨hjS, he⟩ := Finset.mem_filter.mp hj
    rw [← he]
    exact hsub j hjS
  have hw := containedWidths_le hq hT (hp.2.2.2 i (Finset.mem_range.mp hi)).le hinside
  exact sumOnCells_le hq hT hw fun j hj => Metric.ediam_mono (image_mono (hinside j hj))

abbrev ContainedCellsCostAtMostOriginalOscillationSum := @p539_l09_corrected

theorem p539_l09_counterexample :
    ∃ (f : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ),
      IntervalPartition 0 1 n x ∧ MeshBelow n x 1 ∧
      (∀ z ∈ Icc 0 1, |f z| ≤ 0) ∧ 2 * (0 : ℝ) * n * 1 < 1 ∧
      OscillationSum f n x < ENNReal.ofReal 1 ∧
      (∀ j < n, ∃ i < n, Icc (x j) (x (j + 1)) ⊆ Icc (x i) (x (i + 1))) ∧
      ¬ (∑ j ∈ Finset.range n, ENNReal.ofReal (x (j + 1) - x j) *
        OscillationOn f (Icc (x j) (x (j + 1)))) < OscillationSum f n x := by
  obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 zero_lt_one zero_lt_one
  let f : ℝ → ℝ := fun _ => 0
  have hb : ∀ z ∈ Icc (0 : ℝ) 1, |f z| ≤ 0 := by simp [f]
  have hr : PartitionRefines n x n x := fun i hi => ⟨i, hi, rfl⟩
  have hz : OscillationSum f n x = 0 := by
    rw [OscillationSum, p537_l04]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h := p538_l17 hb (cellSubset hp (Finset.mem_range.mp hj))
    rw [mul_zero, ENNReal.ofReal_zero] at h
    rw [le_antisymm h bot_le, mul_zero]
  refine ⟨f, n, x, hp, hm, hb, by simp, hz.trans_lt (ENNReal.ofReal_pos.mpr zero_lt_one),
    fun _ hj => refinedCellSubset hp hp hr hj, ?_⟩
  rw [OscillationSum, p537_l04]
  exact lt_irrefl _

abbrev EqualPartitionsCanGiveEqualityForContainedCells := p539_l09_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter08
