import Bruckner.ElementaryRealAnalysis.Chapter08.DarbouxSumsRefinement
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-! §8.2, Exercise 17. We first prove (d) so that a single set of tags
also gives the middle inequality in (a). No integral is used. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04

variable {a b : ℝ} {f : ℝ → ℝ} {n m : ℕ} {x y t : ℕ → ℝ}

private theorem cellImageBounds (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hp : IntervalPartition a b n x) {i : ℕ} (hi : i < n) :
    BddBelow (f '' Icc (x i) (x (i + 1))) ∧ BddAbove (f '' Icc (x i) (x (i + 1))) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨⟨-M, ?_⟩, ⟨M, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (hM z (cellSubset hp hi hz))).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (hM z (cellSubset hp hi hz))).2

theorem exercise_8_2_17_d (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hp : IntervalPartition a b n x) (ht : TagsOn n x t) :
    TaggedSum f n x t ∈ Icc (LowerSum f n x) (UpperSum f n x) := by
  rw [TaggedSum, p510_l19, LowerSum, p517_l29, UpperSum, p517_l23]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_left
      (csInf_le (cellImageBounds hb hp hi').1 (mem_image_of_mem f (ht i hi')))
      (sub_nonneg.mpr (hp.2.2.2 i hi').le)
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_left
      (le_csSup (cellImageBounds hb hp hi').2 (mem_image_of_mem f (ht i hi')))
      (sub_nonneg.mpr (hp.2.2.2 i hi').le)

abbrev EveryTaggedSumBetweenDarbouxSums := @exercise_8_2_17_d

theorem exercise_8_2_17_a (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y)
    (hr : PartitionRefines m y n x) :
    LowerSum f n x ≤ LowerSum f m y ∧ LowerSum f m y ≤ UpperSum f m y ∧
      UpperSum f m y ≤ UpperSum f n x := by
  have ht := exercise_8_2_17_d hb hq (leftTags hq)
  have hne (j : ℕ) (hj : j < m) : (f '' Icc (y j) (y (j + 1))).Nonempty :=
    ⟨_, mem_image_of_mem f (leftTags hq j hj)⟩
  refine ⟨?_, ht.1.trans ht.2, ?_⟩
  · exact weightedRefinementLe hp hq hr
      (fun i => sInf (f '' Icc (x i) (x (i + 1))))
      (fun j => sInf (f '' Icc (y j) (y (j + 1))))
      (fun i hi j hj hs => csInf_le_csInf (cellImageBounds hb hp hi).1 (hne j hj)
        (image_mono hs))
  · have hu := weightedRefinementLe hp hq hr
      (fun i => -sSup (f '' Icc (x i) (x (i + 1))))
      (fun j => -sSup (f '' Icc (y j) (y (j + 1))))
      (fun i hi j hj hs => neg_le_neg (csSup_le_csSup (cellImageBounds hb hp hi).2
        (hne j hj) (image_mono hs)))
    simpa only [UpperSum, p517_l23, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hu

abbrev RefinementTightensDarbouxBounds := @exercise_8_2_17_a

theorem exercise_8_2_17_b (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y) :
    LowerSum f n x ≤ UpperSum f m y := by
  obtain ⟨r, z, hz, hx, hy⟩ := commonRefinement hp hq
  obtain ⟨hl, hm, _⟩ := exercise_8_2_17_a hb hp hz hx
  exact hl.trans (hm.trans (exercise_8_2_17_a hb hq hz hy).2.2)

abbrev EveryLowerSumBelowEveryUpperSum := @exercise_8_2_17_b

theorem exercise_8_2_17_c (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hp : IntervalPartition a b n x) :
    sInf (f '' Icc a b) * (b - a) ≤ LowerSum f n x ∧
      LowerSum f n x ≤ UpperSum f n x ∧ UpperSum f n x ≤ sSup (f '' Icc a b) * (b - a) := by
  let y (i : ℕ) := if i = 0 then a else b
  have hq : IntervalPartition a b 1 y := by
    refine ⟨Nat.zero_lt_one, by simp [y], by simp [y], ?_⟩
    intro i hi
    have hi₀ := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    have hx : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hp.2.2.2
    simpa [hi₀, y, hp.2.1, hp.2.2.1] using hx (Nat.zero_le n) (mem_Iic.mpr le_rfl) hp.1
  have hr : PartitionRefines n x 1 y := by
    intro i _
    by_cases hi : i = 0
    · exact ⟨0, Nat.zero_le n, by simp [y, hi, hp.2.1]⟩
    · exact ⟨n, le_rfl, by simp [y, hi, hp.2.2.1]⟩
  simpa [LowerSum, p517_l29, UpperSum, p517_l23, Finset.sum_range_one, y, mul_comm] using
    exercise_8_2_17_a hb hq hp hr

abbrev DarbouxSumsWithinGlobalBounds := @exercise_8_2_17_c

/-- Use the same convex coefficients on every cell. The intermediate value
property on that cell supplies an actual tag, even for an endpoint value. -/
theorem exercise_8_2_17_e (hf : ContinuousOn f (Icc a b)) (hp : IntervalPartition a b n x)
    {v : ℝ} (hv : v ∈ Icc (LowerSum f n x) (UpperSum f n x)) :
    ∃ t : ℕ → ℝ, TagsOn n x t ∧ TaggedSum f n x t = v := by
  obtain ⟨r, s, hr, hs, hrs, he⟩ := (Convex.mem_Icc (hv.1.trans hv.2)).mp hv
  have h (i : ℕ) (hi : i < n) :
      ∃ z ∈ Icc (x i) (x (i + 1)), f z =
        r * sInf (f '' Icc (x i) (x (i + 1))) + s * sSup (f '' Icc (x i) (x (i + 1))) := by
    let S := f '' Icc (x i) (x (i + 1))
    have hc := hf.mono (cellSubset hp hi)
    have hconn : IsConnected S := (isConnected_Icc (hp.2.2.2 i hi).le).image f hc
    have hcomp : IsCompact S := isCompact_Icc.image_of_continuousOn hc
    have hle := csInf_le_csSup hconn.nonempty hcomp.bddBelow hcomp.bddAbove
    change r * sInf S + s * sSup S ∈ S
    exact (eq_Icc_of_connected_compact hconn hcomp).symm.subset
      ((Convex.mem_Icc hle).mpr ⟨r, s, hr, hs, hrs, rfl⟩)
  choose! t ht ht' using h
  refine ⟨t, ht, ?_⟩
  rw [← he, LowerSum, p517_l29, UpperSum, p517_l23, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, TaggedSum, p510_l19]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ht' i (Finset.mem_range.mp hi), mul_add, mul_left_comm _ r, mul_left_comm _ s]

abbrev ContinuousFunctionsRealizeEveryIntermediateSum := @exercise_8_2_17_e

theorem exercise_8_2_17_f :
    ∃ (f : ℝ → ℝ) (x : ℕ → ℝ), (∃ M : ℝ, ∀ z ∈ Icc 0 1, |f z| ≤ M) ∧
      ¬ ContinuousOn f (Icc 0 1) ∧ IntervalPartition 0 1 1 x ∧
      (1 / 2 : ℝ) ∈ Icc (LowerSum f 1 x) (UpperSum f 1 x) ∧
      ¬ ∃ t : ℕ → ℝ, TagsOn 1 x t ∧ TaggedSum f 1 x t = 1 / 2 := by
  let f (z : ℝ) := if z = 0 then (0 : ℝ) else 1
  let x (i : ℕ) := (i : ℝ)
  have hb : ∃ M : ℝ, ∀ z ∈ Icc 0 1, |f z| ≤ M := by
    refine ⟨1, fun z _ => ?_⟩
    by_cases h : z = 0 <;> simp [f, h]
  have hp : IntervalPartition 0 1 1 x := by
    refine ⟨Nat.zero_lt_one, by simp [x], by simp [x], fun i _ => ?_⟩
    simp [x]
  have hv : (1 / 2 : ℝ) ∈ Icc (LowerSum f 1 x) (UpperSum f 1 x) := by
    refine ⟨(exercise_8_2_17_d hb hp (leftTags hp)).1.trans ?_,
      le_trans ?_ (exercise_8_2_17_d hb hp (rightTags hp)).2⟩ <;>
      norm_num [TaggedSum, p510_l19, Finset.sum_range_one, x, f]
  have hmiss : ¬ ∃ t : ℕ → ℝ, TagsOn 1 x t ∧ TaggedSum f 1 x t = 1 / 2 := by
    rintro ⟨t, _, he⟩
    by_cases h : t 0 = 0 <;> norm_num [TaggedSum, p510_l19, Finset.sum_range_one, x, f, h] at he
  exact ⟨f, x, hb, fun hf => hmiss (exercise_8_2_17_e hf hp hv), hp, hv, hmiss⟩

abbrev DiscontinuityCanOmitIntermediateSums := exercise_8_2_17_f

end Bruckner.ElementaryRealAnalysis.Chapter08
