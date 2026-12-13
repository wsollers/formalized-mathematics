import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! §8.3, Properties 8.4–8.7. Term `k` uses the book's partition `π_(k+1)`.
The number of cells need not be `k + 1`. In comparisons and linear combinations
the functions share both the partition and its tags. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Filter Set
open scoped Topology

noncomputable section

variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem p518_l23 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    HasCauchyIntegral f a b (∫ u in a..b, f u) :=
  (definition_8_2_iff hab hf).mpr rfl

abbrev ContinuousIntegralsExistOnProperIntervals := @p518_l23

theorem p518_l26 (hab : a < b) :
    ∃ (n : ℕ → ℕ) (x : ℕ → ℕ → ℝ), ∀ k : ℕ,
      IntervalPartition a b (n k) (x k) ∧ MeshBelow (n k) (x k) (1 / ((k : ℝ) + 1)) := by
  have h (k : ℕ) := Chapter05.p344_l24 hab
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (zero_lt_one : (0 : ℝ) < 1)))
  choose n x hp hm using h
  exact ⟨n, x, fun k => ⟨hp k, hm k⟩⟩

abbrev PartitionsWithReciprocalMeshBounds := @p518_l26

abbrev p518_l27 (f : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ := TaggedSum f n x x

abbrev LeftEndpointSum := p518_l27

section Sequences

variable {n : ℕ → ℕ} {x t : ℕ → ℕ → ℝ}

theorem p519_l05 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hp : ∀ k, IntervalPartition a b (n k) (x k))
    (hm : ∀ k, MeshBelow (n k) (x k) (1 / ((k : ℝ) + 1)))
    (ht : ∀ k, TagsOn (n k) (x k) (t k)) :
    Tendsto (fun k => TaggedSum f (n k) (x k) (t k)) atTop (𝓝 (∫ u in a..b, f u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (p518_l23 hab hf).2.2 ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hδ)] with k hk
  rw [Real.dist_eq]
  exact h _ _ _ (hp k) (fun i hi => (hm k i hi).trans hk) (ht k)

abbrev ReciprocalMeshTaggedSumsConverge := @p519_l05

theorem p519_l05_left (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hp : ∀ k, IntervalPartition a b (n k) (x k))
    (hm : ∀ k, MeshBelow (n k) (x k) (1 / ((k : ℝ) + 1))) :
    Tendsto (fun k => LeftEndpointSum f (n k) (x k)) atTop (𝓝 (∫ u in a..b, f u)) :=
  p519_l05 hab hf hp hm (fun k => leftTags (hp k))

abbrev ReciprocalMeshLeftSumsConverge := @p519_l05_left

end Sequences

section Joining

variable {n m : ℕ} {x y z t : ℕ → ℝ}

theorem p519_l22 {δ : ℝ} (hp : IntervalPartition a b n x) (hq : IntervalPartition b c m y)
    (hx : MeshBelow n x δ) (hy : MeshBelow m y δ) :
    ∃ z : ℕ → ℝ, IntervalPartition a c (n + m) z ∧ MeshBelow (n + m) z δ ∧ z n = b := by
  let z (i : ℕ) := if i < n then x i else y (i - n)
  have hr (j : ℕ) : z (n + j) = y j := by
    simp only [z, if_neg (Nat.not_lt.mpr (Nat.le_add_right n j)), Nat.add_sub_cancel_left]
  have hb : z n = b := (hr 0).trans hq.2.1
  have hl (i : ℕ) (hi : i ≤ n) : z i = x i := by
    rcases hi.eq_or_lt with rfl | h
    · exact hb.trans hp.2.2.1.symm
    · exact if_pos h
  have step (i : ℕ) (hi : i < n + m) :
      z i < z (i + 1) ∧ z (i + 1) - z i < δ := by
    by_cases h : i < n
    · rw [hl i h.le, hl _ (Nat.succ_le_of_lt h)]
      exact ⟨hp.2.2.2 i h, hx i h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hj : j < m := Nat.lt_of_add_lt_add_left hi
    rw [Nat.add_assoc, hr, hr]
    exact ⟨hq.2.2.2 j hj, hy j hj⟩
  exact ⟨z, ⟨Nat.add_pos_left hp.1 _, (hl 0 (Nat.zero_le n)).trans hp.2.1,
      (hr m).trans hq.2.2.1, fun i hi => (step i hi).1⟩,
    fun i hi => (step i hi).2, hb⟩

abbrev JoinFinePartitionsAtTheMiddlePoint := @p519_l22

theorem p519_l24 {δ : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hp : IntervalPartition a c (n + m) z) (hw : MeshBelow (n + m) z δ)
    (hb : z n = b) (ht : TagsOn (n + m) z t) :
    (IntervalPartition a b n z ∧ MeshBelow n z δ ∧ TagsOn n z t) ∧
    (IntervalPartition b c m (fun j => z (n + j)) ∧ MeshBelow m (fun j => z (n + j)) δ ∧
      TagsOn m (fun j => z (n + j)) (fun j => t (n + j))) := by
  have hl (i : ℕ) (hi : i < n) := hi.trans_le (Nat.le_add_right n m)
  have hr (j : ℕ) (hj : j < m) := Nat.add_lt_add_left hj n
  refine ⟨⟨⟨hn, hp.2.1, hb, fun i hi => hp.2.2.2 i (hl i hi)⟩,
    fun i hi => hw i (hl i hi), fun i hi => ht i (hl i hi)⟩,
    ⟨hm, hb, hp.2.2.1, ?_⟩, ?_, ?_⟩
  · intro j hj
    simpa only [Nat.add_assoc] using hp.2.2.2 _ (hr j hj)
  · intro j hj
    simpa only [Nat.add_assoc] using hw _ (hr j hj)
  · intro j hj
    simpa only [Nat.add_assoc] using ht _ (hr j hj)

abbrev SplitFineTaggedPartitionAtAnInteriorNode := @p519_l24

theorem p519_l28 (f : ℝ → ℝ) (n m : ℕ) (z t : ℕ → ℝ) :
    TaggedSum f (n + m) z t = TaggedSum f n z t +
      TaggedSum f m (fun j => z (n + j)) (fun j => t (n + j)) := by
  simpa only [TaggedSum, p510_l19, Nat.add_assoc] using
    Finset.sum_range_add (fun i => (z (i + 1) - z i) * f (t i)) n m

abbrev SplitTaggedSumAtTheMiddlePoint := p519_l28

end Joining

theorem theorem_8_4 (hab : a < b) (hbc : b < c) (hf : ContinuousOn f (Icc a c)) :
    (∫ u in a..b, f u) + (∫ u in b..c, f u) = ∫ u in a..c, f u := by
  obtain ⟨n, x, hx⟩ := p518_l26 hab
  obtain ⟨m, y, hy⟩ := p518_l26 hbc
  choose z hp hm hb using
    fun k => p519_l22 (hx k).1 (hy k).1 (hx k).2 (hy k).2
  have hs := fun k => p519_l24 (hx k).1.1 (hy k).1.1 (hp k) (hm k) (hb k) (leftTags (hp k))
  have h₁ := p519_l05_left hab (hf.mono (Icc_subset_Icc le_rfl hbc.le))
    (fun k => (hs k).1.1) (fun k => (hs k).1.2.1)
  have h₂ := p519_l05_left hbc (hf.mono (Icc_subset_Icc hab.le le_rfl))
    (n := m) (x := fun k j => z k (n k + j)) (fun k => (hs k).2.1) (fun k => (hs k).2.2.1)
  have h₃ := p519_l05_left (hab.trans hbc) hf (n := fun k => n k + m k) hp hm
  exact tendsto_nhds_unique (h₁.add h₂)
    (h₃.congr' (Eventually.of_forall fun k => p519_l28 f (n k) (m k) (z k) (z k)))

abbrev AdditivePropertyOfTheIntegral := @theorem_8_4

section CommonSums

variable {n : ℕ → ℕ} {x t : ℕ → ℕ → ℝ}

theorem p519_l45 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp : ∀ k, IntervalPartition a b (n k) (x k))
    (hm : ∀ k, MeshBelow (n k) (x k) (1 / ((k : ℝ) + 1)))
    (ht : ∀ k, TagsOn (n k) (x k) (t k)) :
    Tendsto (fun k => TaggedSum f (n k) (x k) (t k)) atTop (𝓝 (∫ u in a..b, f u)) ∧
    Tendsto (fun k => TaggedSum g (n k) (x k) (t k)) atTop (𝓝 (∫ u in a..b, g u)) :=
  ⟨p519_l05 hab hf hp hm ht, p519_l05 hab hg hp hm ht⟩

abbrev SimultaneousLimitsOnCommonTaggedPartitions := @p519_l45

theorem p520_l11 (f g : ℝ → ℝ) (α β : ℝ) (r : ℕ) (y s : ℕ → ℝ) :
    TaggedSum (fun u => α * f u + β * g u) r y s =
      α * TaggedSum f r y s + β * TaggedSum g r y s := by
  unfold TaggedSum p510_l19
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

abbrev LinearCombinationOfCommonTaggedSums := p520_l11

theorem p520_l14 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (α β : ℝ) (hp : ∀ k, IntervalPartition a b (n k) (x k))
    (hm : ∀ k, MeshBelow (n k) (x k) (1 / ((k : ℝ) + 1)))
    (ht : ∀ k, TagsOn (n k) (x k) (t k)) :
    ContinuousOn (fun u => α * f u + β * g u) (Icc a b) ∧
      Tendsto (fun k => TaggedSum (fun u => α * f u + β * g u) (n k) (x k) (t k))
        atTop (𝓝 (∫ u in a..b, α * f u + β * g u)) := by
  have h : ContinuousOn (fun u => α * f u + β * g u) (Icc a b) :=
    (continuousOn_const.mul hf).add (continuousOn_const.mul hg)
  exact ⟨h, p519_l05 hab h hp hm ht⟩

abbrev ContinuousLinearCombinationHasItsOwnSumLimit := @p520_l14

theorem theorem_8_5 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (α β : ℝ) :
    (∫ u in a..b, α * f u + β * g u) = α * (∫ u in a..b, f u) + β * (∫ u in a..b, g u) := by
  obtain ⟨r, y, hy⟩ := p518_l26 hab
  have hp := fun k => (hy k).1
  have hm := fun k => (hy k).2
  have ht := fun k => leftTags (hp k)
  obtain ⟨h₁, h₂⟩ := p519_l45 hab hf hg hp hm ht
  have h₃ := (p520_l14 hab hf hg α β hp hm ht).2
  exact tendsto_nhds_unique
    (h₃.congr' (Eventually.of_forall fun k => p520_l11 f g α β (r k) (y k) (y k)))
    ((h₁.const_mul α).add (h₂.const_mul β))

abbrev LinearPropertyOfTheIntegral := @theorem_8_5

theorem p520_l42 {r : ℕ} {y s : ℕ → ℝ} (hp : IntervalPartition a b r y)
    (ht : TagsOn r y s) (hfg : ∀ u ∈ Icc a b, f u ≤ g u) :
    TaggedSum f r y s ≤ TaggedSum g r y s := by
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (hfg _ (cellSubset hp h (ht i h)))
    (sub_nonneg.mpr (hp.2.2.2 i h).le)

abbrev CommonTaggedSumsPreserveOrder := @p520_l42

theorem theorem_8_6 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ u ∈ Icc a b, f u ≤ g u) :
    (∫ u in a..b, f u) ≤ ∫ u in a..b, g u := by
  obtain ⟨r, y, hy⟩ := p518_l26 hab
  obtain ⟨h₁, h₂⟩ := p519_l45 hab hf hg (fun k => (hy k).1) (fun k => (hy k).2)
    (fun k => leftTags (hy k).1)
  exact le_of_tendsto_of_tendsto' h₁ h₂ fun k => p520_l42 (hy k).1 (leftTags (hy k).1) hfg

abbrev MonotonePropertyOfTheIntegral := @theorem_8_6

end CommonSums

theorem p521_l36 (f : ℝ → ℝ) (u : ℝ) : -|f u| ≤ f u ∧ f u ≤ |f u| :=
  abs_le.mp le_rfl

abbrev PointwiseAbsoluteBounds := p521_l36

theorem p521_l07 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    -(∫ u in a..b, |f u|) ≤ (∫ u in a..b, f u) ∧
      (∫ u in a..b, f u) ≤ ∫ u in a..b, |f u| := by
  have h : (∫ u in a..b, -|f u|) ≤ ∫ u in a..b, f u :=
    theorem_8_6 hab hf.abs.neg hf (fun u _ => (p521_l36 f u).1)
  rw [intervalIntegral.integral_neg] at h
  exact ⟨h, theorem_8_6 hab hf hf.abs (fun u _ => (p521_l36 f u).2)⟩

abbrev TwoSidedAbsoluteIntegralBounds := @p521_l07

theorem theorem_8_7 (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    |∫ u in a..b, f u| ≤ ∫ u in a..b, |f u| :=
  abs_le.mpr (p521_l07 hab hf)

abbrev AbsolutePropertyOfTheIntegral := @theorem_8_7

end

end Bruckner.ElementaryRealAnalysis.Chapter08
