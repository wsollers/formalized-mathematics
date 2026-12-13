import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! §8.6, PDF 533–535. The mesh goes to zero, but the tags are free.
In Example 8.13 two choices on the very same partition suffice. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set Filter
open Chapter05 (RealCharacteristic)
open scoped Topology

variable {a b I : ℝ} {f : ℝ → ℝ} {n : ℕ} {x t : ℕ → ℝ}

abbrev p533_l29 := @Chapter04.p268_l06
abbrev PartitionAsConsecutiveClosedCells := @p533_l29

theorem p533_l34 (P : ℕ → ℝ → Prop)
    (h : ∀ i < n, ∃ z ∈ Icc (x i) (x (i + 1)), P i z) :
    ∃ t, TagsOn n x t ∧ ∀ i < n, P i (t i) := by
  choose! t ht hP using h
  exact ⟨t, ht, hP⟩

abbrev ChooseAssociatedPointsIndependently := @p533_l34

theorem p533_l36 (hab : a < b) :
    HasRiemannIntegral f a b I ↔
      ∀ (m : ℕ → ℕ) (u v : ℕ → ℕ → ℝ),
        (∀ k, IntervalPartition a b (m k) (u k)) →
        (∀ k, TagsOn (m k) (u k) (v k)) →
        (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, MeshBelow (m k) (u k) δ) →
        Tendsto (fun k => TaggedSum f (m k) (u k) (v k)) atTop (𝓝 I) := by
  constructor
  · intro h m u v hp ht hm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := h.2 ε hε
    filter_upwards [hm δ hδ] with k hk
    rw [Real.dist_eq]
    exact hclose _ _ _ (hp k) hk (ht k)
  intro h
  refine ⟨hab, ?_⟩
  intro ε hε
  by_contra hbad
  push Not at hbad
  have hseq (k : ℕ) := hbad (1 / ((k : ℝ) + 1)) (by positivity)
  choose m u v hp hm ht he using hseq
  have hmesh (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, MeshBelow (m k) (u k) δ := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hδ)] with k hk
    exact fun i hi => (hm k i hi).trans hk
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (h m u v hp ht hmesh) ε hε).exists
  rw [Real.dist_eq] at hk
  exact (he k).not_gt hk

abbrev RiemannIntegralIffCommonLimitOfShrinkingTaggedSums := @p533_l36

theorem p534_l21 (z : ℝ) : RealCharacteristic RationalPoints z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ RationalPoints
  · rw [(Chapter05.p318_l33 z).1 hz]
    exact right_mem_Icc.mpr zero_le_one
  rw [(Chapter05.p318_l33 z).2 hz]
  exact left_mem_Icc.mpr zero_le_one

abbrev RationalCharacteristicBetweenZeroAndOne := p534_l21

theorem p534_l23 (hp : IntervalPartition a b n x) (hr : ∀ i < n, t i ∈ RationalPoints) :
    TaggedSum (RealCharacteristic RationalPoints) n x t =
      (∑ i ∈ Finset.range n, (x (i + 1) - x i)) ∧
    (∑ i ∈ Finset.range n, (x (i + 1) - x i)) = b - a := by
  refine ⟨Finset.sum_congr rfl ?_, sumWidths hp⟩
  intro i hi
  rw [(Chapter05.p318_l33 _).1 (hr i (Finset.mem_range.mp hi)), mul_one]

abbrev RationalTagsGiveTheSumOfWidths := @p534_l23

theorem p535_l04 (x : ℕ → ℝ) (hi : ∀ i < n, Irrational (t i)) :
    TaggedSum (RealCharacteristic RationalPoints) n x t = 0 := by
  apply Finset.sum_eq_zero
  intro i h
  rw [(Chapter05.p318_l33 _).2 (hi i (Finset.mem_range.mp h)), mul_zero]

abbrev IrrationalTagsGiveZero := @p535_l04

theorem p535_l10 (hp : IntervalPartition 0 1 n x) :
    (∃ t, TagsOn n x t ∧ (∀ i < n, t i ∈ RationalPoints) ∧
      TaggedSum (RealCharacteristic RationalPoints) n x t = 1) ∧
    (∃ t, TagsOn n x t ∧ (∀ i < n, Irrational (t i)) ∧
      TaggedSum (RealCharacteristic RationalPoints) n x t = 0) := by
  have hd (i : ℕ) (hi : i < n) := example_4_2_5.2 _ _ (hp.2.2.2 i hi)
  obtain ⟨s, hs, hr⟩ := p533_l34 (n := n) (x := x) (fun _ z => z ∈ RationalPoints) (by
    intro i hi
    obtain ⟨z, hz, hz'⟩ := (hd i hi).1
    exact ⟨z, Ioo_subset_Icc_self hz, hz'⟩)
  obtain ⟨t, ht, hi⟩ := p533_l34 (n := n) (x := x) (fun _ z => Irrational z) (by
    intro i h
    obtain ⟨z, hz, hz'⟩ := (hd i h).2
    exact ⟨z, Ioo_subset_Icc_self hz, hz'⟩)
  obtain ⟨h₁, h₂⟩ := p534_l23 hp hr
  exact ⟨⟨s, hs, hr, h₁.trans (h₂.trans (sub_zero _))⟩, t, ht, hi, p535_l04 x hi⟩

abbrev BothExtremeSumsOnEveryUnitPartition := @p535_l10

theorem example_8_13 :
    (∀ z ∈ Icc (0 : ℝ) 1, |RealCharacteristic RationalPoints z| ≤ 1) ∧
    ¬ RiemannIntegrable (RealCharacteristic RationalPoints) 0 1 := by
  constructor
  · intro z _
    rw [abs_of_nonneg (p534_l21 z).1]
    exact (p534_l21 z).2
  rintro ⟨I, hI⟩
  obtain ⟨δ, hδ, h⟩ := hI.2 (1 / 2) (by norm_num)
  obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hI.1 hδ
  obtain ⟨⟨s, hs, _, es⟩, ⟨t, ht, _, et⟩⟩ := p535_l10 hp
  have h₁ := h n x s hp hm hs
  have h₀ := h n x t hp hm ht
  rw [es, abs_lt] at h₁
  rw [et, abs_lt] at h₀
  linarith only [h₁.2, h₀.1]

abbrev BoundedRationalCharacteristicNotRiemannIntegrable := example_8_13

end Bruckner.ElementaryRealAnalysis.Chapter08
