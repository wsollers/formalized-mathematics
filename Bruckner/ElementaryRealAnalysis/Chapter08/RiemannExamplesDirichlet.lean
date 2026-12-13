import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamplesMultiplicity

/-! Example 8.14, PDF 535–536. The three disjoint groups of tags give a
uniform estimate for every sufficiently fine ordinary tagged partition. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set

local notation "D" => Chapter05.DirichletOnUnitInterval

variable {q n : ℕ} {x t : ℕ → ℝ} {E : Finset ℝ}

theorem p536_l04 (S : Finset ℕ) (x t : ℕ → ℝ) :
    (∑ i ∈ S with D (t i) = 0, (x (i + 1) - x i) * D (t i)) = 0 := by
  exact Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_zero]

abbrev ZeroHeightTagsContributeNothing := p536_l04

theorem p536_l06 (hp : IntervalPartition 0 1 n x) (ht : TagsOn n x t)
    (hE : ∀ z : ℝ, z ∈ E ↔ z ∈ Icc (0 : ℝ) 1 ∧ 1 / (q : ℝ) < D z)
    {S : Finset ℕ} (hs : S ⊆ Finset.range n)
    (hsmall : ∀ i ∈ S, t i ∉ E ∧ D (t i) ≠ 0) :
    (∑ i ∈ S, (x (i + 1) - x i) * D (t i)) ≤ 1 / (q : ℝ) := by
  have hw (i : ℕ) (hi : i ∈ Finset.range n) : 0 ≤ x (i + 1) - x i :=
    sub_nonneg.mpr (hp.2.2.2 i (Finset.mem_range.mp hi)).le
  calc
    _ ≤ ∑ i ∈ S, (x (i + 1) - x i) * (1 / (q : ℝ)) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i (hs hi))
      have hi' := Finset.mem_range.mp (hs hi)
      rcases p535_l28 hE (cellSubset hp hi' (ht i hi')) with h | h | h
      · exact ((hsmall i hi).2 h.2).elim
      · exact ((hsmall i hi).1 h.1).elim
      · exact h.2.2.2.2
    _ ≤ ∑ i ∈ Finset.range n, (x (i + 1) - x i) * (1 / (q : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
        mul_nonneg (hw i hi) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, sumWidths hp, sub_zero, one_mul]

abbrev RemainingPositiveDirichletTagsCostAtMostTheCutoff := @p536_l06

theorem p536_l08 (hp : IntervalPartition 0 1 n x) (ht : TagsOn n x t)
    (hE : ∀ z : ℝ, z ∈ E ↔ z ∈ Icc (0 : ℝ) 1 ∧ 1 / (q : ℝ) < D z)
    {δ : ℝ} (hδ : 0 < δ) (hm : MeshBelow n x δ) :
    0 ≤ TaggedSum D n x t ∧ TaggedSum D n x t ≤ (E.card : ℝ) * δ + 1 / (q : ℝ) := by
  constructor
  · refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ (Chapter05.p319_l20_corrected _).1
    exact sub_nonneg.mpr (hp.2.2.2 i (Finset.mem_range.mp hi)).le
  let S := (Finset.range n).filter fun i => ¬ t i ∈ E
  let w (i : ℕ) := (x (i + 1) - x i) * D (t i)
  have hlarge := p536_l05_bound hp ht hδ hm (E := E) (fun z hz => ((hE z).mp hz).1)
  have hsmall : (∑ i ∈ S, w i) ≤ 1 / (q : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => D (t i) = 0) w]
    have hz : (∑ i ∈ S with D (t i) = 0, w i) = 0 := p536_l04 S x t
    rw [hz, zero_add]
    apply p536_l06 hp ht hE
    · exact fun _ hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    · intro i hi
      obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
      exact ⟨(Finset.mem_filter.mp hi).2, hn⟩
  change (∑ i ∈ Finset.range n, w i) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => t i ∈ E) w]
  exact add_le_add hlarge hsmall

abbrev DirichletTaggedSumBetweenZeroAndTheCombinedBudget := @p536_l08

theorem example_8_14 : HasRiemannIntegral D 0 1 0 := by
  refine ⟨zero_lt_one, ?_⟩
  intro ε hε
  obtain ⟨q, hq, hqε⟩ := p535_l18 hε
  obtain ⟨E, hE⟩ := p535_l19 hq
  obtain ⟨r, hr, _, _⟩ := p535_l20 E
  obtain ⟨δ, hδ, _, _, _, he⟩ := p535_l21 hε hqε hr E.card
  refine ⟨δ, hδ, ?_⟩
  intro n x t hp hm ht
  obtain ⟨h₀, h₁⟩ := p536_l08 hp ht hE hδ hm
  rw [sub_zero, abs_of_nonneg h₀]
  exact h₁.trans_lt he

abbrev DirichletFunctionHasRiemannIntegralZero := example_8_14

theorem p536_l15 (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ z ∈ Ioo a b, ¬ ContinuousWithinAt D (Icc 0 1) z :=
  (Chapter05.p320_l06 a b ha hab hb).2

abbrev DirichletDiscontinuitiesMeetEveryUnitSubinterval := p536_l15

end Bruckner.ElementaryRealAnalysis.Chapter08
