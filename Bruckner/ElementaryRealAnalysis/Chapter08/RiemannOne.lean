import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannFine
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannOneCells

/-! §8.6.2, Theorem 8.16. A single partition for half the tolerance
controls every sufficiently fine partition, regardless of its nodes. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04
open scoped ENNReal

variable {a b ε M δ : ℝ} {f : ℝ → ℝ} {n m : ℕ} {x y : ℕ → ℝ}

theorem p538_l14 (hab : a < b) (h : RiemannIntegrable f a b) (hε : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧
      OscillationSum f n x < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hs⟩ := (theorem_8_15 hab).mp h ε hε
  obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hab hδ
  exact ⟨n, x, hp, hs n x hp hm⟩

abbrev IntegrabilitySuppliesOneSmallOscillationSum := @p538_l14

theorem p538_l16 (h : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (x : ℕ → ℝ),
    IntervalPartition a b n x ∧ OscillationSum f n x < ENNReal.ofReal ε) :
    ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M := by
  obtain ⟨n, x, hp, hs⟩ := h 1 zero_lt_one
  exact bounded_of_oscillationSum_lt_top hp (hs.trans ENNReal.ofReal_lt_top)

abbrev OnePartitionCriterionForcesBoundedness := @p538_l16

theorem p538_l20 (n : ℕ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * M * n * δ < ε := by
  let R := 2 * M * (n : ℝ)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg zero_le_two hM) (Nat.cast_nonneg n)
  have hd := add_pos_of_nonneg_of_pos hR zero_lt_one
  have hδ := div_pos hε hd
  refine ⟨ε / (R + 1), hδ, ?_⟩
  exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right R zero_lt_one) hδ).trans_eq
    (mul_div_cancel₀ ε hd.ne')

abbrev MeshWithSmallCrossingBudget := @p538_l20

theorem p539_l14 (hp : IntervalPartition a b n x) (hq : IntervalPartition a b m y)
    (hb : ∀ z ∈ Icc a b, |f z| ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hs : OscillationSum f n x < ENNReal.ofReal ε)
    (hcost : 2 * M * n * δ < ε) (hm : MeshBelow m y δ) :
    OscillationSum f m y < ENNReal.ofReal (2 * M * n * δ) + ENNReal.ofReal ε ∧
      ENNReal.ofReal (2 * M * n * δ) + ENNReal.ofReal ε < ENNReal.ofReal (2 * ε) := by
  classical
  let C := (Finset.range m).filter fun j =>
    ∃ k ∈ Finset.Ioo 0 n, x k ∈ Ioo (y j) (y (j + 1))
  have hC : C ⊆ Finset.range m := Finset.filter_subset _ _
  have hcross (j : ℕ) (hj : j ∈ C) :
      ∃ k ∈ Finset.Ioo 0 n, x k ∈ Ioo (y j) (y (j + 1)) := (Finset.mem_filter.mp hj).2
  have hinside (j : ℕ) (hj : j ∈ Finset.range m \ C) :
      ∃ i < n, Icc (y j) (y (j + 1)) ⊆ Icc (x i) (x (i + 1)) := by
    obtain ⟨hj', hjC⟩ := Finset.mem_sdiff.mp hj
    exact (p538_l26 hp hq (Finset.mem_range.mp hj')).mpr fun h =>
      hjC (Finset.mem_filter.mpr ⟨hj', h⟩)
  have h₁ := p539_l04 hq hm hδ hb hC hcross
  have h₂ := p539_l09_corrected f hp hq Finset.sdiff_subset hinside
  constructor
  · rw [OscillationSum, p537_l04, ← Finset.sum_sdiff hC, add_comm]
    exact ENNReal.add_lt_add_of_le_of_lt (h₁.trans_lt ENNReal.ofReal_lt_top).ne h₁
      (h₂.trans_lt hs)
  · rw [two_mul ε, ENNReal.ofReal_add hε.le hε.le]
    exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hcost)

abbrev FineOscillationSumBelowTwiceTolerance := @p539_l14

theorem theorem_8_16 {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) :
    RiemannIntegrable f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (x : ℕ → ℝ),
      Chapter04.IntervalPartition a b n x ∧ OscillationSum f n x < ENNReal.ofReal ε := by
  constructor
  · exact fun h _ hε => p538_l14 hab h hε
  · intro h
    obtain ⟨M, hb⟩ := p538_l16 h
    have hM := (abs_nonneg _).trans (hb a (left_mem_Icc.mpr hab.le))
    apply (theorem_8_15 hab).mpr
    intro ε hε
    obtain ⟨n, x, hp, hs⟩ := h _ (half_pos hε)
    obtain ⟨δ, hδ, hcost⟩ := p538_l20 n hM (half_pos hε)
    refine ⟨δ, hδ, fun m y hq hm => ?_⟩
    obtain ⟨h₁, h₂⟩ := p539_l14 hp hq hb (half_pos hε) hδ hs hcost hm
    rw [two_mul (ε / 2), add_halves] at h₂
    exact h₁.trans h₂

abbrev RiemannIntegrableIffOneSmallOscillationSumPerTolerance := @theorem_8_16

end Bruckner.ElementaryRealAnalysis.Chapter08
