import Tao.Analysis2.Chapter07.ClosedBoxMeasure

/-! Corollary 7.2.7, PDFs 166–167. Squeeze between a smaller
closed box and the original closed box. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Filter Set Topology
open scoped ENNReal

variable {n : ℕ} [NeZero n]

theorem p166_l46 (B : BoxData n) (h : ∀ i, B.lo i < B.hi i) :
    cost B ≤ outer (inside B) := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < (B.hi i - B.lo i) / 2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (half_pos (sub_pos.mpr (h i))))
  apply le_of_tendsto (p163_l44 B (-1))
  filter_upwards [self_mem_nhdsWithin,hε] with ε hp he
  have hpos : 0 < ε := hp
  let C : BoxData n := ⟨fun i => B.lo i - (-1) * ε,fun i => B.hi i + (-1) * ε,
    fun i => by linarith [he i]⟩
  have hs : closedBox C ⊆ inside B := by
    intro x hx i
    have hl : B.lo i - (-1) * ε ≤ x i := hx.1 i
    have hu : x i ≤ B.hi i + (-1) * ε := hx.2 i
    exact ⟨by linarith,by linarith⟩
  exact (proposition_7_2_6 C).symm.trans_le (lemma_7_2_5_vii hs)

abbrev InnerClosedBoxBound := @p166_l46

theorem corollary_7_2_7 (B : BoxData n) : outer (inside B) = cost B := by
  refine le_antisymm ((lemma_7_2_5_vii (inside_subset B)).trans_eq
    (proposition_7_2_6 B)) ?_
  by_cases h : ∀ i, B.lo i < B.hi i
  · exact p166_l46 B h
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨he,hv⟩ := p161_l39 B (le_antisymm hi (B.ordered i))
  simp [cost,hv,he,lemma_7_2_5_v]

abbrev OpenBoxOuterMeasure := @corollary_7_2_7

theorem p166_l45 : p160_l51 (outer (n := n)) := by
  change outer (closedBox (unitBox n)) = 1
  rw [proposition_7_2_6,cost,(p161_l36 n).2,ENNReal.ofReal_one]

abbrev OuterNormalization := @p166_l45

theorem p159_l22 : outer (inside (unitBox n)) = 1 := by
  rw [corollary_7_2_7,cost,(p161_l36 n).2,ENNReal.ofReal_one]

abbrev OpenUnitCubeOuterMeasure := @p159_l22

end

end Tao.Analysis2.Chapter07
