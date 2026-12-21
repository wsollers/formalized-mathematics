import Wilansky.TopologyForAnalysis.Chapter01.Conventions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set MeasureTheory Chapter01

theorem p386_l61 : ∃ G : Set ℝ, IsOpen G ∧ range ((↑) : ℚ → ℝ) ⊆ G ∧ volume G < 1 := by
  obtain ⟨G, covers, opened, small⟩ := (range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt
    (μ := volume) 1 (by rw [(countable_range _).measure_zero]; exact zero_lt_one)
  exact ⟨G, opened, covers, small⟩
abbrev OpenRationalCoverOfMeasureBelowOne := p386_l61

theorem p386_l62 : ∃ K ⊆ Icc (0 : ℝ) 1, IsCompact K ∧ K ⊆ IrrationalNumbers ∧ 0 < volume K := by
  obtain ⟨G, opened, covers, small⟩ := p386_l61
  refine ⟨Icc 0 1 \ G, sdiff_subset, isCompact_Icc.inter_right opened.isClosed_compl,
    fun _ member rational => member.2 (covers rational), ?_⟩
  apply lt_of_lt_of_le _ le_measure_sdiff
  apply tsub_pos_of_lt
  simpa [Real.volume_Icc] using small
abbrev PositiveMeasureCompactSetOfIrrationals := p386_l62

end Wilansky.TopologyForAnalysis.Appendix
