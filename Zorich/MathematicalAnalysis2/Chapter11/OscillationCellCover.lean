import Zorich.MathematicalAnalysis2.Chapter11.DiscontinuityLevels
import Zorich.MathematicalAnalysis2.Chapter11.NondegenerateIntervalMeasure

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Topology
open Zorich.MathematicalAnalysis1.Chapter03
open scoped ENNReal

variable {n : ℕ} {I : CoordinateInterval n}

namespace IntervalPartition
variable (P : IntervalPartition I)

/-- Regard a cell as a subset of the domain of f. -/
def cellDomain (j : P.Index) : Set I.points :=
  Subtype.val ⁻¹' (P.cell j).points

-- PDF 129:13–17. Use ε = 1 / n₀ in the proof of necessity.
-- This is group A. The remaining indices form group B.
noncomputable def largeCells (f : I.points → ℝ) (ε : ℝ) : Finset P.Index := by
  classical
  exact Finset.univ.filter fun j =>
    ((P.cell j).points ∩ oscillationLevel f ε).Nonempty ∧
      ENNReal.ofReal (ε / 2) ≤ osc f (P.cellDomain j)

theorem mem_largeCells (f : I.points → ℝ) (ε : ℝ) (j : P.Index) :
    j ∈ P.largeCells f ε ↔
      ((P.cell j).points ∩ oscillationLevel f ε).Nonempty ∧
      ENNReal.ofReal (ε / 2) ≤ osc f (P.cellDomain j) := by
  classical
  simp only [largeCells, Finset.mem_filter, Finset.mem_univ, true_and]

-- PDF 129:18–23. Since there are only finitely many closed cells,
-- a small neighborhood of x misses all the cells not containing x.
private theorem nearbyCellsContain (x : I.points) :
    {y : I.points | ∀ j : P.Index, y ∈ P.cellDomain j → x ∈ P.cellDomain j} ∈ 𝓝 x := by
  apply eventually_all.mpr
  intro j
  by_cases incident : x ∈ P.cellDomain j
  · exact Eventually.of_forall fun _ _ => incident
  have closed : IsClosed (P.cellDomain j) :=
    (P.cell j).compact.isClosed.preimage continuous_subtype_val
  filter_upwards [closed.isOpen_compl.mem_nhds incident] with y outside
  exact fun inside => (outside inside).elim

private theorem existsCell (y : I.points) : ∃ j : P.Index, y ∈ P.cellDomain j := by
  have covered : y.val ∈ ⋃ j, (P.cell j).points := P.unionCells ▸ y.property
  obtain ⟨j, inside⟩ := mem_iUnion.mp covered
  exact ⟨j, inside⟩

-- Choose the largest oscillation among cells incident at x. At a
-- boundary, nearby points may occupy different cells. Comparing each
-- value with f(x) costs at most that one largest oscillation.
theorem incidentCellBound (f : I.points → ℝ) (x : I.points) :
    ∃ j : P.Index, x ∈ P.cellDomain j ∧
      oscillation f x ≤ osc f (P.cellDomain j) + osc f (P.cellDomain j) := by
  classical
  let incident := Finset.univ.filter fun j => x ∈ P.cellDomain j
  have contains (j) : j ∈ incident ↔ x ∈ P.cellDomain j := by simp [incident]
  obtain ⟨i, inside⟩ := P.existsCell x
  obtain ⟨j, selected, largest⟩ :=
    incident.exists_max_image (fun k => osc f (P.cellDomain k)) ⟨i, (contains i).mpr inside⟩
  refine ⟨j, (contains j).mp selected, ?_⟩
  let U := {y : I.points | ∀ k, y ∈ P.cellDomain k → x ∈ P.cellDomain k}
  have compare (y : I.points) (near : y ∈ U) :
      edist (f y) (f x) ≤ osc f (P.cellDomain j) := by
    obtain ⟨k, member⟩ := P.existsCell y
    have shared := near k member
    have estimate := Metric.edist_le_ediam_of_mem
      (mem_image_of_mem f member) (mem_image_of_mem f shared)
    exact estimate.trans (largest k ((contains k).mpr shared))
  have localBound : oscillation f x ≤ Metric.ediam (f '' U) :=
    biInf_le Metric.ediam (mem_map.mpr
      (mem_of_superset (P.nearbyCellsContain x) (subset_preimage_image f U)))
  apply localBound.trans
  apply Metric.ediam_le
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  exact (edist_triangle (f y) (f x) (f z)).trans
    (add_le_add (compare y hy) ((edist_comm _ _).trans_le (compare z hz)))

end IntervalPartition

theorem p129_l13 (P : IntervalPartition I) (f : I.points → ℝ) {ε : ℝ} (positive : 0 < ε) :
    oscillationLevel f ε ⊆ ⋃ j ∈ P.largeCells f ε, (P.cell j).points := by
  rintro _ ⟨x, high, rfl⟩
  obtain ⟨j, inside, estimate⟩ := P.incidentCellBound f x
  refine mem_iUnion₂.mpr ⟨j, (P.mem_largeCells f ε j).mpr ⟨⟨x.val, inside,
    x, high, rfl⟩, ?_⟩, inside⟩
  by_contra! small
  have gap := ENNReal.add_lt_add small small
  rw [← ENNReal.ofReal_add (half_pos positive).le (half_pos positive).le,
    add_halves] at gap
  exact gap.not_ge (le_trans high estimate)

abbrev LargeOscillationCellsCoverLevelSet := @p129_l13

end Zorich.MathematicalAnalysis2.Chapter11
