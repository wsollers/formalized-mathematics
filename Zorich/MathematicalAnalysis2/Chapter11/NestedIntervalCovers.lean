import Zorich.MathematicalAnalysis2.Chapter09.Hausdorff
import Zorich.MathematicalAnalysis2.Chapter11.CompactOscillationLevels
import Mathlib.Topology.MetricSpace.Thickening

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Metric Chapter09
noncomputable section

variable {n : ℕ} {ι : Type} (J : ι → CoordinateInterval n)

-- PDF 129:47 and 130:3–6. In the unions C₂ and C₃ each interval
-- is expanded about its own center.
def doubledCover : Set (Fin n → ℝ) :=
  ⋃ i, ((J i).expand (show (1 : ℝ) < 2 by norm_num)).points

def tripledCover : Set (Fin n → ℝ) :=
  ⋃ i, ((J i).expand (show (1 : ℝ) < 3 by norm_num)).points

theorem coverInsideDoubled (proper : ∀ i, (J i).Nondegenerate) :
    (⋃ i, (J i).points) ⊆ interior (doubledCover J) := by
  apply iUnion_subset
  intro i
  exact ((J i).subset_expand_interior (proper i) (show (1 : ℝ) < 2 by norm_num)).trans
    (interior_mono (fun _ hx => mem_iUnion.mpr ⟨i, hx⟩))

theorem doubledInsideTripled (proper : ∀ i, (J i).Nondegenerate) :
    doubledCover J ⊆ interior (tripledCover J) := by
  apply iUnion_subset
  intro i
  let triple := (J i).expand (show (1 : ℝ) < 3 by norm_num)
  apply Subset.trans _ (interior_mono (show triple.points ⊆ tripledCover J from
    fun _ hx => mem_iUnion.mpr ⟨i, hx⟩))
  rw [CoordinateInterval.interiorPoints]
  intro x member k
  have ends := member k
  have width := proper i k
  simp only [triple, CoordinateInterval.expand] at ends ⊢
  constructor <;> linarith

variable [Fintype ι]

theorem compactDoubledCover : IsCompact (doubledCover J) :=
  isCompact_iUnion fun i => ((J i).expand (show (1 : ℝ) < 2 by norm_num)).compact

-- Compactness gives one positive margin for the entire inner
-- union, including when the covering family is empty. The product
-- distance used here is bounded above by Euclidean distance.
theorem doubledCoverMargin (proper : ∀ i, (J i).Nondegenerate) :
    ∃ d > 0, ∀ x ∈ doubledCover J, ∀ y, dist x y < d → y ∈ interior (tripledCover J) := by
  obtain ⟨d, positive, inside⟩ := (compactDoubledCover J).exists_thickening_subset_open
    isOpen_interior (doubledInsideTripled J proper)
  refine ⟨d, positive, fun x hx y near => inside (mem_thickening_iff.mpr ?_)⟩
  exact ⟨x, hx, by rwa [dist_comm]⟩

/-- Boundary points viewed in the Euclidean metric used for mesh and diameter. -/
def euclideanBoundary (E : Set (Fin n → ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 '' frontier E

-- The distance of §9.1 is defined for nonempty sets. Every pair
-- of boundary points is separated by the same positive margin.
theorem p129_l47 {E : Set (Fin n → ℝ)} (cover : E ⊆ ⋃ i, (J i).points)
    (proper : ∀ i, (J i).Nondegenerate) :
    E ⊆ interior (doubledCover J) ∧
    ((frontier (doubledCover J)).Nonempty → (frontier (tripledCover J)).Nonempty →
      0 < SetDistance (euclideanBoundary (doubledCover J))
        (euclideanBoundary (tripledCover J))) := by
  refine ⟨cover.trans (coverInsideDoubled J proper), ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨d, positive, margin⟩ := doubledCoverMargin J proper
  let embed : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  apply positive.trans_le
  apply le_csInf
  · exact ⟨dist (embed a) (embed b), embed a, ⟨a, ha, rfl⟩, embed b, ⟨b, hb, rfl⟩, rfl⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  have inside : x ∈ doubledCover J := by
    have member := hx.1
    rwa [(compactDoubledCover J).isClosed.closure_eq] at member
  have comparison : dist x y ≤ dist (embed x) (embed y) :=
    (dist_pi_le_iff dist_nonneg).mpr fun i => PiLp.dist_apply_le (embed x) (embed y) i
  exact (le_of_not_gt fun near => hy.2 (margin x inside y near)).trans comparison

abbrev DoubledAndTripledCoversHaveSeparatedBoundaries := @p129_l47

end
end Zorich.MathematicalAnalysis2.Chapter11
