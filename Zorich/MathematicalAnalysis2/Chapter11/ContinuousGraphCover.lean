import Zorich.MathematicalAnalysis2.Chapter11.NondegenerateIntervalMeasure
import Mathlib.Algebra.BigOperators.Fin

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Metric
noncomputable section

variable {n : ℕ} {I : CoordinateInterval n}

-- Append the height as the last coordinate of a graph point.
def graphOver (E : Set (Fin n → ℝ)) (f : E → ℝ) : Set (Fin (n+1) → ℝ) :=
  range fun x : E => Fin.snoc x.val (f x)

-- The Euclidean diameter of a box bounds the distance in the
-- coordinate product metric as well.
theorem CoordinateInterval.dist_le_diameter {x y : Fin n → ℝ}
    (hx : x ∈ I.points) (hy : y ∈ I.points) : dist x y ≤ I.diameter := by
  let embed : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have bounded := (I.compact.image (show Continuous embed from PiLp.continuous_toLp _ _)).isBounded
  have euclidean : dist (embed x) (embed y) ≤ I.diameter :=
    Metric.dist_le_diam_of_mem bounded (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  apply le_trans _ euclidean
  exact (dist_pi_le_iff dist_nonneg).mpr fun i => PiLp.dist_apply_le (embed x) (embed y) i

-- PDF 127:27–31. Extend the base cell by the vertical interval
-- from the sampled value minus ε to the sampled value plus ε.
def CoordinateInterval.slab (K : CoordinateInterval n) (height : ℝ)
    {ε : ℝ} (positive : 0 < ε) : CoordinateInterval (n+1) where
  lower := Fin.snoc K.lower (height - ε)
  upper := Fin.snoc K.upper (height + ε)
  ordered := by
    intro i
    cases i using Fin.lastCases
    · simp only [Fin.snoc_last]
      linarith
    · simp only [Fin.snoc_castSucc]
      exact K.ordered _

theorem CoordinateInterval.mem_slab {x : Fin n → ℝ} {y height ε : ℝ}
    (positive : 0 < ε) (inside : x ∈ I.points) (close : |y - height| < ε) :
    Fin.snoc x y ∈ (I.slab height positive).points := by
  intro i
  cases i using Fin.lastCases
  · simp only [slab, Fin.snoc_last]
    rw [abs_lt] at close
    constructor <;> linarith
  · simp only [slab, Fin.snoc_castSucc]
    exact inside _

theorem CoordinateInterval.slab_volume (K : CoordinateInterval n) (height : ℝ)
    {ε : ℝ} (positive : 0 < ε) :
    (K.slab height positive).volume = K.volume * (2 * ε) := by
  unfold CoordinateInterval.volume definition_11_1_2
  rw [Fin.prod_univ_castSucc]
  simp only [slab, Fin.snoc_last, Fin.snoc_castSucc]
  rw [show height + ε - (height - ε) = 2 * ε by ring]

-- PDF 127:22–39. Choose the mesh from uniform continuity. Using
-- ε/2 for the variation bounds the oscillation strictly below ε.
private theorem graphCover (f : I.points → ℝ) (continuous : Continuous f)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ (P : IntervalPartition I) (K : P.Index → CoordinateInterval (n+1)),
      graphOver I.points f ⊆ (⋃ j, (K j).points) ∧
      ∑ j, (K j).volume = 2 * ε * I.volume := by
  letI : CompactSpace I.points := isCompact_iff_compactSpace.mp I.compact
  have uniform := CompactSpace.uniformContinuous_of_continuous continuous
  obtain ⟨δ, radius, varies⟩ := Metric.uniformContinuous_iff.mp uniform _ (half_pos positive)
  obtain ⟨Q, fine⟩ := arbitrarilyFinePartitions I radius
  let P := Q.partition
  let K := fun j => (P.cell j).slab (f (Q.point j)) positive
  refine ⟨P, K, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨j, inside⟩ := mem_iUnion.mp ((Set.ext_iff.mp P.unionCells x.val).mp x.property)
    have near : dist x (Q.point j) < δ := by
      have diameter : (P.cell j).diameter ≤ P.mesh :=
        Finset.le_sup' (fun k => (P.cell k).diameter) (Finset.mem_univ j)
      exact (CoordinateInterval.dist_le_diameter inside (Q.member j)).trans_lt
        (diameter.trans_lt fine)
    have close := (varies near).trans (half_lt_self positive)
    rw [Real.dist_eq] at close
    exact mem_iUnion.mpr ⟨j, CoordinateInterval.mem_slab positive inside close⟩
  · have total := lemma_11_1_1_b I P.cell P.unionCells P.disjointInteriors
    simp only [K, CoordinateInterval.slab_volume]
    rw [← Finset.sum_mul, ← total, mul_comm]

theorem example_11_1_2 (f : I.points → ℝ) (continuous : Continuous f) :
    MeasureZero (graphOver I.points f) := by
  intro η tolerance
  -- The extra one in the denominator allows zero-volume bases.
  let ε := η / (2 * (I.volume + 1))
  have denominator : 0 < 2 * (I.volume + 1) := by
    have := I.volume_nonneg
    positivity
  have positive : 0 < ε := div_pos tolerance denominator
  obtain ⟨P, K, cover, volume⟩ := graphCover f continuous positive
  refine ⟨P.Index, inferInstance, K, cover, (hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype, volume]
  have scale : ε * (2 * (I.volume + 1)) = η := div_mul_cancel₀ _ denominator.ne'
  linarith

abbrev ContinuousGraphOverIntervalHasMeasureZero := @example_11_1_2

end
end Zorich.MathematicalAnalysis2.Chapter11
