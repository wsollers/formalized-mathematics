import Zorich.MathematicalAnalysis2.Chapter11.AdaptiveGraphSubdivision

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Metric GraphSubdivision
open scoped Classical

variable {n : ℕ} {M : Set (Fin n → ℝ)}

-- On an arbitrary subset continuity is local. In each sufficiently
-- small cell containing x we may use the height f(x) for all points
-- of M in the cell, including points on its boundary.
private theorem graphInBox (I : CoordinateInterval n) (f : M → ℝ)
    (continuous : Continuous f) :
    MeasureZero {z | ∃ x : M, x.val ∈ I.points ∧ Fin.snoc x.val (f x) = z} := by
  intro η tolerance
  let ε := η / (2 * (I.volume + 1))
  have denominator : 0 < 2 * (I.volume + 1) := by
    have := I.volume_nonneg
    positivity
  have positive : 0 < ε := div_pos tolerance denominator
  let good := fun K : CoordinateInterval n =>
    ∃ h : ℝ, ∀ y : M, y.val ∈ K.points → |f y - h| < ε
  have height (p : KeptIndex good I) : good (keptCell good I p) := p.2.property
  choose h varies using (show ∀ p : KeptIndex good I, ∃ t : ℝ,
    ∀ y : M, y.val ∈ (keptCell good I p).points → |f y - t| < ε from height)
  let box := fun p => (keptCell good I p).slab (h p) positive
  refine ⟨KeptIndex good I, inferInstance, box, ?_, ?_⟩
  · rintro _ ⟨x, inside, rfl⟩
    obtain ⟨δ, radius, close⟩ := Metric.continuousAt_iff.mp
      (continuous.continuousAt (x := x)) ε positive
    have qualify (K : CoordinateInterval n) (hx : x.val ∈ K.points)
        (small : K.diameter < δ) : good K := by
      refine ⟨f x, fun y hy => ?_⟩
      rw [← Real.dist_eq]
      exact close (show dist y x < δ from (CoordinateInterval.dist_le_diameter hy hx).trans_lt small)
    obtain ⟨m, i, yes, member⟩ := eventuallyKept good I inside radius qualify
    let p : KeptIndex good I := ⟨m, i, yes⟩
    exact mem_iUnion.mpr ⟨p, CoordinateInterval.mem_slab positive member (varies p x member)⟩
  · obtain ⟨series, bound⟩ := keptVolume good I
    simp only [box, CoordinateInterval.slab_volume]
    refine ⟨series.mul_right _, ?_⟩
    rw [tsum_mul_right]
    have scale : ε * (2 * (I.volume + 1)) = η := div_mul_cancel₀ _ denominator.ne'
    exact (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 2 * ε)).trans (by linarith)

-- PDF 127:40–43. Exhaust the ambient space by cubes, and apply
-- Lemma 2(b) to the pieces of graph over their intersections with M.
theorem remark_11_1_1 (f : M → ℝ) (continuous : Continuous f) :
    MeasureZero (graphOver M f) := by
  let cube := fun m : ℕ => (⟨fun _ => -(m : ℝ), fun _ => m,
    fun _ => neg_le_self (Nat.cast_nonneg _)⟩ : CoordinateInterval n)
  let part := fun m => {z : Fin (n+1) → ℝ | ∃ x : M, x.val ∈ (cube m).points ∧ Fin.snoc x.val (f x) = z}
  have pieces : MeasureZero (⋃ m, part m) :=
    lemma_11_1_2_b part (fun m => graphInBox (cube m) f continuous)
  apply lemma_11_1_2_c pieces
  rintro _ ⟨x, rfl⟩
  obtain ⟨m, large⟩ := exists_nat_gt ‖x.val‖
  have inside : x.val ∈ (cube m).points := by
    intro i
    have coordinate : ‖x.val i‖ ≤ ‖x.val‖ := norm_le_pi_norm _ i
    rw [Real.norm_eq_abs] at coordinate
    exact abs_le.mp (coordinate.trans large.le)
  exact mem_iUnion.mpr ⟨m, x, inside, rfl⟩

abbrev ContinuousGraphOverArbitrarySubsetHasMeasureZero := @remark_11_1_1

theorem continuousGraphOnWholeSpace (f : (Fin n → ℝ) → ℝ) (continuous : Continuous f) :
    MeasureZero (range fun x => Fin.snoc x (f x)) := by
  have full := remark_11_1_1 (M := univ) (fun x => f x.val)
    (continuous.comp continuous_subtype_val)
  apply lemma_11_1_2_c full
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x, mem_univ _⟩, rfl⟩

end Zorich.MathematicalAnalysis2.Chapter11
