import Tao.Analysis2.Chapter07.ReciprocalCubes

/-! Exercise 7.2.5, PDF 168. For rational widths place all
coordinates over the same denominator. Apply the packing and
covering inequalities with the measures of the small cubes now
known exactly. Translations account for arbitrary lower endpoints. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n q : ℕ} {H : Set (Coordinates n) → Prop} {m : Set (Coordinates n) → ℝ≥0∞}

theorem gridPrice (hq : 0 < q) (w : Fin n → ℕ) :
    cost (grid w (reciprocalPositive hq)) =
      (Fintype.card (GridIndex w) : ℝ≥0∞) * ((q : ℝ≥0∞)^n)⁻¹ := by
  have he : boxVolume (grid w (reciprocalPositive hq)) =
      (Fintype.card (GridIndex w) : ℝ) / (q:ℝ)^n := by
    simp [boxVolume,definition_7_2_1_volume,grid,Finset.prod_mul_distrib,
      div_eq_mul_inv]
  rw [cost,he,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,div_eq_mul_inv]

theorem positiveGridMeasures (g : MeasureGoal H m) (hq : 0 < q) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) :
    m (inside (grid w (reciprocalPositive hq))) = cost (grid w (reciprocalPositive hq)) ∧
    m (closedBox (grid w (reciprocalPositive hq))) = cost (grid w (reciprocalPositive hq)) := by
  obtain ⟨ho,hc⟩ := exercise_7_2_4 g hq
  have lower := openGridBound g w (reciprocalPositive hq)
  have upper := closedGridBound g hw (reciprocalPositive hq)
  rw [ho,← gridPrice hq w] at lower
  rw [hc,← gridPrice hq w] at upper
  have mid := g.mono _ _ (g.inside _) (g.closedBox _)
    (inside_subset (grid w (reciprocalPositive hq)))
  exact ⟨le_antisymm (mid.trans upper) lower,le_antisymm upper (lower.trans mid)⟩

theorem p168_l48 (g : MeasureGoal H m) (hq : 0 < q) (w : Fin n → ℕ) :
    m (inside (grid w (reciprocalPositive hq))) = cost (grid w (reciprocalPositive hq)) := by
  by_cases hw : ∀ i, 0 < w i
  · exact (positiveGridMeasures g hq hw).1
  obtain ⟨i,hi⟩ := not_forall.mp hw
  have he : w i = 0 := Nat.eq_zero_of_not_pos hi
  obtain ⟨hs,hv⟩ := p161_l39 (grid w (reciprocalPositive hq)) (i := i) (by simp [grid,he])
  rw [hs,cost,hv,ENNReal.ofReal_zero]
  exact g.empty

abbrev RationalBoxAtOrigin := @p168_l48

theorem rationalWidths (g : MeasureGoal H m) (hq : 0 < q) (w : Fin n → ℕ)
    (a : Coordinates n) :
    m (inside (shiftBox a (grid w (reciprocalPositive hq)))) =
      cost (shiftBox a (grid w (reciprocalPositive hq))) := by
  rw [shiftInside,(g.shift _ _ (g.inside _)).2,p168_l48 g hq,cost,cost,shiftVolume]

end

end Tao.Analysis2.Chapter07
