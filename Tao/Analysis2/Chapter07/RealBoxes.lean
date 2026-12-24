import Tao.Analysis2.Chapter07.RationalBoxes

/-! Exercise 7.2.5 and Remark 7.2.2, PDFs 168 and 162. At scale
1/q use floor(qd) cells for a lower approximation of a side of
length d and one additional cell for an upper approximation. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Filter Topology
open scoped ENNReal

variable {n q : ℕ} {H : Set (Coordinates n) → Prop} {m : Set (Coordinates n) → ℝ≥0∞}

def lowerWidth (d : ℝ) (q : ℕ) := (⌊d * q⌋₊ : ℝ) * (q : ℝ)⁻¹
def upperWidth (d : ℝ) (q : ℕ) := ((⌊d * q⌋₊ + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹

theorem widthBounds {d : ℝ} (hd : 0 ≤ d) (hq : 0 < q) :
    lowerWidth d q ≤ d ∧ d < upperWidth d q := by
  have hq' : (0 : ℝ) < q := by positivity
  constructor
  · rw [lowerWidth,← div_eq_mul_inv,div_le_iff₀ hq']
    exact Nat.floor_le (mul_nonneg hd hq'.le)
  · rw [upperWidth,← div_eq_mul_inv,lt_div_iff₀ hq',Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _

theorem p168_l49 {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (lowerWidth d) atTop (𝓝 d) ∧ Tendsto (upperWidth d) atTop (𝓝 d) := by
  have he (q) : upperWidth d q = lowerWidth d q + (q : ℝ)⁻¹ := by
    simp [upperWidth,lowerWidth,add_mul]
  have ht : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (lowerWidth d) atTop (𝓝 d) := by
    have hu : Tendsto (fun q : ℕ => d - (q : ℝ)⁻¹) atTop (𝓝 d) := by
      simpa using (tendsto_const_nhds (x := d)).sub ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with q hq
      exact sub_le_iff_le_add.mpr ((widthBounds hd hq).2.le.trans_eq (he q))
    · exact (eventually_gt_atTop 0).mono fun q hq => (widthBounds hd hq).1
  refine ⟨hl,?_⟩
  have t := (hl.add ht).congr' (Eventually.of_forall fun q => (he q).symm)
  simpa using t

abbrev RationalWidthLimits := @p168_l49

theorem gridLimit (B : BoxData n) (w : ℕ → Fin n → ℕ)
    (hw : ∀ i, Tendsto (fun q => (w q i : ℝ) * (q : ℝ)⁻¹) atTop (𝓝 (B.hi i - B.lo i))) :
    Tendsto (fun q => ENNReal.ofReal (∏ i, (w q i : ℝ) * (q : ℝ)⁻¹)) atTop (𝓝 (cost B)) := by
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_finsetProd Finset.univ fun i _ => hw i)

theorem gridCostOrigin (hq : 0 < q) (w : Fin n → ℕ) :
    cost (grid w (reciprocalPositive hq)) = ENNReal.ofReal (∏ i, (w i : ℝ) * (q : ℝ)⁻¹) := by
  simp [cost,boxVolume,definition_7_2_1_volume,grid]

theorem exercise_7_2_5 (g : MeasureGoal H m) (B : BoxData n) :
    m (inside B) = cost B := by
  let w (q : ℕ) (i : Fin n) := ⌊(B.hi i - B.lo i) * q⌋₊
  let u (q : ℕ) (i : Fin n) := w q i + 1
  have ht (i) := p168_l49 (sub_nonneg.mpr (B.ordered i))
  have atOrigin {q : ℕ} (hq : 0 < q) (v : Fin n → ℕ) :
      m (inside (shiftBox B.lo (grid v (reciprocalPositive hq)))) =
        ENNReal.ofReal (∏ i, (v i : ℝ) * (q : ℝ)⁻¹) := by
    rw [shiftInside,(g.shift _ _ (g.inside _)).2,p168_l48 g hq,gridCostOrigin hq]
  apply le_antisymm
  · apply ge_of_tendsto (gridLimit B u fun i => (ht i).2)
    filter_upwards [eventually_gt_atTop 0] with q hq
    rw [← atOrigin hq]
    refine g.mono _ _ (g.inside _) (g.inside _) ?_
    intro x hx i
    change B.lo i + 0 < x i ∧ x i < B.lo i + upperWidth (B.hi i - B.lo i) q
    have hb := (widthBounds (sub_nonneg.mpr (B.ordered i)) hq).2
    exact ⟨by simpa using (hx i).1, (hx i).2.trans (by linarith)⟩
  · apply le_of_tendsto (gridLimit B w fun i => (ht i).1)
    filter_upwards [eventually_gt_atTop 0] with q hq
    rw [← atOrigin hq]
    refine g.mono _ _ (g.inside _) (g.inside _) ?_
    intro x hx i
    have hy : B.lo i + 0 < x i ∧ x i < B.lo i + lowerWidth (B.hi i - B.lo i) q := hx i
    have hb := (widthBounds (sub_nonneg.mpr (B.ordered i)) hq).1
    exact ⟨by simpa using hy.1,hy.2.trans_le (by linarith)⟩

abbrev BoxMeasureFromAxioms := @exercise_7_2_5
abbrev remark_7_2_2 := @exercise_7_2_5
abbrev NecessaryBoxVolume := @remark_7_2_2

end

end Tao.Analysis2.Chapter07
