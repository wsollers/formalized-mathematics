import Tao.Analysis2.Chapter07.RectangularGrid
import Tao.Analysis2.Chapter07.MonotoneMeasureLimits

/-! PDF 168, Exercise 7.2.4. An open grid packing and a closed
grid covering give opposite bounds at scale 1/q. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ} {H : Set (Coordinates n) → Prop} {m : Set (Coordinates n) → ℝ≥0∞}
variable {r : ℝ}

theorem MeasureGoal.inside (g : MeasureGoal H m) (B : BoxData n) : H (inside B) :=
  g.borel _ (.inl (p161_l38 _))

theorem MeasureGoal.closedBox (g : MeasureGoal H m) (B : BoxData n) : H (closedBox B) :=
  g.borel _ (.inr isClosed_Icc)

theorem MeasureGoal.translateSum (g : MeasureGoal H m) {J : Type} [Fintype J]
    (x : J → Coordinates n) {s} (hs : H s) :
    (∑ j, m (translate (x j) s)) = Fintype.card J * m s := by
  simp_rw [fun j => (g.shift (x j) s hs).2]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem MeasureGoal.translateCover (g : MeasureGoal H m) {J : Type} [Fintype J]
    (x : J → Coordinates n) {A s} (hA : H A) (hs : H s)
    (hc : A ⊆ ⋃ j, translate (x j) s) : m A ≤ Fintype.card J * m s := by
  have hm (j) := (g.shift (x j) s hs).1
  exact (g.mono _ _ hA (g.boolean _ hm).1 hc).trans
    ((g.finiteSubadd _ hm).trans_eq (g.translateSum x hs))

theorem closedGridBound (g : MeasureGoal H m) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (hr : 0 < r) :
    m (closedBox (grid w hr)) ≤ (Fintype.card (GridIndex w)) * m (closedBox (cube n hr)) :=
  g.translateCover (corner r) (g.closedBox _) (g.closedBox _) (closedGridCover hw hr)

theorem openGridBound (g : MeasureGoal H m) (w : Fin n → ℕ) (hr : 0 < r) :
    (Fintype.card (GridIndex w)) * m (inside (cube n hr)) ≤ m (inside (grid w hr)) := by
  have hm (j : GridIndex w) := (g.shift (corner r j) _ (g.inside (cube n hr))).1
  rw [← g.translateSum (corner (w := w) r) (g.inside _),
    ← g.finiteAdd _ hm (openGridDisjoint w hr)]
  exact g.mono _ _ (g.boolean _ hm).1 (g.inside _) (openGridPacking w hr)

theorem reciprocalPositive {q : ℕ} (hq : 0 < q) : 0 < (q : ℝ)⁻¹ := by positivity

theorem fullGrid {q : ℕ} (hq : 0 < q) :
    grid (fun _ : Fin n => q) (reciprocalPositive hq) = unitBox n := by
  have eq : (fun _ : Fin n => (q : ℝ) * (q : ℝ)⁻¹) = (1 : Coordinates n) :=
    funext fun _ => mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
  simp only [grid,unitBox,eq]

theorem p168_l43 (g : MeasureGoal H m) {q : ℕ} (hq : 0 < q) :
    m (inside (cube n (reciprocalPositive hq))) ≤ ((q : ℝ≥0∞) ^ n)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le,mul_comm]
  have hu := openGridBound g (fun _ => q) (reciprocalPositive hq)
  rw [fullGrid hq] at hu
  have h := hu.trans (g.mono _ _ (g.inside _) (g.closedBox _) (inside_subset _))
  have he : m (closedBox (unitBox n)) = 1 := g.unit
  simpa [he,gridIndexCard] using h

abbrev OpenReciprocalCubeBound := @p168_l43

theorem p168_l45 (g : MeasureGoal H m) {q : ℕ} (hq : 0 < q) :
    ((q : ℝ≥0∞) ^ n)⁻¹ ≤ m (closedBox (cube n (reciprocalPositive hq))) := by
  rw [ENNReal.inv_le_iff_le_mul (fun _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne'))
    (fun ht => (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q) (n := n) ht).elim)]
  have h := closedGridBound g (w := fun _ => q) (fun _ => hq) (reciprocalPositive hq)
  rw [fullGrid hq] at h
  have he : m (closedBox (unitBox n)) = 1 := g.unit
  simpa [he,gridIndexCard] using h

abbrev ClosedReciprocalCubeBound := @p168_l45

end

end Tao.Analysis2.Chapter07
