import Tao.Analysis2.Chapter07.OpenBoxMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Examples 7.2.8–7.2.11, PDF 167. Identify the line with its single
coordinate. A countable union of points has outer measure zero. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

def onLine (s : Set ℝ) : Set (Coordinates 1) := (fun x => x 0) ⁻¹' s
def outerLine (s : Set ℝ) := outer (onLine s)

theorem intervalCost {a b : ℝ} (h : a ≤ b) :
    outerLine (Ioo a b) = ENNReal.ofReal (b - a) := by
  let B : BoxData 1 := ⟨fun _ => a,fun _ => b,fun _ => h⟩
  have he : onLine (Ioo a b) = inside B := (p161_l37 B).1.symm
  rw [outerLine,he,corollary_7_2_7,cost,(p161_l37 B).2]

theorem p167_l20 {R : ℝ} (h : 0 < R) :
    ENNReal.ofReal (2 * R) ≤ outerLine univ := by
  have he := intervalCost (a := -R) (b := R) (by linarith)
  rw [show R - -R = 2 * R by ring] at he
  rw [← he]
  exact lemma_7_2_5_vii (preimage_mono (subset_univ _))

abbrev LongIntervalLowerBound := @p167_l20

theorem example_7_2_8 : outerLine univ = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal (show (r : ℝ) ≤ 2 * (r+1) by linarith [r.coe_nonneg])).trans
    (p167_l20 (by positivity))

abbrev InfiniteOuterLength := example_7_2_8

variable {n : ℕ} [NeZero n]

theorem p167_l23 (x : Coordinates n) : outer {x} = 0 := by
  let B : BoxData n := ⟨x,x,le_rfl⟩
  have he : closedBox B = {x} := Icc_self _
  rw [← he,proposition_7_2_6,cost,(p161_l39 B (i := 0) rfl).2,ENNReal.ofReal_zero]

abbrev SinglePointOuterNull := @p167_l23

theorem p167_l34 {s : Set (Coordinates n)} (hs : s.Countable) : outer s = 0 := by
  letI := hs.to_subtype
  have he : (⋃ x : s, ({x.val} : Set (Coordinates n))) = s := by
    ext x
    simp
  have h := lemma_7_2_5_x (fun x : s => ({x.val} : Set (Coordinates n)))
  simp_rw [p167_l23,tsum_zero,he] at h
  exact le_antisymm h bot_le

abbrev CountableOuterNull := @p167_l34

theorem countableOnLine {s : Set ℝ} (hs : s.Countable) : outerLine s = 0 := by
  apply p167_l34
  exact hs.preimage (show Function.Injective (fun x : Coordinates 1 => x 0) from
    fun x y h => funext fun i => by rw [Subsingleton.elim i 0]; exact h)

def rationalPoints : Set ℝ := range (fun q : ℚ => (q : ℝ))

theorem example_7_2_9 : outerLine rationalPoints = 0 :=
  countableOnLine (countable_range _)

abbrev RationalOuterNull := example_7_2_9

theorem exercise_7_2_6 : ¬ Countable ℝ := by
  intro h
  have hu := countableOnLine (countable_univ : (univ : Set ℝ).Countable)
  rw [example_7_2_8] at hu
  exact ENNReal.top_ne_zero hu

abbrev UncountabilityByOuterMeasure := exercise_7_2_6
abbrev p167_l35 := exercise_7_2_6
abbrev LineUncountable := p167_l35

theorem discardRationals (s : Set ℝ) : outerLine (s \ rationalPoints) = outerLine s := by
  refine le_antisymm (lemma_7_2_5_vii (preimage_mono sdiff_subset)) ?_
  have h := outer_union (onLine (s \ rationalPoints)) (onLine rationalPoints)
  have he : outer (onLine rationalPoints) = 0 := example_7_2_9
  rw [he,add_zero] at h
  have hs : onLine s ⊆ onLine (s \ rationalPoints) ∪ onLine rationalPoints := by
    intro x hx
    by_cases hc : x 0 ∈ rationalPoints
    · exact .inr hc
    · exact .inl ⟨hx,hc⟩
  exact (lemma_7_2_5_vii hs).trans h

theorem example_7_2_11 : outerLine (univ \ rationalPoints) = ∞ :=
  (discardRationals univ).trans example_7_2_8

abbrev InfiniteIrrationalLength := example_7_2_11

theorem p167_l53 : outerLine (Icc 0 1) = 1 := by
  have h : onLine (Icc 0 1) = closedBox (unitBox 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact hx.1,
        fun i => by rw [Subsingleton.elim i 0]; exact hx.2⟩
    · exact fun hx => ⟨hx.1 0,hx.2 0⟩
  rw [outerLine,h]
  exact p166_l45

abbrev LineUnitInterval := p167_l53

theorem p167_l45 : outerLine (Icc 0 1 \ rationalPoints) = 1 :=
  (discardRationals _).trans p167_l53

abbrev UnitIrrationalLength := p167_l45

end

end Tao.Analysis2.Chapter07
