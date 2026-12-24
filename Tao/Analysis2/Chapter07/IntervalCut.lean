import Tao.Analysis2.Chapter07.Caratheodory
import Tao.Analysis2.Chapter07.Transversal

/-! Exercise 7.4.1, PDF 175. Clip the cut point to the interval.
Closed intervals bound the two pieces even at the joining point. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

def clippedZero (a b : ℝ) := min b (max a 0)

theorem clippingBounds {a b : ℝ} (h : a ≤ b) :
    a ≤ clippedZero a b ∧ clippedZero a b ≤ b :=
  ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

theorem clippedLeft {a b x : ℝ} (hx : x ≤ b) (h : x ≤ 0) :
    x ≤ clippedZero a b := le_min hx (h.trans (le_max_right _ _))

theorem clippedRight {a b x : ℝ} (hx : a ≤ x) (h : 0 ≤ x) :
    clippedZero a b ≤ x := (min_le_right _ _).trans (max_le hx h)

theorem cutLengths {a b : ℝ} (h : a ≤ b) :
    ENNReal.ofReal (b - clippedZero a b) + ENNReal.ofReal (clippedZero a b - a) =
      ENNReal.ofReal (b-a) := by
  obtain ⟨hl,hr⟩ := clippingBounds h
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hr) (sub_nonneg.mpr hl),sub_add_sub_cancel]

theorem exercise_7_4_1 (a b : ℝ) :
    outerLine (Ioo a b) =
      outerLine (Ioo a b ∩ Ioi 0) + outerLine (Ioo a b \ Ioi 0) := by
  by_cases h : a ≤ b
  · refine le_antisymm (splitUpper (onLine (Ioo a b)) (onLine (Ioi 0))) ?_
    obtain ⟨hl,hr⟩ := clippingBounds h
    have h₁ : Ioo a b ∩ Ioi 0 ⊆ Icc (clippedZero a b) b :=
      fun x hx => ⟨clippedRight hx.1.1.le (le_of_lt hx.2),hx.1.2.le⟩
    have h₂ : Ioo a b \ Ioi 0 ⊆ Icc a (clippedZero a b) :=
      fun x hx => ⟨hx.1.1.le,clippedLeft hx.1.2.le (not_lt.mp hx.2)⟩
    have hm {s t : Set ℝ} (hs : s ⊆ t) : outerLine s ≤ outerLine t :=
      lemma_7_2_5_vii (preimage_mono hs)
    refine (add_le_add (hm h₁) (hm h₂)).trans_eq ?_
    rw [closedIntervalCost hr,closedIntervalCost hl,cutLengths h,intervalCost h]
  · simp [Ioo_eq_empty_of_le (not_le.mp h).le,outerLine,onLine,lemma_7_2_5_v]

abbrev SplitOpenIntervalAtZero := exercise_7_4_1

end

end Tao.Analysis2.Chapter07
