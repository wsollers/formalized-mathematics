import Tao.Analysis2.Chapter07.LebesgueMeasure
import Tao.Analysis2.Chapter07.OuterOnLine

/-! Exercises 7.4.9–10, PDF 176. Removing the countable rational
grid destroys the interior and leaves the measure unchanged. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

def rationalGrid : Set (Coordinates 2) :=
  range (fun q : Fin 2 → ℚ => fun i => (q i : ℝ))

def puncturedSquare : Set (Coordinates 2) := Icc 0 1 \ rationalGrid

theorem p176_l20 {E : Set (Coordinates 2)} (h : IsOpen E) (hne : E.Nonempty) :
    (E ∩ rationalGrid).Nonempty := by
  obtain ⟨J,hJ,B,rfl⟩ := lemma_7_4_10 h
  obtain ⟨x,hx⟩ := hne
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  choose q hq using fun i => exists_rat_btwn ((hj i).1.trans (hj i).2)
  exact ⟨fun i => q i,mem_iUnion.mpr ⟨j,hq⟩,q,rfl⟩

abbrev RationalPointInPlaneOpenSet := @p176_l20

theorem exercise_7_4_9 :
    Lebesgue puncturedSquare ∧ outer puncturedSquare = 1 ∧ interior puncturedSquare = ∅ := by
  let C : Set (Coordinates 2) := Icc 0 1
  have hz : outer (C ∩ rationalGrid) = 0 :=
    p167_l34 ((countable_range _).mono inter_subset_right)
  have hm : Lebesgue C := (lemma_7_4_4_e (unitBox 2)).2
  obtain ⟨h₁,h₂⟩ := corollary_7_4_7 (lemma_7_4_4_f hz) hm inter_subset_left
  have he : C \ (C ∩ rationalGrid) = puncturedSquare := by
    change C \ (C ∩ rationalGrid) = C \ rationalGrid
    tauto_set
  rw [he] at h₁ h₂
  have hc : outer C = 1 := p166_l45
  rw [hz,add_zero,hc] at h₂
  refine ⟨h₁,h₂,?_⟩
  by_contra h
  obtain ⟨x,hx,hq⟩ := p176_l20 isOpen_interior (nonempty_iff_ne_empty.mpr h)
  exact (interior_subset hx).2 hq

abbrev FullMeasureWithoutInterior := exercise_7_4_9

theorem exercise_7_4_10 {n : ℕ} {A B : Set (Coordinates n)} (h : A ⊆ B)
    (_ : Lebesgue B) (hb : outer B = 0) : Lebesgue A ∧ outer A = 0 := by
  have hz := le_antisymm ((lemma_7_2_5_vii h).trans_eq hb) bot_le
  exact ⟨lemma_7_4_4_f hz,hz⟩

abbrev CompletenessOfLebesgueMeasure := @exercise_7_4_10

end

end Tao.Analysis2.Chapter07
