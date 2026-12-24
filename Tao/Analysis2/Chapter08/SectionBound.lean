import Tao.Analysis2.Chapter08.CoverSeries
import Tao.Analysis2.Chapter08.UpperEstimate

/-! Equation (8.2). Apply the cover estimate first to each
inner upper integral and then to the outer upper integral. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {E : Set Plane} {N : ℕ} {J : Type} [Countable J]

def upperSections (rev : Bool) (N : ℕ) (E : Set Plane) (x : Line) :=
  upperMass (spanSet N) (sectionAt rev E x)

theorem p202_l12 (hs : E ⊆ squareSet N) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (K : Type), Countable K ∧ ∃ B : K → BoxData 2, Covers B E ∧
      (∑' j, cost (B j)) ≤ outer E + ε := by
  obtain ⟨K,hK,B,hc,ht⟩ := chooseBoxCover
    ((lemma_7_2_5_vii hs).trans_lt (squareFinite N)).ne hε
  exact ⟨K,hK,B,hc,ht.le⟩

abbrev ApproximateSquareCover := @p202_l12

theorem p203_l05 (rev : Bool) (N : ℕ) {B : J → BoxData 2} (hc : Covers B E) :
    definition_8_3_5_upper (spanSet N) (upperSections rev N E) ≤
      (iterated rev (spanSet N) (multiplicity B):EReal) := by
  have hX := spanMeasurable N
  apply upperViaNonnegativeMajorant (p202_l60_corrected hX rev B).1
  intro x _
  have ht := (upperMassBounds hX (spanFinite N) (sectionAt rev E x)).1
  have h := upperViaNonnegativeMajorant (g := characteristic (sectionAt rev E x))
    (sectionSeries hX rev B x).1 (fun y _ => by
      have he : ENNReal.ofReal (characteristic (sectionAt rev E x) y) =
          indicatorValue E (pointInOrder rev x y) := by
        by_cases hy : pointInOrder rev x y ∈ E <;>
          simp [characteristic,indicatorValue,sectionAt,hy]
      exact he.trans_le (p203_l04 hc _))
  rw [ht] at h
  exact (EReal.toENNReal_le_toENNReal h).trans_eq EReal.toENNReal_coe

abbrev BoundBothUpperIntegrals := @p203_l05

theorem p203_l15 (rev : Bool) (hs : E ⊆ squareSet N) :
    definition_8_3_5_upper (spanSet N) (upperSections rev N E) ≤ (outer E:EReal) := by
  let a := definition_8_3_5_upper (spanSet N) (upperSections rev N E)
  have h : a.toENNReal ≤ outer E := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨K,hK,B,hc,ht⟩ := p202_l12 hs (ENNReal.coe_pos.mpr hε)
    have h₁ := EReal.toENNReal_le_toENNReal (p203_l05 rev N hc)
    rw [EReal.toENNReal_coe] at h₁
    exact h₁.trans (p202_l75 N rev B ht)
  have ha := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rw [EReal.coe_toENNReal_eq_max] at ha
  exact (le_max_right _ _).trans ha

abbrev ArbitraryCoverErrorRemoved := @p203_l15

theorem p200_l39 (rev : Bool) (hs : E ⊆ squareSet N) :
    definition_8_3_5_upper (spanSet N) (upperSections rev N E) ≤
      ((outer E).toReal:EReal) := by
  rw [EReal.coe_ennreal_toReal ((lemma_7_2_5_vii hs).trans_lt (squareFinite N)).ne]
  exact p203_l15 rev hs

abbrev FubiniUpperBound := @p200_l39

end

end Tao.Analysis2.Chapter08
