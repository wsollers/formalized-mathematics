import Tao.Analysis2.Chapter08.AlmostEveryOperations
import Tao.Analysis2.Chapter08.SectionBound

/-! PDFs 200–202. Apply (8.2) to the set and the complementary
set. Their sections partition the inner interval for every x in
the outer interval. The integral of the gap is zero. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {E : Set Plane} {N : ℕ} {x : Line}

def lowerSections (rev : Bool) (N : ℕ) (E : Set Plane) (x : Line) :=
  (definition_8_3_5_lower (spanSet N) (characteristic (sectionAt rev E x))).toReal

theorem lowerSectionValue (rev : Bool) (E : Set Plane) (hx : x ∈ spanSet N) :
    definition_8_3_5_lower (spanSet N) (characteristic (sectionAt rev E x)) =
      (lowerSections rev N E x:EReal) ∧
    lowerSections rev N E x =
      (outer (spanSet N)).toReal - upperSections rev N (squareSet N \ E) x := by
  have h (y) (hy : y ∈ spanSet N) :
      y ∈ sectionAt rev (squareSet N \ E) x ↔ y ∉ sectionAt rev E x :=
    ⟨fun h => h.2,fun h => ⟨(pointInSquare rev N x y).mpr ⟨hx,hy⟩,h⟩⟩
  unfold lowerSections upperSections
  rw [p201_l07 (spanMeasurable N) (spanFinite N) h,EReal.toReal_coe]
  exact ⟨rfl,rfl⟩

theorem sectionTotalBound (rev : Bool) (E : Set Plane) (hx : x ∈ spanSet N) :
    (outer (spanSet N)).toReal ≤
      upperSections rev N E x + upperSections rev N (squareSet N \ E) x := by
  have hu := (upperMassBounds (spanMeasurable N) (spanFinite N) (sectionAt rev E x)).1
  obtain ⟨hl,he⟩ := lowerSectionValue rev E hx
  have h := EReal.coe_le_coe_iff.mp (hl.symm.trans_le ((p195_l13 _ _).trans_eq hu))
  exact sub_le_iff_le_add.mp (he.symm.trans_le h)

theorem p201_l20 (rev : Bool) (he : Lebesgue E) (hs : E ⊆ squareSet N) :
    RealIntegrable (spanSet N) (upperSections rev N E) ∧
    realIntegral (spanSet N) (upperSections rev N E) = (outer E).toReal ∧
    RealIntegrable (spanSet N) (lowerSections rev N E) ∧
    realIntegral (spanSet N) (lowerSections rev N E) = (outer E).toReal := by
  obtain ⟨h,h'⟩ := realConstant (spanMeasurable N) (spanFinite N) (outer (spanSet N)).toReal
  have ht := h'.trans (p200_l50 he hs).2.1.symm
  have hb := fun x hx => sectionTotalBound rev E (x := x) (N := N) hx
  have ha := p200_l39 rev hs
  have hc := p200_l39 rev (show squareSet N \ E ⊆ squareSet N from sdiff_subset)
  obtain ⟨hi,hi'⟩ := p201_l38 h ht hb ha hc
  obtain ⟨hj,hj',_⟩ := p201_l51 h ht hb ha hc
  obtain ⟨hl,hl'⟩ := p196_l20 (g := lowerSections rev N E) hj
    (aeEverywhere (fun _ hx => (lowerSectionValue rev E hx).2.symm))
  exact ⟨hi,hi',hl,hl'.trans hj'⟩

abbrev BothSectionIntegralsEqualArea := @p201_l20

theorem p201_l72 (rev : Bool) (he : Lebesgue E) (hs : E ⊆ squareSet N) :
    realIntegral (spanSet N) (upperSections rev N E - lowerSections rev N E) = 0 ∧
    AlmostEvery (spanSet N) (fun x => lowerSections rev N E x = upperSections rev N E x) := by
  obtain ⟨hu,hu',hl,hl'⟩ := p201_l20 rev he hs
  refine ⟨by rw [(realIntegralSub hu hl).2,hu',hl',sub_self],
    exercise_8_3_3 hl hu ?_ (hl'.trans hu'.symm)⟩
  intro x hx
  have h := (upperMassBounds (spanMeasurable N) (spanFinite N) (sectionAt rev E x)).1
  exact EReal.coe_le_coe_iff.mp ((lowerSectionValue rev E hx).1.symm.trans_le
    ((p195_l13 _ _).trans_eq h))

abbrev InnerEnvelopesAgreeAlmostEverywhere := @p201_l72

theorem p202_l03 (rev : Bool) (he : Lebesgue E) (hs : E ⊆ squareSet N) :
    AlmostEvery (spanSet N) (fun x =>
      RealIntegrable (spanSet N) (characteristic (sectionAt rev E x)) ∧
      realIntegral (spanSet N) (characteristic (sectionAt rev E x)) = upperSections rev N E x) := by
  refine aeConsequence (p201_l72 rev he hs).2 fun x hx h => ?_
  exact lemma_8_3_6 ((lowerSectionValue rev E hx).1.trans (congrArg (fun t : ℝ => (t:EReal)) h))
    (upperMassBounds (spanMeasurable N) (spanFinite N) (sectionAt rev E x)).1

abbrev SectionIndicatorIntegral := @p202_l03

end

end Tao.Analysis2.Chapter08
