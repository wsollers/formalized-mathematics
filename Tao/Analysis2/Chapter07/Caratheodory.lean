import Tao.Analysis2.Chapter07.OpenBoxMeasure

/-! Definition 7.4.1, PDF 171. Test a split against every subset.
The restricted measure requires evidence of measurability. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n : ℕ}

def definition_7_4_1 (E : Set (Coordinates n)) :=
  ∀ A : Set (Coordinates n), outer A = outer (A ∩ E) + outer (A \ E)
abbrev Lebesgue (E : Set (Coordinates n)) := definition_7_4_1 E

def definition_7_4_1_measure (E : Set (Coordinates n)) (_ : Lebesgue E) := outer E
abbrev measureOf (E : Set (Coordinates n)) (h : Lebesgue E) := definition_7_4_1_measure E h

theorem splitUpper (A E : Set (Coordinates n)) :
    outer A ≤ outer (A ∩ E) + outer (A \ E) := by
  have h := outer_union (A ∩ E) (A \ E)
  rwa [inter_union_sdiff] at h

theorem lebesgueCriterion {E : Set (Coordinates n)}
    (h : ∀ A, outer (A ∩ E) + outer (A \ E) ≤ outer A) : Lebesgue E :=
  fun A => le_antisymm (splitUpper A E) (h A)

theorem p171_l23 (h : p160_l33 (fun _ => True) (outer (n := n))) (E : Set (Coordinates n)) :
    Lebesgue E := by
  intro A
  have eq := pairAdd (H := fun _ => True) (m := outer) h
    (A := A ∩ E) (B := A \ E) trivial trivial
    (disjoint_left.mpr fun _ hx hy => hy.2 hx.2)
  rwa [inter_union_sdiff] at eq

abbrev AdditivityWouldMakeAllMeasurable := @p171_l23

theorem p171_l33 : Lebesgue (∅ : Set (Coordinates n)) ∧
    Lebesgue (univ : Set (Coordinates n)) := by
  constructor <;> intro A <;> simp [lemma_7_2_5_v]

abbrev EmptyAndWholeMeasurable := @p171_l33

theorem measurableByBoxSplit {E : Set (Coordinates n)}
    (h : ∀ B : BoxData n, outer (inside B ∩ E) + outer (inside B \ E) ≤ cost B) :
    Lebesgue E := by
  apply lebesgueCriterion
  intro A
  apply le_outer
  intro J hJ U hU
  have sub₁ : A ∩ E ⊆ ⋃ j, inside (U j) ∩ E := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hU hx.1)
    exact mem_iUnion.mpr ⟨j,hj,hx.2⟩
  have sub₂ : A \ E ⊆ ⋃ j, inside (U j) \ E := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hU hx.1)
    exact mem_iUnion.mpr ⟨j,hj,hx.2⟩
  have hu := add_le_add
    ((lemma_7_2_5_vii sub₁).trans (lemma_7_2_5_x _))
    ((lemma_7_2_5_vii sub₂).trans (lemma_7_2_5_x _))
  rw [← ENNReal.tsum_add] at hu
  exact hu.trans (ENNReal.tsum_le_tsum fun j => h (U j))

end

end Tao.Analysis2.Chapter07
