import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaCantor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.List

/-! Figure 7.6. Choose the first seven gaps by stage and then left to
right. Exercise 7.5.3(a) supplies the two straight sides of each tent. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Chapter04 Chapter06.CantorGeometryProof
open Chapter05 (cantorLeft cantorRight)

noncomputable section
namespace CantorPeakProof

private def address : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | 3 => [false, false]
  | 4 => [false, true]
  | 5 => [true, false]
  | _ => [true, true]

private theorem firstAddresses (k : ℕ) (hk : k ≤ 7) :
    ∃ e : ℕ ≃ List Bool, ∀ i < k, e i = address i := by
  induction k with
  | zero =>
    letI := (nonempty_denumerable (List Bool)).some
    exact ⟨(Denumerable.eqv (List Bool)).symm, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih (by omega)
    refine ⟨e.trans (Equiv.swap (e k) (address k)), ?_⟩
    intro i hi
    rw [Equiv.trans_apply]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
    · exact Equiv.swap_apply_left _ _
    · have hdist : ∀ i j : Fin 7, i < j → address i.val ≠ address j.val := by decide
      have hn : e i ≠ address k := by
        rw [he i h]
        exact hdist ⟨i, by omega⟩ ⟨k, by omega⟩ h
      rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne h.ne) hn, he i h]

private theorem component {w : List Bool} {x : ℝ} (hx : x ∈ CantorGapInterval w) :
    CantorGapInterval w = connectedComponentIn CantorGapOpenSet x := by
  obtain ⟨t, _, ht⟩ := gap_component w
  rw [← ht] at hx ⊢
  exact connectedComponentIn_eq hx

private def listing (e : ℕ ≃ List Bool) : CantorGapListing cantorSet where
  a i := cantorLeft (e i)
  b i := cantorRight (e i)
  lt i := (gap_bounds (e i)).1
  separate i j hn := disjoint_left.mpr fun _ hi hj =>
    hn (e.injective (exercise_4_3_23_a.1 ((component (w := e i) hi).trans
      (component (w := e j) hj).symm)))
  cover := Chapter06.p387_l17.2.2.1.trans (e.surjective.iUnion_comp CantorGapInterval).symm

def vertices (D : CantorGapListing cantorSet) (a b h : ℝ) : Prop :=
  CantorTents D a = 0 ∧ CantorTents D ((a + b) / 2) = h ∧ CantorTents D b = 0

theorem seven :
    ∃ D : CantorGapListing cantorSet,
      ∀ i < 7, vertices D (cantorLeft (address i)) (cantorRight (address i)) (1 / (i + 1 : ℝ)) := by
  obtain ⟨e, he⟩ := firstAddresses 7 le_rfl
  refine ⟨listing e, fun i hi => ?_⟩
  rw [← he i hi]
  have hz := (tentShape (listing e)).zero
  have h := endpoints (listing e) i
  exact ⟨hz _ h.1, (exercise_7_5_3_a (listing e) i).2.2, hz _ h.2⟩

end CantorPeakProof

open CantorPeakProof

theorem figure_7_6 :
    ∃ D : CantorGapListing cantorSet,
      vertices D (1 / 3) (2 / 3) 1 ∧
      vertices D (1 / 9) (2 / 9) (1 / 2) ∧
      vertices D (7 / 9) (8 / 9) (1 / 3) ∧
      vertices D (1 / 27) (2 / 27) (1 / 4) ∧
      vertices D (7 / 27) (8 / 27) (1 / 5) ∧
      vertices D (19 / 27) (20 / 27) (1 / 6) ∧
      vertices D (25 / 27) (26 / 27) (1 / 7) := by
  obtain ⟨D, h⟩ := seven
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  have h₆ := h 6 (by decide)
  norm_num [address, cantorLeft, cantorRight, cantorGapPoint] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  exact ⟨D, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩

abbrev FirstSevenCantorTentVertices := figure_7_6

end
end Bruckner.ElementaryRealAnalysis.Chapter07
