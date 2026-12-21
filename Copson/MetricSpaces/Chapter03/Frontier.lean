import Copson.MetricSpaces.Chapter03.Closure

noncomputable section
open Set Metric
namespace Copson.MetricSpaces.Chapter03

variable {X : Type*} [MetricSpace X] {A U : Set X}

abbrev p042_l28 (A : Set X) := interior Aᶜ
abbrev Exterior (A : Set X) := p042_l28 A

theorem p042_l31 (A : Set X) : IsOpen (Exterior A) := isOpen_interior
abbrev ExteriorOpen := @p042_l31

theorem p042_l32 (A : Set X) : Exterior Aᶜ = interior A := by
  rw [Exterior, p042_l28, compl_compl]
abbrev ExteriorOfComplement := @p042_l32

theorem p042_l33 (x : X) (A : Set X) :
    x ∈ Exterior A ↔ ∃ radius > 0, Disjoint (ball x radius) A := by
  rw [Exterior, p042_l28, p036_l15]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun inside => disjoint_left.mpr fun _ near member => inside near member,
      fun separated _ near => fun member => disjoint_left.mp separated near member⟩
abbrev ExteriorBallTest := @p042_l33

theorem p043_l03 (A : Set X) : Exterior A = (closure A)ᶜ := interior_compl
abbrev ExteriorExcludesAdherence := @p043_l03

theorem p043_l06 (A : Set X) : interior A = (closure Aᶜ)ᶜ :=
  interior_eq_compl_closure_compl
abbrev InteriorExcludesComplementAdherence := @p043_l06

theorem p043_l09 (A : Set X) : (Exterior A ∪ interior A)ᶜ = closure A ∩ closure Aᶜ := by
  rw [compl_union, p043_l03, compl_compl, closure_compl]
abbrev OutsideBothRegions := @p043_l09

theorem p043_l11 (A : Set X) : frontier A = closure A ∩ closure Aᶜ :=
  frontier_eq_closure_inter_closure
abbrev FrontierByAdherence := @p043_l11

theorem p043_l12 (A : Set X) : frontier Aᶜ = frontier A := frontier_compl A
abbrev SameFrontierForComplement := @p043_l12

theorem p043_l13 (A : Set X) : frontier A = (interior A ∪ Exterior A)ᶜ := by
  rw [union_comm, p043_l09, p043_l11]
abbrev FrontierOutsideInteriorAndExterior := @p043_l13

theorem p043_l14 (A : Set X) : IsClosed (frontier A) := isClosed_frontier
abbrev FrontierClosed := @p043_l14

def p043_l16 (A : Set X) := A ∩ frontier A
abbrev Boundary (A : Set X) := p043_l16 A

theorem p043_l18 (A : Set X) : Boundary A = A ∩ closure Aᶜ := by
  rw [Boundary, p043_l16, p043_l11, ← inter_assoc, inter_eq_left.mpr subset_closure]
abbrev BoundaryFromComplementClosure := @p043_l18

theorem p043_l18_b (A : Set X) : Boundary Aᶜ = Aᶜ ∩ closure A := by
  rw [p043_l18, compl_compl]
abbrev ComplementBoundary := @p043_l18_b

theorem p043_l19 (closed : IsClosed A) : frontier A = Boundary A :=
  (inter_eq_right.mpr (frontier_subset_iff_isClosed.mpr closed)).symm
abbrev ClosedSetFrontierEqualsBoundary := @p043_l19

theorem p043_l20 (opened : IsOpen U) (inside : U ⊆ Boundary A) : U = ∅ := by
  have included : U ⊆ A := fun _ member => (inside member).1
  exact subset_empty_iff.mp fun _ member =>
    (inside member).2.2 (interior_maximal included opened member)
abbrev BoundaryContainsNoNonemptyOpenSet := @p043_l20

theorem p043_l25 : frontier realRationals = univ := by
  have complementDense : closure realRationalsᶜ = univ := p042_l18.2.2
  rw [p043_l11, p042_l18.2.1, complementDense, inter_self]
abbrev RationalFrontierFillsLine := p043_l25

theorem p043_l07 : Exterior realRationals ∪ interior realRationals ≠ univ := by
  intro covers
  have full := p043_l25
  rw [p043_l13, union_comm, covers, compl_univ] at full
  exact (show (0 : ℝ) ∉ (∅ : Set ℝ) from notMem_empty _) (full.symm.subset (mem_univ _))
abbrev InteriorExteriorCanMissPoints := p043_l07

end Copson.MetricSpaces.Chapter03
