import Copson.MetricSpaces.Chapter03.ClosedSets

noncomputable section
open Set
namespace Copson.MetricSpaces.Chapter03

variable {X : Type*} [MetricSpace X] {A B U V : Set X}

theorem exercise_3_11_i (opened : IsOpen U) (A : Set X) :
    U ∩ closure A ⊆ closure (U ∩ A) := opened.inter_closure
abbrev OpenSliceOfClosure := @exercise_3_11_i

theorem exercise_3_11_ii (opened : IsOpen U) (A : Set X) :
    closure (U ∩ closure A) = closure (U ∩ A) :=
  (closure_minimal (exercise_3_11_i opened A) isClosed_closure).antisymm
    (closure_mono (inter_subset_inter_right _ subset_closure))
abbrev ClosureAfterOpenSlice := @exercise_3_11_ii

theorem exercise_3_11_iii (opened : IsOpen U) (missed : U ∩ A = ∅) :
    U ∩ closure A = ∅ := by
  have inclusion := exercise_3_11_i opened A
  rw [missed, closure_empty] at inclusion
  exact subset_empty_iff.mp inclusion
abbrev OpenSetMissingClosure := @exercise_3_11_iii

theorem exercise_3_12_i (A B : Set X) : frontier (A ∪ B) ⊆ frontier A ∪ frontier B :=
  (frontier_union_subset A B).trans (union_subset_union inter_subset_left inter_subset_right)
abbrev FrontierUnionBound := @exercise_3_12_i

theorem exercise_3_12_ii (apart : Disjoint (closure A) (closure B)) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  apply (exercise_3_12_i A B).antisymm
  unfold frontier
  rw [closure_union, interior_union_of_disjoint_closure apart]
  rintro x (left | right)
  · refine ⟨Or.inl left.1, ?_⟩
    rintro (inside | other)
    · exact left.2 inside
    · exact disjoint_left.mp apart left.1 (interior_subset_closure other)
  · refine ⟨Or.inr right.1, ?_⟩
    rintro (other | inside)
    · exact disjoint_left.mp apart (interior_subset_closure other) right.1
    · exact right.2 inside
abbrev FrontierUnionForSeparatedSets := @exercise_3_12_ii

theorem exercise_3_13 (A : Set X) : (interior A)ᶜ = closure Aᶜ := closure_compl.symm
abbrev ComplementOfInterior := @exercise_3_13

theorem exercise_3_13_i (A : Set X) : frontier (closure A) ⊆ frontier A :=
  frontier_closure_subset
abbrev FrontierShrinksUnderClosure := @exercise_3_13_i

theorem exercise_3_13_ii (A : Set X) : frontier (interior A) ⊆ frontier A :=
  frontier_interior_subset
abbrev FrontierShrinksUnderInterior := @exercise_3_13_ii

theorem exercise_3_13_iii (A : Set X) : closure A = interior A ∪ frontier A :=
  closure_eq_interior_union_frontier A
abbrev ClosureDecomposition := @exercise_3_13_iii

theorem exercise_3_14_i (A B : Set X) : interior (A ∩ B) = interior A ∩ interior B :=
  interior_inter
abbrev InteriorOfIntersection := @exercise_3_14_i

theorem exercise_3_14_ii (A B : Set X) : Exterior (A ∪ B) = Exterior A ∩ Exterior B := by
  unfold Exterior p042_l28
  rw [compl_union, interior_inter]
abbrev ExteriorOfUnion := @exercise_3_14_ii

theorem exercise_3_15 (A : Set X) : frontier A = ∅ ↔ IsClopen A :=
  isClopen_iff_frontier_eq_empty.symm
abbrev EmptyFrontierCharacterizesClopen := @exercise_3_15

theorem exercise_3_16 (opened : IsOpen U) : U ∩ frontier U = ∅ := opened.inter_frontier_eq
abbrev OpenSetAvoidsFrontier := @exercise_3_16

private lemma sliceFrontier (openU : IsOpen U) (openV : IsOpen V) :
    U ∩ frontier V ⊆ frontier (U ∩ V) := by
  rw [(openU.inter openV).frontier_eq, openV.frontier_eq]
  exact fun _ member =>
    ⟨openU.inter_closure ⟨member.1, member.2.1⟩, fun both => member.2.2 both.2⟩

theorem exercise_3_17_i (openU : IsOpen U) (openV : IsOpen V) :
    U ∩ frontier V ∪ V ∩ frontier U ⊆ frontier (U ∩ V) := by
  refine union_subset (sliceFrontier openU openV) ?_
  rw [inter_comm U V]
  exact sliceFrontier openV openU
abbrev OpenIntersectionFrontierLowerBound := @exercise_3_17_i

theorem exercise_3_17_ii (openU : IsOpen U) (openV : IsOpen V) :
    frontier (U ∩ V) ⊆ U ∩ frontier V ∪ V ∩ frontier U ∪ frontier U ∩ frontier V := by
  have splitU := closure_eq_interior_union_frontier U
  have splitV := closure_eq_interior_union_frontier V
  rw [openU.interior_eq] at splitU
  rw [openV.interior_eq] at splitV
  intro x member
  have alternatives := frontier_inter_subset U V member
  rw [splitU, splitV] at alternatives
  rcases alternatives with (⟨edgeU, inV | edgeV⟩ | ⟨inU | edgeU, edgeV⟩)
  · exact Or.inl (Or.inr ⟨inV, edgeU⟩)
  · exact Or.inr ⟨edgeU, edgeV⟩
  · exact Or.inl (Or.inl ⟨inU, edgeV⟩)
  · exact Or.inr ⟨edgeU, edgeV⟩
abbrev OpenIntersectionFrontierUpperBound := @exercise_3_17_ii

def exercise_3_18_alpha (A : Set X) := interior (closure A)
abbrev RegularOpenHull (A : Set X) := exercise_3_18_alpha A

def exercise_3_18_beta (A : Set X) := closure (interior A)
abbrev RegularClosedCore (A : Set X) := exercise_3_18_beta A

theorem exercise_3_18_i (A : Set X) : RegularOpenHull (RegularOpenHull A) ⊆ RegularOpenHull A :=
  interior_mono isClosed_closure.closure_interior_subset
abbrev IteratedOpenHullBound := @exercise_3_18_i

theorem exercise_3_18_ii (A : Set X) :
    RegularClosedCore A ⊆ RegularClosedCore (RegularClosedCore A) :=
  closure_mono isOpen_interior.subset_interior_closure
abbrev IteratedClosedCoreBound := @exercise_3_18_ii

theorem exercise_3_18_iii (opened : IsOpen U) : U ⊆ RegularOpenHull U :=
  opened.subset_interior_closure
abbrev OpenSetIncludedInOpenHull := @exercise_3_18_iii

theorem exercise_3_18_iv (closed : IsClosed A) : RegularClosedCore A ⊆ A :=
  closed.closure_interior_subset
abbrev ClosedSetContainsClosedCore := @exercise_3_18_iv

theorem exercise_3_18_v (A : Set X) : RegularOpenHull (RegularOpenHull A) = RegularOpenHull A :=
  (exercise_3_18_i A).antisymm (exercise_3_18_iii isOpen_interior)
abbrev OpenHullIdempotent := @exercise_3_18_v

theorem exercise_3_18_vi (A : Set X) : RegularClosedCore (RegularClosedCore A) = RegularClosedCore A :=
  (exercise_3_18_iv isClosed_closure).antisymm (exercise_3_18_ii A)
abbrev ClosedCoreIdempotent := @exercise_3_18_vi

end Copson.MetricSpaces.Chapter03
