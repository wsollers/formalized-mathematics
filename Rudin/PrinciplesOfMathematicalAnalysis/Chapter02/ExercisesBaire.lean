import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.ExercisesSeparability
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Polish

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Topology Set

def helper_open_real_components (G : Set ℝ) : Set (Set ℝ) :=
  {I | ∃ x ∈ G, I = connectedComponentIn G x}
abbrev OpenRealComponents := @helper_open_real_components

theorem helper_open_real_components_disjoint (G : Set ℝ) :
    (helper_open_real_components G).PairwiseDisjoint id := by
  intro I hI J hJ hij
  obtain ⟨x,hx,rfl⟩ := hI
  obtain ⟨y,hy,rfl⟩ := hJ
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  exact hij ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
abbrev DistinctRealComponentsAreDisjoint := @helper_open_real_components_disjoint

theorem helper_open_real_decomposition_corrected (G : Set ℝ) (hG : IsOpen G) :
    ∃ B : Set (Set ℝ), B.Countable ∧ B.PairwiseDisjoint id ∧
      (∀ I ∈ B, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧ G = ⋃₀ B := by
  let B := helper_open_real_components G
  have hi : ∀ I ∈ B, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected := by
    rintro I ⟨x,hx,rfl⟩
    exact ⟨connectedComponentIn_nonempty_iff.mpr hx,hG.connectedComponentIn,
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn⟩
  have hd := helper_open_real_components_disjoint G
  refine ⟨B,hd.countable_of_isOpen (fun I hI => (hi I hI).2.1)
    (fun I hI => (hi I hI).1),hd,hi,?_⟩
  ext x
  constructor
  · intro hx
    exact mem_sUnion.mpr ⟨connectedComponentIn G x,⟨x,hx,rfl⟩,mem_connectedComponentIn hx⟩
  · rintro ⟨I,⟨y,hy,rfl⟩,hx⟩
    exact connectedComponentIn_subset G y hx
abbrev OpenRealSetsDecomposeIntoCountablyManyDisjointOpenIntervals := @helper_open_real_decomposition_corrected

theorem helper_bounded_segments_counterexample :
    ¬ ∃ B : Set (Set ℝ), B.PairwiseDisjoint id ∧
      (∀ I ∈ B, ∃ a b : ℝ, I = Ioo a b) ∧ (Set.univ : Set ℝ) = ⋃₀ B := by
  rintro ⟨B,hd,hi,he⟩
  obtain ⟨I,hI,h0⟩ := mem_sUnion.mp (he ▸ (mem_univ (0:ℝ)))
  obtain ⟨a,b,rfl⟩ := hi I hI
  let V := ⋃ J ∈ B \ {Ioo a b}, J
  have hv : IsOpen V := isOpen_biUnion (fun J hJ => by
    obtain ⟨c,d,rfl⟩ := hi J hJ.1
    exact isOpen_Ioo)
  have hdis : Disjoint (Ioo a b) V := by
    apply Set.disjoint_left.mpr
    intro x hx hxV
    obtain ⟨J,hJ,hxJ⟩ := mem_iUnion₂.mp hxV
    exact Set.disjoint_left.mp (hd hI hJ.1 (by simpa only [mem_singleton_iff] using Ne.symm hJ.2)) hx hxJ
  have hcover : (Set.univ : Set ℝ) ⊆ Ioo a b ∪ V := by
    intro x hx
    obtain ⟨J,hJ,hxJ⟩ := mem_sUnion.mp (he ▸ hx)
    by_cases hj : J = Ioo a b
    · exact Or.inl (hj ▸ hxJ)
    · exact Or.inr (mem_iUnion₂.mpr ⟨J,⟨hJ,hj⟩,hxJ⟩)
  have hall := isPreconnected_univ.subset_left_of_subset_union isOpen_Ioo hv hdis hcover ⟨0,mem_univ _,h0⟩
  exact (lt_irrefl a) (hall (mem_univ a)).1
abbrev WholeRealLineCannotBeDisjointUnionOfBoundedOpenSegments := @helper_bounded_segments_counterexample

theorem exercise_2_30 {k : ℕ} (F : ℕ → Set (EuclideanSpace ℝ (Fin k)))
    (hF : ∀ n, definition_2_18d (F n)) (hcover : ⋃ n, F n = Set.univ) :
    ∃ n, (exercise_2_9_interior (F n)).Nonempty := by
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (helper_closed_iff _).mp (hF n)) hcover
  exact ⟨n,by simpa only [helper_source_interior_eq] using hn⟩
abbrev EuclideanBaireCategoryTheorem := @exercise_2_30

theorem exercise_2_30_dense_open {k : ℕ} (G : ℕ → Set (EuclideanSpace ℝ (Fin k)))
    (ho : ∀ n, definition_2_18f (G n)) (hd : ∀ n, definition_2_18j (G n)) :
    definition_2_18j (⋂ n, G n) ∧ (⋂ n, G n).Nonempty := by
  have h := dense_iInter_of_isOpen_nat (fun n => (helper_open_iff _).mp (ho n))
    (fun n => (helper_dense_iff _).mp (hd n))
  exact ⟨(helper_dense_iff _).mpr h,h.nonempty⟩
abbrev CountableIntersectionOfDenseOpenEuclideanSetsIsDenseAndNonempty := @exercise_2_30_dense_open

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
