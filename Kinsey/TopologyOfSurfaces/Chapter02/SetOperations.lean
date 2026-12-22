import Kinsey.TopologyOfSurfaces.Chapter02.Neighborhoods

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

theorem exercise_2_4 (A : Set X) : IsClosed A ↔ frontier A ⊆ A :=
  frontier_subset_iff_isClosed.symm
abbrev ClosedContainsFrontier := @exercise_2_4

theorem exercise_2_5 (A : Set X) : IsClosed A ↔ A = closure A :=
  closure_eq_iff_isClosed.symm.trans eq_comm
abbrev ClosedFixedPoint := @exercise_2_5

theorem exercise_2_6 (A : Set X) : IsClosed (frontier A) := isClosed_frontier
abbrev FrontierIsClosed := @exercise_2_6

theorem exercise_2_7 (A : Set X) : frontier A = frontier Aᶜ := (frontier_compl A).symm
abbrev SameFrontierForComplement := @exercise_2_7

theorem exercise_2_8 (A : Set X) : frontier A = closure A ∩ closure Aᶜ :=
  frontier_eq_closure_inter_closure
abbrev TwoClosures := @exercise_2_8

theorem exercise_2_9 (A : Set X) : IsOpen A ↔ A = interior A :=
  interior_eq_iff_isOpen.symm.trans eq_comm
abbrev OpenFixedPoint := @exercise_2_9

theorem exercise_2_10 (A : Set X) : IsOpen A ↔ IsClosed Aᶜ := isClosed_compl_iff.symm
abbrev OpenComplementClosed := @exercise_2_10

theorem exercise_2_11 (A : Set X) : IsClosed A ↔ IsOpen Aᶜ := isOpen_compl_iff.symm
abbrev ClosedComplementOpen := @exercise_2_11

theorem exercise_2_12 (A B : Set X) : closure (A ∩ B) ⊆ closure A ∩ closure B :=
  closure_inter_subset
abbrev ClosureIntersectionBound := @exercise_2_12

theorem exercise_2_12_example :
    ∃ A B : Set ℝ, closure (A ∩ B) = ∅ ∧ (closure A ∩ closure B).Nonempty := by
  refine ⟨Iio 0, Ioi 0, ?_, 0, ?_⟩
  · have h : Iio (0 : ℝ) ∩ Ioi 0 = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => lt_asymm (mem_Iio.mp hx.1) (mem_Ioi.mp hx.2)
    rw [h, closure_empty]
  · rw [closure_Iio, closure_Ioi]
    exact ⟨mem_Iic.mpr le_rfl, mem_Ici.mpr le_rfl⟩
abbrev OppositeRaysTouch := exercise_2_12_example

theorem exercise_2_13 {A B : Set X} (h : IsOpen A) (k : IsOpen B) :
    IsOpen (A ∪ B) ∧ IsOpen (A ∩ B) := ⟨h.union k, h.inter k⟩
abbrev BinaryOpenOperations := @exercise_2_13

theorem exercise_2_13_example : ∃ A : ℕ → Set ℝ, (∀ n, IsOpen (A n)) ∧ ¬ IsOpen (⋂ n, A n) := by
  refine ⟨fun n => ball 0 (1 / ((n : ℝ) + 1)), fun _ => isOpen_ball, ?_⟩
  have h : (⋂ n : ℕ, ball (0 : ℝ) (1 / ((n : ℝ) + 1))) = {0} := by
    ext x
    rw [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact (mem_ball.mp (hx n)).not_ge hn.le
    · rintro rfl n
      exact mem_ball_self (by positivity)
  rw [h]
  exact not_isOpen_singleton _
abbrev ShrinkingDiscs := exercise_2_13_example

theorem exercise_2_14 {A : ι → Set X} (h : ∀ i, IsOpen (A i)) : IsOpen (⋃ i, A i) :=
  isOpen_iUnion h
abbrev ArbitraryOpenUnion := @exercise_2_14

theorem exercise_2_15 {A B : Set X} (h : IsClosed A) (k : IsClosed B) :
    IsClosed (A ∪ B) ∧ IsClosed (A ∩ B) := ⟨h.union k, h.inter k⟩
abbrev BinaryClosedOperations := @exercise_2_15

theorem exercise_2_15_example :
    ∃ A : ℕ → Set ℝ, (∀ n, IsClosed (A n)) ∧ ¬ IsClosed (⋃ n, A n) := by
  obtain ⟨A, ho, hn⟩ := exercise_2_13_example
  refine ⟨fun n => (A n)ᶜ, fun n => (ho n).isClosed_compl, fun h => hn ?_⟩
  simpa only [compl_iUnion, compl_compl] using h.isOpen_compl
abbrev ClosedUnionCounterexample := exercise_2_15_example

theorem exercise_2_16 {A : ι → Set X} (h : ∀ i, IsClosed (A i)) : IsClosed (⋂ i, A i) :=
  isClosed_iInter h
abbrev ArbitraryClosedIntersection := @exercise_2_16

theorem p020_l14 [Finite ι] (A : ι → Set X) :
    ((∀ i, IsOpen (A i)) → IsOpen (⋂ i, A i)) ∧
    ((∀ i, IsClosed (A i)) → IsClosed (⋃ i, A i)) :=
  ⟨isOpen_iInter_of_finite, isClosed_iUnion_of_finite⟩
abbrev FiniteSetOperations := @p020_l14

end Kinsey.TopologyOfSurfaces.Chapter02
