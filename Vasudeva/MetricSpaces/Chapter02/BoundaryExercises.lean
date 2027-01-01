import Vasudeva.MetricSpaces.Chapter02.Category
import Vasudeva.MetricSpaces.Chapter01.MetricExercises

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric
variable {X : Type*} [MetricSpace X] {A : Set X}

theorem exercise_2_5_13_i (A : Set X) : (closure A)ᶜ = interior Aᶜ := interior_compl.symm
abbrev ExteriorComplement := @exercise_2_5_13_i
theorem exercise_2_5_13_ii (A : Set X) : (interior A)ᶜ = closure Aᶜ := closure_compl.symm
abbrev InteriorComplement := @exercise_2_5_13_ii
theorem exercise_2_5_14 :
    interior (closure rationalPoints) = univ ∧ closure (interior rationalPoints) = ∅ ∧
      interior (closure rationalPoints) ≠ closure (interior rationalPoints) := by
  rw [rationalsDense, interior_univ, interior_eq_empty_iff_dense_compl.mpr example_2_3_13_i.2.1,
    closure_empty]
  exact ⟨rfl, rfl, univ_nonempty.ne_empty⟩
abbrev RationalNoncommutation := exercise_2_5_14

abbrev exercise_2_5_15_exterior (A : Set X) := interior Aᶜ
abbrev Exterior := @exercise_2_5_15_exterior
theorem exercise_2_5_15_boundary (A : Set X) : frontier A = closure A ∩ closure Aᶜ :=
  frontier_eq_closure_inter_closure
abbrev BoundaryByClosures := @exercise_2_5_15_boundary
theorem exercise_2_5_15_i (A : Set X) : frontier A = frontier Aᶜ := (frontier_compl A).symm
abbrev BoundarySymmetry := @exercise_2_5_15_i
theorem exercise_2_5_15_ii (A : Set X) : closure A = interior A ∪ frontier A :=
  closure_eq_interior_union_frontier A
abbrev ClosurePartition := @exercise_2_5_15_ii
theorem exercise_2_5_15_iii (A : Set X) : interior A ∩ frontier A = ∅ :=
  eq_empty_of_forall_notMem fun _ member => member.2.2 member.1
abbrev BoundaryMissesInterior := @exercise_2_5_15_iii
theorem exercise_2_5_15_iv (A : Set X) : Exterior A ∩ frontier A = ∅ := by
  rw [exercise_2_5_15_i]; exact exercise_2_5_15_iii Aᶜ
abbrev BoundaryMissesExterior := @exercise_2_5_15_iv
theorem exercise_2_5_15_v (A : Set X) : univ = interior A ∪ frontier A ∪ Exterior A := by
  rw [← exercise_2_5_15_ii, Exterior, exercise_2_5_15_exterior, interior_compl, union_compl_self]
abbrev ThreeRegionCover := @exercise_2_5_15_v
theorem exercise_2_5_15_vi (A : Set X) : A \ frontier A = interior A :=
  self_sdiff_frontier A
abbrev RemoveBoundary := @exercise_2_5_15_vi

theorem exercise_2_5_17 : ¬IsGδ rationalPoints :=
  fun regular => not_isMeagre_of_isGδ_of_dense regular example_2_3_13_i.1
    (remark_2_4_2_v (X := ℝ)).2
abbrev RationalsNotGDelta := exercise_2_5_17

-- Errata Vasudeva-023: reduces to `Aᶜ` closed, not open.
theorem exercise_2_5_19_thin (regular : IsOpen A ∨ IsClosed A) :
    interior (frontier A) = ∅ ∧ IsNowhereDense (frontier A) := by
  have empty : interior (frontier A) = ∅ := by
    rcases regular with opened | closed
    · rw [← frontier_compl]; exact interior_frontier opened.isClosed_compl
    · exact interior_frontier closed
  exact ⟨empty, isClosed_frontier.isNowhereDense_iff.mpr empty⟩
abbrev ThinRegularBoundary := @exercise_2_5_19_thin

theorem exercise_2_5_19_counterexample :
    frontier rationalPoints = univ ∧ ¬ IsNowhereDense (frontier rationalPoints) := by
  rw [exercise_2_5_15_boundary, rationalsDense, remark_2_1_30_ii.2.2, inter_univ]
  exact ⟨rfl, fun thin => theorem_2_4_3 ℝ thin.isMeagre⟩
abbrev FullRationalBoundary := exercise_2_5_19_counterexample
theorem p108_l58_counterexample : IsOpen (Ioi (0 : ℝ)) ∧ ¬ IsOpen (Ioi (0 : ℝ))ᶜ := by
  refine ⟨isOpen_Ioi, fun opened => ?_⟩
  rw [compl_Ioi] at opened
  have equality := opened.interior_eq
  rw [interior_Iic] at equality
  exact lt_irrefl (0 : ℝ) (show (0 : ℝ) ∈ Iio 0 by rw [equality]; exact self_mem_Iic)
abbrev OpenComplementException := p108_l58_counterexample

theorem exercise_2_5_20 {G : ℕ → Set ℝ} (opened : ∀ n, IsOpen (G n))
    (dense : ∀ n, Dense (G n)) : Dense (⋂ n, G n) :=
  dense_iInter_of_isOpen_nat opened dense
abbrev DenseOpenIntersectionReal := @exercise_2_5_20
theorem p109_l21 [CompleteSpace X] {G : ℕ → Set X} (opened : ∀ n, IsOpen (G n))
    (dense : ∀ n, Dense (G n)) : Dense (⋂ n, G n) :=
  dense_iInter_of_isOpen_nat opened dense
abbrev DenseOpenIntersectionComplete := @p109_l21

theorem p109_l23_counterexample (X : Type*) [MetricSpace X] :
    IsOpen (∅ : Set X) ∧ IsNowhereDense (∅ : Set X) ∧
    ¬∃ x : X, ∃ r > 0, ball x r ⊆ (∅ : Set X) \ ∅ := by
  refine ⟨isOpen_empty, isNowhereDense_empty, ?_⟩
  rintro ⟨x, r, positive, fits⟩
  exact (fits (mem_ball_self positive)).1
abbrev EmptyOpenBallObstruction := @p109_l23_counterexample
-- `G.Nonempty` added because of Errata Vasudeva-024.
theorem exercise_2_5_21 (closed : IsClosed A) :
    IsNowhereDense A ↔ ∀ G : Set X, IsOpen G → G.Nonempty → ∃ x, ∃ r > 0, ball x r ⊆ G \ A := by
  rw [closed.isNowhereDense_iff, interior_eq_empty_iff_dense_compl, dense_iff_inter_open]
  constructor
  · intro dense G opened inhabited
    obtain ⟨x, inside⟩ := dense G opened inhabited
    exact ⟨x, Metric.isOpen_iff.mp (opened.inter closed.isOpen_compl) _ inside⟩
  · intro refineBall G opened inhabited
    obtain ⟨x, r, positive, fits⟩ := refineBall G opened inhabited
    exact ⟨x, fits (mem_ball_self positive)⟩
abbrev AvoidanceBallCriterion := @exercise_2_5_21

def detourBall (x r : ℝ) := {y : ℝ | Chapter01.detour y x < r}
theorem exercise_2_5_22_origin (r : ℝ) : detourBall 0 r = ball 0 (r/2) := by
  ext x
  by_cases zero : x = 0
  · simp [zero, detourBall, Chapter01.detour]
  simp only [detourBall, mem_setOf_eq, Chapter01.detour, if_neg zero, sub_zero, abs_zero,
    add_zero, mem_ball, Real.dist_eq]
  constructor <;> intro comparison <;> linarith
abbrev DetourOriginBalls := exercise_2_5_22_origin
theorem exercise_2_5_22_isolated (x r : ℝ) (positive : 0 < r) (small : r < |x|) :
    detourBall x r = {x} := by
  ext y
  by_cases equal : y = x
  · simp [equal, detourBall, Chapter01.detour, positive]
  have large : r ≤ |y| + |y - x| + |x| := by linarith [abs_nonneg y, abs_nonneg (y-x)]
  simp [detourBall, Chapter01.detour, equal, not_lt.mpr large]
abbrev DetourIsolatesNonzero := @exercise_2_5_22_isolated

def detourBasis := {U : Set ℝ | (∃ x ≠ (0 : ℝ), U = {x}) ∨ ∃ r > 0, U = ball (0 : ℝ) r}

theorem exercise_2_5_22_basis :
    letI := Chapter01.exercise_1_6_7_b.space
    definition_2_3_4 detourBasis := by
  letI := Chapter01.exercise_1_6_7_b.space
  letI := Chapter01.exercise_1_6_7_b.space.toPseudoMetricSpace
  have origin (r : ℝ) : ball (0 : ℝ) r = detourBall 0 r := rfl
  have window (r : ℝ) : ball (0 : ℝ) (2*r) = Ioo (-r) r := by
    rw [origin, exercise_2_5_22_origin, Real.ball_eq_Ioo]
    ring_nf
  have description (U : Set ℝ) :
      U ∈ detourBasis ↔ (∃ x ≠ (0 : ℝ), U = {x}) ∨ ∃ r > 0, U = Ioo (-r) r := by
    unfold detourBasis
    simp only [mem_setOf_eq, Real.ball_eq_Ioo, zero_sub, zero_add]
  have represented (U : Set ℝ) (member : U ∈ detourBasis) : ∃ x, ∃ r > 0, U = ball x r := by
    rcases (description U).mp member with ⟨x, different, rfl⟩ | ⟨r, positive, rfl⟩
    · have positive := abs_pos.mpr different
      exact ⟨x, _, half_pos positive, (exercise_2_5_22_isolated x _ (half_pos positive)
        (half_lt_self positive)).symm⟩
    · exact ⟨0, 2*r, by positivity, (window r).symm⟩
  refine ⟨fun empty => ?_, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · obtain ⟨x, r, positive, equality⟩ := represented _ empty
    exact (show (ball x r).Nonempty from ⟨x, mem_ball_self positive⟩).ne_empty equality.symm
  · intro U member
    obtain ⟨x, r, _, rfl⟩ := represented U member
    exact isOpen_ball
  · intro x G inside opened
    by_cases zero : x = 0
    · subst x
      obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened _ inside
      exact ⟨ball 0 r, (description _).mpr (Or.inr ⟨r/2, half_pos positive,
        by rw [← window, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]⟩),
        mem_ball_self positive, fits⟩
    · exact ⟨{x}, Or.inl ⟨x, zero, rfl⟩, rfl, singleton_subset_iff.mpr inside⟩
abbrev DetourBasisDescription := exercise_2_5_22_basis
end Vasudeva.MetricSpaces.Chapter02
