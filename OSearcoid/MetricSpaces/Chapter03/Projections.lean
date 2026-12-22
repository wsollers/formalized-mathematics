import OSearcoid.MetricSpaces.Chapter03.Questions
import OSearcoid.MetricSpaces.Chapter02.ProductQuestions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric Chapter01 Chapter02

section Product

variable {ι : Type*} [Fintype ι] [indices : Nonempty ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [factors : ∀ i, Nonempty (X i)]
    {e : (∀ i, X i) → (∀ i, X i) → ℝ} (conserves : definition_1_6_2 e)
    {S : Set (∀ i, X i)} {a : ∀ i, X i}

def productBoundary (conserves : definition_1_6_2 e) (S : Set (∀ i, X i)) :=
  letI := conserves.1.toSpace
  Boundary S

def productClosure (conserves : definition_1_6_2 e) (S : Set (∀ i, X i)) :=
  letI := conserves.1.toSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  closure S

theorem productEdge (a : ∀ i, X i) (S : Set (∀ i, X i)) :
    a ∈ productBoundary conserves S ↔
      (∀ ε : ℝ, 0 < ε → ∃ y ∈ S, e a y < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ y ∈ Sᶜ, e a y < ε) := by
  letI productMetric := conserves.1.toSpace.toPseudoMetricSpace
  letI := productMetric.toUniformSpace.toTopologicalSpace
  change a ∈ frontier S ↔ _
  rw [frontier_eq_closure_inter_closure, mem_inter_iff]
  exact and_congr (Metric.mem_closure_iff (a := a) (s := S))
    (Metric.mem_closure_iff (a := a) (s := Sᶜ))

include indices factors

theorem exercise_3_11_projection (edge : a ∈ productBoundary conserves S) (i : ι) :
    a i ∈ closure (projection S i) ∧ a i ∈ closure (projection Sᶜ i) := by
  obtain ⟨near, opposite⟩ := (productEdge conserves a S).mp edge
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε positive
    obtain ⟨y, member, small⟩ := near ε positive
    exact ⟨_, ⟨y, member, rfl⟩, ((dist_le_pi_dist a y i).trans (conserves.2 a y).1).trans_lt small⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε positive
    obtain ⟨y, member, small⟩ := opposite ε positive
    exact ⟨_, ⟨y, member, rfl⟩, ((dist_le_pi_dist a y i).trans (conserves.2 a y).1).trans_lt small⟩
abbrev BoundaryProjectsIntoBothProjectedClosures := @exercise_3_11_projection

theorem exercise_3_11_lift (limit : a ∈ productClosure conserves S) (i : ι)
    (edge : a i ∈ Boundary (projection S i)) : a ∈ productBoundary conserves S := by
  apply (productEdge conserves a S).mpr
  constructor
  · letI := conserves.1.toSpace.toPseudoMetricSpace
    exact (Metric.mem_closure_iff (s := S) (a := a)).mp limit
  intro ε positive
  rw [Boundary, frontier_eq_closure_inter_closure] at edge
  obtain ⟨t, outside, close⟩ := Metric.mem_closure_iff.mp edge.2 ε positive
  obtain ⟨onto, preserves⟩ := theorem_1_6_4 conserves i a
  obtain ⟨y, coordinate⟩ := onto t
  change y.val i = t at coordinate
  let base : Slice i a := ⟨a, fun _ _ => rfl⟩
  refine ⟨y.val, fun inside => outside ⟨y.val, inside, coordinate⟩, ?_⟩
  change e base.val y.val < ε
  rw [preserves, coordinate]
  exact close
abbrev CoordinateBoundaryLiftsWithinProductClosure := @exercise_3_11_lift

end Product

abbrev Coordinates := Fin 2 → ℝ
def escaping := range (fun n : ℕ => ![reciprocal n, (n:ℝ)+1])
def oppositeQuadrants : Set Coordinates :=
  {p | (0 ≤ p 0 ∧ p 1 ≤ 0) ∨ (p 0 ≤ 0 ∧ 0 ≤ p 1)}

theorem p298_l03 :
    projection escaping 0 = reciprocals ∧ projection escaping 1 = countingNumbers ∧
    (0:ℝ) ∈ Boundary (projection escaping 0) ∧
    ∀ n : ℕ, (n:ℝ)+1 ∈ Boundary (projection escaping 1) := by
  have first : projection escaping 0 = reciprocals := by
    rw [projection, escaping, ← range_comp] <;> rfl
  have second : projection escaping 1 = countingNumbers := by
    rw [projection, escaping, ← range_comp] <;> rfl
  rw [first, second]
  exact ⟨rfl, rfl, (show (0:ℝ) ∈ Boundary reciprocals \ reciprocals by rw [exercise_3_6.2]; simp).1,
    fun n => exercise_3_12_boundary (countable_range _) ⟨n, rfl⟩⟩
abbrev EscapingSequenceProjectedBoundaries := p298_l03

theorem exercise_3_11_noLift (r : ℝ) :
    ![0, r] ∉ productBoundary (p034_l04 2) escaping := by
  intro edge
  have near := ((productEdge (p034_l04 2) _ _).mp edge).1
  let ε := min 1 (1/(|r|+1))
  obtain ⟨_, ⟨n, rfl⟩, close⟩ := near ε (by unfold ε; positivity)
  have bound (i : Fin 2) := ((dist_le_pi_dist ![(0:ℝ),r] ![reciprocal n,(n:ℝ)+1] i).trans
    ((p034_l04 2).2 _ _).1).trans_lt close
  have first : reciprocal n < ε := by
    have gap := bound 0
    simp only [Real.dist_eq, Matrix.cons_val_zero, zero_sub, abs_neg] at gap
    exact (le_abs_self _).trans_lt gap
  have second : |r - ((n:ℝ)+1)| < 1 := by
    simpa [Real.dist_eq] using (bound 1).trans_le (min_le_left _ (1/(|r|+1)))
  have height : (n:ℝ)+1 ≤ |r|+1 := by linarith [(abs_lt.mp second).1, le_abs_self r]
  exact first.not_ge ((min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) height))
abbrev EvenAllCoordinateBoundariesNeedNotLift := exercise_3_11_noLift

theorem p298_l06 :
    (0 : Coordinates) ∈ oppositeQuadrants ∧
    (∀ r : ℝ, 0 < r → ![r,r] ∉ oppositeQuadrants) ∧
    ∀ i : Fin 2, projection oppositeQuadrants i = univ := by
  refine ⟨Or.inl ⟨le_rfl, le_rfl⟩, fun r positive => ?_, fun i => eq_univ_of_forall fun t => ?_⟩
  · simp [oppositeQuadrants, not_le.mpr positive]
  fin_cases i
  · exact ⟨![t,0], by simp [oppositeQuadrants, le_total 0 t], rfl⟩
  · exact ⟨![0,t], by simp [oppositeQuadrants, le_total t 0], rfl⟩
abbrev OppositeQuadrantsMissDiagonalAndProjectOntoAxes := p298_l06

theorem exercise_3_11_noDescent :
    (0 : Coordinates) ∈ productBoundary (p034_l04 2) oppositeQuadrants ∧
      ∀ i : Fin 2, Boundary (projection oppositeQuadrants i) = ∅ := by
  refine ⟨(productEdge (p034_l04 2) _ _).mpr ⟨?_, ?_⟩,
    fun i => by rw [p298_l06.2.2, Boundary, frontier_univ]⟩
  · exact fun ε positive => ⟨0, p298_l06.1, by simpa [euclideanDistance] using positive⟩
  intro ε positive
  let r := ε/3
  have up : 0 < r := by unfold r; positivity
  refine ⟨![r,r], p298_l06.2.1 r up, ((p034_l04 2).2 _ _).2.trans_lt ?_⟩
  simp [sumDistance, Fin.sum_univ_two, Real.dist_eq, abs_of_pos up]
  unfold r
  linarith
abbrev NoCoordinateBoundaryRequiredForProductBoundary := exercise_3_11_noDescent

end OSearcoid.MetricSpaces.Chapter03
