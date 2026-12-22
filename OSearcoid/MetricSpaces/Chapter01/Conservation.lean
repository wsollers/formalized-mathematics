import OSearcoid.MetricSpaces.Chapter01.ProductDistances
import OSearcoid.MetricSpaces.Chapter01.Subspaces

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]

theorem theorem_1_6_1 (X : ι → Type*) [∀ i, MetricSpace (X i)] :
    IsMetric (sumDistance (X := X)) ∧ IsMetric (squareDistance (X := X)) ∧
    IsMetric (dist : (∀ i, X i) → _ → ℝ) ∧
    ∀ a b : ∀ i, X i, dist a b ≤ squareDistance a b ∧ squareDistance a b ≤ sumDistance a b :=
  ⟨sumMetric, squareMetric, metricDist _, coordinateBounds⟩
abbrev ProductMetricsAndBounds := @theorem_1_6_1

theorem p033_l50 (a b : ∀ i : Fin 7, ℝ)
    (coordinates : (fun i => dist (a i) (b i)) = ![1, 2.3, 0.2, 0.4, 0.5, 0.5, 0.8]) :
    sumDistance a b = 5.7 ∧ 2.755 < squareDistance a b ∧ squareDistance a b < 2.765 ∧
    dist a b = 2.3 := by
  have entry (i : Fin 7) := congrFun coordinates i
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [sumDistance, Fin.sum_univ_succ, entry]
  · unfold squareDistance
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [Fin.sum_univ_succ, entry]
  · unfold squareDistance
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    norm_num [Fin.sum_univ_succ, entry]
  apply le_antisymm
  · refine dist_pi_le_iff'.mpr ?_
    intro i; rw [entry]; fin_cases i <;> norm_num
  have witness := dist_le_pi_dist a b 1
  rw [entry] at witness
  exact witness
abbrev SevenCoordinateCalculation := p033_l50

def definition_1_6_2 (e : (∀ i, X i) → (∀ i, X i) → ℝ) : Prop :=
  IsMetric e ∧ ∀ a b, dist a b ≤ e a b ∧ e a b ≤ sumDistance a b
abbrev Conserving := @definition_1_6_2

theorem example_1_6_3 (X : ι → Type*) [∀ i, MetricSpace (X i)] :
    definition_1_6_2 (sumDistance (X := X)) ∧ definition_1_6_2 (squareDistance (X := X)) ∧
    definition_1_6_2 (dist : (∀ i, X i) → _ → ℝ) := by
  have order (a b : ∀ i, X i) := (coordinateBounds a b).1.trans (coordinateBounds a b).2
  exact ⟨⟨sumMetric, fun a b => ⟨order a b, le_rfl⟩⟩,
    ⟨squareMetric, coordinateBounds⟩, ⟨metricDist _, fun a b => ⟨le_rfl, order a b⟩⟩⟩
abbrev StandardConservingMetrics := @example_1_6_3

theorem p034_l04 (n : ℕ) : definition_1_6_2 (@euclideanDistance n) := by
  rw [realSquareFormula]
  exact (example_1_6_3 (fun _ : Fin n => ℝ)).2.1
abbrev EuclideanConserves := p034_l04

theorem p296_l27 :
    chargedDistance ![1, 0] 0 = 2 ∧ sumDistance ![(1 : ℝ), 0] 0 = 1 := by
  have nonzero : ![(1 : ℝ), 0] ≠ 0 := by
    intro zero
    have impossible : (1 : ℝ) = 0 := congrFun zero 0
    exact one_ne_zero impossible
  rw [example_1_1_15.2]
  norm_num [nonzero, euclideanDistance, sumDistance, Fin.sum_univ_succ, Real.dist_eq]
abbrev SurchargeWitness := p296_l27

theorem exercise_1_20 : ¬ definition_1_6_2 chargedDistance := by
  intro conserves
  have upper := (conserves.2 ![1, 0] 0).2
  rw [p296_l27.1, p296_l27.2] at upper
  norm_num at upper
abbrev SurchargeNotConserving := exercise_1_20

theorem p034_l07 {Y : Fin 1 → Type*} [∀ i, MetricSpace (Y i)]
    {e : (∀ i, Y i) → (∀ i, Y i) → ℝ} (conserves : definition_1_6_2 e) (a b) :
    e a b = dist (a 0) (b 0) := by
  apply le_antisymm
  · simpa [sumDistance, Fin.sum_univ_succ] using (conserves.2 a b).2
  exact (dist_le_pi_dist a b 0).trans (conserves.2 a b).1
abbrev SingleFactorRigidity := @p034_l07

abbrev Slice (j : ι) (a : ∀ i, X i) := {x : ∀ i, X i // ∀ i, i ≠ j → x i = a i}

theorem theorem_1_6_4 {e : (∀ i, X i) → (∀ i, X i) → ℝ}
    (conserves : definition_1_6_2 e) (j : ι) (a : ∀ i, X i) :
    Function.Surjective (fun x : Slice j a => x.val j) ∧
    ∀ x y : Slice j a, e x.val y.val = dist (x.val j) (y.val j) := by
  classical
  constructor
  · intro target
    exact ⟨⟨Function.update a j target, fun i different =>
      Function.update_of_ne different _ _⟩, Function.update_self j target a⟩
  intro x y
  apply le_antisymm
  · refine (conserves.2 x.val y.val).2.trans_eq ?_
    unfold sumDistance
    rw [Finset.sum_eq_single j]
    · intro i _ different; rw [x.property i different, y.property i different, dist_self]
    simp
  exact (dist_le_pi_dist x.val y.val j).trans (conserves.2 x.val y.val).1
abbrev CoordinateSliceIsometry := @theorem_1_6_4

theorem p034_l25 {Y : Fin 5 → Type*} [∀ i, MetricSpace (Y i)]
    {e : (∀ i, Y i) → (∀ i, Y i) → ℝ} (conserves : definition_1_6_2 e) (a : ∀ i, Y i) :
    Function.Surjective (fun x : Slice 3 a => x.val 3) ∧
    ∀ x y : Slice 3 a, e x.val y.val = dist (x.val 3) (y.val 3) :=
  theorem_1_6_4 conserves 3 a
abbrev FourthFactorSlice := @p034_l25

theorem example_1_6_5 (a b : Euclidean 3) (nonzero : b ≠ 0) :
    Isometry (fun t : ℝ => a + (t / ‖b‖) • b) ∧
    Set.range (fun t : ℝ => a + (t / ‖b‖) • b) = Set.range (fun t : ℝ => a + t • b) := by
  have length := norm_pos_iff.mpr nonzero
  constructor
  · apply isometry_iff_dist_eq.mpr
    intro s t
    rw [dist_add_left, dist_eq_norm, ← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_pos length, div_mul_cancel₀ _ length.ne', Real.dist_eq]
  ext x
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t / ‖b‖, rfl⟩
  rintro ⟨t, rfl⟩
  exact ⟨t * ‖b‖, by simp only [mul_div_cancel_right₀ _ length.ne']⟩
abbrev UnitSpeedAffineLine := example_1_6_5

end OSearcoid.MetricSpaces.Chapter01
