import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Exercises01

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
noncomputable section

noncomputable def exercise_2_10_distance {X : Type*} (x y : X) : ℝ :=
  by
    classical
    exact if x = y then 0 else 1
noncomputable abbrev DiscreteZeroOneDistance := @exercise_2_10_distance

theorem exercise_2_10_axioms (X : Type*) : definition_2_15 (@exercise_2_10_distance X) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h; simp [exercise_2_10_distance,h]
  · intro x; simp [exercise_2_10_distance]
  · intro x y; simp [exercise_2_10_distance,eq_comm]
  · intro x y z
    simp only [exercise_2_10_distance]
    split_ifs <;> simp_all
abbrev ZeroOneDistanceSatisfiesMetricAxioms := @exercise_2_10_axioms

@[reducible] noncomputable def exercise_2_10_metric (X : Type*) : MetricSpace X :=
  metric_space_from_source_axioms exercise_2_10_distance (exercise_2_10_axioms X)
noncomputable abbrev DiscreteMetricStructure := @exercise_2_10_metric

theorem exercise_2_10 (X : Type*) :
    letI := exercise_2_10_metric X
    ∀ E : Set X, definition_2_18f E ∧ definition_2_18d E ∧ (definition_2_32 E ↔ E.Finite) := by
  classical
  letI := exercise_2_10_metric X
  have hopen (E : Set X) : definition_2_18f E := by
    intro p hp
    refine ⟨1/2,by norm_num,?_⟩
    intro q hq
    change (if q=p then (0:ℝ) else 1) < 1/2 at hq
    split_ifs at hq with hqp
    · simpa [hqp] using hp
    · norm_num at hq
  have hnolimit (E : Set X) (p : X) : ¬ definition_2_18b E p := by
    intro hp
    obtain ⟨q,_,hne,hd⟩ := hp (1/2) (by norm_num)
    change (if p=q then (0:ℝ) else 1) < 1/2 at hd
    norm_num [Ne.symm hne] at hd
  intro E
  refine ⟨hopen E,(helper_closed_iff E).mpr ?_,⟨?_,finite_sets_compact E⟩⟩
  · exact isOpen_compl_iff.mp ((helper_open_iff Eᶜ).mp (hopen Eᶜ))
  · intro hE
    by_contra hinf
    obtain ⟨p,_,hp⟩ := theorem_2_37 E E hinf Set.Subset.rfl hE
    exact hnolimit E p hp
abbrev DiscreteMetricTopologyAndCompactSets := @exercise_2_10

def exercise_2_11_d1 (x y : ℝ) : ℝ := (x-y)^2
abbrev SquaredRealDifference := @exercise_2_11_d1

def exercise_2_11_d2 (x y : ℝ) : ℝ := Real.sqrt |x-y|
abbrev SquareRootAbsoluteDifference := @exercise_2_11_d2

def exercise_2_11_d3 (x y : ℝ) : ℝ := |x^2-y^2|
abbrev AbsoluteDifferenceOfSquares := @exercise_2_11_d3

def exercise_2_11_d4 (x y : ℝ) : ℝ := |x-2*y|
abbrev AbsoluteDifferenceWithDoubledSecondArgument := @exercise_2_11_d4

def exercise_2_11_d5 (x y : ℝ) : ℝ := |x-y|/(1+|x-y|)
abbrev NormalizedAbsoluteDifference := @exercise_2_11_d5

theorem exercise_2_11a : ¬ definition_2_15 exercise_2_11_d1 := by
  intro h
  have ht := h.2.2.2 0 2 1
  norm_num [exercise_2_11_d1] at ht
abbrev SquaredDifferenceFailsTriangleInequality := @exercise_2_11a

theorem helper_sqrt_subadditive (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt (add_nonneg ha hb),
    Real.sqrt_nonneg a,Real.sqrt_nonneg b,Real.sqrt_nonneg (a+b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
abbrev SquareRootIsSubadditiveOnNonnegativeReals := @helper_sqrt_subadditive

theorem exercise_2_11b : definition_2_15 exercise_2_11_d2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h; exact Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr h))
  · intro x; simp [exercise_2_11_d2]
  · intro x y; simp only [exercise_2_11_d2,abs_sub_comm]
  · intro x y z
    exact (Real.sqrt_le_sqrt (abs_sub_le x z y)).trans
      (helper_sqrt_subadditive _ _ (abs_nonneg _) (abs_nonneg _))
abbrev SquareRootDifferenceIsMetric := @exercise_2_11b

theorem exercise_2_11c : ¬ definition_2_15 exercise_2_11_d3 := by
  intro h
  have hp := h.1 1 (-1) (by norm_num)
  norm_num [exercise_2_11_d3] at hp
abbrev DifferenceOfSquaresFailsPointSeparation := @exercise_2_11c

theorem exercise_2_11d : ¬ definition_2_15 exercise_2_11_d4 := by
  intro h
  have hp := h.2.1 1
  norm_num [exercise_2_11_d4] at hp
abbrev DoubledSecondArgumentFailsZeroSelfDistance := @exercise_2_11d

theorem helper_normalize_monotone (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a/(1+a) ≤ b/(1+b) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith
abbrev NormalizeNonnegativeDistanceIsMonotone := @helper_normalize_monotone

theorem helper_normalize_subadditive (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)/(1+(a+b)) ≤ a/(1+a)+b/(1+b) := by
  rw [add_div]
  apply add_le_add
  · exact div_le_div_of_nonneg_left ha (by linarith) (by linarith)
  · exact div_le_div_of_nonneg_left hb (by linarith) (by linarith)
abbrev NormalizeNonnegativeDistanceIsSubadditive := @helper_normalize_subadditive

theorem exercise_2_11e : definition_2_15 exercise_2_11_d5 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by positivity)
  · intro x; simp [exercise_2_11_d5]
  · intro x y; simp only [exercise_2_11_d5,abs_sub_comm]
  · intro x y z
    exact (helper_normalize_monotone _ _ (abs_nonneg _) (abs_sub_le x z y)).trans
      (helper_normalize_subadditive _ _ (abs_nonneg _) (abs_nonneg _))
abbrev NormalizedAbsoluteDifferenceIsMetric := @exercise_2_11e

theorem exercise_2_11 : ¬ definition_2_15 exercise_2_11_d1 ∧ definition_2_15 exercise_2_11_d2 ∧
    ¬ definition_2_15 exercise_2_11_d3 ∧ ¬ definition_2_15 exercise_2_11_d4 ∧
    definition_2_15 exercise_2_11_d5 :=
  ⟨exercise_2_11a,exercise_2_11b,exercise_2_11c,exercise_2_11d,exercise_2_11e⟩
abbrev FiveProposedRealDistances := @exercise_2_11

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

