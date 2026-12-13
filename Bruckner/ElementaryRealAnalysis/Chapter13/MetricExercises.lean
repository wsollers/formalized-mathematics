import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Bruckner.ElementaryRealAnalysis.Chapter11.LimitsCoordinates
import Mathlib.Tactic.Linarith

/-! §13.2, Exercises 1–10. The two bounded transformations and the norm
construction precede their specializations. The ordinary distance on `Rn 2`
is always Euclidean, and that on a product is not the sum metric. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11

variable {X Y : Type*}

theorem note_290_increasing :
    StrictMonoOn (fun t : ℝ => t / (1 + t)) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 < 1 + a := add_pos_of_pos_of_nonneg zero_lt_one ha
  have hb' : 0 < 1 + b := add_pos_of_pos_of_nonneg zero_lt_one hb
  exact (div_lt_div_iff₀ ha' hb').mpr (by nlinarith only [hab])

abbrev FractionalCompressionStrictlyIncreasing := note_290_increasing

theorem note_290_inequality (x y z : ℝ) :
    |x - y| / (1 + |x - y|) ≤ (|x - y| + |y - z|) / (1 + (|x - y| + |y - z|)) :=
  note_290_increasing.monotoneOn (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    (le_add_of_nonneg_right (abs_nonneg _))

abbrev CompressionOfOneLegIsAtMostCompressionOfBoth := note_290_inequality

section BoundedDistances

variable [MetricSpace X]

theorem exercise_13_2_7 : MetricLaws (fun x y : X => dist x y / (1 + dist x y)) := by
  have pos (x y : X) : 0 < 1 + dist x y := add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg
  refine ⟨fun x y => div_nonneg dist_nonneg (pos x y).le, ?_, ?_, ?_⟩
  · intro x y
    rw [div_eq_zero_iff, or_iff_left (pos x y).ne', dist_eq_zero]
  · intro x y
    dsimp only
    rw [dist_comm x y]
  · intro x y z
    calc
      dist x y / (1 + dist x y) ≤
          (dist x z + dist z y) / (1 + (dist x z + dist z y)) :=
        note_290_increasing.monotoneOn dist_nonneg (add_nonneg dist_nonneg dist_nonneg)
          (dist_triangle x z y)
      _ ≤ dist x z / (1 + dist x z) + dist z y / (1 + dist z y) := by
        rw [add_div]
        exact add_le_add
          (div_le_div_of_nonneg_left dist_nonneg (pos x z)
            (by linarith only [dist_nonneg (x := z) (y := y)]))
          (div_le_div_of_nonneg_left dist_nonneg (pos z y)
            (by linarith only [dist_nonneg (x := x) (y := z)]))

abbrev FractionalCompressionIsAMetric := @exercise_13_2_7

theorem exercise_13_2_7_le_dist (x y : X) : dist x y / (1 + dist x y) ≤ dist x y :=
  div_le_self dist_nonneg (le_add_of_nonneg_right dist_nonneg)

abbrev FractionalCompressionDoesNotIncreaseDistances := @exercise_13_2_7_le_dist

theorem exercise_13_2_7_le_one (x y : X) : dist x y / (1 + dist x y) ≤ 1 := by
  have h : 0 < 1 + dist x y := add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg
  rw [div_le_iff₀ h, one_mul]
  exact le_add_of_nonneg_left zero_le_one

abbrev FractionalCompressionBoundedByOne := @exercise_13_2_7_le_one

theorem exercise_13_2_8 : MetricLaws (fun x y : X => min 1 (dist x y)) := by
  have nn (x y : X) : 0 ≤ min 1 (dist x y) := le_min zero_le_one dist_nonneg
  refine ⟨nn, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      by_contra hne
      exact (lt_min zero_lt_one (dist_pos.mpr hne)).ne' h
    · rintro rfl
      dsimp only
      rw [dist_self, min_eq_right zero_le_one]
  · intro x y
    dsimp only
    rw [dist_comm x y]
  · intro x y z
    dsimp only
    rcases le_total 1 (dist x z) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (nn z y))
    rcases le_total 1 (dist z y) with k | k
    · rw [min_eq_left k]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (nn x z))
    rw [min_eq_right h, min_eq_right k]
    exact (min_le_right _ _).trans (dist_triangle x z y)

abbrev TruncationAtOneIsAMetric := @exercise_13_2_8

theorem exercise_13_2_8_le_one (x y : X) : min 1 (dist x y) ≤ 1 := min_le_left _ _

abbrev TruncatedMetricBoundedByOne := @exercise_13_2_8_le_one

end BoundedDistances

theorem exercise_13_2_1_a_counterexample : |(1 : ℝ)| + |(1 : ℝ)| ≠ 0 := by norm_num

abbrev SumOfAbsoluteValuesFailsOnTheDiagonal := exercise_13_2_1_a_counterexample

theorem exercise_13_2_1_a : ¬ MetricLaws (fun x y : ℝ => |x| + |y|) :=
  fun h => exercise_13_2_1_a_counterexample ((h.2.1 1 1).mpr rfl)

abbrev SumOfAbsoluteValuesIsNotAMetric := exercise_13_2_1_a

theorem exercise_13_2_1_b_counterexample :
    ((0 : ℝ) - 1) ^ 2 + ((1 : ℝ) - 2) ^ 2 < ((0 : ℝ) - 2) ^ 2 := by norm_num

abbrev SquaredDistanceFailsAcrossTheMidpoint := exercise_13_2_1_b_counterexample

theorem exercise_13_2_1_b : ¬ MetricLaws (fun x y : ℝ => (x - y) ^ 2) :=
  fun h => (not_le.mpr exercise_13_2_1_b_counterexample) (h.2.2.2 0 2 1)

abbrev SquaredRealDistanceIsNotAMetric := exercise_13_2_1_b

theorem exercise_13_2_1_c : MetricLaws (fun x y : ℝ => Real.sqrt |x - y|) := by
  change MetricLaws (fun x y : ℝ => Real.sqrt (dist x y))
  refine ⟨fun _ _ => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · intro x y
    exact (Real.sqrt_eq_zero dist_nonneg).trans dist_eq_zero
  · intro x y
    dsimp only
    rw [dist_comm x y]
  · intro x y z
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      (dist_triangle x z y).trans ?_⟩
    rw [add_sq, Real.sq_sqrt dist_nonneg, Real.sq_sqrt dist_nonneg]
    exact add_le_add (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) le_rfl

abbrev SquareRootOfRealDistanceIsAMetric := exercise_13_2_1_c

theorem exercise_13_2_1_d : MetricLaws (fun x y : ℝ => min 1 |x - y|) :=
  exercise_13_2_8 (X := ℝ)

abbrev TruncatedRealDistanceIsAMetric := exercise_13_2_1_d

theorem exercise_13_2_1_e : MetricLaws (fun x y : ℝ => |x - y| / (1 + |x - y|)) :=
  exercise_13_2_7 (X := ℝ)

abbrev FractionalRealDistanceIsAMetric := exercise_13_2_1_e

theorem exercise_13_2_1_f : MetricLaws (fun x y : ℝ => if x = y then 0 else 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only
    split <;> norm_num
  · intro x y
    by_cases h : x = y <;> simp [h]
  · intro x y
    rcases eq_or_ne x y with rfl | h
    · rfl
    · simp [h, h.symm]
  · intro x y z
    by_cases h : x = z
    · subst z
      simp
    by_cases k : z = y
    · subst y
      simp
    dsimp only
    rw [if_neg h, if_neg k]
    split <;> norm_num

abbrev DiscreteRealDistanceIsAMetric := exercise_13_2_1_f

theorem exercise_13_2_2 :
    MetricLaws (fun (x y : ↥(Set.Ioi (0 : ℝ))) => |1 / (x : ℝ) - 1 / (y : ℝ)|) := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 / (x : ℝ)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact inv_injective (by simpa only [f, one_div] using h)
  exact @p819_l09 _ (MetricSpace.induced f hf inferInstance)

abbrev ReciprocalDistanceOnPositiveReals := exercise_13_2_2

theorem exercise_13_2_3 [MetricSpace X] (x : ℕ → X) {m : ℕ} (hm : 1 ≤ m) :
    dist (x 1) (x m) ≤ ∑ i ∈ Finset.Ico 1 m, dist (x i) (x (i + 1)) :=
  dist_le_Ico_sum_dist x hm

abbrev PolygonInequalityFromFirstToLastPoint := @exercise_13_2_3

section Criteria

variable {d : X → X → ℝ}

theorem exercise_13_2_4_a (h : MetricLaws d) (x y : X) : 0 ≤ d x y := h.1 x y

abbrev ThreeConditionCriterionNonnegativity := @exercise_13_2_4_a

theorem exercise_13_2_4_b (h : MetricLaws d) (x y : X) : d x y = 0 ↔ x = y := h.2.1 x y

abbrev ThreeConditionCriterionSeparation := @exercise_13_2_4_b

theorem exercise_13_2_4_c (h : MetricLaws d) (x y z : X) : d x y ≤ d z x + d z y := by
  rw [h.2.2.1 z x]
  exact h.2.2.2 x y z

abbrev ThreeConditionCriterionCommonOrigin := @exercise_13_2_4_c

theorem exercise_13_2_4 (d : X → X → ℝ) :
    MetricLaws d ↔ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y z, d x y ≤ d z x + d z y) := by
  constructor
  · intro h
    exact ⟨exercise_13_2_4_a h, exercise_13_2_4_b h, exercise_13_2_4_c h⟩
  · rintro ⟨hn, hz, ht⟩
    have le (x y : X) : d x y ≤ d y x := by
      simpa only [(hz y y).mpr rfl, add_zero] using ht x y y
    have symm (x y : X) := le_antisymm (le x y) (le y x)
    refine ⟨hn, hz, symm, ?_⟩
    intro x y z
    rw [symm x z]
    exact ht x y z

abbrev ThreeConditionsCharacterizeMetrics := @exercise_13_2_4

end Criteria

theorem exercise_13_2_5_entries [MetricSpace X] {n : ℕ} (x : Fin n ↪ X)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = dist (x i) (x j)) :
    ∃ m : MetricSpace (Fin n), ∀ i j, @dist _ m.toDist i j = A i j :=
  ⟨MetricSpace.induced x x.injective inferInstance, fun i j => (hA i j).symm⟩

abbrev DistanceMatrixRealizedOnTheIndexSet := @exercise_13_2_5_entries

theorem exercise_13_2_5 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ m : MetricSpace (Fin n), ∀ i j, @dist _ m.toDist i j = A i j) ↔
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧ (∀ i j, i ≠ j → 0 < A i j) ∧
    (∀ i j, A i j = A j i) ∧ (∀ i j k, A i j ≤ A i k + A k j) := by
  refine (definition_13_1_iff (fun i j => A i j)).symm.trans ?_
  constructor
  · intro h
    refine ⟨h.1, fun i => (h.2.1 i i).mpr rfl, ?_, h.2.2⟩
    intro i j hij
    exact lt_of_le_of_ne (h.1 i j) (fun e => hij ((h.2.1 i j).mp e.symm))
  · rintro ⟨hn, hd, hp, hs, ht⟩
    refine ⟨hn, ?_, hs, ht⟩
    intro i j
    constructor
    · intro h
      by_contra hij
      exact (hp i j hij).ne' h
    · rintro rfl
      exact hd i

abbrev CharacterizationOfFiniteDistanceMatrices := @exercise_13_2_5

abbrev exercise_13_2_9_product (X Y : Type*) := X × Y

abbrev CartesianProductOfMetricCarriers := exercise_13_2_9_product

theorem exercise_13_2_9_a [MetricSpace X] [MetricSpace Y] :
    MetricLaws (fun u v : X × Y => dist u.1 v.1 + dist u.2 v.2) := by
  refine ⟨fun _ _ => add_nonneg dist_nonneg dist_nonneg, ?_, ?_, ?_⟩
  · intro u v
    rw [add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero]
    exact Prod.ext_iff.symm
  · intro u v
    dsimp only
    rw [dist_comm u.1 v.1, dist_comm u.2 v.2]
  · intro u v w
    rw [add_add_add_comm (dist u.1 w.1) (dist u.2 w.2) (dist w.1 v.1) (dist w.2 v.2)]
    exact add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)

abbrev SumProductMetric := @exercise_13_2_9_a

theorem exercise_13_2_9 [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    definition_13_6 (fun u v : CartesianProductOfMetricCarriers X Y =>
      dist u.1 v.1 + dist u.2 v.2) :=
  ⟨inferInstance, exercise_13_2_9_a⟩

abbrev SumDistanceMakesTheProductAMetricSpace := @exercise_13_2_9

theorem exercise_13_2_9_b :
    (fun u v : ℝ × ℝ => dist u.1 v.1 + dist u.2 v.2) (0, 1) (-3, 4) = 6 := by
  norm_num [Real.dist_eq]

abbrev SumProductDistanceOfTheTwoGivenPoints := exercise_13_2_9_b

section Norm

variable [AddCommGroup X] [Module ℝ X] {N : X → ℝ}

theorem exercise_13_2_10_i (h : p673_l25 N) (x : X) : 0 ≤ N x ∧ (N x = 0 ↔ x = 0) :=
  ((note_264 N).mp h).1 x

abbrev VectorNormPositiveDefiniteness := @exercise_13_2_10_i

theorem exercise_13_2_10_ii (h : p673_l25 N) (a : ℝ) (x : X) :
    N (a • x) = |a| * N x := ((note_264 N).mp h).2.1 a x

abbrev VectorNormAbsoluteHomogeneity := @exercise_13_2_10_ii

theorem exercise_13_2_10_iii (h : p673_l25 N) (x y : X) :
    N (x + y) ≤ N x + N y := ((note_264 N).mp h).2.2 x y

abbrev VectorNormSubadditivity := @exercise_13_2_10_iii

theorem exercise_13_2_10 (h : p673_l25 N) : definition_13_6 (fun x y : X => N (x - y)) := by
  refine ⟨⟨0⟩, fun x y => (exercise_13_2_10_i h (x - y)).1, ?_, ?_, ?_⟩
  · intro x y
    exact (exercise_13_2_10_i h (x - y)).2.trans sub_eq_zero
  · intro x y
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using
      exercise_13_2_10_ii h (-1) (y - x)
  · intro x y z
    simpa only [sub_add_sub_cancel] using exercise_13_2_10_iii h (x - z) (z - y)

abbrev NormOfTheDifferenceMakesAMetricSpace := @exercise_13_2_10

end Norm

abbrev exercise_13_2_6_d1 (x y : Rn 2) := oneNorm (x - y)

abbrev PlaneSumDistance := exercise_13_2_6_d1

abbrev exercise_13_2_6_dInf (x y : Rn 2) := maxNorm (x - y)

abbrev PlaneMaximumDistance := exercise_13_2_6_dInf

theorem exercise_13_2_6_one :
    (∀ x y : Rn 2, PlaneSumDistance x y = |x 0 - y 0| + |x 1 - y 1|) ∧
      MetricLaws PlaneSumDistance := by
  refine ⟨?_, (exercise_13_2_10 (exercise_11_2_6_a 2)).2⟩
  intro x y
  exact Fin.sum_univ_two (fun i => |(x - y) i|)

abbrev SumOfTheTwoCoordinateDifferencesIsAMetric := exercise_13_2_6_one

theorem exercise_13_2_6_max :
    (∀ x y : Rn 2, PlaneMaximumDistance x y = max |x 0 - y 0| |x 1 - y 1|) ∧
      MetricLaws PlaneMaximumDistance :=
  ⟨fun x y => (p693_l29 (x - y)).2, (exercise_13_2_10 (exercise_11_2_7_a 2)).2⟩

abbrev MaximumOfTheTwoCoordinateDifferencesIsAMetric := exercise_13_2_6_max

theorem exercise_13_2_6_values :
    ∃ x y : Rn 2, PlaneSumDistance x y = 2 ∧ PlaneMaximumDistance x y = 1 ∧
      dist x y ^ 2 = 2 := by
  refine ⟨!₂[1, 1], 0, ?_, ?_, ?_⟩
  · rw [exercise_13_2_6_one.1]
    change |(1 : ℝ) - 0| + |(1 : ℝ) - 0| = 2
    norm_num
  · rw [exercise_13_2_6_max.1]
    change max |(1 : ℝ) - 0| |(1 : ℝ) - 0| = 1
    norm_num
  · rw [dist_zero_right, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2
    norm_num

abbrev UnitSquareDiagonalSeparatesTheThreeDistances := exercise_13_2_6_values

theorem exercise_13_2_6 :
    PlaneSumDistance ≠ PlaneMaximumDistance ∧ PlaneSumDistance ≠ dist ∧
      PlaneMaximumDistance ≠ dist := by
  obtain ⟨x, y, h₁, hmax, h₂⟩ := exercise_13_2_6_values
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, hmax] at h₁
    norm_num at h₁
  · intro h
    rw [← h, h₁] at h₂
    norm_num at h₂
  · intro h
    rw [← h, hmax] at h₂
    norm_num at h₂

abbrev ThreePairwiseDistinctPlaneMetrics := exercise_13_2_6

end Bruckner.ElementaryRealAnalysis.Chapter13
