import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Bruckner.ElementaryRealAnalysis.Chapter11.Norms
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Tactic.SplitIfs

/-! §13.2. Restricted real, discrete and Euclidean distances. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Set

theorem example_13_2 (A : Set ℝ) :
    MetricLaws (fun x y : A => |(x : ℝ) - y|) ∧
      ∀ x y : A, dist x y = |(x : ℝ) - y| := by
  have h : (dist : A → A → ℝ) = fun (x y : A) => |(x : ℝ) - y| :=
    funext fun x => funext fun y => Real.dist_eq x y
  exact ⟨h ▸ (p819_l09 (X := A)), fun x y => Real.dist_eq x y⟩

abbrev EveryRealSubsetInheritsTheAbsoluteDifferenceMetric := example_13_2

theorem example_13_2_subsets :
    let good := fun A : Set ℝ => MetricLaws (fun x y : A => |(x : ℝ) - y|)
    good (range ((↑) : ℚ → ℝ)) ∧ good (range fun k : ℕ => ((k : ℝ) + 1)) ∧
      good cantorSet ∧ good (range fun k : ℕ => 1 / ((k : ℝ) + 1)) :=
  ⟨(example_13_2 _).1, (example_13_2 _).1, (example_13_2 _).1, (example_13_2 _).1⟩

abbrev FourStandardSubsetsWithRestrictedRealDistance := example_13_2_subsets

theorem example_13_3 (X : Type*) [DecidableEq X] :
    MetricLaws (fun x y : X => if x = y then (0 : ℝ) else 1) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · dsimp only
    split <;> norm_num
  · by_cases h : x = y <;> simp [h]
  · by_cases h : x = y
    · subst y; rfl
    · simp only [if_neg h, if_neg (Ne.symm h)]
  · dsimp only
    split_ifs <;> norm_num <;> grind

abbrev ZeroOneDistanceIsAMetric := example_13_3

theorem p817_l09 (X : Type*) [Nonempty X] :
    ∃ d : X → X → ℝ, NonemptyMetricCarrier d := by
  classical
  exact ⟨_, inferInstance, example_13_3 X⟩

abbrev EveryNonemptyTypeCanBeMetrized := p817_l09

theorem example_13_5 (n : ℕ) :
    MetricLaws (fun x y : Rn n => Real.sqrt (∑ i, (x i - y i) ^ 2)) ∧
    ∀ x y : Rn n, dist x y = Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  have he (x y : Rn n) : dist x y = Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    rw [definition_11_4, ← Real.sqrt_sq (norm_nonneg (x - y)), EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply]
  exact ⟨by simp_rw [← he]; exact p819_l09, he⟩

abbrev RootSumOfSquaredDisplacementsIsEuclideanDistance := example_13_5

theorem example_13_4 :
    MetricLaws (fun x y : Rn 2 =>
      Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
  simpa only [Fin.sum_univ_two] using (example_13_5 2).1

abbrev PythagoreanDistanceOnThePlane := example_13_4

theorem p822_l21 : ∃ d e : ℝ → ℝ → ℝ, MetricLaws d ∧ MetricLaws e ∧ d ≠ e := by
  refine ⟨dist, _, p819_l09, example_13_3 ℝ, fun h => ?_⟩
  have he := congrFun (congrFun h 0) 2
  norm_num [Real.dist_eq] at he

abbrev OneCarrierCanHaveDifferentDistances := p822_l21

end Bruckner.ElementaryRealAnalysis.Chapter13
