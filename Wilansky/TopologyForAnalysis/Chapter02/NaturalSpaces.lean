import Wilansky.TopologyForAnalysis.Chapter02.MetricRefinements
import Wilansky.TopologyForAnalysis.Chapter01.Conventions
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Metric Topology Chapter01

def reciprocal (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem reciprocalPositive (n : ℕ) : 0 < reciprocal n := by unfold reciprocal; positivity

theorem reciprocalDecreases : StrictAnti reciprocal := by
  intro m n ordered
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ ordered)

theorem smallReciprocal {r : ℝ} (positive : 0 < r) : ∃ n, reciprocal n < r :=
  exists_nat_one_div_lt positive

def reciprocalDistance (m n : ℕ) := dist (reciprocal m) (reciprocal n)

theorem reciprocalMetric : IsMetric reciprocalDistance :=
  ⟨pullbackLaw reciprocal, fun _ _ different => dist_pos.mpr (reciprocalDecreases.injective.ne different)⟩

theorem reciprocalDiscrete : DistanceTopology reciprocalDistance = ⊥ := by
  apply eq_bot_of_singletons_open
  intro n
  rintro m (same : m = n)
  subst m
  have lower := reciprocalDecreases (Nat.lt_succ_self n)
  have existsUpper : ∃ upper > reciprocal n, ∀ k < n, upper ≤ reciprocal k := by
    cases n with
    | zero => exact ⟨_,lt_add_one _,by simp⟩
    | succ n => exact ⟨reciprocal n,reciprocalDecreases (Nat.lt_succ_self _),
        fun _ below => reciprocalDecreases.antitone (Nat.le_of_lt_succ below)⟩
  obtain ⟨upper,above,previous⟩ := existsUpper
  refine ⟨min (upper - reciprocal n) (reciprocal n - reciprocal (n+1)),
    lt_min (sub_pos.2 above) (sub_pos.2 lower), ?_⟩
  intro k close
  rw [reciprocalDistance,Real.dist_eq,lt_min_iff,abs_lt,abs_lt] at close
  rcases lt_trichotomy k n with below | same | beyond
  · linarith [previous k below]
  · exact same
  · linarith [reciprocalDecreases.antitone (show n+1 ≤ k from beyond)]

theorem problem_2_3_107 :
    IsMetric reciprocalDistance ∧ DistanceTopology reciprocalDistance = ⊥ ∧
      ∀ ε > (0 : ℝ), ∃ m n, m ≠ n ∧ reciprocalDistance m n < ε := by
  refine ⟨reciprocalMetric,reciprocalDiscrete,fun ε positive => ?_⟩
  obtain ⟨m,small⟩ := smallReciprocal positive
  have below := reciprocalDecreases (Nat.lt_succ_self m)
  refine ⟨m,m+1,Nat.ne_of_lt (Nat.lt_succ_self _),?_⟩
  rw [reciprocalDistance,Real.dist_eq,abs_of_pos (sub_pos.2 below)]
  linarith [reciprocalPositive (m+1)]
abbrev DiscreteWithoutUniformGap := problem_2_3_107

section
variable {X : Type*} [MetricSpace X] [Uncountable X] [DiscreteTopology X]

theorem problem_2_3_108_hint :
    (⋃ n, {x : X | ball x (reciprocal n) = {x}}) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨r,positive,isolated⟩ := Metric.isOpen_singleton_iff.1 (isOpen_discrete ({x} : Set X))
  obtain ⟨n,small⟩ := smallReciprocal positive
  exact mem_iUnion.2 ⟨n,Subset.antisymm (fun y close => isolated y (lt_trans close small))
    (singleton_subset_iff.2 (mem_ball_self (reciprocalPositive n)))⟩
abbrev IsolationLayersCover := @problem_2_3_108_hint

theorem problem_2_3_108 :
    ∃ S : Set X, ¬ S.Countable ∧ ∃ ε > (0:ℝ),
      ∀ x ∈ S, ∀ y ∈ S, ε * discreteDistance x y ≤ dist x y := by
  let layer (n : ℕ) := {x : X | ball x (reciprocal n) = {x}}
  have large : ∃ n, ¬ (layer n).Countable := by
    by_contra! small
    have count := countable_iUnion small
    rw [show (⋃ n, layer n) = univ from problem_2_3_108_hint] at count
    exact not_countable_univ count
  obtain ⟨n,largeLayer⟩ := large
  refine ⟨_,largeLayer,_,reciprocalPositive n,fun x _ y isolated => ?_⟩
  by_cases same : x = y
  · simp [discreteDistance,same]
  rw [discreteDistance,if_neg same,mul_one]
  exact le_of_not_gt fun close => same (show x ∈ ({y} : Set X) by
    rw [← show ball y (reciprocal n) = {y} from isolated]; exact close)
abbrev UncountableSeparatedLayer := @problem_2_3_108

theorem problem_2_3_109_hint {S : Set X} (large : ¬ S.Countable) {ε : ℝ}
    (separated : ∀ x ∈ S, ∀ y ∈ S, ε * discreteDistance x y ≤ dist x y)
    (family : Set (Set X)) (countable : family.Countable)
    (small : ∀ U ∈ family, ediam U < ENNReal.ofReal ε) : ¬ S ⊆ ⋃₀ family := by
  intro cover
  have thin (U) (member : U ∈ family) : (S ∩ U).Subsingleton := by
    rintro x ⟨first,left⟩ y ⟨second,right⟩
    by_contra different
    have gap := separated x first y second
    rw [discreteDistance, if_neg different, mul_one] at gap
    have close := (edist_le_ediam_of_mem left right).trans_lt (small U member)
    rw [edist_dist] at close
    exact not_lt.mpr (ENNReal.ofReal_le_ofReal gap) close
  apply large
  apply (countable.biUnion (fun U member => (thin U member).countable)).mono
  intro x inside
  obtain ⟨U,member,contains⟩ := cover inside
  exact mem_biUnion member ⟨inside,contains⟩
abbrev SeparatedSubsetResistsSmallCover := @problem_2_3_109_hint

theorem problem_2_3_109 :
    ∃ ε > (0 : ℝ), ∀ family : Set (Set X), family.Countable →
      (∀ U ∈ family, ediam U < ENNReal.ofReal ε) → ⋃₀ family ≠ univ := by
  obtain ⟨S,large,ε,positive,separated⟩ := problem_2_3_108 (X := X)
  refine ⟨ε,positive,fun family countable small cover => ?_⟩
  apply problem_2_3_109_hint large separated family countable small
  rw [cover]
  exact subset_univ _
abbrev NoCountableSmallDiameterCover := @problem_2_3_109

end

abbrev p037_l54 := (inferInstance : TopologicalSpace ℝ)
abbrev NaturalRealTopology := p037_l54
abbrev p037_l60 (n : ℕ+) := (inferInstance : TopologicalSpace (RealSpace n))
abbrev NaturalEuclideanTopology := p037_l60

theorem p037_l61 : (inferInstance : TopologicalSpace ℤ) = ⊥ ∧
    ∀ n : ℤ, ball n (1/2) = {n} := by
  refine ⟨DiscreteTopology.eq_bot,fun n => Subset.antisymm ?_
    (singleton_subset_iff.2 (mem_ball_self (by norm_num)))⟩
  intro m close
  by_contra different
  change m ≠ n at different
  change dist m n < 1/2 at close
  linarith [Int.pairwise_one_le_dist different]
abbrev IntegerEuclideanDiscrete := p037_l61

abbrev p038_l04 := (inferInstance : TopologicalSpace ℚ)
abbrev NaturalRationalTopology := p038_l04
abbrev p038_l04_irrational := (inferInstance : TopologicalSpace IrrationalNumbers)
abbrev NaturalIrrationalTopology := p038_l04_irrational

theorem p038_l06 (n : ℕ+) :
    (∀ x y : RealSpace n, dist x y = ‖x-y‖) ∧
    (∀ x y : ℤ, dist x y = |(x:ℝ)-y|) ∧ (∀ x y : ℚ, dist x y = |(x:ℝ)-y|) ∧
    (∀ x y : IrrationalNumbers, dist x y = |x.val-y.val|) :=
  ⟨EuclideanDistance,Int.dist_eq,Rat.dist_eq,fun _ _ => rfl⟩
abbrev NaturalDistanceFormulas := p038_l06

theorem example_2_4_1 :
    (∀ m n, reciprocalDistance m n = |reciprocal m - reciprocal n|) ∧
    DistanceTopology reciprocalDistance = ⊥ ∧ reciprocalDistance ≠ discreteDistance := by
  refine ⟨fun _ _ => Real.dist_eq _ _, reciprocalDiscrete, fun same => ?_⟩
  have impossible := congrFun (congrFun same 0) 1
  norm_num [reciprocalDistance,reciprocal,Real.dist_eq,discreteDistance] at impossible
abbrev ReciprocalSubspaceDiscrete := example_2_4_1

theorem p038_l14_counterexample : dist (0 : ℤ) 2 ≠ discreteDistance (0 : ℤ) 2 := by
  norm_num [Int.dist_eq,discreteDistance]
abbrev IntegerMetricNotUnitValued := p038_l14_counterexample

-- The topologies are compared, not the metrics because of Errata Wilansky-005.
theorem p038_l14_corrected : DistanceTopology (dist : ℤ → ℤ → ℝ) = DistanceTopology discreteDistance :=
  (p035_l32 (X := ℤ)).trans (IntegerEuclideanDiscrete.1.trans (discreteTopologyFormula ℤ).symm)
abbrev EquivalentIntegerDistances := p038_l14_corrected

theorem example_2_4_2 (z : ℂ) : ‖z‖ = Real.sqrt (z.re^2 + z.im^2) := by
  rw [Complex.norm_def,Complex.normSq_apply,pow_two,pow_two]
abbrev ComplexPlaneModulus := example_2_4_2

end Wilansky.TopologyForAnalysis.Chapter02
