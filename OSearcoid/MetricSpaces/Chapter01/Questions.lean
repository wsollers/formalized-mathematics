import OSearcoid.MetricSpaces.Chapter01.Conservation
import OSearcoid.MetricSpaces.Chapter01.PointFunctions
import OSearcoid.MetricSpaces.Chapter01.Padic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Support

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01
variable {X Y : Type*} {d e : X → X → ℝ}

theorem exercise_1_1 : IsMetric d ↔
    (∀ a b, d a b = 0 ↔ a = b) ∧ ∀ a b z, d a b ≤ d z a + d z b := by
  constructor
  · intro metric
    refine ⟨metric.zero, fun a b z => ?_⟩
    rw [metric.symm z a]
    exact metric.triangle _ _ _
  rintro ⟨separates, bound⟩
  have diagonal (a) := (separates a a).mpr rfl
  have symmetric (a b) : d a b = d b a := by
    linarith [bound a b b, bound b a a, diagonal a, diagonal b]
  refine ⟨fun a b => ?_, separates, symmetric, fun a b c => ?_⟩
  · linarith [bound b b a, diagonal b]
  rw [symmetric a b]
  exact bound a c b
abbrev TwoLawMetricTest := @exercise_1_1

theorem exercise_1_2 (metric : IsMetric d) (w x y z : X) :
    |d x y - d z w| ≤ d x z + d y w := by
  rw [abs_le]
  constructor <;> linarith [metric.triangle x z y, metric.triangle z w y,
    metric.triangle z x w, metric.triangle x y w, metric.symm y w, metric.symm x z]
abbrev FourPointBound := @exercise_1_2

theorem exercise_1_3 [Nonempty X] (diagonal : ∀ a, d a a = 0)
    (offDiagonal : ∀ a b, a ≠ b → d a b = 1) : IsMetric d := by
  have formula : d = discrete := by
    funext a b
    by_cases same : a = b
    · subst b; simp [discrete, diagonal]
    simp [discrete, same, offDiagonal a b same]
  rw [formula]
  exact example_1_1_7 _
abbrev DiscreteDistanceTest := @exercise_1_3

-- squareMetric uses induction on the finite set of coordinates in partialTriangle.
theorem exercise_1_4 (n : ℕ) :
    IsMetric (fun a b : Fin n → ℝ => √(∑ i, (b i - a i)^2)) := by
  change IsMetric (@euclideanDistance n)
  rw [realSquareFormula]
  exact squareMetric
abbrev EuclideanByCoordinateInduction := exercise_1_4

theorem exercise_1_5_sum (n : ℕ) :
    IsMetric (fun a b : Fin n → ℝ => ∑ i, |a i - b i|) := (example_1_1_13 n).1
abbrev TaxicabMetricProof := exercise_1_5_sum

theorem exercise_1_5_max (n : ℕ) [NeZero n] :
    IsMetric (dist : (Fin n → ℝ) → _ → ℝ) ∧
    ∀ a b : Fin n → ℝ, IsGreatest (Set.range fun i => |a i - b i|) (dist a b) :=
  ⟨metricDist _, (example_1_1_14 n).2.1⟩
abbrev MaximumMetricProof := @exercise_1_5_max

theorem exercise_1_6_a :
    ∃ d e : ℝ → ℝ → ℝ, IsMetric d ∧ IsMetric e ∧ ¬ IsMetric (fun a b => min (d a b) (e a b)) := by
  let swap := Equiv.swap (1 : ℝ) 2
  refine ⟨_, _, example_1_1_3.1, (example_1_1_11 swap).mpr swap.injective, ?_⟩
  intro metric
  have impossible := metric.triangle 0 1 3
  norm_num [swap, Equiv.swap_apply_def, min_def, abs_of_neg, abs_of_nonneg] at impossible
abbrev MinimumMetricCounterexample := exercise_1_6_a

theorem exercise_1_6_b (metric : IsMetric d) (dominated : ∀ a b, d a b ≤ e a b) :
    IsMetric (fun a b => min (d a b) (e a b)) := by
  have formula : (fun a b => min (d a b) (e a b)) = d :=
    funext fun a => funext fun b => min_eq_left (dominated a b)
  rw [formula]
  exact metric
abbrev MinimumOfOrderedMetrics := @exercise_1_6_b

def difference [DecidableEq X] (a b : Finset X) := (a \ b) ∪ (b \ a)

theorem exercise_1_8 (X : Type*) [DecidableEq X] :
    IsMetric (fun a b : Finset X => ((difference a b).card : ℝ)) := by
  constructor
  · intro a b; positivity
  · intro a b
    rw [Nat.cast_eq_zero, Finset.card_eq_zero]
    constructor
    · intro empty
      ext x
      have absent : x ∉ difference a b := by simp [empty]
      simp only [difference, Finset.mem_union, Finset.mem_sdiff] at absent
      tauto
    rintro rfl; simp [difference]
  · intro a b; rw [difference, difference, Finset.union_comm]
  intro a b c
  have inclusion : difference a c ⊆ difference a b ∪ difference b c := by
    intro x member
    simp only [difference, Finset.mem_union, Finset.mem_sdiff] at member ⊢
    tauto
  exact_mod_cast (Finset.card_le_card inclusion).trans (Finset.card_union_le _ _)
abbrev FiniteSetDifferenceMetric := @exercise_1_8

def exercise_1_9_definition (d : X → X → ℝ) :=
  IsMetric d ∧ ∀ a b c, d a c ≤ max (d a b) (d b c)
abbrev Ultrametric {X : Type*} := @exercise_1_9_definition X

theorem exercise_1_9 (p : ℕ) [Fact p.Prime] :
    Ultrametric (fun x y => primeLength p (x - y)) := example_1_1_16 p
abbrev PrimeUltrametricExample := @exercise_1_9

theorem p038_l42 : Function.Injective (fun p : Polynomial ℝ => fun x => p.eval x) ∧
    ∀ p : Polynomial ℝ, p = ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
  ⟨fun _ _ equal => Polynomial.funext (congrFun equal), fun p => p.as_sum_support_C_mul_X_pow⟩
abbrev PolynomialFunctionRepresentation := p038_l42

theorem exercise_1_10_a (p q : Polynomial ℝ) :
    BddAbove (Set.range fun i => |p.coeff i - q.coeff i|) := by
  have finite := ((p - q).finite_range_coeff.image (fun r : ℝ => |r|))
  rw [← Set.range_comp] at finite
  simpa [Function.comp_def, Polynomial.coeff_sub] using finite.bddAbove
abbrev CoefficientSupremumFinite := exercise_1_10_a

theorem exercise_1_10_b :
    IsMetric (fun p q : Polynomial ℝ => ⨆ i, |p.coeff i - q.coeff i|) :=
  uniformMetric (fun p : Polynomial ℝ => p.coeff)
    (fun _ _ same => Polynomial.ext (congrFun same)) exercise_1_10_a
abbrev PolynomialCoefficientMetric := exercise_1_10_b

theorem exercise_1_11 (metric : IsMetric d) :
    IsMetric (fun a b => d a b / (1 + d a b)) := (p023_l22 metric).1
abbrev CompressedMetricProof := @exercise_1_11

theorem exercise_1_12 (metric : IsMetric d) (f : Y → X) (injective : Function.Injective f) :
    IsMetric (fun a b => d (f a) (f b)) := pullMetric metric f injective
abbrev InducedMetricProof := @exercise_1_12

theorem exercise_1_14 : IsMetric inverseDistance ∧
    (∀ m n : ℕ+, inverseDistance (some m) (some n) =
      |((m : ℕ) : ℝ)⁻¹ - ((n : ℕ) : ℝ)⁻¹|) ∧
    inverseDistance none none = 0 ∧
    ∀ n : ℕ+, inverseDistance (some n) none = ((n : ℕ) : ℝ)⁻¹ ∧
      inverseDistance none (some n) = ((n : ℕ) : ℝ)⁻¹ :=
  ⟨example_1_1_12.2.1, fun _ _ => rfl, example_1_1_12.2.2⟩
abbrev ReciprocalExtensionProof := exercise_1_14

def bend (x : ℝ) := if x < 0 then x else x^2

theorem p296_l08 : Function.Injective bend := by
  intro a b equality
  unfold bend at equality
  split_ifs at equality
  · exact equality
  · nlinarith [sq_nonneg b]
  · nlinarith [sq_nonneg a]
  have roots := congrArg Real.sqrt equality
  rwa [Real.sqrt_sq (show 0 ≤ a by linarith), Real.sqrt_sq (show 0 ≤ b by linarith)] at roots
abbrev HalfSquareInjection := p296_l08

theorem exercise_1_15 : IsMetric (fun a b : ℝ =>
    if a < 0 then if b < 0 then |b - a| else b^2 - a
    else if b < 0 then a^2 - b else |b^2 - a^2|) := by
  have formula (a b : ℝ) : (if a < 0 then if b < 0 then |b - a| else b^2 - a
      else if b < 0 then a^2 - b else |b^2 - a^2|) = |bend a - bend b| := by
    unfold bend
    split_ifs
    · exact abs_sub_comm _ _
    · rw [abs_of_neg (by nlinarith [sq_nonneg b] : a - b^2 < 0)]; ring
    · rw [abs_of_nonneg (by nlinarith [sq_nonneg a] : 0 ≤ a^2 - b)]
    exact abs_sub_comm _ _
  have distanceFormula : (fun a b : ℝ => if a < 0 then if b < 0 then |b - a| else b^2 - a
      else if b < 0 then a^2 - b else |b^2 - a^2|) = (fun a b => |bend a - bend b|) :=
    funext fun a => funext (formula a)
  rw [distanceFormula]
  exact (example_1_1_11 bend).mpr p296_l08
abbrev MixedLinearQuadraticDistance := exercise_1_15

theorem exercise_1_16 (metric : IsMetric d) (f : X → ℝ) :
    IsMetric (fun x y => d x y + |f x - f y|) := augment metric f
abbrev MetricPlusObservation := @exercise_1_16

theorem exercise_1_22 :
    ∃ f : ℝ → ℝ, Function.Bijective f ∧ (∀ x, ‖f x‖ = ‖x‖) ∧ ¬ Isometry f := by
  refine ⟨Equiv.swap 1 (-1), (Equiv.swap (1 : ℝ) (-1)).bijective, ?_, ?_⟩
  · intro x
    by_cases first : x = 1
    · subst x; simp
    by_cases second : x = -1
    · subst x; simp
    simp [Equiv.swap_apply_def, first, second]
  intro preserves
  have impossible := preserves.dist_eq 1 2
  norm_num [Equiv.swap_apply_def, Real.dist_eq] at impossible
abbrev NormPreservingNonIsometry := exercise_1_22

theorem p296_l28 {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (f : V → W) (preserves : ∀ x, ‖f x‖ = ‖x‖) (differences : ∀ x y, f (x - y) = f x - f y) :
    Isometry f := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm, ← differences, preserves, dist_eq_norm]
abbrev SubtractiveNormPreserver := @p296_l28

end OSearcoid.MetricSpaces.Chapter01
