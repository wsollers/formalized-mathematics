import OSearcoid.MetricSpaces.Chapter01.Geometry
import Mathlib.Topology.MetricSpace.Pseudo.Pi

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

def sumDistance [Fintype ι] (a b : ∀ i, X i) := ∑ i, dist (a i) (b i)
def squareDistance [Fintype ι] (a b : ∀ i, X i) := √(∑ i, dist (a i) (b i)^2)

theorem sumMetric [Fintype ι] : IsMetric (sumDistance : (∀ i, X i) → _ → ℝ) := by
  constructor
  · intro a b; exact Finset.sum_nonneg fun _ _ => dist_nonneg
  · intro a b
    constructor
    · intro zero
      apply funext
      intro i
      apply dist_eq_zero.mp
      exact le_antisymm ((Finset.single_le_sum
        (f := fun j => dist (a j) (b j)) (fun _ _ => dist_nonneg) (Finset.mem_univ i)).trans_eq zero)
        dist_nonneg
    rintro rfl; simp [sumDistance]
  · intro a b; exact Finset.sum_congr rfl fun _ _ => dist_comm _ _
  intro a b c
  unfold sumDistance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => dist_triangle _ _ _

theorem maxMetric [Fintype ι] [Nonempty ι] (a b : ∀ i, X i) :
    IsGreatest (Set.range fun i => dist (a i) (b i)) (dist a b) := by
  obtain ⟨index, _, largest⟩ := Finset.exists_max_image Finset.univ
    (fun i => dist (a i) (b i)) Finset.univ_nonempty
  refine ⟨⟨index, le_antisymm (dist_le_pi_dist a b index) ?_⟩, ?_⟩
  · exact dist_pi_le_iff'.mpr fun i => largest i (Finset.mem_univ i)
  rintro _ ⟨i, rfl⟩
  exact dist_le_pi_dist a b i

theorem example_1_1_13 (n : ℕ) :
    IsMetric (fun a b : Fin n → ℝ => ∑ i, |a i - b i|) ∧
    ∀ a b : Fin 2 → ℝ, sumDistance a b = |b 0 - a 0| + |b 1 - a 1| := by
  refine ⟨sumMetric (X := fun _ : Fin n => ℝ), ?_⟩
  intro a b
  rw [(sumMetric (X := fun _ : Fin 2 => ℝ)).symm a b]
  simp [sumDistance, Fin.sum_univ_succ, Real.dist_eq]
abbrev TaxicabDistances := example_1_1_13

theorem example_1_1_14 (n : ℕ) [NeZero n] :
    IsMetric (dist : (Fin n → ℝ) → _ → ℝ) ∧
    (∀ a b : Fin n → ℝ, IsGreatest (Set.range fun i => |a i - b i|) (dist a b)) ∧
    ∀ a b : Fin 2 → ℝ, dist a b = max |b 0 - a 0| |b 1 - a 1| := by
  refine ⟨metricDist _, fun a b => maxMetric a b, ?_⟩
  intro a b
  rw [dist_comm]
  apply le_antisymm
  · apply dist_pi_le_iff'.mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact max_le (dist_le_pi_dist b a 0) (dist_le_pi_dist b a 1)
abbrev MaximumCoordinateDistance := example_1_1_14

theorem augment {A : Type*} {d : A → A → ℝ} (metric : IsMetric d) (f : A → ℝ) :
    IsMetric (fun x y => d x y + |f x - f y|) := by
  refine ⟨fun x y => add_nonneg (metric.nonneg x y) (abs_nonneg _), ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro zero
      exact (metric.zero x y).mp (by linarith [metric.nonneg x y, abs_nonneg (f x - f y)])
    rintro rfl; simp [(metric.zero x x).mpr rfl]
  · intro x y; rw [metric.symm x y, abs_sub_comm]
  intro x y z
  linarith [metric.triangle x y z, abs_sub_le (f x) (f y) (f z)]

open scoped Classical in
def originFee (a : Fin 2 → ℝ) : ℝ := if a = 0 then 1 else 0
def chargedDistance (a b : Fin 2 → ℝ) := euclideanDistance a b + |originFee a - originFee b|

theorem example_1_1_15 : IsMetric chargedDistance ∧
    ∀ a b, chargedDistance a b =
      if a = b then 0 else if a = 0 ∨ b = 0 then 1 + euclideanDistance a b
        else euclideanDistance a b := by
  classical
  refine ⟨augment (example_1_1_10 2) originFee, ?_⟩
  intro a b
  by_cases equal : a = b
  · subst b
    simp [chargedDistance, ((example_1_1_10 2).zero a a).mpr rfl]
  rw [if_neg equal]
  by_cases left : a = 0
  · have right : b ≠ 0 := fun hb => equal (left.trans hb.symm)
    simp [chargedDistance, originFee, left, right, add_comm]
  by_cases right : b = 0 <;> simp [chargedDistance, originFee, left, right, add_comm]
abbrev OriginSurcharge := example_1_1_15

theorem p295_l08 (u v w z : ℝ) :
    (u*v + w*z)^2 ≤ (u^2 + w^2)*(v^2 + z^2) ∧
    (u+v)^2 + (w+z)^2 ≤ (√(u^2 + w^2) + √(v^2 + z^2))^2 := by
  have cross : (u*v + w*z)^2 ≤ (u^2 + w^2)*(v^2 + z^2) := by
    nlinarith [sq_nonneg (w*v - u*z)]
  have bound := Real.sqrt_le_sqrt cross
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at bound
  refine ⟨cross, ?_⟩
  nlinarith [Real.sq_sqrt (show 0 ≤ u^2 + w^2 by positivity),
    Real.sq_sqrt (show 0 ≤ v^2 + z^2 by positivity), le_abs_self (u*v + w*z)]
abbrev TwoCoordinateSquareBound := p295_l08

private theorem partialTriangle (a b c : ∀ i, X i) (indices : Finset ι) :
    √(∑ i ∈ indices, dist (a i) (c i)^2) ≤
      √(∑ i ∈ indices, dist (a i) (b i)^2) + √(∑ i ∈ indices, dist (b i) (c i)^2) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert j rest fresh previous =>
    simp only [Finset.sum_insert fresh]
    have bound := (p295_l08 (dist (a j) (b j)) (dist (b j) (c j))
      (√(∑ i ∈ rest, dist (a i) (b i)^2)) (√(∑ i ∈ rest, dist (b i) (c i)^2))).2
    have previousSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) previous 2
    rw [Real.sq_sqrt (by positivity)] at previousSq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at bound
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, le_trans (add_le_add
      (pow_le_pow_left₀ dist_nonneg (dist_triangle (a j) (b j) (c j)) 2) previousSq) bound⟩)

theorem coordinateBounds [Fintype ι] (a b : ∀ i, X i) :
    dist a b ≤ squareDistance a b ∧ squareDistance a b ≤ sumDistance a b := by
  constructor
  · apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro i
    exact (Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => dist (a j) (b j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  unfold squareDistance sumDistance
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun _ _ => dist_nonneg, ?_⟩
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => dist (a j) (b j))
    (fun _ _ => dist_nonneg) (Finset.mem_univ i)) dist_nonneg

theorem squareMetric [Fintype ι] : IsMetric (squareDistance : (∀ i, X i) → _ → ℝ) := by
  refine ⟨fun _ _ => Real.sqrt_nonneg _, ?_, ?_, fun a b c => partialTriangle a b c .univ⟩
  · intro a b
    constructor
    · intro zero
      exact dist_eq_zero.mp (le_antisymm ((coordinateBounds a b).1.trans_eq zero) dist_nonneg)
    rintro rfl; simp [squareDistance]
  intro a b
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (dist_comm (a i) (b i)))

theorem realSquareFormula (n : ℕ) :
    @euclideanDistance n = fun a b : Fin n → ℝ => squareDistance a b := by
  funext a b
  rw [(squareMetric (X := fun _ : Fin n => ℝ)).symm a b]
  simp [squareDistance, euclideanDistance, Real.dist_eq, sq_abs]

end OSearcoid.MetricSpaces.Chapter01
