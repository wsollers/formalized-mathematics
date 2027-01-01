import OSearcoid.MetricSpaces.Chapter01.ProductDistances
import OSearcoid.MetricSpaces.Chapter01.Padic
import Mathlib.Analysis.Normed.Field.Lemmas

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

structure definition_1_7_1 (𝕜 : Type*) [NormedField 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (length : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ length x
  zero : ∀ x, length x = 0 ↔ x = 0
  homogeneous : ∀ (c : 𝕜) x, length (c • x) = ‖c‖ * length x
  triangle : ∀ x y, length (x + y) ≤ length x + length y
abbrev IsNorm (𝕜 : Type*) [NormedField 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V] := @definition_1_7_1 𝕜 _ V _ _

theorem standardNorm (𝕜 V : Type*) [NormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] :
    IsNorm 𝕜 (fun x : V => ‖x‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero, norm_smul, norm_add_le⟩

section Explicit
variable {𝕜 : Type*} [NormedField 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {length : V → ℝ}

theorem p035_l28 (laws : IsNorm 𝕜 length) (W : Submodule 𝕜 V) :
    IsNorm 𝕜 (fun x : W => length x.val) :=
  ⟨fun x => laws.nonneg _, fun x => (laws.zero _).trans
    ⟨fun zero => Subtype.ext zero, fun equal => congrArg Subtype.val equal⟩,
    fun c x => laws.homogeneous c x.val, fun x y => laws.triangle x.val y.val⟩
abbrev RestrictNorm := @p035_l28

theorem theorem_1_7_2 (laws : IsNorm 𝕜 length) :
    IsMetric (fun a b => length (a - b)) := by
  refine ⟨fun _ _ => laws.nonneg _, fun _ _ => (laws.zero _).trans sub_eq_zero, ?_, ?_⟩
  · intro a b
    simpa using laws.homogeneous (-1 : 𝕜) (b - a)
  intro a b c
  simpa using laws.triangle (a - b) (b - c)
abbrev NormInducesMetric := @theorem_1_7_2

def definition_1_7_3 (length : V → ℝ) (a b : V) := length (a - b)
abbrev NormDistance := @definition_1_7_3

theorem example_1_7_8 {d : V → V → ℝ} (metric : IsMetric d)
    (translation : ∀ a b, d (b - a) 0 = d a b)
    (scaling : ∀ (c : 𝕜) x, d (c • x) 0 = ‖c‖ * d x 0) :
    IsNorm 𝕜 (fun x => d x 0) ∧ definition_1_7_3 (fun x => d x 0) = d := by
  refine ⟨⟨fun x => metric.nonneg _ _, fun x => metric.zero _ _, scaling, ?_⟩, ?_⟩
  · intro x y
    have shift := translation y (x + y)
    rw [add_sub_cancel_right, metric.symm y (x + y)] at shift
    exact (metric.triangle (x + y) y 0).trans_eq (congrArg (· + d y 0) shift.symm)
  funext a b
  exact (translation b a).trans (metric.symm b a)
abbrev RecoverNormFromMetric := @example_1_7_8

end Explicit

theorem example_1_7_4 (n : ℕ) :
    IsNorm ℝ (fun x : ℝ => |x|) ∧ IsNorm ℂ (fun x : ℂ => ‖x‖) ∧
    IsNorm ℝ (fun x : Euclidean n => √(∑ i, (x i)^2)) ∧
    ∀ x : Euclidean n, ‖x‖ = √(∑ i, (x i)^2) := by
  have formula : (fun x : Euclidean n => √(∑ i, (x i)^2)) = fun x => ‖x‖ := by
    funext x
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨standardNorm ℝ ℝ, standardNorm ℂ ℂ, formula.symm ▸ standardNorm ℝ (Euclidean n),
    fun x => (congrFun formula x).symm⟩
abbrev EuclideanNorms := example_1_7_4

theorem p036_l23 (n : ℕ) (p : ℝ) (lower : 1 ≤ p) :
    IsNorm ℝ (fun x : Fin n → ℝ => (∑ i, |x i| ^ p) ^ (1 / p)) := by
  let q := ENNReal.ofReal p
  letI : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal lower⟩
  have realQ : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  let embed := (WithLp.equiv q (Fin n → ℝ)).symm
  have formula : (fun x : Fin n → ℝ => (∑ i, |x i| ^ p) ^ (1 / p)) =
      fun x => ‖embed x‖ := by
    funext x
    rw [PiLp.norm_eq_sum (show 0 < q.toReal by linarith), realQ]
    rfl
  rw [formula]
  refine ⟨fun _ => norm_nonneg _, ?_, fun c x => norm_smul c (embed x),
    fun x y => norm_add_le (embed x) (embed y)⟩
  intro x
  exact norm_eq_zero.trans ⟨fun zero => embed.injective (show embed x = embed 0 from zero),
    fun equal => by subst x; rfl⟩
abbrev FinitePowerNorms := p036_l23

def sumNorm {n : ℕ} (x : Fin n → ℝ) := ∑ i, |x i|

theorem exercise_1_24_sum (n : ℕ) : IsNorm ℝ (@sumNorm n) := by
  constructor
  · intro x; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro x
    constructor
    · intro zero
      funext i
      apply abs_eq_zero.mp
      exact le_antisymm ((Finset.single_le_sum (f := fun j => |x j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans_eq zero) (abs_nonneg _)
    rintro rfl; simp [sumNorm]
  · intro c x; simp [sumNorm, Finset.mul_sum, abs_mul, Real.norm_eq_abs]
  intro x y
  unfold sumNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)
abbrev SumNormTriangleAndLaws := exercise_1_24_sum

theorem example_1_7_5 (n : ℕ) : IsNorm ℝ (@sumNorm n) ∧
    definition_1_7_3 (@sumNorm n) = sumDistance ∧
    ∀ x : Fin n → ℝ, sumNorm x = (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
  ⟨exercise_1_24_sum n, rfl, fun x => by simp [sumNorm]⟩
abbrev SumNormAndTaxicab := example_1_7_5

theorem exercise_1_24_max (n : ℕ) [NeZero n] :
    IsNorm ℝ (fun x : Fin n → ℝ => ‖x‖) ∧
    (∀ x : Fin n → ℝ, IsGreatest (Set.range fun i => |x i|) ‖x‖) ∧
    ∀ x y : Fin n → ℝ, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  refine ⟨standardNorm ℝ _, ?_, ?_⟩
  · intro x
    simpa [dist_zero_right, Real.norm_eq_abs] using maxMetric x 0
  intro x y
  apply (pi_norm_le_iff_of_nonempty (x + y)).mpr
  intro i
  exact (norm_add_le (x i) (y i)).trans (add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm y i))
abbrev MaxNormTriangleAndLaws := @exercise_1_24_max

theorem example_1_7_6 (n : ℕ) :
    definition_1_7_3 (@sumNorm n) = sumDistance ∧
    definition_1_7_3 (fun x : Fin n → ℝ => √(∑ i, (x i)^2)) = squareDistance ∧
    definition_1_7_3 (fun x : Fin n → ℝ => ‖x‖) = dist := by
  refine ⟨rfl, ?_, funext fun x => funext fun y => (dist_eq_norm x y).symm⟩
  funext x y; simp [definition_1_7_3, squareDistance, Real.dist_eq, sq_abs]
abbrev ThreeNormMetrics := example_1_7_6

-- Each norm uses its own absolute value on the scalars because of Errata OSearcoid-001.
theorem example_1_7_7 (p : ℕ) [Fact p.Prime] :
    IsNorm ℚ (fun x : ℚ => ‖x‖) ∧ (∀ x : ℚ, ‖(x : ℝ)‖ = ‖x‖) ∧
    (∀ x, 0 ≤ primeLength p x) ∧ (∀ x, primeLength p x = 0 ↔ x = 0) ∧
    (∀ c x : ℚ, primeLength p (c • x) = primeLength p c * primeLength p x) ∧
    ∀ x y, primeLength p (x + y) ≤ primeLength p x + primeLength p y := by
  obtain ⟨nonnegative, separates, multiplicative, strong⟩ := primeLengthLaws p
  exact ⟨standardNorm ℚ ℚ, Rat.norm_cast_real, nonnegative, separates, multiplicative,
    fun x y => (strong x y).trans (max_le_add_of_nonneg (nonnegative x) (nonnegative y))⟩
abbrev RationalNormsWithMatchingScalar := @example_1_7_7

theorem p036_l46_counterexample : ¬ IsNorm ℚ (primeLength 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro laws
  have scale := laws.homogeneous 2 1
  have two : padicNorm 2 2 = (2 : ℚ)⁻¹ := by
    simpa using padicNorm.padicNorm_p (show 1 < 2 by decide)
  have ordinary : ‖(2 : ℚ)‖ = 2 := by rw [← Rat.norm_cast_real]; norm_num
  rw [smul_eq_mul, mul_one, ordinary] at scale
  unfold primeLength at scale
  rw [two, padicNorm.one] at scale
  norm_num at scale
abbrev OrdinaryScalarHomogeneityFails := p036_l46_counterexample

theorem example_1_7_9 {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {length : V → ℝ} (laws : IsNorm 𝕜 length) (v : V) (nonzero : v ≠ 0) :
    length ((2 : 𝕜) • v) = 2 * length v ∧ definition_1_7_3 length ≠ discrete := by
  have doubled := laws.homogeneous (2 : 𝕜) v
  rw [RCLike.norm_two] at doubled
  refine ⟨doubled, ?_⟩
  intro equality
  have first := congrFun (congrFun equality v) 0
  have second := congrFun (congrFun equality ((2 : 𝕜) • v)) 0
  simp [definition_1_7_3, discrete, nonzero] at first
  simp only [definition_1_7_3, discrete, sub_zero, doubled, first] at second
  split at second <;> norm_num at second
abbrev DiscreteCannotComeFromNorm := @example_1_7_9

end OSearcoid.MetricSpaces.Chapter01
