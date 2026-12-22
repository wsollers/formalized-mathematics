import OSearcoid.MetricSpaces.Chapter01.Metrics
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01
open InnerProductGeometry

theorem example_1_1_8 :
    (∀ a b : Euclidean 2, dist a b = √((b 0 - a 0)^2 + (b 1 - a 1)^2)) ∧
    (∀ a b : Euclidean 3, dist a b =
      √((a 0 - b 0)^2 + (a 1 - b 1)^2 + (a 2 - b 2)^2)) := by
  constructor
  · intro a b
    rw [dist_comm]
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, sq_abs]
  intro a b
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, sq_abs, add_assoc]
abbrev PlaneAndSpaceDiagonals := example_1_1_8

theorem p023_l48 (a b : Euclidean 3) :
    let base := √((a 0 - b 0)^2 + (a 1 - b 1)^2)
    dist a b = √(base^2 + (a 2 - b 2)^2) := by
  dsimp only
  rw [Real.sq_sqrt (by positivity), example_1_1_8.2]
abbrev SuccessiveRightTriangles := p023_l48

abbrev Shell (n : ℕ) (radius : ℝ) := {x : Euclidean n // ‖x‖ = radius}

theorem example_1_1_9 {n : ℕ} {radius : ℝ} (positive : 0 < radius) :
    IsMetric (fun a b : Shell n radius => radius * angle a.val b.val) := by
  have nonzero (a : Shell n radius) : a.val ≠ 0 :=
    norm_ne_zero_iff.mp (a.property.trans_ne positive.ne')
  apply scaleMetric _ positive
  refine ⟨fun _ _ => angle_nonneg _ _, ?_, fun _ _ => angle_comm _ _,
    fun _ _ _ => angle_le_angle_add_angle _ _ _⟩
  intro a b
  constructor
  · intro aligned
    obtain ⟨_, factor, factorPos, scaled⟩ := angle_eq_zero_iff.mp aligned
    have lengths := congrArg norm scaled
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos factorPos, a.property, b.property] at lengths
    have unit : factor = 1 := mul_right_cancel₀ positive.ne' (by simpa using lengths.symm)
    exact Subtype.ext (by rw [scaled, unit, one_smul])
  rintro rfl
  exact angle_self (nonzero a)
abbrev MinorArcMetric := @example_1_1_9

theorem p024_l07 {radius : ℝ} (positive : 0 < radius) (a b : Shell 3 radius)
    (different : a ≠ b) (notOpposite : -a.val ≠ b.val) :
    ∃! plane : Submodule ℝ (Euclidean 3),
      Module.finrank ℝ plane = 2 ∧ a.val ∈ plane ∧ b.val ∈ plane := by
  have nonzero := norm_ne_zero_iff.mp (a.property.trans_ne positive.ne')
  have independent : LinearIndependent ℝ ![a.val, b.val] := by
    apply (LinearIndependent.pair_iff' nonzero).mpr
    intro factor scaled
    have lengths := congrArg norm scaled
    rw [norm_smul, Real.norm_eq_abs, a.property, b.property] at lengths
    have magnitude : |factor| = 1 := mul_right_cancel₀ positive.ne' (by simpa using lengths)
    rcases le_total 0 factor with nonneg | nonpos
    · rw [abs_of_nonneg nonneg] at magnitude
      exact different (Subtype.ext (by simpa [magnitude] using scaled))
    rw [abs_of_nonpos nonpos] at magnitude
    exact notOpposite (by simpa [show factor = -1 by linarith] using scaled)
  let plane := Submodule.span ℝ (Set.range ![a.val, b.val])
  have dimension : Module.finrank ℝ plane = 2 := by
    simpa [plane] using finrank_span_eq_card independent
  refine ⟨plane, ⟨dimension, Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩⟩, ?_⟩
  rintro other ⟨rank, first, second⟩
  refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) (dimension.trans rank.symm)).symm
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact first
  · exact second
abbrev UniqueGreatCirclePlane := @p024_l07

def euclideanDistance {n : ℕ} (a b : Fin n → ℝ) := √(∑ i, (b i - a i)^2)

theorem example_1_1_10 (n : ℕ) : IsMetric (@euclideanDistance n) := by
  have formula : @euclideanDistance n =
      fun a b => dist (WithLp.toLp 2 a : Euclidean n) (WithLp.toLp 2 b) := by
    funext a b
    rw [dist_comm, EuclideanSpace.dist_eq]
    simp [euclideanDistance, Real.dist_eq, sq_abs]
  rw [formula]
  exact pullMetric (metricDist _) _ (fun _ _ equality => congrArg WithLp.ofLp equality)
abbrev EuclideanMetric := example_1_1_10

theorem example_1_1_11 {X : Type*} (f : X → ℝ) :
    IsMetric (fun a b => |f a - f b|) ↔ Function.Injective f := by
  refine ⟨fun metric a b equality => (metric.zero a b).mp ?_, pullMetric example_1_1_3.1 f⟩
  simp [equality]
abbrev RealPullbackCriterion := @example_1_1_11

theorem p024_l30 : IsMetric (fun a b => |Real.exp a - Real.exp b|) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b - a < Real.exp b - Real.exp a) ∧
    (∀ a b : ℝ, a < b → b ≤ 0 → Real.exp b - Real.exp a < b - a) ∧
    ∀ a b : ℝ, a < 0 → b < 0 → |Real.exp a - Real.exp b| < 1 := by
  refine ⟨(example_1_1_11 _).mpr Real.exp_injective, ?_, ?_, ?_⟩
  · intro a b nonneg order
    have growth := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (sub_ne_zero.mpr order.ne'))
      (Real.exp_pos a)
    rw [Real.exp_sub, div_mul_cancel₀ _ (Real.exp_pos a).ne'] at growth
    nlinarith [mul_nonneg (sub_nonneg.mpr order.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr nonneg))]
  · intro a b order nonpos
    have growth := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (sub_ne_zero.mpr order.ne))
      (Real.exp_pos b)
    rw [Real.exp_sub, div_mul_cancel₀ _ (Real.exp_pos b).ne'] at growth
    nlinarith [mul_nonneg (sub_nonneg.mpr order.le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr nonpos))]
  intro a b left right
  rw [abs_lt]
  constructor <;> linarith [Real.exp_pos a, Real.exp_pos b, Real.exp_lt_one_iff.mpr left,
    Real.exp_lt_one_iff.mpr right]
abbrev ExponentialExpansionAndContraction := p024_l30

abbrev CountingWithInfinity := Option ℕ+

def inverseCoordinate : CountingWithInfinity → ℝ
  | none => 0
  | some n => ((n : ℕ) : ℝ)⁻¹

def inverseDistance (a b : CountingWithInfinity) := |inverseCoordinate a - inverseCoordinate b|

theorem example_1_1_12 :
    IsMetric (fun a b : Set.Ioi (0 : ℝ) => |a.val⁻¹ - b.val⁻¹|) ∧
    IsMetric inverseDistance ∧ inverseDistance none none = 0 ∧
    ∀ n : ℕ+, inverseDistance (some n) none = ((n : ℕ) : ℝ)⁻¹ ∧
      inverseDistance none (some n) = ((n : ℕ) : ℝ)⁻¹ := by
  have positive (n : ℕ+) : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.property
  have injective : Function.Injective inverseCoordinate := by
    rintro (_ | a) (_ | b) equality
    · rfl
    · exact False.elim ((inv_pos.mpr (positive b)).ne equality)
    · exact False.elim ((inv_pos.mpr (positive a)).ne' equality)
    · apply congrArg some
      change ((a : ℕ) : ℝ)⁻¹ = ((b : ℕ) : ℝ)⁻¹ at equality
      exact PNat.coe_injective (Nat.cast_injective (inv_injective equality))
  refine ⟨pullMetric example_1_1_3.1 (fun a : Set.Ioi (0 : ℝ) => a.val⁻¹)
      (inv_injective.comp Subtype.val_injective), (example_1_1_11 _).mpr injective,
      by simp [inverseDistance], ?_⟩
  intro n
  simp [inverseDistance, inverseCoordinate, abs_of_pos (inv_pos.mpr (positive n))]
abbrev ReciprocalMetrics := example_1_1_12

end OSearcoid.MetricSpaces.Chapter01
