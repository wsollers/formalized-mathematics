import Vasudeva.MetricSpaces.Chapter01.Metrics
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Real Set

def extendEnds (radius : ℝ) (f : ℝ → ℝ) : EReal → ℝ
  | ⊥ => -radius
  | ⊤ => radius
  | (x : ℝ) => f x

lemma extendEnds_injective {radius : ℝ} {f : ℝ → ℝ} (positive : 0 < radius)
    (inside : ∀ x, f x ∈ Ioo (-radius) radius) (injective : Function.Injective f) :
    Function.Injective (extendEnds radius f) := by
  have separated : -radius < radius := neg_lt_self positive
  intro x y
  induction x using EReal.rec <;> induction y using EReal.rec <;> intro equal
  · rfl
  · rename_i y
    exact ((inside y).1.ne equal).elim
  · exact (separated.ne equal).elim
  · rename_i x
    exact ((inside x).1.ne' equal).elim
  · rename_i x y
    change f x = f y at equal
    exact EReal.coe_eq_coe_iff.mpr (injective equal)
  · rename_i x
    exact ((inside x).2.ne equal).elim
  · exact (separated.ne' equal).elim
  · rename_i y
    exact ((inside y).2.ne' equal).elim
  · rfl

def signedCompression (x : ℝ) := x / (1 + |x|)

lemma signedInside (x : ℝ) : signedCompression x ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, signedCompression, abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

lemma signedInjective : Function.Injective signedCompression := by
  apply Function.LeftInverse.injective (g := fun t : ℝ => t / (1 - |t|))
  intro x
  change signedCompression x / (1 - |signedCompression x|) = x
  rw [div_eq_iff (sub_pos.mpr (abs_lt.mpr (signedInside x))).ne', signedCompression,
    abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]
  field_simp
  ring

theorem example_1_2_2_xi :
    let coordinate := extendEnds 1 signedCompression
    Function.Injective coordinate ∧ (∀ x, coordinate x ∈ Icc (-1 : ℝ) 1) ∧
      definition_1_2_1 (fun x y => |coordinate x - coordinate y|) := by
  have inj := extendEnds_injective zero_lt_one signedInside signedInjective
  refine ⟨inj, ?_, ?_⟩
  · intro x
    induction x using EReal.rec with
    | bot => exact left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)
    | top => exact right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)
    | coe x => exact Ioo_subset_Icc_self (signedInside x)
  · simpa only [Real.dist_eq] using pullMetric inj
abbrev CompactifiedRealMetric := example_1_2_2_xi

theorem example_1_2_2_xii :
    let coordinate := extendEnds (π/2) arctan
    Function.Injective coordinate ∧ definition_1_2_1 (fun x y => |coordinate x - coordinate y|) := by
  have inj := extendEnds_injective (half_pos pi_pos)
    (fun x => ⟨neg_pi_div_two_lt_arctan x, arctan_lt_pi_div_two x⟩) arctan_injective
  exact ⟨inj, by simpa only [Real.dist_eq] using pullMetric inj⟩
abbrev ExtendedAngleMetric := example_1_2_2_xii

variable {X : Type*}

theorem example_1_2_2_xiv (X : Type*) [MetricSpace X] [Nonempty X] :
    definition_1_2_1 (fun x y : X => min 1 (dist x y)) := by
  refine ⟨inferInstance, fun _ _ => le_min zero_le_one dist_nonneg, ?_, ?_, ?_⟩
  · intro x y
    by_cases equal : x = y
    · simp [equal]
    exact iff_of_false (lt_min zero_lt_one (dist_pos.mpr equal)).ne' equal
  · intro x y; rw [dist_comm]
  · intro x y z
    have first := dist_nonneg (x := x) (y := y)
    have second := dist_nonneg (x := y) (y := z)
    have triangle := dist_triangle x y z
    have small := min_le_left (1 : ℝ) (dist x z)
    have original := min_le_right (1 : ℝ) (dist x z)
    rw [min_def 1 (dist x y), min_def 1 (dist y z)]
    split_ifs <;> linarith
abbrev UnitTruncation := @example_1_2_2_xiv

lemma compress_lt_one {t : ℝ} (nonnegative : 0 ≤ t) : compress t < 1 :=
  (div_lt_iff₀ (by positivity : 0 < 1 + t)).mpr (by linarith)

theorem proposition_1_2_3 (X : Type*) [MetricSpace X] [Nonempty X] :
    definition_1_2_1 (fun x y : X => compress (dist x y)) ∧
      ∀ x y : X, compress (dist x y) < 1 := by
  refine ⟨⟨inferInstance, fun _ _ => compress_nonneg dist_nonneg, ?_, ?_, ?_⟩,
    fun _ _ => compress_lt_one dist_nonneg⟩
  · intro x y
    have denominator : 0 < 1 + dist x y := by positivity
    simp [compress, div_eq_zero_iff, denominator.ne']
  · intro x y; rw [dist_comm]
  · intro x y z
    exact (proposition_1_1_1.monotoneOn dist_nonneg (add_nonneg dist_nonneg dist_nonneg)
      (dist_triangle x y z)).trans (compress_subadditive dist_nonneg dist_nonneg)
abbrev StrictlyBoundedMetric := @proposition_1_2_3

theorem example_1_2_4_i :
    definition_1_2_1 (fun x y : ℝ => compress |x-y|) ∧
      compress |(1 : ℝ) - 0| ≠ dist (1 : ℝ) 0 := by
  exact ⟨by simpa only [Real.dist_eq] using (proposition_1_2_3 ℝ).1,
    by norm_num [compress, Real.dist_eq]⟩
abbrev ChangedRealDistance := example_1_2_4_i

structure definition_1_2_5 (d : X → X → ℝ) : Prop where
  points : Nonempty X
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
abbrev IsPseudometric := @definition_1_2_5

def definition_1_2_5.space {d : X → X → ℝ} (laws : definition_1_2_5 d) : PseudoMetricSpace X where
  dist := d
  dist_self := laws.self
  dist_comm := laws.symm
  dist_triangle := laws.triangle

theorem p043_l53 :
    let d := fun x y : ℝ × ℝ => |x.2 - y.2|
    definition_1_2_5 d ∧ d (0,0) (1,0) = 0 ∧ ¬definition_1_2_1 d := by
  refine ⟨⟨inferInstance, fun _ _ => abs_nonneg _, fun _ => by simp,
    fun _ _ => abs_sub_comm _ _, fun _ _ _ => abs_sub_le _ _ _⟩, by simp, ?_⟩
  intro metric
  have conflict := (metric.zero (0,0) (1,0)).mp (by simp)
  norm_num at conflict
abbrev VerticalPseudometric := p043_l53

theorem p044_l14 (X : Type*) [PseudoMetricSpace X] :
    Equivalence (fun x y : X => dist x y = 0) ∧
      ∀ x y : X, SeparationQuotient.mk x = SeparationQuotient.mk y ↔ dist x y = 0 := by
  have classes (x y : X) : SeparationQuotient.mk x = SeparationQuotient.mk y ↔ dist x y = 0 := by
    rw [← dist_eq_zero, SeparationQuotient.dist_mk]
  exact ⟨⟨dist_self, fun {x y} h => (classes y x).mp ((classes x y).mpr h).symm,
    fun {x y z} h k => (classes x z).mp (((classes x y).mpr h).trans ((classes y z).mpr k))⟩,
    classes⟩
abbrev ZeroClasses := @p044_l14

theorem p044_l23 (X : Type*) [Nonempty X] [PseudoMetricSpace X] :
    definition_1_2_1 (dist : SeparationQuotient X → SeparationQuotient X → ℝ) ∧
    ∀ x y : X, dist (SeparationQuotient.mk x) (SeparationQuotient.mk y) = dist x y :=
  ⟨metricDist _, SeparationQuotient.dist_mk⟩
abbrev SeparationMetric := @p044_l23

theorem p044_l25 [PseudoMetricSpace X] {x x' y y' : X}
    (first : dist x x' = 0) (second : dist y y' = 0) : dist x y = dist x' y' := by
  rw [← SeparationQuotient.dist_mk, ((p044_l14 X).2 x x').mpr first,
    ((p044_l14 X).2 y y').mpr second, SeparationQuotient.dist_mk]
abbrev RepresentativeIndependence := @p044_l25

end Vasudeva.MetricSpaces.Chapter01
