import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
## A reflection formula for all orders on p. 219

Lebl states the extension property without a proof. This supplied
construction solves the scalar moment problem for extending through
a flat face. Reflecting the normal variable by a negative factor b
multiplies the k-th normal derivative by b^k. To recover the given
derivatives at the face we need the weighted sum of these powers to
be 1 for every k, with absolute convergence.

Construct one block for each moment. To keep the lower moments fixed
use the last row of an inverse Vandermonde matrix. Dilate its nodes
by T and divide the weights by T^m. The m-th moment stays fixed while
every lower absolute moment decreases at least as fast as 1/T.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

namespace Reflection
open Set Filter

/-- A block of m + 1 reflected evaluations, indexed from zero. -/
structure Block (m : ℕ) where
  weight : Fin (m + 1) → ℝ
  scale : Fin (m + 1) → ℝ

def Block.moment {m} (B : Block m) (k : ℕ) :=
  ∑ i, B.weight i * B.scale i ^ k

def Block.bound {m} (B : Block m) (k : ℕ) :=
  ∑ i, |B.weight i * B.scale i ^ k|

def node {m : ℕ} (i : Fin (m + 1)) : ℝ := -((i : ℕ) + 1 : ℝ)

lemma nodeSize {m} (i : Fin (m + 1)) : node i ≤ -1 := by
  unfold node
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- The last row of the inverse Vandermonde matrix picks out the
leading coefficient. It annihilates all lower powers. -/
lemma stencil (m : ℕ) :
    ∃ w : Fin (m + 1) → ℝ, ∀ k ≤ m,
      ∑ i, w i * node i ^ k = if m = k then 1 else 0 := by
  let V := Matrix.vandermonde (node (m := m))
  have distinct : Function.Injective (node (m := m)) := by
    intro i j h
    simp only [node, neg_inj, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  have inverse : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr distinct))
  refine ⟨V⁻¹ (Fin.last m), fun k hk => ?_⟩
  let j : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  change (V⁻¹ * V) (Fin.last m) j = _
  rw [inverse, Matrix.one_apply]
  simp [Fin.ext_iff, j]

/-- Rescale one stencil until each lower absolute moment is small.
The signed moment of order m can still correct an arbitrary error. -/
def corrects (m : ℕ) (error : ℝ) (B : Block m) : Prop :=
  (∀ i, B.scale i ≤ -1) ∧ B.moment m = error ∧
  ∀ k < m, B.moment k = 0 ∧ B.bound k ≤ (1 / 2 : ℝ)^m

lemma correction (m : ℕ) (error : ℝ) : ∃ B, corrects m error B := by
  obtain ⟨w, interpolate⟩ := stencil m
  let C := ∑ i, |error * w i| * |node i|^m
  let T := max 1 (C / (1 / 2 : ℝ)^m)
  have big : 1 ≤ T := le_max_left _ _
  have pos : 0 < T := lt_of_lt_of_le zero_lt_one big
  have small : C / T ≤ (1 / 2 : ℝ)^m := by
    rw [div_le_iff₀ pos, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (1 / 2 : ℝ)^m)).mp (le_max_right _ _)
  let B : Block m := ⟨fun i => (error * w i) / T^m, fun i => T * node i⟩
  have term (k : ℕ) (i : Fin (m + 1)) :
      B.weight i * B.scale i ^ k = (error * T^k / T^m) * (w i * node i ^ k) := by
    simp only [B, mul_pow]
    ring
  have formula (k : ℕ) (hk : k ≤ m) :
      B.moment k = error * T^k / T^m * (if m = k then 1 else 0) := by
    unfold Block.moment
    simp_rw [term]
    rw [← Finset.mul_sum, interpolate _ hk]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    change T * node i ≤ -1
    nlinarith [mul_le_mul_of_nonneg_left (nodeSize i) pos.le]
  · rw [formula _ le_rfl, if_pos rfl, mul_one, mul_div_cancel_right₀ _ (pow_ne_zero m pos.ne')]
  intro k hk
  refine ⟨by rw [formula _ hk.le, if_neg hk.ne', mul_zero], ?_⟩
  apply le_trans _ small
  unfold Block.bound C
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have lower : 1 ≤ |node i| := le_trans (by linarith [nodeSize i]) (neg_le_abs _)
  have powers := pow_le_pow_right₀ lower hk.le
  have ratio : T^k / T^m ≤ 1 / T := by
    rw [div_le_div_iff₀ (pow_pos pos _) pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ big hk
  calc
    |B.weight i * B.scale i ^ k| = (T^k / T^m) * (|error * w i| * |node i|^k) := by
      rw [term, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
        abs_of_pos pos, abs_mul, abs_pow, abs_mul]
      ring
    _ ≤ (1 / T) * (|error * w i| * |node i|^m) :=
      mul_le_mul ratio (mul_le_mul_of_nonneg_left powers (abs_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Sum of moments contributed by all stages strictly before m. -/
def accumulated : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, k => accumulated m k + (correction m (1 - accumulated m m)).choose.moment k

def block (m : ℕ) := (correction m (1 - accumulated m m)).choose

lemma spec (m : ℕ) : corrects m (1 - accumulated m m) (block m) :=
  (correction _ _).choose_spec

lemma previous (m k : ℕ) :
    ∑ j ∈ Finset.range m, (block j).moment k = accumulated m k := by
  induction m with
  | zero => simp [accumulated]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

abbrev Index := Σ m : ℕ, Fin (m + 1)

def weight (i : Index) : ℝ := (block i.1).weight i.2
def scale (i : Index) : ℝ := (block i.1).scale i.2

lemma scale_le (i : Index) : scale i ≤ -1 := (spec i.1).1 i.2

/-- For a fixed order, all but finitely many blocks satisfy the geometric bound. -/
lemma boundSummable (k : ℕ) : Summable fun m => (block m).bound k := by
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k] with m hm
  have nonnegative : 0 ≤ (block m).bound k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [Real.norm_of_nonneg nonnegative]
  exact ((spec m).2.2 k hm).2

lemma absolute (k : ℕ) : Summable fun i => |weight i * scale i ^ k| := by
  refine (summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨
    fun _ => hasSum_fintype _ |>.summable, ?_⟩
  simp_rw [tsum_fintype]
  exact boundSummable k

/-- Only blocks through k matter. The last of them fills precisely
the error left by all earlier blocks. -/
lemma unitMoment (k : ℕ) : HasSum (fun i => weight i * scale i ^ k) 1 := by
  have hs : Summable (fun i => weight i * scale i ^ k) :=
    Summable.of_norm_bounded (absolute k) (fun i => by rw [Real.norm_eq_abs])
  rw [hs.hasSum_iff, hs.tsum_sigma]
  simp_rw [tsum_fintype]
  change ∑' m, (block m).moment k = 1
  rw [tsum_eq_sum (s := Finset.range (k + 1)) _, Finset.sum_range_succ, previous, (spec k).2.1]
  · ring
  · intro m hm
    rw [Finset.mem_range, not_lt] at hm
    exact ((spec m).2.2 _ hm).1

/-- In each term choose the slots containing the normal component.
The scale factor occurs once for each of those slots. -/
lemma expand {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) E)
    (normal tangent : Fin k → V) (b : ℝ) :
    D (b • normal + tangent) =
      ∑ s : Finset (Fin k), b ^ s.card • D (s.piecewise normal tangent) := by
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have eq : s.piecewise (b • normal) tangent =
      s.piecewise (fun i => b • s.piecewise normal tangent i) (s.piecewise normal tangent) := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [eq, D.map_piecewise_smul]
  simp

end Reflection

open Reflection

/-- Supplied prerequisite for the half-space extension on p. 219.
The negative scales reproduce every multilinear derivative at the
face, including derivatives with both normal and tangential slots.
Absolute convergence of each scalar moment is `Reflection.absolute`. -/
theorem p219_l03_moments {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) E)
    (normal tangent : Fin k → V) :
    HasSum (fun i => weight i • D (scale i • normal + tangent)) (D (normal + tangent)) := by
  simp_rw [expand, Finset.smul_sum, smul_smul]
  rw [D.map_add_univ]
  apply hasSum_sum
  intro s _
  simpa only [one_smul] using (unitMoment s.card).smul_const (D (s.piecewise normal tangent))

abbrev SmoothReflectionMoments := @p219_l03_moments

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
