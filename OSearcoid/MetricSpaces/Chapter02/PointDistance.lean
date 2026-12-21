import OSearcoid.MetricSpaces.Chapter02.Diameter
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Chapter01
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {S : Set X} {x y : X}

abbrev definition_2_2_1 (x : X) (S : Set X) := infEDist x S
abbrev PointDistance {X : Type*} [MetricSpace X] := @definition_2_2_1 X _

theorem example_2_2_2 (x : X) :
    (∀ S : Set X, S.Nonempty → 0 ≤ PointDistance x S ∧ PointDistance x S < ∞) ∧
    PointDistance x ∅ = ∞ :=
  ⟨fun _ inhabited => ⟨bot_le, lt_top_iff_ne_top.mpr (infEDist_ne_top inhabited)⟩,
    infEDist_empty⟩
abbrev FinitePointDistanceOrEmpty := @example_2_2_2

theorem example_2_2_3 (x : ℝ) :
    PointDistance x (range ((↑) : ℚ → ℝ)) = 0 ∧ PointDistance x {y | Irrational y} = 0 :=
  ⟨mem_closure_iff_infEDist_zero.mp (Rat.denseRange_cast x),
    mem_closure_iff_infEDist_zero.mp (dense_irrational x)⟩
abbrev RationalAndIrrationalApproximation := example_2_2_3

theorem pointDistance_at_minimum (member : y ∈ S) (least : ∀ z ∈ S, dist x y ≤ dist x z) :
    PointDistance x S = ENNReal.ofReal (dist x y) := by
  refine le_antisymm ((infEDist_le_edist_of_mem member).trans_eq (edist_dist _ _)) ?_
  exact le_infEDist.mpr fun z membership =>
    (ENNReal.ofReal_le_ofReal (least z membership)).trans_eq (edist_dist _ _).symm

theorem pointDistance_of_bound {r : ℝ} (member : y ∈ S) (attained : dist x y = r)
    (bound : ∀ z ∈ S, r ≤ dist x z) : PointDistance x S = ENNReal.ofReal r := by
  rw [pointDistance_at_minimum member (fun z hz => attained.le.trans (bound z hz)), attained]

private theorem plane_dist_square (z w : Euclidean 2) :
    dist z w ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem example_2_2_4 (z : Euclidean 2) (a b c : ℝ) (normal : 0 < a ^ 2 + b ^ 2) :
    PointDistance z {w | a * w 0 + b * w 1 + c = 0} =
      ENNReal.ofReal (|a * z 0 + b * z 1 + c| / √(a ^ 2 + b ^ 2)) := by
  let residual := a * z 0 + b * z 1 + c
  let step := residual / (a ^ 2 + b ^ 2)
  let foot : Euclidean 2 := !₂[z 0 - a * step, z 1 - b * step]
  have positive := Real.sqrt_pos.mpr normal
  have footOnLine : a * foot 0 + b * foot 1 + c = 0 := by
    change a * (z 0 - a * step) + b * (z 1 - b * step) + c = 0
    dsimp [step, residual]
    field_simp
    ring
  have identity (w : Euclidean 2) (onLine : a * w 0 + b * w 1 + c = 0) :
      (dist z w * √(a ^ 2 + b ^ 2)) ^ 2 =
        |residual| ^ 2 + (a * (z 1 - w 1) - b * (z 0 - w 0)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt normal.le, plane_dist_square, sq_abs,
      show residual = a * (z 0 - w 0) + b * (z 1 - w 1) by dsimp [residual]; linarith]
    ring
  refine pointDistance_of_bound (y := foot) footOnLine ?_ ?_
  · rw [eq_div_iff positive.ne']
    have aligned : a * (z 1 - foot 1) - b * (z 0 - foot 0) = 0 := by
      change a * (z 1 - (z 1 - b * step)) - b * (z 0 - (z 0 - a * step)) = 0
      ring
    have squared := identity foot footOnLine
    rw [aligned, zero_pow (by decide : 2 ≠ 0), add_zero] at squared
    exact (sq_eq_sq₀ (mul_nonneg dist_nonneg positive.le) (abs_nonneg _)).mp squared
  intro w onLine
  rw [div_le_iff₀ positive]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg dist_nonneg positive.le)).mp
  rw [identity w onLine]
  exact le_add_of_nonneg_right (sq_nonneg _)
abbrev EuclideanDistanceToAffineLine := example_2_2_4

theorem pointDistance_le_closure (member : y ∈ closure S) : PointDistance x S ≤ edist x y := by
  change infEDist x S ≤ _
  rw [← infEDist_closure]
  exact infEDist_le_edist_of_mem member

variable {A : Set ℝ} {endpoint : ℝ}

theorem upperEnd_real (finite : upperEnd A = endpoint) : A.Nonempty ∧ IsLUB A endpoint := by
  rcases A.eq_empty_or_nonempty with rfl | inhabited
  · simp [upperEnd] at finite
  refine ⟨inhabited, fun x member => EReal.coe_le_coe_iff.mp ?_,
    fun bound above => EReal.coe_le_coe_iff.mp ?_⟩
  · rw [← finite]; exact le_iSup₂ x member
  rw [← finite]
  exact iSup₂_le fun _ member => EReal.coe_le_coe_iff.mpr (above member)

theorem lowerEnd_real (finite : lowerEnd A = endpoint) : A.Nonempty ∧ IsGLB A endpoint := by
  rcases A.eq_empty_or_nonempty with rfl | inhabited
  · simp [lowerEnd] at finite
  refine ⟨inhabited, fun x member => EReal.coe_le_coe_iff.mp ?_,
    fun bound below => EReal.coe_le_coe_iff.mp ?_⟩
  · rw [← finite]; exact iInf₂_le x member
  rw [← finite]
  exact le_iInf₂ fun _ member => EReal.coe_le_coe_iff.mpr (below member)

theorem theorem_2_2_5_i (z : ℝ) (A : Set ℝ) :
    PointDistance z A ≤ ((z : EReal) - upperEnd A).abs ∧
    (upperEnd A ≤ z → PointDistance z A = ((z : EReal) - upperEnd A).abs) := by
  cases finite : upperEnd A with
  | bot =>
    have empty : A = ∅ := eq_empty_of_forall_notMem fun x member =>
      EReal.coe_ne_bot x (le_bot_iff.mp ((show (x : EReal) ≤ upperEnd A from
        le_iSup₂ x member).trans_eq finite))
    simp [empty, PointDistance, definition_2_2_1]
  | top => simp
  | coe endpoint =>
    obtain ⟨inhabited, supremum⟩ := upperEnd_real finite
    rw [← EReal.coe_sub, EReal.abs_def, EReal.coe_le_coe_iff]
    have upper := pointDistance_le_closure (x := z) (supremum.mem_closure inhabited)
    rw [edist_dist, Real.dist_eq] at upper
    refine ⟨upper, fun order => le_antisymm upper (le_infEDist.mpr ?_)⟩
    intro x member
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (sub_nonneg.mpr order)]
    exact (sub_le_sub le_rfl (supremum.1 member)).trans (le_abs_self _)
abbrev DistanceViaSupremum := theorem_2_2_5_i

theorem theorem_2_2_5_ii (z : ℝ) (A : Set ℝ) :
    PointDistance z A ≤ ((z : EReal) - lowerEnd A).abs ∧
    ((z : EReal) ≤ lowerEnd A → PointDistance z A = ((z : EReal) - lowerEnd A).abs) := by
  cases finite : lowerEnd A with
  | top =>
    have empty : A = ∅ := eq_empty_of_forall_notMem fun x member =>
      EReal.coe_ne_top x (top_le_iff.mp (finite.symm.le.trans
        (show lowerEnd A ≤ (x : EReal) from iInf₂_le x member)))
    simp [empty, PointDistance, definition_2_2_1]
  | bot => simp
  | coe endpoint =>
    obtain ⟨inhabited, infimum⟩ := lowerEnd_real finite
    rw [← EReal.coe_sub, EReal.abs_def, EReal.coe_le_coe_iff]
    have upper := pointDistance_le_closure (x := z) (infimum.mem_closure inhabited)
    rw [edist_dist, Real.dist_eq] at upper
    refine ⟨upper, fun order => le_antisymm upper (le_infEDist.mpr ?_)⟩
    intro x member
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm z endpoint, abs_sub_comm z x, abs_of_nonneg (sub_nonneg.mpr order)]
    exact (sub_le_sub (infimum.1 member) le_rfl).trans (le_abs_self _)
abbrev DistanceViaInfimum := theorem_2_2_5_ii

theorem theorem_2_2_5_iii (finite : upperEnd A = endpoint) : PointDistance endpoint A = 0 :=
  mem_closure_iff_infEDist_zero.mp ((upperEnd_real finite).2.mem_closure (upperEnd_real finite).1)
abbrev FiniteSupremumHasZeroDistance := @theorem_2_2_5_iii

theorem theorem_2_2_5_iv (finite : lowerEnd A = endpoint) : PointDistance endpoint A = 0 :=
  mem_closure_iff_infEDist_zero.mp ((lowerEnd_real finite).2.mem_closure (lowerEnd_real finite).1)
abbrev FiniteInfimumHasZeroDistance := @theorem_2_2_5_iv

end OSearcoid.MetricSpaces.Chapter02
