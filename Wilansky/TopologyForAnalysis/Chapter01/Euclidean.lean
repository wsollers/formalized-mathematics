import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Set Function
open scoped InnerProductSpace

theorem p025_l05 : Nonempty (Field ℝ) ∧ Nonempty (LinearOrder ℝ) ∧ IsStrictOrderedRing ℝ :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance⟩
abbrev RealOrderedField := p025_l05

theorem p025_l09_counterexample :
    BddAbove (∅ : Set ℝ) ∧ BddBelow (∅ : Set ℝ) ∧ ¬∃ x : ℝ, IsLUB ∅ x := by
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
  rintro ⟨x, least⟩
  have impossible : x ≤ x - 1 := least.2 (by simp)
  linarith
abbrev EmptyRealSetHasNoSupremum := p025_l09_counterexample

-- `members.Nonempty` added because of Errata Wilansky-002.
theorem p025_l09_corrected {members : Set ℝ} (inhabited : members.Nonempty)
    (bounded : BddAbove members) : IsLUB members (sSup members) :=
  isLUB_csSup inhabited bounded
abbrev RealSupremum := @p025_l09_corrected

theorem p025_l09_squares (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x
abbrev RealSquaresNonnegative := p025_l09_squares

abbrev p025_l19 (dimension : ℕ+) := EuclideanSpace ℝ (Fin dimension.val)
abbrev RealSpace := p025_l19

def p025_l20 : RealSpace 1 ≃ ℝ :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).trans (Equiv.funUnique (Fin 1) ℝ)
abbrev OneCoordinate := p025_l20

variable {n m : ℕ+}

theorem p025_l21 (x : RealSpace n) : ‖x‖ = Real.sqrt (∑ i, x i ^ 2) := by
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
abbrev CoordinateNorm := @p025_l21

theorem p025_l27 (x y : RealSpace n) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]
abbrev CoordinateDotProduct := @p025_l27

theorem p025_l31 (x : RealSpace n) : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x
abbrev DotSquare := @p025_l31

theorem p025_l32 (x y : RealSpace n) :
    ‖x + y‖ ^ 2 = ⟪x, x⟫_ℝ + 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
  rw [p025_l31, p025_l31, norm_add_sq_real]
abbrev ExpandSquaredNorm := @p025_l32

theorem p025_l36 (x y : RealSpace n) :
    2 * ⟪x, y⟫_ℝ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  linarith [norm_add_sq_real x y]
abbrev PolarizationBySum := @p025_l36

theorem p025_l40 (x y : RealSpace n) :
    -2 * ⟪x, y⟫_ℝ = ‖x - y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  linarith [norm_sub_sq_real x y]
abbrev PolarizationByDifference := @p025_l40

theorem p025_l41 (x y : RealSpace n) :
    2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ -2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  constructor
  · linarith [p025_l40 x y, sq_nonneg ‖x - y‖]
  · linarith [p025_l36 x y, sq_nonneg ‖x + y‖]
abbrev SignedDotBounds := @p025_l41

theorem formula_1_2_1 (x y : RealSpace n) :
    |⟪x, y⟫_ℝ| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  obtain ⟨upper, lower⟩ := p025_l41 x y
  exact abs_le.mpr ⟨by linarith, by linarith⟩
abbrev DotBoundByMeanSquare := @formula_1_2_1

theorem p025_l45 (i : Fin n.val) : (0 : RealSpace n) i = 0 := rfl
abbrev ZeroTuple := @p025_l45

def p025_l46 (x : RealSpace n) : RealSpace n := ‖x‖⁻¹ • x
abbrev UnitDirection := @p025_l46

theorem p025_l47 {x : RealSpace n} (nonzero : x ≠ 0) : ‖p025_l46 x‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) nonzero
abbrev UnitDirectionNorm := @p025_l47

theorem p025_l48 {x y : RealSpace n} (first : x ≠ 0) (second : y ≠ 0) :
    |⟪p025_l46 x, p025_l46 y⟫_ℝ| ≤ 1 := by
  have estimate := formula_1_2_1 (p025_l46 x) (p025_l46 y)
  rw [p025_l47 first, p025_l47 second] at estimate
  linarith
abbrev DotOfUnitDirections := @p025_l48

theorem formula_1_2_2 (x y : RealSpace n) : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y
abbrev CauchyInequality := @formula_1_2_2

theorem p026_l07 (x y : RealSpace n) : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
  nlinarith [norm_add_sq_real x y, (le_abs_self _).trans (formula_1_2_2 x y)]
abbrev SquaredTriangleBound := @p026_l07

theorem formula_1_2_3 (x y : RealSpace n) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
abbrev EuclideanNormTriangle := @formula_1_2_3

theorem p026_l12 (x y : RealSpace n) : dist x y = ‖x - y‖ := dist_eq_norm x y
abbrev EuclideanDistance := @p026_l12

theorem p026_l15 (x y z : RealSpace n) : dist x y ≤ dist x z + dist z y :=
  dist_triangle x z y
abbrev EuclideanMetricTriangle := @p026_l15

theorem problem_1_2_1 (x y : RealSpace n) : |‖x‖ - ‖y‖| ≤ ‖x - y‖ :=
  abs_norm_sub_norm_le x y
abbrev ReverseTriangle := @problem_1_2_1

def p026_l21 (larger : n.val < m.val) (x : RealSpace n) : RealSpace m :=
  WithLp.toLp 2 (Function.extend (Fin.castLE larger.le) (fun i => x i) (fun _ => 0))
abbrev PadWithZeros := @p026_l21

private theorem paddedEntry (larger : n.val < m.val) (x : RealSpace n) (i : Fin n.val) :
    p026_l21 larger x (Fin.castLE larger.le i) = x i :=
  (Fin.castLE_injective larger.le).extend_apply (fun j => x j) (fun _ => 0) i

private theorem paddedTail (larger : n.val < m.val) (x : RealSpace n) (j : Fin m.val)
    (outside : j ∉ range (Fin.castLE larger.le)) : p026_l21 larger x j = 0 :=
  Function.extend_apply' (f := Fin.castLE larger.le) (fun i => x i) (fun _ => 0) j outside

theorem problem_1_2_2_injective (larger : n.val < m.val) : Injective (p026_l21 larger) := by
  intro x y equal
  ext i
  exact (paddedEntry larger x i).symm.trans
    ((congrArg (fun z : RealSpace m => z (Fin.castLE larger.le i)) equal).trans
      (paddedEntry larger y i))
abbrev PaddingInjective := @problem_1_2_2_injective

theorem problem_1_2_2_onto (larger : n.val < m.val) : ¬Surjective (p026_l21 larger) := by
  intro onto
  let firstNew : Fin m.val := ⟨n.val, larger⟩
  have outside : firstNew ∉ range (Fin.castLE larger.le) := by
    rintro ⟨index, equal⟩
    have impossible : index.val = n.val := congrArg Fin.val equal
    exact index.isLt.ne impossible
  obtain ⟨x, equal⟩ := onto (WithLp.toLp 2 (fun _ : Fin m.val => (1 : ℝ)))
  have zero := paddedTail larger x firstNew outside
  rw [equal] at zero
  exact one_ne_zero zero
abbrev PaddingNotOnto := @problem_1_2_2_onto

theorem problem_1_2_2_norm (larger : n.val < m.val) (x : RealSpace n) :
    ‖p026_l21 larger x‖ = ‖x‖ := by
  rw [p025_l21, p025_l21]
  apply congrArg Real.sqrt
  symm
  refine Fintype.sum_of_injective (Fin.castLE larger.le) (Fin.castLE_injective larger.le)
    (fun i => x i ^ 2) (fun j => p026_l21 larger x j ^ 2) ?_ ?_
  · intro j outside
    simp [paddedTail larger x j outside]
  · intro i
    rw [paddedEntry]
abbrev PaddingPreservesNorm := @problem_1_2_2_norm

theorem problem_1_2_3_sup (a b : ℝ) : a ⊔ b = (a + b + |a - b|) / 2 := by
  rcases le_total a b with ordered | reversed
  · rw [sup_eq_right.mpr ordered, abs_of_nonpos (sub_nonpos.mpr ordered)]
    linarith
  · rw [sup_eq_left.mpr reversed, abs_of_nonneg (sub_nonneg.mpr reversed)]
    linarith
abbrev MaximumByAbsoluteValue := problem_1_2_3_sup

theorem problem_1_2_3_inf (a b : ℝ) : a ⊓ b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with ordered | reversed
  · rw [inf_eq_left.mpr ordered, abs_of_nonpos (sub_nonpos.mpr ordered)]
    linarith
  · rw [inf_eq_right.mpr reversed, abs_of_nonneg (sub_nonneg.mpr reversed)]
    linarith
abbrev MinimumByAbsoluteValue := problem_1_2_3_inf

end Wilansky.TopologyForAnalysis.Chapter01
