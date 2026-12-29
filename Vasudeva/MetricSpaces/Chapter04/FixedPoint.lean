import Vasudeva.MetricSpaces.Chapter04.CubeParity
import Vasudeva.MetricSpaces.Chapter03.Examples
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Metric

variable {n : ℕ}

-- In a fine enough cell a displacement bounded away from zero in one
-- coordinate cannot have both signs. Boundary labels break ties only.
private theorem cube_fixed (f : (Fin n → ℝ) → (Fin n → ℝ)) (regular : Continuous f)
    (bounded : ∀ x i, |f x i| ≤ 1) : ∃ x, f x = x := by
  let D (x : Fin n → ℝ) := x - f x
  have cont : Continuous D := continuous_id.sub regular
  let C := closedBall (0 : Fin n → ℝ) 1
  have compact : IsCompact C := isCompact_closedBall _ _
  obtain ⟨z, _, minimal⟩ := compact.exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ cont.norm.continuousOn
  by_cases fixed : D z = 0
  · exact ⟨z, (sub_eq_zero.mp fixed).symm⟩
  let ε := ‖D z‖
  have positive : 0 < ε := norm_pos_iff.mpr fixed
  obtain ⟨δ, hδ, close⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) ε positive
  obtain ⟨N, large⟩ := exists_nat_gt (2 / δ)
  have hN : 0 < (N : ℝ) := lt_trans (by positivity) large
  have nonzero : N ≠ 0 := by exact_mod_cast hN.ne'
  let mesh := 2 / (N : ℝ)
  have step : 0 < mesh := by unfold mesh; positivity
  have fine : mesh < δ := (div_lt_iff₀ hN).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp large)
  have width : (N : ℝ) * mesh = 2 := mul_div_cancel₀ _ hN.ne'
  let point (v : Fin n → ℕ) (i : Fin n) := -1 + (v i : ℝ) * mesh
  have inside (v : Fin n → ℕ) (bounds : ∀ i, v i ≤ N) : point v ∈ C := by
    unfold C
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    have bound : (v i : ℝ) ≤ N := by exact_mod_cast bounds i
    have upper := mul_le_mul_of_nonneg_right bound step.le
    unfold point
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (v i)) step.le]
  let label (i : Fin n) (v : Fin n → ℕ) : ZMod 2 :=
    if v i = 0 then 0 else if v i = N then 1 else if 0 < D (point v) i then 1 else 0
  obtain ⟨v, bounds, mixed⟩ := CubeParity.mixed_cell N label
    (fun i x h => if_pos h) (fun i x h => by simp [label, h, nonzero])
  have base := inside v fun i => (bounds i).le
  exfalso
  apply (not_lt_of_ge (show ε ≤ ‖D (point v)‖ from minimal base))
  refine (pi_norm_lt_iff positive).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_lt]
  have variation (w : Fin n → ℕ) (hw : ∀ j, v j ≤ w j ∧ w j ≤ v j + 1) :
      |D (point v) i - D (point w) i| < ε := by
    have top := inside w fun j => (hw j).2.trans (bounds j)
    have near : dist (point v) (point w) ≤ mesh := by
      refine (dist_pi_le_iff step.le).mpr fun j => ?_
      rw [Real.dist_eq, abs_le]
      have low : (v j : ℝ) ≤ w j := by exact_mod_cast (hw j).1
      have high : (w j : ℝ) ≤ (v j : ℝ) + 1 := by exact_mod_cast (hw j).2
      have a := mul_le_mul_of_nonneg_right low step.le
      have b := mul_le_mul_of_nonneg_right high step.le
      unfold point
      constructor <;> linarith
    rw [← Real.dist_eq]
    exact (dist_pi_lt_iff positive).mp (close _ base _ top (near.trans_lt fine)) i
  constructor
  · by_contra bad
    apply mixed i 0
    intro w hw
    have sign : D (point w) i < 0 := by linarith [(abs_lt.mp (variation w hw)).1]
    have notTop : w i ≠ N := by
      intro eq
      change point w i - f (point w) i < 0 at sign
      have endpoint : point w i = 1 := by unfold point; rw [eq, width]; norm_num
      linarith [(abs_le.mp (bounded (point w) i)).2]
    simp [label, notTop, not_lt.mpr sign.le]
  · by_contra bad
    apply mixed i 1
    intro w hw
    have sign : 0 < D (point w) i := by linarith [(abs_lt.mp (variation w hw)).2]
    have notBottom : w i ≠ 0 := by
      intro eq
      change 0 < point w i - f (point w) i at sign
      have endpoint : point w i = -1 := by simp [point, eq]
      linarith [(abs_le.mp (bounded (point w) i)).1]
    simp [label, notBottom, sign]

-- Supplied proof of Remark 4.1.12(ii), printed p. 161. The radial map is
-- defined on the whole cube and fixes every point of the Euclidean ball.
theorem remark_4_1_12_ii {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (regular : ContinuousOn f (closedBall 0 1))
    (selfMap : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall 0 1, f x = x := by
  let r (y : EuclideanSpace ℝ (Fin n)) := (max 1 ‖y‖)⁻¹ • y
  have positive (y : EuclideanSpace ℝ (Fin n)) : 0 < max 1 ‖y‖ :=
    zero_lt_one.trans_le (le_max_left _ _)
  have continuous : Continuous r :=
    ((continuous_const.max continuous_id.norm).inv₀ (fun y => (positive y).ne')).smul
      continuous_id
  have inside (y) : r y ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right]
    unfold r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (positive y))]
    exact (inv_mul_le_one₀ (positive y)).mpr (le_max_right _ _)
  let F (x : Fin n → ℝ) := f (r (WithLp.toLp 2 x))
  have cont : Continuous F := (regular.comp_continuous continuous inside).comp
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
  have bound (x) : F x ∈ closedBall 0 1 := selfMap (inside _)
  obtain ⟨x, stable⟩ := cube_fixed (fun x i => F x i)
    (continuous_pi ((Chapter03.example_3_1_13_i F).1.mp cont)) (by
      intro x i
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (F x) i).trans (by simpa [mem_closedBall] using bound x))
  have equal : F x = WithLp.toLp 2 x := by
    ext i
    exact congrFun stable i
  have member : WithLp.toLp 2 x ∈ closedBall 0 1 := equal ▸ bound x
  have small : ‖WithLp.toLp 2 x‖ ≤ 1 := by simpa [mem_closedBall] using member
  refine ⟨_, member, ?_⟩
  simpa only [F, r, max_eq_left small, inv_one, one_smul] using equal
abbrev EuclideanUnitBallFixedPoint := @remark_4_1_12_ii

end Vasudeva.MetricSpaces.Chapter04
