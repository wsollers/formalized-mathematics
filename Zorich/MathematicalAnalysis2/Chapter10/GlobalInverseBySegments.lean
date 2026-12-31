import Zorich.MathematicalAnalysis2.Chapter10.InverseIncrement
import Zorich.MathematicalAnalysis2.Chapter10.GlobalInverseObstruction

namespace Zorich.MathematicalAnalysis2.Chapter10
namespace GlobalInverse
open Set Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f : E → E} {C : ℝ}

-- Subdivide the whole family of segments from f(0) to f(0)+y
-- in the same way. The length bound keeps every intermediate
-- preimage inside the compact ball of radius C R.
theorem liftBall (continuous : Continuous f) (charts : ∀ x, Chart f C x)
    (positive : 0 < C) (R : ℝ) (radius : 0 < R) :
    ∃ g : E → E, ContinuousOn g (closedBall 0 R) ∧ g 0 = 0 ∧
      ∀ y ∈ closedBall (0 : E) R, f (g y) = f 0 + y := by
  obtain ⟨δ, width, step⟩ := uniformStep continuous charts
    (isCompact_closedBall 0 (C * R))
  obtain ⟨N, large⟩ := exists_nat_gt (R / δ)
  have number : 0 < (N : ℝ) := (div_pos radius width).trans large
  have small : R / (N : ℝ) < δ := by
    rw [div_lt_iff₀ number, mul_comm]
    exact (div_lt_iff₀ width).mp large
  let h := fun y : E => (N : ℝ)⁻¹ • y
  let B := closedBall (0 : E) R
  have increments (y : E) (hy : y ∈ B) : ‖h y‖ ≤ R / (N : ℝ) := by
    have size : ‖y‖ ≤ R := by simpa [B, mem_closedBall] using hy
    unfold h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr number.le),
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right size (inv_nonneg.mpr number.le)
  have total : (N : ℝ) * (C * (R / (N : ℝ))) = C * R := by
    rw [mul_left_comm, mul_div_cancel₀ _ number.ne']
  have path (k : ℕ) (count : k ≤ N) :
      ∃ g : E → E, ContinuousOn g B ∧ g 0 = 0 ∧
        ∀ y ∈ B, f (g y) = f 0 + (k : ℝ) • h y ∧
          ‖g y‖ ≤ (k : ℝ) * (C * (R / (N : ℝ))) := by
    induction k with
    | zero => exact ⟨fun _ => 0, continuousOn_const, rfl, fun _ _ => by simp⟩
    | succ k previous =>
      have earlier := Nat.le_of_succ_le count
      obtain ⟨g, cg, origin, lifted⟩ := previous earlier
      let pair := fun y => (g y, h y)
      have next (y : E) (hy : y ∈ B) :
          shortStep f C (pair y) (advance f C (pair y)) ∧ ContinuousAt (advance f C) (pair y) := by
        have bound : ‖g y‖ ≤ C * R := calc
          _ ≤ (k : ℝ) * (C * (R / (N : ℝ))) := (lifted y hy).2
          _ ≤ (N : ℝ) * (C * (R / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast earlier) (by positivity)
          _ = _ := total
        exact step _ (by simpa [mem_closedBall] using bound) _ ((increments y hy).trans_lt small)
      refine ⟨advance f C ∘ pair, ?_, ?_, ?_⟩
      · have cp : ContinuousOn pair B := cg.prodMk (by unfold h; fun_prop)
        exact fun y hy => (next y hy).2.comp_continuousWithinAt (cp y hy)
      · have stationary := (next 0 (mem_closedBall_self radius.le)).1.2
        simpa [Function.comp_apply, pair, h, origin] using stationary
      · intro y hy
        obtain ⟨image, length⟩ := (next y hy).1
        constructor
        · change f (advance f C (pair y)) = _
          rw [image, show (pair y).1 = g y from rfl, (lifted y hy).1,
            Nat.cast_succ, add_smul, one_smul, add_assoc]
        · have segment : ‖advance f C (pair y) - g y‖ ≤ C * (R / (N : ℝ)) := by
            rw [← dist_eq_norm]
            exact length.trans (mul_le_mul_of_nonneg_left (increments y hy) positive.le)
          rw [Nat.cast_succ, add_mul, one_mul, add_comm]
          exact (norm_le_norm_sub_add _ (g y)).trans (add_le_add segment (lifted y hy).2)
  obtain ⟨g, cg, origin, lifted⟩ := path N le_rfl
  refine ⟨g, cg, origin, fun y hy => ?_⟩
  rw [(lifted y hy).1, show (N : ℝ) • h y = y from smul_inv_smul₀ number.ne' y]

-- A single lifted ball containing the image of a connected compact
-- set gives a left inverse there. The two lifts are equal at zero,
-- and their coincidence set is closed and open by local injectivity.
theorem bijective (continuous : Continuous f) (charts : ∀ x, Chart f C x)
    (positive : 0 < C) : Function.Bijective f := by
  have localInj : IsLocallyInjective f := by
    apply isLocallyInjective_iff_nhds.mpr
    intro x
    refine ⟨(charts x).source, (charts x).neighborhood, ?_⟩
    intro y hy z hz same
    exact ((charts x).left _ hy).symm.trans
      ((congrArg (charts x).back same).trans ((charts x).left _ hz))
  constructor
  · intro x y same
    let r := max ‖x‖ ‖y‖
    let K := closedBall (0 : E) r
    let shift := fun z => f z - f 0
    have shiftContinuous : Continuous shift := continuous.sub continuous_const
    obtain ⟨M, bound⟩ := isBounded_iff_forall_norm_le.mp
      (((isCompact_closedBall 0 r).image shiftContinuous).isBounded)
    let R := max 1 M
    obtain ⟨g, cg, origin, lifted⟩ :=
      liftBall continuous charts positive R (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have maps : MapsTo shift K (closedBall 0 R) := by
      intro z hz
      rw [mem_closedBall, dist_zero_right]
      exact (bound _ ⟨z,hz,rfl⟩).trans (le_max_right _ _)
    have agreement : EqOn (f ∘ (g ∘ shift)) (f ∘ id) K := by
      intro z hz
      change f (g (shift z)) = f z
      rw [lifted _ (maps hz)]
      exact add_sub_cancel _ _
    have center : (0 : E) ∈ K :=
      mem_closedBall_self ((norm_nonneg x).trans (le_max_left _ _))
    have left : EqOn (g ∘ shift) id K :=
      (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn localInj
        (convex_closedBall 0 r).isPreconnected (cg.comp shiftContinuous.continuousOn maps)
        continuousOn_id agreement center (by simp [shift, origin])
    have hx : x ∈ K := by simp [K,r,mem_closedBall]
    have hy : y ∈ K := by simp [K,r,mem_closedBall]
    have eq : shift x = shift y := by simp [shift, same]
    exact (left hx).symm.trans ((congrArg g eq).trans (left hy))
  · intro y
    obtain ⟨g, _, _, lifted⟩ := liftBall continuous charts positive (‖y - f 0‖ + 1) (by positivity)
    refine ⟨g (y - f 0), ?_⟩
    rw [lifted _ (by simp [mem_closedBall])]
    exact add_sub_cancel _ _

end GlobalInverse

-- PDF 122:39–41. Correct the printed direction to a uniform
-- upper bound. The argument works already for a C¹ mapping.
theorem exercise_10_7_5_c_corrected {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (smooth : ContDiff ℝ 1 f)
    (regular : ∀ x, (euclideanOperatorMatrix (fderiv ℝ f x)).det ≠ 0)
    {C : ℝ} (positive : 0 < C) (bound : ∀ x, ‖operatorInverse (fderiv ℝ f x)‖ ≤ C) :
    Function.Bijective f := by
  have charts := GlobalInverse.chartExists smooth (fun x => (p119_l51 _).mpr (regular x)) bound
  exact GlobalInverse.bijective smooth.continuous (fun x => Classical.choice (charts x)) positive

abbrev GlobalInverseUnderBoundedInverseDerivative := @exercise_10_7_5_c_corrected

end Zorich.MathematicalAnalysis2.Chapter10
