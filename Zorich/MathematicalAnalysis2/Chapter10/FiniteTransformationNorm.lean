import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformationNorm
import Mathlib.Analysis.RCLike.Lemmas

namespace Zorich.MathematicalAnalysis2.Chapter10
open Metric
open scoped ENNReal

variable {K : Type*} [RCLike K]

-- Repeat the comparison in §10.1.4, Problem 1(c), with the maximum
-- of the coordinate lengths as the second norm.
private theorem unitCoordinateBound {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    {m : ℕ} (basis : Module.Basis (Fin m) K E) :
    ∃ C : ℝ, ∀ x : E, ‖x‖ = 1 → ∀ j, ‖basis.equivFun x j‖ ≤ C := by
  letI : ProperSpace K := FiniteDimensional.proper_rclike K K
  let S := sphere (0 : Fin m → K) 1
  have compact : IsCompact S := isCompact_sphere _ _
  have continuous : Continuous (fun v => ‖basis.equivFun.symm v‖) := by
    simp_rw [basis.equivFun_symm_apply]
    fun_prop
  have positive (v) (onSphere : v ∈ S) : 0 < ‖basis.equivFun.symm v‖ := by
    have unit : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp onSphere
    rw [norm_pos_iff, map_ne_zero_iff _ basis.equivFun.symm.injective]
    exact norm_ne_zero_iff.mp (unit ▸ one_ne_zero)
  obtain ⟨lower, lowerPos, bound⟩ := compact.exists_forall_le' continuous.continuousOn positive
  refine ⟨lower⁻¹, ?_⟩
  intro x unit j
  let v := basis.equivFun x
  have vPos : 0 < ‖v‖ := by
    rw [norm_pos_iff, map_ne_zero_iff _ basis.equivFun.injective]
    exact norm_ne_zero_iff.mp (unit ▸ one_ne_zero)
  let c := (‖v‖ : K)⁻¹
  have scale : ‖c‖ = ‖v‖⁻¹ := by
    rw [show c = (‖v‖ : K)⁻¹ from rfl, norm_inv, RCLike.norm_ofReal, abs_of_pos vPos]
  have onSphere : c • v ∈ S := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, scale, inv_mul_cancel₀ vPos.ne']
  have estimate := bound (c • v) onSphere
  have recover : basis.equivFun.symm v = x := basis.equivFun.symm_apply_apply x
  rw [map_smul, recover, norm_smul, scale, unit, mul_one] at estimate
  exact (norm_le_pi_norm v j).trans (by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr vPos) lowerPos).mpr estimate)

variable {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 70:19–21. Supplied proof. On tuples of unit vectors, every
-- coordinate is bounded and only finitely many basis tuples occur.
theorem p070_l19 [∀ i, FiniteDimensional K (X i)] (A : multilinearTransformations K X Y) :
    definition_10_2_3 A < ∞ := by
  let index := fun i => Fin (Module.finrank K (X i))
  let basis := fun i => Module.finBasis K (X i)
  choose C bound using fun i => unitCoordinateBound (basis i)
  let term := fun r : ∀ i, index i => (∏ i, C i) * ‖A (fun i => basis i (r i))‖
  rw [(formula_10_25 A).1.trans (formula_10_25 A).2]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (∑ r, term r)) ?_ ENNReal.ofReal_lt_top
  unfold unitOutputSup
  apply iSup₂_le
  intro x unit
  apply ENNReal.ofReal_le_ofReal
  -- Expand in one basis at a time and take out the scalar factors.
  let coordinate := fun i => (basis i).equivFun (x i)
  let summand := fun i (j : index i) => coordinate i j • basis i j
  have decompose : (fun i => ∑ j, summand i j) = x :=
    funext fun i => (basis i).sum_equivFun (x i)
  have expansion := A.map_sum summand
  rw [decompose] at expansion
  rw [expansion]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  unfold summand term
  rw [A.map_smul_univ (fun i => coordinate i (r i)) (fun i => basis i (r i)),
    norm_smul, norm_prod]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => bound i (x i) (unit i) (r i)))
    (norm_nonneg _)

-- A linear map is the case of one input, by §10.2.1.
theorem finiteLinearTransformationNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [FiniteDimensional K E] (A : E →ₗ[K] Y) : linearTransformationNorm A < ∞ :=
  p070_l19 ((p066_l23 K E Y).symm A)

abbrev FiniteDimensionalTransformationNorm := @p070_l19

end Zorich.MathematicalAnalysis2.Chapter10
