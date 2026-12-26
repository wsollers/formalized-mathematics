import Zorich.MathematicalAnalysis2.Chapter10.MixedIncrementRemainder
import Mathlib.Analysis.Asymptotics.Lemmas

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Asymptotics

universe u
variable (K : Type*) [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 100:44, including the display below the last extracted line.
-- After division by t² the preceding estimate retains both vectors.
theorem p100_l44_corrected (twice : x ∈ (definition_10_5_1 K U f 2).domain) (h₁ h₂ : X) :
    let B := (definition_10_5_1 K U f 2).representative x
    Tendsto (fun t : ℝ => ((t : K) ^ 2)⁻¹ • mixedIncrement K f x h₁ h₂ t)
      (𝓝[≠] 0) (𝓝 ((B.val h₁).val h₂)) := by
  let B := (definition_10_5_1 K U f 2).representative x
  let value := (B.val h₁).val h₂
  have error : (fun t : ℝ => mixedIncrement K f x h₁ h₂ t - (t : K) ^ 2 • value)
      =o[𝓝 0] (fun t : ℝ => (t : K) ^ 2) := by
    apply IsLittleO.of_bound
    intro ε positive
    filter_upwards [(p100_l36 K twice h₁ h₂).bound positive] with t bound
    simpa only [norm_pow, RCLike.norm_ofReal, Real.norm_eq_abs] using bound
  have limit := (error.mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).tendsto_inv_smul_nhds_zero
  have shifted := limit.add_const value
  rw [zero_add] at shifted
  apply shifted.congr'
  filter_upwards [self_mem_nhdsWithin] with t away
  have nonzero : (t : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr (show t ≠ 0 from away)
  rw [smul_sub, inv_smul_smul₀ (pow_ne_zero 2 nonzero), sub_add_cancel]

-- A concrete check of the two subscripts. For f(x) = x² the
-- first derivative is multiplication by 2x, itself linear in x.
private theorem squareSecondDerivative :
    (0 : ℝ) ∈ (definition_10_5_1 ℝ Set.univ (fun x : ℝ => x ^ 2) 2).domain ∧
    (((definition_10_5_1 ℝ Set.univ (fun x : ℝ => x ^ 2) 2).representative 0).val 1).val 1 = 2 := by
  let first := definition_10_5_1 ℝ Set.univ (fun x : ℝ => x ^ 2) 1
  let identityMap : continuousLinearSubspace ℝ ℝ ℝ := ⟨LinearMap.id, continuous_id⟩
  let derivative : ℝ →ₗ[ℝ] (derivativeRange ℝ ℝ ℝ 1).carrier :=
    { toFun := fun x => (2 * x) • identityMap
      map_add' := by
        intro x y
        rw [mul_add, add_smul]
        rfl
      map_smul' := by
        intro c x
        change (2 * (c * x)) • identityMap = c • (2 * x) • identityMap
        rw [smul_smul, mul_left_comm] }
  have firstAt (x : ℝ) :
      definition_10_3_2 Set.univ (fun z : ℝ => z ^ 2) x (derivative x) := by
    refine ⟨by simp, fun k => k ^ 2, ?_, (isLittleO_pow_id (by decide : 1 < 2)).mono
      nhdsWithin_le_nhds⟩
    intro k _
    change (x + k) ^ 2 - x ^ 2 = 2 * x * k + k ^ 2
    ring
  have everywhere (x : ℝ) : x ∈ first.domain := ⟨(firstAt x).1, derivative x, (firstAt x).2⟩
  have agrees (x : ℝ) : first.representative x = derivative x :=
    (proposition_10_3_1 (everywhere x)).unique (tangentRepresentativeAt (everywhere x)) (firstAt x)
  have continuous : Continuous derivative := (continuous_const.mul continuous_id).smul continuous_const
  let B : continuousLinearSubspace ℝ ℝ (derivativeRange ℝ ℝ ℝ 1).carrier := ⟨derivative, continuous⟩
  have second : definition_10_3_2 first.domain first.representative 0 B := by
    have full : first.domain = Set.univ := Set.eq_univ_of_forall everywhere
    refine ⟨by simp [full], fun _ => 0, ?_, isLittleO_zero _ _⟩
    intro k _
    rw [agrees, agrees, zero_add, map_zero, sub_zero, add_zero]
  have twice : (0 : ℝ) ∈ (definition_10_5_1 ℝ Set.univ (fun x : ℝ => x ^ 2) 2).domain :=
    ⟨second.1, B, second.2⟩
  refine ⟨twice, ?_⟩
  rw [← (formula_10_60 ℝ _ _ 1 twice).2 B second]
  change 2 * (1 : ℝ) * 1 = 2
  norm_num

-- The displayed h₂,h₂ would give 2 even when h₁ = 0, whereas
-- the mixed increment then vanishes at every parameter.
theorem p100_l44_obstruction :
    let square := fun x : ℝ => x ^ 2
    let B := (definition_10_5_1 ℝ Set.univ square 2).representative 0
    (0 : ℝ) ∈ (definition_10_5_1 ℝ Set.univ square 2).domain ∧
      ¬Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • mixedIncrement ℝ square 0 0 1 t)
        (𝓝[≠] 0) (𝓝 ((B.val 1).val 1)) := by
  obtain ⟨twice, diagonal⟩ := squareSecondDerivative
  refine ⟨twice, ?_⟩
  intro printed
  have zero : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • mixedIncrement ℝ (fun x : ℝ => x ^ 2) 0 0 1 t)
      (𝓝[≠] 0) (𝓝 0) := by
    simp [mixedIncrement]
  exact (by norm_num : (0 : ℝ) ≠ 2) ((tendsto_nhds_unique zero printed).trans diagonal)

abbrev MixedDifferenceQuotientLimit := @p100_l44_corrected
abbrev RepeatedDirectionObstruction := p100_l44_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
