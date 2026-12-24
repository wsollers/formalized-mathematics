import OSearcoid.MetricSpaces.Chapter12.Families
import OSearcoid.MetricSpaces.Chapter07.SequenceGeometry
import Mathlib.Analysis.Normed.Module.RieszLemma

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Metric Chapter07
open scoped ENNReal
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem lemma_12_10_1 {S : Submodule 𝕜 E} (notDense : ¬ Dense (S : Set E))
    {ε : ℝ} (size : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ x : E, ‖x‖ = 1 ∧ 1 - ε ≤ infDist x (S : Set E) := by
  have outside : ∃ x, x ∉ S.topologicalClosure := not_forall.mp notDense
  obtain ⟨x, _, unit, apart⟩ := riesz_lemma_of_lt_one S.isClosed_topologicalClosure outside
    (show 1 - ε < 1 by linarith [size.1])
  refine ⟨x, unit, (le_infDist ⟨0, S.zero_mem⟩).mpr fun y inside => ?_⟩
  rw [dist_eq_norm]
  exact apart y (S.le_topologicalClosure inside)
abbrev RieszSeparationFromANondenseSubspace := @lemma_12_10_1

theorem p237_l30_closure (S : Submodule 𝕜 E) (notDense : ¬ Dense (S : Set E)) :
    ∃ z : E, z ∉ S ∧ 0 < infDist z (S : Set E) := by
  obtain ⟨z, outside⟩ := not_forall.mp notDense
  exact ⟨z, fun member => outside (subset_closure member),
    (isClosed_closure.notMem_iff_infDist_pos ⟨0, subset_closure S.zero_mem⟩).mp outside |>
      fun positive => by simpa only [infDist_closure] using positive⟩
abbrev ChooseOutsideTheClosureForAPositiveGap := @p237_l30_closure

variable (𝕜) in
theorem theorem_12_10_2_iv :
    FiniteDimensional 𝕜 E ↔ IsCompact (closedBall (0 : E) 1) :=
  ⟨fun finite => (theorem_12_6_1_iii.mp (exercise_7_23 𝕜)) 0 1 zero_lt_one,
    FiniteDimensional.of_isCompact_closedBall₀ 𝕜 zero_lt_one⟩
abbrev FiniteDimensionExactlyWhenClosedUnitBallIsCompact := @theorem_12_10_2_iv

variable (𝕜) in
theorem theorem_12_10_2_ii : FiniteDimensional 𝕜 E ↔ definition_7_11_2 E :=
  ⟨fun finite => exercise_7_23 𝕜,
    fun nearest => (theorem_12_10_2_iv 𝕜).mpr (theorem_12_6_1_iii.mp nearest 0 1 zero_lt_one)⟩
abbrev FiniteDimensionExactlyWhenAllNearestPointsExist := @theorem_12_10_2_ii

theorem exercise_12_14_norm (K : Type*) [RCLike K] [NormedSpace K E]
    [LocallyCompactSpace E] (x : E) (r : ℝ) :
    IsCompact (closedBall x r) := by
  letI := ProperSpace.of_locallyCompactSpace K (E := E)
  exact isCompact_closedBall x r
abbrev InNormedSpacesLocalCompactnessControlsEveryRadius := @exercise_12_14_norm

variable (𝕜) in
theorem theorem_12_10_2_iii : FiniteDimensional 𝕜 E ↔ LocallyCompactSpace E :=
  ⟨fun finite => example_12_7_4_proper (exercise_7_23 𝕜),
    fun localSpace => (theorem_12_10_2_iv 𝕜).mpr (exercise_12_14_norm 𝕜 0 1)⟩
abbrev FiniteDimensionExactlyWhenLocallyCompact := @theorem_12_10_2_iii

theorem p238_l10 {S : Submodule 𝕜 E}
    (near : ∀ x ∈ closedBall (0 : E) 1, infDist x (S : Set E) ≤ 1/2) :
    Dense (S : Set E) := by
  by_contra notDense
  obtain ⟨x, unit, lower⟩ := lemma_12_10_1 notDense (ε := 1/4) (by constructor <;> norm_num)
  linarith [near x (by simpa [mem_closedBall, unit])]
abbrev HalfUnitApproximationThroughoutTheBallForcesDensity := @p238_l10

theorem exercise_12_13 :
    BaireSpace SquareSummableSequences ∧ ¬ LocallyCompactSpace SquareSummableSequences :=
  ⟨inferInstance, fun localSpace => noRelativeCompactness 2
    ((theorem_12_10_2_ii ℝ).mp ((theorem_12_10_2_iii ℝ).mpr localSpace))⟩
abbrev SquareSummableSequencesAreBaireButNotLocallyCompact := exercise_12_13

theorem exercise_12_17_ball (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsCompact (closedBall (0 : C(unitInterval, 𝕜)) 1) := by
  intro compact
  have uniform := p233_l04 compact 0
  rw [p233_l55] at uniform
  obtain ⟨δ, positive, control⟩ := uniform 1 zero_lt_one
  let r := min (δ/2) 1
  have small : 0 < r := lt_min (half_pos positive) zero_lt_one
  let x : unitInterval := ⟨r, small.le, min_le_right _ _⟩
  let peak : C(unitInterval, 𝕜) := ⟨fun t => ((min (t.val / r) 1 : ℝ) : 𝕜), by fun_prop⟩
  have member : peak ∈ closedBall (0 : C(unitInterval, 𝕜)) 1 := by
    rw [mem_closedBall, ContinuousMap.dist_le zero_le_one]
    intro t
    have nonnegative := le_min (div_nonneg t.property.1 small.le) zero_le_one
    simpa [peak, RCLike.norm_ofReal, abs_of_nonneg nonnegative] using min_le_right (t.val / r) 1
  have close : x ∈ ball (0 : unitInterval) δ := by
    simpa [mem_ball, Subtype.dist_eq, Real.dist_eq, x, abs_of_pos small] using
      (show r < δ from (min_le_left _ _).trans_lt (half_lt_self positive))
  have impossible := mem_ball.mp (control x close ⟨peak, member⟩)
  simp [peak, x, div_self small.ne'] at impossible
abbrev ArbitrarilyNarrowRampsPreventCompactnessOfTheFunctionBall := exercise_12_17_ball

theorem exercise_12_17_dimension (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 C(unitInterval, 𝕜) :=
  fun finite => exercise_12_17_ball 𝕜 ((theorem_12_10_2_iv 𝕜).mp finite)
abbrev ContinuousScalarFunctionsOnTheIntervalAreInfiniteDimensional := exercise_12_17_dimension

theorem p231_l37 (𝕜 : Type*) [RCLike 𝕜] : ¬ definition_7_11_2 C(unitInterval, 𝕜) :=
  fun nearest => exercise_12_17_dimension 𝕜 ((theorem_12_10_2_ii 𝕜).mpr nearest)
abbrev ContinuousIntervalFunctionsLackUniversalNearestPoints := p231_l37

theorem p306_l46 (S : Submodule 𝕜 E) [FiniteDimensional 𝕜 S] (v : E) :
    ∃ s : S, ‖v - s.val‖ = infDist v (S : Set E) ∧
      infDist (v - s.val) (S : Set E) = ‖v - s.val‖ := by
  letI := theorem_7_11_1_i.mp (exercise_7_23 𝕜 (E := S))
  obtain ⟨s, _, minimum⟩ := (isCompact_closedBall (0 : S) (2*‖v‖)).exists_isMinOn
    ⟨0, mem_closedBall_self (by positivity)⟩
    (show Continuous (fun w : S => ‖v - w.val‖) by fun_prop).continuousOn
  have best (w : S) : ‖v - s.val‖ ≤ ‖v - w.val‖ := by
    by_cases inside : w ∈ closedBall (0 : S) (2*‖v‖)
    · exact isMinOn_iff.mp minimum w inside
    have baseline : ‖v - s.val‖ ≤ ‖v‖ := by
      simpa using (isMinOn_iff.mp minimum 0 (mem_closedBall_self (by positivity)))
    rw [mem_closedBall, dist_zero_right] at inside
    change ¬ ‖w.val‖ ≤ 2*‖v‖ at inside
    linarith [norm_sub_norm_le w.val v, norm_sub_rev v w.val]
  refine ⟨s, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · apply (le_infDist ⟨0, S.zero_mem⟩).mpr
    intro y inside
    rw [dist_eq_norm]
    exact best ⟨y, inside⟩
  · have upperBound := infDist_le_dist_of_mem (x := v) (show s.val ∈ (S : Set E) from s.property)
    simpa only [dist_eq_norm] using upperBound
  · simpa using infDist_le_dist_of_mem (x := v - s.val) (show (0 : E) ∈ (S : Set E) from S.zero_mem)
  apply (le_infDist ⟨0, S.zero_mem⟩).mpr
  intro y inside
  rw [dist_eq_norm, sub_sub]
  exact best ⟨_, S.add_mem s.property inside⟩
abbrev BestFiniteDimensionalApproximationAndItsResidual := @p306_l46

theorem p306_l48 {S : Submodule 𝕜 E} {x : E} (positive : 0 < ‖x‖)
    (best : infDist x (S : Set E) = ‖x‖) :
    ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1 ∧ infDist (((‖x‖⁻¹ : ℝ) : 𝕜) • x) (S : Set E) = 1 := by
  rw [norm_smul, ← (p301_l52 (a := x) ((‖x‖⁻¹ : ℝ) : 𝕜) S.zero_mem).1, best]
  simp [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), positive.ne']
abbrev NormalizingAnOptimalResidualMakesBothDistancesOne := @p306_l48

theorem exercise_12_18 (S : Submodule 𝕜 E) [FiniteDimensional 𝕜 S] (proper : S ≠ ⊤) :
    ∃ x : E, ‖x‖ = 1 ∧ infDist x (S : Set E) = 1 := by
  obtain ⟨v, outside⟩ : ∃ v, v ∉ S := by
    by_contra! all
    exact proper (eq_top_iff.mpr fun x _ => all x)
  obtain ⟨s, _, best⟩ := p306_l46 S v
  have positive : 0 < ‖v - s.val‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun equal => outside (equal ▸ s.property)))
  exact ⟨_, p306_l48 positive best⟩
abbrev AUnitVectorAtUnitDistanceFromEveryProperFiniteDimensionalSubspace := @exercise_12_18

theorem p237_l04 :
    let z := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    ‖z‖ = 1 ∧ infDist z {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0} = 1 := by
  intro z
  have unit : ‖z‖ = 1 := by simp [z]
  have origin : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {v | v 2 = 0} := by simp
  refine ⟨unit, le_antisymm ?_ ((le_infDist ⟨0, origin⟩).mpr ?_)⟩
  · simpa [unit] using infDist_le_dist_of_mem (x := z) origin
  intro y member
  change y 2 = 0 at member
  rw [dist_eq_norm]
  simpa [z, member] using PiLp.norm_apply_le (z-y) 2
abbrev ThirdCoordinateUnitVectorHasGapOneFromTheHorizontalPlane := p237_l04

theorem p237_l11 (S : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (plane : Module.finrank ℝ S = 2) :
    ∃ x, ‖x‖ = 1 ∧ infDist x (S : Set (EuclideanSpace ℝ (Fin 3))) = 1 := by
  refine exercise_12_18 S ?_
  intro full
  subst S
  rw [finrank_top, finrank_euclideanSpace_fin] at plane
  exact (by decide : (3 : ℕ) ≠ 2) plane
abbrev EveryPlaneThroughTheOriginInThreeSpaceHasAUnitNormalAtGapOne := @p237_l11

end OSearcoid.MetricSpaces.Chapter12
