import Bruckner.ElementaryRealAnalysis.Chapter11.Norms
import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Bruckner.ElementaryRealAnalysis.Chapter11.Topology
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Linarith

/-! §11.3, Exercise 8 and Note 267. Equivalent neighborhood bases account
for the topological assertions. Boundedness uses the global norm estimates;
derivative transport uses the *linear* coordinate equivalence. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Filter
open scoped Topology

variable {n m : ℕ}

abbrev exercise_11_3_8 (x : Rn n) (r : ℝ) := {y : Rn n | oneNorm (y - x) < r}

abbrev OneNormBall (x : Rn n) (r : ℝ) := exercise_11_3_8 x r

/-- Vertical slices of the open diamond with tips (±1,0) and (0,±1). -/
theorem exercise_11_3_8_a :
    OneNormBall (0 : Rn 2) 1 =
      {z : Rn 2 | |z 0| < 1 ∧ z 1 ∈ Ioo (|z 0| - 1) (1 - |z 0|)} := by
  ext z
  change oneNorm (z - 0) < 1 ↔ |z 0| < 1 ∧ z 1 ∈ Ioo (|z 0| - 1) (1 - |z 0|)
  rw [sub_zero, oneNorm, Fin.sum_univ_two, mem_Ioo]
  constructor
  · intro h
    have ht := abs_lt.mp (show |z 1| < 1 - |z 0| by linarith)
    exact ⟨by linarith [abs_nonneg (z 1)], by linarith [ht.1], ht.2⟩
  · rintro ⟨_, h₁, h₂⟩
    have ht : |z 1| < 1 - |z 0| := abs_lt.mpr ⟨by linarith, h₂⟩
    linarith

abbrev OneNormUnitDiamondBySlices := exercise_11_3_8_a

private theorem oneBasis (x : Rn n) : (𝓝 x).HasBasis (0 < ·) (OneNormBall x) := by
  apply hasBasis_iff.mpr
  intro U
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun y hy => h ?_⟩
    rw [p674_l18]
    exact (exercise_11_2_6_c (y - x)).1.trans_lt hy
  · rintro ⟨r, hr, h⟩
    have hc := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (n : ℝ)) zero_lt_one
    refine ⟨r / (Real.sqrt n + 1), div_pos hr hc, fun y hy => h ?_⟩
    rw [p674_l18] at hy
    exact (exercise_11_2_6_c (y - x)).2.trans_lt
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
        ((lt_div_iff₀' hc).mp hy))

theorem exercise_11_3_8_b (E : Set (Rn n)) :
    IsOpen E ↔ ∀ x ∈ E, ∃ r > 0, OneNormBall x r ⊆ E := by
  rw [isOpen_iff_mem_nhds]
  exact forall_congr' fun x => forall_congr' fun _ => (oneBasis x).mem_iff

abbrev OneNormGivesSameOpenSets := @exercise_11_3_8_b

theorem exercise_11_3_8_c (E : Set (Rn n)) :
    IsClosed E ↔ ∀ x ∈ Eᶜ, ∃ r > 0, OneNormBall x r ⊆ Eᶜ :=
  (p674_l23 E).trans (exercise_11_3_8_b Eᶜ)

abbrev OneNormGivesSameClosedSets := @exercise_11_3_8_c

theorem exercise_11_3_8_d_accumulation (x : Rn n) (E : Set (Rn n)) :
    AccPt x (principal E) ↔ ∀ r > 0, ∃ y ∈ OneNormBall x r ∩ E, y ≠ x :=
  EuclideanBasis.accumulation (B := OneNormBall) (oneBasis x) E

abbrev OneNormGivesSameLimitPoints := @exercise_11_3_8_d_accumulation

theorem exercise_11_3_8_d_boundary (x : Rn n) (E : Set (Rn n)) :
    x ∈ frontier E ↔ ∀ r > 0,
      (OneNormBall x r ∩ E).Nonempty ∧ (OneNormBall x r \ E).Nonempty :=
  EuclideanBasis.boundary (B := OneNormBall) (oneBasis x) E

abbrev OneNormGivesSameBoundaryPoints := @exercise_11_3_8_d_boundary

theorem exercise_11_3_8_d_isolated (x : Rn n) (E : Set (Rn n)) :
    x ∈ E \ derivedSet E ↔ x ∈ E ∧ ∃ r > 0, OneNormBall x r ∩ E = {x} :=
  EuclideanBasis.isolated (B := OneNormBall) (oneBasis x) E

abbrev OneNormGivesSameIsolatedPoints := @exercise_11_3_8_d_isolated

theorem exercise_11_3_8_e_dense (E : Set (Rn n)) :
    Dense E ↔ ∀ x r, 0 < r → (OneNormBall x r ∩ E).Nonempty :=
  EuclideanBasis.dense (B := OneNormBall) oneBasis E

abbrev OneNormGivesSameDenseSets := @exercise_11_3_8_e_dense

theorem exercise_11_3_8_e_nowhere (E : Set (Rn n)) :
    IsNowhereDense E ↔ ∀ x r, 0 < r →
      ∃ y, ∃ s > 0, OneNormBall y s ⊆ OneNormBall x r ∩ Eᶜ := by
  refine EuclideanBasis.nowhere (B := OneNormBall) oneBasis ?_ E
  intro x r
  have he : OneNormBall x r = toOneCoordinates n ⁻¹' Metric.ball (toOneCoordinates n x) r := by
    ext y
    change oneNorm (y - x) < r ↔ toOneCoordinates n y ∈ Metric.ball (toOneCoordinates n x) r
    rw [Metric.mem_ball, dist_eq_norm, p673_l21, map_sub]
  rw [he]
  exact Metric.isOpen_ball.preimage (toOneCoordinates n).continuous

abbrev OneNormGivesSameNowhereDenseSets := @exercise_11_3_8_e_nowhere

theorem exercise_11_3_8_e_bounded (E : Set (Rn n)) :
    Bornology.IsBounded E ↔ ∃ M > 0, E ⊆ OneNormBall 0 M := by
  rw [p675_l06]
  constructor
  · rintro ⟨M, hM, h⟩
    have hs := Real.sqrt_nonneg (n : ℝ)
    refine ⟨Real.sqrt n * M + 1, add_pos_of_nonneg_of_pos (mul_nonneg hs hM.le) zero_lt_one,
      fun y hy => ?_⟩
    have hlt := (p674_l18 0 y M).mp (h hy)
    exact ((exercise_11_2_6_c (y - 0)).2.trans
      (mul_le_mul_of_nonneg_left hlt.le hs)).trans_lt (lt_add_one _)
  · rintro ⟨M, hM, h⟩
    exact ⟨M, hM, fun y hy =>
      (p674_l18 0 y M).mpr ((exercise_11_2_6_c (y - 0)).1.trans_lt (h hy))⟩

abbrev OneNormGivesSameBoundedSets := @exercise_11_3_8_e_bounded

theorem note_267 (P : (Set (Rn n) → Prop) → Prop) :
    P IsOpen ↔ P (fun E => ∀ x ∈ E, ∃ r > 0, OneNormBall x r ⊆ E) := by
  have h : (IsOpen : Set (Rn n) → Prop) =
      fun E => ∀ x ∈ E, ∃ r > 0, OneNormBall x r ⊆ E :=
    funext fun E => propext (exercise_11_3_8_b E)
  rw [h]

abbrev AllOpenSetPredicatesAreUnchanged := @note_267

theorem note_267_sequences (u : ℕ → Rn n) (x : Rn n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ r > 0, ∀ᶠ k in atTop, oneNorm (u k - x) < r :=
  (oneBasis x).tendsto_right_iff

abbrev SequenceConvergenceUsingOneNorm := @note_267_sequences

theorem note_267_limits (f : Rn n → Rn m) (E : Set (Rn n)) (x : Rn n) (y : Rn m) :
    Tendsto f (𝓝[E \ {x}] x) (𝓝 y) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ OneNormBall x δ ∩ (E \ {x}), oneNorm (f z - y) < ε :=
  ((oneBasis x).inf_principal (E \ {x})).tendsto_iff (oneBasis y)

abbrev PuncturedLimitsUsingOneNorm := @note_267_limits

theorem note_267_continuity (f : Rn n → Rn m) (E : Set (Rn n)) (x : Rn n) :
    ContinuousWithinAt f E x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ OneNormBall x δ ∩ E, oneNorm (f z - f x) < ε :=
  ((oneBasis x).inf_principal E).tendsto_iff (oneBasis (f x))

abbrev RelativeContinuityUsingOneNorm := @note_267_continuity

theorem note_267_derivative (f : Rn n → Rn m) (A : Rn n →L[ℝ] Rn m) (x : Rn n) :
    HasFDerivAt f A x ↔
      HasFDerivAt ((toOneCoordinates m ∘ f) ∘ (toOneCoordinates n).symm)
        (((toOneCoordinates m).toContinuousLinearMap.comp A).comp
          (toOneCoordinates n).symm.toContinuousLinearMap) (toOneCoordinates n x) := by
  rw [(toOneCoordinates n).symm.comp_right_hasFDerivAt_iff,
    (toOneCoordinates n).symm_apply_apply, (toOneCoordinates m).comp_hasFDerivAt_iff]

abbrev TotalDerivativeInOneNormCoordinates := @note_267_derivative

theorem note_267_differentiability (f : Rn n → Rn m) (x : Rn n) :
    DifferentiableAt ℝ f x ↔ DifferentiableAt ℝ
      ((toOneCoordinates m ∘ f) ∘ (toOneCoordinates n).symm) (toOneCoordinates n x) := by
  rw [(toOneCoordinates n).symm.comp_right_differentiableAt_iff,
    (toOneCoordinates n).symm_apply_apply, (toOneCoordinates m).comp_differentiableAt_iff]

abbrev DifferentiabilityInOneNormCoordinates := @note_267_differentiability

end Bruckner.ElementaryRealAnalysis.Chapter11
