import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! §§12.4.1–3. The value of the error coefficient at the zero
increment is fixed independently of its punctured limit. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Asymptotics Set
open scoped Topology RealInnerProductSpace

theorem p731_l04 {g : ℝ → ℝ} {a b c : ℝ} (hg : ContinuousAt g c) (h : a * c + b = g c) :
    Tendsto (fun y => |g y - (a * y + b)|) (𝓝 c) (𝓝 0) := by
  have hl : ContinuousAt (fun y => a * y + b) c := by fun_prop
  simpa only [Pi.sub_apply, h, sub_self, abs_zero] using (hg.sub hl).abs.tendsto

abbrev AnyIncidentAffineLineHasVanishingAbsoluteError := @p731_l04

theorem p731_l11 {g : ℝ → ℝ} {c d : ℝ} :
    HasDerivAt g d c ↔
      Tendsto (fun y => |(g y - (g c + d * (y - c))) / (y - c)|) (𝓝 c) (𝓝 0) := by
  rw [hasDerivAt_iff_tendsto]
  simp only [abs_div, abs_mul, abs_inv, Real.norm_eq_abs, sub_add_eq_sub_sub, smul_eq_mul, div_eq_inv_mul,
    mul_comm]

abbrev TangentLineHasVanishingRelativeError := @p731_l11

theorem vanishingCoefficient {E : Type*} [NormedAddCommGroup E] {r s : E → ℝ}
    (hs : s 0 = 0) (h : ∀ v, s v = 0 → r v = 0) :
    r =o[𝓝 0] s ↔ ∃ ε : E → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
      ∀ v, r v = ε v * s v := by
  constructor
  · intro hr
    refine ⟨fun v => r v / s v, ?_, hr.tendsto_div_nhds_zero, fun v => ?_⟩
    · simp [hs]
    · exact (div_mul_cancel_of_imp (h v)).symm
  · rintro ⟨ε, _, hε, he⟩
    exact isLittleO_iff_exists_eq_mul.mpr ⟨ε, hε, Eventually.of_forall he⟩

theorem p731_l48 {g : ℝ → ℝ} {c d : ℝ} :
    HasDerivAt g d c ↔ ∃ ε : ℝ → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
      ∀ t, g (c + t) - g c = d * t + ε t * t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [vanishingCoefficient (r := fun t => g (c + t) - g c - t • d)
    (s := fun t : ℝ => t) rfl (by intro t ht; simp [ht])]
  simp only [smul_eq_mul, sub_eq_iff_eq_add', mul_comm]

abbrev SignedScalarIncrementWithVanishingRemainder := @p731_l48

variable {n : ℕ} {f : Rn n → ℝ} {x : Rn n} {L : Rn n →L[ℝ] ℝ}

theorem p732_l14 :
    HasFDerivAt f L x ↔
      Tendsto (fun y => |f y - (f x + L (y - x))| / ‖y - x‖) (𝓝 x) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [Real.norm_eq_abs, div_eq_inv_mul, sub_add_eq_sub_sub]

abbrev TangentPlaneByRelativeError := @p732_l14

theorem p736_l08 :
    HasFDerivAt f L x ↔ ∃ ε : Rn n → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
      ∀ h, f (x + h) - f x = L h + ε h * ‖h‖ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← isLittleO_norm_right]
  rw [vanishingCoefficient (r := fun h => f (x + h) - f x - L h) (s := fun h : Rn n => ‖h‖) norm_zero
    (by intro h hh; simp [norm_eq_zero.mp hh])]
  simp only [sub_eq_iff_eq_add']

abbrev EuclideanRemainderForAGivenLinearMap := @p736_l08

def definition_12_16 (g : Rn n → ℝ) (y : Rn n) : Prop :=
  (∀ i, ∃ a, HasPartialAt g i y a) ∧
    ∃ ε : Rn n → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
      ∀ h, g (y + h) - g y = (∑ i, Partial g i y * h i) + ε h * ‖h‖

abbrev CoordinateDifferentiableAt := @definition_12_16

abbrev definition_12_13 (g : Rn 2 → ℝ) (z : Rn 2) := CoordinateDifferentiableAt g z

abbrev PlanarDifferentiability := definition_12_13

def partialLinear (g : Rn n → ℝ) (y : Rn n) : Rn n →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 (fun i => Partial g i y) : Rn n)

theorem partialLinear_apply (g : Rn n → ℝ) (y h : Rn n) :
    partialLinear g y h = ∑ i, Partial g i y * h i := by
  simp only [partialLinear, innerSL_apply_apply, p668_l05, PiLp.toLp_apply]

theorem definition_12_16_iff : CoordinateDifferentiableAt f x ↔ DifferentiableAt ℝ f x := by
  constructor
  · rintro ⟨_, ε, h₀, ht, he⟩
    refine (show HasFDerivAt f (partialLinear f x) x from
      p736_l08.mpr ⟨ε, h₀, ht, fun h => ?_⟩).differentiableAt
    rw [partialLinear_apply, he h]
  · intro hf
    obtain ⟨ε, h₀, ht, he⟩ := p736_l08.mp hf.hasFDerivAt
    exact ⟨fun i => ⟨_, hf.hasFDerivAt.hasLineDerivAt (Axis i)⟩, ε, h₀, ht,
      fun h => by rw [he h, p736_l13 hf h]⟩

abbrev CoordinateExpansionIffFrechetDifferentiability := @definition_12_16_iff

theorem p736_l21 {D : Set (Rn n)} (hD : IsOpen D) :
    (∀ y ∈ D, CoordinateDifferentiableAt f y) ↔ DifferentiableOn ℝ f D :=
  ⟨fun h y hy => (definition_12_16_iff.mp (h y hy)).differentiableWithinAt,
    fun h y hy => definition_12_16_iff.mpr ((h y hy).differentiableAt (hD.mem_nhds hy))⟩

abbrev CoordinateDifferentiabilityOnOpenSets := @p736_l21

theorem note_278 (A : Rn n →ₗ[ℝ] ℝ) (u v : Rn n) (a b : ℝ) :
    A (a • u + b • v) = a * A u + b * A v ∧
    A v = ∑ i, A (Axis i) * v i := by
  refine ⟨by simp, ?_⟩
  calc
    _ = A (∑ i, v i • Axis i) := congrArg A (expandAxes v).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

abbrev CoordinatesOfEveryRealLinearFunctional := @note_278

theorem exercise_12_4_5_corrected :
    CoordinateDifferentiableAt f x ↔
      ∃ A : Rn n →ₗ[ℝ] ℝ, ∃ ε : Rn n → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ h, f (x + h) - f x = A h + ε h * ‖h‖ := by
  rw [definition_12_16_iff]
  exact ⟨fun hf => ⟨(fderiv ℝ f x).toLinearMap, p736_l08.mp hf.hasFDerivAt⟩,
    fun ⟨A, hA⟩ => (show HasFDerivAt f A.toContinuousLinearMap x from
      p736_l08.mpr hA).differentiableAt⟩

abbrev LinearIncrementRatherThanRepeatedBaseValue := @exercise_12_4_5_corrected

theorem note_278_coefficients (h : HasFDerivAt f L x) (i : Fin n) :
    L (Axis i) = Partial f i x := (h.hasLineDerivAt (Axis i)).lineDeriv.symm

abbrev ForcedCoefficientsOfTheLinearPart := @note_278_coefficients

theorem exercise_12_4_5_counterexample :
    let g : Rn 1 → ℝ := fun y => y 0
    CoordinateDifferentiableAt g 0 ∧
      ¬ ∃ A : Rn 1 →ₗ[ℝ] ℝ, ∃ ε : Rn 1 → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ h, g (0 + h) - g 0 = (∑ i, A 0 * h i) + ε h * ‖h‖ := by
  intro g
  let P : Rn 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : HasFDerivAt g P 0 := P.hasFDerivAt
  refine ⟨definition_12_16_iff.mpr hp.differentiableAt, ?_⟩
  rintro ⟨A, ε, h₀, ht, he⟩
  have hz : HasFDerivAt g 0 0 :=
    p736_l08.mpr ⟨ε, h₀, ht, fun h => by simpa using he h⟩
  have hh := DFunLike.congr_fun (hp.unique hz) (Axis 0)
  change (Axis (0 : Fin 1)) 0 = 0 at hh
  simp [Axis, p713_l04, EuclideanSpace.single_apply] at hh

abbrev PrintedLinearExpressionVanishesAtTheOrigin := exercise_12_4_5_counterexample

theorem exercise_12_4_6 (h : CoordinateDifferentiableAt f x) : ContinuousAt f x :=
  (definition_12_16_iff.mp h).continuousAt

abbrev FrechetDifferentiabilityImpliesContinuityInAnyDimension := @exercise_12_4_6

theorem theorem_12_17 {g : Rn 2 → ℝ} {z : Rn 2} (h : PlanarDifferentiability g z) :
    ContinuousAt g z := exercise_12_4_6 h

abbrev PlanarDifferentiabilityImpliesContinuity := @theorem_12_17

end Bruckner.ElementaryRealAnalysis.Chapter12
