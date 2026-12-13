import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! §12.4.7. A displacement is independent of the base point. The differential
is the Fréchet derivative applied to that displacement, not the actual increment. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Asymptotics
open scoped Topology

variable {n : ℕ} {f u v : Rn n → ℝ} {x : Rn n} {g : Rn 2 → ℝ} {z : Rn 2}

abbrev p747_l28 (f : Rn n → ℝ) (x h : Rn n) : ℝ := f (x + h) - f x

abbrev ActualIncrement := @p747_l28

theorem definition_12_24 (hf : DifferentiableAt ℝ f x) (h : Rn n) :
    fderiv ℝ f x h = ∑ i, Partial f i x * h i := p736_l13 hf h

abbrev DifferentialByPartialDerivatives := @definition_12_24

theorem p749_l10 (hf : DifferentiableAt ℝ f x) (h : Rn n) :
    fderiv ℝ f x h =
      ∑ i, Partial f i x * fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) x h := by
  rw [definition_12_24 hf h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv] <;> rfl

abbrev DifferentialInCoordinateDifferentials := @p749_l10

theorem definition_12_22 (hg : DifferentiableAt ℝ g z) (h : Rn 2) :
    fderiv ℝ g z h = Partial g 0 z * h 0 + Partial g 1 z * h 1 := by
  rw [definition_12_24 hg h, Fin.sum_univ_two]

abbrev PlanarDifferentialByPartials := @definition_12_22

theorem p747_l21 (hg : DifferentiableAt ℝ g z) :
    ∃ ε : Rn 2 → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h : Rn 2,
      ActualIncrement g z h = Partial g 0 z * h 0 + Partial g 1 z * h 1 +
        ε h * (|h 0| + |h 1|) := by
  let r := fun h => ActualIncrement g z h - fderiv ℝ g z h
  have hb : (fun h : Rn 2 => h) =O[𝓝 0] (fun h => oneNorm h) :=
    IsBigO.of_norm_le fun h => (exercise_11_2_6_c h).1
  have hr : r =o[𝓝 0] (fun h => oneNorm h) :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt).trans_isBigO hb
  refine ⟨fun h => r h / oneNorm h, hr.tendsto_div_nhds_zero, fun h => ?_⟩
  have hs : oneNorm h = |h 0| + |h 1| := by rw [oneNorm, Fin.sum_univ_two]
  rw [← definition_12_22 hg h, ← hs]
  by_cases h0 : oneNorm h = 0
  · have hz : h = 0 := norm_le_zero_iff.mp ((exercise_11_2_6_c h).1.trans_eq h0)
    rw [h0, mul_zero, hz, map_zero]
    simp [ActualIncrement, p747_l28]
  · rw [div_mul_cancel₀ _ h0]
    dsimp only [r]
    ring

abbrev ActualIncrementEqualsDifferentialPlusSumNormRemainder := @p747_l21

theorem p748_l08 (hg : DifferentiableAt ℝ g z) :
    let T : Rn 2 → ℝ := fun y => g z + fderiv ℝ g z (y - z)
    ∃ ε : Rn 2 → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h : Rn 2,
      ActualIncrement T z h = fderiv ℝ g z h ∧
      ActualIncrement g z h - ActualIncrement T z h = ε h * (|h 0| + |h 1|) := by
  intro T
  obtain ⟨ε, hε, he⟩ := p747_l21 hg
  refine ⟨ε, hε, fun h => ?_⟩
  have ht : ActualIncrement T z h = fderiv ℝ g z h := by
    simp [ActualIncrement, p747_l28, T]
  refine ⟨ht, ?_⟩
  rw [ht, he h, definition_12_22 hg h]
  ring

abbrev TangentPlaneIncrementAndError := @p748_l08

-- The second historical formula on p. 726 prints `y` instead of `dy`.
theorem p748_l11_counterexample :
    ∃ (g : Rn 2 → ℝ) (z h : Rn 2), DifferentiableAt ℝ g z ∧
      fderiv ℝ g z h ≠ Partial g 0 z * h 0 + Partial g 1 z * z 1 := by
  let Y : Rn 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let z : Rn 2 := !₂[0, 1]
  refine ⟨Y, z, 0, Y.differentiableAt, ?_⟩
  have hy : Partial Y 1 z = 1 := by
    have he : HasPartialAt Y 1 z (Y (Axis 1)) := Y.hasFDerivAt.hasLineDerivAt _
    rw [p713_l18 he]
    change Axis (1 : Fin 2) 1 = 1
    simp [Axis, p713_l04, EuclideanSpace.single_apply]
  rw [map_zero, hy]
  change (0 : ℝ) ≠ Partial Y 0 z * 0 + 1 * 1
  simp

abbrev SecondCoordinateIsNotItsIncrement := p748_l11_counterexample

theorem p748_l11_corrected (x y dx dy : ℝ) (hg : DifferentiableAt ℝ g !₂[x, y]) :
    fderiv ℝ g !₂[x, y] !₂[dx, dy] =
      Partial g 0 !₂[x, y] * dx + Partial g 1 !₂[x, y] * dy :=
  definition_12_22 hg !₂[dx, dy]

abbrev PlanarDifferentialInFourIndependentVariables := @p748_l11_corrected

abbrev p748_l22 (z : Rn 2) : ℝ := z 0 ^ 2 * z 1 ^ 3

abbrev SquareTimesCube := p748_l22

private theorem squareTimesCube_at_base :
    DifferentiableAt ℝ SquareTimesCube !₂[3, 1] ∧
    ∀ h : Rn 2, fderiv ℝ SquareTimesCube !₂[3, 1] h = 6 * h 0 + 27 * h 1 := by
  have hx : HasFDerivAt (fun z : Rn 2 => z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) !₂[3, 1] :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hy : HasFDerivAt (fun z : Rn 2 => z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) !₂[3, 1] :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hf := (hx.pow 2).mul (hy.pow 3)
  refine ⟨hf.differentiableAt, fun h => ?_⟩
  calc
    _ = (3 : ℝ) ^ 2 * (((3 : ℕ) • (1 : ℝ) ^ (3 - 1 : ℕ)) * h 1) +
        (1 : ℝ) ^ 3 * (((2 : ℕ) • (3 : ℝ) ^ (2 - 1 : ℕ)) * h 0) :=
      DFunLike.congr_fun hf.fderiv h
    _ = _ := by norm_num [nsmul_eq_mul] <;> ring

theorem example_12_23 :
    let z : Rn 2 := !₂[3, 1]
    let h : Rn 2 := !₂[0.01, 0.01]
    let Δ := ActualIncrement SquareTimesCube z h
    let d := fderiv ℝ SquareTimesCube z h
    DifferentiableAt ℝ SquareTimesCube z ∧
    Partial SquareTimesCube 0 z = 6 ∧ Partial SquareTimesCube 1 z = 27 ∧
    (z + h) 0 = 3.01 ∧ (z + h) 1 = 1.01 ∧
    SquareTimesCube z = 9 ∧ |SquareTimesCube (z + h) - 9.3346| < 0.00005 ∧
    Δ = 0.3346300901 ∧ |Δ - 0.3346| < 0.00005 ∧ d = 0.33 ∧
    Δ - d = 0.0046300901 ∧ |Δ - d - 0.0046| < 0.00005 ∧
    |h 0| + |h 1| = 0.02 ∧ |Δ - d| < (|h 0| + |h 1|) / 4 := by
  intro z h Δ d
  obtain ⟨hf, he⟩ := squareTimesCube_at_base
  have hp (i : Fin 2) : Partial SquareTimesCube i z = 6 * Axis i 0 + 27 * Axis i 1 :=
    (hf.hasFDerivAt.hasLineDerivAt (Axis i)).lineDeriv.trans (he _)
  have hd : d = 0.33 := by
    refine (he h).trans ?_
    change (6 : ℝ) * 0.01 + 27 * 0.01 = 0.33
    norm_num
  have hΔ : Δ = 0.3346300901 := by
    change (3 + 0.01 : ℝ) ^ 2 * (1 + 0.01) ^ 3 - 3 ^ 2 * 1 ^ 3 = _
    norm_num
  have h₀ : h 0 = 0.01 := rfl
  have h₁ : h 1 = 0.01 := rfl
  have hz₀ : z 0 = 3 := rfl
  have hz₁ : z 1 = 1 := rfl
  refine ⟨hf, ?_, ?_, ?_⟩
  · norm_num [hp, Axis, p713_l04, EuclideanSpace.single_apply]
  · norm_num [hp, Axis, p713_l04, EuclideanSpace.single_apply]
  · norm_num [SquareTimesCube, p748_l22, p667_l05, h₀, h₁, hz₀, hz₁, hΔ, hd]

abbrev SquareTimesCubeHundredthStep := example_12_23

theorem exercise_12_4_19 :
    let z : Rn 2 := !₂[3, 1]
    let h : Rn 2 := !₂[0.001, 0.002]
    let Δ := ActualIncrement SquareTimesCube z h
    let d := fderiv ℝ SquareTimesCube z h
    let s := |h 0| + |h 1|
    DifferentiableAt ℝ SquareTimesCube z ∧ Δ = 0.060145150060008 ∧ d = 0.06 ∧
    Δ - d = 0.000145150060008 ∧ s = 0.003 ∧
    0.0483 < |Δ - d| / s ∧ |Δ - d| / s < 0.0484 := by
  intro z h Δ d s
  obtain ⟨hf, he⟩ := squareTimesCube_at_base
  have hΔ : Δ = 0.060145150060008 := by
    change (3 + 0.001 : ℝ) ^ 2 * (1 + 0.002) ^ 3 - 3 ^ 2 * 1 ^ 3 = _
    norm_num
  have hd : d = 0.06 := by
    refine (he h).trans ?_
    change (6 : ℝ) * 0.001 + 27 * 0.002 = 0.06
    norm_num
  have hs : s = 0.003 := by
    change |(0.001 : ℝ)| + |(0.002 : ℝ)| = 0.003
    norm_num
  refine ⟨hf, hΔ, hd, ?_⟩
  norm_num [hΔ, hd, hs]

abbrev SquareTimesCubeUnequalThousandthSteps := exercise_12_4_19

theorem p749_l47 {i : Fin n} {a b : ℝ} (hu : HasPartialAt u i x a)
    (hv : HasPartialAt v i x b) :
    HasPartialAt (u * v) i x (u x * b + v x * a) := by
  change HasDerivAt (fun t : ℝ => u (x + t • Axis i)) a 0 at hu
  change HasDerivAt (fun t : ℝ => v (x + t • Axis i)) b 0 at hv
  have hp := hu.mul hv
  simp only [zero_smul, add_zero] at hp
  rw [add_comm (u x * b), mul_comm (v x) a]
  exact hp

abbrev ProductRuleForCoordinatePartials := @p749_l47

theorem p749_l28 (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (h : Rn n) :
    fderiv ℝ (u * v) x h =
      ∑ i, (u x * Partial v i x + v x * Partial u i x) * h i ∧
    fderiv ℝ (u * v) x h =
      u x * (∑ i, Partial v i x * h i) + v x * (∑ i, Partial u i x * h i) := by
  have hp (i : Fin n) : Partial (u * v) i x = u x * Partial v i x + v x * Partial u i x := by
    have hu' : HasPartialAt u i x (Partial u i x) := hu.lineDifferentiableAt.hasLineDerivAt
    have hv' : HasPartialAt v i x (Partial v i x) := hv.lineDifferentiableAt.hasLineDerivAt
    exact p713_l18 (p749_l47 hu' hv')
  constructor <;>
    simp only [definition_12_24 (hu.mul hv) h, hp, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]

abbrev ExpandAndRegroupTheProductDifferential := @p749_l28

theorem exercise_12_4_20 (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (h : Rn n) :
    fderiv ℝ (u + v) x h = fderiv ℝ u x h + fderiv ℝ v x h ∧
    (v x ≠ 0 → fderiv ℝ (u / v) x h =
      (v x * fderiv ℝ u x h - u x * fderiv ℝ v x h) / v x ^ 2) := by
  refine ⟨?_, fun hv0 => ?_⟩
  · rw [fderiv_add hu hv] <;> rfl
  · have hi : HasFDerivAt (v⁻¹) (-(v x ^ 2)⁻¹ • fderiv ℝ v x) x :=
      (hasDerivAt_inv hv0).comp_hasFDerivAt x hv.hasFDerivAt
    rw [div_eq_mul_inv u v, (hu.hasFDerivAt.mul hi).fderiv]
    change u x * (-(v x ^ 2)⁻¹ * fderiv ℝ v x h) +
      (v x)⁻¹ * fderiv ℝ u x h = _
    field_simp <;> ring

abbrev SumAndQuotientDifferentials := @exercise_12_4_20

theorem p749_l17 (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (h : Rn n) :
    fderiv ℝ (u + v) x h = fderiv ℝ u x h + fderiv ℝ v x h ∧
    fderiv ℝ (u * v) x h = u x * fderiv ℝ v x h + v x * fderiv ℝ u x h ∧
    (v x ≠ 0 → fderiv ℝ (u / v) x h =
      (v x * fderiv ℝ u x h - u x * fderiv ℝ v x h) / v x ^ 2) := by
  obtain ⟨hs, hq⟩ := exercise_12_4_20 hu hv h
  refine ⟨hs, ?_, hq⟩
  rw [(p749_l28 hu hv h).2, ← definition_12_24 hv h, ← definition_12_24 hu h]

abbrev AlgebraOfDifferentials := @p749_l17

theorem exercise_12_4_21 {u v : Rn 2 → ℝ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (u + v) z ∧ DifferentiableAt ℝ (u * v) z ∧
    (v z ≠ 0 → DifferentiableAt ℝ (u / v) z) := by
  refine ⟨hu.add hv, hu.mul hv, fun hv0 => ?_⟩
  rw [div_eq_mul_inv u v]
  exact hu.mul (hv.inv hv0)

abbrev PlanarDifferentiabilityUnderArithmetic := @exercise_12_4_21

theorem example_12_25 (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => Real.exp (u y)) x ∧
    (∀ i, Partial (fun y => Real.exp (u y)) i x = Real.exp (u x) * Partial u i x) ∧
    ∀ h, fderiv ℝ (fun y => Real.exp (u y)) x h = Real.exp (u x) * fderiv ℝ u x h := by
  have hp (i : Fin n) :
      Partial (fun y => Real.exp (u y)) i x = Real.exp (u x) * Partial u i x := by
    simp only [Partial, p713_l11, hu.exp.lineDeriv_eq_fderiv, hu.lineDeriv_eq_fderiv,
      fderiv_exp hu] <;> rfl
  refine ⟨hu.exp, hp, fun h => ?_⟩
  rw [definition_12_24 hu.exp h, definition_12_24 hu h, Finset.mul_sum]
  simp only [hp, mul_assoc]

abbrev DifferentialOfAnExponential := @example_12_25

end Bruckner.ElementaryRealAnalysis.Chapter12
