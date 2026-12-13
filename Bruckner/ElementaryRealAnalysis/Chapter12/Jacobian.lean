import Bruckner.ElementaryRealAnalysis.Chapter12.LinearApproximation
import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-! §12.8.3. The ambient spaces are Euclidean. The quotients in (104)–(107)
use the sum norm chosen on PDF 800, including in Example 12.57. Matrix rows
index component functions and columns index directions. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Asymptotics Set
open scoped Topology Matrix

variable {n m : ℕ}

abbrev Jacobian (f : Rn n → Rn m) (x : Rn n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => Partial (fun z => f z i) j x

abbrev JacobianMatrixOfComponentPartials := @Jacobian

variable {f : Rn n → Rn m} {x : Rn n} {L : Rn n →L[ℝ] Rn m}

theorem p801_l21 {g : Rn n → ℝ} {c : ℝ → Rn m} {t : ℝ}
    (hg : DifferentiableAt ℝ g x) (hc : DifferentiableAt ℝ c t) :
    (∀ h, fderiv ℝ g x h = ∑ j, Partial g j x * h j) ∧
    (∀ i, HasDerivAt (fun s => c s i) (deriv c t i) t) :=
  ⟨p736_l13 hg, fun i =>
    (EuclideanSpace.proj i : Rn m →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt⟩

abbrev ScalarOutputRowAndScalarInputColumn := @p801_l21

theorem p802_l04 (f : Rn n → Rn m) :
    f = fun z => WithLp.toLp 2 (fun i => f z i) := by
  funext z
  ext i <;> rfl

abbrev AssembleMapFromItsComponents := @p802_l04

theorem p803_l23 (hf : HasFDerivAt f L x) (i : Fin m) :
    HasFDerivAt (fun z => f z i) ((EuclideanSpace.proj i : Rn m →L[ℝ] ℝ) ∘L L) x :=
  (EuclideanSpace.proj i : Rn m →L[ℝ] ℝ).hasFDerivAt.comp x hf

abbrev EachComponentHasTheProjectedDerivative := @p803_l23

theorem p803_l24 (hf : HasFDerivAt f L x) (i : Fin m) (j : Fin n) :
    HasPartialAt (fun z => f z i) j x (L (Axis j) i) ∧
      L (Axis j) i = Partial (fun z => f z i) j x :=
  ⟨(p803_l23 hf i).hasLineDerivAt (Axis j), note_278_coefficients (p803_l23 hf i) j⟩

abbrev AxisCoefficientsAreTheComponentPartials := @p803_l24

theorem jacobian_apply_axis {f : Rn n → Rn m} {x : Rn n}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) (j : Fin n) :
    Jacobian f x i j = fderiv ℝ f x (Axis j) i :=
  (p803_l24 hf.hasFDerivAt i j).2.symm

abbrev JacobianEntryByApplyingTheDerivativeToAnAxis := @jacobian_apply_axis

theorem p802_l59 (L : Rn n →L[ℝ] Rn m) (h : Rn n) (i : Fin m) :
    L h i = ∑ j, L (Axis j) i * h j := by
  let row := (EuclideanSpace.proj i : Rn m →L[ℝ] ℝ) ∘L L
  change row h = ∑ j, row (Axis j) * h j
  calc
    _ = row (∑ j, h j • Axis j) := congrArg row (expandAxes h).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

abbrev LinearTransformationByRowsOfAxisCoefficients := @p802_l59

theorem p801_l19 (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x = (Matrix.toEuclideanLin (Jacobian f x)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro h
  ext i
  change fderiv ℝ f x h i = ∑ j, Jacobian f x i j * h j
  simpa only [jacobian_apply_axis hf] using p802_l59 (fderiv ℝ f x) h i

abbrev TotalDerivativeRepresentedByJacobian := @p801_l19

set_option maxHeartbeats 800000 in
theorem exercise_12_8_5 {A : Matrix (Fin m) (Fin n) ℝ} (hf : HasFDerivAt f L x)
    (hA : ∀ h : Rn n, ∀ i, L h i = ∑ j, A i j * h j) (i : Fin m) (j : Fin n) :
    Tendsto (fun t : ℝ => (f (x + t • Axis j) i - f x i) / t) (𝓝[≠] 0) (𝓝 (A i j)) ∧
      A i j = Partial (fun z => f z i) j x := by
  have he : L (Axis j) i = A i j := by
    rw [hA]
    simp [Axis, p713_l04, EuclideanSpace.single_apply, mul_ite]
  rw [← he]
  exact ⟨p713_l12.mp (p803_l24 hf i j).1, (p803_l24 hf i j).2⟩

abbrev EveryRepresentingMatrixSatisfiesEquationOneHundredFive := @exercise_12_8_5

private theorem jacNormNonneg (v : Rn n) : 0 ≤ oneNorm v :=
  (norm_nonneg v).trans (exercise_11_2_6_c v).1

private theorem jacNormPos {v : Rn n} (hv : v ≠ 0) : 0 < oneNorm v :=
  (norm_pos_iff.mpr hv).trans_le (exercise_11_2_6_c v).1

private theorem jacNormSmul (a : ℝ) (v : Rn n) : oneNorm (a • v) = |a| * oneNorm v :=
  ((note_264 _).mp (exercise_11_2_6_a n)).2.1 a v

private theorem jacNormComparison (g : Rn n → Rn m) :
    (g =O[𝓝 0] fun h => oneNorm (g h)) ∧ ((fun h => oneNorm (g h)) =O[𝓝 0] g) := by
  refine ⟨IsBigO.of_norm_le fun h => (exercise_11_2_6_c (g h)).1,
    isBigO_of_le' (c := Real.sqrt m) _ fun h => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (jacNormNonneg _)]
  exact (exercise_11_2_6_c (g h)).2

private theorem jacRatio {r : Rn n → ℝ} (hr : r 0 = 0) :
    (r =o[𝓝 0] @oneNorm n) ↔
      Tendsto (fun h => r h / oneNorm h) (𝓝[≠] 0) (𝓝 0) := by
  have hz (h : Rn n) (hh : oneNorm h = 0) : r h = 0 := by
    have he : h = 0 := norm_le_zero_iff.mp ((exercise_11_2_6_c h).1.trans_eq hh)
    exact he.symm ▸ hr
  rw [isLittleO_iff_tendsto hz]
  simpa only [ContinuousAt, hr, zero_div] using
    (continuousAt_iff_punctured_nhds (f := fun h => r h / oneNorm h) (a := 0))

theorem p802_l51 :
    HasFDerivAt f L x ↔
      Tendsto (fun h => oneNorm (f (x + h) - f x - L h) / oneNorm h)
        (𝓝[≠] 0) (𝓝 0) := by
  let r := fun h => f (x + h) - f x - L h
  have ho := jacNormComparison r
  have hi := jacNormComparison (fun h : Rn n => h)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Iff.trans ?_ (jacRatio (r := fun h => oneNorm (r h)) (by simp [r, oneNorm]))
  exact ⟨fun h => (ho.2.trans_isLittleO h).trans_isBigO hi.1,
    fun h => (ho.1.trans_isLittleO h).trans_isBigO hi.2⟩

abbrev VectorDerivativeByTheSumNormRemainderLimit := @p802_l51

theorem p802_l64 (f : Rn n → Rn m) (L : Rn n →L[ℝ] Rn m) (x h : Rn n) (i : Fin m) :
    (f (x + h) - f x) i = f (x + h) i - f x i ∧
    (f (x + h) - f x - L h) i = f (x + h) i - f x i - ∑ j, L (Axis j) i * h j := by
  refine ⟨rfl, ?_⟩
  rw [← p802_l59] <;> rfl

abbrev ComponentsOfTheIncrementAndItsRemainder := @p802_l64

theorem p803_l10 (f : Rn n → Rn m) (L : Rn n →L[ℝ] Rn m) (x h : Rn n) (i : Fin m) :
    |f (x + h) i - f x i - ∑ j, L (Axis j) i * h j| ≤ oneNorm (f (x + h) - f x - L h) := by
  rw [← (p802_l64 f L x h i).2]
  exact Finset.single_le_sum (f := fun k => |(f (x + h) - f x - L h) k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

abbrev EachRowErrorIsBoundedByTheTotalError := @p803_l10

theorem p803_l16 (hf : HasFDerivAt f L x) (i : Fin m) :
    Tendsto (fun h => |f (x + h) i - f x i - ∑ j, L (Axis j) i * h j| / oneNorm h)
      (𝓝[≠] 0) (𝓝 0) :=
  squeeze_zero (fun h => div_nonneg (abs_nonneg _) (jacNormNonneg h))
    (fun h => div_le_div_of_nonneg_right (p803_l10 f L x h i) (jacNormNonneg h))
    (p802_l51.mp hf)

abbrev EachRowHasVanishingRelativeError := @p803_l16

theorem p803_l30 (hf : ∀ i, DifferentiableAt ℝ (fun z => f z i) x) (i : Fin m) :
    Tendsto (fun h => |f (x + h) i - f x i - ∑ j, Jacobian f x i j * h j| / oneNorm h)
      (𝓝[≠] 0) (𝓝 0) := by
  have hr := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hf i).hasFDerivAt
  have hs := hr.norm_left.trans_isBigO (jacNormComparison (fun h : Rn n => h)).1
  apply (jacRatio (r := fun h => |f (x + h) i - f x i - ∑ j, Jacobian f x i j * h j|)
    (by simp)).mp
  simpa only [Real.norm_eq_abs, p736_l13 (hf i), Jacobian] using hs

abbrev VanishingRemainderWithThePartialDerivativeRow := @p803_l30

theorem p803_l40 (f : Rn n → Rn m) (x h : Rn n) :
    oneNorm (f (x + h) - f x - Matrix.toEuclideanLin (Jacobian f x) h) =
      ∑ i, |f (x + h) i - f x i - ∑ j, Jacobian f x i j * h j| := rfl

abbrev TotalSumNormRemainderIsTheSumOfRowErrors := @p803_l40

theorem p803_l66 (hf : ∀ i, DifferentiableAt ℝ (fun z => f z i) x) :
    Tendsto (fun h => oneNorm (f (x + h) - f x - Matrix.toEuclideanLin (Jacobian f x) h) /
      oneNorm h) (𝓝[≠] 0) (𝓝 0) ∧
    HasFDerivAt f (Matrix.toEuclideanLin (Jacobian f x)).toContinuousLinearMap x := by
  suffices ht : Tendsto (fun h =>
      oneNorm (f (x + h) - f x - Matrix.toEuclideanLin (Jacobian f x) h) / oneNorm h)
      (𝓝[≠] 0) (𝓝 0) from ⟨ht, p802_l51.mpr ht⟩
  simpa only [p803_l40, Finset.sum_div, Finset.sum_const_zero] using
    (tendsto_finsetSum
      (f := fun i h => |f (x + h) i - f x i - ∑ j, Jacobian f x i j * h j| / oneNorm h)
      (a := fun _ => (0 : ℝ)) Finset.univ (fun i _ => p803_l30 hf i))

abbrev SummingTheRowLimitsGivesTheJacobianDerivative := @p803_l66

theorem theorem_12_56 {D : Set (Rn n)} (hD : IsOpen D) (hx : x ∈ D) (f : Rn n → Rn m) :
    (DifferentiableWithinAt ℝ f D x ↔
      ∀ i, DifferentiableWithinAt ℝ (fun z => f z i) D x) ∧
    (DifferentiableWithinAt ℝ f D x →
      HasFDerivAt f (Matrix.toEuclideanLin (Jacobian f x)).toContinuousLinearMap x ∧
      fderiv ℝ f x = (Matrix.toEuclideanLin (Jacobian f x)).toContinuousLinearMap) := by
  have hd := hD.mem_nhds hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h i
    exact (p803_l23 (h.differentiableAt hd).hasFDerivAt i).differentiableAt.differentiableWithinAt
  · intro h
    have ht := (p803_l66 (f := f) (fun i => (h i).differentiableAt hd)).2
    exact ht.differentiableAt.differentiableWithinAt
  · intro h
    have he := p801_l19 (h.differentiableAt hd)
    exact ⟨he ▸ (h.differentiableAt hd).hasFDerivAt, he⟩

abbrev ComponentCriterionAndJacobianOnAnOpenDomain := @theorem_12_56

theorem p804_l04 :
    HasFDerivAt f L x ↔ ∃ E : Rn n → Rn m, E 0 = 0 ∧
      Tendsto (fun h => oneNorm (E h)) (𝓝[≠] 0) (𝓝 0) ∧
      ∀ h, f (x + h) - f x = L h + oneNorm h • E h := by
  rw [p802_l51]
  constructor
  · intro ht
    refine ⟨fun h => (oneNorm h)⁻¹ • (f (x + h) - f x - L h), by simp,
      ht.congr' (Eventually.of_forall fun h => ?_), fun h => ?_⟩
    · dsimp only
      rw [jacNormSmul, abs_inv, abs_of_nonneg (jacNormNonneg h), div_eq_inv_mul]
    · by_cases hh : h = 0
      · simp [hh]
      rw [smul_smul, mul_inv_cancel₀ (jacNormPos hh).ne', one_smul, add_sub_cancel]
  · rintro ⟨E, _, ht, he⟩
    refine ht.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
    dsimp only
    rw [he h, add_sub_cancel_left, jacNormSmul, abs_of_nonneg (jacNormNonneg h),
      mul_div_cancel_left₀ _ (jacNormPos (show h ≠ 0 from hh)).ne']

abbrev VectorDifferentiabilityByAVanishingErrorCoefficient := @p804_l04

theorem p804_l11 (hf : DifferentiableAt ℝ f x) : ContinuousAt f x := hf.continuousAt

abbrev VectorDifferentiabilityImpliesContinuity := @p804_l11

theorem p804_l12 (hf : DifferentiableAt ℝ f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : Rn n),
      oneNorm (f (x + h) - (f x + fderiv ℝ f x h)) ≤ ε * oneNorm h := by
  have hr := (jacRatio (r := fun h => oneNorm (f (x + h) - f x - fderiv ℝ f x h))
    (by simp [oneNorm])).mpr (p802_l51.mp hf.hasFDerivAt)
  filter_upwards [hr.def hε] with h hh
  rw [sub_add_eq_sub_sub]
  simpa only [Real.norm_of_nonneg (jacNormNonneg h),
    Real.norm_of_nonneg (jacNormNonneg (f (x + h) - f x - fderiv ℝ f x h))] using hh

abbrev ArbitrarilySmallRelativeErrorOfTheAffineApproximation := @p804_l12

theorem p804_l13 {g : Rn n → ℝ} :
    (∃ E : Rn n → ℝ, E 0 = 0 ∧ Tendsto E (𝓝 0) (𝓝 0) ∧
        ∀ h, g (x + h) - g x = partialLinear g x h + E h * oneNorm h) ↔
      ∃ ε : Rn n → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ h, g (x + h) - g x = (∑ j, Partial g j x * h j) + ε h * ‖h‖ := by
  let r := fun h => g (x + h) - g x - partialLinear g x h
  have hi := jacNormComparison (fun h : Rn n => h)
  have he : (r =o[𝓝 0] @oneNorm n) ↔ HasFDerivAt g (partialLinear g x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    exact ⟨fun h => h.trans_isBigO hi.2, fun h => h.trans_isBigO hi.1⟩
  have hz (v : Rn n) (hv : oneNorm v = 0) : r v = 0 := by
    have hv₀ := norm_le_zero_iff.mp ((exercise_11_2_6_c v).1.trans_eq hv)
    simp [r, hv₀]
  rw [vanishingCoefficient (s := @oneNorm n) (by simp [oneNorm]) hz, p736_l08] at he
  simpa only [r, partialLinear_apply, sub_eq_iff_eq_add'] using he

abbrev ScalarErrorFormulaIsConditionTwoOfCoordinateDifferentiability := @p804_l13

section ProductSum

abbrev p804_l15 (z : Rn 2) : Rn 2 := !₂[z 0 * z 1, z 0 + z 1]

abbrev ProductAndSum := p804_l15

abbrev p804_l50 (v : Rn 2) : Rn 2 := (oneNorm v)⁻¹ • (!₂[v 0 * v 1, 0] : Rn 2)

abbrev ProductSumError := p804_l50

private theorem jacNormTwo (v : Rn 2) : oneNorm v = |v 0| + |v 1| :=
  Fin.sum_univ_two (fun i => |v i|)

private theorem jacErrorZero : ProductSumError 0 = 0 := by
  simp [ProductSumError, p804_l50, oneNorm]

theorem p804_l38 (z v : Rn 2) :
    ProductAndSum (z + v) - ProductAndSum z =
      Matrix.toEuclideanLin !![z 1, z 0; 1, 1] v + (|v 0| + |v 1|) • ProductSumError v := by
  have he : (|v 0| + |v 1|) • ProductSumError v = (!₂[v 0 * v 1, 0] : Rn 2) := by
    rw [← jacNormTwo v, ProductSumError, p804_l50]
    by_cases hv : v = 0
    · subst v
      rw [show oneNorm (0 : Rn 2) = 0 by simp [oneNorm], zero_smul]
      ext i
      fin_cases i <;> simp
    rw [smul_smul, mul_inv_cancel₀ (jacNormPos hv).ne', one_smul]
  rw [he]
  ext i
  change ProductAndSum (z + v) i - ProductAndSum z i =
    (∑ j : Fin 2, !![z 1, z 0; 1, 1] i j * v j) + (!₂[v 0 * v 1, 0] : Rn 2) i
  rw [Fin.sum_univ_two]
  fin_cases i
  · change (z 0 + v 0) * (z 1 + v 1) - z 0 * z 1 = z 1 * v 0 + z 0 * v 1 + v 0 * v 1
    ring
  · change (z 0 + v 0) + (z 1 + v 1) - (z 0 + z 1) = 1 * v 0 + 1 * v 1 + 0
    ring

abbrev ProductAndSumIncrementWithItsError := p804_l38

theorem p804_l50_unique (z : Rn 2) {E : Rn 2 → Rn 2} (h₀ : E 0 = 0)
    (he : ∀ v, ProductAndSum (z + v) - ProductAndSum z =
      Matrix.toEuclideanLin !![z 1, z 0; 1, 1] v + (|v 0| + |v 1|) • E v) :
    E = ProductSumError := by
  funext v
  by_cases hv : v = 0
  · rw [hv, h₀, jacErrorZero]
  have hp : 0 < |v 0| + |v 1| := by rw [← jacNormTwo v]; exact jacNormPos hv
  exact smul_right_injective (Rn 2) hp.ne' (add_left_cancel ((he v).symm.trans (p804_l38 z v)))

abbrev UniqueNormalizedErrorForProductAndSum := @p804_l50_unique

theorem p805_l04 (v : Rn 2) :
    oneNorm (ProductSumError v) = |v 0 * v 1| / (|v 0| + |v 1|) := by
  rw [ProductSumError, p804_l50, jacNormSmul, abs_inv, abs_of_nonneg (jacNormNonneg v),
    jacNormTwo v, jacNormTwo, div_eq_inv_mul]
  change (|v 0| + |v 1|)⁻¹ * (|v 0 * v 1| + |(0 : ℝ)|) = _
  rw [abs_zero, add_zero]

abbrev NormOfTheProductAndSumError := p805_l04

theorem p805_l08 (v : Rn 2) (hv : v 0 = 0 ∨ v 1 = 0) :
    oneNorm (ProductSumError v) = 0 := by
  rw [p805_l04]
  rcases hv with h | h <;> simp [h]

abbrev ProductAndSumErrorVanishesOnBothAxes := p805_l08

theorem p805_l09 (v : Rn 2) (hh : v 0 ≠ 0) (hk : v 1 ≠ 0) :
    oneNorm (ProductSumError v) = 1 / (|1 / v 1| + |1 / v 0|) := by
  rw [p805_l04, abs_mul, abs_div, abs_div, abs_one,
    one_div_add_one_div (abs_pos.mpr hk).ne' (abs_pos.mpr hh).ne',
    one_div_div, mul_comm |v 1| |v 0|, add_comm |v 1| |v 0|]

abbrev ReciprocalSumForTheErrorOffTheAxes := p805_l09

theorem p805_l12 :
    Tendsto (fun v => oneNorm (ProductSumError v)) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun v : Rn 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have ht : Tendsto (fun v : Rn 2 => |v 0|) (𝓝 0) (𝓝 0) := by
    simpa using hc.abs.tendsto 0
  refine squeeze_zero (fun v => jacNormNonneg (ProductSumError v)) (fun v => ?_)
    (ht.mono_left nhdsWithin_le_nhds)
  by_cases hv : v = 0
  · simp [hv, p805_l04]
  have hp : 0 < |v 0| + |v 1| := by rw [← jacNormTwo v]; exact jacNormPos hv
  rw [p805_l04, abs_mul]
  exact (div_le_iff₀ hp).mpr
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _))

abbrev ProductAndSumErrorTendsToZero := p805_l12

theorem p804_l19 (z : Rn 2) :
    HasFDerivAt ProductAndSum (Matrix.toEuclideanLin !![z 1, z 0; 1, 1]).toContinuousLinearMap z ∧
    Jacobian ProductAndSum z = !![z 1, z 0; 1, 1] := by
  have hd : HasFDerivAt ProductAndSum
      (Matrix.toEuclideanLin !![z 1, z 0; 1, 1]).toContinuousLinearMap z := by
    refine p804_l04.mpr ⟨ProductSumError, jacErrorZero, p805_l12, fun v => ?_⟩
    rw [jacNormTwo v]
    exact p804_l38 z v
  refine ⟨hd, Matrix.toEuclideanLin.injective ?_⟩
  exact congrArg (fun T : Rn 2 →L[ℝ] Rn 2 => T.toLinearMap)
    ((p801_l19 hd.differentiableAt).symm.trans hd.fderiv)

abbrev JacobianOfProductAndSum := p804_l19

theorem example_12_57 (z : Rn 2) :
    DifferentiableAt ℝ ProductAndSum z ∧
    Jacobian ProductAndSum z = !![z 1, z 0; 1, 1] ∧
    fderiv ℝ ProductAndSum z = (Matrix.toEuclideanLin !![z 1, z 0; 1, 1]).toContinuousLinearMap ∧
    ProductSumError 0 = 0 ∧
    (∀ v, ProductAndSum (z + v) - ProductAndSum z =
      fderiv ℝ ProductAndSum z v + (|v 0| + |v 1|) • ProductSumError v) ∧
    Tendsto (fun v => oneNorm (ProductSumError v)) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hd, hj⟩ := p804_l19 z
  refine ⟨hd.differentiableAt, hj, hd.fderiv, jacErrorZero, fun v => ?_, p805_l12⟩
  rw [hd.fderiv]
  exact p804_l38 z v

abbrev ProductAndSumJacobianAndVanishingError := example_12_57

end ProductSum

end Bruckner.ElementaryRealAnalysis.Chapter12
