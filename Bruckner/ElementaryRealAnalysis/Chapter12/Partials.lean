import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FinCases

/-! §§12.1–12.2. A partial derivative is a derivative along a coordinate
line. Existence is a separate proposition, not inferred from a value of
`lineDeriv`. The subscript string lists differentiations in time order. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology RealInnerProductSpace

variable {n : ℕ}

abbrev p713_l04 (i : Fin n) : Rn n := EuclideanSpace.single i 1

abbrev Axis := @p713_l04

theorem p713_l08 (x : Rn n) (i j : Fin n) (t : ℝ) :
    (x + t • Axis i) j = if j = i then x j + t else x j := by
  rw [p667_l05, p667_l09, Axis, p713_l04, EuclideanSpace.single_apply]
  split <;> simp

abbrev CoordinateIncrementFixesOtherEntries := @p713_l08

abbrev p713_l10 (f : Rn n → ℝ) (i : Fin n) (x : Rn n) (a : ℝ) : Prop :=
  HasLineDerivAt ℝ f a x (Axis i)

abbrev HasPartialAt := @p713_l10

abbrev p713_l11 (f : Rn n → ℝ) (i : Fin n) (x : Rn n) : ℝ :=
  lineDeriv ℝ f x (Axis i)

abbrev Partial := @p713_l11

variable {f : Rn n → ℝ} {x u : Rn n} {i j : Fin n} {a : ℝ}

theorem p712_l31 {D : Set (Rn n)} (hD : IsOpen D) (hx : x ∈ D) :
    HasLineDerivWithinAt ℝ f a D x (Axis i) ↔ HasPartialAt f i x a :=
  ⟨fun h => h.hasLineDerivAt (hD.mem_nhds hx), fun h => h.hasLineDerivWithinAt D⟩

abbrev OpenDomainLeavesCoordinateLimitUnchanged := @p712_l31

theorem p713_l12 :
    HasPartialAt f i x a ↔
      Tendsto (fun t : ℝ => (f (x + t • Axis i) - f x) / t) (𝓝[≠] 0) (𝓝 a) := by
  rw [HasPartialAt, p713_l10, hasLineDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, div_eq_inv_mul]

abbrev PartialDerivativeByPuncturedQuotients := @p713_l12

theorem p713_l18 (h : HasPartialAt f i x a) : Partial f i x = a := h.lineDeriv

abbrev PartialValueOfHasPartial := @p713_l18

abbrev p713_l35 (g : Rn n → ℝ) (k l : Fin n) (y : Rn n) (b : ℝ) : Prop :=
  (∀ᶠ z in 𝓝 y, ∃ d, HasPartialAt g k z d) ∧ HasPartialAt (Partial g k) l y b

abbrev HasSecondPartialAt := @p713_l35

theorem p714_l04 (n : ℕ) : Fintype.card (Fin n × Fin n) = n ^ 2 := by
  simp [sq]

abbrev OrderedSecondPartialIndexCount := p714_l04

theorem p714_l54 (h : HasSecondPartialAt f i j x a) :
    Partial (Partial f i) j x = a := p713_l18 h.2

abbrev ReadSubscriptsFromLeftToRight := @p714_l54

theorem p715_l06 {g : Rn 2 → ℝ} {z : Rn 2} {b : ℝ}
    (h : HasSecondPartialAt (Partial g 1) 1 0 z b)
    (hg : ∀ᶠ y in 𝓝 z, ∃ d, HasPartialAt g 1 y d) :
    (∃ d, HasPartialAt g 1 z d) ∧ Partial (Partial (Partial g 1) 1) 0 z = b :=
  ⟨hg.self_of_nhds, p714_l54 h⟩

abbrev ThirdPartialTwoTwoOneDifferentiatesFirstCoordinateLast := @p715_l06

abbrev definition_12_2 (g : Rn n → ℝ) (v y : Rn n) (b : ℝ) : Prop :=
  ‖v‖ = 1 ∧ HasLineDerivAt ℝ g b y v

abbrev HasDirectionalAt := @definition_12_2

theorem exercise_12_2_6 :
    HasDirectionalAt f u x a ↔ ‖u‖ = 1 ∧
      Tendsto (fun t : ℝ => (f (x + t • u) - f x) / t) (𝓝[≠] 0) (𝓝 a) := by
  rw [HasDirectionalAt, definition_12_2, hasLineDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, div_eq_inv_mul]

abbrev UnitDirectionQuotientInAnyDimension := @exercise_12_2_6

theorem note_275 (v : Rn n) : ‖v‖ = 1 ↔ ∑ k, v k ^ 2 = 1 := by
  have h : ‖v‖ ^ 2 = ∑ k, v k ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← h]
  simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg v) (zero_le_one : (0 : ℝ) ≤ 1)).symm

abbrev UnitVectorConditionInCoordinates := @note_275

theorem p717_l19 : HasPartialAt f i x a ↔ HasDirectionalAt f (Axis i) x a := by
  have hu : ‖Axis i‖ = 1 := by simp [Axis, p713_l04, EuclideanSpace.norm_single]
  exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩

abbrev PartialsAreDerivativesInCoordinateDirections := @p717_l19

theorem p717_l24 (h : HasDirectionalAt f u x a) : HasDirectionalAt f (-u) x (-a) :=
  ⟨(norm_neg _).trans h.1, by simpa only [neg_one_smul] using h.2.smul (-1 : ℝ)⟩

abbrev OppositeUnitDirectionNegatesTheDerivative := @p717_l24

theorem exercise_12_2_7 {g : Rn 2 → ℝ} {z v : Rn 2} {b : ℝ} :
    (HasPartialAt g 0 z b ↔ HasDirectionalAt g !₂[1, 0] z b) ∧
    (HasPartialAt g 1 z b ↔ HasDirectionalAt g !₂[0, 1] z b) ∧
    (HasDirectionalAt g v z b ↔ HasDirectionalAt g (-v) z (-b)) := by
  have hx : Axis (0 : Fin 2) = !₂[1, 0] := by
    ext k
    fin_cases k <;> simp [Axis, p713_l04, EuclideanSpace.single_apply]
  have hy : Axis (1 : Fin 2) = !₂[0, 1] := by
    ext k
    fin_cases k <;> simp [Axis, p713_l04, EuclideanSpace.single_apply]
  rw [← hx, ← hy]
  exact ⟨p717_l19, p717_l19, p717_l24, fun h => by simpa using p717_l24 h⟩

abbrev PlanarAxesAndOppositeDirections := @exercise_12_2_7

theorem expandAxes (v : Rn n) : (∑ k, v k • Axis k) = v := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, Axis, p713_l04]
    using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

theorem p736_l13 (hf : DifferentiableAt ℝ f x) (v : Rn n) :
    fderiv ℝ f x v = ∑ k, Partial f k x * v k := by
  calc
    _ = fderiv ℝ f x (∑ k, v k • Axis k) := congrArg (fderiv ℝ f x) (expandAxes v).symm
    _ = _ := by
      simp only [map_sum, map_smul, Partial, p713_l11, hf.lineDeriv_eq_fderiv,
        smul_eq_mul, mul_comm]

abbrev DerivativeAppliedAsSumOfCoordinateIncrements := @p736_l13

theorem p717_l53 (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ = 1) :
    HasDirectionalAt f u x (∑ k, Partial f k x * u k) := by
  rw [← p736_l13 hf u]
  exact ⟨hu, hf.hasFDerivAt.hasLineDerivAt u⟩

abbrev TotalDifferentiabilityDeterminesAllDirectionalDerivatives := @p717_l53

end Bruckner.ElementaryRealAnalysis.Chapter12
