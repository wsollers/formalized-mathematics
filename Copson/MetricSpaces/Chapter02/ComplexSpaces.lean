import Copson.MetricSpaces.Chapter01.Chords
import Copson.MetricSpaces.Chapter02.Compression
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace Copson.MetricSpaces.Chapter02
open Copson.MetricSpaces.Chapter01

theorem p026_l09 (x y z : ℂ) : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ :=
  p005_l32 x y z
abbrev ComplexSideLengths := p026_l09

theorem p029_l15 : IsMetric (fun z w : ℂ => ‖z - w‖) ∧
    ¬ IsBoundedMetric (fun z w : ℂ => ‖z - w‖) := by
  have formula : (dist : ℂ → ℂ → ℝ) = fun z w => ‖z - w‖ := by
    funext z w
    exact dist_eq_norm z w
  rw [← formula]
  exact ⟨p025_l13, (p026_l23 _).mpr p006_l15⟩
abbrev UnboundedComplexMetric := p029_l15

abbrev p029_l17 := ExtendedPlane
abbrev OnePointPlane := p029_l17

theorem p029_l23 (z : ℂ) :
    spherePoint (some z) 0 / (1 - spherePoint (some z) 2) = z.re ∧
    spherePoint (some z) 1 / (1 - spherePoint (some z) 2) = z.im :=
  (p006_l09 _).2 z rfl
abbrev ProjectionCoordinates := p029_l23

theorem p029_l26 (z : ℂ) :
    spherePoint (some z) 0 = 2 * z.re / (1 + ‖z‖ ^ 2) ∧
    spherePoint (some z) 1 = 2 * z.im / (1 + ‖z‖ ^ 2) ∧
    spherePoint (some z) 2 = (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) := by
  refine ⟨rfl, rfl, ?_⟩
  change 1 - 2 / (1 + ‖z‖ ^ 2) = _
  rw [add_comm (‖z‖ ^ 2) 1]
  field_simp <;> ring
abbrev InverseProjectionCoordinates := p029_l26

theorem p029_l29 : spherePoint none = !₂[0, 0, 1] := rfl
abbrev InfinityIsNorthPole := p029_l29

theorem p029_l19 : Set.BijOn spherePoint Set.univ {point | ‖point‖ = 1} := by
  have injective : Function.Injective spherePoint := by
    intro x y same
    have zero : Chord x y = 0 := dist_eq_zero.mpr same
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some w =>
        have reverse : Chord (some w) none = 0 := dist_eq_zero.mpr same.symm
        rw [p006_l20] at reverse
        exfalso
        revert reverse
        exact ne_of_gt (by positivity)
    | some z =>
      cases y with
      | none =>
        rw [p006_l20] at zero
        exfalso
        revert zero
        exact ne_of_gt (by positivity)
      | some w =>
        rw [p006_l08, div_eq_zero_iff] at zero
        rcases zero with numerator | denominator
        · have eq : z = w := by simpa using numerator
          rw [eq]
        · exfalso
          revert denominator
          exact ne_of_gt (by positivity)
  refine ⟨fun x _ => (p006_l09 x).1, injective.injOn, ?_⟩
  rw [Set.SurjOn, Set.image_univ, p006_l10]
  exact Set.Subset.rfl
abbrev StereographicBijection := p029_l19

theorem p029_l30 (z w : ℂ) :
    Chord (some z) (some w) =
      2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) ∧
    Chord (some z) none = 2 / Real.sqrt (1 + ‖z‖ ^ 2) :=
  ⟨by rw [p006_l08, Real.sqrt_mul (by positivity)], p006_l20 z⟩
abbrev ExtendedChordFormulas := p029_l30

theorem p029_l34 : IsMetric Chord :=
  pullbackMetric spherePoint fun _ _ same =>
    p029_l19.2.1 (Set.mem_univ _) (Set.mem_univ _) same
abbrev ChordMetric := p029_l34

theorem p025_l17 : IsMetric (fun z w : ℂ => Chord (some z) (some w)) :=
  ⟨fun z w => by rw [p029_l34.1]; simp,
    fun x y z => p029_l34.2 (some x) (some y) (some z)⟩
abbrev FiniteChordMetric := p025_l17

theorem p025_l21 :
    let ordinary := fun z w : ℂ => ‖z - w‖
    let chord := fun z w : ℂ => Chord (some z) (some w)
    IsMetric (Compressed ordinary) ∧ ordinary ≠ chord ∧
      ordinary ≠ Compressed ordinary ∧ chord ≠ Compressed ordinary := by
  intro ordinary chord
  have large : 1 < chord 0 1 := by
    unfold chord
    rw [p006_l08]
    norm_num
    all_goals
      have positive : 0 < Real.sqrt 2 := by positivity
      rw [lt_div_iff₀ positive]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have bounded : IsBoundedMetric chord :=
    ⟨2, by norm_num, fun z w => p006_l18 (some z) (some w)⟩
  have small := (p027_l07 p029_l15.1 0 1).2
  refine ⟨p027_l02 p029_l15.1, fun same => p029_l15.2 ((congrArg IsBoundedMetric same).mpr bounded),
    fun same => p029_l15.2 ((congrArg IsBoundedMetric same).mpr (p027_l07_b p029_l15.1)), ?_⟩
  intro same
  exact large.not_ge ((congrFun (congrFun same 0) 1).le.trans small.le)
abbrev ThreeDistinctPlaneMetrics := p025_l21

theorem p030_l02 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
abbrev RealTupleDistance := @p030_l02

theorem p030_l06 {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    dist x y = Real.sqrt (∑ i, ‖x i - y i‖ ^ 2) := by
  rw [EuclideanSpace.dist_eq] <;> simp only [dist_eq_norm]
abbrev ComplexTupleDistance := @p030_l06

def p030_l10 (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  let dimension : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin n))).reindex (finCongr dimension)).repr
abbrev RealCoordinatesOfComplexTuples := p030_l10

end Copson.MetricSpaces.Chapter02
