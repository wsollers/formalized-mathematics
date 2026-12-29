import Zorich.MathematicalAnalysis2.Chapter10.SegmentTaylorError
import Zorich.MathematicalAnalysis2.Chapter10.ZeroDerivativeConnected
import Mathlib.Analysis.Normed.Module.Connected

namespace Zorich.MathematicalAnalysis2.Chapter10
open DifferentialTarget Set

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U V : Set X} {f : X → Y} {x : X}

-- The Taylor polynomial is always formed on the original domain.
-- Only the first differential of the error needs to be restricted.
private theorem restrictZeroDifferential (region : IsOpen V) (subset : V ⊆ U)
    (point : x ∈ V) (zero : definition_10_3_2 U f x (0 : continuousLinearSubspace K X Y)) :
    definition_10_3_2 V f x (0 : continuousLinearSubspace K X Y) := by
  obtain ⟨_, α, equation, small⟩ := zero
  refine ⟨region.interior_eq.symm ▸ point, α, fun h member => equation h (subset member),
    small.mono ?_⟩
  exact nhdsWithin_mono _ (fun _ step => ⟨step.1, subset step.2⟩)

-- To pass beyond a single segment, apply the inductive assertion
-- to f′. The error then has zero differential throughout V.
private theorem exactTaylorOnRegion (n : ℕ)
    (top : U ⊆ (definition_10_5_1 K U f (n + 1)).domain)
    (zero : ∀ z ∈ U, (definition_10_5_1 K U f (n + 1)).representative z = 0)
    (region : IsOpen V) (connected : IsPreconnected V) (subset : V ⊆ U) (start : x ∈ V) :
    ∀ y ∈ V, f y = taylorPolynomial K U f x n (y - x) := by
  induction n generalizing Y U with
  | zero =>
    have vanishes (z : X) (member : z ∈ V) :
        definition_10_3_2 V f z (0 : continuousLinearSubspace K X Y) := by
      have tangent := (formula_10_60 K U f 0 (top (subset member))).1
      rw [zero z (subset member)] at tangent
      exact restrictZeroDifferential region subset member tangent
    intro y member
    rw [taylorPolynomial_zeroOrder]
    exact exercise_10_4_4_b region connected vanishes y member x start
  | succ n previous =>
    let D : DifferentialMapping X (continuousLinearSubspace K X Y) := definition_10_5_1 K U f 1
    have shifted : U ⊆ (definition_10_5_1 K D.domain D.representative (n + 1)).domain :=
      top.trans (TaylorShift.domain K U f (n + 1)).subset
    have first : U ⊆ D.domain :=
      shifted.trans (derivativeDomainSubset K D.domain D.representative (n + 1))
    have original : D.domain ⊆ U := derivativeDomainSubset K U f 1
    have shiftedZero (z : X) (member : z ∈ D.domain) :
        (definition_10_5_1 K D.domain D.representative (n + 1)).representative z = 0 := by
      apply norm_eq_zero.mp
      exact (TaylorShift.norm_shift K U f (n + 1) z).trans
        (norm_eq_zero.mpr (zero z (original member)))
    have derivativeExact := previous (original.trans shifted) shiftedZero (subset.trans first)
    have coefficients := interior_subset
      (derivativeDomainInterior K U f (n + 1) (top (subset start)))
    -- Work in the increment variable v = y − x, as in Theorem 1.
    let W := (fun y => y - x) '' V
    have opened : IsOpen W := isOpenMap_sub_right x V region
    have joined : IsPreconnected W :=
      connected.image _ (continuous_id.sub continuous_const).continuousOn
    have inside : W ⊆ {v | x + v ∈ U} := by
      rintro _ ⟨y, member, rfl⟩
      simpa only [mem_setOf_eq, add_sub_cancel] using subset member
    let error := fun v => f (x + v) - taylorPolynomial K U f x (n + 1) v
    have vanishes (v : X) (member : v ∈ W) :
        definition_10_3_2 W error v (0 : continuousLinearSubspace K X Y) := by
      have point : x + v ∈ V := by
        obtain ⟨y, hy, rfl⟩ := member
        simpa only [add_sub_cancel] using hy
      have d : definition_10_3_1 U f (x + v) K := first (subset point)
      obtain ⟨existsPolynomial, value⟩ := taylorPolynomial_derivative n coefficients v
      have polynomial := differentialAt_spec existsPolynomial
      rw [value] at polynomial
      have same := derivativeExact _ point
      rw [add_sub_cancel_left] at same
      have difference := translatedDifference (tangentRepresentativeAt d) polynomial
      apply restrictZeroDifferential opened inside member
      have equal : tangentRepresentative K U f (x + v) =
          taylorPolynomial K D.domain D.representative x n v := same
      rw [equal, sub_self] at difference
      exact difference
    intro y member
    have origin : (0 : X) ∈ W := ⟨x, start, sub_self x⟩
    have constant := exercise_10_4_4_b opened joined vanishes
      (y - x) ⟨y, member, rfl⟩ 0 origin
    simpa only [error, add_sub_cancel, add_zero, taylorPolynomial_atZero, sub_self,
      sub_eq_zero] using constant

-- PDF 111:53–55, 59. Supplied solution to §10.6.4 Problem 1(d).
-- A zero differential of order n+1 makes the bound in (c) zero.
-- A connected component may fail to be convex, so extend the
-- identity there by the preceding zero-differential argument.
theorem exercise_10_6_1_d (n : ℕ) (domain : IsOpen U)
    (top : U ⊆ (definition_10_5_1 K U f (n + 1)).domain)
    (zero : ∀ z ∈ U, (definition_10_5_1 K U f (n + 1)).representative z = 0)
    (start : x ∈ U) :
    (∀ h : X, (∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x h t ∈ U) →
      f (x + h) = taylorPolynomial K U f x n h) ∧
    ∀ y ∈ connectedComponentIn U x, f y = taylorPolynomial K U f x n (y - x) := by
  constructor
  · intro h contained
    have regular : continuousOrder K U f n :=
      ⟨top.trans ((derivativeDomainInterior K U f n).trans interior_subset),
        fun z hz => (p079_l24 (K := K) (E := (definition_10_5_1 K U f n).domain)
          (top hz)).continuousWithinAt⟩
    have estimate := exercise_10_6_1_c n domain regular contained
      (fun t ht => top (contained t (Ioo_subset_Icc_self ht))) (M := 0) (fun t ht => by
        rw [zero _ (contained t (Ioo_subset_Icc_self ht)), norm_zero])
    rw [zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero] at estimate
    exact estimate
  · letI := NormedSpace.restrictScalars ℝ K X
    have opened : IsOpen (connectedComponentIn U x) := by
      apply Metric.isOpen_iff.mpr
      intro y member
      obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp domain y
        (connectedComponentIn_subset U x member)
      refine ⟨r, positive, ?_⟩
      rw [connectedComponentIn_eq member]
      exact Metric.isPreconnected_ball.subset_connectedComponentIn
        (Metric.mem_ball_self positive) inside
    exact exactTaylorOnRegion n top zero opened isPreconnected_connectedComponentIn
      (connectedComponentIn_subset U x) (mem_connectedComponentIn start)

abbrev PolynomialOnComponentsOfVanishingDifferential := @exercise_10_6_1_d

end Zorich.MathematicalAnalysis2.Chapter10
