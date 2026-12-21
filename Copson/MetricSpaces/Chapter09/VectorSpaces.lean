import Copson.MetricSpaces.Chapter02.MetricLaws
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Copson.MetricSpaces.Chapter09

abbrev p142_l12 (E : Type*) := AddCommGroup E
abbrev AdditiveAbelianGroup := p142_l12

section Algebra
variable {E : Type*} [AddCommGroup E]

theorem p142_l14 (x y : E) : ∃! sum : E, sum = x + y ∧ sum = y + x :=
  ⟨x + y, ⟨rfl, add_comm x y⟩, fun _ specified => specified.1⟩
abbrev UniqueCommutativeSum := @p142_l14

theorem p142_l16 (x y z : E) : (x + y) + z = x + (y + z) := add_assoc x y z
abbrev AssociativeVectorAddition := @p142_l16

theorem p142_l17 (E : Type*) [AddCommGroup E] : ∃! origin : E, ∀ x, x + origin = x :=
  ⟨0, add_zero, fun origin neutral => (zero_add origin).symm.trans (neutral 0)⟩
abbrev UniqueAdditiveIdentity := p142_l17

theorem p142_l19 (x : E) : ∃! opposite : E, x + opposite = 0 :=
  ⟨-x, add_neg_cancel x, fun _ cancels => add_left_cancel (cancels.trans (add_neg_cancel x).symm)⟩
abbrev UniqueAdditiveInverse := @p142_l19

abbrev p142_l21 (E : Type*) [AddCommGroup E] := Module ℝ E
abbrev RealVectorStructure := p142_l21

variable {K : Type*} [RCLike K] [Module K E]

theorem p142_l25 (scalar : K) (x : E) : ∃! scaled : E, scaled = scalar • x :=
  ⟨scalar • x, rfl, fun _ specified => specified⟩
abbrev ScalarActionIsSingleValued := @p142_l25

theorem p142_l27 (a b : K) (x : E) : (a + b) • x = a • x + b • x := add_smul a b x
abbrev ScalarSumAction := @p142_l27

theorem p142_l27_b (a b : K) (x : E) : a • b • x = (a * b) • x := (mul_smul a b x).symm
abbrev SuccessiveScalarActions := @p142_l27_b

theorem p142_l28 (scalar : K) (x y : E) : scalar • (x + y) = scalar • x + scalar • y :=
  smul_add scalar x y
abbrev ActionOnVectorSum := @p142_l28

theorem p142_l29 {scalar : K} (unit : scalar = 1) (x : E) : scalar • x = x := by
  rw [unit, one_smul]
abbrev UnitScalarAction := @p142_l29

theorem p142_l30 (K : Type*) [RCLike K] [Module K E] (x : E) : (-1 : K) • x = -x :=
  neg_one_smul K x
abbrev NegativeUnitAction := @p142_l30

theorem p142_l30_b (K : Type*) [RCLike K] [Module K E] (x : E) : (0 : K) • x = 0 :=
  zero_smul K x
abbrev ZeroScalarAction := @p142_l30_b

abbrev p142_l31 (E : Type*) [AddCommGroup E] := Module ℂ E
abbrev ComplexVectorStructure := p142_l31
end Algebra

abbrev p142_l34 := EuclideanSpace ℝ (Fin 3)
abbrev RealTriples := p142_l34

theorem p143_l04 (x y : RealTriples) (coordinate : Fin 3) :
    (x + y) coordinate = x coordinate + y coordinate := rfl
abbrev TripleAddition := p143_l04

theorem p143_l05 (scalar : ℝ) (x : RealTriples) (coordinate : Fin 3) :
    (scalar • x) coordinate = scalar * x coordinate := rfl
abbrev TripleScaling := p143_l05

abbrev p143_l08 (K E : Type*) [RCLike K] [AddCommGroup E] [Module K E] [Norm E] :=
  NormedSpace.Core K E
abbrev NormLaws := p143_l08

section Norms
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E]

theorem p143_l11 (x : E) : 0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0) := ⟨norm_nonneg x, norm_eq_zero⟩
abbrev NonnegativeDefiniteNorm := @p143_l11

theorem p143_l12 [NormedSpace K E] (scalar : K) (x : E) :
    ‖scalar • x‖ = ‖scalar‖ * ‖x‖ := norm_smul scalar x
abbrev AbsolutelyHomogeneousNorm := @p143_l12

theorem p143_l14 (x y : E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
abbrev NormTriangleInequality := @p143_l14

lemma standardNormLaws (K E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] :
    NormLaws K E where
  norm_nonneg x := (p143_l11 x).1
  norm_eq_zero_iff x := (p143_l11 x).2
  norm_smul := p143_l12
  norm_triangle := p143_l14

theorem p143_l15 : NormLaws ℝ RealTriples ∧
    ∀ x : RealTriples, ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  refine ⟨standardNormLaws _ _, fun x => ?_⟩
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc]
abbrev EuclideanTripleNorm := p143_l15
end Norms

theorem p143_l17 {K E : Type*} [RCLike K] [AddCommGroup E] [Module K E] [Norm E]
    (laws : NormLaws K E) : Chapter02.IsMetric (fun x y : E => ‖x - y‖) := by
  letI := NormedAddCommGroup.ofCore laws
  have distanceFormula : (fun x y : E => ‖x - y‖) = dist := by
    funext x y
    exact (dist_eq_norm x y).symm
  rw [distanceFormula]
  exact Chapter02.p025_l13
abbrev NormInducesMetric := @p143_l17

theorem p143_l19 {E : Type*} [NormedAddCommGroup E] (x y : E) :
    dist x y = dist (x - y) 0 := by rw [dist_zero_right, dist_eq_norm]
abbrev DistanceByTranslationToZero := @p143_l19

theorem p143_l20 {E : Type*} [NormedAddCommGroup E] (x : E) :
    dist x 0 = ‖x‖ := dist_zero_right x
abbrev NormIsDistanceFromZero := @p143_l20

abbrev p143_l21 (K E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] :=
  CompleteSpace E
abbrev IsBanach := p143_l21

end Copson.MetricSpaces.Chapter09
