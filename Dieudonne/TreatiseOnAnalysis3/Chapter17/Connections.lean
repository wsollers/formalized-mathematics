import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter17
open Bundle Set NormedSpace FiberBundle VectorField ContinuousAlternatingMap
open scoped Manifold ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- 17.16.6 · Difference in the covariant derivative representation is an endomorphism-valued one-form. -/
abbrev p347_l23 [IsManifold I 1 M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V I] (c d : CovariantDerivative I F V) := c.difference d
abbrev ConnectionDifference := @p347_l23

/-- 17.17.2 · Additive covariant differentiation for liftings of the identity. -/
theorem p350_l11 (c : CovariantDerivative I F V) {s t : ∀ x, V x} {x : M}
    (hs : MDiffAt (T% s) x) (ht : MDiffAt (T% t) x) : c (s + t) x = c s x + c t x :=
  c.isCovariantDerivativeOnUniv.add hs ht
abbrev SectionDerivativeAdd := @p350_l11

/-- 17.17.2 · Scalar product rule for sections. -/
theorem p350_l16 (c : CovariantDerivative I F V) {s : ∀ x, V x} {g : M → ℝ} {x : M}
    (hs : MDiffAt (T% s) x) (hg : MDiffAt g x) :
    c (g • s) x = g x • c s x + (d% g x).smulRight (s x) :=
  c.isCovariantDerivativeOnUniv.leibniz hs hg
abbrev SectionDerivativeLeibniz := @p350_l16

/-- 17.18.1 · A linear connection is on the tangent bundle. -/
abbrev p351_l23 (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] := CovariantDerivative I E (TangentSpace I : X → Type _)
abbrev LinearConnection := @p351_l23

/-- 17.19.2 · Fiber data of a vector-valued form in a fixed trivialization. -/
abbrev p356_l08 (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℕ) := E → E [⋀^Fin p]→L[ℝ] F
abbrev ModelValuedForm := @p356_l08

variable [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 2 M]
  (c : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}

/-- 17.20.6 · Evaluate torsion on two differentiable vector fields. -/
theorem p363_l34 {X Y : ∀ y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    c.torsion x (X x) (Y x) = c Y x (X x) - c X x (Y x) - mlieBracket I X Y x :=
  c.torsion_apply hX hY
abbrev TorsionFormula := @p363_l34

/-- 17.20.6 · Torsion vanishes on equal arguments and is skew. -/
theorem p363_l36 (v w : TangentSpace I x) :
    c.torsion x v v = 0 ∧ c.torsion x v w = -c.torsion x w v :=
  ⟨c.torsion_self v, c.torsion_antisymm v w⟩
abbrev TorsionAlternating := @p363_l36

end Dieudonne.TreatiseOnAnalysis3.Chapter17
