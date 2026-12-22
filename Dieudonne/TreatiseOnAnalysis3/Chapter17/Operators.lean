import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter17
open VectorField ContinuousAlternatingMap
open scoped Manifold ContDiff

/-- 17.13.1 · Locality condition considered independently of linearity and continuity. -/
def p314_l03 {X V W : Type*} [TopologicalSpace X] [Zero V] [Zero W] (P : (X → V) → X → W) :=
  ∀ U : Set X, IsOpen U → ∀ f, (∀ x ∈ U, f x = 0) → ∀ x ∈ U, P f x = 0
abbrev LocalOperator := @p314_l03

/-- 17.13.5 · Composite operators preserve the locality condition. -/
theorem p316_l29 {X V W Z : Type*} [TopologicalSpace X] [Zero V] [Zero W] [Zero Z]
    {P : (X → V) → X → W} {Q : (X → W) → X → Z} (hp : LocalOperator P) (hq : LocalOperator Q) :
    LocalOperator (Q ∘ P) := fun U hu f hf => hq U hu (P f) (hp U hu f hf)
abbrev LocalComposite := @p316_l29

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- 17.14.3 · Manifold Lie bracket in the derivative-of-second-minus-derivative-of-first convention. -/
abbrev p322_l27 (I : ModelWithCorners ℝ E H) (V W : ∀ x : M, TangentSpace I x) := mlieBracket I V W
abbrev FieldBracket := @p322_l27

/-- 17.14.3.3 · A field brackets with itself to zero. -/
theorem p322_l31 (V : ∀ x : M, TangentSpace I x) : mlieBracket I V V = 0 := mlieBracket_self
abbrev BracketAlternating := @p322_l31

/-- 17.14.3 · Swapping fields reverses the bracket sign. -/
theorem p322_l31_skew (V W : ∀ x : M, TangentSpace I x) : mlieBracket I V W = -mlieBracket I W V :=
  mlieBracket_swap
abbrev BracketSkew := @p322_l31_skew

variable {p : ℕ} {r : WithTop ℕ∞}

/-- 17.15.3(i) · Two exterior derivatives vanish in vector-space coordinates. -/
theorem p332_l47 {form : E → E [⋀^Fin p]→L[ℝ] ℝ} (h : ContDiff ℝ r form) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (extDeriv form) = 0 := extDeriv_extDeriv h hr
abbrev ExteriorSquareZero := @p332_l47

/-- 17.15.3(ii) · The coordinate exterior derivative is natural under pullback. -/
theorem p333_l05 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {form : F → F [⋀^Fin p]→L[ℝ] ℝ} {f : E → F} {x : E} (hForm : DifferentiableAt ℝ form (f x))
    (hf : ContDiffAt ℝ r f x) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (fun y => (form (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
      (extDeriv form (f x)).compContinuousLinearMap (fderiv ℝ f x) := extDeriv_pullback hForm hf hr
abbrev PullbackCommutes := @p333_l05

end Dieudonne.TreatiseOnAnalysis3.Chapter17
