import Zorich.MathematicalAnalysis2.Chapter10.ImplicitSecondSymmetry

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

-- In the printed (10.102) the pure second partial in y occurs
-- where one differentiates the first partial. Take equal spaces
-- so that even this literal expression can be evaluated.
local notation "P" => ℝ × ℝ
local notation "S" => P × P

namespace ImplicitShear

def equation (q : S) : P := (q.2.1 + q.1.1 * q.2.2, q.2.2 - q.1.2)
def solution (x : P) : P := (-(x.1 * x.2), x.2)

private def first := ContinuousLinearMap.fst ℝ ℝ ℝ
private def last := ContinuousLinearMap.snd ℝ ℝ ℝ
private def parameter := ContinuousLinearMap.fst ℝ P P
private def dependent := ContinuousLinearMap.snd ℝ P P
private def x₁ := first.comp parameter
private def x₂ := last.comp parameter
private def y₁ := first.comp dependent
private def y₂ := last.comp dependent

def differential (q : S) : S →L[ℝ] P :=
  (y₁ + (x₁ q • y₂ + y₂ q • x₁)).prod (y₂ - x₂)

def second : S →L[ℝ] S →L[ℝ] P :=
  x₁.smulRight (y₂.prod (0 : S →L[ℝ] ℝ)) + y₂.smulRight (x₁.prod (0 : S →L[ℝ] ℝ))

theorem firstDerivative (q : S) : HasFDerivAt equation (differential q) q :=
  (y₁.hasFDerivAt.add (x₁.hasFDerivAt.mul y₂.hasFDerivAt)).prodMk
    (y₂.hasFDerivAt.sub x₂.hasFDerivAt)

theorem secondDerivative : HasFDerivAt differential second 0 := by
  have affine : differential = fun q => differential 0 + second q := by
    funext q
    apply ContinuousLinearMap.ext
    intro v
    ext <;> simp [differential, second]
  rw [affine]
  exact second.hasFDerivAt.const_add _

theorem secondValue (u v : S) :
    second u v = (u.1.1 * v.2.2 + u.2.2 * v.1.1, 0) := by
  ext <;> simp [second, x₁, y₂, first, last, parameter, dependent]

theorem identityAtOrigin :
    secondPartialOperator (differential 0) = ContinuousLinearMap.id ℝ P := by
  apply ContinuousLinearMap.ext
  intro u
  ext <;> simp [secondPartialOperator, differential, x₁, x₂, y₁, y₂,
    first, last, parameter, dependent]

theorem inverseAtOrigin :
    operatorInverse (secondPartialOperator (differential 0)) = ContinuousLinearMap.id ℝ P := by
  rw [identityAtOrigin]
  exact operatorInverse_eq (fun _ => rfl) (fun _ => rfl)

-- The first equation gives y₁ = −x₁y₂, and the second gives y₂ = x₂.
theorem graph (x y : P) : equation (x,y) = 0 ↔ y = solution x := by
  simp only [equation, solution, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by rw [a,b], b⟩
  · rintro ⟨a,b⟩
    exact ⟨by rw [a,b], b⟩

-- In the printed expression both pure second partials vanish.
-- The surviving term differentiates the y partial in direction h₂.
def printedForm (h₁ h₂ : P) : P :=
  let A := fderiv ℝ equation 0
  let B := operatorInverse (secondPartialOperator A)
  let L := fderiv ℝ solution 0
  let H := fderiv ℝ (fderiv ℝ equation) 0
  let xx := firstPartialOperator (variationOfFirstPartial H)
  let yx := firstPartialOperator (variationOfSecondPartial H)
  let yy := secondPartialOperator (variationOfSecondPartial H)
  B ((yx + yy.comp L) h₂ (B (firstPartialOperator A h₁)) - (xx + yy.comp L) h₁ h₂)

theorem printedValue (h₁ h₂ : P) : printedForm h₁ h₂ = (-(h₂.1 * h₁.2), 0) := by
  have firstField : fderiv ℝ equation = differential :=
    funext fun q => (firstDerivative q).fderiv
  have horizontal : firstPartialOperator (differential 0) h₁ = (0,-h₁.2) := by
    ext <;> simp [firstPartialOperator, differential, x₁, x₂, y₁, y₂,
      first, last, parameter, dependent]
  unfold printedForm
  dsimp only
  rw [firstField, inverseAtOrigin, secondDerivative.fderiv, horizontal]
  let L := fderiv ℝ solution 0
  change second (h₂,0) (0,(0,-h₁.2)) + second (0,L h₂) (0,(0,-h₁.2)) -
    (second (h₁,0) (h₂,0) + second (0,L h₁) (0,h₂)) = _
  simp [secondValue]

end ImplicitShear
open ImplicitShear

-- PDF 122:3–6. The equation has an everywhere smooth graph.
-- The y differential is the identity at the origin. Nevertheless
-- reversing the two unit axes changes the value of (10.102) as printed.
theorem exercise_10_7_3_a :
    ContDiff ℝ 2 equation ∧ ContDiff ℝ 2 solution ∧
    (∀ x y, equation (x,y) = 0 ↔ y = solution x) ∧ solution 0 = 0 ∧
    secondPartialOperator (fderiv ℝ equation 0) ∈ invertibleOperators ℝ P P ∧
    printedForm (1,0) (0,1) = 0 ∧ printedForm (0,1) (1,0) = (-1,0) ∧
    ¬∀ h₁ h₂, printedForm h₁ h₂ = printedForm h₂ h₁ := by
  have forward : printedForm (1,0) (0,1) = 0 := by simp [printedValue]
  have backward : printedForm (0,1) (1,0) = (-1,0) := by simp [printedValue]
  refine ⟨by unfold equation; fun_prop, by unfold solution; fun_prop, graph,
    by simp [solution], ?_, forward, backward, ?_⟩
  · rw [(firstDerivative 0).fderiv, identityAtOrigin]
    exact ⟨ContinuousLinearMap.id ℝ P, fun _ => rfl, fun _ => rfl⟩
  · intro symmetric
    have impossible := congrArg Prod.fst (forward.symm.trans
      ((symmetric (1,0) (0,1)).trans backward))
    norm_num at impossible

abbrev PrintedImplicitFormNeedNotBeSymmetric := exercise_10_7_3_a
end
end Zorich.MathematicalAnalysis2.Chapter10
