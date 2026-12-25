import Zorich.MathematicalAnalysis2.Chapter10.OperatorInversion

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {A : X →L[K] Y}

-- Pull the invertible operator A out on the left. This equality holds
-- even before we know that either side has a continuous inverse.
theorem factorPerturbation (member : A ∈ invertibleOperators K X Y) (h : X →L[K] Y) :
    A + h = A.comp (1 + (operatorInverse A).comp h) := by
  ext x
  change A x + h x = A (x + operatorInverse A (h x))
  rw [map_add, (operatorInverse_spec member).2]

-- PDF 84:10–16. Once the second factor is inverted, composing the
-- inverses in reverse order supplies both inverse identities for A+h.
theorem formula_10_34 (member : A ∈ invertibleOperators K X Y) (h : X →L[K] Y)
    (factor : 1 + (operatorInverse A).comp h ∈ invertibleOperators K X X) :
    A + h ∈ invertibleOperators K X Y ∧
      operatorInverse (A + h) =
        (operatorInverse (1 + (operatorInverse A).comp h)).comp (operatorInverse A) := by
  let F := 1 + (operatorInverse A).comp h
  let candidate := (operatorInverse F).comp (operatorInverse A)
  obtain ⟨leftA, rightA⟩ := operatorInverse_spec member
  obtain ⟨leftF, rightF⟩ := operatorInverse_spec factor
  rw [factorPerturbation member h]
  have left : Function.LeftInverse candidate (A.comp F) := by
    intro x
    change operatorInverse F (operatorInverse A (A (F x))) = x
    rw [leftA]
    exact leftF x
  have right : Function.RightInverse candidate (A.comp F) := by
    intro y
    change A (F (operatorInverse F (operatorInverse A y))) = y
    have cancel : F (operatorInverse F (operatorInverse A y)) = operatorInverse A y :=
      rightF (operatorInverse A y)
    rw [cancel]
    exact rightA y
  exact ⟨⟨candidate, left, right⟩, operatorInverse_eq left right⟩

abbrev FactorizationOfPerturbedInverse := @formula_10_34

end Zorich.MathematicalAnalysis2.Chapter10
