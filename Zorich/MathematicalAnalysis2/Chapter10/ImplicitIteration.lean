import Zorich.MathematicalAnalysis2.Chapter10.ImplicitSecondPartial

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 114:31–49 and footnote 5. After translation use the
-- same continuous inverse at the origin for every x and y.
def implicitInverse (data : ImplicitIterationData α β F D) : Z →L[K] Y :=
  example_10_3_6 ⟨secondPartialOperator (D 0), data.invertible⟩

theorem implicitInverseLaws (data : ImplicitIterationData α β F D) :
    Function.LeftInverse (implicitInverse data) (secondPartialOperator (D 0)) ∧
    Function.RightInverse (implicitInverse data) (secondPartialOperator (D 0)) :=
  operatorInverse_spec data.invertible

-- Use an ambient expression for increments. The family in
-- (10.93) is its restriction to the indicated pair of balls.
def implicitIteration (data : ImplicitIterationData α β F D) (x : X) (y : Y) : Y :=
  y - implicitInverse data (F (x,y))

-- The partial operator comes from the differential of the
-- slice. For fixed x, the correction y − gₓ(y) is the unique
-- vector sent to F(x,y) by F′ᵧ(0,0). Thus gₓ takes values in
-- Y and is unambiguous on the entire ball of radius β.
theorem formula_10_93 (data : ImplicitIterationData α β F D) :
    let A := secondPartialOperator (D 0)
    let family : ball (0 : X) α → ball (0 : Y) β → Y :=
      fun x y => implicitIteration data x y
    (∀ x : ball (0 : X) α, ∀ y : ball (0 : Y) β,
      definition_10_3_2 (ball (0 : Y) β) (fun u => F (x,u)) y
        (textbookOperator (secondPartialOperator (D (x,y))))) ∧
    (∀ x y, family x y = y.val - implicitInverse data (F (x,y))) ∧
    (∀ x y, A (y.val - family x y) = F (x,y)) ∧
    ∀ other : ball (0 : X) α → ball (0 : Y) β → Y,
      (∀ x y, A (y.val - other x y) = F (x,y)) → other = family := by
  intro A family
  obtain ⟨left, right⟩ := implicitInverseLaws data
  refine ⟨fun x y => data.secondPartial x.property y.property,
    fun _ _ => rfl, ?_, ?_⟩
  · intro x y
    change A (y.val - (y.val - implicitInverse data (F (x,y)))) = F (x,y)
    rw [sub_sub_cancel]
    exact right _
  intro other same
  funext x y
  have correction := congrArg (implicitInverse data) (same x y)
  rw [show implicitInverse data (A (y.val - other x y)) = y.val - other x y from left _]
    at correction
  change other x y = y.val - implicitInverse data (F (x,y))
  rw [← correction, sub_sub_cancel]

abbrev AuxiliaryFamilyForTheImplicitEquation := @formula_10_93

end
end Zorich.MathematicalAnalysis2.Chapter10
