import Zorich.MathematicalAnalysis2.Chapter09.Contractions
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitInvariantBall

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Chapter09

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] [CompleteSpace Y]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 116:3–11. The closed ball is complete and contains zero.
-- Restrict gₓ to that ball before applying §9.7. Its fixed point
-- belongs to the open ball because (10.99) puts every image there.
theorem p116_l03 (data : ImplicitIterationData α β F D) :
    ∃ γ : ℝ, 0 < γ ∧ γ < min α β ∧
      ∀ ε ∈ Ioo (0 : ℝ) γ, ∃ δ ∈ Ioo (0 : ℝ) γ, ∀ x ∈ ball (0 : X) δ,
        ∃ y ∈ ball (0 : Y) ε, definition_9_7_1 (implicitIteration data x) y ∧
          ∀ z ∈ closedBall (0 : Y) ε, definition_9_7_1 (implicitIteration data x) z → z = y := by
  obtain ⟨γ, positive, smaller, contraction, invariant⟩ := formula_10_99 data
  refine ⟨γ, positive, smaller, ?_⟩
  intro ε radius
  let V := closedBall (0 : Y) ε
  letI : CompleteSpace V := isClosed_closedBall.isComplete.completeSpace_coe
  letI : Nonempty V := ⟨⟨0, mem_closedBall_self radius.1.le⟩⟩
  obtain ⟨δ, range, maps⟩ := invariant ε radius
  refine ⟨δ, range, ?_⟩
  intro x inside
  obtain ⟨interiorImage, selfMap⟩ := maps x inside
  let g : V → V := selfMap.restrict (implicitIteration data x) V V
  have contracts : p051_l26 g (1 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro y z
    change dist (implicitIteration data x y.val) (implicitIteration data x z.val) ≤
      (1 / 2 : ℝ) * dist y.val z.val
    rw [dist_eq_norm, dist_eq_norm]
    exact contraction x (ball_subset_ball range.2.le inside)
      y.val (closedBall_subset_ball radius.2 y.property)
      z.val (closedBall_subset_ball radius.2 z.property)
  obtain ⟨y, fixed, unique, _⟩ := theorem_9_7_corrected contracts
  have same : implicitIteration data x y.val = y.val :=
    congrArg Subtype.val (show g y = y from fixed)
  have member := interiorImage y.property
  rw [same] at member
  refine ⟨y.val, member, same, ?_⟩
  intro z hz other
  have restricted : definition_9_7_1 g ⟨z, hz⟩ := Subtype.ext other
  exact congrArg Subtype.val (unique ⟨z, hz⟩ restricted)

abbrev UniqueFixedPointOnImplicitBall := @p116_l03

end Zorich.MathematicalAnalysis2.Chapter10
