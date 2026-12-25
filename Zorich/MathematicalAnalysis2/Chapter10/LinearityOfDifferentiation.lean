import Zorich.MathematicalAnalysis2.Chapter10.UniqueDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {x : X} {f : X → Y}

-- In the rules below f′(x) is defined at the single point x.
-- No differentiability assumption away from x is needed.
def differentialAt (d : definition_10_3_1 U f x K) : continuousLinearSubspace K X Y :=
  Classical.choose (proposition_10_3_1 d).exists

theorem differentialAt_spec (d : definition_10_3_1 U f x K) :
    definition_10_3_2 U f x (differentialAt d) :=
  Classical.choose_spec (proposition_10_3_1 d).exists

-- An expansion supplies both differentiability and the derivative formula.
theorem differentialOfExpansion {L : continuousLinearSubspace K X Y} {α : X → Y}
    (inside : x ∈ interior U) (expansion : formula_10_31 U f x L α) :
    ∃ d : definition_10_3_1 U f x K, differentialAt d = L := by
  have d : definition_10_3_1 U f x K := ⟨inside, L, α, expansion⟩
  exact ⟨d, (proposition_10_3_1 d).unique (differentialAt_spec d) ⟨inside, α, expansion⟩⟩

-- Multiplying a remainder by a constant multiplies its norm ratio
-- by the absolute value of that constant, including when it is zero.
omit [NormedSpace K X] in
private theorem scaledRemainder (c : K) {α : X → Y}
    (small : α =o[𝓝[admissibleIncrements U x] 0] (fun h => h)) :
    (fun h => c • α h) =o[𝓝[admissibleIncrements U x] 0] (fun h => h) := by
  apply (p078_l49 _ _ _).mpr
  have ratio := (p078_l49 U x α).mp small
  simpa only [norm_smul, mul_assoc, mul_zero] using ratio.const_mul ‖c‖

-- PDF 80:3–9. Supplied proof of rule a. Combine the two equations
-- (10.31) and collect the two continuous linear parts.
theorem p080_l03 {f₁ f₂ : X → Y} (openDomain : IsOpen U) (point : x ∈ U)
    (first : definition_10_3_1 U f₁ x K) (second : definition_10_3_1 U f₂ x K) (c₁ c₂ : K) :
    ∃ d : definition_10_3_1 U (c₁ • f₁ + c₂ • f₂) x K,
      differentialAt d = c₁ • differentialAt first + c₂ • differentialAt second := by
  obtain ⟨_, α₁, expansion₁⟩ := differentialAt_spec first
  obtain ⟨_, α₂, expansion₂⟩ := differentialAt_spec second
  have inside : x ∈ interior U := by rwa [openDomain.interior_eq]
  apply differentialOfExpansion (α := fun h => c₁ • α₁ h + c₂ • α₂ h) inside
  refine ⟨?_, (scaledRemainder c₁ expansion₁.2).add (scaledRemainder c₂ expansion₂.2)⟩
  intro h belongs
  change c₁ • f₁ (x + h) + c₂ • f₂ (x + h) - (c₁ • f₁ x + c₂ • f₂ x) =
    c₁ • (differentialAt first).val h + c₂ • (differentialAt second).val h +
      (c₁ • α₁ h + c₂ • α₂ h)
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub, expansion₁.1 h belongs,
    expansion₂.1 h belongs, smul_add, smul_add, add_add_add_comm]

abbrev DifferentialOfLinearCombination := @p080_l03

end
end Zorich.MathematicalAnalysis2.Chapter10
