import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- PDF 98:20–30. The parameter approaches zero through nonzero
-- real values of either sign. The direction h need not have unit norm.
def definition_10_5_2 (U : Set X) (f : X → Y) (x h : X) (v : Y) : Prop :=
  IsOpen U ∧ x ∈ U ∧
    Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • h) - f x)) (𝓝[≠] 0) (𝓝 v)

variable {U : Set X} {f g : X → Y} {x h : X} {v w : Y}

-- For (10.58), both endpoints lie in U once |t| is small.
theorem smallVectorStepsInDomain (domain : IsOpen U) (member : x ∈ U) (h : X) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • h ∈ U := by
  have parameter : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have shifted := (parameter.smul_const h).const_add x
  rw [zero_smul, add_zero] at shifted
  exact shifted.eventually (domain.mem_nhds member)

-- A supplied well-definedness check. Two representatives of the
-- same mapping on U give the same quotients near zero.
theorem vectorDerivativeOnRestriction (derivative : definition_10_5_2 U f x h v)
    (same : formula_10_58 derivative.1 f = formula_10_58 derivative.1 g) :
    definition_10_5_2 U g x h v := by
  obtain ⟨domain, member, limit⟩ := derivative
  have agrees (z : X) (inside : z ∈ U) : f z = g z := congrFun same ⟨z, inside⟩
  refine ⟨domain, member, limit.congr' ?_⟩
  filter_upwards [smallVectorStepsInDomain domain member h] with t inside
  rw [agrees _ inside, agrees x member]

theorem uniqueVectorDerivative (first : definition_10_5_2 U f x h v)
    (second : definition_10_5_2 U f x h w) : v = w :=
  tendsto_nhds_unique first.2.2 second.2.2

-- Use the notation Dₕf(x) only when this limit exists.
def vectorDerivative (existsLimit : ∃ v, definition_10_5_2 U f x h v) : Y :=
  Classical.choose existsLimit

theorem vectorDerivative_spec (existsLimit : ∃ v, definition_10_5_2 U f x h v) :
    definition_10_5_2 U f x h (vectorDerivative existsLimit) :=
  Classical.choose_spec existsLimit

abbrev DerivativeWithRespectToVector := @definition_10_5_2

end
end Zorich.MathematicalAnalysis2.Chapter10
